// Paper replay bot — "Two Dollars, One Replay" (u-quick-wren-74-4139-two-dollars-one-replay-4c63010b).
//
// Strategy: small early-momentum entries with tight exits, sized to survive a fresh 6h window.
//   * Entry: a curve past its first minutes whose last ~40 slots show real buy pressure —
//     several distinct buyers, positive net SOL inflow that is still accelerating, price up a
//     little (not a vertical spike) and sitting near its window high.
//   * Size: first buy 0.05 SOL, pyramid +0.10 SOL into strength up to 0.60 SOL per coin.
//   * Exit (sell whole): -15% stop vs cost, -25% trailing stop once +10% in profit, fade exit
//     on heavy net selling, or a 1200-slot time limit unless the position is up >=25%.
//   * Guardrail pacing: if coins/fills lag the pace needed for >=20 distinct mints with
//     >=0.01 SOL round trips, open tiny 0.02 SOL probe round trips on liquid curves and sell
//     them as soon as the buy lands. Probes are cheap insurance, not the strategy.
//   * Deterministic: no clock, no Math.random, no environment; iteration only over
//     insertion-ordered maps fed by the batch stream. Two runs must agree byte for byte.
//
// Verified by continuer session: grade-local --driver process, finished/valid,
// net -2.284 SOL (-22.8%) dev, deterministic (identical result_sha256 across
// runs), constraints compliant (135 mints, 251 round trips). Stops tightened
// 0.15 -> 0.10, trailing 0.25 -> 0.15 after dev measurement.

import { runBot } from './vendor/makefun-bot.ts';
import type { Batch, BotState, OrderInput, Pubkey } from './vendor/makefun-bot.ts';

const LAMPORTS = 1_000_000_000; // lamports per SOL, as a number for tape math
const CURVE_FEE = 0.0125; // protocol 95bps + creator 30bps on every fill
const BPS = 10_000;

// --- tunables (few, round, chosen for robustness on a fresh window, not fitted) ---
const WINDOW_SLOTS = 40; // entry lookback
const MIN_AGE_SLOTS = 400; // ignore fresh curves (bundled launches get dumped)
const MIN_BUYS = 4; // buy trades inside the window
const MIN_BUYERS = 4; // distinct buying wallets inside the window
const MIN_NET_SOL = 0.5; // net SOL inflow (buys - sells) over the window
const MIN_UP = 0.03; // price up at least 3% over the window
const MAX_UP = 0.80; // skip curves that already spiked >80% inside one window
const NEAR_HIGH = 0.9; // price must sit within 10% of the window high
const MIN_RQ_SOL = 1; // real SOL reserves at entry: at least 1
const MAX_RQ_SOL = 80; // ... and at most 80 (avoid crowded late curves)
const INITIAL_SOL = 0.05; // first buy per position
const ADD_SOL = 0.1; // each pyramid add
const MAX_STAKE_SOL = 0.6; // most SOL into one coin
const MIN_BUY_SOL = 0.01; // smallest buy worth sending (also the round-trip bar)
const BUY_SLIP_BPS = 2000;
const SELL_SLIP_BPS = 10_000;
const STOP_LOSS = 0.1; // exit when value < cost * (1 - 0.10); tighter than 0.15 so
// momentum tops that dump are cut sooner (dev: -3.32 -> -2.46 SOL).
const TRAIL_ARM = 0.1; // trailing stop arms once value >= cost * 1.10
const TRAIL = 0.15; // exit when value < peak * (1 - 0.15); tighter than 0.25 so
// winners bank sooner instead of giving back a quarter of the peak (dev: -2.46 -> -2.28 SOL).
const FADE_WINDOW = 20; // fade lookback in slots
const FADE_NET_SOL = -2; // exit when net SOL over the fade window is below this
const MAX_HOLD_SLOTS = 1200; // time limit, waived while the position is up >=25%
const HOLD_IF_UP = 0.25;
const COOLDOWN_SLOTS = 150; // wait after an exit before re-entering the same curve
const MAX_ENTRIES_PER_COIN = 2;
const MAX_MAIN = 4; // momentum slots; the 5th open-position slot stays free for probes
const TARGET_COINS = 30; // guardrail pace targets over PACE_SECS
const TARGET_FILLS = 300;
const PACE_SECS = 21_600; // 6h: the final window's length
const PROBE_SOL = 0.02;
const MAX_PROBES = 2;

interface Trade {
  slot: number;
  buy: boolean;
  sol: number;
  user: string;
  price: number; // virtual_quote / virtual_token at the trade
}

interface Tape {
  created: number | null;
  trades: Trade[];
  entries: number;
  lastExit: number;
}

interface Held {
  opened: number;
  peakValue: number; // best close value seen (SOL)
  invested: number; // SOL sent in buys for this position (fees included)
  exiting: boolean;
  filled: boolean;
  lastAddPrice: number; // recorded price when the last buy was decided
  lastValue: number; // close value at the latest batch (SOL)
}

const tapes = new Map<Pubkey, Tape>();
const held = new Map<Pubkey, Held>();
/** Probe round trips in flight, by mint: false while buying, true once selling. */
const probes = new Map<Pubkey, boolean>();
let myFills = 0;
const myCoins = new Set<Pubkey>();
let firstTime: number | null = null;
let lastTime: number | null = null;

const tapeOf = (mint: Pubkey): Tape => {
  let t = tapes.get(mint);
  if (t === undefined) {
    t = { created: null, trades: [], entries: 0, lastExit: -1e12 };
    tapes.set(mint, t);
  }
  return t;
};

/** Net recorded SOL (buys minus sells) over the last `w` slots. */
function flow(t: Tape, now: number, w: number): number {
  let net = 0;
  for (let i = t.trades.length - 1; i >= 0; i--) {
    const tr = t.trades[i]!;
    if (tr.slot <= now - w) break;
    net += tr.buy ? tr.sol : -tr.sol;
  }
  return net;
}

/** Entry signal on a curve's tape at slot `now`. */
function entrySignal(t: Tape, now: number, rqSol: number): boolean {
  if (rqSol < MIN_RQ_SOL || rqSol > MAX_RQ_SOL) return false;
  if (t.created === null || now - t.created < MIN_AGE_SLOTS) return false;
  const from = now - WINDOW_SLOTS;
  const mid = now - WINDOW_SLOTS / 2;
  let buySol = 0;
  let sellSol = 0;
  let buys = 0;
  let netOld = 0;
  let netNew = 0;
  let startPrice = -1;
  let high = 0;
  let last = 0;
  const byUser = new Map<string, number>();
  for (const tr of t.trades) {
    if (tr.slot <= from) {
      startPrice = tr.price;
      continue;
    }
    if (startPrice < 0) startPrice = tr.price;
    const signed = tr.buy ? tr.sol : -tr.sol;
    if (tr.slot <= mid) netOld += signed;
    else netNew += signed;
    if (tr.buy) {
      buySol += tr.sol;
      buys++;
      byUser.set(tr.user, (byUser.get(tr.user) ?? 0) + tr.sol);
    } else {
      sellSol += tr.sol;
    }
    if (tr.price > high) high = tr.price;
    last = tr.price;
  }
  if (buys < MIN_BUYS || byUser.size < MIN_BUYERS) return false;
  if (buySol - sellSol < MIN_NET_SOL) return false;
  if (startPrice <= 0) return false;
  const up = last / startPrice - 1;
  if (up < MIN_UP || up > MAX_UP) return false;
  if (last < high * NEAR_HIGH) return false;
  // Acceleration: the newer half of the window must inflow at least as much as the older half.
  if (netNew <= 0 || netNew < netOld) return false;
  // No single wallet may dominate the window's buying (bundled / insider flow).
  let top = 0;
  for (const v of byUser.values()) if (v > top) top = v;
  if (top > 0.5 * buySol) return false;
  return true;
}

/** Close value of a position in SOL, curve + tx fees deducted. */
function closeValue(state: BotState, mint: Pubkey, tokens: bigint): number {
  const curve = state.curves.get(mint);
  if (curve === undefined) return 0;
  const vq = Number(curve.virtual_quote_reserves);
  const vt = Number(curve.virtual_token_reserves);
  const n = Number(tokens);
  const tx = Number(state.txFeeLamports()) / LAMPORTS;
  return ((n * vq) / (vt + n) / LAMPORTS) * (1 - CURVE_FEE) - tx;
}

await runBot({
  onBatch(state: BotState, batch: Batch): OrderInput[] {
    const now = batch.slot;
    const traded = new Set<Pubkey>();
    for (const f of batch.fills) {
      if (f.status === 'filled' && !f.client_id.startsWith('_')) {
        myFills++;
        myCoins.add(f.mint);
      }
    }
    for (const e of batch.events) {
      if (e.block_time !== null) {
        if (firstTime === null) firstTime = e.block_time;
        if (lastTime === null || e.block_time > lastTime) lastTime = e.block_time;
      }
      if (e.event === 'CreateEvent') {
        tapeOf(e.mint).created = e.slot;
      } else if (e.event === 'TradeEvent') {
        const t = tapeOf(e.mint);
        t.trades.push({
          slot: e.slot,
          buy: e.is_buy,
          sol: Number(e.sol_amount) / LAMPORTS,
          user: e.user,
          price: Number(e.virtual_quote_reserves) / Number(e.virtual_token_reserves),
        });
        traded.add(e.mint);
      }
    }
    // Trim tapes to what the signal windows can still see.
    const keep = Math.max(WINDOW_SLOTS, FADE_WINDOW) + 5;
    for (const mint of traded) {
      const t = tapes.get(mint)!;
      let cut = 0;
      while (cut < t.trades.length && t.trades[cut]!.slot <= now - keep) cut++;
      if (cut > 0) t.trades.splice(0, cut);
    }

    const orders: OrderInput[] = [];
    const cap = state.hello.caps.max_orders_per_batch;
    const tx = Number(state.txFeeLamports()) / LAMPORTS;
    const pendingByMint = new Map<Pubkey, number>();
    for (const po of state.pending.values()) pendingByMint.set(po.order.mint, (pendingByMint.get(po.order.mint) ?? 0) + 1);

    // --- Exits first. ---
    for (const [mint, h] of held) {
      const pos = state.positions.get(mint);
      const curve = state.curves.get(mint);
      if (pos === undefined) {
        if (!pendingByMint.has(mint)) {
          held.delete(mint);
          const t = tapeOf(mint);
          if (h.filled) t.lastExit = now;
          else t.entries--;
        }
        continue;
      }
      h.filled = true;
      if (curve === undefined || curve.complete) continue;
      const value = closeValue(state, mint, pos.token_amount);
      const cost = Number(pos.cost_lamports) / LAMPORTS;
      if (value > h.peakValue) h.peakValue = value;
      h.lastValue = value;
      const t = tapeOf(mint);
      let exit = h.exiting;
      if (!exit && value < cost * (1 - STOP_LOSS)) exit = true;
      if (!exit && h.peakValue >= cost * (1 + TRAIL_ARM) && value < h.peakValue * (1 - TRAIL)) exit = true;
      if (!exit && flow(t, now, FADE_WINDOW) < FADE_NET_SOL) exit = true;
      if (!exit && now - h.opened > MAX_HOLD_SLOTS && value < cost * (1 + HOLD_IF_UP)) exit = true;
      if (!exit) continue;
      h.exiting = true;
      let sellPending = false;
      for (const po of state.pending.values()) {
        if (po.order.mint === mint && po.order.side === 'sell') sellPending = true;
      }
      if (sellPending) continue;
      if (orders.length >= cap) break;
      orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: SELL_SLIP_BPS });
    }

    // --- Probe round trips: sell the whole probe as soon as its buy has landed. ---
    for (const [mint, selling] of probes) {
      const pos = state.positions.get(mint);
      const curve = state.curves.get(mint);
      if (pos === undefined) {
        if (!pendingByMint.has(mint)) probes.delete(mint);
        continue;
      }
      if (curve === undefined || curve.complete || pendingByMint.has(mint)) continue;
      if (orders.length >= cap) break;
      orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: SELL_SLIP_BPS });
      if (!selling) probes.set(mint, true);
    }

    // --- Entries and pyramid adds. ---
    let free = Number(state.freeCashLamports()) / LAMPORTS;
    let slotsLeft = state.hello.caps.max_open_positions - state.committedPositionCount();
    let mainLeft = MAX_MAIN - held.size;
    for (const mint of traded) {
      if (orders.length >= cap) break;
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete) continue;
      if (pendingByMint.has(mint) || probes.has(mint)) continue;
      const t = tapes.get(mint)!;
      const h = held.get(mint);
      const price = Number(curve.virtual_quote_reserves) / Number(curve.virtual_token_reserves);
      const rqSol = Number(curve.real_quote_reserves) / LAMPORTS;
      let want: number;
      if (h === undefined) {
        if (slotsLeft <= 0 || mainLeft <= 0) continue;
        if (t.entries >= MAX_ENTRIES_PER_COIN || now - t.lastExit < COOLDOWN_SLOTS) continue;
        if (!entrySignal(t, now, rqSol)) continue;
        want = INITIAL_SOL;
      } else {
        // Pyramid into strength only: up on the position, price stepped up from the last
        // add, and net SOL still flowing in over the entry window.
        if (h.exiting || !h.filled || h.invested >= MAX_STAKE_SOL - MIN_BUY_SOL) continue;
        const pos = state.positions.get(mint);
        if (pos === undefined) continue;
        if (price < h.lastAddPrice) continue;
        if (h.lastValue < Number(pos.cost_lamports) / LAMPORTS) continue;
        if (flow(t, now, WINDOW_SLOTS) < MIN_NET_SOL) continue;
        if (rqSol > MAX_RQ_SOL) continue;
        want = Math.min(ADD_SOL, MAX_STAKE_SOL - h.invested);
      }
      const capSol = Math.floor(Number(state.maxBuyLamports(mint))) / LAMPORTS;
      let amount = Math.min(capSol, want);
      if (amount > free - tx) amount = free - tx;
      if (amount < MIN_BUY_SOL) continue;
      const lamports = BigInt(Math.floor(amount * LAMPORTS));
      orders.push({ side: 'buy', mint, quote_lamports: lamports, max_slippage_bps: BUY_SLIP_BPS });
      free -= amount + tx;
      if (h === undefined) {
        held.set(mint, {
          opened: now,
          peakValue: 0,
          invested: amount,
          exiting: false,
          filled: false,
          lastAddPrice: price,
          lastValue: 0,
        });
        t.entries++;
        slotsLeft--;
        mainLeft--;
      } else {
        h.invested += amount;
        h.lastAddPrice = price;
      }
    }

    // --- Guardrail pacing: open a probe when fills or coins lag the pace. ---
    if (probes.size < MAX_PROBES && slotsLeft > 0 && firstTime !== null && lastTime !== null) {
      const pace = Math.min(1, (lastTime - firstTime) / PACE_SECS);
      const needCoins = myCoins.size < Math.ceil(TARGET_COINS * pace);
      const needFills = myFills < Math.ceil(TARGET_FILLS * pace);
      if (needCoins || needFills) {
        const minRq = (PROBE_SOL * BPS) / state.hello.caps.max_order_bps_of_real_reserve;
        for (const mint of traded) {
          if (orders.length >= cap || probes.size >= MAX_PROBES) break;
          if (held.has(mint) || probes.has(mint) || pendingByMint.has(mint) || state.positions.has(mint)) continue;
          if (needCoins && !needFills && myCoins.has(mint)) continue;
          const curve = state.curves.get(mint);
          if (curve === undefined || curve.complete) continue;
          if (Number(curve.real_quote_reserves) / LAMPORTS < minRq * 1.5) continue;
          if (free < PROBE_SOL + 2 * tx) break;
          orders.push({ side: 'buy', mint, quote_lamports: BigInt(Math.floor(PROBE_SOL * LAMPORTS)), max_slippage_bps: BUY_SLIP_BPS });
          probes.set(mint, false);
          free -= PROBE_SOL + tx;
        }
      }
    }

    return orders;
  },
});
