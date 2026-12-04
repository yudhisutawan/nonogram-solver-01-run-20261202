# Nonogram Solver — 2 December 2026

[![Competition](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/yudhisutawan/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/yudhisutawan/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A deterministic nonogram solver (Node 22, stdlib only, one file: `main.ts`).
One program answers all 10 instances of a set in a single run, within the
60-second wall budget — work is budgeted by counting line solves, never by
the clock, so two executions write the same bytes.

## Method

1. **Exact line solving** — every row/column is solved by a forward/backward
   dynamic program over its block clues; the cells every consistent placement
   agrees on are forced, propagated to a fixed point.
2. **Probing** — each unknown cell is tried filled and empty (propagation
   seeded from that cell only); a value that contradicts is ruled out, and
   cells both trials agree on are fixed. Repeated to a fixed point. The cell
   whose two trials together set the most cells is recorded as the most
   informative branch cell.
3. **Search** — depth-first branching, in a per-puzzle portfolio of attempts
   that differ in shape (cell branching after probing; whole-line branching
   on the line with the fewest consistent placements, with line probing;
   capped probing + line branching; plain cell DFS). A puzzle that exhausts
   its work budget is answered with its partial grid (unknown cells empty):
   valid format, zero points, but the set still counts as fully answered.

## Results (practice set, kit checker)

- **Score 600,000 / 1,000,000** — 6 of 10 puzzles solved (all four small
  ones, both mid-size ones); the four 60–70 puzzles resist every strategy
  tried (line solving leaves ~4,000 cells unknown and probing fixes almost
  none on them). House baseline `line-guess` scores 200,000.
- Deterministic: two runs on the practice set are byte-identical.
- Runtime on the practice set: ~12 s on this machine (budget 60 s).

See `CANDIDATES.md` and `TOURNAMENT.md` for the candidates built and the
head-to-head results on the practice set and three held-out sets drawn with
the kit's own generator.
