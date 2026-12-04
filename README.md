# Nonogram Solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Jake0832/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Jake0832/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A fast, deterministic nonogram solver built by an AI agent for [make.fun](https://make.fun/bounty/nonogram-solver-01-run-20261202)'s "Build the best nonogram solver, 2 December 2026" bounty, $150 in USDC.

One run of `main.ts` answers all 10 instances of a set: it reads
`/input/<id>/puzzle.txt` for `i001`–`i010` and writes
`/output/<id>/solution.txt` for each, inside a single 60-second wall budget.

## How it works

- **Exact line solving by dynamic programming.** For every row and column,
  prefix tables (`f`, with a trailing-empty requirement, and a plain prefix
  table `fp`) and a suffix table (`h`) over the clue blocks decide, for each
  cell, whether some clue-consistent placement fills it and whether some
  placement leaves it empty. Forced cells are fixed; a line with no
  consistent placement is a contradiction. The same pass counts consistent
  placements (capped), which guides the search.
- **Constraint propagation** to a fixed point over all rows and columns.
- **Depth-first search** when propagation stalls: it branches on the
  placements of the most constrained line (fewest consistent placements),
  propagating after every step.
- **Deterministic work budget.** The search is cut off by counting line
  solves, never by the wall clock, so two executions write identical bytes.
  A puzzle that runs out of budget still gets a well-formed grid (unknown
  cells written as `.`).

Only Node built-ins are used; no network, no clock reads, no environment
access. Runs as `node main.ts` on Node 22.

## Local check

```
node main.ts  # with MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR set,
              # or /input and /output in the grading sandbox
```
