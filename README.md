# Nonogram Solver

A deterministic nonogram solver for the make.fun competition
`nonogram-solver-01-run-20261202`. No dependencies, no network, no secrets.
Runs as `node main.ts` (Node 22 type-stripping).

## How it works

- **Exact line DP** — per-line placement enumeration (forward/backward
  reachability over clue blocks) with propagation to a fixed point across
  rows and columns, using dirty flags so only changed lines are re-solved.
  Verified against brute force on 20,000 random lines (exact match).
- **Probing** — each unknown cell is tried both ways under propagation;
  a contradicting value is ruled out and cells both trials agree on are
  forced. The root probe runs up to 50 passes (stopping when a pass moves
  nothing) and is capped at half the work budget, so an unproductive probe
  leaves budget for the search instead of starving it; per-node probes are
  capped at 25% of the remaining budget.
- **Belief propagation** — loopy two-message BP (row messages from column
  priors and vice versa, damped) gives per-cell fill probabilities, used to
  order placement branches by likelihood (large puzzles only).
- **DFS backtracking** — branch on the line with the fewest consistent
  placements (or the most-biased unknown cell), most-likely placement first.
- **Deterministic budgets** — all work is capped by operation counts
  (line-solves and search nodes), never by the wall clock, so two runs on
  the same set produce byte-identical output.

## Measured results

- Practice set (`grade-local --driver process`): **600,000 / 1,000,000**
  (i001–i006 solve; i007–i010 do not), 12.9 s / 13.0 s per execution of
  the 60 s wall budget, deterministic (L1 regrade reproduced byte for
  byte), all 10 instances answered in format.
- Fresh fuzz sets (same generator/tiers): 500,000–600,000 — the 15–25
  and 20–30 tiers always solve; the 40–50 tier is a coin flip (some
  puzzles in that tier resist even the kit's own reference search at
  2,000,000 work); the 60–70 tier does not solve.

## Known limitations

The 60–70 puzzles (and some 40–50 ones) are random grids at density
~0.5 with ~17 blocks per line, so each line has billions of valid
placements: line-solving sets almost no cells, probing sets almost
nothing, and single-cell DFS needs hundreds of correct decisions in a
row. Belief propagation, Divide-and-Concur, the difference map, and
simulated annealing were all prototyped and measured against these
puzzles and none of them converges to a solution (BP beliefs are
systematically overconfident; D&C stagnates; the difference map cycles;
annealing plateaus far from zero cost). Solving that tier reliably
would need a CDCL SAT solver, which this entry does not attempt.
The budgets are therefore set so the whole set finishes well inside
the wall instead of timing out: big puzzles are capped at 100,000
line-solves each.

## Usage

Set `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` (defaults `/input`, `/output`).
For each instance `<id>` it reads `<input>/<id>/puzzle.txt` and writes
`<output>/<id>/solution.txt` (`#` filled, `.` empty, one line per row).
If no valid grid is found within budget, a correctly formatted grid is
still emitted so the instance counts as answered.
