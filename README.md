# Which Optimizations of a Stochastic Program Can Interact?

Code and Lean mechanization for a final project in COMPSCI 2520 (Future of Programming), Harvard University.

The project defines a family H of sets of rewrite sites on the text of a loop-free program, and proves that H
is sound (a set outside H has an interaction of zero under every model) and, for linear programs, complete.

- `lean/`: the Lean 4 mechanization of both theorems. Build with `lake build` from that directory.
- `experiments/`: the static analysis that computes H, an exact inference engine, and the measurement reported
  in the Limitations section of the paper. Run `python decomposition.py 1000 2` from that directory; saved
  outputs are in `experiments/results/`.
- `paper/example_check.py`: recomputes Figure 1 of the paper. Run it from the repository root.

The Python code needs Python 3.12 and the standard library only.
