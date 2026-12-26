# Monadic Choreographies

Everything in this repo was written primarily by Claude so that I (Joe) could read it. I found it useful, but it's not human-written or intended to be published.

The goal of this project is to design choreographic languages in style where the correspondence between a choreography and its projection is exact: each step of the choreography corresponds to one step of the projected network, and the network reached is the projection of the choreography reached.

The languages use a monadic style, where a choreography is a sequence of actions that each return a value. This style allows us to support conditionals, recursion, and higher-order functions, and keeps the proofs short.

## Contents

- `tex/` has the paper. It develops five languages, proves that endpoint projection is a strong bisimulation for each one, and compares them with prior work. `extra.tex` is the comparison chapter, and `main.tex` has the rest.
- `lean/` has a Lean formalization of the minimal higher-order language in Chapter 5. The languages in the other chapters are not formalized. See [`lean/README.md`](lean/README.md) for the order to read the files.
- `koc/` has a separate document about knowledge of choice. Chapter 1 has examples where multicast needs more messages than select and merge, or can't express the program at all. Chapter 2 has a smaller higher-order language that expresses all of the examples. `koc/lean/` has a Lean formalization of that language.

## Building

To build the paper:

```
cd tex
latexmk -pdf main.tex
```

To check the proofs, install Lean 4 (via [elan](https://github.com/leanprover/elan)) and run:

```
cd lean
lake build
```
