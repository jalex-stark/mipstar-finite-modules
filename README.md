# MIP\* = RE via finite modules

A Lean 4 proof that MIP\* = RE for two provers and one round, by a route that uses no
game compression, introspection, low-degree tests or PCPs.

The argument is explained in the paper
[*A halting reduction for nonlocal games via finite modules*](paper/main.pdf). Its Appendix A
matches each result with the Lean declarations.

[`Statements.lean`](Statements.lean) contains the main theorems, written out.

| Theorem | Content |
|---|---|
| `halting_reduction` | A computable map from programs to finite games. If the program halts on 0, a finite-dimensional strategy wins with probability 1. Otherwise the quantum value is at most 1/2. |
| `efficient_verifier` | The same gap for one two-prover, one-round verifier with polynomial-time sampling and decision, reading the program in binary. |
| `mipstar_eq_re` | A language has such a verifier, with values 1 and at most 1/2, if and only if it is recursively enumerable. |

They have no hypotheses beyond those shown and use only Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Checking it

You need [elan](https://github.com/leanprover/elan). The Lean and Mathlib versions are pinned.

```sh
lake exe cache get     # prebuilt Mathlib
lake build             # builds everything and checks the axioms
scripts/check.sh       # also sends every declaration used through the kernel again
```

The last step needs about 9 GB of memory. To limit parallelism in the build set `LEAN_NUM_THREADS`.

## What to read

To trust the theorems you need to agree with their statements. These definitions are used:

* games, strategies and values: `LeanMipstar/Game/Defs.lean`. `CGame` is a finite game
  given by natural-number weights and a list of winning tuples.
* verifiers: `Protocol` in `LeanMipstar/Language/Protocol.lean`.
* polynomial time: `PolyTime` in `LeanMipstar/Machine/PolyDefs.lean`, on the machine model of
  `LeanMipstar/Machine/Basic.lean`.
* programs and recursive enumerability: `Nat.Partrec.Code`, `Computable` and `REPred` from Mathlib.

## Layout

* `FiniteModules/`: the argument itself. The endpoints are `Unconditional.lean` and `Efficient.lean`.
  `Main.lean` proves the reduction in a second way, from four published theorems taken as
  hypotheses. The main theorems do not use it.
* `Support/`: the clock algebra, the comparison games, and the recovery of a module from
  approximate solutions.
* `Internality/`: the theorem of Alekseev, Liu and Thom on internality of relative commutants, for matrices.
* `paper/`: the paper and its LaTeX source.
* `LeanMipstar/`: games, quantum information, the anchored parallel repetition theorem of
  Bavarian, Vidick and Yuen, polynomial-time machines and the enumeration of strategies. These are the
  parts needed here of a larger project which also contains a proof of MIP\* = RE by compression.
  That proof is not included. Labels such as `\label{def:mipstar}` in comments refer to
  the source of [arXiv:2001.04383](https://arxiv.org/abs/2001.04383).

## Credits and license

The files in `Internality/`, and the matrix lemmas in `Support/` marked with a Gao–Yu–Zhi header,
are ported to Lean 4.28 from the
[formalization](https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization)
accompanying Gao, Yu and Zhi, [arXiv:2612.09484](https://arxiv.org/abs/2612.09484), at revision
`714041680d5a7125d0f475d63241e433fce65713`. They remain under the MIT license in
[`licenses/ThomGame-MIT.txt`](licenses/ThomGame-MIT.txt), which their owner added to the repository
shortly after that revision.

Everything else is dedicated to the public domain under [CC0 1.0](LICENSE).

The mathematical argument and the formalization were produced with the assistance of AI systems.
No expert has reviewed them independently yet.
