# Pairs of Limit Cycles near Quadratic Hamiltonian Two-Saddle Loops

[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25148458.svg)](https://doi.org/10.5281/zenodo.25148458)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-3951a3)](#lean-formalization)
[![Lean verification](https://github.com/h-lu/quadratic-hamiltonian-double-saddle/actions/workflows/lean.yml/badge.svg?branch=lean-theorem-1.1)](https://github.com/h-lu/quadratic-hamiltonian-double-saddle/actions/workflows/lean.yml)

**Haibo Lu · Shanghai Institute of Technology**  
[Read the paper (PDF)](two-saddle-pairs.pdf) · [Reproducibility materials](#reproduce-the-checks)

**Version 3** clarifies single-cycle realization versus two-cycle coexistence and quantifies the nonuniform effect of the inverse moment near the two loops. The theorems, proofs, and verification code are unchanged from [version 2](https://doi.org/10.5281/zenodo.25144829).

## What the paper proves

A small quadratic perturbation of a quadratic Hamiltonian field with a finite two-saddle loop has at most two limit cycles in the whole plane, counted with multiplicity. Two distinct cycles have opposite stability. The paper then asks a sharper question: **if both cycles exist in the same perturbed field, where can they come from together?**

- **Which pairs can occur.** The classification distinguishes nested cycles from cycles in separate nests and tracks their limiting levels: a center, a regular oval, a finite loop, or the region of a focus arriving from infinity.
- **How to realize them.** The paper constructs perturbations that place both cycles simultaneously. In suitable two-parameter families, their positions provide coordinates on a triangle for nested cycles and a square for cycles in separate nests.
- **Why the perturbation path matters.** Smooth curves, analytic arcs, and straight lines in parameter space give different lists. On an arc analytic at the base, a cycle approaching a finite two-saddle loop rules out a second cycle.

## Main idea

A bound on each loop or annulus in isolation cannot decide which two cycles coexist. The proof studies both cycles in the same perturbed field: it couples the return conditions on the available sides and includes the rescaled return near infinity. The simultaneous placement constructions then show which allowed pairs are attained.

## Lean formalization

[Theorem 1.1 of the v3 paper](two-saddle-pairs.pdf) is formalized in Lean 4 as
[`TwoSaddlePairs.theorem_1_1`](formalization/TwoSaddlePairs/Main.lean).
The proof covers the bound of two limit cycles in the whole plane counted with
multiplicities, opposite stability of two distinct cycles, and exact cyclicity two
of each two-saddle loop and its closed period annulus. Theorems 1.2 and 1.3
are not part of this formalization.

- [Source and theorem correspondence](formalization/CORRESPONDENCE.md)
- [Tagged Lean snapshot](https://github.com/h-lu/quadratic-hamiltonian-double-saddle/tree/lean-thm1.1-v1.0.0)
- [Palomar Registry · PALOMAR-2026-12-24-000021 (v1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000021&version=1): formally registered verification of Theorem 1.1.

With [Elan](https://github.com/leanprover/elan) installed, run:

```sh
cd formalization
lake exe cache get
./check.sh
```

The script builds the package, replays the proof with `leanchecker --fresh`,
and checks the theorem and four independent checks against Lean's standard
axioms (`propext`, `Classical.choice`, and `Quot.sound`). The Lean and Mathlib
versions are pinned. This check is separate from the numerical certificates below.

## Reproduce the checks

All verification materials are in [`reproduction/`](reproduction/). The paper PDF and its self-contained LaTeX source are at the repository root.

The [runnable Python script](reproduction/two_saddle_checks.py) contains all the inputs. It is byte-for-byte identical to the [text attachment](reproduction/two-saddle-checks.txt) embedded in the PDF. See the [reference output](reproduction/reproduction-output.txt) and [pinned dependencies](reproduction/requirements.txt). It checks algebraic identities, validates pairs of hyperbolic cycles in 20 concrete quadratic fields using interval arithmetic, and checks five threshold brackets. The paper gives the analytic proofs of the neighborhood and asymptotic statements.

```sh
python -m pip install -r reproduction/requirements.txt
python reproduction/two_saddle_checks.py
```

The reference environment is Python 3.14.4. For a single group of checks, append `algebra`, `returns`, or `integrals`. To rebuild the paper from its self-contained [LaTeX source](two-saddle-pairs.tex), run `latexmk -pdf two-saddle-pairs.tex`.

## Cite

Haibo Lu (2026), *Pairs of Limit Cycles near Quadratic Hamiltonian Two-Saddle Loops*, Zenodo, [version 3](https://doi.org/10.5281/zenodo.25148458) · [GitHub snapshot v2.0.1](https://github.com/h-lu/quadratic-hamiltonian-double-saddle/tree/v2.0.1).

The [all-versions DOI](https://doi.org/10.5281/zenodo.25138280) points to the latest version.

## License

The original Lean formalization code is licensed under [Apache-2.0](LICENSE). See the [license scope](LICENSE-SCOPE.md) for the explicit grant covering the historical infrastructure modules and the distinction from the paper and third-party dependencies.
