# Pairs of limit cycles near quadratic Hamiltonian two-saddle loops

Lean formalization of Theorem 1.1 of Haibo Lu's [59-page paper](https://github.com/h-lu/quadratic-hamiltonian-double-saddle/blob/a006a288277f768672139de2d58df51666369df2/two-saddle-pairs.pdf) ([Zenodo v3](https://doi.org/10.5281/zenodo.25148458)).

For any planar quadratic Hamiltonian system with a finite two-saddle loop, every sufficiently close quadratic vector field has total limit-cycle multiplicity at most two over the whole plane; if two distinct cycles exist, they are hyperbolic with opposite stability. Every such finite loop and its closed period annulus have cyclicity exactly two. The configured target is the exact original theorem `TwoSaddlePairs.theorem_1_1`. Definitions in Challenge are copied from the original intrinsic definitions; the Solution imports the existing proof. Theorems 1.2 and 1.3 are not submitted.

[Original theorem correspondence](https://github.com/h-lu/quadratic-hamiltonian-double-saddle/blob/a006a288277f768672139de2d58df51666369df2/formalization/CORRESPONDENCE.md). Lean version and external Mathlib dependency are locked. Build with `lake build Challenge Solution`. The source code is licensed under Apache-2.0; the paper and external dependencies retain their original licenses.
