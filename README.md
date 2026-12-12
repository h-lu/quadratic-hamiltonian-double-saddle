# Two limit cycles in quadratic perturbations of cubic Hamiltonians

Research manuscript by Haibo Lu.

- [Read the 28-page manuscript](output/pdf/two-cycles.pdf)
- [LaTeX source](two-cycles.tex)
- [Download the original reproduction bundle](reproduction.zip)
- [Verification notes](global-verification.md)

## Scope

The manuscript studies real quadratic perturbations of cubic Hamiltonian systems. Theorem 1.1 concerns a finite Hamiltonian two-saddle loop and its closed period annulus. Theorem 1.2 gives a whole-plane upper bound of two for base Hamiltonians with four distinct complex critical points and exactly three critical values; the bound is attained when the base field has a real center. The whole-plane result is not a bound for arbitrary quadratic systems, nor a statement for all degenerate base fields.

## Reproduce the checks

Use Python 3 and the versions in `requirements.txt`. Run from the repository root:

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
sha256sum -c SHA256SUMS
python3 -B verify_global.py
python3 -B verify.py
python3 -B verify_hyperbolic.py
```

The scripts check algebraic identities and interval certificates for the exhibit; they do not replace the analytical proof of the upper bound.

To rebuild the manuscript, use a TeX Live installation with `latexmk`, AMS-LaTeX, Latin Modern and TikZ:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build two-cycles.tex
```
