# Correspondence between Paper Theorem 1.1 and Lean 4 Formalization

- **Source manuscript**: *Pairs of limit cycles near quadratic Hamiltonian two-saddle loops* (Zenodo v3, DOI `10.5281/zenodo.25148458`, 59 pp. A4, [paper PDF](../two-saddle-pairs.pdf)).
- **Toolchain & Dependencies**:
  - Lean: `leanprover/lean4:v4.36.0` (`lean-toolchain`)
  - Package: `TwoSaddlePairs` (`lakefile.toml`, `relaxedAutoImplicit = false`, `pp.unicode.fun = true`)
  - Mathlib: `mathlib4` revision `v4.36.0`
- **Main Lean entry point**: `TwoSaddlePairs.theorem_1_1` in `TwoSaddlePairs/Main.lean` (re-exported via `TwoSaddlePairs.lean`).

---

## 1. Theorem Statement Correspondence (`\label{th:main}`)

```lean
theorem theorem_1_1 (H : CubicPoly) (hK : ∃ K₀, IsTwoSaddleLoop H.hamField K₀) :
    (∃ U ∈ 𝓝 H.hamField, ∀ X ∈ U,
      totalLimitCycleMultiplicity X ≤ 2 ∧
      ∀ Γ₁ Γ₂, IsLimitCycle X Γ₁ → IsLimitCycle X Γ₂ → Γ₁ ≠ Γ₂ →
        IsHyperbolic X Γ₁ ∧ IsHyperbolic X Γ₂ ∧
        ((IsAttracting X Γ₁ ∧ IsRepelling X Γ₂) ∨
         (IsRepelling X Γ₁ ∧ IsAttracting X Γ₂))) ∧
    (∀ L, IsTwoSaddleLoop H.hamField L →
      HasCyclicity H.hamField L 2 ∧
      HasCyclicity H.hamField (closedPeriodAnnulus H.hamField L) 2)
```

| Paper element (Theorem 1.1 / `\label{th:main}`) | Lean 4 counterpart | Location |
|---|---|---|
| Quadratic vector field space `X` (`\mathbb{R}^2`, `deg ≤ 2`) with Euclidean/coefficient topology | `QuadField` (`12` real polynomial coefficients, homeomorphic to `Fin 12 → ℝ` via `QuadField.toFinCLE`) | `TwoSaddlePairs/Defs.lean` |
| Cubic polynomial `H(x,y)` and Hamiltonian vector field `X_H = (H_y, -H_x)` | `CubicPoly` and `H.hamField : QuadField` (`c00..c03`) | `TwoSaddlePairs/Defs.lean` |
| Hypothesis: `X_H` has a finite two-saddle loop (two distinct hyperbolic saddles connected by two heteroclinic orbits forming a simple closed curve) | `hK : ∃ K₀, IsTwoSaddleLoop H.hamField K₀` (`TwoSaddlePairs.IsTwoSaddleLoop`) | `TwoSaddlePairs/Defs.lean` |
| Neighborhood `U` of `X_H` in quadratic coefficient space | `∃ U ∈ 𝓝 H.hamField` | `TwoSaddlePairs/Main.lean` |
| Limit cycle `Γ` (isolated periodic orbit in `ℝ²`, not restricted to a fixed ball) | `IsLimitCycle X Γ` (`IsPeriodicOrbit X Γ` together with isolation from other periodic orbits) | `TwoSaddlePairs/Defs.lean` |
| Multiplicity of a limit cycle (order of first nonvanishing derivative of the Poincaré return map, including non-hyperbolic cycles) and total multiplicity across the entire plane `ℝ²` | `limitCycleMultiplicity X Γ : ℕ∞`, `totalLimitCycleMultiplicity X : ℕ∞` (`iSup` over finite sets of distinct limit cycles in `ℝ²`; proven equal to Poincaré return-map multiplicity in `limitCycleMultiplicity_eq_returnMultiplicity`) | `TwoSaddlePairs/Defs.lean`, `TwoSaddlePairs/Poincare.lean` |
| Conclusion 1a: total multiplicity of all limit cycles in `ℝ²` is at most `2` (including sequences potentially escaping to infinity) | `totalLimitCycleMultiplicity X ≤ 2` | `TwoSaddlePairs/PlaneBound.lean`, `TwoSaddlePairs/Main.lean` |
| Conclusion 1b: if `X ∈ U` has two distinct limit cycles `Γ₁ ≠ Γ₂`, both are hyperbolic, one attracting and one repelling | `IsHyperbolic X Γ₁ ∧ IsHyperbolic X Γ₂ ∧ ((IsAttracting X Γ₁ ∧ IsRepelling X Γ₂) ∨ (IsRepelling X Γ₁ ∧ IsAttracting X Γ₂))` (`floquetMultiplier`, `IsHyperbolic`, `IsAttracting`, `IsRepelling`) | `TwoSaddlePairs/Defs.lean`, `TwoSaddlePairs/PlaneBound.lean` |
| Finite two-saddle loop `L` and its closed period annulus `Ā` | `L : Set (ℝ × ℝ)` with `IsTwoSaddleLoop H.hamField L`, `periodAnnulus H.hamField L`, `closedPeriodAnnulus H.hamField L` (`closure (periodAnnulus H.hamField L)`) | `TwoSaddlePairs/Defs.lean` |
| Conclusion 2: exact cyclicity `2` of both `L` and `closedPeriodAnnulus H.hamField L` (bounded above by `2`, and for every neighborhood `V ∈ 𝓝ˢ K` and `U ∈ 𝓝 X_H` there exists `X ∈ U` with `2` limit cycles contained in `V`) | `HasCyclicity H.hamField L 2 ∧ HasCyclicity H.hamField (closedPeriodAnnulus H.hamField L) 2` (`HasCyclicity`, `HasCyclicityAtMost`) | `TwoSaddlePairs/Defs.lean`, `TwoSaddlePairs/Cyclicity.lean` |

---

## 2. Module Dependency Chain and Proof Structure

1. **`TwoSaddlePairs/Defs.lean`**: Core definitions for quadratic vector fields (`QuadField`), cubic Hamiltonians (`CubicPoly`), periodic orbits, Poincaré/Floquet multiplicity (`IsLimitCycle`, `floquetMultiplier`, `limitCycleMultiplicity`, `totalLimitCycleMultiplicity`), hyperbolicity/stability (`IsHyperbolic`, `IsAttracting`, `IsRepelling`), two-saddle loops (`IsTwoSaddleLoop`), closed period annulus (`periodAnnulus`, `closedPeriodAnnulus`), cyclicity (`HasCyclicityAtMost`, `HasCyclicity`), and pushforward invariance under affine + positive time-scaling equivalences.
2. **`TwoSaddlePairs/Flow.lean`**: ODE solution existence/uniqueness, continuous dependence, variational equations, and Dulac/Bendixson helper infrastructure.
3. **`TwoSaddlePairs/Poincare.lean`**: Poincaré return maps, `limitCycleMultiplicity_eq_returnMultiplicity`, `one_le_limitCycleMultiplicity`, `isHyperbolic_iff_limitCycleMultiplicity_eq_one`, and Floquet multiplier sign/stability lemmas.
4. **`TwoSaddlePairs/NormalForm.lean`**: Affine + time-rescaling normal form (`base_normal_form`, `nearby_normal_form`, `baseCubic`, `baseLoop`, `closedPeriodAnnulus_baseCubic`, `normalField`, `NormalParams`) reducing any finite quadratic two-saddle loop and nearby perturbations to normal-form coordinates.
5. **`TwoSaddlePairs/Curvature.lean`**: Real-analytic curvature/monotonicity estimates (`div_sqrt_monotone` / Chebyshev-system structure for Abelian integrals and ratio functions).
6. **`TwoSaddlePairs/Lienard.lean`**: Blown-up Liénard transformation (`LienardParams`, `wellLienard`, `WellRootData`, `SingleOval`), root-interval bounds (`available_well_root_structure`, `available_well_root_structure_fin`), non-existence on unavailable sides (`unavailable_side_no_periodicOrbit`), and energy/branch limits (`lem_limits`).
7. **`TwoSaddlePairs/BelowBoundary.lean`**: Below-boundary Abelian-integral / Melnikov limits (`well_distant_limits`, `mRatio`, `m_lin_at_most_two_zeros`, `m_lin_secant_two_simple_zeros`, `not_isLimitCycle_of_ABC_zero`).
8. **`TwoSaddlePairs/MelnikovReturn.lean`**: Regular (`Q_reg`) and center (`Q_ctr`) return maps below the boundary (`lem_mult_simple_exists`, `below_boundary_stability_sign`, `boundary_area_limits`).
9. **`TwoSaddlePairs/InnerPassage.lean`**: Saddle/corner passage analysis near the loop (`eq:F`..`eq:timebounds`).
10. **`TwoSaddlePairs/Matching.lean`**: Inner/outer matching (`Δ`, `lem_two`, `exists_outerDomMem_nhds`).
11. **`TwoSaddlePairs/BoundaryPassage.lean`** & **`TwoSaddlePairs/BoundaryPassageCase2.lean`**: Boundary passage slope estimates (`prop:slope`, `lem:local`) and exclusion of `≥ 3` boundary limit cycles.
12. **`TwoSaddlePairs/PlaneBound.lean`**: Global plane upper bound across both wells (`normalField_plane_bound`, `hamField_plane_bound`) combining below-boundary, center, boundary, and distant-orbit regimes (including escaping sequences and non-hyperbolic multiplicity).
13. **`TwoSaddlePairs/Cyclicity.lean`**: Upper cyclicity bound from `hamField_plane_bound` (`hasCyclicityAtMost_two_of_plane_bound`) and constructive secant perturbation realizing two distinct hyperbolic limit cycles converging to `baseLoop b₀ c₀` in `ℝ²` (`baseLoop_not_hasCyclicityAtMost_one`, `hamField_hasCyclicity_two`).
14. **`TwoSaddlePairs/Main.lean`** & **`TwoSaddlePairs.lean`**: Final assembly and export of `TwoSaddlePairs.theorem_1_1`.

---

## 3. Reproduction & Verification Commands

```bash
lake build
lake env lean Verify.lean
rg -n "\b(sorry|admit|axiom)\b" TwoSaddlePairs/ TwoSaddlePairs.lean Verify.lean
```

- `lake build` compiles the entire `TwoSaddlePairs` library cleanly.
- `lake env lean Verify.lean` type-checks `@TwoSaddlePairs.theorem_1_1` and prints only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
