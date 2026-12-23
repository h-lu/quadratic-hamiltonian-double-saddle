module

public import TwoSaddlePairs.Cyclicity

@[expose] public section

/-!
# Main Theorem (Theorem 1.1)

Assembles `TwoSaddlePairs.theorem_1_1` corresponding to Theorem 1.1 (`\label{th:main}`)
of *Pairs of limit cycles near quadratic Hamiltonian two-saddle loops*
(Zenodo v3, DOI `10.5281/zenodo.25148458`).
-/

noncomputable section

open Topology

namespace TwoSaddlePairs

/-- **Theorem 1.1** (`\label{th:main}`):
For every quadratic Hamiltonian system `(H.hamField)` exhibiting at least one finite
two-saddle loop `K₀`:
1. There exists a neighborhood `U` of `H.hamField` in the space of quadratic vector fields
   such that every `X ∈ U` has total limit cycle multiplicity at most `2` across the entire
   plane `ℝ²`, and whenever `X` has two distinct limit cycles `Γ₁ ≠ Γ₂`, both are hyperbolic,
   one attracting and one repelling.
2. Every finite two-saddle loop `L` of `H.hamField` and its closed period annulus
   `closedPeriodAnnulus H.hamField L` both have cyclicity exactly `2`. -/
theorem theorem_1_1 (H : CubicPoly) (hK : ∃ K₀, IsTwoSaddleLoop H.hamField K₀) :
    (∃ U ∈ 𝓝 H.hamField, ∀ X ∈ U,
      totalLimitCycleMultiplicity X ≤ 2 ∧
      ∀ Γ₁ Γ₂, IsLimitCycle X Γ₁ → IsLimitCycle X Γ₂ → Γ₁ ≠ Γ₂ →
        IsHyperbolic X Γ₁ ∧ IsHyperbolic X Γ₂ ∧
        ((IsAttracting X Γ₁ ∧ IsRepelling X Γ₂) ∨
         (IsRepelling X Γ₁ ∧ IsAttracting X Γ₂))) ∧
    (∀ L, IsTwoSaddleLoop H.hamField L →
      HasCyclicity H.hamField L 2 ∧
      HasCyclicity H.hamField (closedPeriodAnnulus H.hamField L) 2) :=
  ⟨hamField_plane_bound H hK, fun L hL => hamField_hasCyclicity_two H L hL⟩

end TwoSaddlePairs
