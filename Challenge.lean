module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Connected.Basic

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace TwoSaddlePairs

def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The space `𝒬 = ℝ¹²` of real planar quadratic vector fields of degree at most two. -/
structure QuadField where
  p00 : ℝ
  p10 : ℝ
  p01 : ℝ
  p20 : ℝ
  p11 : ℝ
  p02 : ℝ
  q00 : ℝ
  q10 : ℝ
  q01 : ℝ
  q20 : ℝ
  q11 : ℝ
  q02 : ℝ

/-- Fieldwise extensionality, with no module-private generated matcher. -/
@[ext] protected theorem QuadField.ext {x y : QuadField}
    (p00 : x.p00 = y.p00)
    (p10 : x.p10 = y.p10)
    (p01 : x.p01 = y.p01)
    (p20 : x.p20 = y.p20)
    (p11 : x.p11 = y.p11)
    (p02 : x.p02 = y.p02)
    (q00 : x.q00 = y.q00)
    (q10 : x.q10 = y.q10)
    (q01 : x.q01 = y.q01)
    (q20 : x.q20 = y.q20)
    (q11 : x.q11 = y.q11)
    (q02 : x.q02 = y.q02)
    : x = y := by
  cases x
  cases y
  simp_all

namespace QuadField

instance : Zero QuadField where
  zero := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

instance : Add QuadField where
  add X Y := ⟨X.p00 + Y.p00, X.p10 + Y.p10, X.p01 + Y.p01, X.p20 + Y.p20, X.p11 + Y.p11, X.p02 + Y.p02,
    X.q00 + Y.q00, X.q10 + Y.q10, X.q01 + Y.q01, X.q20 + Y.q20, X.q11 + Y.q11, X.q02 + Y.q02⟩

instance : Neg QuadField where
  neg X := ⟨-X.p00, -X.p10, -X.p01, -X.p20, -X.p11, -X.p02,
    -X.q00, -X.q10, -X.q01, -X.q20, -X.q11, -X.q02⟩

instance : Sub QuadField where
  sub X Y := ⟨X.p00 - Y.p00, X.p10 - Y.p10, X.p01 - Y.p01, X.p20 - Y.p20, X.p11 - Y.p11, X.p02 - Y.p02,
    X.q00 - Y.q00, X.q10 - Y.q10, X.q01 - Y.q01, X.q20 - Y.q20, X.q11 - Y.q11, X.q02 - Y.q02⟩

instance : SMul ℝ QuadField where
  smul c X := ⟨c * X.p00, c * X.p10, c * X.p01, c * X.p20, c * X.p11, c * X.p02,
    c * X.q00, c * X.q10, c * X.q01, c * X.q20, c * X.q11, c * X.q02⟩

instance : AddCommGroup QuadField where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ QuadField where
  one_smul a := by ext <;> exact one_mul _
  mul_smul r s a := by ext <;> exact mul_assoc _ _ _
  smul_zero r := by ext <;> exact mul_zero _
  smul_add r a b := by ext <;> exact mul_add _ _ _
  add_smul r s a := by ext <;> exact add_mul _ _ _
  zero_smul a := by ext <;> exact zero_mul _

/-- Linear equivalence between `QuadField` and `Fin 12 → ℝ`. -/
def toFin : QuadField ≃ₗ[ℝ] (Fin 12 → ℝ) where
  toFun X := ![X.p00, X.p10, X.p01, X.p20, X.p11, X.p02,
    X.q00, X.q10, X.q01, X.q20, X.q11, X.q02]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11⟩
  left_inv X := by cases X; rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' X Y := by
    ext i
    fin_cases i <;> rfl
  map_smul' c X := by
    ext i
    fin_cases i <;> rfl

instance : NormedAddCommGroup QuadField :=
  NormedAddCommGroup.induced QuadField (Fin 12 → ℝ) toFin.toAddMonoidHom toFin.injective

instance : NormedSpace ℝ QuadField :=
  NormedSpace.induced ℝ QuadField (Fin 12 → ℝ) toFin.toLinearMap

instance : FiniteDimensional ℝ QuadField :=
  FiniteDimensional.of_injective toFin.toLinearMap toFin.injective

instance : CompleteSpace QuadField :=
  FiniteDimensional.completeSpace ℝ QuadField

/-- Continuous linear equivalence between `QuadField` and `Fin 12 → ℝ`. -/
def toFinCLE : QuadField ≃L[ℝ] (Fin 12 → ℝ) :=
  toFin.toContinuousLinearEquiv

/-- Evaluation of a quadratic vector field at `(x, y) : ℝ × ℝ`. -/
def eval (X : QuadField) (p : ℝ × ℝ) : ℝ × ℝ :=
  (X.p00 + X.p10 * p.1 + X.p01 * p.2 + X.p20 * p.1 ^ 2 + X.p11 * p.1 * p.2 + X.p02 * p.2 ^ 2,
   X.q00 + X.q10 * p.1 + X.q01 * p.2 + X.q20 * p.1 ^ 2 + X.q11 * p.1 * p.2 + X.q02 * p.2 ^ 2)

/-- Jacobian matrix of `X` at `p = (x, y)`. -/
def jacobian (X : QuadField) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![X.p10 + 2 * X.p20 * p.1 + X.p11 * p.2, X.p01 + X.p11 * p.1 + 2 * X.p02 * p.2;
     X.q10 + 2 * X.q20 * p.1 + X.q11 * p.2, X.q01 + X.q11 * p.1 + 2 * X.q02 * p.2]

end QuadField

/-- A real cubic polynomial `H(x, y)`. -/
structure CubicPoly where
  c00 : ℝ
  c10 : ℝ
  c01 : ℝ
  c20 : ℝ
  c11 : ℝ
  c02 : ℝ
  c30 : ℝ
  c21 : ℝ
  c12 : ℝ
  c03 : ℝ

/-- Fieldwise extensionality, with no module-private generated matcher. -/
@[ext] protected theorem CubicPoly.ext {x y : CubicPoly}
    (c00 : x.c00 = y.c00)
    (c10 : x.c10 = y.c10)
    (c01 : x.c01 = y.c01)
    (c20 : x.c20 = y.c20)
    (c11 : x.c11 = y.c11)
    (c02 : x.c02 = y.c02)
    (c30 : x.c30 = y.c30)
    (c21 : x.c21 = y.c21)
    (c12 : x.c12 = y.c12)
    (c03 : x.c03 = y.c03)
    : x = y := by
  cases x
  cases y
  simp_all

namespace CubicPoly

/-- Evaluation of `H` at `(x, y)`. -/
def eval (H : CubicPoly) (p : ℝ × ℝ) : ℝ :=
  H.c00 + H.c10 * p.1 + H.c01 * p.2 +
  H.c20 * p.1 ^ 2 + H.c11 * p.1 * p.2 + H.c02 * p.2 ^ 2 +
  H.c30 * p.1 ^ 3 + H.c21 * p.1 ^ 2 * p.2 + H.c12 * p.1 * p.2 ^ 2 + H.c03 * p.2 ^ 3

/-- Partial derivative `H_x` at `(x, y)`. -/
def dx (H : CubicPoly) (p : ℝ × ℝ) : ℝ :=
  H.c10 + 2 * H.c20 * p.1 + H.c11 * p.2 +
  3 * H.c30 * p.1 ^ 2 + 2 * H.c21 * p.1 * p.2 + H.c12 * p.2 ^ 2

/-- Partial derivative `H_y` at `(x, y)`. -/
def dy (H : CubicPoly) (p : ℝ × ℝ) : ℝ :=
  H.c01 + H.c11 * p.1 + 2 * H.c02 * p.2 +
  H.c21 * p.1 ^ 2 + 2 * H.c12 * p.1 * p.2 + 3 * H.c03 * p.2 ^ 2

/-- Hamiltonian vector field `X_H = (H_y, -H_x)` as an element of `QuadField`. -/
def hamField (H : CubicPoly) : QuadField where
  p00 := H.c01
  p10 := H.c11
  p01 := 2 * H.c02
  p20 := H.c21
  p11 := 2 * H.c12
  p02 := 3 * H.c03
  q00 := -H.c10
  q10 := -2 * H.c20
  q01 := -H.c11
  q20 := -3 * H.c30
  q11 := -2 * H.c21
  q02 := -H.c12

end CubicPoly

export CubicPoly (hamField)

/-! ## Integral curves, periodic orbits, and minimal period -/

/-- `γ` is an integral curve of `X` on `s ⊆ ℝ`. -/
def IsIntegralCurveOn (X : QuadField) (γ : ℝ → ℝ × ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt γ (X.eval (γ t)) t

/-- `Γ` is a periodic orbit (non-equilibrium closed trajectory) of `X`. -/
def IsPeriodicOrbit (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ, ∃ T > 0,
    (∀ t, HasDerivAt γ (X.eval (γ t)) t) ∧
    (∀ t, γ (t + T) = γ t) ∧
    Γ = Set.range γ ∧
    (∃ t, γ t ≠ γ 0)

/-- `T₀ > 0` is the minimal positive period of a parametrization `γ` of `Γ`. -/
def IsMinimalPeriodParam (X : QuadField) (Γ : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) (T₀ : ℝ) : Prop :=
  0 < T₀ ∧
  (∀ t, HasDerivAt γ (X.eval (γ t)) t) ∧
  (∀ t, γ (t + T₀) = γ t) ∧
  Γ = Set.range γ ∧
  (∃ t, γ t ≠ γ 0) ∧
  (∀ T > 0, (∀ t, γ (t + T) = γ t) → T₀ ≤ T)

/-- `Γ` is a limit cycle (an isolated periodic orbit) of `X`. -/
def IsLimitCycle (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit X Γ ∧ ∃ W ∈ 𝓝ˢ Γ, ∀ Γ', IsPeriodicOrbit X Γ' → Γ' ⊆ W → Γ' = Γ

/-- `P` is a smooth first-return map for `Γ` on a transverse section `p₀ + s • n`. -/
def IsFirstReturnMap (X : QuadField) (Γ : Set (ℝ × ℝ)) (p₀ n : ℝ × ℝ) (T₀ : ℝ)
    (P τ : ℝ → ℝ) (δ : ℝ) : Prop :=
  p₀ ∈ Γ ∧
  (∃ γ, γ 0 = p₀ ∧ IsMinimalPeriodParam X Γ γ T₀) ∧
  det2 (X.eval p₀) n ≠ 0 ∧
  0 < δ ∧
  ContDiffOn ℝ (⊤ : ℕ∞) P (Set.Ioo (-δ) δ) ∧
  ContDiffOn ℝ (⊤ : ℕ∞) τ (Set.Ioo (-δ) δ) ∧
  P 0 = 0 ∧
  τ 0 = T₀ ∧
  ∀ s ∈ Set.Ioo (-δ) δ, ∃ γ : ℝ → ℝ × ℝ,
    (∀ t ∈ Set.Icc 0 (τ s), HasDerivAt γ (X.eval (γ t)) t) ∧
    γ 0 = p₀ + s • n ∧
    γ (τ s) = p₀ + P s • n ∧
    0 < τ s ∧
    ∀ t ∈ Set.Ioo 0 (τ s), γ t ∉ (fun u => p₀ + u • n) '' Set.Ioo (-δ) δ

/-- Order of the zero of `P(s) - s` at `s = 0` in `ℕ∞` (returning `⊤` if all derivatives vanish). -/
def returnMultiplicity (P : ℝ → ℝ) : ℕ∞ :=
  sInf { m : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = m ∧ iteratedDeriv n (fun s => P s - s) 0 ≠ 0 }

/-- Floquet multiplier `P'(0)` of a periodic orbit `Γ` (well-definedness independent of section
is proved in `Poincare.lean`). -/
def floquetMultiplier (X : QuadField) (Γ : Set (ℝ × ℝ)) : ℝ :=
  Classical.epsilon fun μ : ℝ =>
    ∃ p₀ n T₀ P τ δ, IsFirstReturnMap X Γ p₀ n T₀ P τ δ ∧ μ = deriv P 0

/-- Multiplicity of a limit cycle `Γ` as the order of the zero of `P(s) - s` at `0`. -/
def limitCycleMultiplicity (X : QuadField) (Γ : Set (ℝ × ℝ)) : ℕ∞ :=
  sInf { m : ℕ∞ | ∃ p₀ n T₀ P τ δ, IsFirstReturnMap X Γ p₀ n T₀ P τ δ ∧ m = returnMultiplicity P }

/-- Total number of limit cycles of `X` in `ℝ²`, counted with multiplicities. -/
def totalLimitCycleMultiplicity (X : QuadField) : ℕ∞ :=
  ⨆ (s : Finset (Set (ℝ × ℝ))) (_ : ∀ Γ ∈ s, IsLimitCycle X Γ),
    ∑ Γ ∈ s, limitCycleMultiplicity X Γ

/-- Hyperbolicity: Floquet multiplier `≠ 1`. -/
def IsHyperbolic (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  floquetMultiplier X Γ ≠ 1

/-- Attracting cycle: `0 < floquetMultiplier < 1`. -/
def IsAttracting (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  0 < floquetMultiplier X Γ ∧ floquetMultiplier X Γ < 1

/-- Repelling cycle: `1 < floquetMultiplier`. -/
def IsRepelling (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  1 < floquetMultiplier X Γ

/-! ## Two-saddle loops, closed period annulus, and cyclicity -/

/-- Nondegenerate saddle of `X`: `X(p) = 0` and `det DX(p) < 0`. -/
def IsNondegenSaddle (X : QuadField) (p : ℝ × ℝ) : Prop :=
  X.eval p = 0 ∧ Matrix.det (X.jacobian p) < 0

/-- Heteroclinic orbit `C` from `p₁` to `p₂`. -/
def IsHeteroclinicOrbit (X : QuadField) (p₁ p₂ : ℝ × ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ,
    (∀ t, HasDerivAt γ (X.eval (γ t)) t) ∧
    (∃ t, γ t ≠ γ 0) ∧
    Tendsto γ atBot (𝓝 p₁) ∧
    Tendsto γ atTop (𝓝 p₂) ∧
    C = Set.range γ

/-- A two-saddle loop in `ℝ²`: a directed Jordan curve formed by two distinct nondegenerate saddles
`p₁ ≠ p₂` and two heteroclinic orbits `C₁₂` (from `p₁` to `p₂`) and `C₂₁` (from `p₂` to `p₁`). -/
def IsTwoSaddleLoop (X : QuadField) (K : Set (ℝ × ℝ)) : Prop :=
  ∃ p₁ p₂ C₁₂ C₂₁,
    p₁ ≠ p₂ ∧
    IsNondegenSaddle X p₁ ∧
    IsNondegenSaddle X p₂ ∧
    IsHeteroclinicOrbit X p₁ p₂ C₁₂ ∧
    IsHeteroclinicOrbit X p₂ p₁ C₂₁ ∧
    K = {p₁, p₂} ∪ C₁₂ ∪ C₂₁ ∧
    Nonempty (K ≃ₜ Circle)

/-- Bounded interior region of `Kᶜ`. -/
def interiorRegion (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  { p ∈ Kᶜ | Bornology.IsBounded (connectedComponentIn Kᶜ p) }

/-- Period annulus of `X` bounded by `K`: union of all periodic orbits inside `interiorRegion K`. -/
def periodAnnulus (X : QuadField) (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ (Γ : Set (ℝ × ℝ)) (_ : IsPeriodicOrbit X Γ) (_ : Γ ⊆ interiorRegion K), Γ

/-- Closed period annulus: closure of `periodAnnulus X K`. -/
def closedPeriodAnnulus (X : QuadField) (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  closure (periodAnnulus X K)

/-- Cyclicity of `K` at `X₀` is at most `N`. -/
def HasCyclicityAtMost (X₀ : QuadField) (K : Set (ℝ × ℝ)) (N : ℕ) : Prop :=
  ∃ V ∈ 𝓝ˢ K, ∃ U ∈ 𝓝 X₀, ∀ X ∈ U,
    ({ Γ | IsLimitCycle X Γ ∧ Γ ⊆ V }).Finite ∧
    ({ Γ | IsLimitCycle X Γ ∧ Γ ⊆ V }).ncard ≤ N

/-- Cyclicity of `K` at `X₀` is exactly `N` (the least `N` with `HasCyclicityAtMost X₀ K N`). -/
def HasCyclicity (X₀ : QuadField) (K : Set (ℝ × ℝ)) (N : ℕ) : Prop :=
  HasCyclicityAtMost X₀ K N ∧ ∀ M < N, ¬ HasCyclicityAtMost X₀ K M

theorem theorem_1_1 (H : CubicPoly) (hK : ∃ K₀, IsTwoSaddleLoop H.hamField K₀) :
    (∃ U ∈ 𝓝 H.hamField, ∀ X ∈ U,
      totalLimitCycleMultiplicity X ≤ 2 ∧
      ∀ Γ₁ Γ₂, IsLimitCycle X Γ₁ → IsLimitCycle X Γ₂ → Γ₁ ≠ Γ₂ →
        IsHyperbolic X Γ₁ ∧ IsHyperbolic X Γ₂ ∧
        ((IsAttracting X Γ₁ ∧ IsRepelling X Γ₂) ∨
         (IsRepelling X Γ₁ ∧ IsAttracting X Γ₂))) ∧
    (∀ L, IsTwoSaddleLoop H.hamField L →
      HasCyclicity H.hamField L 2 ∧
      HasCyclicity H.hamField (closedPeriodAnnulus H.hamField L) 2) := by sorry

end TwoSaddlePairs
