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

/-!
# Core Definitions and Affine/Time-Scaling Invariance

This file defines the intrinsic objects appearing in Theorem 1.1 of
*Pairs of limit cycles near quadratic Hamiltonian two-saddle loops*:
- `QuadField` ($\mathcal{Q} = \mathbb{R}^{12}$) and `CubicPoly` ($H$), `hamField H` ($X_H = (H_y, -H_x)$)
- Periodic orbits, minimal period, limit cycles, Poincaré first-return map, multiplicity,
  hyperbolicity, attracting/repelling stability
- Nondegenerate saddles, heteroclinic orbits, two-saddle loops, interior region, closed period annulus,
  and cyclicity
- Affine + positive constant time-scaling pushforward `QuadField.pushforward` and invariance lemmas.
-/

noncomputable section

open Filter Topology Set Metric

namespace TwoSaddlePairs

/-- 2D determinant of two planar vectors `u, v : ℝ × ℝ`. -/
def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

@[simp]
lemma det2_apply (u v : ℝ × ℝ) : det2 u v = u.1 * v.2 - u.2 * v.1 := rfl

lemma det2_self (u : ℝ × ℝ) : det2 u u = 0 := by simp [det2]; ring

lemma det2_antisymm (u v : ℝ × ℝ) : det2 u v = -det2 v u := by simp [det2]; ring

lemma det2_linear (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (u v : ℝ × ℝ) :
    det2 (L u) (L v) = det2 (L (1, 0)) (L (0, 1)) * det2 u v := by
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hu, hv]
  simp only [map_add, map_smul, det2_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

lemma det2_clm (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (u v : ℝ × ℝ) :
    det2 (L u) (L v) = det2 (L (1, 0)) (L (0, 1)) * det2 u v :=
  det2_linear L.toLinearMap u v

lemma det2_linearEquiv (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (u v : ℝ × ℝ) :
    det2 (L u) (L v) = det2 (L (1, 0)) (L (0, 1)) * det2 u v :=
  det2_linear L.toLinearMap u v

lemma det2_linearEquiv_ne_zero (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) :
    det2 (L (1, 0)) (L (0, 1)) ≠ 0 := by
  intro h
  have h1 : det2 (L.symm (L (1, 0))) (L.symm (L (0, 1))) =
      det2 (L.symm (1, 0)) (L.symm (0, 1)) * det2 (L (1, 0)) (L (0, 1)) :=
    det2_linear L.symm.toLinearMap _ _
  simp only [L.symm_apply_apply, h, mul_zero] at h1
  norm_num [det2] at h1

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

/-- Divergence `∂_x P + ∂_y Q` of `X` at `p = (x, y)`. -/
def div (X : QuadField) (p : ℝ × ℝ) : ℝ :=
  (X.p10 + 2 * X.p20 * p.1 + X.p11 * p.2) + (X.q01 + X.q11 * p.1 + 2 * X.q02 * p.2)

lemma div_eq_trace (X : QuadField) (p : ℝ × ℝ) :
    X.div p = Matrix.trace (X.jacobian p) := by
  simp [div, jacobian, Matrix.trace]

/-- Linear map corresponding to `X.jacobian p`. -/
def fderivLM (X : QuadField) (p : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun v :=
    ((X.p10 + 2 * X.p20 * p.1 + X.p11 * p.2) * v.1 + (X.p01 + X.p11 * p.1 + 2 * X.p02 * p.2) * v.2,
     (X.q10 + 2 * X.q20 * p.1 + X.q11 * p.2) * v.1 + (X.q01 + X.q11 * p.1 + 2 * X.q02 * p.2) * v.2)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

/-- Continuous linear map corresponding to `X.jacobian p`. -/
def fderivCLM (X : QuadField) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (X.fderivLM p).toContinuousLinearMap

lemma fderivCLM_apply (X : QuadField) (p v : ℝ × ℝ) :
    X.fderivCLM p v =
      ((X.p10 + 2 * X.p20 * p.1 + X.p11 * p.2) * v.1 + (X.p01 + X.p11 * p.1 + 2 * X.p02 * p.2) * v.2,
       (X.q10 + 2 * X.q20 * p.1 + X.q11 * p.2) * v.1 + (X.q01 + X.q11 * p.1 + 2 * X.q02 * p.2) * v.2) :=
  rfl

lemma det_jacobian_eq_det2 (X : QuadField) (p : ℝ × ℝ) :
    Matrix.det (X.jacobian p) = det2 (X.fderivCLM p (1, 0)) (X.fderivCLM p (0, 1)) := by
  simp [jacobian, Matrix.det_fin_two, fderivCLM_apply, det2]; ring

lemma hasFDerivAt_eval (X : QuadField) (p : ℝ × ℝ) :
    HasFDerivAt X.eval (X.fderivCLM p) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h : (fun h : ℝ × ℝ => X.eval (p + h) - X.eval p - (X.fderivCLM p) h) =
      fun h => (X.p20 * h.1 ^ 2 + X.p11 * h.1 * h.2 + X.p02 * h.2 ^ 2,
                X.q20 * h.1 ^ 2 + X.q11 * h.1 * h.2 + X.q02 * h.2 ^ 2) := by
    funext h
    ext <;> dsimp [eval, fderivCLM, fderivLM] <;> ring
  rw [h]
  set C : ℝ := |X.p20| + |X.p11| + |X.p02| + |X.q20| + |X.q11| + |X.q02|
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  have hC : 0 ≤ C := by positivity
  refine Metric.nhds_basis_ball.eventually_iff.2 ⟨c / (C + 1), by positivity, fun {h} hh => ?_⟩
  have h1 : |h.1| ≤ ‖h‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le h
  have h2 : |h.2| ≤ ‖h‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le h
  have hfst : |X.p20 * h.1 ^ 2 + X.p11 * h.1 * h.2 + X.p02 * h.2 ^ 2| ≤
      (|X.p20| + |X.p11| + |X.p02|) * ‖h‖ ^ 2 := by
    calc |X.p20 * h.1 ^ 2 + X.p11 * h.1 * h.2 + X.p02 * h.2 ^ 2|
        ≤ |X.p20 * h.1 ^ 2| + |X.p11 * h.1 * h.2| + |X.p02 * h.2 ^ 2| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _) |>.trans_eq (by ring)
      _ = |X.p20| * |h.1| ^ 2 + |X.p11| * |h.1| * |h.2| + |X.p02| * |h.2| ^ 2 := by
          simp [abs_mul, abs_pow]
      _ ≤ |X.p20| * ‖h‖ ^ 2 + |X.p11| * ‖h‖ * ‖h‖ + |X.p02| * ‖h‖ ^ 2 := by
          gcongr
      _ = (|X.p20| + |X.p11| + |X.p02|) * ‖h‖ ^ 2 := by ring
  have hsnd : |X.q20 * h.1 ^ 2 + X.q11 * h.1 * h.2 + X.q02 * h.2 ^ 2| ≤
      (|X.q20| + |X.q11| + |X.q02|) * ‖h‖ ^ 2 := by
    calc |X.q20 * h.1 ^ 2 + X.q11 * h.1 * h.2 + X.q02 * h.2 ^ 2|
        ≤ |X.q20 * h.1 ^ 2| + |X.q11 * h.1 * h.2| + |X.q02 * h.2 ^ 2| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _) |>.trans_eq (by ring)
      _ = |X.q20| * |h.1| ^ 2 + |X.q11| * |h.1| * |h.2| + |X.q02| * |h.2| ^ 2 := by
          simp [abs_mul, abs_pow]
      _ ≤ |X.q20| * ‖h‖ ^ 2 + |X.q11| * ‖h‖ * ‖h‖ + |X.q02| * ‖h‖ ^ 2 := by
          gcongr
      _ = (|X.q20| + |X.q11| + |X.q02|) * ‖h‖ ^ 2 := by ring
  have hnorm : ‖(X.p20 * h.1 ^ 2 + X.p11 * h.1 * h.2 + X.p02 * h.2 ^ 2,
      X.q20 * h.1 ^ 2 + X.q11 * h.1 * h.2 + X.q02 * h.2 ^ 2)‖ ≤ C * ‖h‖ ^ 2 := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · exact hfst.trans (by
        have : |X.p20| + |X.p11| + |X.p02| ≤ C := by
          dsimp [C]; linarith [abs_nonneg X.q20, abs_nonneg X.q11, abs_nonneg X.q02]
        gcongr)
    · exact hsnd.trans (by
        have : |X.q20| + |X.q11| + |X.q02| ≤ C := by
          dsimp [C]; linarith [abs_nonneg X.p20, abs_nonneg X.p11, abs_nonneg X.p02]
        gcongr)
  refine hnorm.trans ?_
  have hmul : C * ‖h‖ ≤ c := by
    have hlt : ‖h‖ < c / (C + 1) := by simpa [mem_ball_zero_iff] using hh
    have h1' : C * ‖h‖ ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left hlt.le hC
    have h2' : C * (c / (C + 1)) ≤ c := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    exact h1'.trans h2'
  calc C * ‖h‖ ^ 2 = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)

private lemma contDiff_toFin_coord (n : WithTop ℕ∞) (i : Fin 12) :
    ContDiff ℝ n (fun q : QuadField × (ℝ × ℝ) => toFin q.1 i) :=
  ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 12) (φ := fun _ => ℝ) i).comp
    (toFinCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ QuadField (ℝ × ℝ)))).contDiff

lemma contDiff_eval (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun q : QuadField × (ℝ × ℝ) => q.1.eval q.2) := by
  have hc : ∀ i, ContDiff ℝ n (fun q : QuadField × (ℝ × ℝ) => toFin q.1 i) :=
    contDiff_toFin_coord n
  have hx : ContDiff ℝ n (fun q : QuadField × (ℝ × ℝ) => q.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℝ n (fun q : QuadField × (ℝ × ℝ) => q.2.2) :=
    contDiff_snd.comp contDiff_snd
  have heq : (fun q : QuadField × (ℝ × ℝ) => q.1.eval q.2) = fun q =>
      (toFin q.1 0 + toFin q.1 1 * q.2.1 + toFin q.1 2 * q.2.2 +
        toFin q.1 3 * q.2.1 ^ 2 + toFin q.1 4 * q.2.1 * q.2.2 + toFin q.1 5 * q.2.2 ^ 2,
       toFin q.1 6 + toFin q.1 7 * q.2.1 + toFin q.1 8 * q.2.2 +
        toFin q.1 9 * q.2.1 ^ 2 + toFin q.1 10 * q.2.1 * q.2.2 + toFin q.1 11 * q.2.2 ^ 2) := by
    funext ⟨X, x, y⟩
    rfl
  rw [heq]
  refine ContDiff.prodMk ?_ ?_
  · exact ((((((hc 0).add ((hc 1).mul hx)).add ((hc 2).mul hy)).add
      ((hc 3).mul (hx.pow 2))).add (((hc 4).mul hx).mul hy)).add ((hc 5).mul (hy.pow 2)))
  · exact ((((((hc 6).add ((hc 7).mul hx)).add ((hc 8).mul hy)).add
      ((hc 9).mul (hx.pow 2))).add (((hc 10).mul hx).mul hy)).add ((hc 11).mul (hy.pow 2)))

lemma contDiff_eval_const (X : QuadField) (n : WithTop ℕ∞) :
    ContDiff ℝ n X.eval := by
  have hx : ContDiff ℝ n (fun p : ℝ × ℝ => p.1) := contDiff_fst
  have hy : ContDiff ℝ n (fun p : ℝ × ℝ => p.2) := contDiff_snd
  have hc : ∀ c : ℝ, ContDiff ℝ n (fun _ : ℝ × ℝ => c) := fun _ => contDiff_const
  refine ContDiff.prodMk ?_ ?_
  · exact ((((((hc X.p00).add ((hc X.p10).mul hx)).add ((hc X.p01).mul hy)).add
      ((hc X.p20).mul (hx.pow 2))).add (((hc X.p11).mul hx).mul hy)).add ((hc X.p02).mul (hy.pow 2)))
  · exact ((((((hc X.q00).add ((hc X.q10).mul hx)).add ((hc X.q01).mul hy)).add
      ((hc X.q20).mul (hx.pow 2))).add (((hc X.q11).mul hx).mul hy)).add ((hc X.q02).mul (hy.pow 2)))

lemma continuous_eval (X : QuadField) : Continuous X.eval :=
  (contDiff_eval_const X 0).continuous

lemma continuous_div (X : QuadField) : Continuous X.div := by
  unfold div
  fun_prop

lemma eval_add (X Y : QuadField) (p : ℝ × ℝ) :
    (X + Y).eval p = X.eval p + Y.eval p := by
  ext
  · change (X.p00 + Y.p00) + (X.p10 + Y.p10) * p.1 + (X.p01 + Y.p01) * p.2 +
        (X.p20 + Y.p20) * p.1 ^ 2 + (X.p11 + Y.p11) * p.1 * p.2 + (X.p02 + Y.p02) * p.2 ^ 2 =
      (X.p00 + X.p10 * p.1 + X.p01 * p.2 + X.p20 * p.1 ^ 2 + X.p11 * p.1 * p.2 + X.p02 * p.2 ^ 2) +
      (Y.p00 + Y.p10 * p.1 + Y.p01 * p.2 + Y.p20 * p.1 ^ 2 + Y.p11 * p.1 * p.2 + Y.p02 * p.2 ^ 2)
    ring
  · change (X.q00 + Y.q00) + (X.q10 + Y.q10) * p.1 + (X.q01 + Y.q01) * p.2 +
        (X.q20 + Y.q20) * p.1 ^ 2 + (X.q11 + Y.q11) * p.1 * p.2 + (X.q02 + Y.q02) * p.2 ^ 2 =
      (X.q00 + X.q10 * p.1 + X.q01 * p.2 + X.q20 * p.1 ^ 2 + X.q11 * p.1 * p.2 + X.q02 * p.2 ^ 2) +
      (Y.q00 + Y.q10 * p.1 + Y.q01 * p.2 + Y.q20 * p.1 ^ 2 + Y.q11 * p.1 * p.2 + Y.q02 * p.2 ^ 2)
    ring

lemma eval_smul (r : ℝ) (X : QuadField) (p : ℝ × ℝ) :
    (r • X).eval p = r • X.eval p := by
  ext
  · change r * X.p00 + (r * X.p10) * p.1 + (r * X.p01) * p.2 +
        (r * X.p20) * p.1 ^ 2 + (r * X.p11) * p.1 * p.2 + (r * X.p02) * p.2 ^ 2 =
      r * (X.p00 + X.p10 * p.1 + X.p01 * p.2 + X.p20 * p.1 ^ 2 + X.p11 * p.1 * p.2 + X.p02 * p.2 ^ 2)
    ring
  · change r * X.q00 + (r * X.q10) * p.1 + (r * X.q01) * p.2 +
        (r * X.q20) * p.1 ^ 2 + (r * X.q11) * p.1 * p.2 + (r * X.q02) * p.2 ^ 2 =
      r * (X.q00 + X.q10 * p.1 + X.q01 * p.2 + X.q20 * p.1 ^ 2 + X.q11 * p.1 * p.2 + X.q02 * p.2 ^ 2)
    ring

lemma ext_of_eval_eq {Y₁ Y₂ : QuadField} (h : ∀ p, Y₁.eval p = Y₂.eval p) : Y₁ = Y₂ := by
  have h00 := h (0, 0)
  have h10 := h (1, 0)
  have hm10 := h (-1, 0)
  have h01 := h (0, 1)
  have h0m1 := h (0, -1)
  have h11 := h (1, 1)
  simp only [eval, Prod.mk.injEq] at h00 h10 hm10 h01 h0m1 h11
  ext <;> linarith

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

@[simp]
lemma hamField_eval (H : CubicPoly) (p : ℝ × ℝ) :
    H.hamField.eval p = (H.dy p, -H.dx p) := by
  ext <;> simp [hamField, QuadField.eval, dx, dy] ; ring

@[simp]
lemma div_hamField (H : CubicPoly) (p : ℝ × ℝ) :
    H.hamField.div p = 0 := by
  simp [hamField, QuadField.div]; ring

lemma hasFDerivAt_eval (H : CubicPoly) (p : ℝ × ℝ) :
    HasFDerivAt H.eval
      (H.dx p • ContinuousLinearMap.fst ℝ ℝ ℝ + H.dy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hy : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hc00 : HasFDerivAt (fun _ : ℝ × ℝ => H.c00) (0 : (ℝ × ℝ) →L[ℝ] ℝ) p :=
    hasFDerivAt_const _ _
  have hpoly := (((((((((hc00.add (hx.const_mul H.c10)).add (hy.const_mul H.c01)).add
    ((hx.pow 2).const_mul H.c20)).add ((hx.const_mul H.c11).mul hy)).add
    ((hy.pow 2).const_mul H.c02)).add ((hx.pow 3).const_mul H.c30)).add
    (((hx.pow 2).const_mul H.c21).mul hy)).add ((hx.const_mul H.c12).mul (hy.pow 2))).add
    ((hy.pow 3).const_mul H.c03))
  convert hpoly using 1
  · funext q
    dsimp [CubicPoly.eval]
  · refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ => ?_
    simp [dx, dy]
    ring

lemma continuous_eval (H : CubicPoly) : Continuous H.eval :=
  continuous_iff_continuousAt.2 fun p => (H.hasFDerivAt_eval p).continuousAt

lemma hamField_const_along_integralCurve (H : CubicPoly) {γ : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hγ : ∀ t ∈ s, HasDerivAt γ (H.hamField.eval (γ t)) t) :
    ∀ t ∈ s, HasDerivAt (H.eval ∘ γ) 0 t := by
  intro t ht
  have hf := (H.hasFDerivAt_eval (γ t)).comp_hasDerivAt t (hγ t ht)
  convert hf using 1
  simp [dx, dy]
  ring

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

/-- Uniqueness of integral curves for `QuadField` on any preconnected set. -/
lemma quadField_ode_unique {X : QuadField} {γ₁ γ₂ : ℝ → ℝ × ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (h₁ : ∀ t ∈ s, HasDerivWithinAt γ₁ (X.eval (γ₁ t)) s t)
    (h₂ : ∀ t ∈ s, HasDerivWithinAt γ₂ (X.eval (γ₂ t)) s t)
    (heq : γ₁ t₀ = γ₂ t₀) :
    ∀ t ∈ s, γ₁ t = γ₂ t := by
  have hLip : ∀ R : ℝ, ∃ K : NNReal, LipschitzOnWith K X.eval (Metric.closedBall 0 R) := by
    intro R
    set M : ℝ := |X.p10| + |X.p01| + |X.q10| + |X.q01| +
      2 * (|X.p20| + |X.p11| + |X.p02| + |X.q20| + |X.q11| + |X.q02|) * max R 0
    have hM : 0 ≤ M := by positivity
    refine ⟨⟨M, hM⟩, Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (𝕜 := ℝ)
      (fun p _ => (X.hasFDerivAt_eval p).hasFDerivWithinAt) (fun p hp => ?_) (convex_closedBall 0 R)⟩
    have hp_norm : ‖p‖ ≤ max R 0 := (mem_closedBall_zero_iff.1 hp).trans (le_max_left R 0)
    have hp1 : |p.1| ≤ max R 0 := (norm_fst_le p).trans hp_norm
    have hp2 : |p.2| ≤ max R 0 := (norm_snd_le p).trans hp_norm
    change ‖X.fderivCLM p‖ ≤ M
    refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
    have hv1 : |v.1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le v
    have hv2 : |v.2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_snd_le v
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖((X.fderivCLM p) v).1‖
          = |(X.p10 + 2 * X.p20 * p.1 + X.p11 * p.2) * v.1 +
              (X.p01 + X.p11 * p.1 + 2 * X.p02 * p.2) * v.2| := rfl
        _ ≤ (|X.p10| + 2 * |X.p20| * |p.1| + |X.p11| * |p.2|) * |v.1| +
            (|X.p01| + |X.p11| * |p.1| + 2 * |X.p02| * |p.2|) * |v.2| := by
            have hA : |X.p10 + 2 * X.p20 * p.1 + X.p11 * p.2| ≤
                |X.p10| + 2 * |X.p20| * |p.1| + |X.p11| * |p.2| := by
              refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hB : |X.p01 + X.p11 * p.1 + 2 * X.p02 * p.2| ≤
                |X.p01| + |X.p11| * |p.1| + 2 * |X.p02| * |p.2| := by
              refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact (abs_add_le _ _).trans (add_le_add
              ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hA (abs_nonneg _)))
              ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hB (abs_nonneg _))))
        _ ≤ (|X.p10| + 2 * |X.p20| * max R 0 + |X.p11| * max R 0 +
             (|X.p01| + |X.p11| * max R 0 + 2 * |X.p02| * max R 0)) * ‖v‖ := by
            have ha : 0 ≤ |X.p10| + 2 * |X.p20| * |p.1| + |X.p11| * |p.2| := by positivity
            have hb : 0 ≤ |X.p01| + |X.p11| * |p.1| + 2 * |X.p02| * |p.2| := by positivity
            have h' : (|X.p10| + 2 * |X.p20| * |p.1| + |X.p11| * |p.2|) * |v.1| +
                (|X.p01| + |X.p11| * |p.1| + 2 * |X.p02| * |p.2|) * |v.2| ≤
                (|X.p10| + 2 * |X.p20| * |p.1| + |X.p11| * |p.2| +
                (|X.p01| + |X.p11| * |p.1| + 2 * |X.p02| * |p.2|)) * ‖v‖ := by
              nlinarith
            refine h'.trans ?_
            gcongr
        _ ≤ M * ‖v‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
            dsimp [M]
            linarith [abs_nonneg X.p10, abs_nonneg X.p01, abs_nonneg X.p20, abs_nonneg X.p11,
              abs_nonneg X.p02, abs_nonneg X.q10, abs_nonneg X.q01, abs_nonneg X.q20,
              abs_nonneg X.q11, abs_nonneg X.q02,
              mul_nonneg (abs_nonneg X.q20) (le_max_right R 0),
              mul_nonneg (abs_nonneg X.q11) (le_max_right R 0),
              mul_nonneg (abs_nonneg X.q02) (le_max_right R 0)]
    · calc ‖((X.fderivCLM p) v).2‖
          = |(X.q10 + 2 * X.q20 * p.1 + X.q11 * p.2) * v.1 +
              (X.q01 + X.q11 * p.1 + 2 * X.q02 * p.2) * v.2| := rfl
        _ ≤ (|X.q10| + 2 * |X.q20| * |p.1| + |X.q11| * |p.2|) * |v.1| +
            (|X.q01| + |X.q11| * |p.1| + 2 * |X.q02| * |p.2|) * |v.2| := by
            have hA : |X.q10 + 2 * X.q20 * p.1 + X.q11 * p.2| ≤
                |X.q10| + 2 * |X.q20| * |p.1| + |X.q11| * |p.2| := by
              refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hB : |X.q01 + X.q11 * p.1 + 2 * X.q02 * p.2| ≤
                |X.q01| + |X.q11| * |p.1| + 2 * |X.q02| * |p.2| := by
              refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact (abs_add_le _ _).trans (add_le_add
              ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hA (abs_nonneg _)))
              ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hB (abs_nonneg _))))
        _ ≤ (|X.q10| + 2 * |X.q20| * max R 0 + |X.q11| * max R 0 +
             (|X.q01| + |X.q11| * max R 0 + 2 * |X.q02| * max R 0)) * ‖v‖ := by
            have ha : 0 ≤ |X.q10| + 2 * |X.q20| * |p.1| + |X.q11| * |p.2| := by positivity
            have hb : 0 ≤ |X.q01| + |X.q11| * |p.1| + 2 * |X.q02| * |p.2| := by positivity
            have h' : (|X.q10| + 2 * |X.q20| * |p.1| + |X.q11| * |p.2|) * |v.1| +
                (|X.q01| + |X.q11| * |p.1| + 2 * |X.q02| * |p.2|) * |v.2| ≤
                (|X.q10| + 2 * |X.q20| * |p.1| + |X.q11| * |p.2| +
                (|X.q01| + |X.q11| * |p.1| + 2 * |X.q02| * |p.2|)) * ‖v‖ := by
              nlinarith
            refine h'.trans ?_
            gcongr
        _ ≤ M * ‖v‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
            dsimp [M]
            linarith [abs_nonneg X.p10, abs_nonneg X.p01, abs_nonneg X.p20, abs_nonneg X.p11,
              abs_nonneg X.p02, abs_nonneg X.q10, abs_nonneg X.q01, abs_nonneg X.q20,
              abs_nonneg X.q11, abs_nonneg X.q02,
              mul_nonneg (abs_nonneg X.p20) (le_max_right R 0),
              mul_nonneg (abs_nonneg X.p11) (le_max_right R 0),
              mul_nonneg (abs_nonneg X.p02) (le_max_right R 0)]
  have h1c : ContinuousOn γ₁ s := fun t ht => (h₁ t ht).continuousWithinAt
  have h2c : ContinuousOn γ₂ s := fun t ht => (h₂ t ht).continuousWithinAt
  intro t ht
  rcases le_total t₀ t with htt | htt
  · have hsub : Icc t₀ t ⊆ s := hs.Icc_subset ht₀ ht
    have hcompact : IsCompact (Icc t₀ t) := isCompact_Icc
    obtain ⟨R1, hR1⟩ := (hcompact.image_of_continuousOn (h1c.mono hsub)).isBounded.subset_closedBall 0
    obtain ⟨R2, hR2⟩ := (hcompact.image_of_continuousOn (h2c.mono hsub)).isBounded.subset_closedBall 0
    obtain ⟨K, hK⟩ := hLip (max R1 R2)
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => X.eval) (K := K) (a := t₀) (b := t)
      (fun _ _ => hK) (h1c.mono hsub) (fun u hu => ?_)
      (fun u hu => closedBall_subset_closedBall (le_max_left _ _)
        (hR1 (mem_image_of_mem _ (Ico_subset_Icc_self hu))))
      (h2c.mono hsub) (fun u hu => ?_)
      (fun u hu => closedBall_subset_closedBall (le_max_right _ _)
        (hR2 (mem_image_of_mem _ (Ico_subset_Icc_self hu))))
      heq (right_mem_Icc.2 htt)
    · have hmem : Icc t₀ t ∈ 𝓝[Ici u] u := Icc_mem_nhdsGE_of_mem hu
      exact ((h₁ u (hsub (Ico_subset_Icc_self hu))).mono hsub).mono_of_mem_nhdsWithin hmem
    · have hmem : Icc t₀ t ∈ 𝓝[Ici u] u := Icc_mem_nhdsGE_of_mem hu
      exact ((h₂ u (hsub (Ico_subset_Icc_self hu))).mono hsub).mono_of_mem_nhdsWithin hmem
  · have hsub : Icc t t₀ ⊆ s := hs.Icc_subset ht ht₀
    have hcompact : IsCompact (Icc t t₀) := isCompact_Icc
    obtain ⟨R1, hR1⟩ := (hcompact.image_of_continuousOn (h1c.mono hsub)).isBounded.subset_closedBall 0
    obtain ⟨R2, hR2⟩ := (hcompact.image_of_continuousOn (h2c.mono hsub)).isBounded.subset_closedBall 0
    obtain ⟨K, hK⟩ := hLip (max R1 R2)
    refine ODE_solution_unique_of_mem_Icc_left (v := fun _ => X.eval) (K := K) (a := t) (b := t₀)
      (fun _ _ => hK) (h1c.mono hsub) (fun u hu => ?_)
      (fun u hu => closedBall_subset_closedBall (le_max_left _ _)
        (hR1 (mem_image_of_mem _ (Ioc_subset_Icc_self hu))))
      (h2c.mono hsub) (fun u hu => ?_)
      (fun u hu => closedBall_subset_closedBall (le_max_right _ _)
        (hR2 (mem_image_of_mem _ (Ioc_subset_Icc_self hu))))
      heq (left_mem_Icc.2 htt)
    · have hmem : Icc t t₀ ∈ 𝓝[Iic u] u := Icc_mem_nhdsLE_of_mem hu
      exact ((h₁ u (hsub (Ioc_subset_Icc_self hu))).mono hsub).mono_of_mem_nhdsWithin hmem
    · have hmem : Icc t t₀ ∈ 𝓝[Iic u] u := Icc_mem_nhdsLE_of_mem hu
      exact ((h₂ u (hsub (Ioc_subset_Icc_self hu))).mono hsub).mono_of_mem_nhdsWithin hmem

lemma quadField_ode_unique_univ {X : QuadField} {γ₁ γ₂ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (h₁ : ∀ t, HasDerivAt γ₁ (X.eval (γ₁ t)) t)
    (h₂ : ∀ t, HasDerivAt γ₂ (X.eval (γ₂ t)) t)
    (heq : γ₁ t₀ = γ₂ t₀) :
    ∀ t, γ₁ t = γ₂ t :=
  fun t => quadField_ode_unique isPreconnected_univ (mem_univ t₀)
    (fun s _ => (h₁ s).hasDerivWithinAt) (fun s _ => (h₂ s).hasDerivWithinAt) heq t (mem_univ t)

lemma periodicOrbit_eval_ne_zero {X : QuadField} {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPeriodicOrbit X Γ) : ∀ p ∈ Γ, X.eval p ≠ 0 := by
  rcases hΓ with ⟨γ, T, _, hode, _, rfl, tne, htne⟩
  rintro _ ⟨t₀, rfl⟩ heq
  have hconst : ∀ t, HasDerivAt (fun _ : ℝ => γ t₀) (X.eval ((fun _ : ℝ => γ t₀) t)) t := by
    intro t
    simpa [heq] using hasDerivAt_const t (γ t₀)
  have hsame := quadField_ode_unique_univ hode hconst rfl
  exact htne (by rw [hsame tne, hsame 0])

lemma periodicOrbit_isCompact {X : QuadField} {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPeriodicOrbit X Γ) : IsCompact Γ := by
  rcases hΓ with ⟨γ, T, hT, hode, hper, rfl, _⟩
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun t => (hode t).continuousAt
  have himg : Set.range γ = γ '' Set.Icc 0 T := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ico hT t 0
      have hper' : Function.Periodic γ T := hper
      refine ⟨t + k • T, ⟨hk.1, by linarith [hk.2]⟩, ?_⟩
      simpa using (hper'.zsmul k t)
    · rintro ⟨t, _, rfl⟩
      exact ⟨t, rfl⟩
  rw [himg]
  exact isCompact_Icc.image hcont

lemma periodicOrbit_isClosed {X : QuadField} {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPeriodicOrbit X Γ) : IsClosed Γ :=
  (periodicOrbit_isCompact hΓ).isClosed

lemma hasDerivAt_ne_zero_eventually_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {v : E} (hd : HasDerivAt γ v 0) (hv : v ≠ 0) :
    ∃ ε > 0, ∀ t ∈ Set.Ioo 0 ε, γ t ≠ γ 0 := by
  have h := Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 hd)
    (c := ‖v‖ / 2) (by positivity)
  rw [Metric.nhds_basis_ball.eventually_iff] at h
  obtain ⟨ε, hε, hbound⟩ := h
  refine ⟨ε, hε, fun t ht => ?_⟩
  have hbt := hbound (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2)
  simp only [zero_add] at hbt
  intro heq
  rw [heq, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hbt
  have : ‖v‖ * t ≤ (‖v‖ / 2) * t := by simpa [mul_comm] using hbt
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  nlinarith [ht.1]

lemma exists_isMinimalPeriodParam {X : QuadField} {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPeriodicOrbit X Γ) (p₀ : ℝ × ℝ) (hp₀ : p₀ ∈ Γ) :
    ∃ γ T₀, γ 0 = p₀ ∧ IsMinimalPeriodParam X Γ γ T₀ := by
  have hne_eval : X.eval p₀ ≠ 0 := periodicOrbit_eval_ne_zero hΓ p₀ hp₀
  rcases hΓ with ⟨γ₁, T₁, hT₁, hode₁, hper₁, rfl, _⟩
  rcases hp₀ with ⟨t₀, rfl⟩
  let γ : ℝ → ℝ × ℝ := fun t => γ₁ (t + t₀)
  have hode : ∀ t, HasDerivAt γ (X.eval (γ t)) t := by
    intro t
    have hm : HasDerivAt (fun x : ℝ => x + t₀) 1 t := by
      simpa using (hasDerivAt_id t).add_const t₀
    have hcomp := (hode₁ (t + t₀)).scomp t hm
    rw [one_smul] at hcomp
    exact hcomp
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun t => (hode t).continuousAt
  have hper₁' : ∀ t, γ (t + T₁) = γ t := fun t => by
    dsimp [γ]
    rw [add_right_comm, hper₁]
  have hrange : Set.range γ₁ = Set.range γ := by
    ext q
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨s - t₀, by simp [γ]⟩
    · rintro ⟨s, rfl⟩; exact ⟨s + t₀, rfl⟩
  obtain ⟨ε, hε, hne_loc⟩ := hasDerivAt_ne_zero_eventually_ne (by simpa [γ] using hode 0) hne_eval
  have hne : ∃ t, γ t ≠ γ 0 := ⟨min (ε / 2) T₁, hne_loc (min (ε / 2) T₁)
    ⟨lt_min (half_pos hε) hT₁, (min_le_left _ _).trans_lt (half_lt_self hε)⟩⟩
  let S : Set ℝ := { T : ℝ | T ∈ Set.Icc (min (ε / 2) T₁) T₁ ∧ ∀ t, γ (t + T) = γ t }
  have hS_closed : IsClosed S := by
    change IsClosed (Icc (min (ε / 2) T₁) T₁ ∩ { T : ℝ | ∀ t, γ (t + T) = γ t })
    refine IsClosed.inter isClosed_Icc ?_
    have : { T : ℝ | ∀ t, γ (t + T) = γ t } = ⋂ t : ℝ, { T : ℝ | γ (t + T) = γ t } := by
      ext T; simp
    rw [this]
    exact isClosed_iInter fun t => isClosed_eq (hcont.comp (continuous_const.add continuous_id)) continuous_const
  have hS_compact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hS_closed fun _ h => h.1
  have hS_ne : S.Nonempty := ⟨T₁, ⟨min_le_right _ _, le_rfl⟩, hper₁'⟩
  have h_pos_bound : ∀ T > 0, (∀ t, γ (t + T) = γ t) → min (ε / 2) T₁ ≤ T := by
    intro T hT hperT
    by_contra hlt
    push Not at hlt
    have hmem : T ∈ Set.Ioo 0 ε := ⟨hT, hlt.trans_le ((min_le_left _ _).trans (half_lt_self hε).le)⟩
    exact hne_loc T hmem (by simpa [γ] using hperT 0)
  set T₀ : ℝ := sInf S
  have hT₀_mem : T₀ ∈ S := hS_compact.sInf_mem hS_ne
  refine ⟨γ, T₀, ?_, ?_, hode, hT₀_mem.2, hrange, hne, ?_⟩
  · simp [γ]
  · exact lt_of_lt_of_le (lt_min (half_pos hε) hT₁) hT₀_mem.1.1
  · intro T hT hperT
    rcases le_or_gt T T₁ with hle | hgt
    · exact csInf_le hS_compact.bddBelow ⟨⟨h_pos_bound T hT hperT, hle⟩, hperT⟩
    · exact hT₀_mem.1.2.trans hgt.le

lemma minimalPeriod_injOn {X : QuadField} {Γ : Set (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ} {T₀ : ℝ}
    (h : IsMinimalPeriodParam X Γ γ T₀) :
    Set.InjOn γ (Set.Ico 0 T₀) := by
  rcases h with ⟨hT₀, hode, hper, _, _, hmin⟩
  intro t₁ ht₁ t₂ ht₂ heq
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · exact (this ht₂ ht₁ heq.symm (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  exfalso
  have hper_diff : ∀ s, γ (s + (t₂ - t₁)) = γ s := by
    let γ' : ℝ → ℝ × ℝ := fun s => γ (s + (t₂ - t₁))
    have hode' : ∀ s, HasDerivAt γ' (X.eval (γ' s)) s := fun s => by
      have hm : HasDerivAt (fun x : ℝ => x + (t₂ - t₁)) 1 s := by
        simpa using (hasDerivAt_id s).add_const (t₂ - t₁)
      have hcomp := (hode (s + (t₂ - t₁))).scomp s hm
      rw [one_smul] at hcomp
      exact hcomp
    have heq' : γ' t₁ = γ t₁ := by simp [γ', heq]
    exact fun s => quadField_ode_unique_univ hode' hode heq' s
  have hle' := hmin (t₂ - t₁) (sub_pos.2 hlt) hper_diff
  linarith [ht₁.1, ht₂.2]

/-! ## Limit cycles, Poincaré return map, multiplicity, and stability -/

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

lemma one_le_returnMultiplicity {P : ℝ → ℝ} (hP0 : P 0 = 0) :
    1 ≤ returnMultiplicity P := by
  refine le_sInf ?_
  rintro _ ⟨n, rfl, hn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [iteratedDeriv_zero, hP0] at hn
  · exact_mod_cast hn_pos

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

/-! ## Affine + positive time-scaling pushforward and invariance -/

namespace QuadField

def compPoly2 (x₀ a b y₀ d e : ℝ) (c00 c10 c01 c20 c11 c02 : ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (c00 + c10 * x₀ + c01 * y₀ + c20 * x₀ ^ 2 + c11 * x₀ * y₀ + c02 * y₀ ^ 2,
   c10 * a + c01 * d + 2 * c20 * x₀ * a + c11 * (x₀ * d + y₀ * a) + 2 * c02 * y₀ * d,
   c10 * b + c01 * e + 2 * c20 * x₀ * b + c11 * (x₀ * e + y₀ * b) + 2 * c02 * y₀ * e,
   c20 * a ^ 2 + c11 * a * d + c02 * d ^ 2,
   2 * c20 * a * b + c11 * (a * e + b * d) + 2 * c02 * d * e,
   c20 * b ^ 2 + c11 * b * e + c02 * e ^ 2)

private lemma compPoly2_eval (x₀ a b y₀ d e c00 c10 c01 c20 c11 c02 x y : ℝ) :
    let R := compPoly2 x₀ a b y₀ d e c00 c10 c01 c20 c11 c02
    R.1 + R.2.1 * x + R.2.2.1 * y + R.2.2.2.1 * x ^ 2 + R.2.2.2.2.1 * x * y + R.2.2.2.2.2 * y ^ 2 =
      c00 + c10 * (x₀ + a * x + b * y) + c01 * (y₀ + d * x + e * y) +
      c20 * (x₀ + a * x + b * y) ^ 2 + c11 * (x₀ + a * x + b * y) * (y₀ + d * x + e * y) +
      c02 * (y₀ + d * x + e * y) ^ 2 := by
  dsimp [compPoly2]
  ring

/-- Pushforward of `X : QuadField` under an affine equivalence `A` and constant time scaling `c`:
`p ↦ c • A.linear (X.eval (A.symm p))`. -/
def pushforward (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (c : ℝ) (X : QuadField) : QuadField :=
  let u₀ := A.symm (0, 0)
  let u₁ := A.symm.linear (1, 0)
  let u₂ := A.symm.linear (0, 1)
  let P' := compPoly2 u₀.1 u₁.1 u₂.1 u₀.2 u₁.2 u₂.2 X.p00 X.p10 X.p01 X.p20 X.p11 X.p02
  let Q' := compPoly2 u₀.1 u₁.1 u₂.1 u₀.2 u₁.2 u₂.2 X.q00 X.q10 X.q01 X.q20 X.q11 X.q02
  let l11 := (A.linear (1, 0)).1
  let l12 := (A.linear (0, 1)).1
  let l21 := (A.linear (1, 0)).2
  let l22 := (A.linear (0, 1)).2
  { p00 := c * (l11 * P'.1 + l12 * Q'.1)
    p10 := c * (l11 * P'.2.1 + l12 * Q'.2.1)
    p01 := c * (l11 * P'.2.2.1 + l12 * Q'.2.2.1)
    p20 := c * (l11 * P'.2.2.2.1 + l12 * Q'.2.2.2.1)
    p11 := c * (l11 * P'.2.2.2.2.1 + l12 * Q'.2.2.2.2.1)
    p02 := c * (l11 * P'.2.2.2.2.2 + l12 * Q'.2.2.2.2.2)
    q00 := c * (l21 * P'.1 + l22 * Q'.1)
    q10 := c * (l21 * P'.2.1 + l22 * Q'.2.1)
    q01 := c * (l21 * P'.2.2.1 + l22 * Q'.2.2.1)
    q20 := c * (l21 * P'.2.2.2.1 + l22 * Q'.2.2.2.1)
    q11 := c * (l21 * P'.2.2.2.2.1 + l22 * Q'.2.2.2.2.1)
    q02 := c * (l21 * P'.2.2.2.2.2 + l22 * Q'.2.2.2.2.2) }

lemma affineEquiv_apply_add (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (p v : ℝ × ℝ) :
    A (p + v) = A p + A.linear v := by
  rw [add_comm, ← vadd_eq_add, AffineEquiv.map_vadd, vadd_eq_add, add_comm]

lemma hasFDerivAt_affineEquiv (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (p : ℝ × ℝ) :
    HasFDerivAt (fun q => A q) A.linear.toContinuousLinearMap p := by
  have heq : (fun q : ℝ × ℝ => A q) =
      fun q => A ((0 : ℝ), (0 : ℝ)) + A.linear.toContinuousLinearMap q := by
    funext q
    have h0q : ((0 : ℝ), (0 : ℝ)) + q = q := zero_add q
    conv_lhs => rw [← h0q, affineEquiv_apply_add]
    rfl
  rw [heq]
  have hd := (hasFDerivAt_const (A ((0 : ℝ), (0 : ℝ))) p).add
    A.linear.toContinuousLinearMap.hasFDerivAt
  convert hd using 1
  simp

@[simp]
lemma pushforward_eval (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (c : ℝ) (X : QuadField) (p : ℝ × ℝ) :
    (X.pushforward A c).eval p = c • A.linear (X.eval (A.symm p)) := by
  have hsymm : A.symm p = (A.symm ((0 : ℝ), (0 : ℝ))) +
      p.1 • A.symm.linear ((1 : ℝ), (0 : ℝ)) + p.2 • A.symm.linear ((0 : ℝ), (1 : ℝ)) := by
    have hp : p = ((0 : ℝ), (0 : ℝ)) + (p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ))) := by
      ext <;> simp
    conv_lhs => rw [hp, affineEquiv_apply_add]
    rw [map_add, map_smul, map_smul, ← add_assoc]
  have hlin : ∀ v : ℝ × ℝ,
      A.linear v = v.1 • A.linear ((1 : ℝ), (0 : ℝ)) + v.2 • A.linear ((0 : ℝ), (1 : ℝ)) := by
    intro v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  have h1 : (A.symm p).1 = (A.symm ((0 : ℝ), (0 : ℝ))).1 + (A.symm.linear ((1 : ℝ), (0 : ℝ))).1 * p.1 +
      (A.symm.linear ((0 : ℝ), (1 : ℝ))).1 * p.2 := by
    rw [hsymm]; simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring
  have h2 : (A.symm p).2 = (A.symm ((0 : ℝ), (0 : ℝ))).2 + (A.symm.linear ((1 : ℝ), (0 : ℝ))).2 * p.1 +
      (A.symm.linear ((0 : ℝ), (1 : ℝ))).2 * p.2 := by
    rw [hsymm]; simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
  rw [hlin (X.eval (A.symm p))]
  ext <;>
  · dsimp [pushforward, eval, compPoly2]
    rw [h1, h2]
    simp only [AffineEquiv.linear_symm]
    ring

/-- Linear map `X ↦ X.pushforward A c`. -/
def pushforwardLM (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (c : ℝ) : QuadField →ₗ[ℝ] QuadField where
  toFun := pushforward A c
  map_add' X Y := ext_of_eval_eq fun p => by
    rw [pushforward_eval, eval_add, map_add, smul_add, eval_add, pushforward_eval, pushforward_eval]
  map_smul' r X := ext_of_eval_eq fun p => by
    rw [pushforward_eval, eval_smul, map_smul, smul_comm, RingHom.id_apply, eval_smul, pushforward_eval]

lemma continuous_pushforward (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (c : ℝ) :
    Continuous (pushforward A c) :=
  (pushforwardLM A c).continuous_of_finiteDimensional

lemma pushforward_id (X : QuadField) : X.pushforward (AffineEquiv.refl ℝ (ℝ × ℝ)) 1 = X :=
  ext_of_eval_eq fun p => by simp [pushforward_eval]

lemma pushforward_comp (A B : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (c₁ c₂ : ℝ) (X : QuadField) :
    (X.pushforward A c₁).pushforward B c₂ = X.pushforward (A.trans B) (c₂ * c₁) :=
  ext_of_eval_eq fun p => by
    simp [pushforward_eval, mul_smul]
    rfl

/-- Homeomorphism `QuadField ≃ₜ QuadField` induced by `pushforward A c` (`c ≠ 0`). -/
def pushforwardHomeomorph (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (c : ℝ) (hc : c ≠ 0) :
    QuadField ≃ₜ QuadField where
  toFun := pushforward A c
  invFun := pushforward A.symm c⁻¹
  left_inv X := by rw [pushforward_comp, AffineEquiv.self_trans_symm, inv_mul_cancel₀ hc, pushforward_id]
  right_inv X := by rw [pushforward_comp, AffineEquiv.symm_trans_self, mul_inv_cancel₀ hc, pushforward_id]
  continuous_toFun := continuous_pushforward A c
  continuous_invFun := continuous_pushforward A.symm c⁻¹

lemma hasDerivAt_affine_comp {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} {X : QuadField}
    {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (X.eval (γ (c * t))) (c * t)) :
    HasDerivAt (fun s => A (γ (c * s))) ((X.pushforward A c).eval (A (γ (c * t)))) t := by
  have h1 : HasDerivAt (fun s => γ (c * s)) (c • X.eval (γ (c * t))) t := by
    have hm : HasDerivAt (fun s : ℝ => c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
    exact hγ.scomp t hm
  have hA : HasFDerivAt (fun p : ℝ × ℝ => A p) A.linear.toContinuousLinearMap (γ (c * t)) :=
    hasFDerivAt_affineEquiv A (γ (c * t))
  have h2 := hA.comp_hasDerivAt t h1
  rw [show (X.pushforward A c).eval (A (γ (c * t))) = A.linear (c • X.eval (γ (c * t))) by
    rw [pushforward_eval, AffineEquiv.symm_apply_apply, map_smul]]
  exact h2

lemma isPeriodicOrbit_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    {X : QuadField} {Γ : Set (ℝ × ℝ)} :
    IsPeriodicOrbit (X.pushforward A c) (A '' Γ) ↔ IsPeriodicOrbit X Γ := by
  constructor
  · rintro ⟨γ, T, hT, hode, hper, hrange, tne, htne⟩
    refine ⟨fun t => A.symm (γ (c⁻¹ * t)), c * T, mul_pos hc hT, ?_, ?_, ?_, c * tne, ?_⟩
    · intro t
      have h := hasDerivAt_affine_comp (A := A.symm) (c := c⁻¹) (X := X.pushforward A c)
        (hode (c⁻¹ * t))
      simpa [pushforward_comp, inv_mul_cancel₀ hc.ne', pushforward_id] using h
    · intro t
      have : c⁻¹ * (t + c * T) = c⁻¹ * t + T := by field_simp [hc.ne']
      show A.symm (γ (c⁻¹ * (t + c * T))) = A.symm (γ (c⁻¹ * t))
      rw [this, hper]
    · ext p
      constructor
      · intro hp
        obtain ⟨q, hq, rfl⟩ : ∃ q ∈ A '' Γ, A.symm q = p := ⟨A p, by simpa using hp, A.symm_apply_apply p⟩
        rw [hrange] at hq
        rcases hq with ⟨s, rfl⟩
        exact ⟨c * s, by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]⟩
      · rintro ⟨t, rfl⟩
        have ht : γ (c⁻¹ * t) ∈ A '' Γ := by rw [hrange]; exact ⟨c⁻¹ * t, rfl⟩
        rcases ht with ⟨q, hq, hqe⟩
        simpa [← hqe] using hq
    · intro heq
      apply htne
      have := congrArg A heq
      dsimp only at this
      rwa [A.apply_symm_apply, A.apply_symm_apply, mul_zero, ← mul_assoc, inv_mul_cancel₀ hc.ne',
        one_mul] at this
  · rintro ⟨γ, T, hT, hode, hper, rfl, tne, htne⟩
    refine ⟨fun t => A (γ (c * t)), T / c, div_pos hT hc, ?_, ?_, ?_, tne / c, ?_⟩
    · intro t
      exact hasDerivAt_affine_comp (hode (c * t))
    · intro t
      have : c * (t + T / c) = c * t + T := by field_simp [hc.ne']
      show A (γ (c * (t + T / c))) = A (γ (c * t))
      rw [this, hper]
    · ext p
      constructor
      · rintro ⟨q, ⟨t, rfl⟩, rfl⟩
        exact ⟨t / c, by simp [mul_div_cancel₀ _ hc.ne']⟩
      · rintro ⟨t, rfl⟩
        exact ⟨γ (c * t), ⟨c * t, rfl⟩, rfl⟩
    · intro heq
      apply htne
      have := congrArg A.symm heq
      dsimp only at this
      rwa [A.symm_apply_apply, A.symm_apply_apply, mul_zero, mul_div_cancel₀ _ hc.ne'] at this

private lemma homeomorph_preimage_mem_nhdsSet {E : Type*} [TopologicalSpace E] (h : E ≃ₜ E)
    {S W : Set E} (hW : W ∈ 𝓝ˢ (h '' S)) : h ⁻¹' W ∈ 𝓝ˢ S := by
  rw [mem_nhdsSet_iff_exists] at hW ⊢
  rcases hW with ⟨U, hUo, hSU, hUW⟩
  exact ⟨h ⁻¹' U, hUo.preimage h.continuous, Set.image_subset_iff.1 hSU, Set.preimage_mono hUW⟩

private lemma homeomorph_image_mem_nhdsSet {E : Type*} [TopologicalSpace E] (h : E ≃ₜ E)
    {S W : Set E} (hW : W ∈ 𝓝ˢ S) : h '' W ∈ 𝓝ˢ (h '' S) := by
  rw [mem_nhdsSet_iff_exists] at hW ⊢
  rcases hW with ⟨U, hUo, hSU, hUW⟩
  refine ⟨h.symm ⁻¹' U, hUo.preimage h.symm.continuous, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; simpa using hSU hx
  · intro x hx; exact ⟨h.symm x, hUW (by simpa using hx), by simp⟩

lemma isLimitCycle_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    {X : QuadField} {Γ : Set (ℝ × ℝ)} :
    IsLimitCycle (X.pushforward A c) (A '' Γ) ↔ IsLimitCycle X Γ := by
  let hA : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := A.toContinuousAffineEquiv.toHomeomorph
  constructor
  · rintro ⟨hper, W, hW, hiso⟩
    refine ⟨(isPeriodicOrbit_pushforward hc).1 hper, A ⁻¹' W,
      homeomorph_preimage_mem_nhdsSet hA hW, ?_⟩
    · intro Γ' hΓ' hsub
      have h1 : IsPeriodicOrbit (X.pushforward A c) (A '' Γ') := (isPeriodicOrbit_pushforward hc).2 hΓ'
      have h2 : A '' Γ' ⊆ W := image_subset_iff.2 hsub
      have h3 := hiso (A '' Γ') h1 h2
      ext p
      have hp := congrArg (fun S => A p ∈ S) h3
      simpa using hp
  · rintro ⟨hper, W, hW, hiso⟩
    refine ⟨(isPeriodicOrbit_pushforward hc).2 hper, A '' W,
      homeomorph_image_mem_nhdsSet hA hW, ?_⟩
    · intro Γ' hΓ' hsub
      have hpre : Γ' = A '' (A ⁻¹' Γ') := (Set.image_preimage_eq Γ' A.surjective).symm
      rw [hpre]
      have h1 : IsPeriodicOrbit X (A ⁻¹' Γ') :=
        (isPeriodicOrbit_pushforward hc).1 (by rwa [← hpre])
      have h2 : A ⁻¹' Γ' ⊆ W := by
        intro p hp
        rcases hsub hp with ⟨q, hq, hqe⟩
        rwa [← A.injective hqe]
      rw [hiso (A ⁻¹' Γ') h1 h2]

lemma isNondegenSaddle_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : c ≠ 0)
    {X : QuadField} {p : ℝ × ℝ} :
    IsNondegenSaddle (X.pushforward A c) (A p) ↔ IsNondegenSaddle X p := by
  have hjac : ∀ v, (X.pushforward A c).fderivCLM (A p) v =
      c • A.linear (X.fderivCLM p (A.symm.linear v)) := by
    intro v
    have h1 : HasFDerivAt (fun q => (X.pushforward A c).eval q) ((X.pushforward A c).fderivCLM (A p)) (A p) :=
      (X.pushforward A c).hasFDerivAt_eval (A p)
    have h2 : HasFDerivAt (fun q => c • A.linear (X.eval (A.symm q)))
        ((c • A.linear.toContinuousLinearMap).comp
          ((X.fderivCLM p).comp A.symm.linear.toContinuousLinearMap)) (A p) := by
      have hA : HasFDerivAt (fun q : ℝ × ℝ => A.symm q) A.symm.linear.toContinuousLinearMap (A p) :=
        hasFDerivAt_affineEquiv A.symm (A p)
      have hX : HasFDerivAt X.eval (X.fderivCLM p) (A.symm (A p)) := by
        simpa only [AffineEquiv.symm_apply_apply] using X.hasFDerivAt_eval p
      have hcomp := hX.comp (A p) hA
      exact (c • A.linear.toContinuousLinearMap).hasFDerivAt.comp (A p) hcomp
    have heq_fun : (fun q => (X.pushforward A c).eval q) = (fun q => c • A.linear (X.eval (A.symm q))) := by
      funext q; exact pushforward_eval A c X q
    rw [heq_fun] at h1
    exact congrArg (fun f => f v) (h1.unique h2)
  have hdet : Matrix.det ((X.pushforward A c).jacobian (A p)) = c ^ 2 * Matrix.det (X.jacobian p) := by
    rw [det_jacobian_eq_det2, det_jacobian_eq_det2, hjac (1, 0), hjac (0, 1)]
    have hs : ∀ u v : ℝ × ℝ, det2 (c • u) (c • v) = c ^ 2 * det2 u v := fun u v => by
      simp [det2]; ring
    rw [hs, det2_linearEquiv A.linear, det2_clm (X.fderivCLM p),
      det2_linearEquiv A.symm.linear]
    simp only [det2_apply, mul_one, mul_zero, sub_zero]
    have hinv : det2 (A.linear (1, 0)) (A.linear (0, 1)) *
        det2 (A.symm.linear (1, 0)) (A.symm.linear (0, 1)) = 1 := by
      have h := det2_linearEquiv A.linear (A.symm.linear (1, 0)) (A.symm.linear (0, 1))
      have ha1 : A.linear (A.symm.linear ((1 : ℝ), (0 : ℝ))) = (1, 0) := by
        simp [AffineEquiv.linear_symm]
      have ha2 : A.linear (A.symm.linear ((0 : ℝ), (1 : ℝ))) = (0, 1) := by
        simp [AffineEquiv.linear_symm]
      rw [ha1, ha2] at h
      norm_num [det2] at h
      exact h.symm
    calc c ^ 2 * (det2 (A.linear (1, 0)) (A.linear (0, 1)) *
          (det2 (X.fderivCLM p (1, 0)) (X.fderivCLM p (0, 1)) *
          det2 (A.symm.linear (1, 0)) (A.symm.linear (0, 1))))
        = c ^ 2 * ((det2 (A.linear (1, 0)) (A.linear (0, 1)) *
          det2 (A.symm.linear (1, 0)) (A.symm.linear (0, 1))) *
          det2 (X.fderivCLM p (1, 0)) (X.fderivCLM p (0, 1))) := by ring
      _ = c ^ 2 * det2 (X.fderivCLM p (1, 0)) (X.fderivCLM p (0, 1)) := by rw [hinv, one_mul]
  constructor
  · rintro ⟨he, hd⟩
    refine ⟨?_, ?_⟩
    · simp only [pushforward_eval, AffineEquiv.symm_apply_apply] at he
      have := congrArg (fun v => A.symm.linear (c⁻¹ • v)) he
      simpa [hc] using this
    · rw [hdet] at hd
      by_contra hpos
      have : 0 ≤ c ^ 2 * Matrix.det (X.jacobian p) := mul_nonneg (sq_nonneg c) (not_lt.1 hpos)
      linarith
  · rintro ⟨he, hd⟩
    refine ⟨?_, ?_⟩
    · simp [pushforward_eval, he]
    · rw [hdet]
      exact mul_neg_of_pos_of_neg (sq_pos_iff.2 hc) hd

lemma isHeteroclinicOrbit_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    {X : QuadField} {p₁ p₂ : ℝ × ℝ} {C : Set (ℝ × ℝ)} :
    IsHeteroclinicOrbit (X.pushforward A c) (A p₁) (A p₂) (A '' C) ↔ IsHeteroclinicOrbit X p₁ p₂ C := by
  let hA : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := A.toContinuousAffineEquiv.toHomeomorph
  constructor
  · rintro ⟨γ, hode, ⟨tne, htne⟩, hbot, htop, hrange⟩
    refine ⟨fun t => A.symm (γ (c⁻¹ * t)), ?_, ⟨c * tne, ?_⟩, ?_, ?_, ?_⟩
    · intro t
      have h := hasDerivAt_affine_comp (A := A.symm) (c := c⁻¹) (X := X.pushforward A c)
        (hode (c⁻¹ * t))
      simpa [pushforward_comp, inv_mul_cancel₀ hc.ne', pushforward_id] using h
    · intro heq
      apply htne
      have := congrArg A heq
      dsimp only at this
      rwa [A.apply_symm_apply, A.apply_symm_apply, mul_zero, ← mul_assoc, inv_mul_cancel₀ hc.ne',
        one_mul] at this
    · have hmul : Tendsto (fun t : ℝ => c⁻¹ * t) atBot atBot :=
        tendsto_id.const_mul_atBot (inv_pos.2 hc)
      simpa [Function.comp_def] using
        (A.symm.toContinuousAffineEquiv.continuous.tendsto (A p₁)).comp (hbot.comp hmul)
    · have hmul : Tendsto (fun t : ℝ => c⁻¹ * t) atTop atTop :=
        tendsto_id.const_mul_atTop (inv_pos.2 hc)
      simpa [Function.comp_def] using
        (A.symm.toContinuousAffineEquiv.continuous.tendsto (A p₂)).comp (htop.comp hmul)
    · ext p
      constructor
      · intro hp
        have hp' : A p ∈ A '' C := mem_image_of_mem A hp
        rw [hrange] at hp'
        rcases hp' with ⟨s, hs⟩
        refine ⟨c * s, ?_⟩
        dsimp only
        rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, hs, A.symm_apply_apply]
      · rintro ⟨t, rfl⟩
        have ht : γ (c⁻¹ * t) ∈ A '' C := by rw [hrange]; exact ⟨c⁻¹ * t, rfl⟩
        rcases ht with ⟨q, hq, hqe⟩
        simpa [← hqe] using hq
  · rintro ⟨γ, hode, ⟨tne, htne⟩, hbot, htop, rfl⟩
    refine ⟨fun t => A (γ (c * t)), ?_, ⟨tne / c, ?_⟩, ?_, ?_, ?_⟩
    · intro t
      exact hasDerivAt_affine_comp (hode (c * t))
    · intro heq
      apply htne
      have := congrArg A.symm heq
      simpa [mul_div_cancel₀ _ hc.ne'] using this
    · have hmul : Tendsto (fun t : ℝ => c * t) atBot atBot :=
        tendsto_id.const_mul_atBot hc
      exact (A.toContinuousAffineEquiv.continuous.tendsto p₁).comp (hbot.comp hmul)
    · have hmul : Tendsto (fun t : ℝ => c * t) atTop atTop :=
        tendsto_id.const_mul_atTop hc
      exact (A.toContinuousAffineEquiv.continuous.tendsto p₂).comp (htop.comp hmul)
    · ext p
      constructor
      · rintro ⟨q, ⟨t, rfl⟩, rfl⟩
        exact ⟨t / c, by simp [mul_div_cancel₀ _ hc.ne']⟩
      · rintro ⟨t, rfl⟩
        exact ⟨γ (c * t), ⟨c * t, rfl⟩, rfl⟩

lemma isTwoSaddleLoop_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    {X : QuadField} {K : Set (ℝ × ℝ)} :
    IsTwoSaddleLoop (X.pushforward A c) (A '' K) ↔ IsTwoSaddleLoop X K := by
  let hA : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := A.toContinuousAffineEquiv.toHomeomorph
  constructor
  · rintro ⟨p₁, p₂, C₁₂, C₂₁, hne, hs1, hs2, hh1, hh2, hK, ⟨hcirc⟩⟩
    refine ⟨A.symm p₁, A.symm p₂, A.symm '' C₁₂, A.symm '' C₂₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro heq; apply hne; exact A.symm.injective heq
    · rwa [← isNondegenSaddle_pushforward (A := A) hc.ne', A.apply_symm_apply]
    · rwa [← isNondegenSaddle_pushforward (A := A) hc.ne', A.apply_symm_apply]
    · have hC₁₂ : A '' (A.symm '' C₁₂) = C₁₂ := by
        ext q
        refine ⟨by rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
          fun hq => ⟨A.symm q, ⟨q, hq, rfl⟩, A.apply_symm_apply q⟩⟩
      rw [← isHeteroclinicOrbit_pushforward (A := A) hc, A.apply_symm_apply, A.apply_symm_apply, hC₁₂]
      exact hh1
    · have hC₂₁ : A '' (A.symm '' C₂₁) = C₂₁ := by
        ext q
        refine ⟨by rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
          fun hq => ⟨A.symm q, ⟨q, hq, rfl⟩, A.apply_symm_apply q⟩⟩
      rw [← isHeteroclinicOrbit_pushforward (A := A) hc, A.apply_symm_apply, A.apply_symm_apply, hC₂₁]
      exact hh2
    · have hpre : K = A.symm '' (A '' K) := by ext q; simp
      rw [hpre, hK]
      simp only [image_union, image_insert_eq, image_singleton]
    · exact ⟨(hA.image K).trans hcirc⟩
  · rintro ⟨p₁, p₂, C₁₂, C₂₁, hne, hs1, hs2, hh1, hh2, rfl, ⟨hcirc⟩⟩
    refine ⟨A p₁, A p₂, A '' C₁₂, A '' C₂₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => hne (A.injective h)
    · exact (isNondegenSaddle_pushforward hc.ne').2 hs1
    · exact (isNondegenSaddle_pushforward hc.ne').2 hs2
    · exact (isHeteroclinicOrbit_pushforward hc).2 hh1
    · exact (isHeteroclinicOrbit_pushforward hc).2 hh2
    · simp only [image_union, image_insert_eq, image_singleton]
    · exact ⟨(hA.image ({p₁, p₂} ∪ C₁₂ ∪ C₂₁)).symm.trans hcirc⟩

lemma interiorRegion_pushforward (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (K : Set (ℝ × ℝ)) :
    interiorRegion (A '' K) = A '' interiorRegion K := by
  let hA : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := A.toContinuousAffineEquiv.toHomeomorph
  have hL : ∀ S : Set (ℝ × ℝ), Bornology.IsBounded (A '' S) ↔ Bornology.IsBounded S := by
    have hfw : ∀ (B : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (S : Set (ℝ × ℝ)),
        Bornology.IsBounded S → Bornology.IsBounded (B '' S) := by
      intro B S hS
      rw [Metric.isBounded_iff_subset_closedBall 0] at hS ⊢
      rcases hS with ⟨R, hR⟩
      refine ⟨‖B ((0 : ℝ), (0 : ℝ))‖ + ‖B.linear.toContinuousLinearMap‖ * max R 0, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      rw [mem_closedBall_zero_iff]
      have hp' : ‖p‖ ≤ max R 0 := (mem_closedBall_zero_iff.1 (hR hp)).trans (le_max_left R 0)
      have hBp : B p = B ((0 : ℝ), (0 : ℝ)) + B.linear.toContinuousLinearMap p := by
        have h0p : ((0 : ℝ), (0 : ℝ)) + p = p := zero_add p
        conv_lhs => rw [← h0p, affineEquiv_apply_add]
        rfl
      rw [hBp]
      calc ‖B ((0 : ℝ), (0 : ℝ)) + B.linear.toContinuousLinearMap p‖
          ≤ ‖B ((0 : ℝ), (0 : ℝ))‖ + ‖B.linear.toContinuousLinearMap p‖ := norm_add_le _ _
        _ ≤ ‖B ((0 : ℝ), (0 : ℝ))‖ + ‖B.linear.toContinuousLinearMap‖ * ‖p‖ := by
            gcongr; exact B.linear.toContinuousLinearMap.le_opNorm p
        _ ≤ ‖B ((0 : ℝ), (0 : ℝ))‖ + ‖B.linear.toContinuousLinearMap‖ * max R 0 := by gcongr
    intro S
    refine ⟨fun h => ?_, fun h => hfw A S h⟩
    have hback : S = A.symm '' (A '' S) := by ext p; simp
    rw [hback]
    exact hfw A.symm (A '' S) h
  have hcomp_in : ∀ p, connectedComponentIn (A '' K)ᶜ (A p) = A '' connectedComponentIn Kᶜ p := by
    intro p
    have himg_compl : (A '' K)ᶜ = A '' Kᶜ := by
      ext q
      obtain ⟨r, rfl⟩ := A.surjective q
      simp [A.injective.eq_iff]
    rw [himg_compl]
    ext q
    constructor
    · intro hq
      have hp : p ∈ Kᶜ := by
        by_contra hnp
        have hnp' : A p ∉ A '' Kᶜ := fun ⟨z, hz, hze⟩ => hnp (by rwa [A.injective hze] at hz)
        rw [connectedComponentIn_eq_empty hnp'] at hq
        exact hq
      have h1 : A.symm q ∈ connectedComponentIn Kᶜ p := by
        have hconn : IsPreconnected (A.symm '' connectedComponentIn (A '' Kᶜ) (A p)) :=
          isPreconnected_connectedComponentIn.image _ hA.symm.continuous.continuousOn
        have hsub : A.symm '' connectedComponentIn (A '' Kᶜ) (A p) ⊆ Kᶜ := by
          rintro x ⟨y, hy, rfl⟩
          rcases connectedComponentIn_subset _ _ hy with ⟨z, hz, hze⟩
          rwa [← A.injective (by simpa using hze : A z = A (A.symm y))]
        have hmem : p ∈ A.symm '' connectedComponentIn (A '' Kᶜ) (A p) :=
          ⟨A p, mem_connectedComponentIn ⟨p, hp, rfl⟩, A.symm_apply_apply p⟩
        exact (hconn.subset_connectedComponentIn hmem hsub) ⟨q, hq, rfl⟩
      exact ⟨A.symm q, h1, A.apply_symm_apply q⟩
    · rintro ⟨z, hz, rfl⟩
      have hp : p ∈ Kᶜ := by
        by_contra hnp
        rw [connectedComponentIn_eq_empty hnp] at hz
        exact hz
      have hconn : IsPreconnected (A '' connectedComponentIn Kᶜ p) :=
        isPreconnected_connectedComponentIn.image _ hA.continuous.continuousOn
      exact hconn.subset_connectedComponentIn ⟨p, mem_connectedComponentIn hp, rfl⟩
        (image_mono (connectedComponentIn_subset _ _)) ⟨z, hz, rfl⟩
  ext q
  obtain ⟨p, rfl⟩ := A.surjective q
  simp only [interiorRegion, mem_ofPred_eq, mem_compl_iff, mem_image]
  constructor
  · rintro ⟨hp, hb⟩
    refine ⟨p, ⟨fun hpk => hp ⟨p, hpk, rfl⟩, ?_⟩, rfl⟩
    rwa [hcomp_in p, hL] at hb
  · rintro ⟨p', ⟨hp', hb'⟩, heq⟩
    rw [A.injective heq] at hp' hb'
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, hze⟩
      exact hp' (by rwa [A.injective hze] at hz)
    · rwa [hcomp_in p, hL]

lemma periodAnnulus_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (X : QuadField) (K : Set (ℝ × ℝ)) :
    periodAnnulus (X.pushforward A c) (A '' K) = A '' periodAnnulus X K := by
  ext q
  obtain ⟨p, rfl⟩ := A.surjective q
  simp only [periodAnnulus, mem_iUnion, mem_image]
  constructor
  · rintro ⟨Γ, hΓ, hsub, hp⟩
    refine ⟨p, ⟨A ⁻¹' Γ, (isPeriodicOrbit_pushforward hc).1
      (by rwa [Set.image_preimage_eq Γ A.surjective]), ?_, hp⟩, rfl⟩
    intro z hz
    have hzm : A z ∈ interiorRegion (A '' K) := hsub hz
    rw [interiorRegion_pushforward] at hzm
    rcases hzm with ⟨w, hw, hwe⟩
    simpa [A.injective hwe] using hw
  · rintro ⟨p', ⟨Γ, hΓ, hsub, hp'⟩, heq⟩
    rw [A.injective heq] at hp'
    refine ⟨A '' Γ, (isPeriodicOrbit_pushforward hc).2 hΓ, ?_, ⟨p, hp', rfl⟩⟩
    rw [interiorRegion_pushforward]
    exact image_mono hsub

lemma closedPeriodAnnulus_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (X : QuadField) (K : Set (ℝ × ℝ)) :
    closedPeriodAnnulus (X.pushforward A c) (A '' K) = A '' closedPeriodAnnulus X K := by
  let hA : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := A.toContinuousAffineEquiv.toHomeomorph
  simp only [closedPeriodAnnulus, periodAnnulus_pushforward hc]
  exact (hA.image_closure _).symm

lemma hasCyclicityAtMost_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (X₀ : QuadField) (K : Set (ℝ × ℝ)) (N : ℕ) :
    HasCyclicityAtMost (X₀.pushforward A c) (A '' K) N ↔ HasCyclicityAtMost X₀ K N := by
  let hA : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := A.toContinuousAffineEquiv.toHomeomorph
  let hQ := pushforwardHomeomorph A c hc.ne'
  constructor
  · rintro ⟨V, hV, U, hU, hcount⟩
    refine ⟨A ⁻¹' V, homeomorph_preimage_mem_nhdsSet hA hV, hQ ⁻¹' U, ?_, fun X hX => ?_⟩
    · exact hQ.continuous.continuousAt.preimage_mem_nhds hU
    · have hX' : X.pushforward A c ∈ U := hX
      obtain ⟨hfin, hcard⟩ := hcount (X.pushforward A c) hX'
      have himg : (fun Γ => A '' Γ) '' { Γ | IsLimitCycle X Γ ∧ Γ ⊆ A ⁻¹' V } =
          { Γ' | IsLimitCycle (X.pushforward A c) Γ' ∧ Γ' ⊆ V } := by
        ext Γ'
        constructor
        · rintro ⟨Γ, ⟨hΓ, hsub⟩, rfl⟩
          exact ⟨(isLimitCycle_pushforward hc).2 hΓ, image_subset_iff.2 hsub⟩
        · rintro ⟨hΓ', hsub'⟩
          refine ⟨A ⁻¹' Γ', ⟨(isLimitCycle_pushforward hc).1
            (by rwa [Set.image_preimage_eq Γ' A.surjective]), ?_⟩,
            Set.image_preimage_eq Γ' A.surjective⟩
          intro p hp; exact hsub' hp
      have hinj : Function.Injective (fun Γ : Set (ℝ × ℝ) => A '' Γ) := by
        intro Γ₁ Γ₂ heq
        ext p
        have := congrArg (fun S => A p ∈ S) heq
        simpa using this
      rw [← himg] at hfin hcard
      refine ⟨hfin.of_finite_image hinj.injOn, ?_⟩
      rwa [Set.ncard_image_of_injective _ hinj] at hcard
  · rintro ⟨V, hV, U, hU, hcount⟩
    refine ⟨A '' V, homeomorph_image_mem_nhdsSet hA hV, hQ '' U, ?_, fun X hX => ?_⟩
    · have hmem : hQ.symm ⁻¹' U ∈ 𝓝 (X₀.pushforward A c) := by
        have hU' : U ∈ 𝓝 (hQ.symm (X₀.pushforward A c)) := by
          have : hQ.symm (X₀.pushforward A c) = X₀ := hQ.left_inv X₀
          rwa [this]
        exact hQ.symm.continuous.continuousAt.preimage_mem_nhds hU'
      have heq_set : hQ '' U = hQ.symm ⁻¹' U := by
        ext Y
        constructor
        · rintro ⟨Z, hZ, rfl⟩; simpa using hZ
        · intro hY; exact ⟨hQ.symm Y, hY, by simp⟩
      simpa [heq_set] using hmem
    · obtain ⟨Y, hY, rfl⟩ := hX
      obtain ⟨hfin, hcard⟩ := hcount Y hY
      have himg : (fun Γ => A '' Γ) '' { Γ | IsLimitCycle Y Γ ∧ Γ ⊆ V } =
          { Γ' | IsLimitCycle (Y.pushforward A c) Γ' ∧ Γ' ⊆ A '' V } := by
        ext Γ'
        constructor
        · rintro ⟨Γ, ⟨hΓ, hsub⟩, rfl⟩
          exact ⟨(isLimitCycle_pushforward hc).2 hΓ, image_mono hsub⟩
        · rintro ⟨hΓ', hsub'⟩
          refine ⟨A ⁻¹' Γ', ⟨(isLimitCycle_pushforward hc).1
            (by rwa [Set.image_preimage_eq Γ' A.surjective]), ?_⟩,
            Set.image_preimage_eq Γ' A.surjective⟩
          intro p hp
          rcases hsub' hp with ⟨q, hq, hqe⟩
          rwa [← A.injective hqe]
      have hinj : Function.Injective (fun Γ : Set (ℝ × ℝ) => A '' Γ) := by
        intro Γ₁ Γ₂ heq
        ext p
        have := congrArg (fun S => A p ∈ S) heq
        simpa using this
      change {Γ | IsLimitCycle (Y.pushforward A c) Γ ∧ Γ ⊆ ⇑A '' V}.Finite ∧
        {Γ | IsLimitCycle (Y.pushforward A c) Γ ∧ Γ ⊆ ⇑A '' V}.ncard ≤ N
      rw [← himg]
      refine ⟨hfin.image _, ?_⟩
      rwa [Set.ncard_image_of_injective _ hinj]

lemma hasCyclicity_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (X₀ : QuadField) (K : Set (ℝ × ℝ)) (N : ℕ) :
    HasCyclicity (X₀.pushforward A c) (A '' K) N ↔ HasCyclicity X₀ K N := by
  simp only [HasCyclicity, hasCyclicityAtMost_pushforward hc]

lemma isFirstReturnMap_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    {X : QuadField} {Γ : Set (ℝ × ℝ)} {p₀ n : ℝ × ℝ} {T₀ : ℝ} {P τ : ℝ → ℝ} {δ : ℝ} :
    IsFirstReturnMap X Γ p₀ n T₀ P τ δ →
    IsFirstReturnMap (X.pushforward A c) (A '' Γ) (A p₀) (A.linear n) (T₀ / c)
      P (fun s => τ s / c) δ := by
  rintro ⟨hp₀, ⟨γ, hγ0, hT₀, hode, hper, hrange, hne, hmin⟩, hdet, hδ, hP_cd, hτ_cd, hP0, hτ0, hret⟩
  refine ⟨⟨p₀, hp₀, rfl⟩, ⟨fun t => A (γ (c * t)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hδ, hP_cd, ?_, hP0, ?_, ?_⟩
  · simp [hγ0]
  · exact div_pos hT₀ hc
  · intro t; exact hasDerivAt_affine_comp (hode (c * t))
  · intro t
    have : c * (t + T₀ / c) = c * t + T₀ := by field_simp [hc.ne']
    dsimp only
    rw [this, hper]
  · ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hrange] at hy
      rcases hy with ⟨t, rfl⟩
      exact ⟨t / c, by simp [mul_div_cancel₀ _ hc.ne']⟩
    · rintro ⟨t, rfl⟩
      exact ⟨γ (c * t), by rw [hrange]; exact ⟨c * t, rfl⟩, rfl⟩
  · rcases hne with ⟨t, ht⟩
    exact ⟨t / c, fun heq => ht (by have := congrArg A.symm heq; simpa [hγ0, mul_div_cancel₀ _ hc.ne'] using this)⟩
  · intro T hT hperT
    have hper' : ∀ s, γ (s + c * T) = γ s := fun s => by
      have := congrArg A.symm (hperT (s / c))
      have harg : c * (s / c + T) = s + c * T := by field_simp [hc.ne']
      dsimp only at this
      rw [harg, mul_div_cancel₀ _ hc.ne'] at this
      simpa using this
    have hle := hmin (c * T) (mul_pos hc hT) hper'
    exact (div_le_iff₀ hc).2 (by linarith)
  · simp only [pushforward_eval, AffineEquiv.symm_apply_apply]
    have hs : ∀ u v : ℝ × ℝ, det2 (c • u) v = c * det2 u v := fun u v => by simp [det2]; ring
    rw [hs, det2_linearEquiv A.linear]
    exact mul_ne_zero hc.ne' (mul_ne_zero (det2_linearEquiv_ne_zero A.linear) hdet)
  · exact hτ_cd.div_const c
  · simp [hτ0]
  · intro s hs
    obtain ⟨γs, hode_s, h0_s, hret_s, hpos_s, hfirst_s⟩ := hret s hs
    refine ⟨fun t => A (γs (c * t)),
      fun t ht => hasDerivAt_affine_comp (hode_s (c * t) ⟨mul_nonneg hc.le ht.1, (le_div_iff₀' hc).1 ht.2⟩),
      ?_, ?_, div_pos hpos_s hc, ?_⟩
    · simp only [mul_zero, h0_s]
      exact affineEquiv_apply_add A p₀ (s • n) |>.trans (by simp)
    · simp only [mul_div_cancel₀ _ hc.ne', hret_s]
      exact affineEquiv_apply_add A p₀ (P s • n) |>.trans (by simp)
    · intro t ht ⟨u, hu, hueq⟩
      have hmem : c * t ∈ Set.Ioo 0 (τ s) :=
        ⟨mul_pos hc ht.1, (lt_div_iff₀' hc).1 ht.2⟩
      apply hfirst_s (c * t) hmem
      refine ⟨u, hu, ?_⟩
      have := congrArg A.symm hueq
      have hsub : A.symm (A p₀ + u • A.linear n) = p₀ + u • n := by
        rw [affineEquiv_apply_add A.symm (A p₀) (u • A.linear n)]
        simp
      simpa [hsub] using this

lemma floquetMultiplier_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (X : QuadField) (Γ : Set (ℝ × ℝ)) :
    floquetMultiplier (X.pushforward A c) (A '' Γ) = floquetMultiplier X Γ := by
  have hset : (fun μ : ℝ => ∃ p₀ n T₀ P τ δ,
      IsFirstReturnMap (X.pushforward A c) (A '' Γ) p₀ n T₀ P τ δ ∧ μ = deriv P 0) =
      (fun μ : ℝ => ∃ p₀ n T₀ P τ δ,
      IsFirstReturnMap X Γ p₀ n T₀ P τ δ ∧ μ = deriv P 0) := by
    funext μ
    apply propext
    constructor
    · rintro ⟨p₀, n, T₀, P, τ, δ, hret, rfl⟩
      have hback := isFirstReturnMap_pushforward (A := A.symm) (inv_pos.2 hc) hret
      have hX' : (X.pushforward A c).pushforward A.symm c⁻¹ = X := by
        rw [pushforward_comp, AffineEquiv.self_trans_symm, inv_mul_cancel₀ hc.ne', pushforward_id]
      have hΓ' : A.symm '' (A '' Γ) = Γ := by ext p; simp
      rw [hX', hΓ'] at hback
      exact ⟨_, _, _, P, _, δ, hback, rfl⟩
    · rintro ⟨p₀, n, T₀, P, τ, δ, hret, rfl⟩
      exact ⟨_, _, _, P, _, δ, isFirstReturnMap_pushforward hc hret, rfl⟩
  simp only [floquetMultiplier, hset]

lemma limitCycleMultiplicity_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (X : QuadField) (Γ : Set (ℝ × ℝ)) :
    limitCycleMultiplicity (X.pushforward A c) (A '' Γ) = limitCycleMultiplicity X Γ := by
  have hset : { m : ℕ∞ | ∃ p₀ n T₀ P τ δ,
      IsFirstReturnMap (X.pushforward A c) (A '' Γ) p₀ n T₀ P τ δ ∧ m = returnMultiplicity P } =
      { m : ℕ∞ | ∃ p₀ n T₀ P τ δ,
      IsFirstReturnMap X Γ p₀ n T₀ P τ δ ∧ m = returnMultiplicity P } := by
    ext m
    constructor
    · rintro ⟨p₀, n, T₀, P, τ, δ, hret, rfl⟩
      have hback := isFirstReturnMap_pushforward (A := A.symm) (inv_pos.2 hc) hret
      have hX' : (X.pushforward A c).pushforward A.symm c⁻¹ = X := by
        rw [pushforward_comp, AffineEquiv.self_trans_symm, inv_mul_cancel₀ hc.ne', pushforward_id]
      have hΓ' : A.symm '' (A '' Γ) = Γ := by ext p; simp
      rw [hX', hΓ'] at hback
      exact ⟨_, _, _, P, _, δ, hback, rfl⟩
    · rintro ⟨p₀, n, T₀, P, τ, δ, hret, rfl⟩
      exact ⟨_, _, _, P, _, δ, isFirstReturnMap_pushforward hc hret, rfl⟩
  simp only [limitCycleMultiplicity, hset]

lemma totalLimitCycleMultiplicity_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (X : QuadField) :
    totalLimitCycleMultiplicity (X.pushforward A c) = totalLimitCycleMultiplicity X := by
  classical
  simp only [totalLimitCycleMultiplicity]
  apply le_antisymm
  · refine iSup₂_le fun s hs => ?_
    let s' : Finset (Set (ℝ × ℝ)) := s.image (fun Γ => A ⁻¹' Γ)
    have hs' : ∀ Γ' ∈ s', IsLimitCycle X Γ' := by
      intro Γ' hΓ'
      rcases Finset.mem_image.1 hΓ' with ⟨Γ, hΓ, rfl⟩
      have hΓlim := hs Γ hΓ
      rwa [← isLimitCycle_pushforward (A := A) hc, Set.image_preimage_eq Γ A.surjective]
    have hinj : Set.InjOn (fun Γ : Set (ℝ × ℝ) => A ⁻¹' Γ) (s : Set (Set (ℝ × ℝ))) := by
      intro Γ₁ _ Γ₂ _ heq
      have := congrArg (fun S => A '' S) heq
      simpa [Set.image_preimage_eq _ A.surjective] using this
    calc ∑ Γ ∈ s, limitCycleMultiplicity (X.pushforward A c) Γ
        = ∑ Γ ∈ s, limitCycleMultiplicity X (A ⁻¹' Γ) := by
          refine Finset.sum_congr rfl fun Γ _ => ?_
          conv_lhs => rw [← Set.image_preimage_eq Γ A.surjective, limitCycleMultiplicity_pushforward hc]
      _ = ∑ Γ' ∈ s', limitCycleMultiplicity X Γ' := by
          rw [Finset.sum_image (fun Γ₁ h1 Γ₂ h2 heq => hinj h1 h2 heq)]
      _ ≤ ⨆ (s : Finset (Set (ℝ × ℝ))) (_ : ∀ Γ ∈ s, IsLimitCycle X Γ),
          ∑ Γ ∈ s, limitCycleMultiplicity X Γ := le_iSup_of_le s' (le_iSup_of_le hs' le_rfl)
  · refine iSup₂_le fun s hs => ?_
    let s' : Finset (Set (ℝ × ℝ)) := s.image (fun Γ => A '' Γ)
    have hs' : ∀ Γ' ∈ s', IsLimitCycle (X.pushforward A c) Γ' := by
      intro Γ' hΓ'
      rcases Finset.mem_image.1 hΓ' with ⟨Γ, hΓ, rfl⟩
      exact (isLimitCycle_pushforward hc).2 (hs Γ hΓ)
    have hinj : Set.InjOn (fun Γ : Set (ℝ × ℝ) => A '' Γ) (s : Set (Set (ℝ × ℝ))) := by
      intro Γ₁ _ Γ₂ _ heq
      ext p
      have := congrArg (fun S => A p ∈ S) heq
      simpa using this
    calc ∑ Γ ∈ s, limitCycleMultiplicity X Γ
        = ∑ Γ ∈ s, limitCycleMultiplicity (X.pushforward A c) (A '' Γ) := by
          refine Finset.sum_congr rfl fun Γ _ => (limitCycleMultiplicity_pushforward hc X Γ).symm
      _ = ∑ Γ' ∈ s', limitCycleMultiplicity (X.pushforward A c) Γ' := by
          rw [Finset.sum_image (fun Γ₁ h1 Γ₂ h2 heq => hinj h1 h2 heq)]
      _ ≤ ⨆ (s : Finset (Set (ℝ × ℝ))) (_ : ∀ Γ ∈ s, IsLimitCycle (X.pushforward A c) Γ),
          ∑ Γ ∈ s, limitCycleMultiplicity (X.pushforward A c) Γ :=
          le_iSup_of_le s' (le_iSup_of_le hs' le_rfl)

lemma isHyperbolic_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (X : QuadField) (Γ : Set (ℝ × ℝ)) :
    IsHyperbolic (X.pushforward A c) (A '' Γ) ↔ IsHyperbolic X Γ := by
  simp only [IsHyperbolic, floquetMultiplier_pushforward hc]

lemma isAttracting_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (X : QuadField) (Γ : Set (ℝ × ℝ)) :
    IsAttracting (X.pushforward A c) (A '' Γ) ↔ IsAttracting X Γ := by
  simp only [IsAttracting, floquetMultiplier_pushforward hc]

lemma isRepelling_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (X : QuadField) (Γ : Set (ℝ × ℝ)) :
    IsRepelling (X.pushforward A c) (A '' Γ) ↔ IsRepelling X Γ := by
  simp only [IsRepelling, floquetMultiplier_pushforward hc]

end QuadField

end TwoSaddlePairs
