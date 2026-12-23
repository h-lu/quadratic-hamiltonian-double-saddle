module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution

@[expose] public section

/-!
# Curvature of Abelian Integral Ratios for Two-Saddle Pairs

This file formalizes Section 3.1 (`prop:curvature`, `eq:order`, `eq:explicit`, finite-well blowup)
and Appendix A (`sec:curve`) of *Pairs of limit cycles near quadratic Hamiltonian two-saddle loops*.
-/

noncomputable section

open Filter Topology Set MeasureTheory intervalIntegral
open scoped Nat Topology ContDiff ENNReal NNReal

namespace TwoSaddlePairs

section NormalizedPotential

/-- Normalized cubic/quadratic potential with simple minimum at `x = 1`. -/
def U0 (lam x : ℝ) : ℝ := (x - 1) ^ 2 * (1 + lam * (x - 1))

/-- Upper energy bound `h_bnd` of the normalized well around `x = 1`.
For `-1/3 ≤ lam ≤ 2/3`, the left turning point reaches `0` first at `1 - lam`;
for `lam < -1/3` or `lam > 2/3`, a turning point reaches the non-minimum critical point first
at `4 / (27 * lam ^ 2)`. -/
def h_bnd (lam : ℝ) : ℝ :=
  if -1 / 3 ≤ lam ∧ lam ≤ 2 / 3 then 1 - lam else 4 / (27 * lam ^ 2)

lemma h_bnd_pos (lam : ℝ) : 0 < h_bnd lam := by
  unfold h_bnd
  split_ifs with h
  · linarith [h.2]
  · have hlam : lam ≠ 0 := by
      intro h0
      apply h
      rw [h0]
      constructor <;> norm_num
    positivity

lemma h_bnd_eq_one_sub {lam : ℝ} (h1 : -1 / 3 ≤ lam) (h2 : lam ≤ 2 / 3) :
    h_bnd lam = 1 - lam := by
  simp [h_bnd, h1, h2]

lemma h_bnd_le_four_div {lam : ℝ} (hlam : lam ≠ 0) :
    h_bnd lam ≤ 4 / (27 * lam ^ 2) := by
  unfold h_bnd
  split_ifs with h
  · rw [le_div_iff₀ (by positivity)]
    have hdiff : 4 - (1 - lam) * (27 * lam ^ 2) = (1 + 3 * lam) * (2 - 3 * lam) ^ 2 := by ring
    nlinarith [h.1, sq_nonneg (2 - 3 * lam)]
  · exact le_rfl

lemma h_bnd_le_one_sub {lam : ℝ} (h1 : -1 / 3 ≤ lam) (h2 : lam ≤ 2 / 3) :
    h_bnd lam ≤ 1 - lam := by
  rw [h_bnd_eq_one_sub h1 h2]

lemma hasDerivAt_U0 (lam x : ℝ) :
    HasDerivAt (U0 lam) ((x - 1) * (2 + 3 * lam * (x - 1))) x := by
  unfold U0
  have h1 : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2) (2 * (x - 1)) x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    simpa using hsub.fun_pow 2
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 + lam * (y - 1)) lam x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    simpa using (hsub.const_mul lam).const_add 1
  convert h1.mul h2 using 1
  ring

lemma deriv_U0 (lam x : ℝ) :
    deriv (U0 lam) x = (x - 1) * (2 + 3 * lam * (x - 1)) :=
  (hasDerivAt_U0 lam x).deriv

lemma contDiff_U0 (lam : ℝ) : ContDiff ℝ ⊤ (U0 lam) := by
  unfold U0
  fun_prop

/-- Lower endpoint of the maximal monotone domain `w_dom lam` for `w ↦ w * √(1 + lam * w)`. -/
def w_lo (lam : ℝ) : ℝ :=
  if -1 / 3 ≤ lam ∧ lam ≤ 2 / 3 then -1
  else if 2 / 3 < lam then -2 / (3 * lam)
  else 1 / (3 * lam)

/-- Open interval around `0` on which `w ↦ w * √(1 + lam * w)` is smooth and strictly increasing. -/
def w_dom (lam : ℝ) : Set ℝ :=
  {w : ℝ | w_lo lam < w ∧ (lam < 0 → w < -2 / (3 * lam))}

lemma isOpen_w_dom (lam : ℝ) : IsOpen (w_dom lam) := by
  by_cases h : lam < 0
  · have : w_dom lam = Ioo (w_lo lam) (-2 / (3 * lam)) := by
      ext w; simp [w_dom, h]
    rw [this]
    exact isOpen_Ioo
  · have : w_dom lam = Ioi (w_lo lam) := by
      ext w; simp [w_dom, h]
    rw [this]
    exact isOpen_Ioi

lemma w_lo_ge_neg_one (lam : ℝ) : -1 ≤ w_lo lam := by
  unfold w_lo
  split_ifs with h1 h2
  · exact le_rfl
  · have : -1 < -2 / (3 * lam) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    exact this.le
  · have hlam : lam < -1 / 3 := by
      by_contra hge
      push Not at hge
      exact h1 ⟨hge, le_of_not_gt h2⟩
    have : -1 < 1 / (3 * lam) := by
      rw [lt_div_iff_of_neg (by linarith)]
      linarith
    exact this.le

lemma w_lo_lt_zero (lam : ℝ) : w_lo lam < 0 := by
  unfold w_lo
  split_ifs with h1 h2
  · norm_num
  · exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
  · have hlam : lam < -1 / 3 := by
      by_contra hge
      push Not at hge
      exact h1 ⟨hge, le_of_not_gt h2⟩
    exact div_neg_of_pos_of_neg one_pos (by linarith)

lemma zero_mem_w_dom (lam : ℝ) : (0 : ℝ) ∈ w_dom lam := by
  refine ⟨w_lo_lt_zero lam, fun h ↦ ?_⟩
  exact div_pos_of_neg_of_neg (by norm_num) (by linarith)

lemma mem_w_dom_gt_neg_one {lam w : ℝ} (hw : w ∈ w_dom lam) : -1 < w :=
  (w_lo_ge_neg_one lam).trans_lt hw.1

lemma two_add_three_lam_mul_pos_of_mem_w_dom {lam w : ℝ} (hw : w ∈ w_dom lam) :
    0 < 2 + 3 * lam * w := by
  have hw_lo := hw.1
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · have hup := hw.2 hneg
    rw [lt_div_iff_of_neg (by linarith)] at hup
    linarith
  · norm_num
  · have hlo : -2 / (3 * lam) ≤ w_lo lam := by
      unfold w_lo
      split_ifs with h1 h2
      · rw [div_le_iff₀ (by linarith)]; linarith [h1.2]
      · exact le_rfl
      · exfalso
        apply h1
        have hlt : lam ≤ 2 / 3 := le_of_not_gt h2
        have hge : -1 / 3 ≤ lam := by linarith
        exact ⟨hge, hlt⟩
    have hlt : -2 / (3 * lam) < w := hlo.trans_lt hw_lo
    rw [div_lt_iff₀ (by linarith)] at hlt
    linarith

lemma one_add_lam_mul_pos_of_mem_w_dom {lam w : ℝ} (hw : w ∈ w_dom lam) :
    0 < 1 + lam * w := by
  have h2 := two_add_three_lam_mul_pos_of_mem_w_dom hw
  linarith

/-- The `s`-parameterization map `f_s lam w = w * √(1 + lam * w)` satisfying `(f_s lam w)^2 = U0 lam (1 + w)`. -/
def f_s (lam w : ℝ) : ℝ := w * Real.sqrt (1 + lam * w)

lemma f_s_sq {lam w : ℝ} (hw : 0 ≤ 1 + lam * w) :
    f_s lam w ^ 2 = U0 lam (1 + w) := by
  unfold f_s U0
  rw [mul_pow, Real.sq_sqrt hw]
  ring

lemma analyticAt_sqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have ha : AnalyticAt ℝ (fun y : ℝ ↦ Real.exp ((1 / 2 : ℝ) * Real.log y)) x :=
    (analyticAt_const.mul (analyticAt_log hx)).rexp'
  refine ha.congr ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
  congr 1
  ring

lemma analyticAt_f_s {lam w : ℝ} (hw : 0 < 1 + lam * w) :
    AnalyticAt ℝ (f_s lam) w := by
  have hlin : AnalyticAt ℝ (fun y : ℝ ↦ 1 + lam * y) w :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  exact analyticAt_id.mul ((analyticAt_sqrt hw).comp (f := fun y : ℝ ↦ 1 + lam * y) hlin)

lemma hasDerivAt_f_s {lam w : ℝ} (hw : 0 < 1 + lam * w) :
    HasDerivAt (f_s lam) ((2 + 3 * lam * w) / (2 * Real.sqrt (1 + lam * w))) w := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + lam * y) lam w := by
    simpa using ((hasDerivAt_id w).const_mul lam).const_add 1
  have hsq : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + lam * y))
      (lam / (2 * Real.sqrt (1 + lam * w))) w := by
    simpa [mul_comm] using h1.sqrt hw.ne'
  have hmul : HasDerivAt (fun y : ℝ ↦ y * Real.sqrt (1 + lam * y))
      (1 * Real.sqrt (1 + lam * w) + w * (lam / (2 * Real.sqrt (1 + lam * w)))) w :=
    (hasDerivAt_id w).mul hsq
  have hpos : Real.sqrt (1 + lam * w) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  unfold f_s
  convert hmul using 1
  field_simp
  rw [Real.sq_sqrt hw.le]
  ring

lemma strictMonoOn_f_s (lam : ℝ) : StrictMonoOn (f_s lam) (w_dom lam) := by
  have hconv : Convex ℝ (w_dom lam) := by
    by_cases h : lam < 0
    · have : w_dom lam = Ioo (w_lo lam) (-2 / (3 * lam)) := by ext w; simp [w_dom, h]
      rw [this]; exact convex_Ioo _ _
    · have : w_dom lam = Ioi (w_lo lam) := by ext w; simp [w_dom, h]
      rw [this]; exact convex_Ioi _
  refine strictMonoOn_of_deriv_pos hconv ?_ ?_
  · exact (fun w hw ↦ (analyticAt_f_s (one_add_lam_mul_pos_of_mem_w_dom hw)).continuousAt.continuousWithinAt)
  · intro w hw
    have hmem : w ∈ w_dom lam := by
      simpa [(isOpen_w_dom lam).interior_eq] using hw
    have h1 := one_add_lam_mul_pos_of_mem_w_dom hmem
    have h2 := two_add_three_lam_mul_pos_of_mem_w_dom hmem
    rw [(hasDerivAt_f_s h1).deriv]
    exact div_pos h2 (mul_pos two_pos (Real.sqrt_pos.mpr h1))

lemma mem_image_f_s_of_abs_lt {lam s : ℝ} (hs : |s| < Real.sqrt (h_bnd lam)) :
    ∃ w ∈ w_dom lam, f_s lam w = s := by
  have hlo : ∃ a ∈ w_dom lam, f_s lam a < s := by
    by_cases hc : -1 / 3 ≤ lam ∧ lam ≤ 2 / 3
    · have hb : h_bnd lam = 1 - lam := h_bnd_eq_one_sub hc.1 hc.2
      have hsn : -Real.sqrt (1 - lam) < s := by
        rw [← hb]
        linarith [abs_lt.mp hs]
      have hval : f_s lam (-1) = -Real.sqrt (1 - lam) := by
        unfold f_s
        simp [sub_eq_add_neg]
      have hcont : ContinuousAt (f_s lam) (-1) := by
        unfold f_s
        refine continuousAt_id.mul (ContinuousAt.sqrt ?_)
        exact continuousAt_const.add (continuousAt_const.mul continuousAt_id)
      have hlim : Tendsto (f_s lam) (𝓝[>] (-1)) (𝓝 (-Real.sqrt (1 - lam))) := by
        simpa [hval] using hcont.continuousWithinAt.tendsto
      have hw_lo : w_lo lam = -1 := by simp [w_lo, hc]
      have hev : ∀ᶠ w in 𝓝[>] (-1), w ∈ w_dom lam ∧ f_s lam w < s := by
        filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (-1 : ℝ) < 0 by norm_num),
          hlim.eventually (Iio_mem_nhds hsn)] with w hw1 hw2 hw3
        refine ⟨⟨by rw [hw_lo]; exact hw1, fun hneg ↦ ?_⟩, hw3⟩
        have hpos_div : 0 < -2 / (3 * lam) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
        linarith [hw2.2, hpos_div]
      exact hev.exists
    · have hc' : 2 / 3 < lam ∨ lam < -1 / 3 := by
        by_contra hnot
        push Not at hnot
        exact hc ⟨hnot.2, hnot.1⟩
      rcases hc' with hgt | hlt2
      · have hb : h_bnd lam = 4 / (27 * lam ^ 2) := by
          simp [h_bnd, show ¬ (-1 / 3 ≤ lam ∧ lam ≤ 2 / 3) by intro h; linarith [h.2]]
        have hval : f_s lam (-2 / (3 * lam)) = -Real.sqrt (h_bnd lam) := by
          rw [hb]
          unfold f_s
          have h13 : 1 + lam * (-2 / (3 * lam)) = 1 / 3 := by field_simp; ring
          rw [h13]
          rw [show (-2 / (3 * lam) : ℝ) = -(2 / (3 * lam)) by ring, neg_mul,
            ← Real.sqrt_sq (show 0 ≤ 2 / (3 * lam) by positivity), ← Real.sqrt_mul (by positivity)]
          congr 1; ring
        have hsn : f_s lam (-2 / (3 * lam)) < s := by rw [hval]; linarith [abs_lt.mp hs]
        have hcont : ContinuousAt (f_s lam) (-2 / (3 * lam)) := by
          unfold f_s
          refine continuousAt_id.mul (ContinuousAt.sqrt ?_)
          exact continuousAt_const.add (continuousAt_const.mul continuousAt_id)
        have hw_lo : w_lo lam = -2 / (3 * lam) := by
          simp [w_lo, show ¬ (-1 / 3 ≤ lam ∧ lam ≤ 2 / 3) by intro h; linarith [h.2], hgt]
        have hev : ∀ᶠ w in 𝓝[>] (-2 / (3 * lam)), w ∈ w_dom lam ∧ f_s lam w < s := by
          filter_upwards [self_mem_nhdsWithin,
            (by simpa using hcont.continuousWithinAt.tendsto :
              Tendsto (f_s lam) (𝓝[>] (-2 / (3 * lam))) (𝓝 (f_s lam (-2 / (3 * lam))))).eventually
              (Iio_mem_nhds hsn)] with w hw1 hw2
          exact ⟨⟨by rw [hw_lo]; exact hw1, fun hn ↦ by linarith⟩, hw2⟩
        exact hev.exists
      · have hb : h_bnd lam = 4 / (27 * lam ^ 2) := by
          simp [h_bnd, show ¬ (-1 / 3 ≤ lam ∧ lam ≤ 2 / 3) by intro h; linarith [h.1]]
        have hval : f_s lam (1 / (3 * lam)) = -Real.sqrt (h_bnd lam) := by
          rw [hb]
          unfold f_s
          have hlam_ne : lam ≠ 0 := by linarith
          have h43 : 1 + lam * (1 / (3 * lam)) = 4 / 3 := by field_simp [hlam_ne]; ring
          rw [h43]
          rw [show (1 / (3 * lam) : ℝ) = -(-1 / (3 * lam)) by ring, neg_mul,
            ← Real.sqrt_sq (show 0 ≤ -1 / (3 * lam) by
              exact (div_pos_of_neg_of_neg (by norm_num) (by linarith)).le),
            ← Real.sqrt_mul (by positivity)]
          congr 1; field_simp [hlam_ne]; ring
        have hsn : f_s lam (1 / (3 * lam)) < s := by rw [hval]; linarith [abs_lt.mp hs]
        have hcont : ContinuousAt (f_s lam) (1 / (3 * lam)) := by
          unfold f_s
          refine continuousAt_id.mul (ContinuousAt.sqrt ?_)
          exact continuousAt_const.add (continuousAt_const.mul continuousAt_id)
        have hw_lo : w_lo lam = 1 / (3 * lam) := by
          simp [w_lo, show ¬ (-1 / 3 ≤ lam ∧ lam ≤ 2 / 3) by intro h; linarith [h.1],
            show ¬ 2 / 3 < lam by linarith]
        have hlt_up : 1 / (3 * lam) < -2 / (3 * lam) := by
          have : 0 < -2 / (3 * lam) - 1 / (3 * lam) := by
            rw [show -2 / (3 * lam) - 1 / (3 * lam) = -1 / lam by field_simp [show lam ≠ 0 by linarith]; ring]
            exact div_pos_of_neg_of_neg (by norm_num) (by linarith)
          linarith
        have hev : ∀ᶠ w in 𝓝[>] (1 / (3 * lam)), w ∈ w_dom lam ∧ f_s lam w < s := by
          filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hlt_up,
            (by simpa using hcont.continuousWithinAt.tendsto :
              Tendsto (f_s lam) (𝓝[>] (1 / (3 * lam))) (𝓝 (f_s lam (1 / (3 * lam))))).eventually
              (Iio_mem_nhds hsn)] with w hw1 hw2 hw3
          exact ⟨⟨by rw [hw_lo]; exact hw1, fun _ ↦ hw2.2⟩, hw3⟩
        exact hev.exists
  have hhi : ∃ b ∈ w_dom lam, s < f_s lam b := by
    rcases lt_or_ge lam 0 with hneg | hnonneg
    · have hb : h_bnd lam ≤ 4 / (27 * lam ^ 2) := h_bnd_le_four_div hneg.ne
      have hval : f_s lam (-2 / (3 * lam)) = Real.sqrt (4 / (27 * lam ^ 2)) := by
        unfold f_s
        have h13 : 1 + lam * (-2 / (3 * lam)) = 1 / 3 := by field_simp [hneg.ne]; ring
        rw [h13, ← Real.sqrt_sq (show 0 ≤ -2 / (3 * lam) by
          exact (div_pos_of_neg_of_neg (by norm_num) (by linarith)).le)]
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [hneg.ne]; ring
      have hsn : s < f_s lam (-2 / (3 * lam)) := by
        rw [hval]
        have : Real.sqrt (h_bnd lam) ≤ Real.sqrt (4 / (27 * lam ^ 2)) := Real.sqrt_le_sqrt hb
        linarith [(abs_lt.mp hs).2]
      have hcont : ContinuousAt (f_s lam) (-2 / (3 * lam)) := by
        unfold f_s
        refine continuousAt_id.mul (ContinuousAt.sqrt ?_)
        exact continuousAt_const.add (continuousAt_const.mul continuousAt_id)
      have hlt_lo : w_lo lam < -2 / (3 * lam) :=
        (w_lo_lt_zero lam).trans (div_pos_of_neg_of_neg (by norm_num) (by linarith))
      have hev : ∀ᶠ w in 𝓝[<] (-2 / (3 * lam)), w ∈ w_dom lam ∧ s < f_s lam w := by
        filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT hlt_lo,
          (by simpa using hcont.continuousWithinAt.tendsto :
            Tendsto (f_s lam) (𝓝[<] (-2 / (3 * lam))) (𝓝 (f_s lam (-2 / (3 * lam))))).eventually
            (Ioi_mem_nhds hsn)] with w hw1 hw2 hw3
        exact ⟨⟨hw2.1, fun _ ↦ hw1⟩, hw3⟩
      exact hev.exists
    · refine ⟨max 1 (s + 1), ?_, ?_⟩
      · refine ⟨(w_lo_lt_zero lam).trans_le (by positivity), fun hn ↦ by linarith⟩
      · have hge1 : 1 ≤ max 1 (s + 1) := le_max_left _ _
        have hsq : 1 ≤ Real.sqrt (1 + lam * max 1 (s + 1)) := by
          rw [Real.one_le_sqrt]; nlinarith
        have : max 1 (s + 1) ≤ f_s lam (max 1 (s + 1)) := by
          unfold f_s; nlinarith
        linarith [le_max_right (1 : ℝ) (s + 1)]
  obtain ⟨a, ha_dom, ha_lt⟩ := hlo
  obtain ⟨b, hb_dom, hb_gt⟩ := hhi
  have hab : a ≤ b := by
    by_contra hba
    push Not at hba
    have := (strictMonoOn_f_s lam).lt_iff_lt hb_dom ha_dom |>.mpr hba
    linarith
  have hIcc : Icc a b ⊆ w_dom lam := by
    intro w hw
    exact ⟨ha_dom.1.trans_le hw.1, fun hn ↦ hw.2.trans_lt (hb_dom.2 hn)⟩
  have hcont : ContinuousOn (f_s lam) (Icc a b) :=
    fun w hw ↦ (analyticAt_f_s (one_add_lam_mul_pos_of_mem_w_dom (hIcc hw))).continuousAt.continuousWithinAt
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc hab hcont ⟨ha_lt.le, hb_gt.le⟩
  exact ⟨w, hIcc hw_mem, hw_eq⟩

/-- Smooth `s`-parameterized turning displacement `w(s)` solving `w * √(1 + lam * w) = s`
for `|s| < √(h_bnd lam)`. -/
def w_param (lam s : ℝ) : ℝ :=
  if hs : |s| < Real.sqrt (h_bnd lam) then Classical.choose (mem_image_f_s_of_abs_lt hs)
  else 0

lemma w_param_mem_w_dom {lam s : ℝ} (hs : |s| < Real.sqrt (h_bnd lam)) :
    w_param lam s ∈ w_dom lam := by
  simp only [w_param, hs, ↓reduceDIte]
  exact (Classical.choose_spec (mem_image_f_s_of_abs_lt hs)).1

lemma f_s_w_param {lam s : ℝ} (hs : |s| < Real.sqrt (h_bnd lam)) :
    f_s lam (w_param lam s) = s := by
  simp only [w_param, hs, ↓reduceDIte]
  exact (Classical.choose_spec (mem_image_f_s_of_abs_lt hs)).2

lemma w_param_unique {lam s w : ℝ} (hs : |s| < Real.sqrt (h_bnd lam))
    (hw : w ∈ w_dom lam) (hfeq : f_s lam w = s) : w_param lam s = w :=
  (strictMonoOn_f_s lam).injOn (w_param_mem_w_dom hs) hw ((f_s_w_param hs).trans hfeq.symm)

@[simp]
lemma w_param_zero (lam : ℝ) : w_param lam 0 = 0 := by
  have hs : |(0 : ℝ)| < Real.sqrt (h_bnd lam) := by
    simpa using Real.sqrt_pos.mpr (h_bnd_pos lam)
  exact w_param_unique hs (zero_mem_w_dom lam) (by simp [f_s])

lemma one_add_w_param_pos {lam s : ℝ} (hs : |s| < Real.sqrt (h_bnd lam)) :
    0 < 1 + w_param lam s := by
  linarith [mem_w_dom_gt_neg_one (w_param_mem_w_dom hs)]

lemma one_add_lam_mul_w_param_pos {lam s : ℝ} (hs : |s| < Real.sqrt (h_bnd lam)) :
    0 < 1 + lam * w_param lam s :=
  one_add_lam_mul_pos_of_mem_w_dom (w_param_mem_w_dom hs)

lemma U0_one_add_w_param {lam s : ℝ} (hs : |s| < Real.sqrt (h_bnd lam)) :
    U0 lam (1 + w_param lam s) = s ^ 2 := by
  rw [← f_s_sq (one_add_lam_mul_w_param_pos hs).le, f_s_w_param hs]

lemma w_param_eventuallyEq_localInverse {lam s₀ : ℝ} (hs₀ : |s₀| < Real.sqrt (h_bnd lam)) :
    let w₀ := w_param lam s₀
    let hw₀ := one_add_lam_mul_w_param_pos hs₀
    let ha := analyticAt_f_s hw₀
    let hd : deriv (f_s lam) w₀ ≠ 0 := by
      rw [(hasDerivAt_f_s hw₀).deriv]
      exact div_ne_zero (two_add_three_lam_mul_pos_of_mem_w_dom (w_param_mem_w_dom hs₀)).ne'
        (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hw₀).ne')
    w_param lam =ᶠ[𝓝 s₀] ha.hasStrictDerivAt.localInverse (f_s lam) (deriv (f_s lam) w₀) w₀ hd := by
  intro w₀ hw₀ ha hd
  set g := ha.hasStrictDerivAt.localInverse (f_s lam) (deriv (f_s lam) w₀) w₀ hd
  have hcont : ContinuousAt g s₀ := by
    have hloc : ContinuousAt g (f_s lam w₀) := (ha.analyticAt_localInverse hd).continuousAt
    rwa [f_s_w_param hs₀] at hloc
  have hdom : ∀ᶠ s in 𝓝 s₀, g s ∈ w_dom lam := by
    have hev := ha.hasStrictDerivAt.eventually_left_inverse (hf' := hd)
    have hself : g (f_s lam w₀) = w₀ := hev.self_of_nhds
    have hgw : g s₀ = w₀ := by rwa [f_s_w_param hs₀] at hself
    refine hcont.eventually ?_
    rw [hgw]
    exact (isOpen_w_dom lam).mem_nhds (w_param_mem_w_dom hs₀)
  have hinv : ∀ᶠ s in 𝓝 s₀, f_s lam (g s) = s := by
    have hev := ha.hasStrictDerivAt.eventually_right_inverse (hf' := hd)
    rwa [f_s_w_param hs₀] at hev
  have hball : ∀ᶠ s in 𝓝 s₀, |s| < Real.sqrt (h_bnd lam) :=
    continuous_abs.continuousAt.eventually (Iio_mem_nhds hs₀)
  filter_upwards [hdom, hinv, hball] with s hs_dom hs_inv hs_ball
  exact w_param_unique hs_ball hs_dom hs_inv

lemma analyticAt_w_param {lam s₀ : ℝ} (hs₀ : |s₀| < Real.sqrt (h_bnd lam)) :
    AnalyticAt ℝ (w_param lam) s₀ := by
  have hw₀ := one_add_lam_mul_w_param_pos hs₀
  have ha := analyticAt_f_s hw₀
  have hd : deriv (f_s lam) (w_param lam s₀) ≠ 0 := by
    rw [(hasDerivAt_f_s hw₀).deriv]
    exact div_ne_zero (two_add_three_lam_mul_pos_of_mem_w_dom (w_param_mem_w_dom hs₀)).ne'
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hw₀).ne')
  have hloc : AnalyticAt ℝ
      (ha.hasStrictDerivAt.localInverse (f_s lam) (deriv (f_s lam) (w_param lam s₀)) (w_param lam s₀) hd)
      (f_s lam (w_param lam s₀)) := ha.analyticAt_localInverse hd
  rw [f_s_w_param hs₀] at hloc
  exact hloc.congr (w_param_eventuallyEq_localInverse hs₀).symm

lemma contDiffAt_w_param {lam s₀ : ℝ} (hs₀ : |s₀| < Real.sqrt (h_bnd lam)) :
    ContDiffAt ℝ ⊤ (w_param lam) s₀ :=
  (analyticAt_w_param hs₀).contDiffAt

lemma hasDerivAt_w_param {lam s₀ : ℝ} (hs₀ : |s₀| < Real.sqrt (h_bnd lam)) :
    HasDerivAt (w_param lam)
      ((2 * Real.sqrt (1 + lam * w_param lam s₀)) / (2 + 3 * lam * w_param lam s₀)) s₀ := by
  have hw₀ := one_add_lam_mul_w_param_pos hs₀
  have ha := analyticAt_f_s hw₀
  have hd : deriv (f_s lam) (w_param lam s₀) ≠ 0 := by
    rw [(hasDerivAt_f_s hw₀).deriv]
    exact div_ne_zero (two_add_three_lam_mul_pos_of_mem_w_dom (w_param_mem_w_dom hs₀)).ne'
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hw₀).ne')
  have hloc := ha.hasStrictDerivAt.to_localInverse (hf' := hd)
  rw [f_s_w_param hs₀] at hloc
  have hder : HasDerivAt (w_param lam) (deriv (f_s lam) (w_param lam s₀))⁻¹ s₀ :=
    hloc.hasDerivAt.congr_of_eventuallyEq (w_param_eventuallyEq_localInverse hs₀)
  convert hder using 1
  rw [(hasDerivAt_f_s hw₀).deriv, inv_div]

lemma deriv_w_param_pos {lam s₀ : ℝ} (hs₀ : |s₀| < Real.sqrt (h_bnd lam)) :
    0 < deriv (w_param lam) s₀ := by
  rw [(hasDerivAt_w_param hs₀).deriv]
  exact div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (one_add_lam_mul_w_param_pos hs₀)))
    (two_add_three_lam_mul_pos_of_mem_w_dom (w_param_mem_w_dom hs₀))

@[simp]
lemma deriv_w_param_zero (lam : ℝ) : deriv (w_param lam) 0 = 1 := by
  have hs : |(0 : ℝ)| < Real.sqrt (h_bnd lam) := by
    simpa using Real.sqrt_pos.mpr (h_bnd_pos lam)
  rw [(hasDerivAt_w_param hs).deriv, w_param_zero]
  norm_num

lemma strictMonoOn_w_param (lam : ℝ) :
    StrictMonoOn (w_param lam) (Ioo (-Real.sqrt (h_bnd lam)) (Real.sqrt (h_bnd lam))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
  · intro s hs
    exact (analyticAt_w_param (abs_lt.mpr hs)).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioo] at hs
    exact deriv_w_param_pos (abs_lt.mpr hs)

lemma w_param_neg_lt_zero {lam s : ℝ} (hs : |s| < Real.sqrt (h_bnd lam)) (hs_neg : s < 0) :
    w_param lam s < 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-Real.sqrt (h_bnd lam)) (Real.sqrt (h_bnd lam)) := by
    have hp := Real.sqrt_pos.mpr (h_bnd_pos lam)
    exact ⟨by linarith, hp⟩
  simpa using (strictMonoOn_w_param lam) (abs_lt.mp hs) h0 hs_neg

lemma w_param_pos_gt_zero {lam s : ℝ} (hs : |s| < Real.sqrt (h_bnd lam)) (hs_pos : 0 < s) :
    0 < w_param lam s := by
  have h0 : (0 : ℝ) ∈ Ioo (-Real.sqrt (h_bnd lam)) (Real.sqrt (h_bnd lam)) := by
    have hp := Real.sqrt_pos.mpr (h_bnd_pos lam)
    exact ⟨by linarith, hp⟩
  simpa using (strictMonoOn_w_param lam) h0 (abs_lt.mp hs) hs_pos

/-- Left turning point `L(h) < 1` of `U0 lam x = h` for `0 < h < h_bnd lam`. -/
def L_turn (lam h : ℝ) : ℝ := 1 + w_param lam (-Real.sqrt h)

/-- Right turning point `R(h) > 1` of `U0 lam x = h` for `0 < h < h_bnd lam`. -/
def R_turn (lam h : ℝ) : ℝ := 1 + w_param lam (Real.sqrt h)

lemma abs_sqrt_lt_of_mem_Ioo {lam h : ℝ} (hh : h ∈ Ioo 0 (h_bnd lam)) :
    |Real.sqrt h| < Real.sqrt (h_bnd lam) := by
  rw [abs_of_nonneg (Real.sqrt_nonneg h)]
  exact Real.sqrt_lt_sqrt hh.1.le hh.2

lemma abs_neg_sqrt_lt_of_mem_Ioo {lam h : ℝ} (hh : h ∈ Ioo 0 (h_bnd lam)) :
    |-Real.sqrt h| < Real.sqrt (h_bnd lam) := by
  rw [abs_neg]
  exact abs_sqrt_lt_of_mem_Ioo hh

lemma L_turn_pos {lam h : ℝ} (hh : h ∈ Ioo 0 (h_bnd lam)) : 0 < L_turn lam h :=
  one_add_w_param_pos (abs_neg_sqrt_lt_of_mem_Ioo hh)

lemma L_turn_lt_one {lam h : ℝ} (hh : h ∈ Ioo 0 (h_bnd lam)) : L_turn lam h < 1 := by
  unfold L_turn
  have hneg : -Real.sqrt h < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr hh.1)
  linarith [w_param_neg_lt_zero (abs_neg_sqrt_lt_of_mem_Ioo hh) hneg]

lemma one_lt_R_turn {lam h : ℝ} (hh : h ∈ Ioo 0 (h_bnd lam)) : 1 < R_turn lam h := by
  unfold R_turn
  have hpos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh.1
  linarith [w_param_pos_gt_zero (abs_sqrt_lt_of_mem_Ioo hh) hpos]

lemma L_turn_lt_R_turn {lam h : ℝ} (hh : h ∈ Ioo 0 (h_bnd lam)) : L_turn lam h < R_turn lam h :=
  (L_turn_lt_one hh).trans (one_lt_R_turn hh)

lemma U0_L_turn {lam h : ℝ} (hh : h ∈ Ioo 0 (h_bnd lam)) : U0 lam (L_turn lam h) = h := by
  unfold L_turn
  rw [U0_one_add_w_param (abs_neg_sqrt_lt_of_mem_Ioo hh), neg_sq, Real.sq_sqrt hh.1.le]

lemma U0_R_turn {lam h : ℝ} (hh : h ∈ Ioo 0 (h_bnd lam)) : U0 lam (R_turn lam h) = h := by
  unfold R_turn
  rw [U0_one_add_w_param (abs_sqrt_lt_of_mem_Ioo hh), Real.sq_sqrt hh.1.le]

lemma deriv_U0_L_turn_neg {lam h : ℝ} (hh : h ∈ Ioo 0 (h_bnd lam)) :
    deriv (U0 lam) (L_turn lam h) < 0 := by
  rw [deriv_U0, show L_turn lam h - 1 = w_param lam (-Real.sqrt h) by simp [L_turn]]
  have hneg : w_param lam (-Real.sqrt h) < 0 :=
    w_param_neg_lt_zero (abs_neg_sqrt_lt_of_mem_Ioo hh) (neg_lt_zero.mpr (Real.sqrt_pos.mpr hh.1))
  have hpos := two_add_three_lam_mul_pos_of_mem_w_dom (w_param_mem_w_dom (abs_neg_sqrt_lt_of_mem_Ioo hh))
  exact mul_neg_of_neg_of_pos hneg hpos

lemma deriv_U0_R_turn_pos {lam h : ℝ} (hh : h ∈ Ioo 0 (h_bnd lam)) :
    0 < deriv (U0 lam) (R_turn lam h) := by
  rw [deriv_U0, show R_turn lam h - 1 = w_param lam (Real.sqrt h) by simp [R_turn]]
  have hpos1 : 0 < w_param lam (Real.sqrt h) :=
    w_param_pos_gt_zero (abs_sqrt_lt_of_mem_Ioo hh) (Real.sqrt_pos.mpr hh.1)
  have hpos2 := two_add_three_lam_mul_pos_of_mem_w_dom (w_param_mem_w_dom (abs_sqrt_lt_of_mem_Ioo hh))
  exact mul_pos hpos1 hpos2

lemma analyticAt_L_turn {lam h : ℝ} (hh : h ∈ Ioo 0 (h_bnd lam)) :
    AnalyticAt ℝ (L_turn lam) h := by
  have hneg : AnalyticAt ℝ (fun t : ℝ ↦ -Real.sqrt t) h :=
    (analyticAt_sqrt hh.1).neg
  exact analyticAt_const.add
    ((analyticAt_w_param (abs_neg_sqrt_lt_of_mem_Ioo hh)).comp (f := fun t : ℝ ↦ -Real.sqrt t) hneg)

lemma analyticAt_R_turn {lam h : ℝ} (hh : h ∈ Ioo 0 (h_bnd lam)) :
    AnalyticAt ℝ (R_turn lam) h :=
  analyticAt_const.add
    ((analyticAt_w_param (abs_sqrt_lt_of_mem_Ioo hh)).comp (f := Real.sqrt) (analyticAt_sqrt hh.1))

lemma contDiffOn_L_turn (lam : ℝ) : ContDiffOn ℝ ⊤ (L_turn lam) (Ioo 0 (h_bnd lam)) :=
  fun _ hh ↦ (analyticAt_L_turn hh).contDiffAt.contDiffWithinAt

lemma contDiffOn_R_turn (lam : ℝ) : ContDiffOn ℝ ⊤ (R_turn lam) (Ioo 0 (h_bnd lam)) :=
  fun _ hh ↦ (analyticAt_R_turn hh).contDiffAt.contDiffWithinAt

lemma hasDerivAt_L_turn {lam h : ℝ} (hh : h ∈ Ioo 0 (h_bnd lam)) :
    HasDerivAt (L_turn lam) (1 / deriv (U0 lam) (L_turn lam h)) h := by
  have hd : DifferentiableAt ℝ (L_turn lam) h := (analyticAt_L_turn hh).differentiableAt
  have hcomp : HasDerivAt (fun t ↦ U0 lam (L_turn lam t)) 1 h := by
    have : (fun t ↦ U0 lam (L_turn lam t)) =ᶠ[𝓝 h] id := by
      filter_upwards [Ioo_mem_nhds hh.1 hh.2] with t ht
      exact U0_L_turn ht
    exact (hasDerivAt_id h).congr_of_eventuallyEq this
  have hchain : HasDerivAt (fun t ↦ U0 lam (L_turn lam t))
      (deriv (U0 lam) (L_turn lam h) * deriv (L_turn lam) h) h :=
    ((hasDerivAt_U0 lam (L_turn lam h)).congr_deriv (deriv_U0 lam (L_turn lam h)).symm).comp h
      hd.hasDerivAt
  have heq : deriv (U0 lam) (L_turn lam h) * deriv (L_turn lam) h = 1 :=
    hchain.unique hcomp
  have hne : deriv (U0 lam) (L_turn lam h) ≠ 0 := (deriv_U0_L_turn_neg hh).ne
  rw [show 1 / deriv (U0 lam) (L_turn lam h) = deriv (L_turn lam) h by
    field_simp [hne]; linarith]
  exact hd.hasDerivAt

lemma hasDerivAt_R_turn {lam h : ℝ} (hh : h ∈ Ioo 0 (h_bnd lam)) :
    HasDerivAt (R_turn lam) (1 / deriv (U0 lam) (R_turn lam h)) h := by
  have hd : DifferentiableAt ℝ (R_turn lam) h := (analyticAt_R_turn hh).differentiableAt
  have hcomp : HasDerivAt (fun t ↦ U0 lam (R_turn lam t)) 1 h := by
    have : (fun t ↦ U0 lam (R_turn lam t)) =ᶠ[𝓝 h] id := by
      filter_upwards [Ioo_mem_nhds hh.1 hh.2] with t ht
      exact U0_R_turn ht
    exact (hasDerivAt_id h).congr_of_eventuallyEq this
  have hchain : HasDerivAt (fun t ↦ U0 lam (R_turn lam t))
      (deriv (U0 lam) (R_turn lam h) * deriv (R_turn lam) h) h :=
    ((hasDerivAt_U0 lam (R_turn lam h)).congr_deriv (deriv_U0 lam (R_turn lam h)).symm).comp h
      hd.hasDerivAt
  have heq : deriv (U0 lam) (R_turn lam h) * deriv (R_turn lam) h = 1 :=
    hchain.unique hcomp
  have hne : deriv (U0 lam) (R_turn lam h) ≠ 0 := (deriv_U0_R_turn_pos hh).ne'
  rw [show 1 / deriv (U0 lam) (R_turn lam h) = deriv (R_turn lam) h by
    field_simp [hne]; linarith]
  exact hd.hasDerivAt

lemma strictAntiOn_L_turn (lam : ℝ) : StrictAntiOn (L_turn lam) (Ioo 0 (h_bnd lam)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (contDiffOn_L_turn lam).continuousOn ?_
  intro h hh
  rw [interior_Ioo] at hh
  rw [(hasDerivAt_L_turn hh).deriv]
  exact div_neg_of_pos_of_neg one_pos (deriv_U0_L_turn_neg hh)

lemma strictMonoOn_R_turn (lam : ℝ) : StrictMonoOn (R_turn lam) (Ioo 0 (h_bnd lam)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (contDiffOn_R_turn lam).continuousOn ?_
  intro h hh
  rw [interior_Ioo] at hh
  rw [(hasDerivAt_R_turn hh).deriv]
  exact div_pos one_pos (deriv_U0_R_turn_pos hh)

/-- `L_turn lam` agrees locally near `h₀ ∈ (0, h_bnd lam)` with `ContDiffAt.implicitFunction`
for `F(h, x) = U0 lam x - h`. -/
lemma L_turn_eventuallyEq_implicitFunction {lam h₀ : ℝ} (hh₀ : h₀ ∈ Ioo 0 (h_bnd lam)) :
    ∃ (F : ℝ × ℝ → ℝ) (cdf : ContDiffAt ℝ ⊤ F (h₀, L_turn lam h₀))
      (invF : (fderiv ℝ F (h₀, L_turn lam h₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible),
      L_turn lam =ᶠ[𝓝 h₀] cdf.implicitFunction (by simp) invF := by
  let x₀ := L_turn lam h₀
  let F : ℝ × ℝ → ℝ := fun p ↦ U0 lam p.2 - p.1
  have cdf : ContDiffAt ℝ ⊤ F (h₀, x₀) :=
    ((contDiff_U0 lam).contDiffAt.comp (h₀, x₀) contDiffAt_snd).sub contDiffAt_fst
  have hU_der : HasDerivAt (U0 lam) (deriv (U0 lam) x₀) x₀ :=
    (hasDerivAt_U0 lam x₀).congr_deriv (deriv_U0 lam x₀).symm
  have hF_der : HasFDerivAt F
      (deriv (U0 lam) x₀ • ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) (h₀, x₀) := by
    have h_snd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (h₀, x₀) :=
      hasFDerivAt_snd
    have h_fst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (h₀, x₀) :=
      hasFDerivAt_fst
    have h1 := (hU_der.hasFDerivAt.comp (h₀, x₀) h_snd).fun_sub h_fst
    refine h1.congr_fderiv ?_
    ext <;> simp
  have hcomp : fderiv ℝ F (h₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      deriv (U0 lam) x₀ • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [hF_der.fderiv]
  have hd_ne : deriv (U0 lam) x₀ ≠ 0 := (deriv_U0_L_turn_neg hh₀).ne
  have invF : (fderiv ℝ F (h₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hcomp]
    refine ⟨(ContinuousLinearEquiv.equivOfInverse
      (deriv (U0 lam) x₀ • ContinuousLinearMap.id ℝ ℝ)
      ((deriv (U0 lam) x₀)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (fun y ↦ by simp [inv_mul_cancel_left₀ hd_ne])
      (fun y ↦ by simp [mul_inv_cancel_left₀ hd_ne])), rfl⟩
  refine ⟨F, cdf, invF, ?_⟩
  set g := cdf.implicitFunction (by simp) invF
  have hg_at : g h₀ = x₀ := cdf.implicitFunction_apply_self (by simp) invF
  have hg_cont : ContinuousAt g h₀ := (cdf.contDiffAt_implicitFunction (by simp) invF).continuousAt
  have hg_eq : ∀ᶠ h in 𝓝 h₀, F (h, g h) = F (h₀, x₀) :=
    cdf.eventually_apply_implicitFunction (by simp) invF
  have hL_cont : ContinuousAt (L_turn lam) h₀ := (analyticAt_L_turn hh₀).continuousAt
  have hU_neg : ∀ᶠ x in 𝓝 x₀, deriv (U0 lam) x < 0 :=
    ((contDiff_U0 lam).continuous_deriv (by simp)).continuousAt.eventually
      (Iio_mem_nhds (deriv_U0_L_turn_neg hh₀))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hU_neg
  have h_inj : InjOn (U0 lam) (Metric.ball x₀ ε) := by
    refine (strictAntiOn_of_deriv_neg (convex_ball x₀ ε) (contDiff_U0 lam).continuous.continuousOn
      (fun x hx ↦ hball (interior_subset hx))).injOn
  filter_upwards [Ioo_mem_nhds hh₀.1 hh₀.2, hg_eq,
    hg_cont.eventually (hg_at ▸ Metric.ball_mem_nhds x₀ hε),
    hL_cont.eventually (Metric.ball_mem_nhds x₀ hε)] with h hh hFg hg_ball hL_ball
  · have hF0 : F (h₀, x₀) = 0 := by simp [F, x₀, U0_L_turn hh₀]
    rw [hF0, sub_eq_zero] at hFg
    have hg_mem : g h ∈ Metric.ball x₀ ε := by simpa [hg_at, Metric.mem_ball] using hg_ball
    exact h_inj hL_ball hg_mem ((U0_L_turn hh).trans hFg.symm)

/-- `R_turn lam` agrees locally near `h₀ ∈ (0, h_bnd lam)` with `ContDiffAt.implicitFunction`
for `F(h, x) = U0 lam x - h`. -/
lemma R_turn_eventuallyEq_implicitFunction {lam h₀ : ℝ} (hh₀ : h₀ ∈ Ioo 0 (h_bnd lam)) :
    ∃ (F : ℝ × ℝ → ℝ) (cdf : ContDiffAt ℝ ⊤ F (h₀, R_turn lam h₀))
      (invF : (fderiv ℝ F (h₀, R_turn lam h₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible),
      R_turn lam =ᶠ[𝓝 h₀] cdf.implicitFunction (by simp) invF := by
  let x₀ := R_turn lam h₀
  let F : ℝ × ℝ → ℝ := fun p ↦ U0 lam p.2 - p.1
  have cdf : ContDiffAt ℝ ⊤ F (h₀, x₀) :=
    ((contDiff_U0 lam).contDiffAt.comp (h₀, x₀) contDiffAt_snd).sub contDiffAt_fst
  have hU_der : HasDerivAt (U0 lam) (deriv (U0 lam) x₀) x₀ :=
    (hasDerivAt_U0 lam x₀).congr_deriv (deriv_U0 lam x₀).symm
  have hF_der : HasFDerivAt F
      (deriv (U0 lam) x₀ • ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) (h₀, x₀) := by
    have h_snd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (h₀, x₀) :=
      hasFDerivAt_snd
    have h_fst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (h₀, x₀) :=
      hasFDerivAt_fst
    have h1 := (hU_der.hasFDerivAt.comp (h₀, x₀) h_snd).fun_sub h_fst
    refine h1.congr_fderiv ?_
    ext <;> simp
  have hcomp : fderiv ℝ F (h₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      deriv (U0 lam) x₀ • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp [hF_der.fderiv]
  have hd_ne : deriv (U0 lam) x₀ ≠ 0 := (deriv_U0_R_turn_pos hh₀).ne'
  have invF : (fderiv ℝ F (h₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hcomp]
    refine ⟨(ContinuousLinearEquiv.equivOfInverse
      (deriv (U0 lam) x₀ • ContinuousLinearMap.id ℝ ℝ)
      ((deriv (U0 lam) x₀)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (fun y ↦ by simp [inv_mul_cancel_left₀ hd_ne])
      (fun y ↦ by simp [mul_inv_cancel_left₀ hd_ne])), rfl⟩
  refine ⟨F, cdf, invF, ?_⟩
  set g := cdf.implicitFunction (by simp) invF
  have hg_at : g h₀ = x₀ := cdf.implicitFunction_apply_self (by simp) invF
  have hg_cont : ContinuousAt g h₀ := (cdf.contDiffAt_implicitFunction (by simp) invF).continuousAt
  have hg_eq : ∀ᶠ h in 𝓝 h₀, F (h, g h) = F (h₀, x₀) :=
    cdf.eventually_apply_implicitFunction (by simp) invF
  have hR_cont : ContinuousAt (R_turn lam) h₀ := (analyticAt_R_turn hh₀).continuousAt
  have hU_pos : ∀ᶠ x in 𝓝 x₀, 0 < deriv (U0 lam) x :=
    ((contDiff_U0 lam).continuous_deriv (by simp)).continuousAt.eventually
      (Ioi_mem_nhds (deriv_U0_R_turn_pos hh₀))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hU_pos
  have h_inj : InjOn (U0 lam) (Metric.ball x₀ ε) := by
    refine (strictMonoOn_of_deriv_pos (convex_ball x₀ ε) (contDiff_U0 lam).continuous.continuousOn
      (fun x hx ↦ hball (interior_subset hx))).injOn
  filter_upwards [Ioo_mem_nhds hh₀.1 hh₀.2, hg_eq,
    hg_cont.eventually (hg_at ▸ Metric.ball_mem_nhds x₀ hε),
    hR_cont.eventually (Metric.ball_mem_nhds x₀ hε)] with h hh hFg hg_ball hR_ball
  · have hF0 : F (h₀, x₀) = 0 := by simp [F, x₀, U0_R_turn hh₀]
    rw [hF0, sub_eq_zero] at hFg
    have hg_mem : g h ∈ Metric.ball x₀ ε := by simpa [hg_at, Metric.mem_ball] using hg_ball
    exact h_inj hR_ball hg_mem ((U0_R_turn hh).trans hFg.symm)

end NormalizedPotential

section NormalizedMoments

/-- Normalized Abelian integral moment `J_norm lam i h = ∫_{L(h)}^{R(h)} x^{i - 1/2} √(h - U0(x)) dx`. -/
def J_norm (lam : ℝ) (i : ℤ) (h : ℝ) : ℝ :=
  ∫ x in L_turn lam h..R_turn lam h, x ^ ((i : ℝ) - 1 / 2) * Real.sqrt (h - U0 lam x)

/-- `s`-parameterized density `G_dens lam i s = (1 + w(s))^{i - 1/2} * w'(s)`. -/
def G_dens (lam : ℝ) (i : ℤ) (s : ℝ) : ℝ :=
  (1 + w_param lam s) ^ ((i : ℝ) - 1 / 2) * deriv (w_param lam) s

/-- Even rescaled moment `H_moment lam i s = ∫_{-1}^1 G_dens(s * u) √(1 - u^2) du`. -/
def H_moment (lam : ℝ) (i : ℤ) (s : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, G_dens lam i (s * u) * Real.sqrt (1 - u ^ 2)

/-- Turning-point density `D_norm lam i v`. -/
def D_norm (lam : ℝ) (i : ℤ) (v : ℝ) : ℝ :=
  L_turn lam v ^ ((i : ℝ) - 1 / 2) / (-deriv (U0 lam) (L_turn lam v)) +
    R_turn lam v ^ ((i : ℝ) - 1 / 2) / deriv (U0 lam) (R_turn lam v)

/-- Desingularized density `T_norm lam i v = (G_dens(√v) + G_dens(-√v)) / 2` (equals `√v * D_norm lam i v` for `v > 0`). -/
def T_norm (lam : ℝ) (i : ℤ) (v : ℝ) : ℝ :=
  (G_dens lam i (Real.sqrt v) + G_dens lam i (-Real.sqrt v)) / 2

/-- Semicircle moment `W_moment n = ∫_{-1}^1 u^{2n} √(1 - u^2) du`. -/
def W_moment (n : ℕ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, u ^ (2 * n) * Real.sqrt (1 - u ^ 2)

/-- `n`-th Taylor coefficient of `T_norm lam i` at `0`, i.e., `(2n)`-th Taylor coefficient of `G_dens lam i` at `0`. -/
def a_coeff (lam : ℝ) (i : ℤ) (n : ℕ) : ℝ :=
  iteratedDeriv (2 * n) (G_dens lam i) 0 / (2 * n)!

lemma analyticAt_rpow_const {x : ℝ} (hx : 0 < x) (r : ℝ) :
    AnalyticAt ℝ (fun y : ℝ ↦ y ^ r) x := by
  have ha : AnalyticAt ℝ (fun y : ℝ ↦ Real.exp (r * Real.log y)) x :=
    (analyticAt_const.mul (analyticAt_log hx)).rexp'
  refine ha.congr ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  rw [Real.rpow_def_of_pos hy, mul_comm]

lemma analyticAt_G_dens {lam : ℝ} (i : ℤ) {s : ℝ} (hs : |s| < Real.sqrt (h_bnd lam)) :
    AnalyticAt ℝ (G_dens lam i) s := by
  unfold G_dens
  have h1 : AnalyticAt ℝ (fun t ↦ 1 + w_param lam t) s :=
    analyticAt_const.add (analyticAt_w_param hs)
  have hpow : AnalyticAt ℝ (fun t ↦ (1 + w_param lam t) ^ ((i : ℝ) - 1 / 2)) s :=
    (analyticAt_rpow_const (one_add_w_param_pos hs) ((i : ℝ) - 1 / 2)).comp
      (f := fun t ↦ 1 + w_param lam t) h1
  exact hpow.mul (analyticAt_w_param hs).deriv

lemma G_dens_zero (lam : ℝ) (i : ℤ) : G_dens lam i 0 = 1 := by
  simp [G_dens]

lemma T_norm_zero (lam : ℝ) (i : ℤ) : T_norm lam i 0 = 1 := by
  simp [T_norm, G_dens_zero]

lemma T_norm_eq_sqrt_mul_D_norm {lam v : ℝ} (i : ℤ) (hv : v ∈ Ioo 0 (h_bnd lam)) :
    T_norm lam i v = Real.sqrt v * D_norm lam i v := by
  have hs_pos : |Real.sqrt v| < Real.sqrt (h_bnd lam) := abs_sqrt_lt_of_mem_Ioo hv
  have hs_neg : |-Real.sqrt v| < Real.sqrt (h_bnd lam) := abs_neg_sqrt_lt_of_mem_Ioo hv
  have hsq_pos : Real.sqrt v > 0 := Real.sqrt_pos.mpr hv.1
  have hderiv_eq : ∀ s : ℝ, |s| < Real.sqrt (h_bnd lam) →
      deriv (U0 lam) (1 + w_param lam s) * deriv (w_param lam) s = 2 * s := by
    intro s hs
    have hcomp : HasDerivAt (fun t ↦ U0 lam (1 + w_param lam t)) (2 * s) s := by
      have hev : (fun t ↦ U0 lam (1 + w_param lam t)) =ᶠ[𝓝 s] fun t ↦ t ^ 2 := by
        filter_upwards [continuous_abs.continuousAt.eventually (Iio_mem_nhds hs)] with t ht
        exact U0_one_add_w_param ht
      exact ((hasDerivAt_pow 2 s).congr_deriv (by norm_num)).congr_of_eventuallyEq hev
    have hw_der : HasDerivAt (fun t ↦ 1 + w_param lam t) (deriv (w_param lam) s) s :=
      ((hasDerivAt_const s (1 : ℝ)).fun_add (analyticAt_w_param hs).differentiableAt.hasDerivAt).congr_deriv
        (zero_add _)
    have hU_der : HasDerivAt (U0 lam) (deriv (U0 lam) (1 + w_param lam s)) (1 + w_param lam s) :=
      (hasDerivAt_U0 lam _).congr_deriv (deriv_U0 lam _).symm
    have hcomp' : HasDerivAt (U0 lam ∘ fun t ↦ 1 + w_param lam t) (2 * s) s := hcomp
    exact (hU_der.comp s hw_der).unique hcomp'
  have hR_der : deriv (w_param lam) (Real.sqrt v) =
      2 * Real.sqrt v / deriv (U0 lam) (R_turn lam v) := by
    have h := hderiv_eq (Real.sqrt v) hs_pos
    have h1 : deriv (U0 lam) (R_turn lam v) * deriv (w_param lam) (Real.sqrt v) = 2 * Real.sqrt v := h
    have hne : deriv (U0 lam) (R_turn lam v) ≠ 0 := (deriv_U0_R_turn_pos hv).ne'
    field_simp [hne]; linarith
  have hL_der : deriv (w_param lam) (-Real.sqrt v) =
      2 * Real.sqrt v / (-deriv (U0 lam) (L_turn lam v)) := by
    have h := hderiv_eq (-Real.sqrt v) hs_neg
    have h1 : deriv (U0 lam) (L_turn lam v) * deriv (w_param lam) (-Real.sqrt v) =
        2 * (-Real.sqrt v) := h
    have hne : deriv (U0 lam) (L_turn lam v) ≠ 0 := (deriv_U0_L_turn_neg hv).ne
    field_simp [hne]; linarith
  simp only [T_norm, G_dens, D_norm]
  change (R_turn lam v ^ ((i : ℝ) - 1 / 2) * deriv (w_param lam) (Real.sqrt v) +
      L_turn lam v ^ ((i : ℝ) - 1 / 2) * deriv (w_param lam) (-Real.sqrt v)) / 2 = _
  rw [hR_der, hL_der]
  ring

lemma J_norm_eq_mul_H_moment {lam h : ℝ} (i : ℤ) (hh : h ∈ Ioo 0 (h_bnd lam)) :
    J_norm lam i h = h * H_moment lam i (Real.sqrt h) := by
  have hs_pos : Real.sqrt h > 0 := Real.sqrt_pos.mpr hh.1
  have hsb : Real.sqrt h < Real.sqrt (h_bnd lam) := Real.sqrt_lt_sqrt hh.1.le hh.2
  let xmap : ℝ → ℝ := fun u ↦ 1 + w_param lam (Real.sqrt h * u)
  let xmap' : ℝ → ℝ := fun u ↦ Real.sqrt h * deriv (w_param lam) (Real.sqrt h * u)
  have hmem : ∀ u ∈ uIcc (-1 : ℝ) 1, |Real.sqrt h * u| < Real.sqrt (h_bnd lam) := by
    intro u hu
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), mem_Icc] at hu
    rw [abs_mul, abs_of_pos hs_pos]
    have habsu : |u| ≤ 1 := abs_le.mpr hu
    nlinarith
  have hxmap_deriv : ∀ u ∈ uIcc (-1 : ℝ) 1, HasDerivAt xmap (xmap' u) u := by
    intro u hu
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.sqrt h * t) (Real.sqrt h) u := by
      simpa using (hasDerivAt_id u).const_mul (Real.sqrt h)
    have hw : HasDerivAt (w_param lam) (deriv (w_param lam) (Real.sqrt h * u)) (Real.sqrt h * u) :=
      (analyticAt_w_param (hmem u hu)).differentiableAt.hasDerivAt
    exact ((hasDerivAt_const u (1 : ℝ)).fun_add (hw.comp u hlin)).congr_deriv (by ring)
  have hxmap'_cont : ContinuousOn xmap' (uIcc (-1 : ℝ) 1) := by
    refine continuousOn_const.mul ?_
    intro u hu
    have ha : AnalyticAt ℝ (fun t ↦ deriv (w_param lam) (Real.sqrt h * t)) u :=
      (analyticAt_w_param (hmem u hu)).deriv.comp (f := fun t ↦ Real.sqrt h * t)
        (analyticAt_const.mul analyticAt_id)
    exact ha.continuousAt.continuousWithinAt
  let g : ℝ → ℝ := fun x ↦ x ^ ((i : ℝ) - 1 / 2) * Real.sqrt (h - U0 lam x)
  have hg_cont : ContinuousOn g (xmap '' uIcc (-1 : ℝ) 1) := by
    rintro x ⟨u, hu, rfl⟩
    have hpos : 0 < xmap u := one_add_w_param_pos (hmem u hu)
    refine ContinuousAt.continuousWithinAt ?_
    refine (ContinuousAt.rpow_const continuousAt_id (Or.inl hpos.ne')).mul ?_
    exact (continuousAt_const.sub (contDiff_U0 lam).continuous.continuousAt).sqrt
  have hcov := intervalIntegral.integral_comp_mul_deriv' hxmap_deriv hxmap'_cont hg_cont
  have hxmapa : xmap (-1) = L_turn lam h := by simp [xmap, L_turn]
  have hxmapb : xmap 1 = R_turn lam h := by simp [xmap, R_turn]
  rw [hxmapa, hxmapb] at hcov
  have hcov' : (∫ x in (-1 : ℝ)..1, (g ∘ xmap) x * xmap' x) = J_norm lam i h := hcov
  rw [← hcov']
  unfold H_moment G_dens
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  have hU : h - U0 lam (xmap u) = h * (1 - u ^ 2) := by
    change h - U0 lam (1 + w_param lam (Real.sqrt h * u)) = _
    rw [U0_one_add_w_param (hmem u hu), mul_pow, Real.sq_sqrt hh.1.le]
    ring
  have hsq : Real.sqrt (h - U0 lam (xmap u)) = Real.sqrt h * Real.sqrt (1 - u ^ 2) := by
    rw [hU, Real.sqrt_mul hh.1.le]
  simp only [g, Function.comp_apply, xmap, xmap', hsq]
  have hhh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.1.le
  calc
    (1 + w_param lam (Real.sqrt h * u)) ^ ((i : ℝ) - 1 / 2) *
        (Real.sqrt h * Real.sqrt (1 - u ^ 2)) *
        (Real.sqrt h * deriv (w_param lam) (Real.sqrt h * u))
      = (Real.sqrt h * Real.sqrt h) *
          ((1 + w_param lam (Real.sqrt h * u)) ^ ((i : ℝ) - 1 / 2) *
            deriv (w_param lam) (Real.sqrt h * u) * Real.sqrt (1 - u ^ 2)) := by ring
    _ = h * ((1 + w_param lam (Real.sqrt h * u)) ^ ((i : ℝ) - 1 / 2) *
          deriv (w_param lam) (Real.sqrt h * u) * Real.sqrt (1 - u ^ 2)) := by rw [hhh]

lemma W_moment_odd_zero (k : ℕ) :
    ∫ u in (-1 : ℝ)..1, u ^ (2 * k + 1) * Real.sqrt (1 - u ^ 2) = 0 := by
  have hodd : ∀ u : ℝ, (-u) ^ (2 * k + 1) * Real.sqrt (1 - (-u) ^ 2) =
      -(u ^ (2 * k + 1) * Real.sqrt (1 - u ^ 2)) := by
    intro u
    rw [neg_pow, show (-1 : ℝ) ^ (2 * k + 1) = -1 by simp [pow_add], neg_sq]
    ring
  have h1 : (∫ u in (-1 : ℝ)..1, u ^ (2 * k + 1) * Real.sqrt (1 - u ^ 2)) =
      ∫ u in (-1 : ℝ)..1, (-u) ^ (2 * k + 1) * Real.sqrt (1 - (-u) ^ 2) := by
    have hcomp := (intervalIntegral.integral_comp_neg
      (fun u : ℝ ↦ u ^ (2 * k + 1) * Real.sqrt (1 - u ^ 2)) (a := -1) (b := 1)).symm
    simpa [neg_sq] using hcomp
  have h2 : (∫ u in (-1 : ℝ)..1, (-u) ^ (2 * k + 1) * Real.sqrt (1 - (-u) ^ 2)) =
      -(∫ u in (-1 : ℝ)..1, u ^ (2 * k + 1) * Real.sqrt (1 - u ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u _ ↦ hodd u
  linarith

lemma W_moment_pos (n : ℕ) : 0 < W_moment n := by
  unfold W_moment
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (2 * n) * Real.sqrt (1 - u ^ 2)) (Icc (-1) 1) := by
    fun_prop
  refine intervalIntegral.integral_pos (by norm_num) hcont ?_ ⟨1 / 2, by norm_num, ?_⟩
  · intro u _
    exact mul_nonneg (pow_nonneg (sq_nonneg u) n |> fun h ↦ by simpa [pow_mul] using h)
      (Real.sqrt_nonneg _)
  · exact mul_pos (by positivity) (Real.sqrt_pos.mpr (by norm_num))

lemma W_moment_le_two (n : ℕ) : W_moment n ≤ 2 := by
  unfold W_moment
  have h1 : (∫ u in (-1 : ℝ)..1, u ^ (2 * n) * Real.sqrt (1 - u ^ 2)) ≤
      ∫ _u in (-1 : ℝ)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ (by simp) ?_
    · exact ContinuousOn.intervalIntegrable (by fun_prop)
    · intro u hu
      have hu1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      have hpow : u ^ (2 * n) ≤ 1 := by
        rw [pow_mul]
        exact pow_le_one₀ (sq_nonneg u) hu1
      have hsq : Real.sqrt (1 - u ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_one]
        linarith [sq_nonneg u]
      nlinarith [pow_nonneg (sq_nonneg u) n, Real.sqrt_nonneg (1 - u ^ 2)]
  norm_num at h1
  exact h1

/-- `W_moment` in terms of `integral_sin_pow`: `W_moment n = ∫ θ in 0..π, (cos θ)^(2n) * (sin θ)^2`. -/
lemma W_moment_eq_trig (n : ℕ) :
    W_moment n = ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * n) * Real.sin θ ^ 2 := by
  unfold W_moment
  have hcov := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi)
    (f := fun θ ↦ -Real.cos θ) (f' := Real.sin)
    (g := fun u ↦ u ^ (2 * n) * Real.sqrt (1 - u ^ 2))
    (fun θ _ ↦ (Real.hasDerivAt_cos θ).neg.congr_deriv (by ring))
    Real.continuous_sin.continuousOn
    (by fun_prop)
  simp only [Real.cos_zero, Real.cos_pi, neg_neg, Function.comp_apply] at hcov
  rw [← hcov]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have hθ' : θ ∈ Icc 0 Real.pi := by rwa [uIcc_of_le Real.pi_pos.le] at hθ
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ'
  have h1c : 1 - (-Real.cos θ) ^ 2 = Real.sin θ ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq θ
    rw [neg_sq]
    linarith
  rw [neg_pow, show (-1 : ℝ) ^ (2 * n) = 1 by simp, one_mul, h1c, Real.sqrt_sq hsin_nn]
  ring

lemma W_moment_zero : W_moment 0 = Real.pi / 2 := by
  rw [W_moment_eq_trig 0]
  simp only [mul_zero, pow_zero, one_mul]
  have h2 := integral_sin_pow_even 1
  simp only [Nat.reduceMul] at h2
  linarith

lemma W_moment_one : W_moment 1 = Real.pi / 8 := by
  rw [W_moment_eq_trig 1]
  have hsimp : (fun θ : ℝ ↦ Real.cos θ ^ (2 * 1) * Real.sin θ ^ 2) =
      fun θ ↦ Real.sin θ ^ 2 - Real.sin θ ^ 4 := by
    ext θ
    have hcs := Real.cos_sq_add_sin_sq θ
    have hcos : Real.cos θ ^ (2 * 1) = 1 - Real.sin θ ^ 2 := by
      rw [mul_one]; linarith
    rw [hcos]; ring
  rw [hsimp, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hs2 := integral_sin_pow_even 1
  have hs4 := integral_sin_pow_even 2
  simp only [Nat.reduceMul] at hs2 hs4
  norm_num at hs4
  linarith

lemma W_moment_two : W_moment 2 = Real.pi / 16 := by
  rw [W_moment_eq_trig 2]
  have hsimp : (fun θ : ℝ ↦ Real.cos θ ^ (2 * 2) * Real.sin θ ^ 2) =
      fun θ ↦ Real.sin θ ^ 2 - 2 * Real.sin θ ^ 4 + Real.sin θ ^ 6 := by
    ext θ
    have hcs := Real.cos_sq_add_sin_sq θ
    have hcos : Real.cos θ ^ (2 * 2) = (1 - Real.sin θ ^ 2) ^ 2 := by
      rw [show 2 * 2 = 2 * 2 by rfl, pow_mul, show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by linarith]
    rw [hcos]; ring
  rw [hsimp, intervalIntegral.integral_add
      ((Continuous.intervalIntegrable (by fun_prop) _ _).sub
        (Continuous.intervalIntegrable (by fun_prop) _ _))
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul]
  have hs2 := integral_sin_pow_even 1
  have hs4 := integral_sin_pow_even 2
  have hs6 := integral_sin_pow_even 3
  simp only [Nat.reduceMul] at hs2 hs4 hs6
  norm_num at hs4 hs6
  linarith

/-- Radius of convergence and power series expansion of `H_moment lam i` near `0`. -/
lemma H_moment_hasFPowerSeriesAt_zero (lam : ℝ) (i : ℤ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ Real.sqrt (h_bnd lam) ∧
      (∀ h : ℝ, |h| < r ^ 2 →
        Summable (fun n : ℕ ↦ a_coeff lam i n * W_moment n * h ^ n)) ∧
      (∀ s : ℝ, |s| < r →
        HasSum (fun n : ℕ ↦ a_coeff lam i n * W_moment n * s ^ (2 * n)) (H_moment lam i s)) := by
  have ha0 : AnalyticAt ℝ (G_dens lam i) 0 :=
    analyticAt_G_dens i (by simpa using Real.sqrt_pos.mpr (h_bnd_pos lam))
  obtain ⟨R, hR⟩ := ha0.hasFPowerSeriesAt
  obtain ⟨r', hr'0, hr'R⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR.r_pos
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr'0)
  let r : ℝ := min ((r' : ℝ) / 2) (Real.sqrt (h_bnd lam) / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (div_pos (Real.sqrt_pos.mpr (h_bnd_pos lam)) two_pos)
  have hr_le : r ≤ Real.sqrt (h_bnd lam) :=
    (min_le_right _ _).trans (by linarith [Real.sqrt_nonneg (h_bnd lam)])
  have hlt_R : ENNReal.ofReal r < R := by
    have hlt_r' : r < (r' : ℝ) := (min_le_left _ _).trans_lt (by linarith)
    calc
      ENNReal.ofReal r < (r' : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_r'
      _ < R := hr'R
  let g : ℕ → ℝ := fun k ↦ iteratedDeriv k (G_dens lam i) 0 / (k ! : ℝ)
  have hr_sum_norm : Summable (fun k : ℕ ↦ |g k| * r ^ k) := by
    have hr'_ball : (r' : ℝ) ∈ Metric.eball (0 : ℝ) R := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_pos hr'_pos,
        ENNReal.ofReal_coe_nnreal]
      exact hr'R
    have hsum_r' := (hR.hasSum hr'_ball).summable
    have htend : Tendsto (fun k : ℕ ↦ g k * (r' : ℝ) ^ k) atTop (𝓝 0) := by
      have h' : (fun k : ℕ ↦ g k * (r' : ℝ) ^ k) =
          fun k ↦ ((FormalMultilinearSeries.ofScalars ℝ fun n ↦
            iteratedDeriv n (G_dens lam i) 0 / (n ! : ℝ)) k fun _ ↦ (r' : ℝ)) := by
        ext k
        simp [g, FormalMultilinearSeries.apply_eq_prod_smul_coeff, mul_comm]
      rw [h']
      simpa [Nat.cofinite_eq_atTop] using hsum_r'.tendsto_cofinite_zero
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 one_pos
    have hgeom : Summable (fun k : ℕ ↦ (r / (r' : ℝ)) ^ k) :=
      summable_geometric_of_lt_one (by positivity) (by
        rw [div_lt_one hr'_pos]
        exact (min_le_left _ _).trans_lt (by linarith))
    rw [← summable_nat_add_iff N] at hgeom ⊢
    refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hNk := hN (k + N) (Nat.le_add_left N k)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_pow, abs_of_pos hr'_pos] at hNk
    have hr_eq : r = (r / (r' : ℝ)) * (r' : ℝ) := by field_simp [hr'_pos.ne']
    conv_lhs => rw [hr_eq, mul_pow]
    calc
      |g (k + N)| * ((r / (r' : ℝ)) ^ (k + N) * (r' : ℝ) ^ (k + N))
        = (|g (k + N)| * (r' : ℝ) ^ (k + N)) * (r / (r' : ℝ)) ^ (k + N) := by ring
      _ ≤ 1 * (r / (r' : ℝ)) ^ (k + N) := by gcongr
      _ = (r / (r' : ℝ)) ^ (k + N) := one_mul _
  refine ⟨r, hr_pos, hr_le, ?_, ?_⟩
  · intro h hh
    have hsub : Summable (fun n : ℕ ↦ |g (2 * n)| * r ^ (2 * n)) :=
      hr_sum_norm.comp_injective (fun a b hab ↦ by linarith)
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ 2 * (|g (2 * n)| * r ^ (2 * n)))
      (hsub.mul_left 2) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (W_moment_pos n)]
    have hpow : |h| ^ n ≤ r ^ (2 * n) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg h) hh.le n
    have ha_eq : |a_coeff lam i n| = |g (2 * n)| := rfl
    rw [ha_eq]
    calc
      |g (2 * n)| * W_moment n * |h| ^ n
        ≤ |g (2 * n)| * 2 * r ^ (2 * n) := by
          gcongr
          exact W_moment_le_two n
      _ = 2 * (|g (2 * n)| * r ^ (2 * n)) := by ring
  · intro s hs
    have hG_sum : ∀ u ∈ Icc (-1 : ℝ) 1,
        HasSum (fun k : ℕ ↦ g k * (s * u) ^ k * Real.sqrt (1 - u ^ 2))
          (G_dens lam i (s * u) * Real.sqrt (1 - u ^ 2)) := by
      intro u hu
      have hsu : |s * u| < r := by
        rw [abs_mul]
        have hu1 : |u| ≤ 1 := abs_le.mpr hu
        nlinarith [abs_nonneg s]
      have hball : s * u ∈ Metric.eball (0 : ℝ) R := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
        exact ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hsu).trans hlt_R
      have hs0 := (hR.hasSum hball).mul_right (Real.sqrt (1 - u ^ 2))
      rw [zero_add] at hs0
      refine hs0.congr_fun fun k ↦ ?_
      simp [g, FormalMultilinearSeries.apply_eq_prod_smul_coeff, mul_comm, mul_left_comm]
    let μ := volume.restrict (Ioc (-1 : ℝ) 1)
    let F : ℕ → ℝ → ℝ := fun k u ↦ g k * (s * u) ^ k * Real.sqrt (1 - u ^ 2)
    have hF_int : ∀ k, Integrable (F k) μ := fun k ↦
      (Continuous.intervalIntegrable (by fun_prop) (-1) 1).1
    have hF_bound : ∀ k, ∫⁻ u, ‖F k u‖ₑ ∂μ ≤ ENNReal.ofReal (2 * (|g k| * r ^ k)) := by
      intro k
      calc
        ∫⁻ u, ‖F k u‖ₑ ∂μ
          ≤ ∫⁻ _u, ENNReal.ofReal (|g k| * r ^ k) ∂μ := by
            refine lintegral_mono_ae ?_
            rw [ae_restrict_iff' measurableSet_Ioc]
            filter_upwards with u hu
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)]
            have hu1 : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le, hu.2⟩
            have hsu : |s * u| ≤ r := by rw [abs_mul]; nlinarith [abs_nonneg s]
            have hsq : Real.sqrt (1 - u ^ 2) ≤ 1 := by
              rw [Real.sqrt_le_one]; linarith [sq_nonneg u]
            rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _)]
            calc
              |g k| * |s * u| ^ k * Real.sqrt (1 - u ^ 2)
                ≤ |g k| * r ^ k * 1 := by gcongr
              _ = |g k| * r ^ k := mul_one _
        _ = ENNReal.ofReal (|g k| * r ^ k) * μ univ := lintegral_const _
        _ = ENNReal.ofReal (2 * (|g k| * r ^ k)) := by
          have hvol : μ univ = ENNReal.ofReal 2 := by
            simp [μ, Real.volume_Ioc]; norm_num
          rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
          ring_nf
    have h_int_sum : Summable (fun k : ℕ ↦ ∫ u, ‖F k u‖ ∂μ) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
        (fun k ↦ ?_) (hr_sum_norm.mul_left 2)
      have h_le : ∫⁻ u, ‖F k u‖ₑ ∂μ ≤ ENNReal.ofReal (2 * (|g k| * r ^ k)) := hF_bound k
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int k)] at h_le
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_le
    have h_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int h_int_sum
    have h_lhs : (∫ u, ∑' k, F k u ∂μ) = H_moment lam i s := by
      unfold H_moment
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      exact (hG_sum u ⟨hu.1.le, hu.2⟩).tsum_eq
    have h_rhs : (∑' k, ∫ u, F k u ∂μ) = ∑' n : ℕ, a_coeff lam i n * W_moment n * s ^ (2 * n) := by
      let a_term : ℕ → ℝ := fun k ↦ g k * s ^ k * ∫ u in (-1 : ℝ)..1, u ^ k * Real.sqrt (1 - u ^ 2)
      have hterm : ∀ k : ℕ, (∫ u, F k u ∂μ) = a_term k := by
        intro k
        rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        have hF_eq : (fun u ↦ F k u) = fun u ↦ (g k * s ^ k) * (u ^ k * Real.sqrt (1 - u ^ 2)) := by
          ext u; simp [F, mul_pow]; ring
        rw [hF_eq, intervalIntegral.integral_const_mul]
      simp_rw [hterm]
      have hsum_k : Summable a_term := by
        refine Summable.of_norm_bounded (g := fun k ↦ 2 * (|g k| * r ^ k)) (hr_sum_norm.mul_left 2) fun k ↦ ?_
        rw [← hterm k, Real.norm_eq_abs]
        have h_le : ∫ u, ‖F k u‖ ∂μ ≤ 2 * (|g k| * r ^ k) := by
          have := hF_bound k
          rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int k)] at this
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp this
        exact (MeasureTheory.abs_integral_le_integral_abs).trans h_le
      have h_even : Summable (fun k : ℕ ↦ a_term (2 * k)) :=
        hsum_k.comp_injective (fun a b (hab : 2 * a = 2 * b) ↦ Nat.mul_left_cancel two_pos hab)
      have h_odd : Summable (fun k : ℕ ↦ a_term (2 * k + 1)) :=
        hsum_k.comp_injective
          (fun a b (hab : 2 * a + 1 = 2 * b + 1) ↦ Nat.mul_left_cancel two_pos (Nat.succ.inj hab))
      rw [← (tsum_even_add_odd h_even h_odd)]
      have hodd_sum : (∑' k : ℕ, a_term (2 * k + 1)) = 0 := by
        simp [a_term, W_moment_odd_zero]
      rw [hodd_sum, add_zero]
      refine tsum_congr fun n ↦ ?_
      simp only [a_term, a_coeff, W_moment, g]
      ring
    -- Wait: we need HasSum, not just tsum equality!
    rw [h_lhs, h_rhs] at h_tsum
    have hsum_n : Summable (fun n : ℕ ↦ a_coeff lam i n * W_moment n * s ^ (2 * n)) := by
      have hsub : Summable (fun n : ℕ ↦ |g (2 * n)| * r ^ (2 * n)) :=
        hr_sum_norm.comp_injective (fun a b hab ↦ by linarith)
      refine Summable.of_norm_bounded (g := fun n ↦ 2 * (|g (2 * n)| * r ^ (2 * n)))
        (hsub.mul_left 2) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (W_moment_pos n)]
      have ha_eq : |a_coeff lam i n| = |g (2 * n)| := rfl
      rw [ha_eq]
      have hs_le : |s| ^ (2 * n) ≤ r ^ (2 * n) := pow_le_pow_left₀ (abs_nonneg s) hs.le (2 * n)
      calc
        |g (2 * n)| * W_moment n * |s| ^ (2 * n)
          ≤ |g (2 * n)| * 2 * r ^ (2 * n) := by gcongr; exact W_moment_le_two n
        _ = 2 * (|g (2 * n)| * r ^ (2 * n)) := by ring
    rw [← h_tsum]
    exact hsum_n.hasSum

/-- Radius `r_conv lam i > 0` for the Taylor series of `H_moment lam i` around `0`. -/
def r_conv (lam : ℝ) (i : ℤ) : ℝ :=
  Classical.choose (H_moment_hasFPowerSeriesAt_zero lam i)

lemma r_conv_pos (lam : ℝ) (i : ℤ) : 0 < r_conv lam i :=
  (Classical.choose_spec (H_moment_hasFPowerSeriesAt_zero lam i)).1

lemma r_conv_le_sqrt_h_bnd (lam : ℝ) (i : ℤ) : r_conv lam i ≤ Real.sqrt (h_bnd lam) :=
  (Classical.choose_spec (H_moment_hasFPowerSeriesAt_zero lam i)).2.1

lemma summable_K_series {lam : ℝ} (i : ℤ) {h : ℝ} (hh : |h| < (r_conv lam i) ^ 2) :
    Summable (fun n : ℕ ↦ a_coeff lam i n * W_moment n * h ^ n) :=
  (Classical.choose_spec (H_moment_hasFPowerSeriesAt_zero lam i)).2.2.1 h hh

lemma hasSum_H_moment {lam : ℝ} (i : ℤ) {s : ℝ} (hs : |s| < r_conv lam i) :
    HasSum (fun n : ℕ ↦ a_coeff lam i n * W_moment n * s ^ (2 * n)) (H_moment lam i s) :=
  (Classical.choose_spec (H_moment_hasFPowerSeriesAt_zero lam i)).2.2.2 s hs

/-- Analytic extension of `J_norm lam i h / h` across `h = 0` to `(-r^2, h_bnd lam)`. -/
def K_norm (lam : ℝ) (i : ℤ) (h : ℝ) : ℝ :=
  if 0 ≤ h then H_moment lam i (Real.sqrt h) else ∑' n : ℕ, a_coeff lam i n * W_moment n * h ^ n

lemma K_norm_eq_J_norm_div {lam h : ℝ} (i : ℤ) (hh : h ∈ Ioo 0 (h_bnd lam)) :
    K_norm lam i h = J_norm lam i h / h := by
  simp only [K_norm, hh.1.le, ↓reduceIte]
  rw [J_norm_eq_mul_H_moment i hh, mul_div_cancel_left₀ _ hh.1.ne']

lemma K_norm_eq_tsum {lam : ℝ} (i : ℤ) {h : ℝ} (hh : |h| < (r_conv lam i) ^ 2) :
    K_norm lam i h = ∑' n : ℕ, a_coeff lam i n * W_moment n * h ^ n := by
  by_cases h0 : 0 ≤ h
  · simp only [K_norm, h0, ↓reduceIte]
    have hs : |Real.sqrt h| < r_conv lam i := by
      rw [abs_of_nonneg (Real.sqrt_nonneg h)]
      have hlt : h < (r_conv lam i) ^ 2 := (le_abs_self h).trans_lt hh
      rwa [Real.sqrt_lt' (r_conv_pos lam i)]
    have hsum := hasSum_H_moment i hs
    rw [← hsum.tsum_eq]
    congr 1 with n
    rw [pow_mul, Real.sq_sqrt h0]
  · simp [K_norm, h0]

lemma hasFPowerSeriesAt_K_norm_zero (lam : ℝ) (i : ℤ) :
    HasFPowerSeriesAt (K_norm lam i)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ a_coeff lam i n * W_moment n) 0 := by
  let c : ℕ → ℝ := fun n ↦ a_coeff lam i n * W_moment n
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hr2 : 0 < (r_conv lam i) ^ 2 := sq_pos_of_pos (r_conv_pos lam i)
  let r0 : ℝ≥0 := ⟨(r_conv lam i) ^ 2 / 2, by positivity⟩
  have hr0_pos : 0 < r0 := by change 0 < (r_conv lam i) ^ 2 / 2; positivity
  have hh_lt : (r0 : ℝ) < (r_conv lam i) ^ 2 := by
    change (r_conv lam i) ^ 2 / 2 < (r_conv lam i) ^ 2
    linarith
  have hh34 : |((3 : ℝ) / 4) * (r_conv lam i) ^ 2| < (r_conv lam i) ^ 2 := by
    rw [abs_of_pos (by positivity)]; linarith
  have hsum34 := summable_K_series i hh34
  have h0 : Tendsto (fun n : ℕ ↦ c n * (((3 : ℝ) / 4) * (r_conv lam i) ^ 2) ^ n) atTop (𝓝 0) := by
    simpa [c, Nat.cofinite_eq_atTop] using hsum34.tendsto_cofinite_zero
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) 1 one_pos
  have hbound_norm : Summable (fun n : ℕ ↦ ‖p n‖ * (r0 : ℝ) ^ n) := by
    have hp_le : ∀ n : ℕ, ‖p n‖ ≤ |c n| := by
      intro n
      refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg (c n)) fun v ↦ ?_
      simp only [p, FormalMultilinearSeries.ofScalars, smul_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
      rw [List.prod_ofFn, Finset.abs_prod]
    have hgeom : Summable (fun n : ℕ ↦ ((2 : ℝ) / 3) ^ n) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    have hcn_sum : Summable (fun n : ℕ ↦ |c n| * (r0 : ℝ) ^ n) := by
      rw [← summable_nat_add_iff N] at hgeom ⊢
      refine hgeom.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
      have hNn := hN (n + N) (Nat.le_add_left N n)
      rw [Real.dist_eq, sub_zero, abs_mul, abs_pow,
        abs_of_pos (show 0 < (3 : ℝ) / 4 * (r_conv lam i) ^ 2 by positivity)] at hNn
      have hr0_eq : (r0 : ℝ) = (2 / 3 : ℝ) * ((3 / 4 : ℝ) * (r_conv lam i) ^ 2) := by
        change (r_conv lam i) ^ 2 / 2 = _; ring
      rw [hr0_eq, mul_pow]
      calc
        |c (n + N)| * ((2 / 3 : ℝ) ^ (n + N) * ((3 / 4 : ℝ) * (r_conv lam i) ^ 2) ^ (n + N))
          = (|c (n + N)| * ((3 / 4 : ℝ) * (r_conv lam i) ^ 2) ^ (n + N)) * (2 / 3 : ℝ) ^ (n + N) := by ring
        _ ≤ 1 * (2 / 3 : ℝ) ^ (n + N) := by gcongr
        _ = (2 / 3 : ℝ) ^ (n + N) := one_mul _
    exact hcn_sum.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦
      mul_le_mul_of_nonneg_right (hp_le n) (pow_nonneg r0.2 n)
  have hrad : (r0 : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable_norm hbound_norm
  have hr0_epos : (0 : ℝ≥0∞) < r0 := ENNReal.coe_pos.mpr hr0_pos
  have hfps : HasFPowerSeriesOnBall p.sum p 0 r0 :=
    (p.hasFPowerSeriesOnBall (hr0_epos.trans_le hrad)).mono hr0_epos hrad
  have hev : p.sum =ᶠ[𝓝 0] K_norm lam i := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (NNReal.coe_pos.mpr hr0_pos)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hball : h ∈ Metric.eball (0 : ℝ) r0 := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr0_pos)).mpr hh
    have hh2 : |h| < (r_conv lam i) ^ 2 := hh.trans hh_lt
    rw [K_norm_eq_tsum i hh2]
    have hs := hfps.hasSum hball
    rw [zero_add] at hs
    rw [← hs.tsum_eq]
    congr 1 with n
    simp only [p, FormalMultilinearSeries.apply_eq_prod_smul_coeff,
      FormalMultilinearSeries.coeff_ofScalars, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    dsimp [c]; ring
  exact hfps.hasFPowerSeriesAt.congr hev

lemma analyticAt_K_norm_zero (lam : ℝ) (i : ℤ) : AnalyticAt ℝ (K_norm lam i) 0 :=
  (hasFPowerSeriesAt_K_norm_zero lam i).analyticAt

lemma iteratedDeriv_K_norm_zero (lam : ℝ) (i : ℤ) (n : ℕ) :
    iteratedDeriv n (K_norm lam i) 0 = n ! * (a_coeff lam i n * W_moment n) := by
  have h1 := (analyticAt_K_norm_zero lam i).hasFPowerSeriesAt
  have h2 := hasFPowerSeriesAt_K_norm_zero lam i
  have heq := h1.eq_formalMultilinearSeries h2
  have hcoeff := congr_arg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ (q.coeff n)) heq
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hcoeff
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))] at hcoeff
  linarith

lemma K_norm_zero (lam : ℝ) (i : ℤ) : K_norm lam i 0 = Real.pi / 2 := by
  have hh : |(0 : ℝ)| < (r_conv lam i) ^ 2 := by simpa using sq_pos_of_pos (r_conv_pos lam i)
  rw [K_norm_eq_tsum i hh]
  have htsum : (∑' n : ℕ, a_coeff lam i n * W_moment n * (0 : ℝ) ^ n) = a_coeff lam i 0 * W_moment 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [hn]
  rw [htsum, a_coeff, mul_zero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    G_dens_zero, one_mul, W_moment_zero]

/-- Normalized ratio `ξ_norm lam h = J_norm lam 1 h / J_norm lam 0 h`, analytically extended to `h = 0`. -/
def ξ_norm (lam h : ℝ) : ℝ := K_norm lam 1 h / K_norm lam 0 h

/-- Normalized ratio `η_norm lam h = J_norm lam (-1) h / J_norm lam 0 h`, analytically extended to `h = 0`. -/
def η_norm (lam h : ℝ) : ℝ := K_norm lam (-1) h / K_norm lam 0 h

lemma ξ_norm_eq_div {lam h : ℝ} (hh : h ∈ Ioo 0 (h_bnd lam)) :
    ξ_norm lam h = J_norm lam 1 h / J_norm lam 0 h := by
  unfold ξ_norm
  rw [K_norm_eq_J_norm_div 1 hh, K_norm_eq_J_norm_div 0 hh]
  field_simp [hh.1.ne']

lemma η_norm_eq_div {lam h : ℝ} (hh : h ∈ Ioo 0 (h_bnd lam)) :
    η_norm lam h = J_norm lam (-1) h / J_norm lam 0 h := by
  unfold η_norm
  rw [K_norm_eq_J_norm_div (-1) hh, K_norm_eq_J_norm_div 0 hh]
  field_simp [hh.1.ne']

lemma analyticAt_ξ_norm_zero (lam : ℝ) : AnalyticAt ℝ (ξ_norm lam) 0 :=
  (analyticAt_K_norm_zero lam 1).div (analyticAt_K_norm_zero lam 0)
    (by rw [K_norm_zero]; positivity)

lemma analyticAt_η_norm_zero (lam : ℝ) : AnalyticAt ℝ (η_norm lam) 0 :=
  (analyticAt_K_norm_zero lam (-1)).div (analyticAt_K_norm_zero lam 0)
    (by rw [K_norm_zero]; positivity)

lemma ξ_norm_zero (lam : ℝ) : ξ_norm lam 0 = 1 := by
  simp [ξ_norm, K_norm_zero]

lemma η_norm_zero (lam : ℝ) : η_norm lam 0 = 1 := by
  simp [η_norm, K_norm_zero]

end NormalizedMoments

section CenterExpansion

/-- Formal power series of Taylor coefficients at `0`. -/
def toPowerSeries (f : ℝ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / (n ! : ℝ)

@[simp]
lemma coeff_toPowerSeries (f : ℝ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries f) = iteratedDeriv n f 0 / (n ! : ℝ) := by
  simp [toPowerSeries]

lemma toPowerSeries_add {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    toPowerSeries (fun x ↦ f x + g x) = toPowerSeries f + toPowerSeries g := by
  ext n
  simp only [coeff_toPowerSeries, map_add]
  rw [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

lemma toPowerSeries_smul (c : ℝ) (f : ℝ → ℝ) :
    toPowerSeries (fun x ↦ c * f x) = PowerSeries.C c * toPowerSeries f := by
  ext n
  simp only [coeff_toPowerSeries, PowerSeries.coeff_C_mul]
  rw [iteratedDeriv_const_mul_field]
  ring

lemma toPowerSeries_mul {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    toPowerSeries (fun x ↦ f x * g x) = toPowerSeries f * toPowerSeries g := by
  ext n
  rw [coeff_toPowerSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (toPowerSeries f) * PowerSeries.coeff b (toPowerSeries g)) n,
    iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  have hfact : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk_fact : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_fact : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hch : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  simp only [coeff_toPowerSeries]
  field_simp [hfact, hk_fact, hnk_fact]
  rw [← hch]
  ring

lemma toPowerSeries_deriv (f : ℝ → ℝ) :
    toPowerSeries (deriv f) = PowerSeries.derivative (toPowerSeries f) := by
  ext n
  simp only [coeff_toPowerSeries, PowerSeries.coeff_derivative]
  rw [← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

lemma toPowerSeries_const (c : ℝ) :
    toPowerSeries (fun _ : ℝ ↦ c) = PowerSeries.C c := by
  ext n
  cases n with
  | zero => simp [toPowerSeries]
  | succ n => simp [toPowerSeries, iteratedDeriv_const]

lemma toPowerSeries_id : toPowerSeries (fun x : ℝ ↦ x) = PowerSeries.X := by
  ext n
  rcases n with _ | _ | n
  · simp [toPowerSeries]
  · simp [toPowerSeries]
  · rw [coeff_toPowerSeries, iteratedDeriv_succ']
    have hd : deriv (fun x : ℝ ↦ x) = fun _ ↦ (1 : ℝ) := by ext x; simp
    rw [hd, iteratedDeriv_const]
    simp [PowerSeries.coeff_X]

lemma toPowerSeries_congr {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 0] g) :
    toPowerSeries f = toPowerSeries g := by
  ext n
  simp only [coeff_toPowerSeries]
  rw [Filter.EventuallyEq.iteratedDeriv_eq n h]

lemma toPowerSeries_pow {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (k : ℕ) :
    toPowerSeries (fun x ↦ f x ^ k) = (toPowerSeries f) ^ k := by
  induction k with
  | zero => simp [toPowerSeries_const]
  | succ k ih =>
    simp_rw [pow_succ]
    rw [toPowerSeries_mul (hf.fun_pow k) hf, ih]

lemma iteratedDeriv_pow_mul_zero {E : ℝ → ℝ} (hE : AnalyticAt ℝ E 0) (m k : ℕ) (hkm : k < m) :
    iteratedDeriv k (fun x : ℝ ↦ x ^ m * E x) 0 = 0 := by
  have hidm : AnalyticAt ℝ (fun x : ℝ ↦ x ^ m) 0 :=
    (analyticAt_id : AnalyticAt ℝ (fun x : ℝ ↦ x) 0).fun_pow m
  rw [iteratedDeriv_fun_mul hidm.contDiffAt hE.contDiffAt]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  have hjm : j < m := hj.trans_lt hkm
  have hpow : iteratedDeriv j (fun x : ℝ ↦ x ^ m) 0 = 0 := by
    rw [iteratedDeriv_fun_pow_zero]
    simp [hjm.ne]
  simp [hpow]

lemma toPowerSeries_polynomial_eval (P : Polynomial ℝ) :
    toPowerSeries (fun x : ℝ ↦ P.eval x) = (P : PowerSeries ℝ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hpa : AnalyticAt ℝ (fun x : ℝ ↦ p.eval x) 0 := by
      rw [show (fun x ↦ p.eval x) = fun x ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i by
        ext x; exact Polynomial.eval_eq_sum_range x]
      exact Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (analyticAt_id.fun_pow i)
    have hqa : AnalyticAt ℝ (fun x : ℝ ↦ q.eval x) 0 := by
      rw [show (fun x ↦ q.eval x) = fun x ↦ ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * x ^ i by
        ext x; exact Polynomial.eval_eq_sum_range x]
      exact Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (analyticAt_id.fun_pow i)
    simpa only [Polynomial.eval_add, Polynomial.coe_add] using (toPowerSeries_add hpa hqa).trans (by rw [hp, hq])
  | monomial n a =>
    have ha_id : AnalyticAt ℝ (fun x : ℝ ↦ x) 0 := analyticAt_id
    have hpow : toPowerSeries (fun x : ℝ ↦ a * x ^ n) = PowerSeries.C a * PowerSeries.X ^ n := by
      rw [toPowerSeries_smul, toPowerSeries_pow ha_id n, toPowerSeries_id]
    rw [show (fun x : ℝ ↦ (Polynomial.monomial n a).eval x) = fun x : ℝ ↦ a * x ^ n by
      ext x; simp [Polynomial.eval_monomial]]
    rw [hpow, Polynomial.coe_monomial]
    ext k
    simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_monomial, eq_comm]

lemma toPowerSeries_comp {g f : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hf : AnalyticAt ℝ f 0)
    (hf0 : f 0 = 0) :
    toPowerSeries (fun x ↦ g (f x)) = (toPowerSeries g).subst (toPowerSeries f) := by
  ext n
  obtain ⟨R_g, hRg_ana, hRg_eq⟩ := AnalyticAt.exists_eventuallyEq_sum_add_pow_mul hg (n + 1)
  obtain ⟨R_f, hRf_ana, hRf_eq⟩ := AnalyticAt.exists_eventuallyEq_sum_add_pow_mul hf (n + 1)
  obtain ⟨F1, hF1_ana, hF1_eq⟩ := AnalyticAt.exists_eventuallyEq_sum_add_pow_mul hf 1
  let Pg : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (PowerSeries.coeff k (toPowerSeries g)) * Polynomial.X ^ k
  let Pf : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (PowerSeries.coeff k (toPowerSeries f)) * Polynomial.X ^ k
  have hPf_eval : ∀ x : ℝ, Pf.eval x =
      ∑ i ∈ Finset.range (n + 1), (x ^ i / (i ! : ℝ)) • iteratedDeriv i f 0 := by
    intro x
    rw [← Polynomial.coe_evalRingHom, show Pf = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (PowerSeries.coeff k (toPowerSeries f)) * Polynomial.X ^ k from rfl, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, coeff_toPowerSeries, smul_eq_mul]
    ring
  have hPg_eval : ∀ y : ℝ, Pg.eval y =
      ∑ k ∈ Finset.range (n + 1), (y ^ k / (k ! : ℝ)) • iteratedDeriv k g 0 := by
    intro y
    rw [← Polynomial.coe_evalRingHom, show Pg = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (PowerSeries.coeff k (toPowerSeries g)) * Polynomial.X ^ k from rfl, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, coeff_toPowerSeries, smul_eq_mul]
    ring
  have hf_mul : ∀ᶠ x in 𝓝 0, f x = x * F1 x := by
    filter_upwards [hF1_eq] with x hx
    simpa [hf0] using hx
  have hdiff_pow : ∃ Err : ℝ → ℝ, AnalyticAt ℝ Err 0 ∧
      ∀ᶠ x in 𝓝 0, g (f x) - (Pg.comp Pf).eval x = x ^ (n + 1) * Err x := by
    have hPf_diff : ∀ k : ℕ, ∃ Qk : ℝ → ℝ, AnalyticAt ℝ Qk 0 ∧
        ∀ᶠ x in 𝓝 0, f x ^ k - (Pf.eval x) ^ k = x ^ (n + 1) * Qk x := by
      intro k
      let Qk : ℝ → ℝ := fun x ↦ R_f x * ∑ j ∈ Finset.range k, f x ^ j * (Pf.eval x) ^ (k - 1 - j)
      have hPf_ana : AnalyticAt ℝ (fun x ↦ Pf.eval x) 0 := by
        have : (fun x ↦ Pf.eval x) = fun x ↦ ∑ i ∈ Finset.range (n + 1),
            (iteratedDeriv i f 0 / (i ! : ℝ)) * x ^ i := by
          ext x
          rw [hPf_eval]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [smul_eq_mul]; ring
        rw [this]
        exact Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (analyticAt_id.fun_pow i)
      refine ⟨Qk, hRf_ana.mul (Finset.analyticAt_fun_sum _ fun j _ ↦
        (hf.fun_pow j).mul (hPf_ana.fun_pow (k - 1 - j))), ?_⟩
      filter_upwards [hRf_eq] with x hx
      have hsub : f x - Pf.eval x = x ^ (n + 1) * R_f x := by
        rw [hPf_eval, hx, smul_eq_mul]
        ring
      have hgeom := geom_sum₂_mul (f x) (Pf.eval x) k
      calc
        f x ^ k - (Pf.eval x) ^ k
          = (∑ j ∈ Finset.range k, f x ^ j * (Pf.eval x) ^ (k - 1 - j)) * (f x - Pf.eval x) := hgeom.symm
        _ = x ^ (n + 1) * Qk x := by rw [hsub]; dsimp [Qk]; ring
    choose Q hQ_ana hQ_eq using hPf_diff
    let Err : ℝ → ℝ := fun x ↦
      (∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k (toPowerSeries g) * Q k x) +
        (F1 x) ^ (n + 1) * R_g (f x)
    have hRg_at : AnalyticAt ℝ R_g (f 0) := by rwa [hf0]
    have hRg_f : AnalyticAt ℝ (fun x ↦ R_g (f x)) 0 := hRg_at.comp hf
    refine ⟨Err, (Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul (hQ_ana k)).add
      ((hF1_ana.fun_pow (n + 1)).mul hRg_f), ?_⟩
    have hQ_all : ∀ᶠ x in 𝓝 0, ∀ k ∈ Finset.range (n + 1),
        f x ^ k - (Pf.eval x) ^ k = x ^ (n + 1) * Q k x :=
      (eventually_all_finset (Finset.range (n + 1))).mpr fun k _ ↦ hQ_eq k
    have hRg_eq' : ∀ᶠ z in 𝓝 (f 0),
        g z = (∑ i ∈ Finset.range (n + 1), (z ^ i / (i ! : ℝ)) • iteratedDeriv i g 0) +
          z ^ (n + 1) • R_g z := by
      rwa [hf0]
    have hRg_f_eq : ∀ᶠ x in 𝓝 0,
        g (f x) = (∑ i ∈ Finset.range (n + 1), ((f x) ^ i / (i ! : ℝ)) • iteratedDeriv i g 0) +
          (f x) ^ (n + 1) • R_g (f x) :=
      hf.continuousAt.tendsto.eventually hRg_eq'
    filter_upwards [hQ_all, hRg_f_eq, hf_mul] with x hQx hgfx hfx
    have hfxn : f x ^ (n + 1) = x ^ (n + 1) * F1 x ^ (n + 1) := by rw [hfx, mul_pow]
    rw [Polynomial.eval_comp, hgfx, ← hPg_eval (f x), smul_eq_mul, hfxn]
    have hdiff_pg : Pg.eval (f x) - Pg.eval (Pf.eval x) =
        x ^ (n + 1) * ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k (toPowerSeries g) * Q k x := by
      rw [← Polynomial.coe_evalRingHom, ← Polynomial.coe_evalRingHom]
      dsimp only [Pg]
      rw [map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
        ← mul_sub, hQx k hk]
      ring
    dsimp [Err]
    linarith [hdiff_pg]
  obtain ⟨Err, hErr_ana, hErr_eq⟩ := hdiff_pow
  have hg_at : AnalyticAt ℝ g (f 0) := by rwa [hf0]
  have hcomp_ana : AnalyticAt ℝ (fun x ↦ g (f x)) 0 := hg_at.comp hf
  have hpoly_ana : AnalyticAt ℝ (fun x ↦ (Pg.comp Pf).eval x) 0 := by
    have : (fun x ↦ (Pg.comp Pf).eval x) = fun x ↦ ∑ i ∈ Finset.range ((Pg.comp Pf).natDegree + 1),
        (Pg.comp Pf).coeff i * x ^ i := by
      ext x; rw [Polynomial.eval_eq_sum_range]
    rw [this]
    exact Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (analyticAt_id.fun_pow i)
  have hid_zero : iteratedDeriv n (fun x ↦ g (f x) - (Pg.comp Pf).eval x) 0 = 0 := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq n hErr_eq]
    exact iteratedDeriv_pow_mul_zero hErr_ana (n + 1) n (Nat.lt_succ_self n)
  rw [iteratedDeriv_fun_sub hcomp_ana.contDiffAt hpoly_ana.contDiffAt, sub_eq_zero] at hid_zero
  rw [coeff_toPowerSeries, hid_zero]
  have hpoly_coeff : iteratedDeriv n (fun x ↦ (Pg.comp Pf).eval x) 0 / (n ! : ℝ) =
      (Pg.comp Pf).coeff n := by
    rw [← coeff_toPowerSeries (fun x ↦ (Pg.comp Pf).eval x) n, toPowerSeries_polynomial_eval,
      Polynomial.coeff_coe]
  rw [hpoly_coeff]
  have hf_cc : (toPowerSeries f).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_toPowerSeries]
    simp [hf0]
  have hsub_f : PowerSeries.HasSubst (toPowerSeries f) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hf_cc
  have hPf_cc : (Pf : PowerSeries ℝ).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      ← Polynomial.lcoeff_apply]
    dsimp only [Pf]
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Polynomial.lcoeff_apply]
    cases k with
    | zero => simp [hf0]
    | succ k => simp [Polynomial.coeff_X_pow]
  have hsub_Pf : PowerSeries.HasSubst (Pf : PowerSeries ℝ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hPf_cc
  have hg_ord : ((n + 1 : ℕ) : ℕ∞) ≤ (toPowerSeries g - (Pg : PowerSeries ℝ)).order := by
    rw [PowerSeries.le_order_iff]
    intro k hk
    have hlt : k < n + 1 := by exact_mod_cast hk
    rw [map_sub, Polynomial.coeff_coe, ← Polynomial.lcoeff_apply]
    dsimp only [Pg]
    rw [map_sum]
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Finset.mem_range.mpr hlt]
  have hf_ord : ((n + 1 : ℕ) : ℕ∞) ≤ (toPowerSeries f - (Pf : PowerSeries ℝ)).order := by
    rw [PowerSeries.le_order_iff]
    intro k hk
    have hlt : k < n + 1 := by exact_mod_cast hk
    rw [map_sub, Polynomial.coeff_coe, ← Polynomial.lcoeff_apply]
    dsimp only [Pf]
    rw [map_sum]
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Finset.mem_range.mpr hlt]
  have h1 : PowerSeries.coeff n ((toPowerSeries g - (Pg : PowerSeries ℝ)).subst (toPowerSeries f)) = 0 := by
    have hord := hg_ord.trans (PowerSeries.le_order_subst_left' hf_cc)
    exact PowerSeries.coeff_of_lt_order n (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) hord)
  have hdiff_sub : PowerSeries.coeff n ((toPowerSeries g).subst (toPowerSeries f) -
      (Pg : PowerSeries ℝ).subst (toPowerSeries f)) = 0 := by
    rw [← PowerSeries.coe_substAlgHom hsub_f, ← map_sub (PowerSeries.substAlgHom hsub_f)]
    simpa [PowerSeries.coe_substAlgHom] using h1
  have h2 : PowerSeries.coeff n ((Pg : PowerSeries ℝ).subst (toPowerSeries f) -
      (Pg : PowerSeries ℝ).subst (Pf : PowerSeries ℝ)) = 0 := by
    rw [PowerSeries.subst_coe hsub_f, PowerSeries.subst_coe hsub_Pf]
    simp only [Pg, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, PowerSeries.coeff_smul,
      smul_eq_mul, mul_eq_zero]
    right
    have hdiv : (toPowerSeries f - (Pf : PowerSeries ℝ)) ∣
        ((toPowerSeries f) ^ k - (Pf : PowerSeries ℝ) ^ k) := by
      refine ⟨∑ j ∈ Finset.range k, (toPowerSeries f) ^ j * (Pf : PowerSeries ℝ) ^ (k - 1 - j), ?_⟩
      exact (geom_sum₂_mul (toPowerSeries f) (Pf : PowerSeries ℝ) k).symm.trans (mul_comm _ _)
    have hord_pow : ((n + 1 : ℕ) : ℕ∞) ≤ ((toPowerSeries f) ^ k - (Pf : PowerSeries ℝ) ^ k).order := by
      rcases hdiv with ⟨q, hq⟩
      rw [hq]
      exact hf_ord.trans (le_trans le_self_add (PowerSeries.le_order_mul _ _))
    exact PowerSeries.coeff_of_lt_order n (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) hord_pow)
  have h3 : ((Pg : PowerSeries ℝ).subst (Pf : PowerSeries ℝ)) = ((Pg.comp Pf : Polynomial ℝ) : PowerSeries ℝ) := by
    rw [PowerSeries.subst_coe hsub_Pf]
    have h_aeval : ∀ (p : Polynomial ℝ), Polynomial.aeval (Pf : PowerSeries ℝ) p =
        ((p.comp Pf : Polynomial ℝ) : PowerSeries ℝ) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        simp [Polynomial.add_comp, hp₁, hp₂]
      | monomial k a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Polynomial.coe_mul, Polynomial.coe_pow]
        congr 1
        ext m
        rcases m with _ | m <;> simp [PowerSeries.coeff_C]
    exact h_aeval Pg
  have hsum_coeff : PowerSeries.coeff n ((toPowerSeries g).subst (toPowerSeries f)) =
      PowerSeries.coeff n ((Pg : PowerSeries ℝ).subst (Pf : PowerSeries ℝ)) := by
    have h := congr_arg (fun s : PowerSeries ℝ ↦ PowerSeries.coeff n s)
      (show (toPowerSeries g).subst (toPowerSeries f) - (Pg : PowerSeries ℝ).subst (Pf : PowerSeries ℝ) =
        ((toPowerSeries g).subst (toPowerSeries f) - (Pg : PowerSeries ℝ).subst (toPowerSeries f)) +
        ((Pg : PowerSeries ℝ).subst (toPowerSeries f) - (Pg : PowerSeries ℝ).subst (Pf : PowerSeries ℝ)) by ring)
    simp only [map_sub, map_add, hdiff_sub, h2, add_zero, sub_eq_zero] at h
    exact h
  rw [hsum_coeff, h3, Polynomial.coeff_coe]

/-- Algebraic Lagrange inversion in `PowerSeries ℝ`:
if `U * V = 1`, `Φ = X * U`, and `(F.subst Φ) * Φ' = G`, then `F.coeff n = (G * V ^ (n + 1)).coeff n`. -/
lemma powerSeries_lagrange_inversion {U V F G Φ : PowerSeries ℝ}
    (hUV : U * V = 1) (hΦ : Φ = PowerSeries.X * U)
    (hFG : F.subst Φ * PowerSeries.derivative Φ = G) (n : ℕ) :
    PowerSeries.coeff n F = PowerSeries.coeff n (G * V ^ (n + 1)) := by
  have hΦ_cc : Φ.constantCoeff = 0 := by simp [hΦ]
  have hsub : PowerSeries.HasSubst Φ := PowerSeries.HasSubst.of_constantCoeff_zero' hΦ_cc
  have hΦ_ord : (1 : ℕ∞) ≤ Φ.order := by
    rw [hΦ]
    have hx : (1 : ℕ∞) ≤ (PowerSeries.X : PowerSeries ℝ).order := by simp
    exact hx.trans ((le_add_right le_rfl).trans (PowerSeries.le_order_mul _ _))
  let P : Polynomial ℝ := ∑ m ∈ Finset.range (n + 1),
    Polynomial.C (PowerSeries.coeff m F) * Polynomial.X ^ m
  have hF_trunc : ((n + 1 : ℕ) : ℕ∞) ≤ (F - (P : PowerSeries ℝ)).order := by
    rw [PowerSeries.le_order_iff]
    intro k hk
    have hlt : k < n + 1 := by exact_mod_cast hk
    rw [map_sub, Polynomial.coeff_coe, ← Polynomial.lcoeff_apply]
    dsimp only [P]
    rw [map_sum]
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Finset.mem_range.mpr hlt]
  have hrem_coeff : PowerSeries.coeff n
      (((F - (P : PowerSeries ℝ)).subst Φ) * PowerSeries.derivative Φ * V ^ (n + 1)) = 0 := by
    have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ PowerSeries.order ((F - (P : PowerSeries ℝ)).subst Φ) := by
      have hmul := PowerSeries.le_order_subst Φ hsub (F - (P : PowerSeries ℝ))
      simp only [← PowerSeries.order_eq_order] at hmul
      have h2 := mul_le_mul' hΦ_ord hF_trunc
      simpa using h2.trans hmul
    have h1a : ((n + 1 : ℕ) : ℕ∞) ≤
        PowerSeries.order ((F - (P : PowerSeries ℝ)).subst Φ * PowerSeries.derivative Φ) :=
      h1.trans (le_trans le_self_add (PowerSeries.le_order_mul _ _))
    have h2 : ((n + 1 : ℕ) : ℕ∞) ≤
        PowerSeries.order (((F - (P : PowerSeries ℝ)).subst Φ) * PowerSeries.derivative Φ * V ^ (n + 1)) :=
      h1a.trans (le_trans le_self_add (PowerSeries.le_order_mul _ _))
    exact PowerSeries.coeff_of_lt_order n (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) h2)
  have hG_split : PowerSeries.coeff n (G * V ^ (n + 1)) =
      PowerSeries.coeff n ((P : PowerSeries ℝ).subst Φ * PowerSeries.derivative Φ * V ^ (n + 1)) := by
    have heq : G * V ^ (n + 1) =
        ((F - (P : PowerSeries ℝ)).subst Φ * PowerSeries.derivative Φ * V ^ (n + 1)) +
        ((P : PowerSeries ℝ).subst Φ * PowerSeries.derivative Φ * V ^ (n + 1)) := by
      rw [← hFG, ← add_mul, ← add_mul, ← PowerSeries.coe_substAlgHom hsub,
        ← map_add (PowerSeries.substAlgHom hsub), sub_add_cancel]
    rw [heq, map_add, hrem_coeff, zero_add]
  rw [hG_split, PowerSeries.subst_coe hsub]
  have hP_sum : Polynomial.aeval Φ P =
      ∑ m ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff m F) * Φ ^ m := by
    simp [P]
  rw [hP_sum, Finset.sum_mul, Finset.sum_mul, map_sum]
  have hV_deriv : PowerSeries.derivative V = - (PowerSeries.derivative U * V ^ 2) := by
    have h0 := congr_arg PowerSeries.derivative hUV
    rw [Derivation.leibniz, PowerSeries.derivative_one] at h0
    have h0' : U * PowerSeries.derivative V + V * PowerSeries.derivative U = 0 := by
      simpa [smul_eq_mul, add_comm] using h0
    have h0'' : U * PowerSeries.derivative V = -(V * PowerSeries.derivative U) :=
      eq_neg_of_add_eq_zero_left h0'
    calc
      PowerSeries.derivative V = (U * V) * PowerSeries.derivative V := by rw [hUV, one_mul]
      _ = V * (U * PowerSeries.derivative V) := by ring
      _ = V * (-(V * PowerSeries.derivative U)) := by rw [h0'']
      _ = -(PowerSeries.derivative U * V ^ 2) := by ring
  have hΦ_deriv : PowerSeries.derivative Φ = U + PowerSeries.X * PowerSeries.derivative U := by
    rw [hΦ, Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one, add_comm]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      PowerSeries.coeff n (PowerSeries.C (PowerSeries.coeff m F) * Φ ^ m * PowerSeries.derivative Φ * V ^ (n + 1)) =
      if m = n then PowerSeries.coeff n F else 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [show PowerSeries.C (PowerSeries.coeff m F) * Φ ^ m * PowerSeries.derivative Φ * V ^ (n + 1) =
      PowerSeries.C (PowerSeries.coeff m F) * (Φ ^ m * PowerSeries.derivative Φ * V ^ (n + 1)) by ring,
      PowerSeries.coeff_C_mul]
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte]
      have hprod : Φ ^ m * PowerSeries.derivative Φ * V ^ (m + 1) =
          PowerSeries.X ^ m * (1 + PowerSeries.X * PowerSeries.derivative U * V) := by
        rw [hΦ_deriv, hΦ, mul_pow, pow_succ]
        calc
          PowerSeries.X ^ m * U ^ m * (U + PowerSeries.X * PowerSeries.derivative U) * (V ^ m * V)
            = PowerSeries.X ^ m * ((U ^ m * U) * (V ^ m * V)) +
                PowerSeries.X ^ (m + 1) * (U ^ m * V ^ m) * PowerSeries.derivative U * V := by
              rw [pow_succ PowerSeries.X m]; ring
          _ = PowerSeries.X ^ m * (1 + PowerSeries.X * PowerSeries.derivative U * V) := by
              rw [← pow_succ U m, ← pow_succ V m, ← mul_pow, ← mul_pow, hUV]
              simp only [one_pow, mul_one]
              ring
      rw [hprod, PowerSeries.coeff_X_pow_mul']
      simp only [le_rfl, ↓reduceIte, tsub_self]
      have hx0 : PowerSeries.constantCoeff (PowerSeries.X : PowerSeries ℝ) = 0 := by
        simp
      simp [PowerSeries.coeff_zero_eq_constantCoeff, hx0]
    · simp only [hmn, ↓reduceIte]
      have hlt : m < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hmn
      set k := n - m with hk_def
      have hk_pos : 0 < k := Nat.sub_pos_of_lt hlt
      have hpow_V : PowerSeries.derivative (V ^ k) =
          -((k : ℝ) • (PowerSeries.derivative U * V ^ (k + 1))) := by
        rw [PowerSeries.derivative_pow, hV_deriv]
        have hk_sub : k - 1 + 2 = k + 1 := by omega
        calc
          (k : PowerSeries ℝ) * V ^ (k - 1) * -(PowerSeries.derivative U * V ^ 2)
            = -((k : PowerSeries ℝ) * (PowerSeries.derivative U * (V ^ (k - 1) * V ^ 2))) := by ring
          _ = -((k : ℝ) • (PowerSeries.derivative U * V ^ (k + 1))) := by
              rw [← pow_add, hk_sub, Algebra.smul_def]
              simp
      have hprod : Φ ^ m * PowerSeries.derivative Φ * V ^ (n + 1) =
          PowerSeries.X ^ m * V ^ k -
            (1 / (k : ℝ)) • (PowerSeries.X ^ (m + 1) * PowerSeries.derivative (V ^ k)) := by
        rw [hΦ_deriv, hΦ, mul_pow, show n + 1 = (m + 1) + k by omega, pow_add,
          show V ^ (m + 1) = V ^ m * V by rw [pow_succ], hpow_V]
        have hstep1 : PowerSeries.X ^ m * U ^ m * (U + PowerSeries.X * PowerSeries.derivative U) *
            (V ^ m * V * V ^ k) =
            PowerSeries.X ^ m * (U * V) ^ (m + 1) * V ^ k +
              PowerSeries.X ^ (m + 1) * (U * V) ^ m * PowerSeries.derivative U * V ^ (k + 1) := by
          have h1 : PowerSeries.X ^ m * U ^ m * (U + PowerSeries.X * PowerSeries.derivative U) *
              (V ^ m * V * V ^ k) =
              PowerSeries.X ^ m * ((U ^ m * U) * (V ^ m * V)) * V ^ k +
                PowerSeries.X ^ (m + 1) * (U ^ m * V ^ m) * PowerSeries.derivative U * V ^ (k + 1) := by
            rw [pow_succ V k, pow_succ PowerSeries.X m]
            ring
          rw [h1, ← pow_succ U m, ← pow_succ V m, ← mul_pow, ← mul_pow]
        rw [hstep1, hUV]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
        have hsmul : (1 / (k : ℝ)) • (PowerSeries.X ^ (m + 1) *
            -((k : ℝ) • (PowerSeries.derivative U * V ^ (k + 1)))) =
            -(PowerSeries.X ^ (m + 1) * (PowerSeries.derivative U * V ^ (k + 1))) := by
          simp only [mul_neg, smul_neg, neg_inj, Algebra.mul_smul_comm]
          rw [smul_smul, one_div_mul_cancel hk_ne, one_smul]
        rw [hsmul, sub_neg_eq_add]
        simp only [one_pow, mul_one]
        ring
      rw [hprod, map_sub, PowerSeries.coeff_X_pow_mul', map_smul, PowerSeries.coeff_X_pow_mul']
      simp only [hlt.le, (by omega : m + 1 ≤ n), ↓reduceIte,
        show n - m = k by rfl, show n - (m + 1) = k - 1 by omega,
        PowerSeries.coeff_derivative]
      have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk_pos
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      rw [show k - 1 + 1 = k by omega, hk_cast, smul_eq_mul]
      field_simp [hk_ne]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (n + 1)) n]
  simp

/-- Binomial formal power series `(1 + X)^a`. -/
def binomPS (a : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ Ring.choose a n

lemma toPowerSeries_one_add_rpow (a : ℝ) :
    toPowerSeries (fun t : ℝ ↦ (1 + t) ^ a) = binomPS a := by
  ext n
  have ha : AnalyticAt ℝ (fun t : ℝ ↦ (1 + t) ^ a) 0 :=
    Real.one_add_rpow_hasFPowerSeriesAt_zero.analyticAt
  have h1 := ha.hasFPowerSeriesAt
  have h2 := Real.one_add_rpow_hasFPowerSeriesAt_zero (a := a)
  have heq := h1.eq_formalMultilinearSeries h2
  have hc := congr_arg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q.coeff n) heq
  simpa [toPowerSeries, binomPS, binomialSeries, FormalMultilinearSeries.coeff_ofScalars] using hc

lemma toPowerSeries_one_add_lam_rpow (lam a : ℝ) :
    toPowerSeries (fun t : ℝ ↦ (1 + lam * t) ^ a) = PowerSeries.rescale lam (binomPS a) := by
  have hcomp : (fun t : ℝ ↦ (1 + lam * t) ^ a) = fun t ↦ (fun u ↦ (1 + u) ^ a) (lam * t) := rfl
  have ha1 : AnalyticAt ℝ (fun u : ℝ ↦ (1 + u) ^ a) 0 :=
    Real.one_add_rpow_hasFPowerSeriesAt_zero.analyticAt
  have ha2 : AnalyticAt ℝ (fun t : ℝ ↦ lam * t) 0 := analyticAt_const.mul analyticAt_id
  rw [hcomp, toPowerSeries_comp ha1 ha2 (by simp), toPowerSeries_one_add_rpow]
  have hlin : toPowerSeries (fun t : ℝ ↦ lam * t) = PowerSeries.C lam * PowerSeries.X := by
    rw [toPowerSeries_smul, toPowerSeries_id]
  rw [hlin, PowerSeries.rescale_eq_subst]
  congr 1
  simp [Algebra.smul_def, mul_comm]

/-- `eq:coeff`: `a_{i,n} = [t^{2n}] (1 + t)^{i - 1/2} (1 + lam * t)^{-n - 1/2}`. -/
lemma a_coeff_eq_powerSeries (lam : ℝ) (i : ℤ) (n : ℕ) :
    a_coeff lam i n =
      PowerSeries.coeff (2 * n)
        (binomPS ((i : ℝ) - 1 / 2) * PowerSeries.rescale lam (binomPS (-(n : ℝ) - 1 / 2))) := by
  have ha_f : AnalyticAt ℝ (f_s lam) 0 :=
    analyticAt_f_s (by norm_num)
  have hf0 : f_s lam 0 = 0 := by simp [f_s]
  have ha_G : AnalyticAt ℝ (G_dens lam i) 0 :=
    analyticAt_G_dens i (by simpa using Real.sqrt_pos.mpr (h_bnd_pos lam))
  have hchain : (fun t : ℝ ↦ G_dens lam i (f_s lam t) * deriv (f_s lam) t) =ᶠ[𝓝 0]
      fun t : ℝ ↦ (1 + t) ^ ((i : ℝ) - 1 / 2) := by
    have hcont : ContinuousAt (f_s lam) 0 := ha_f.continuousAt
    have hmem_w : ∀ᶠ t in 𝓝 0, t ∈ w_dom lam :=
      (isOpen_w_dom lam).mem_nhds (zero_mem_w_dom lam)
    have hmem_s : ∀ᶠ t in 𝓝 0, |f_s lam t| < Real.sqrt (h_bnd lam) := by
      have h0 : |f_s lam 0| < Real.sqrt (h_bnd lam) := by
        simpa [hf0] using Real.sqrt_pos.mpr (h_bnd_pos lam)
      exact (continuous_abs.continuousAt.comp hcont).eventually (Iio_mem_nhds h0)
    filter_upwards [hmem_w, hmem_s] with t ht_dom ht_s
    have hw_eq : w_param lam (f_s lam t) = t :=
      w_param_unique ht_s ht_dom rfl
    have hder_inv : deriv (w_param lam) (f_s lam t) * deriv (f_s lam) t = 1 := by
      have hw_d : HasDerivAt (w_param lam) (deriv (w_param lam) (f_s lam t)) (f_s lam t) :=
        (analyticAt_w_param ht_s).differentiableAt.hasDerivAt
      have hf_d : HasDerivAt (f_s lam) (deriv (f_s lam) t) t :=
        (analyticAt_f_s (one_add_lam_mul_pos_of_mem_w_dom ht_dom)).differentiableAt.hasDerivAt
      have hcomp := hw_d.comp t hf_d
      have hid : (fun u ↦ w_param lam (f_s lam u)) =ᶠ[𝓝 t] id := by
        have hmem_s' : ∀ᶠ u in 𝓝 t, |f_s lam u| < Real.sqrt (h_bnd lam) :=
          (continuous_abs.continuousAt.comp (analyticAt_f_s (one_add_lam_mul_pos_of_mem_w_dom ht_dom)).continuousAt).eventually
            (Iio_mem_nhds ht_s)
        filter_upwards [(isOpen_w_dom lam).mem_nhds ht_dom, hmem_s'] with u hu_dom hu_s
        exact w_param_unique hu_s hu_dom rfl
      exact hcomp.unique ((hasDerivAt_id t).congr_of_eventuallyEq hid)
    unfold G_dens
    rw [hw_eq, mul_assoc, hder_inv, mul_one]
  let Φ := toPowerSeries (f_s lam)
  let F := toPowerSeries (G_dens lam i)
  let U := toPowerSeries (fun t : ℝ ↦ (1 + lam * t) ^ (1 / 2 : ℝ))
  let V := toPowerSeries (fun t : ℝ ↦ (1 + lam * t) ^ (-1 / 2 : ℝ))
  have h10 : 0 < 1 + lam * (0 : ℝ) := by norm_num
  have ha_U : AnalyticAt ℝ (fun t : ℝ ↦ (1 + lam * t) ^ (1 / 2 : ℝ)) 0 :=
    AnalyticAt.comp (g := fun y : ℝ ↦ y ^ (1 / 2 : ℝ)) (f := fun t : ℝ ↦ 1 + lam * t)
      (analyticAt_rpow_const h10 (1 / 2))
      (analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id))
  have ha_V : AnalyticAt ℝ (fun t : ℝ ↦ (1 + lam * t) ^ (-1 / 2 : ℝ)) 0 :=
    AnalyticAt.comp (g := fun y : ℝ ↦ y ^ (-1 / 2 : ℝ)) (f := fun t : ℝ ↦ 1 + lam * t)
      (analyticAt_rpow_const h10 (-1 / 2))
      (analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id))
  have hUV : U * V = 1 := by
    rw [← toPowerSeries_mul ha_U ha_V, ← map_one PowerSeries.C, ← toPowerSeries_const 1]
    refine toPowerSeries_congr ?_
    have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + lam * t :=
      (continuousAt_const.fun_add (continuousAt_const.fun_mul continuousAt_id)).eventually
        (Ioi_mem_nhds h10)
    filter_upwards [hpos] with t ht
    rw [← Real.rpow_add ht]
    norm_num
  have hΦ : Φ = PowerSeries.X * U := by
    have ha_id : AnalyticAt ℝ (fun x : ℝ ↦ x) 0 := analyticAt_id
    rw [← toPowerSeries_id, ← toPowerSeries_mul ha_id ha_U]
    refine toPowerSeries_congr ?_
    have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ 1 + lam * t :=
      (continuousAt_const.fun_add (continuousAt_const.fun_mul continuousAt_id)).eventually
        (Ici_mem_nhds h10)
    filter_upwards [hpos] with t ht
    simp [f_s, Real.sqrt_eq_rpow]
  have hFG : F.subst Φ * PowerSeries.derivative Φ = binomPS ((i : ℝ) - 1 / 2) := by
    have ha_G' : AnalyticAt ℝ (G_dens lam i) (f_s lam 0) := by rwa [hf0]
    have ha_comp : AnalyticAt ℝ (fun x ↦ G_dens lam i (f_s lam x)) 0 := ha_G'.comp ha_f
    rw [← toPowerSeries_comp ha_G ha_f hf0, ← toPowerSeries_deriv (f_s lam),
      ← toPowerSeries_mul ha_comp ha_f.deriv, ← toPowerSeries_one_add_rpow]
    exact toPowerSeries_congr hchain
  have hlag := powerSeries_lagrange_inversion hUV hΦ hFG (2 * n)
  have hVpow : V ^ (2 * n + 1) = PowerSeries.rescale lam (binomPS (-(n : ℝ) - 1 / 2)) := by
    rw [← toPowerSeries_one_add_lam_rpow]
    clear hlag hFG hchain
    have hpow : (toPowerSeries (fun t : ℝ ↦ (1 + lam * t) ^ (-1 / 2 : ℝ))) ^ (2 * n + 1) =
        toPowerSeries (fun t : ℝ ↦ ((1 + lam * t) ^ (-1 / 2 : ℝ)) ^ (2 * n + 1)) :=
      (toPowerSeries_pow ha_V (2 * n + 1)).symm
    rw [hpow]
    refine toPowerSeries_congr ?_
    have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + lam * t :=
      (continuousAt_const.fun_add (continuousAt_const.fun_mul continuousAt_id)).eventually
        (Ioi_mem_nhds h10)
    filter_upwards [hpos] with t ht
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    push_cast
    ring
  rw [a_coeff, ← coeff_toPowerSeries (G_dens lam i) (2 * n)]
  change PowerSeries.coeff (2 * n) F = _
  rw [hlag, hVpow]

lemma ring_choose_succ (a : ℝ) (n : ℕ) :
    Ring.choose a (n + 1) = Ring.choose a n * (a - n) / (n + 1) := by
  have h := Ring.choose_smul_choose a (n := n + 1) (k := n) (Nat.le_succ n)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul] at h
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← Nat.cast_add_one, eq_div_iff hn]
  push_cast at h ⊢
  linarith

lemma ring_choose_zero (a : ℝ) : Ring.choose a 0 = 1 :=
  Ring.choose_zero_right a

lemma ring_choose_one (a : ℝ) : Ring.choose a 1 = a :=
  Ring.choose_one_right a

lemma ring_choose_two (a : ℝ) : Ring.choose a 2 = a * (a - 1) / 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ring_choose_succ, ring_choose_one]
  norm_num

lemma ring_choose_three (a : ℝ) : Ring.choose a 3 = a * (a - 1) * (a - 2) / 6 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, ring_choose_succ, ring_choose_two]
  push_cast
  ring

lemma ring_choose_four (a : ℝ) : Ring.choose a 4 = a * (a - 1) * (a - 2) * (a - 3) / 24 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, ring_choose_succ, ring_choose_three]
  push_cast
  ring

@[simp]
lemma a_coeff_zero (lam : ℝ) (i : ℤ) : a_coeff lam i 0 = 1 := by
  rw [a_coeff_eq_powerSeries, mul_zero, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one]
  simp [binomPS]

lemma a_coeff_one_formula (lam : ℝ) (i : ℤ) :
    a_coeff lam i 1 =
      ((i : ℝ) - 1 / 2) * ((i : ℝ) - 3 / 2) / 2 - 3 * lam * ((i : ℝ) - 1 / 2) / 2 +
        15 * lam ^ 2 / 8 := by
  rw [a_coeff_eq_powerSeries, show 2 * 1 = 2 from rfl, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, binomPS,
    PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  rw [ring_choose_zero, ring_choose_one, ring_choose_two, ring_choose_zero,
    ring_choose_one, ring_choose_two]
  ring

lemma a_coeff_zero_one (lam : ℝ) :
    a_coeff lam 0 1 = 3 / 8 + 3 / 4 * lam + 15 / 8 * lam ^ 2 := by
  rw [a_coeff_one_formula]; norm_num; ring

lemma a_coeff_one_one (lam : ℝ) :
    a_coeff lam 1 1 = -1 / 8 - 3 / 4 * lam + 15 / 8 * lam ^ 2 := by
  rw [a_coeff_one_formula]; norm_num; ring

lemma a_coeff_neg_one_one (lam : ℝ) :
    a_coeff lam (-1) 1 = 15 / 8 + 9 / 4 * lam + 15 / 8 * lam ^ 2 := by
  rw [a_coeff_one_formula]; norm_num; ring

lemma a_coeff_two_formula (lam : ℝ) (i : ℤ) :
    a_coeff lam i 2 =
      Ring.choose ((i : ℝ) - 1 / 2) 0 * (lam ^ 4 * Ring.choose (-(2 : ℝ) - 1 / 2) 4) +
      Ring.choose ((i : ℝ) - 1 / 2) 1 * (lam ^ 3 * Ring.choose (-(2 : ℝ) - 1 / 2) 3) +
      Ring.choose ((i : ℝ) - 1 / 2) 2 * (lam ^ 2 * Ring.choose (-(2 : ℝ) - 1 / 2) 2) +
      Ring.choose ((i : ℝ) - 1 / 2) 3 * (lam ^ 1 * Ring.choose (-(2 : ℝ) - 1 / 2) 1) +
      Ring.choose ((i : ℝ) - 1 / 2) 4 * (lam ^ 0 * Ring.choose (-(2 : ℝ) - 1 / 2) 0) := by
  rw [a_coeff_eq_powerSeries, show 2 * 2 = 4 from rfl, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, binomPS,
    PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  push_cast
  ring

lemma a_coeff_zero_two (lam : ℝ) :
    a_coeff lam 0 2 =
      35 / 128 + 25 / 32 * lam + 105 / 64 * lam ^ 2 + 105 / 32 * lam ^ 3 + 1155 / 128 * lam ^ 4 := by
  rw [a_coeff_two_formula, ring_choose_zero, ring_choose_one, ring_choose_two,
    ring_choose_three, ring_choose_four, ring_choose_zero, ring_choose_one, ring_choose_two,
    ring_choose_three, ring_choose_four]
  norm_num; ring

lemma a_coeff_one_two (lam : ℝ) :
    a_coeff lam 1 2 =
      -5 / 128 - 5 / 32 * lam - 35 / 64 * lam ^ 2 - 105 / 32 * lam ^ 3 + 1155 / 128 * lam ^ 4 := by
  rw [a_coeff_two_formula, ring_choose_zero, ring_choose_one, ring_choose_two,
    ring_choose_three, ring_choose_four, ring_choose_zero, ring_choose_one, ring_choose_two,
    ring_choose_three, ring_choose_four]
  norm_num; ring

lemma a_coeff_neg_one_two (lam : ℝ) :
    a_coeff lam (-1) 2 =
      315 / 128 + 175 / 32 * lam + 525 / 64 * lam ^ 2 + 315 / 32 * lam ^ 3 + 1155 / 128 * lam ^ 4 := by
  rw [a_coeff_two_formula, ring_choose_zero, ring_choose_one, ring_choose_two,
    ring_choose_three, ring_choose_four, ring_choose_zero, ring_choose_one, ring_choose_two,
    ring_choose_three, ring_choose_four]
  norm_num; ring

/-- First derivative of a quotient `K1 / K0`. -/
lemma deriv_div_eq {K0 K1 : ℝ → ℝ} {x : ℝ}
    (hK0 : DifferentiableAt ℝ K0 x) (hK1 : DifferentiableAt ℝ K1 x) (h0 : K0 x ≠ 0) :
    deriv (fun t ↦ K1 t / K0 t) x = (deriv K1 x * K0 x - K1 x * deriv K0 x) / (K0 x) ^ 2 :=
  (hK1.hasDerivAt.div hK0.hasDerivAt h0).deriv

/-- Quotient determinant identity:
`(K1/K0)' (K2/K0)'' - (K2/K0)' (K1/K0)'' = det(K, K', K'') / K0^3` where `K = (K0, K1, K2)`. -/
lemma det_ratio_eq {K0 K1 K2 : ℝ → ℝ} {x : ℝ}
    (hK0 : ContDiffAt ℝ 2 K0 x) (hK1 : ContDiffAt ℝ 2 K1 x) (hK2 : ContDiffAt ℝ 2 K2 x)
    (h0 : K0 x ≠ 0) :
    deriv (fun t ↦ K1 t / K0 t) x * iteratedDeriv 2 (fun t ↦ K2 t / K0 t) x -
      deriv (fun t ↦ K2 t / K0 t) x * iteratedDeriv 2 (fun t ↦ K1 t / K0 t) x =
      (K0 x * (deriv K1 x * iteratedDeriv 2 K2 x - deriv K2 x * iteratedDeriv 2 K1 x) -
        deriv K0 x * (K1 x * iteratedDeriv 2 K2 x - K2 x * iteratedDeriv 2 K1 x) +
        iteratedDeriv 2 K0 x * (K1 x * deriv K2 x - K2 x * deriv K1 x)) / (K0 x) ^ 3 := by
  have hK0_ev : ∀ᶠ t in 𝓝 x, K0 t ≠ 0 :=
    hK0.continuousAt.eventually_ne h0
  have hcd0 : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 2 K0 t := hK0.eventually (by norm_num)
  have hcd1 : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 2 K1 t := hK1.eventually (by norm_num)
  have hcd2 : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 2 K2 t := hK2.eventually (by norm_num)
  have h_second (Ki : ℝ → ℝ) (hKi : ContDiffAt ℝ 2 Ki x) (hcdi : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 2 Ki t) :
      iteratedDeriv 2 (fun t ↦ Ki t / K0 t) x =
        (K0 x * (iteratedDeriv 2 Ki x * K0 x - Ki x * iteratedDeriv 2 K0 x) -
          2 * deriv K0 x * (deriv Ki x * K0 x - Ki x * deriv K0 x)) / (K0 x) ^ 3 := by
    let q := fun t ↦ Ki t / K0 t
    have hq_cd : ContDiffAt ℝ 2 q x := hKi.div hK0 h0
    have hq_d1 : DifferentiableAt ℝ (deriv q) x :=
      (hq_cd.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hK0_d1 : DifferentiableAt ℝ K0 x := hK0.differentiableAt (by norm_num)
    have hK0_d2 : DifferentiableAt ℝ (deriv K0) x :=
      (hK0.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hKi_d1 : DifferentiableAt ℝ Ki x := hKi.differentiableAt (by norm_num)
    have hKi_d2 : DifferentiableAt ℝ (deriv Ki) x :=
      (hKi.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hev : (fun t ↦ deriv q t * K0 t ^ 2) =ᶠ[𝓝 x] (fun t ↦ deriv Ki t * K0 t - Ki t * deriv K0 t) := by
      filter_upwards [hK0_ev, hcd0, hcdi] with t ht0 htK0 htKi
      have hqt : deriv q t = (deriv Ki t * K0 t - Ki t * deriv K0 t) / K0 t ^ 2 :=
        deriv_div_eq (htK0.differentiableAt (by norm_num)) (htKi.differentiableAt (by norm_num)) ht0
      rw [hqt, div_mul_cancel₀ _ (pow_ne_zero 2 ht0)]
    have hd_lhs : HasDerivAt (fun t ↦ deriv q t * K0 t ^ 2)
        (deriv (deriv q) x * K0 x ^ 2 + deriv q x * (2 * K0 x ^ 1 * deriv K0 x)) x :=
      hq_d1.hasDerivAt.mul (hK0_d1.hasDerivAt.pow 2)
    have hd_rhs : HasDerivAt (fun t ↦ deriv Ki t * K0 t - Ki t * deriv K0 t)
        ((deriv (deriv Ki) x * K0 x + deriv Ki x * deriv K0 x) -
          (deriv Ki x * deriv K0 x + Ki x * deriv (deriv K0) x)) x :=
      (hKi_d2.hasDerivAt.mul hK0_d1.hasDerivAt).sub (hKi_d1.hasDerivAt.mul hK0_d2.hasDerivAt)
    have heq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
    have hid2 : ∀ f : ℝ → ℝ, deriv (deriv f) x = iteratedDeriv 2 f x := fun f ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hid2 q, hid2 Ki, hid2 K0] at heq
    have hq1 : deriv q x = (deriv Ki x * K0 x - Ki x * deriv K0 x) / K0 x ^ 2 :=
      deriv_div_eq hK0_d1 hKi_d1 h0
    change iteratedDeriv 2 q x = _
    rw [hq1] at heq
    field_simp [h0] at heq ⊢
    linarith
  have hdq1 : deriv (fun t ↦ K1 t / K0 t) x = (deriv K1 x * K0 x - K1 x * deriv K0 x) / K0 x ^ 2 :=
    deriv_div_eq (hK0.differentiableAt (by norm_num)) (hK1.differentiableAt (by norm_num)) h0
  have hdq2 : deriv (fun t ↦ K2 t / K0 t) x = (deriv K2 x * K0 x - K2 x * deriv K0 x) / K0 x ^ 2 :=
    deriv_div_eq (hK0.differentiableAt (by norm_num)) (hK2.differentiableAt (by norm_num)) h0
  rw [hdq1, hdq2, h_second K1 hK1 hcd1, h_second K2 hK2 hcd2]
  field_simp [h0]
  ring

@[simp]
lemma deriv_K_norm_zero (lam : ℝ) (i : ℤ) :
    deriv (K_norm lam i) 0 = a_coeff lam i 1 * (Real.pi / 8) := by
  rw [← iteratedDeriv_one, iteratedDeriv_K_norm_zero, W_moment_one]
  norm_num

@[simp]
lemma iteratedDeriv_two_K_norm_zero (lam : ℝ) (i : ℤ) :
    iteratedDeriv 2 (K_norm lam i) 0 = a_coeff lam i 2 * (Real.pi / 8) := by
  rw [iteratedDeriv_K_norm_zero, W_moment_two]
  norm_num
  ring

@[simp]
lemma deriv_ξ_norm_zero (lam : ℝ) : deriv (ξ_norm lam) 0 = -(1 + 3 * lam) / 8 := by
  change deriv (fun h ↦ K_norm lam 1 h / K_norm lam 0 h) 0 = _
  rw [deriv_div_eq (analyticAt_K_norm_zero lam 0).differentiableAt
    (analyticAt_K_norm_zero lam 1).differentiableAt (by rw [K_norm_zero]; positivity),
    K_norm_zero, K_norm_zero, deriv_K_norm_zero, deriv_K_norm_zero,
    a_coeff_one_one, a_coeff_zero_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

@[simp]
lemma deriv_η_norm_zero (lam : ℝ) : deriv (η_norm lam) 0 = 3 * (1 + lam) / 8 := by
  change deriv (fun h ↦ K_norm lam (-1) h / K_norm lam 0 h) 0 = _
  rw [deriv_div_eq (analyticAt_K_norm_zero lam 0).differentiableAt
    (analyticAt_K_norm_zero lam (-1)).differentiableAt (by rw [K_norm_zero]; positivity),
    K_norm_zero, K_norm_zero, deriv_K_norm_zero, deriv_K_norm_zero,
    a_coeff_neg_one_one, a_coeff_zero_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- `eq:center-det`: `(ξ' η'' - η' ξ'')(0) = -(5/128) * (1 + 3*lam)^2`. -/
lemma curvature_det_ξ_η_zero (lam : ℝ) :
    deriv (ξ_norm lam) 0 * iteratedDeriv 2 (η_norm lam) 0 -
      deriv (η_norm lam) 0 * iteratedDeriv 2 (ξ_norm lam) 0 =
      -(5 / 128 : ℝ) * (1 + 3 * lam) ^ 2 := by
  change deriv (fun h ↦ K_norm lam 1 h / K_norm lam 0 h) 0 *
      iteratedDeriv 2 (fun h ↦ K_norm lam (-1) h / K_norm lam 0 h) 0 -
      deriv (fun h ↦ K_norm lam (-1) h / K_norm lam 0 h) 0 *
      iteratedDeriv 2 (fun h ↦ K_norm lam 1 h / K_norm lam 0 h) 0 = _
  rw [det_ratio_eq (analyticAt_K_norm_zero lam 0).contDiffAt
    (analyticAt_K_norm_zero lam 1).contDiffAt (analyticAt_K_norm_zero lam (-1)).contDiffAt
    (by rw [K_norm_zero]; positivity),
    K_norm_zero, K_norm_zero, K_norm_zero,
    deriv_K_norm_zero, deriv_K_norm_zero, deriv_K_norm_zero,
    iteratedDeriv_two_K_norm_zero, iteratedDeriv_two_K_norm_zero, iteratedDeriv_two_K_norm_zero,
    a_coeff_zero_one, a_coeff_one_one, a_coeff_neg_one_one,
    a_coeff_zero_two, a_coeff_one_two, a_coeff_neg_one_two]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

end CenterExpansion

/-! ## Section 4: Scaled general potential moments -/

section ScaledMoments

/-- Left connected sublevel set `{q > 0 | q ≤ p ∧ ∀ y ∈ [q, p], V y ≤ h}`. -/
def wellLeft (V : ℝ → ℝ) (p h : ℝ) : Set ℝ :=
  {q : ℝ | 0 < q ∧ q ≤ p ∧ ∀ y ∈ Icc q p, V y ≤ h}

/-- Right connected sublevel set `{q ≥ p | ∀ y ∈ [p, q], V y ≤ h}`. -/
def wellRight (V : ℝ → ℝ) (p h : ℝ) : Set ℝ :=
  {q : ℝ | p ≤ q ∧ ∀ y ∈ Icc p q, V y ≤ h}

/-- Left turning point of `V` around local minimum `p > 0` at energy `h`. -/
noncomputable def q_left (V : ℝ → ℝ) (p h : ℝ) : ℝ := sInf (wellLeft V p h)

/-- Right turning point of `V` around local minimum `p > 0` at energy `h`. -/
noncomputable def q_right (V : ℝ → ℝ) (p h : ℝ) : ℝ := sSup (wellRight V p h)

/-- Potential moment `J_i(h) = ∫_{q_left}^{q_right} q^{i - 1/2} √(h - V q) dq`. -/
noncomputable def J_moment (V : ℝ → ℝ) (p : ℝ) (i : ℤ) (h : ℝ) : ℝ :=
  ∫ q in q_left V p h..q_right V p h, q ^ ((i : ℝ) - 1 / 2) * Real.sqrt (h - V q)

/-- Period-averaged moment ratio `ξ(h) = J_1(h) / J_0(h)`, extended to `ξ(V p) = p`. -/
noncomputable def ξ_ratio (V : ℝ → ℝ) (p h : ℝ) : ℝ :=
  if h = V p then p else J_moment V p 1 h / J_moment V p 0 h

/-- Period-averaged reciprocal ratio `η(h) = J_{-1}(h) / J_0(h)`, extended to `η(V p) = 1/p`. -/
noncomputable def η_ratio (V : ℝ → ℝ) (p h : ℝ) : ℝ :=
  if h = V p then 1 / p else J_moment V p (-1) h / J_moment V p 0 h

private lemma U0_strictAntiOn_left {lam a : ℝ} (ha_lt : a < 1)
    (hpos_a : 0 < 2 + 3 * lam * (a - 1)) :
    StrictAntiOn (U0 lam) (Icc a 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a 1) (contDiff_U0 lam).continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [deriv_U0]
  have hx1 : x - 1 < 0 := sub_neg.mpr hx.2
  have hpos_x : 0 < 2 + 3 * lam * (x - 1) := by
    have ht_pos : 0 < (1 - x) / (1 - a) := div_pos (sub_pos.mpr hx.2) (sub_pos.mpr ha_lt)
    have ht_le : (1 - x) / (1 - a) ≤ 1 := (div_le_one (sub_pos.mpr ha_lt)).mpr (sub_le_sub_left hx.1.le 1)
    have h1t : 0 ≤ 1 - (1 - x) / (1 - a) := sub_nonneg.mpr ht_le
    have hlin : 2 + 3 * lam * (x - 1) =
        (1 - (1 - x) / (1 - a)) * 2 + ((1 - x) / (1 - a)) * (2 + 3 * lam * (a - 1)) := by
      have ha1 : 1 - a ≠ 0 := sub_ne_zero.mpr ha_lt.ne'
      field_simp [ha1]; ring
    rw [hlin]
    positivity
  exact mul_neg_of_neg_of_pos hx1 hpos_x

private lemma U0_strictMonoOn_right {lam b : ℝ} (hb_gt : 1 < b)
    (hpos_b : 0 < 2 + 3 * lam * (b - 1)) :
    StrictMonoOn (U0 lam) (Icc 1 b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 b) (contDiff_U0 lam).continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [deriv_U0]
  have hx1 : 0 < x - 1 := sub_pos.mpr hx.1
  have hpos_x : 0 < 2 + 3 * lam * (x - 1) := by
    have ht_pos : 0 < (x - 1) / (b - 1) := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hb_gt)
    have ht_le : (x - 1) / (b - 1) ≤ 1 := (div_le_one (sub_pos.mpr hb_gt)).mpr (sub_le_sub_right hx.2.le 1)
    have h1t : 0 ≤ 1 - (x - 1) / (b - 1) := sub_nonneg.mpr ht_le
    have hlin : 2 + 3 * lam * (x - 1) =
        (1 - (x - 1) / (b - 1)) * 2 + ((x - 1) / (b - 1)) * (2 + 3 * lam * (b - 1)) := by
      have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb_gt.ne'
      field_simp [hb1]; ring
    rw [hlin]
    positivity
  exact mul_pos hx1 hpos_x

lemma q_left_eq {V : ℝ → ℝ} {p c_p lam h : ℝ}
    (hp : 0 < p) (hc : 0 < c_p)
    (hV : ∀ x, V (p * x) - V p = c_p * U0 lam x)
    (hu : (h - V p) / c_p ∈ Ioo 0 (h_bnd lam)) :
    q_left V p h = p * L_turn lam ((h - V p) / c_p) := by
  set u := (h - V p) / c_p
  have hL_pos : 0 < L_turn lam u := L_turn_pos hu
  have hL_lt : L_turn lam u < 1 := L_turn_lt_one hu
  have hL_deriv_pos : 0 < 2 + 3 * lam * (L_turn lam u - 1) := by
    have hm := w_param_mem_w_dom (abs_neg_sqrt_lt_of_mem_Ioo hu)
    simpa [L_turn] using two_add_three_lam_mul_pos_of_mem_w_dom hm
  have hV_eq : ∀ y, V y = V p + c_p * U0 lam (y / p) := fun y ↦ by
    have := hV (y / p)
    rw [mul_div_cancel₀ _ hp.ne'] at this
    linarith
  have hu_eq : h = V p + c_p * u := by simp only [u]; field_simp [hc.ne']; ring
  have hmem : p * L_turn lam u ∈ wellLeft V p h := by
    refine ⟨mul_pos hp hL_pos, mul_le_of_le_one_right hp.le hL_lt.le, fun y hy ↦ ?_⟩
    have hyx : y / p ∈ Icc (L_turn lam u) 1 :=
      ⟨(le_div_iff₀ hp).mpr (by linarith [hy.1]), (div_le_one hp).mpr hy.2⟩
    have hU_le : U0 lam (y / p) ≤ u := by
      have hU := (U0_strictAntiOn_left hL_lt hL_deriv_pos).antitoneOn ⟨le_rfl, hL_lt.le⟩ hyx hyx.1
      simpa [U0_L_turn hu] using hU
    rw [hV_eq y, hu_eq]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hU_le hc.le) _
  have hlb : ∀ q ∈ wellLeft V p h, p * L_turn lam u ≤ q := by
    intro q hq
    by_contra! hlt
    set x := q / p
    have hx_lt : x < L_turn lam u := (div_lt_iff₀ hp).mpr (by linarith)
    have hcont : ContinuousAt (fun z : ℝ ↦ 2 + 3 * lam * (z - 1)) (L_turn lam u) := by fun_prop
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont
      ((2 + 3 * lam * (L_turn lam u - 1)) / 2) (by positivity)
    let ε := min (δ / 2) ((L_turn lam u - x) / 2)
    have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
    let y := L_turn lam u - ε
    have hy_gt_x : x < y := by
      change x < L_turn lam u - ε
      linarith [min_le_right (δ / 2) ((L_turn lam u - x) / 2)]
    have hy_lt_L : y < L_turn lam u := by change L_turn lam u - ε < L_turn lam u; linarith
    have hy_deriv : 0 < 2 + 3 * lam * (y - 1) := by
      have hdist : dist y (L_turn lam u) < δ := by
        rw [Real.dist_eq, abs_lt]
        have hε_le : ε ≤ δ / 2 := min_le_left _ _
        change -δ < L_turn lam u - ε - L_turn lam u ∧ L_turn lam u - ε - L_turn lam u < δ
        constructor <;> linarith
      have hd := hδ hdist
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    have hUy : u < U0 lam y := by
      have hU := U0_strictAntiOn_left (hy_lt_L.trans hL_lt) hy_deriv
        ⟨le_rfl, (hy_lt_L.trans hL_lt).le⟩ ⟨hy_lt_L.le, hL_lt.le⟩ hy_lt_L
      rwa [U0_L_turn hu] at hU
    have hpy_mem : p * y ∈ Icc q p :=
      ⟨by rw [show q = p * x by simp [x, mul_div_cancel₀ _ hp.ne']]; exact mul_le_mul_of_nonneg_left hy_gt_x.le hp.le,
       mul_le_of_le_one_right hp.le (hy_lt_L.trans hL_lt).le⟩
    have hV_gt : h < V (p * y) := by
      rw [hV_eq (p * y), mul_div_cancel_left₀ _ hp.ne', hu_eq]
      exact add_lt_add_right (mul_lt_mul_of_pos_left hUy hc) _
    exact not_le_of_gt hV_gt (hq.2.2 (p * y) hpy_mem)
  exact le_antisymm (csInf_le ⟨0, fun q hq ↦ hq.1.le⟩ hmem)
    (le_csInf ⟨p * L_turn lam u, hmem⟩ hlb)

lemma q_right_eq {V : ℝ → ℝ} {p c_p lam h : ℝ}
    (hp : 0 < p) (hc : 0 < c_p)
    (hV : ∀ x, V (p * x) - V p = c_p * U0 lam x)
    (hu : (h - V p) / c_p ∈ Ioo 0 (h_bnd lam)) :
    q_right V p h = p * R_turn lam ((h - V p) / c_p) := by
  set u := (h - V p) / c_p
  have hR_gt : 1 < R_turn lam u := one_lt_R_turn hu
  have hR_deriv_pos : 0 < 2 + 3 * lam * (R_turn lam u - 1) := by
    have hm := w_param_mem_w_dom (abs_sqrt_lt_of_mem_Ioo hu)
    simpa [R_turn] using two_add_three_lam_mul_pos_of_mem_w_dom hm
  have hV_eq : ∀ y, V y = V p + c_p * U0 lam (y / p) := fun y ↦ by
    have := hV (y / p)
    rw [mul_div_cancel₀ _ hp.ne'] at this
    linarith
  have hu_eq : h = V p + c_p * u := by simp only [u]; field_simp [hc.ne']; ring
  have hmem : p * R_turn lam u ∈ wellRight V p h := by
    refine ⟨le_mul_of_one_le_right hp.le hR_gt.le, fun y hy ↦ ?_⟩
    have hyx : y / p ∈ Icc 1 (R_turn lam u) :=
      ⟨(one_le_div hp).mpr hy.1, (div_le_iff₀ hp).mpr (by linarith [hy.2])⟩
    have hU_le : U0 lam (y / p) ≤ u := by
      have hU := (U0_strictMonoOn_right hR_gt hR_deriv_pos).monotoneOn hyx ⟨hR_gt.le, le_rfl⟩ hyx.2
      simpa [U0_R_turn hu] using hU
    rw [hV_eq y, hu_eq]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hU_le hc.le) _
  have hub : ∀ q ∈ wellRight V p h, q ≤ p * R_turn lam u := by
    intro q hq
    by_contra! hgt
    set x := q / p
    have hx_gt : R_turn lam u < x := (lt_div_iff₀ hp).mpr (by linarith)
    have hcont : ContinuousAt (fun z : ℝ ↦ 2 + 3 * lam * (z - 1)) (R_turn lam u) := by fun_prop
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont
      ((2 + 3 * lam * (R_turn lam u - 1)) / 2) (by positivity)
    let ε := min (δ / 2) ((x - R_turn lam u) / 2)
    have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
    let y := R_turn lam u + ε
    have hy_gt_R : R_turn lam u < y := by change R_turn lam u < R_turn lam u + ε; linarith
    have hy_lt_x : y < x := by
      change R_turn lam u + ε < x
      linarith [min_le_right (δ / 2) ((x - R_turn lam u) / 2)]
    have hy_deriv : 0 < 2 + 3 * lam * (y - 1) := by
      have hdist : dist y (R_turn lam u) < δ := by
        rw [Real.dist_eq, abs_lt]
        have hε_le : ε ≤ δ / 2 := min_le_left _ _
        change -δ < R_turn lam u + ε - R_turn lam u ∧ R_turn lam u + ε - R_turn lam u < δ
        constructor <;> linarith
      have hd := hδ hdist
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    have hUy : u < U0 lam y := by
      have hU := U0_strictMonoOn_right (hR_gt.trans hy_gt_R) hy_deriv
        ⟨hR_gt.le, hy_gt_R.le⟩ ⟨(hR_gt.trans hy_gt_R).le, le_rfl⟩ hy_gt_R
      rwa [U0_R_turn hu] at hU
    have hpy_mem : p * y ∈ Icc p q :=
      ⟨le_mul_of_one_le_right hp.le (hR_gt.trans hy_gt_R).le,
       by rw [show q = p * x by simp [x, mul_div_cancel₀ _ hp.ne']]; exact mul_le_mul_of_nonneg_left hy_lt_x.le hp.le⟩
    have hV_gt : h < V (p * y) := by
      rw [hV_eq (p * y), mul_div_cancel_left₀ _ hp.ne', hu_eq]
      exact add_lt_add_right (mul_lt_mul_of_pos_left hUy hc) _
    exact not_le_of_gt hV_gt (hq.2 (p * y) hpy_mem)
  exact le_antisymm (csSup_le ⟨p * R_turn lam u, hmem⟩ hub)
    (le_csSup ⟨p * R_turn lam u, hub⟩ hmem)

/-- Scaling of moments `J_moment V p i h = √c_p * p^{i + 1/2} * J_norm lam i ((h - V p)/c_p)`. -/
lemma J_moment_scaling {V : ℝ → ℝ} {p c_p lam : ℝ} (hp : 0 < p) (hc : 0 < c_p)
    (hV : ∀ x, V (p * x) - V p = c_p * U0 lam x)
    (i : ℤ) {h : ℝ} (hh : (h - V p) / c_p ∈ Ioo 0 (h_bnd lam)) :
    J_moment V p i h =
      Real.sqrt c_p * p ^ ((i : ℝ) + 1 / 2) * J_norm lam i ((h - V p) / c_p) := by
  set u := (h - V p) / c_p
  have hql := q_left_eq hp hc hV hh
  have hqr := q_right_eq hp hc hV hh
  unfold J_moment J_norm
  rw [hql, hqr]
  have hL_pos : 0 < L_turn lam u := L_turn_pos hh
  have hL_lt_R : L_turn lam u < R_turn lam u := L_turn_lt_R_turn hh
  have hcont_g : ContinuousOn (fun q : ℝ ↦ q ^ ((i : ℝ) - 1 / 2) * Real.sqrt (h - V q))
      (uIcc (p * L_turn lam u) (p * R_turn lam u)) := by
    rw [uIcc_of_le (mul_le_mul_of_nonneg_left hL_lt_R.le hp.le)]
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.rpow_const continuousOn_id fun q hq ↦ Or.inl ?_
      exact (mul_pos hp hL_pos).trans_le hq.1 |>.ne'
    · refine ContinuousOn.sqrt (continuousOn_const.sub ?_)
      have hV_eq : V = fun q ↦ V p + c_p * U0 lam (q / p) := by
        ext q; have := hV (q / p); rw [mul_div_cancel₀ _ hp.ne'] at this; linarith
      rw [hV_eq]
      exact (continuous_const.add (continuous_const.mul ((contDiff_U0 lam).continuous.comp (continuous_id.div_const p)))).continuousOn
  have hcov := intervalIntegral.integral_comp_mul_deriv'
    (a := L_turn lam u) (b := R_turn lam u)
    (f := fun x ↦ p * x) (f' := fun _ ↦ p)
    (g := fun q ↦ q ^ ((i : ℝ) - 1 / 2) * Real.sqrt (h - V q))
    (fun x _ ↦ (hasDerivAt_id x).const_mul p |>.congr_deriv (by ring))
    continuousOn_const
    (by
      have h_im : Set.image (fun x ↦ p * x) (uIcc (L_turn lam u) (R_turn lam u)) ⊆
          uIcc (p * L_turn lam u) (p * R_turn lam u) := by
        rw [uIcc_of_le hL_lt_R.le, uIcc_of_le (mul_le_mul_of_nonneg_left hL_lt_R.le hp.le)]
        rintro q ⟨x, hx, rfl⟩
        exact ⟨mul_le_mul_of_nonneg_left hx.1 hp.le, mul_le_mul_of_nonneg_left hx.2 hp.le⟩
      exact hcont_g.mono h_im)
  rw [← hcov, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hL_lt_R.le] at hx
  have hx_pos : 0 < x := hL_pos.trans_le hx.1
  have hsub : h - V (p * x) = c_p * (u - U0 lam x) := by
    have := hV x
    simp only [u]
    field_simp [hc.ne']
    linarith
  dsimp only [Function.comp_def]
  rw [hsub, Real.sqrt_mul hc.le, Real.mul_rpow hp.le hx_pos.le]
  have hp_pow : p ^ ((i : ℝ) + 1 / 2) = p ^ ((i : ℝ) - 1 / 2) * p := by
    rw [show (i : ℝ) + 1 / 2 = ((i : ℝ) - 1 / 2) + 1 by ring, Real.rpow_add hp, Real.rpow_one]
  rw [hp_pow]
  ring

/-- Scaling of `ξ_ratio` on `[V p, V p + c_p * h_bnd lam)`. -/
lemma ξ_ratio_scaling {V : ℝ → ℝ} {p c_p lam : ℝ} (hp : 0 < p) (hc : 0 < c_p)
    (hV : ∀ x, V (p * x) - V p = c_p * U0 lam x)
    {h : ℝ} (hh : h ∈ Ico (V p) (V p + c_p * h_bnd lam)) :
    ξ_ratio V p h = p * ξ_norm lam ((h - V p) / c_p) := by
  by_cases h0 : h = V p
  · subst h0
    simp [ξ_ratio, ξ_norm_zero]
  · have hu : (h - V p) / c_p ∈ Ioo 0 (h_bnd lam) := by
      refine ⟨div_pos (sub_pos.mpr (lt_of_le_of_ne hh.1 (Ne.symm h0))) hc, (div_lt_iff₀ hc).mpr ?_⟩
      linarith [hh.2]
    unfold ξ_ratio
    simp only [h0, ↓reduceIte]
    rw [J_moment_scaling hp hc hV 1 hu, J_moment_scaling hp hc hV 0 hu,
      ξ_norm_eq_div hu]
    have hsq : Real.sqrt c_p ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hp_add : p ^ ((1 : ℤ) + (1 / 2 : ℝ)) = p * p ^ ((0 : ℤ) + (1 / 2 : ℝ)) := by
      push_cast
      rw [zero_add, show (1 : ℝ) + 1 / 2 = 1 + (1 / 2 : ℝ) by ring, Real.rpow_add hp, Real.rpow_one]
    rw [hp_add]
    field_simp [hsq, (Real.rpow_pos_of_pos hp (1 / 2 : ℝ)).ne']

/-- Scaling of `η_ratio` on `[V p, V p + c_p * h_bnd lam)`. -/
lemma η_ratio_scaling {V : ℝ → ℝ} {p c_p lam : ℝ} (hp : 0 < p) (hc : 0 < c_p)
    (hV : ∀ x, V (p * x) - V p = c_p * U0 lam x)
    {h : ℝ} (hh : h ∈ Ico (V p) (V p + c_p * h_bnd lam)) :
    η_ratio V p h = (1 / p) * η_norm lam ((h - V p) / c_p) := by
  by_cases h0 : h = V p
  · subst h0
    simp [η_ratio, η_norm_zero]
  · have hu : (h - V p) / c_p ∈ Ioo 0 (h_bnd lam) := by
      refine ⟨div_pos (sub_pos.mpr (lt_of_le_of_ne hh.1 (Ne.symm h0))) hc, (div_lt_iff₀ hc).mpr ?_⟩
      linarith [hh.2]
    unfold η_ratio
    simp only [h0, ↓reduceIte]
    rw [J_moment_scaling hp hc hV (-1) hu, J_moment_scaling hp hc hV 0 hu,
      η_norm_eq_div hu]
    have hsq : Real.sqrt c_p ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hp_sub : p ^ (((-1 : ℤ) : ℝ) + 1 / 2) * p = p ^ (((0 : ℤ) : ℝ) + 1 / 2) := by
      push_cast
      nth_rw 2 [← Real.rpow_one p]
      rw [← Real.rpow_add hp]
      norm_num
    have hp_sub' : p ^ (((-1 : ℤ) : ℝ) + 1 / 2) = p ^ (((0 : ℤ) : ℝ) + 1 / 2) / p :=
      eq_div_of_mul_eq hp.ne' hp_sub
    rw [hp_sub']
    field_simp [hsq, hp.ne', (Real.rpow_pos_of_pos hp (1 / 2 : ℝ)).ne']

end ScaledMoments

/-! ## Section 5: Turning-point rational curvature (Appendix A.2) -/

section TurningPointCurvature

/-- Half-width `r(v) = (R(v) - L(v)) / 2 > 0`. -/
noncomputable def r_param (lam v : ℝ) : ℝ := (R_turn lam v - L_turn lam v) / 2

/-- Midpoint `m(v) = (R(v) + L(v)) / 2`. -/
noncomputable def m_param (lam v : ℝ) : ℝ := (R_turn lam v + L_turn lam v) / 2

/-- Turning-point discriminant factor `B(v) = 1 + 3 * lam * (m(v) - 1)`. -/
noncomputable def B_param (lam v : ℝ) : ℝ := 1 + 3 * lam * (m_param lam v - 1)

/-- Asymmetry ratio `k(v) = lam * r(v) / B(v)`. -/
noncomputable def k_param (lam v : ℝ) : ℝ := lam * r_param lam v / B_param lam v

/-- Scaled turning-point coordinate `z(v) = (√R - √L) / (√R + √L) ∈ (0, 1)`. -/
noncomputable def z_param (lam v : ℝ) : ℝ :=
  (Real.sqrt (R_turn lam v) - Real.sqrt (L_turn lam v)) /
    (Real.sqrt (R_turn lam v) + Real.sqrt (L_turn lam v))

/-- Mean root scale `p0(v) = ((√R + √L) / 2)^2 > 0`. -/
noncomputable def p0_param (lam v : ℝ) : ℝ :=
  ((Real.sqrt (R_turn lam v) + Real.sqrt (L_turn lam v)) / 2) ^ 2

/-- Normalized midpoint shift `j(v) = (1 - m(v)) / r(v)`. -/
noncomputable def j_param (lam v : ℝ) : ℝ := (1 - m_param lam v) / r_param lam v

/-- Turning-point density ratio `X(v) = D_1(v) / D_0(v)`. -/
noncomputable def X_dens (lam v : ℝ) : ℝ := D_norm lam 1 v / D_norm lam 0 v

/-- Turning-point density ratio `Y(v) = D_{-1}(v) / D_0(v)`. -/
noncomputable def Y_dens (lam v : ℝ) : ℝ := D_norm lam (-1) v / D_norm lam 0 v

/-- Scale-invariant logarithmic derivative `r(v) / r'(v) * f'(v)`. -/
noncomputable def dot_r (lam : ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  (r_param lam v / deriv (r_param lam) v) * deriv f v

lemma D_norm_pos {lam v : ℝ} (i : ℤ) (hv : v ∈ Ioo 0 (h_bnd lam)) :
    0 < D_norm lam i v := by
  unfold D_norm
  have hL : 0 < L_turn lam v ^ ((i : ℝ) - 1 / 2) := Real.rpow_pos_of_pos (L_turn_pos hv) _
  have hR : 0 < R_turn lam v ^ ((i : ℝ) - 1 / 2) :=
    Real.rpow_pos_of_pos ((zero_lt_one).trans (one_lt_R_turn hv)) _
  exact add_pos (div_pos hL (neg_pos.mpr (deriv_U0_L_turn_neg hv)))
    (div_pos hR (deriv_U0_R_turn_pos hv))

lemma analyticAt_D_norm {lam v : ℝ} (i : ℤ) (hv : v ∈ Ioo 0 (h_bnd lam)) :
    AnalyticAt ℝ (D_norm lam i) v := by
  have hev : (fun t ↦ T_norm lam i t / Real.sqrt t) =ᶠ[𝓝 v] D_norm lam i := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with t ht
    rw [T_norm_eq_sqrt_mul_D_norm i ht, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr ht.1).ne']
  have ha_T : AnalyticAt ℝ (T_norm lam i) v := by
    have hevT : (fun t ↦ (G_dens lam i (Real.sqrt t) + G_dens lam i (-Real.sqrt t)) / 2) = T_norm lam i := rfl
    have hsq := analyticAt_sqrt hv.1
    have hG1 := (analyticAt_G_dens i (abs_sqrt_lt_of_mem_Ioo hv)).comp (f := Real.sqrt) hsq
    have hG2 := (analyticAt_G_dens i (abs_neg_sqrt_lt_of_mem_Ioo hv)).comp (f := fun t ↦ -Real.sqrt t) hsq.neg
    exact (hG1.fun_add hG2).div_const
  exact (ha_T.div (analyticAt_sqrt hv.1) (Real.sqrt_pos.mpr hv.1).ne').congr hev

lemma analyticAt_X_dens {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    AnalyticAt ℝ (X_dens lam) v :=
  (analyticAt_D_norm 1 hv).div (analyticAt_D_norm 0 hv) (D_norm_pos 0 hv).ne'

lemma analyticAt_Y_dens {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    AnalyticAt ℝ (Y_dens lam) v :=
  (analyticAt_D_norm (-1) hv).div (analyticAt_D_norm 0 hv) (D_norm_pos 0 hv).ne'

lemma r_param_pos {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) : 0 < r_param lam v := by
  unfold r_param
  linarith [L_turn_lt_R_turn hv]

lemma m_param_pos {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) : 0 < m_param lam v := by
  unfold m_param
  linarith [L_turn_pos hv, one_lt_R_turn hv]

lemma L_turn_eq_m_sub_r (lam v : ℝ) : L_turn lam v = m_param lam v - r_param lam v := by
  unfold m_param r_param; ring

lemma R_turn_eq_m_add_r (lam v : ℝ) : R_turn lam v = m_param lam v + r_param lam v := by
  unfold m_param r_param; ring

lemma mid_quad_eq {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    2 * (m_param lam v - 1) + lam * (3 * (m_param lam v - 1) ^ 2 + r_param lam v ^ 2) = 0 := by
  have hdiff : U0 lam (R_turn lam v) - U0 lam (L_turn lam v) = 0 := by
    rw [U0_R_turn hv, U0_L_turn hv, sub_self]
  rw [R_turn_eq_m_add_r, L_turn_eq_m_sub_r] at hdiff
  have hid : U0 lam (m_param lam v + r_param lam v) - U0 lam (m_param lam v - r_param lam v) =
      2 * r_param lam v *
        (2 * (m_param lam v - 1) + lam * (3 * (m_param lam v - 1) ^ 2 + r_param lam v ^ 2)) := by
    unfold U0; ring
  rw [hid] at hdiff
  exact (mul_eq_zero.mp hdiff).resolve_left (mul_pos two_pos (r_param_pos hv)).ne'

lemma deriv_U0_R_eq {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    deriv (U0 lam) (R_turn lam v) =
      2 * r_param lam v * (B_param lam v + lam * r_param lam v) := by
  have hq := mid_quad_eq hv
  rw [deriv_U0, R_turn_eq_m_add_r]
  unfold B_param
  linear_combination hq

lemma neg_deriv_U0_L_eq {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    -deriv (U0 lam) (L_turn lam v) =
      2 * r_param lam v * (B_param lam v - lam * r_param lam v) := by
  have hq := mid_quad_eq hv
  rw [deriv_U0, L_turn_eq_m_sub_r]
  unfold B_param
  linear_combination -hq

lemma B_param_pos {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) : 0 < B_param lam v := by
  have h1 : 0 < deriv (U0 lam) (R_turn lam v) := deriv_U0_R_turn_pos hv
  have h2 : 0 < -deriv (U0 lam) (L_turn lam v) := neg_pos.mpr (deriv_U0_L_turn_neg hv)
  rw [deriv_U0_R_eq hv] at h1
  rw [neg_deriv_U0_L_eq hv] at h2
  have hsum : 0 < 4 * r_param lam v * B_param lam v := by linarith
  have hr : 0 < 4 * r_param lam v := mul_pos (by norm_num) (r_param_pos hv)
  exact pos_of_mul_pos_right hsum hr.le

lemma B_param_sq {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    B_param lam v ^ 2 = 1 - 3 * lam ^ 2 * r_param lam v ^ 2 := by
  have hq := mid_quad_eq hv
  unfold B_param
  linear_combination 3 * lam * hq

lemma abs_k_param_lt_one {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    |k_param lam v| < 1 := by
  have hB : 0 < B_param lam v := B_param_pos hv
  have hr : 0 < 2 * r_param lam v := mul_pos two_pos (r_param_pos hv)
  have h1 : 0 < B_param lam v + lam * r_param lam v := by
    have h := deriv_U0_R_turn_pos hv
    rw [deriv_U0_R_eq hv] at h
    exact pos_of_mul_pos_right h hr.le
  have h2 : 0 < B_param lam v - lam * r_param lam v := by
    have h := neg_pos.mpr (deriv_U0_L_turn_neg hv)
    rw [neg_deriv_U0_L_eq hv] at h
    exact pos_of_mul_pos_right h hr.le
  rw [k_param, abs_div, abs_of_pos hB, div_lt_one hB, abs_lt]
  constructor <;> linarith

lemma z_param_mem_Ioo {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    z_param lam v ∈ Ioo 0 1 := by
  have hL : 0 < Real.sqrt (L_turn lam v) := Real.sqrt_pos.mpr (L_turn_pos hv)
  have hR : 0 < Real.sqrt (R_turn lam v) := Real.sqrt_pos.mpr (zero_lt_one.trans (one_lt_R_turn hv))
  have hlt : Real.sqrt (L_turn lam v) < Real.sqrt (R_turn lam v) :=
    Real.sqrt_lt_sqrt (L_turn_pos hv).le (L_turn_lt_R_turn hv)
  unfold z_param
  exact ⟨div_pos (sub_pos.mpr hlt) (add_pos hR hL),
    (div_lt_one (add_pos hR hL)).mpr (by linarith)⟩

lemma p0_param_pos {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) : 0 < p0_param lam v := by
  have hL : 0 < Real.sqrt (L_turn lam v) := Real.sqrt_pos.mpr (L_turn_pos hv)
  have hR : 0 < Real.sqrt (R_turn lam v) := Real.sqrt_pos.mpr (zero_lt_one.trans (one_lt_R_turn hv))
  unfold p0_param
  positivity

lemma sqrt_L_turn_eq {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    Real.sqrt (L_turn lam v) = Real.sqrt (p0_param lam v) * (1 - z_param lam v) := by
  have hL : 0 ≤ Real.sqrt (L_turn lam v) := Real.sqrt_nonneg _
  have hR : 0 ≤ Real.sqrt (R_turn lam v) := Real.sqrt_nonneg _
  have hsum_pos : 0 < Real.sqrt (R_turn lam v) + Real.sqrt (L_turn lam v) := by
    linarith [Real.sqrt_pos.mpr (L_turn_pos hv), Real.sqrt_pos.mpr (zero_lt_one.trans (one_lt_R_turn hv))]
  have hsqp0 : Real.sqrt (p0_param lam v) = (Real.sqrt (R_turn lam v) + Real.sqrt (L_turn lam v)) / 2 := by
    unfold p0_param
    exact Real.sqrt_sq (by positivity)
  rw [hsqp0, z_param]
  field_simp [hsum_pos.ne']
  ring

lemma sqrt_R_turn_eq {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    Real.sqrt (R_turn lam v) = Real.sqrt (p0_param lam v) * (1 + z_param lam v) := by
  have hsum_pos : 0 < Real.sqrt (R_turn lam v) + Real.sqrt (L_turn lam v) := by
    linarith [Real.sqrt_pos.mpr (L_turn_pos hv), Real.sqrt_pos.mpr (zero_lt_one.trans (one_lt_R_turn hv))]
  have hsqp0 : Real.sqrt (p0_param lam v) = (Real.sqrt (R_turn lam v) + Real.sqrt (L_turn lam v)) / 2 := by
    unfold p0_param
    exact Real.sqrt_sq (by positivity)
  rw [hsqp0, z_param]
  field_simp [hsum_pos.ne']
  ring

lemma L_turn_eq_p0_z {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    L_turn lam v = p0_param lam v * (1 - z_param lam v) ^ 2 := by
  calc
    L_turn lam v = Real.sqrt (L_turn lam v) ^ 2 := (Real.sq_sqrt (L_turn_pos hv).le).symm
    _ = (Real.sqrt (p0_param lam v) * (1 - z_param lam v)) ^ 2 := by rw [sqrt_L_turn_eq hv]
    _ = Real.sqrt (p0_param lam v) ^ 2 * (1 - z_param lam v) ^ 2 := by ring
    _ = p0_param lam v * (1 - z_param lam v) ^ 2 := by rw [Real.sq_sqrt (p0_param_pos hv).le]

lemma R_turn_eq_p0_z {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    R_turn lam v = p0_param lam v * (1 + z_param lam v) ^ 2 := by
  calc
    R_turn lam v = Real.sqrt (R_turn lam v) ^ 2 :=
      (Real.sq_sqrt (zero_lt_one.trans (one_lt_R_turn hv)).le).symm
    _ = (Real.sqrt (p0_param lam v) * (1 + z_param lam v)) ^ 2 := by rw [sqrt_R_turn_eq hv]
    _ = Real.sqrt (p0_param lam v) ^ 2 * (1 + z_param lam v) ^ 2 := by ring
    _ = p0_param lam v * (1 + z_param lam v) ^ 2 := by rw [Real.sq_sqrt (p0_param_pos hv).le]

lemma m_param_eq_p0_z {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    m_param lam v = p0_param lam v * (1 + z_param lam v ^ 2) := by
  unfold m_param
  rw [L_turn_eq_p0_z hv, R_turn_eq_p0_z hv]
  ring

lemma r_param_eq_p0_z {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    r_param lam v = 2 * p0_param lam v * z_param lam v := by
  unfold r_param
  rw [L_turn_eq_p0_z hv, R_turn_eq_p0_z hv]
  ring

lemma lam_mul_r_eq_j {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    lam * r_param lam v = 2 * j_param lam v / (1 + 3 * j_param lam v ^ 2) := by
  have hr : r_param lam v ≠ 0 := (r_param_pos hv).ne'
  have hden : 1 + 3 * j_param lam v ^ 2 ≠ 0 := by positivity
  have hq := mid_quad_eq hv
  have hm1 : m_param lam v - 1 = -j_param lam v * r_param lam v := by
    unfold j_param; field_simp [hr]; ring
  rw [hm1] at hq
  have hq' : r_param lam v * (lam * r_param lam v * (1 + 3 * j_param lam v ^ 2) - 2 * j_param lam v) = 0 := by
    linear_combination hq
  have hq'' : lam * r_param lam v * (1 + 3 * j_param lam v ^ 2) - 2 * j_param lam v = 0 :=
    (mul_eq_zero.mp hq').resolve_left hr
  rw [eq_div_iff hden]
  linarith

lemma B_param_eq_j {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    B_param lam v = (1 - 3 * j_param lam v ^ 2) / (1 + 3 * j_param lam v ^ 2) := by
  have hr : r_param lam v ≠ 0 := (r_param_pos hv).ne'
  have hm1 : m_param lam v - 1 = -j_param lam v * r_param lam v := by
    unfold j_param; field_simp [hr]; ring
  have hden : 1 + 3 * j_param lam v ^ 2 ≠ 0 := by positivity
  unfold B_param
  rw [show 3 * lam * (m_param lam v - 1) = -3 * j_param lam v * (lam * r_param lam v) by
    rw [hm1]; ring, lam_mul_r_eq_j hv]
  field_simp [hden]
  ring

lemma k_param_eq_j {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    k_param lam v = 2 * j_param lam v / (1 - 3 * j_param lam v ^ 2) := by
  have hB : B_param lam v ≠ 0 := (B_param_pos hv).ne'
  have hden : 1 + 3 * j_param lam v ^ 2 ≠ 0 := by positivity
  have hnum : 1 - 3 * j_param lam v ^ 2 ≠ 0 := by
    have hBp := B_param_pos hv
    rw [B_param_eq_j hv] at hBp
    have hden_pos : (0 : ℝ) < 1 + 3 * j_param lam v ^ 2 := by positivity
    exact (div_pos_iff.mp hBp).elim (fun h ↦ h.1.ne') (fun h ↦ absurd h.2 (not_lt.mpr hden_pos.le))
  unfold k_param
  rw [lam_mul_r_eq_j hv, B_param_eq_j hv]
  field_simp [hden, hnum]

lemma abs_j_param_lt_third {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    |j_param lam v| < 1 / 3 := by
  have hr : r_param lam v ≠ 0 := (r_param_pos hv).ne'
  have hm1 : m_param lam v - 1 = -j_param lam v * r_param lam v := by
    unfold j_param; field_simp [hr]; ring
  have hden : (0 : ℝ) < 1 + 3 * j_param lam v ^ 2 := by positivity
  have hL : 0 < 2 + 3 * lam * (L_turn lam v - 1) := by
    have h := deriv_U0_L_turn_neg hv
    rw [deriv_U0] at h
    have hL1 : L_turn lam v - 1 < 0 := sub_neg.mpr (L_turn_lt_one hv)
    nlinarith
  have hR : 0 < 2 + 3 * lam * (R_turn lam v - 1) := by
    have h := deriv_U0_R_turn_pos hv
    rw [deriv_U0] at h
    have hR1 : 0 < R_turn lam v - 1 := sub_pos.mpr (one_lt_R_turn hv)
    nlinarith
  have hL_eq : 2 + 3 * lam * (L_turn lam v - 1) =
      2 * (1 - 3 * j_param lam v) / (1 + 3 * j_param lam v ^ 2) := by
    rw [L_turn_eq_m_sub_r, show m_param lam v - r_param lam v - 1 = (m_param lam v - 1) - r_param lam v by ring,
      hm1, show 3 * lam * (-j_param lam v * r_param lam v - r_param lam v) =
        -3 * (1 + j_param lam v) * (lam * r_param lam v) by ring, lam_mul_r_eq_j hv]
    field_simp [hden.ne']; ring
  have hR_eq : 2 + 3 * lam * (R_turn lam v - 1) =
      2 * (1 + 3 * j_param lam v) / (1 + 3 * j_param lam v ^ 2) := by
    rw [R_turn_eq_m_add_r, show m_param lam v + r_param lam v - 1 = (m_param lam v - 1) + r_param lam v by ring,
      hm1, show 3 * lam * (-j_param lam v * r_param lam v + r_param lam v) =
        3 * (1 - j_param lam v) * (lam * r_param lam v) by ring, lam_mul_r_eq_j hv]
    field_simp [hden.ne']; ring
  rw [hL_eq] at hL
  rw [hR_eq] at hR
  have hj1 : 0 < 1 - 3 * j_param lam v := by
    have := (div_pos_iff.mp hL).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_lt.mpr hden.le))
    linarith
  have hj2 : 0 < 1 + 3 * j_param lam v := by
    have := (div_pos_iff.mp hR).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_lt.mpr hden.le))
    linarith
  rw [abs_lt]
  constructor <;> linarith

/-- Algebraic factor `N = 3k + 2z - k z^2`. -/
def N_alg (z k : ℝ) : ℝ := 3 * k + 2 * z - k * z ^ 2

lemma N_alg_eq_j {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    N_alg (z_param lam v) (k_param lam v) =
      2 * (3 * j_param lam v + z_param lam v) * (1 - j_param lam v * z_param lam v) /
        (1 - 3 * j_param lam v ^ 2) := by
  have hj : |j_param lam v| < 1 / 3 := abs_j_param_lt_third hv
  have hden : 1 - 3 * j_param lam v ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hj]
  unfold N_alg
  rw [k_param_eq_j hv]
  field_simp [hden]
  ring

lemma one_add_three_lam_eq_j {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    1 + 3 * lam =
      (z_param lam v + 3 * j_param lam v) * (1 + 3 * j_param lam v * z_param lam v) /
        (z_param lam v * (1 + 3 * j_param lam v ^ 2)) := by
  set z := z_param lam v
  set p0 := p0_param lam v
  set j := j_param lam v
  have hz_pos : 0 < z := (z_param_mem_Ioo hv).1
  have hp0_pos : 0 < p0 := p0_param_pos hv
  have hr_ne : r_param lam v ≠ 0 := (r_param_pos hv).ne'
  have hp0_inv : p0 * (1 + z ^ 2 + 2 * j * z) = 1 := by
    have hm1 : m_param lam v + j * r_param lam v = 1 := by
      dsimp [j]; unfold j_param; field_simp [hr_ne]; ring
    rw [m_param_eq_p0_z hv, r_param_eq_p0_z hv] at hm1
    linarith
  have hlam : lam = j * (1 + z ^ 2 + 2 * j * z) / (z * (1 + 3 * j ^ 2)) := by
    have hl : lam * (2 * p0 * z) = 2 * j / (1 + 3 * j ^ 2) := by
      simpa [p0, z, j, ← r_param_eq_p0_z hv] using lam_mul_r_eq_j hv
    have h1 : lam * (2 * p0 * z) * (1 + 3 * j ^ 2) = 2 * j := by
      have hden : 1 + 3 * j ^ 2 ≠ 0 := by positivity
      rw [hl]
      field_simp [hden]
    have hden : z * (1 + 3 * j ^ 2) ≠ 0 := by positivity
    rw [eq_div_iff hden]
    calc
      lam * (z * (1 + 3 * j ^ 2)) = (lam * (2 * p0 * z) * (1 + 3 * j ^ 2)) * (1 + z ^ 2 + 2 * j * z) / 2 := by
        linear_combination -(lam * z * (1 + 3 * j ^ 2)) * hp0_inv
      _ = 2 * j * (1 + z ^ 2 + 2 * j * z) / 2 := by rw [h1]
      _ = j * (1 + z ^ 2 + 2 * j * z) := by ring
  have hden : z * (1 + 3 * j ^ 2) ≠ 0 := by positivity
  rw [hlam]
  field_simp [hden]
  ring

lemma N_alg_pos_iff {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    0 < N_alg (z_param lam v) (k_param lam v) ↔ 0 < 1 + 3 * lam := by
  have hz := z_param_mem_Ioo hv
  have hj := abs_j_param_lt_third hv
  have hj_lt := abs_lt.mp hj
  have h1j : 0 < 1 - j_param lam v * z_param lam v := by nlinarith [hz.1, hz.2, hj_lt.1, hj_lt.2]
  have h3j : 0 < 1 - 3 * j_param lam v ^ 2 := by nlinarith [hj_lt.1, hj_lt.2]
  have h13j : 0 < 1 + 3 * j_param lam v * z_param lam v := by nlinarith [hz.1, hz.2, hj_lt.1, hj_lt.2]
  have hz1 : 0 < z_param lam v := hz.1
  have hden2 : 0 < z_param lam v * (1 + 3 * j_param lam v ^ 2) := by positivity
  rw [N_alg_eq_j hv, one_add_three_lam_eq_j hv]
  constructor
  · intro hN
    have hnum : 0 < 2 * (3 * j_param lam v + z_param lam v) * (1 - j_param lam v * z_param lam v) :=
      (div_pos_iff.mp hN).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_lt.mpr h3j.le))
    have hsum : 0 < 3 * j_param lam v + z_param lam v := by nlinarith
    exact div_pos (mul_pos (by linarith) h13j) hden2
  · intro hlam
    have hnum : 0 < (z_param lam v + 3 * j_param lam v) * (1 + 3 * j_param lam v * z_param lam v) :=
      (div_pos_iff.mp hlam).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_lt.mpr hden2.le))
    have hsum : 0 < 3 * j_param lam v + z_param lam v := by nlinarith
    exact div_pos (mul_pos (by linarith) h1j) h3j

lemma N_alg_neg_iff {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    N_alg (z_param lam v) (k_param lam v) < 0 ↔ 1 + 3 * lam < 0 := by
  have hz := z_param_mem_Ioo hv
  have hz1 : 0 < z_param lam v := hz.1
  have hj := abs_j_param_lt_third hv
  have hj_lt := abs_lt.mp hj
  have h1j : 0 < 1 - j_param lam v * z_param lam v := by nlinarith [hz.1, hz.2, hj_lt.1, hj_lt.2]
  have h3j : 0 < 1 - 3 * j_param lam v ^ 2 := by nlinarith [hj_lt.1, hj_lt.2]
  have h13j : 0 < 1 + 3 * j_param lam v * z_param lam v := by nlinarith [hz.1, hz.2, hj_lt.1, hj_lt.2]
  have hden2 : 0 < z_param lam v * (1 + 3 * j_param lam v ^ 2) := by positivity
  rw [N_alg_eq_j hv, one_add_three_lam_eq_j hv]
  constructor
  · intro hN
    have hnum : 2 * (3 * j_param lam v + z_param lam v) * (1 - j_param lam v * z_param lam v) < 0 :=
      (div_neg_iff.mp hN).elim (fun h ↦ absurd h.2 (not_lt.mpr h3j.le)) (fun h ↦ h.1)
    have hsum : 3 * j_param lam v + z_param lam v < 0 := by nlinarith
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) h13j) hden2
  · intro hlam
    have hnum : (z_param lam v + 3 * j_param lam v) * (1 + 3 * j_param lam v * z_param lam v) < 0 :=
      (div_neg_iff.mp hlam).elim (fun h ↦ absurd h.2 (not_lt.mpr hden2.le)) (fun h ↦ h.1)
    have hsum : 3 * j_param lam v + z_param lam v < 0 := by nlinarith
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) h1j) h3j

lemma N_alg_ne_zero_of_ne {lam v : ℝ} (hlam : lam ≠ -1 / 3) (hv : v ∈ Ioo 0 (h_bnd lam)) :
    N_alg (z_param lam v) (k_param lam v) ≠ 0 := by
  intro h0
  have h13 : 1 + 3 * lam ≠ 0 := fun h ↦ hlam (by linarith)
  rcases lt_or_gt_of_ne h13 with hlt | hgt
  · exact ((N_alg_neg_iff hv).mpr hlt).ne h0
  · exact ((N_alg_pos_iff hv).mpr hgt).ne' h0

lemma one_add_k_mul_z_pos {z k : ℝ} (hz : z ∈ Ioo 0 1) (hk : |k| < 1) : 0 < 1 + k * z := by
  have hlt := abs_lt.mp hk
  nlinarith [hz.1, hz.2, hlt.1, hlt.2]

lemma one_sub_k_mul_z_pos {z k : ℝ} (hz : z ∈ Ioo 0 1) (hk : |k| < 1) : 0 < 1 - k * z := by
  have hlt := abs_lt.mp hk
  nlinarith [hz.1, hz.2, hlt.1, hlt.2]

/-- Algebraic formula `X_alg(p0, z, k) = p0 (1 - z^2) (1 - kz) / (1 + kz)`. -/
def X_alg (p0 z k : ℝ) : ℝ := p0 * (1 - z ^ 2) * (1 - k * z) / (1 + k * z)

/-- Algebraic formula `Y_alg(p0, z, k) = (1 + 3z^2 + kz(3 + z^2)) / (p0 (1 - z^2)^2 (1 + kz))`. -/
def Y_alg (p0 z k : ℝ) : ℝ :=
  (1 + 3 * z ^ 2 + k * z * (3 + z ^ 2)) / (p0 * (1 - z ^ 2) ^ 2 * (1 + k * z))

/-- `eq:XYalg` for `X_dens` and `Y_dens`. -/
lemma X_dens_eq_alg {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    X_dens lam v = X_alg (p0_param lam v) (z_param lam v) (k_param lam v) := by
  set p0 := p0_param lam v
  set z := z_param lam v
  set k := k_param lam v
  set B := B_param lam v
  set r := r_param lam v
  have hp0 : 0 < p0 := p0_param_pos hv
  have hsqp0 : 0 < Real.sqrt p0 := Real.sqrt_pos.mpr hp0
  have hz : z ∈ Ioo 0 1 := z_param_mem_Ioo hv
  have hk : |k| < 1 := abs_k_param_lt_one hv
  have hB : 0 < B := B_param_pos hv
  have hr : 0 < r := r_param_pos hv
  have hk_eq : lam * r = B * k := by
    have hk' : k = lam * r / B := rfl
    rw [hk']; field_simp [hB.ne']
  have hU_L : -deriv (U0 lam) (L_turn lam v) = 2 * r * B * (1 - k) := by
    rw [neg_deriv_U0_L_eq hv, hk_eq]; ring
  have hU_R : deriv (U0 lam) (R_turn lam v) = 2 * r * B * (1 + k) := by
    rw [deriv_U0_R_eq hv, hk_eq]; ring
  have hL_neg12 : L_turn lam v ^ ((0 : ℝ) - 1 / 2) = 1 / (Real.sqrt p0 * (1 - z)) := by
    rw [zero_sub, Real.rpow_neg (L_turn_pos hv).le, ← Real.sqrt_eq_rpow, sqrt_L_turn_eq hv, one_div]
  have hR_neg12 : R_turn lam v ^ ((0 : ℝ) - 1 / 2) = 1 / (Real.sqrt p0 * (1 + z)) := by
    rw [zero_sub, Real.rpow_neg (zero_lt_one.trans (one_lt_R_turn hv)).le,
      ← Real.sqrt_eq_rpow, sqrt_R_turn_eq hv, one_div]
  have hL_12 : L_turn lam v ^ ((1 : ℝ) - 1 / 2) = Real.sqrt p0 * (1 - z) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, sqrt_L_turn_eq hv]
  have hR_12 : R_turn lam v ^ ((1 : ℝ) - 1 / 2) = Real.sqrt p0 * (1 + z) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, sqrt_R_turn_eq hv]
  have hD0_ne : (1 - z) ≠ 0 := sub_ne_zero.mpr hz.2.ne'
  have hDz1 : (1 + z) ≠ 0 := by linarith [hz.1]
  have hk1 : (1 - k) ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hk).2.ne'
  have hk2 : (1 + k) ≠ 0 := by linarith [(abs_lt.mp hk).1]
  have hkz : (1 + k * z) ≠ 0 := (one_add_k_mul_z_pos hz hk).ne'
  have h1z2 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
  have h1k2 : 1 - k ^ 2 ≠ 0 := by nlinarith [(abs_lt.mp hk).1, (abs_lt.mp hk).2]
  have hD0 : D_norm lam 0 v =
      (1 + k * z) / (r * B * Real.sqrt p0 * (1 - z ^ 2) * (1 - k ^ 2)) := by
    unfold D_norm
    simp only [Int.cast_zero]
    rw [hL_neg12, hR_neg12, hU_L, hU_R]
    field_simp [hr.ne', hB.ne', hsqp0.ne', hD0_ne, hDz1, hk1, hk2, h1z2, h1k2]
    ring
  have hD1 : D_norm lam 1 v =
      Real.sqrt p0 * (1 - k * z) / (r * B * (1 - k ^ 2)) := by
    unfold D_norm
    simp only [Int.cast_one]
    rw [hL_12, hR_12, hU_L, hU_R]
    field_simp [hr.ne', hB.ne', hk1, hk2, h1k2]
    ring
  unfold X_dens X_alg
  rw [hD1, hD0]
  field_simp [hr.ne', hB.ne', hsqp0.ne', h1z2, h1k2, hkz]
  rw [Real.sq_sqrt hp0.le]
  ring

lemma Y_dens_eq_alg {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    Y_dens lam v = Y_alg (p0_param lam v) (z_param lam v) (k_param lam v) := by
  set p0 := p0_param lam v
  set z := z_param lam v
  set k := k_param lam v
  set B := B_param lam v
  set r := r_param lam v
  have hp0 : 0 < p0 := p0_param_pos hv
  have hsqp0 : 0 < Real.sqrt p0 := Real.sqrt_pos.mpr hp0
  have hz : z ∈ Ioo 0 1 := z_param_mem_Ioo hv
  have hk : |k| < 1 := abs_k_param_lt_one hv
  have hB : 0 < B := B_param_pos hv
  have hr : 0 < r := r_param_pos hv
  have hk_eq : lam * r = B * k := by
    have hk' : k = lam * r / B := rfl
    rw [hk']; field_simp [hB.ne']
  have hU_L : -deriv (U0 lam) (L_turn lam v) = 2 * r * B * (1 - k) := by
    rw [neg_deriv_U0_L_eq hv, hk_eq]; ring
  have hU_R : deriv (U0 lam) (R_turn lam v) = 2 * r * B * (1 + k) := by
    rw [deriv_U0_R_eq hv, hk_eq]; ring
  have hL_neg12 : L_turn lam v ^ ((0 : ℝ) - 1 / 2) = 1 / (Real.sqrt p0 * (1 - z)) := by
    rw [zero_sub, Real.rpow_neg (L_turn_pos hv).le, ← Real.sqrt_eq_rpow, sqrt_L_turn_eq hv, one_div]
  have hR_neg12 : R_turn lam v ^ ((0 : ℝ) - 1 / 2) = 1 / (Real.sqrt p0 * (1 + z)) := by
    rw [zero_sub, Real.rpow_neg (zero_lt_one.trans (one_lt_R_turn hv)).le,
      ← Real.sqrt_eq_rpow, sqrt_R_turn_eq hv, one_div]
  have hL_neg32 : L_turn lam v ^ ((-1 : ℝ) - 1 / 2) = 1 / (p0 * Real.sqrt p0 * (1 - z) ^ 3) := by
    have hL_pos := L_turn_pos hv
    rw [show (-1 : ℝ) - 1 / 2 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num, Real.rpow_mul hL_pos.le,
      ← Real.sqrt_eq_rpow, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have h3 : Real.sqrt (L_turn lam v) ^ 3 = p0 * Real.sqrt p0 * (1 - z) ^ 3 := by
      rw [sqrt_L_turn_eq hv, mul_pow, show Real.sqrt p0 ^ 3 = Real.sqrt p0 ^ 2 * Real.sqrt p0 by ring,
        Real.sq_sqrt hp0.le]
    rw [h3, one_div]
  have hR_neg32 : R_turn lam v ^ ((-1 : ℝ) - 1 / 2) = 1 / (p0 * Real.sqrt p0 * (1 + z) ^ 3) := by
    have hR_pos := zero_lt_one.trans (one_lt_R_turn hv)
    rw [show (-1 : ℝ) - 1 / 2 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hR_pos.le,
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num, Real.rpow_mul hR_pos.le,
      ← Real.sqrt_eq_rpow, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have h3 : Real.sqrt (R_turn lam v) ^ 3 = p0 * Real.sqrt p0 * (1 + z) ^ 3 := by
      rw [sqrt_R_turn_eq hv, mul_pow, show Real.sqrt p0 ^ 3 = Real.sqrt p0 ^ 2 * Real.sqrt p0 by ring,
        Real.sq_sqrt hp0.le]
    rw [h3, one_div]
  have hD0_ne : (1 - z) ≠ 0 := sub_ne_zero.mpr hz.2.ne'
  have hDz1 : (1 + z) ≠ 0 := by linarith [hz.1]
  have hk1 : (1 - k) ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hk).2.ne'
  have hk2 : (1 + k) ≠ 0 := by linarith [(abs_lt.mp hk).1]
  have hkz : (1 + k * z) ≠ 0 := (one_add_k_mul_z_pos hz hk).ne'
  have h1z2 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
  have h1k2 : 1 - k ^ 2 ≠ 0 := by nlinarith [(abs_lt.mp hk).1, (abs_lt.mp hk).2]
  have hD0 : D_norm lam 0 v =
      (1 + k * z) / (r * B * Real.sqrt p0 * (1 - z ^ 2) * (1 - k ^ 2)) := by
    unfold D_norm
    simp only [Int.cast_zero]
    rw [hL_neg12, hR_neg12, hU_L, hU_R]
    field_simp [hr.ne', hB.ne', hsqp0.ne', hD0_ne, hDz1, hk1, hk2, h1z2, h1k2]
    ring
  have hDm1 : D_norm lam (-1) v =
      (1 + 3 * z ^ 2 + k * z * (3 + z ^ 2)) /
        (r * B * p0 * Real.sqrt p0 * (1 - z ^ 2) ^ 3 * (1 - k ^ 2)) := by
    unfold D_norm
    simp only [Int.cast_neg, Int.cast_one]
    rw [hL_neg32, hR_neg32, hU_L, hU_R]
    field_simp [hr.ne', hB.ne', hp0.ne', hsqp0.ne', hD0_ne, hDz1, hk1, hk2, h1z2, h1k2]
    ring
  unfold Y_dens Y_alg
  rw [hDm1, hD0]
  field_simp [hr.ne', hB.ne', hp0.ne', hsqp0.ne', h1z2, h1k2, hkz]

lemma analyticAt_r_param {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    AnalyticAt ℝ (r_param lam) v :=
  ((analyticAt_R_turn hv).fun_sub (analyticAt_L_turn hv)).div_const

lemma analyticAt_m_param {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    AnalyticAt ℝ (m_param lam) v :=
  ((analyticAt_R_turn hv).fun_add (analyticAt_L_turn hv)).div_const

lemma analyticAt_B_param {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    AnalyticAt ℝ (B_param lam) v :=
  analyticAt_const.fun_add (analyticAt_const.fun_mul ((analyticAt_m_param hv).fun_sub analyticAt_const))

lemma analyticAt_k_param {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    AnalyticAt ℝ (k_param lam) v :=
  (analyticAt_const.fun_mul (analyticAt_r_param hv)).fun_div (analyticAt_B_param hv) (B_param_pos hv).ne'

lemma analyticAt_z_param {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    AnalyticAt ℝ (z_param lam) v := by
  have hR_sq := (analyticAt_sqrt (zero_lt_one.trans (one_lt_R_turn hv))).comp (analyticAt_R_turn hv)
  have hL_sq := (analyticAt_sqrt (L_turn_pos hv)).comp (analyticAt_L_turn hv)
  have hsum : 0 < Real.sqrt (R_turn lam v) + Real.sqrt (L_turn lam v) :=
    add_pos (Real.sqrt_pos.mpr (zero_lt_one.trans (one_lt_R_turn hv)))
      (Real.sqrt_pos.mpr (L_turn_pos hv))
  exact (hR_sq.fun_sub hL_sq).fun_div (hR_sq.fun_add hL_sq) hsum.ne'

lemma analyticAt_p0_param {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    AnalyticAt ℝ (p0_param lam) v := by
  have hR_sq := (analyticAt_sqrt (zero_lt_one.trans (one_lt_R_turn hv))).comp (analyticAt_R_turn hv)
  have hL_sq := (analyticAt_sqrt (L_turn_pos hv)).comp (analyticAt_L_turn hv)
  exact ((hR_sq.fun_add hL_sq).div_const).fun_pow 2

lemma deriv_r_param_pos {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    0 < deriv (r_param lam) v := by
  have hd : HasDerivAt (r_param lam)
      ((1 / deriv (U0 lam) (R_turn lam v) - 1 / deriv (U0 lam) (L_turn lam v)) / 2) v :=
    ((hasDerivAt_R_turn hv).sub (hasDerivAt_L_turn hv)).div_const 2
  rw [hd.deriv]
  have hR := deriv_U0_R_turn_pos hv
  have hL := deriv_U0_L_turn_neg hv
  have h1 : 0 < 1 / deriv (U0 lam) (R_turn lam v) := div_pos one_pos hR
  have h2 : 0 < -(1 / deriv (U0 lam) (L_turn lam v)) := neg_pos.mpr (div_neg_of_pos_of_neg one_pos hL)
  linarith

lemma dot_r_r_param {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    dot_r lam (r_param lam) v = r_param lam v := by
  unfold dot_r
  rw [div_mul_cancel₀ _ (deriv_r_param_pos hv).ne']

lemma dot_r_m_param {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    dot_r lam (m_param lam) v = -k_param lam v * r_param lam v := by
  have hd_m : deriv (m_param lam) v =
      (1 / deriv (U0 lam) (R_turn lam v) + 1 / deriv (U0 lam) (L_turn lam v)) / 2 :=
    (((hasDerivAt_R_turn hv).add (hasDerivAt_L_turn hv)).div_const 2).deriv
  have hd_r : deriv (r_param lam) v =
      (1 / deriv (U0 lam) (R_turn lam v) - 1 / deriv (U0 lam) (L_turn lam v)) / 2 :=
    (((hasDerivAt_R_turn hv).sub (hasDerivAt_L_turn hv)).div_const 2).deriv
  have hr : r_param lam v ≠ 0 := (r_param_pos hv).ne'
  have hB : B_param lam v ≠ 0 := (B_param_pos hv).ne'
  have hk := abs_k_param_lt_one hv
  have h1k2 : 1 - k_param lam v ^ 2 ≠ 0 := by nlinarith [(abs_lt.mp hk).1, (abs_lt.mp hk).2]
  have hk_eq : lam * r_param lam v = B_param lam v * k_param lam v := by
    unfold k_param; field_simp [hB]
  have hU_L : deriv (U0 lam) (L_turn lam v) =
      -(2 * r_param lam v * B_param lam v * (1 - k_param lam v)) := by
    have := neg_deriv_U0_L_eq hv
    rw [hk_eq] at this
    linarith
  have hU_R : deriv (U0 lam) (R_turn lam v) =
      2 * r_param lam v * B_param lam v * (1 + k_param lam v) := by
    rw [deriv_U0_R_eq hv, hk_eq]; ring
  have hk1 : 1 - k_param lam v ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hk).2.ne'
  have hk2 : 1 + k_param lam v ≠ 0 := by linarith [(abs_lt.mp hk).1]
  unfold dot_r
  rw [hd_m, hd_r, hU_L, hU_R]
  field_simp [hr, hB, hk1, hk2]
  ring

/-- `eq:deralg` for `k`, `z`, `p0`. -/
lemma dot_r_k_param {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    dot_r lam (k_param lam) v = k_param lam v * (1 + 3 * k_param lam v ^ 2) := by
  have hr_d : DifferentiableAt ℝ (r_param lam) v := (analyticAt_r_param hv).differentiableAt
  have hm_d : DifferentiableAt ℝ (m_param lam) v := (analyticAt_m_param hv).differentiableAt
  have hB_d : DifferentiableAt ℝ (B_param lam) v := (analyticAt_B_param hv).differentiableAt
  have hB_pos : 0 < B_param lam v := B_param_pos hv
  have hB_der : deriv (B_param lam) v = 3 * lam * deriv (m_param lam) v := by
    have h : HasDerivAt (B_param lam) (3 * lam * deriv (m_param lam) v) v :=
      (((hm_d.hasDerivAt).sub_const 1).const_mul (3 * lam)).const_add 1
    exact h.deriv
  have hk_der : deriv (k_param lam) v =
      (lam * deriv (r_param lam) v * B_param lam v -
        lam * r_param lam v * deriv (B_param lam) v) / B_param lam v ^ 2 := by
    have h := ((hr_d.hasDerivAt.const_mul lam).div hB_d.hasDerivAt hB_pos.ne').deriv
    exact h
  have hdr_ne : deriv (r_param lam) v ≠ 0 := (deriv_r_param_pos hv).ne'
  have hdot_m : (r_param lam v / deriv (r_param lam) v) * deriv (m_param lam) v =
      -k_param lam v * r_param lam v := dot_r_m_param hv
  have hlam_r : lam * r_param lam v = B_param lam v * k_param lam v := by
    unfold k_param; field_simp [hB_pos.ne']
  unfold dot_r
  rw [hk_der, hB_der]
  have hm_val : deriv (m_param lam) v = -k_param lam v * deriv (r_param lam) v := by
    have h1 : r_param lam v * deriv (m_param lam) v = -k_param lam v * r_param lam v * deriv (r_param lam) v := by
      rw [← hdot_m]; field_simp [hdr_ne]
    exact mul_left_cancel₀ (r_param_pos hv).ne' (by linarith)
  rw [hm_val]
  calc
    r_param lam v / deriv (r_param lam) v *
        ((lam * deriv (r_param lam) v * B_param lam v -
          lam * r_param lam v * (3 * lam * (-k_param lam v * deriv (r_param lam) v))) /
          B_param lam v ^ 2)
      = ((lam * r_param lam v) * B_param lam v +
          3 * (lam * r_param lam v) ^ 2 * k_param lam v) / B_param lam v ^ 2 := by
        field_simp [hdr_ne, hB_pos.ne']; ring
    _ = ((B_param lam v * k_param lam v) * B_param lam v +
          3 * (B_param lam v * k_param lam v) ^ 2 * k_param lam v) / B_param lam v ^ 2 := by
        rw [hlam_r]
    _ = k_param lam v * (1 + 3 * k_param lam v ^ 2) := by
        field_simp [hB_pos.ne']

lemma dot_r_L_turn {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    dot_r lam (L_turn lam) v = -2 * p0_param lam v * z_param lam v * (1 + k_param lam v) := by
  have hm_d : DifferentiableAt ℝ (m_param lam) v := (analyticAt_m_param hv).differentiableAt
  have hr_d : DifferentiableAt ℝ (r_param lam) v := (analyticAt_r_param hv).differentiableAt
  have hL_eq : L_turn lam = fun t ↦ m_param lam t - r_param lam t := funext (L_turn_eq_m_sub_r lam)
  have hd : deriv (L_turn lam) v = deriv (m_param lam) v - deriv (r_param lam) v := by
    rw [hL_eq]
    exact (hm_d.hasDerivAt.sub hr_d.hasDerivAt).deriv
  unfold dot_r
  rw [hd, mul_sub]
  change dot_r lam (m_param lam) v - dot_r lam (r_param lam) v = _
  rw [dot_r_m_param hv, dot_r_r_param hv, r_param_eq_p0_z hv]
  ring

lemma dot_r_R_turn {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    dot_r lam (R_turn lam) v = 2 * p0_param lam v * z_param lam v * (1 - k_param lam v) := by
  have hm_d : DifferentiableAt ℝ (m_param lam) v := (analyticAt_m_param hv).differentiableAt
  have hr_d : DifferentiableAt ℝ (r_param lam) v := (analyticAt_r_param hv).differentiableAt
  have hR_eq : R_turn lam = fun t ↦ m_param lam t + r_param lam t := funext (R_turn_eq_m_add_r lam)
  have hd : deriv (R_turn lam) v = deriv (m_param lam) v + deriv (r_param lam) v := by
    rw [hR_eq]
    exact (hm_d.hasDerivAt.add hr_d.hasDerivAt).deriv
  unfold dot_r
  rw [hd, mul_add]
  change dot_r lam (m_param lam) v + dot_r lam (r_param lam) v = _
  rw [dot_r_m_param hv, dot_r_r_param hv, r_param_eq_p0_z hv]
  ring

lemma dot_r_z_param {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    dot_r lam (z_param lam) v =
      z_param lam v * (1 + z_param lam v ^ 2 + 2 * k_param lam v * z_param lam v) /
        (1 - z_param lam v ^ 2) := by
  have hL_d : DifferentiableAt ℝ (L_turn lam) v := (analyticAt_L_turn hv).differentiableAt
  have hR_d : DifferentiableAt ℝ (R_turn lam) v := (analyticAt_R_turn hv).differentiableAt
  have hL_pos : 0 < L_turn lam v := L_turn_pos hv
  have hR_pos : 0 < R_turn lam v := zero_lt_one.trans (one_lt_R_turn hv)
  have hsL_d : HasDerivAt (fun t ↦ Real.sqrt (L_turn lam t))
      (deriv (L_turn lam) v / (2 * Real.sqrt (L_turn lam v))) v :=
    hL_d.hasDerivAt.sqrt hL_pos.ne'
  have hsR_d : HasDerivAt (fun t ↦ Real.sqrt (R_turn lam t))
      (deriv (R_turn lam) v / (2 * Real.sqrt (R_turn lam v))) v :=
    hR_d.hasDerivAt.sqrt hR_pos.ne'
  have hsum_pos : 0 < Real.sqrt (R_turn lam v) + Real.sqrt (L_turn lam v) :=
    add_pos (Real.sqrt_pos.mpr hR_pos) (Real.sqrt_pos.mpr hL_pos)
  have hz_eq : z_param lam = fun t ↦
      (Real.sqrt (R_turn lam t) - Real.sqrt (L_turn lam t)) /
        (Real.sqrt (R_turn lam t) + Real.sqrt (L_turn lam t)) := rfl
  have hz_d : deriv (z_param lam) v =
      ((deriv (R_turn lam) v / (2 * Real.sqrt (R_turn lam v)) -
          deriv (L_turn lam) v / (2 * Real.sqrt (L_turn lam v))) *
          (Real.sqrt (R_turn lam v) + Real.sqrt (L_turn lam v)) -
        (Real.sqrt (R_turn lam v) - Real.sqrt (L_turn lam v)) *
          (deriv (R_turn lam) v / (2 * Real.sqrt (R_turn lam v)) +
          deriv (L_turn lam) v / (2 * Real.sqrt (L_turn lam v)))) /
        (Real.sqrt (R_turn lam v) + Real.sqrt (L_turn lam v)) ^ 2 := by
    rw [hz_eq]
    exact ((hsR_d.sub hsL_d).div (hsR_d.add hsL_d) hsum_pos.ne').deriv
  have hz_mem := z_param_mem_Ioo hv
  have h1z : 1 - z_param lam v ≠ 0 := sub_ne_zero.mpr hz_mem.2.ne'
  have h1z' : 1 + z_param lam v ≠ 0 := by linarith [hz_mem.1]
  have hdotL : r_param lam v / deriv (r_param lam) v * deriv (L_turn lam) v =
      -2 * p0_param lam v * z_param lam v * (1 + k_param lam v) :=
    dot_r_L_turn hv
  have hdotR : r_param lam v / deriv (r_param lam) v * deriv (R_turn lam) v =
      2 * p0_param lam v * z_param lam v * (1 - k_param lam v) :=
    dot_r_R_turn hv
  have hL_deriv : deriv (L_turn lam) v =
      (-2 * p0_param lam v * z_param lam v * (1 + k_param lam v)) *
        (deriv (r_param lam) v / r_param lam v) := by
    rw [← hdotL]; field_simp [(r_param_pos hv).ne', (deriv_r_param_pos hv).ne']
  have hR_deriv : deriv (R_turn lam) v =
      (2 * p0_param lam v * z_param lam v * (1 - k_param lam v)) *
        (deriv (r_param lam) v / r_param lam v) := by
    rw [← hdotR]; field_simp [(r_param_pos hv).ne', (deriv_r_param_pos hv).ne']
  unfold dot_r
  rw [hz_d, sqrt_L_turn_eq hv, sqrt_R_turn_eq hv, hL_deriv, hR_deriv]
  have h1z2 : 1 - z_param lam v ^ 2 ≠ 0 := by nlinarith [hz_mem.1, hz_mem.2]
  have hsqp0' : Real.sqrt (p0_param lam v) ≠ 0 := (Real.sqrt_pos.mpr (p0_param_pos hv)).ne'
  field_simp [(r_param_pos hv).ne', (deriv_r_param_pos hv).ne', hsqp0', h1z, h1z', h1z2]
  rw [Real.sq_sqrt (p0_param_pos hv).le]
  ring

lemma dot_r_p0_param {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    dot_r lam (p0_param lam) v =
      -2 * p0_param lam v * z_param lam v * (z_param lam v + k_param lam v) /
        (1 - z_param lam v ^ 2) := by
  have hL_d : DifferentiableAt ℝ (L_turn lam) v := (analyticAt_L_turn hv).differentiableAt
  have hR_d : DifferentiableAt ℝ (R_turn lam) v := (analyticAt_R_turn hv).differentiableAt
  have hL_pos : 0 < L_turn lam v := L_turn_pos hv
  have hR_pos : 0 < R_turn lam v := zero_lt_one.trans (one_lt_R_turn hv)
  have hsL_d : HasDerivAt (fun t ↦ Real.sqrt (L_turn lam t))
      (deriv (L_turn lam) v / (2 * Real.sqrt (L_turn lam v))) v :=
    hL_d.hasDerivAt.sqrt hL_pos.ne'
  have hsR_d : HasDerivAt (fun t ↦ Real.sqrt (R_turn lam t))
      (deriv (R_turn lam) v / (2 * Real.sqrt (R_turn lam v))) v :=
    hR_d.hasDerivAt.sqrt hR_pos.ne'
  have hp0_eq : p0_param lam = fun t ↦ ((Real.sqrt (R_turn lam t) + Real.sqrt (L_turn lam t)) / 2) ^ 2 := rfl
  have hp0_d : deriv (p0_param lam) v =
      2 * ((Real.sqrt (R_turn lam v) + Real.sqrt (L_turn lam v)) / 2) ^ 1 *
        ((deriv (R_turn lam) v / (2 * Real.sqrt (R_turn lam v)) +
          deriv (L_turn lam) v / (2 * Real.sqrt (L_turn lam v))) / 2) := by
    rw [hp0_eq]
    exact (((hsR_d.add hsL_d).div_const 2).pow 2).deriv
  have hz_mem := z_param_mem_Ioo hv
  have h1z : 1 - z_param lam v ≠ 0 := sub_ne_zero.mpr hz_mem.2.ne'
  have h1z' : 1 + z_param lam v ≠ 0 := by linarith [hz_mem.1]
  have h1z2 : 1 - z_param lam v ^ 2 ≠ 0 := by nlinarith [hz_mem.1, hz_mem.2]
  have hdotL : r_param lam v / deriv (r_param lam) v * deriv (L_turn lam) v =
      -2 * p0_param lam v * z_param lam v * (1 + k_param lam v) :=
    dot_r_L_turn hv
  have hdotR : r_param lam v / deriv (r_param lam) v * deriv (R_turn lam) v =
      2 * p0_param lam v * z_param lam v * (1 - k_param lam v) :=
    dot_r_R_turn hv
  have hL_deriv : deriv (L_turn lam) v =
      (-2 * p0_param lam v * z_param lam v * (1 + k_param lam v)) *
        (deriv (r_param lam) v / r_param lam v) := by
    rw [← hdotL]; field_simp [(r_param_pos hv).ne', (deriv_r_param_pos hv).ne']
  have hR_deriv : deriv (R_turn lam) v =
      (2 * p0_param lam v * z_param lam v * (1 - k_param lam v)) *
        (deriv (r_param lam) v / r_param lam v) := by
    rw [← hdotR]; field_simp [(r_param_pos hv).ne', (deriv_r_param_pos hv).ne']
  unfold dot_r
  rw [hp0_d, sqrt_L_turn_eq hv, sqrt_R_turn_eq hv, hL_deriv, hR_deriv]
  have hsqp0' : Real.sqrt (p0_param lam v) ≠ 0 := (Real.sqrt_pos.mpr (p0_param_pos hv)).ne'
  field_simp [(r_param_pos hv).ne', (deriv_r_param_pos hv).ne', hsqp0', h1z, h1z', h1z2]
  ring

/-- Polynomial `P(z, k)` in `eq:factor`. -/
def P_poly (z k : ℝ) : ℝ :=
  5 + 7 * z ^ 2 + (14 * z + 10 * z ^ 3) * k + (6 + 12 * z ^ 2 - 18 * z ^ 4) * k ^ 2 +
    (18 * z - 10 * z ^ 3 - 32 * z ^ 5) * k ^ 3 + (-3 + 21 * z ^ 2 - 22 * z ^ 4 - 8 * z ^ 6) * k ^ 4

/-- `7×5` nonnegative matrix polynomial `(1 + a)^6 (1 + b)^4 P_poly(a/(1+a), (b-1)/(b+1))`. -/
def P_mat_poly (a b : ℝ) : ℝ :=
  (8 + 32 * b + 32 * b ^ 3 + 8 * b ^ 4) +
  (16 + 200 * b + 184 * b ^ 3 + 80 * b ^ 4) * a +
  (464 * b + 144 * b ^ 2 + 384 * b ^ 3 + 320 * b ^ 4) * a ^ 2 +
  (456 * b + 576 * b ^ 2 + 376 * b ^ 3 + 640 * b ^ 4) * a ^ 3 +
  (192 * b + 768 * b ^ 2 + 272 * b ^ 3 + 640 * b ^ 4) * a ^ 4 +
  (384 * b ^ 2 + 288 * b ^ 3 + 256 * b ^ 4) * a ^ 5 +
  (192 * b ^ 3) * a ^ 6

lemma P_poly_pos {z k : ℝ} (hz : z ∈ Ioo 0 1) (hk : |k| < 1) : 0 < P_poly z k := by
  let a : ℝ := z / (1 - z)
  let b : ℝ := (1 + k) / (1 - k)
  have h1z : 0 < 1 - z := sub_pos.mpr hz.2
  have h1k : 0 < 1 - k := sub_pos.mpr (abs_lt.mp hk).2
  have h1pk : 0 < 1 + k := by linarith [(abs_lt.mp hk).1]
  have ha_pos : 0 < a := div_pos hz.1 h1z
  have hb_pos : 0 < b := div_pos h1pk h1k
  have hz_eq : z = a / (1 + a) := by dsimp [a]; field_simp [h1z.ne']; ring
  have hk_eq : k = (b - 1) / (b + 1) := by dsimp [b]; field_simp [h1k.ne']; ring
  have hmat_pos : 0 < P_mat_poly a b := by
    unfold P_mat_poly
    positivity
  have h1a : 1 + a ≠ 0 := by positivity
  have hb1 : b + 1 ≠ 0 := by positivity
  have hid : (1 + a) ^ 6 * (b + 1) ^ 4 * P_poly z k = P_mat_poly a b := by
    rw [hz_eq, hk_eq]
    unfold P_poly P_mat_poly
    field_simp [h1a, hb1]
    ring
  have hfac : 0 < (1 + a) ^ 6 * (b + 1) ^ 4 := by positivity
  nlinarith

/-- Explicit algebraic form of `dot_r X` (`eq:dotX`). -/
def X1_alg (p0 z k : ℝ) : ℝ :=
  -2 * p0 * z * N_alg z k * (1 + k ^ 2 - 2 * k ^ 2 * z ^ 2) / ((1 - z ^ 2) * (1 + k * z) ^ 2)

/-- Numerator factor of `dot_r Y`. -/
def Y1_num (z k : ℝ) : ℝ :=
  (-6 * z - 10 * z ^ 3) +
  (-3 - 24 * z ^ 2 - 21 * z ^ 4) * k +
  (-6 * z - 30 * z ^ 3 - 12 * z ^ 5) * k ^ 2 +
  (-3 + 6 * z ^ 2 - 21 * z ^ 4 + 2 * z ^ 6) * k ^ 3

/-- Explicit algebraic form of `dot_r Y`. -/
def Y1_alg (p0 z k : ℝ) : ℝ :=
  -2 * z * Y1_num z k / (p0 * (1 - z ^ 2) ^ 4 * (1 + k * z) ^ 2)

/-- Chain-rule helper for `dot_r`: if `f = g(p0, z, k)` with `HasDerivAt` wrt `(p0, z, k)`. -/
private lemma dot_r_comp3 {lam v : ℝ} (_hv : v ∈ Ioo 0 (h_bnd lam))
    {f : ℝ → ℝ} {fp fz fk : ℝ}
    (hf : HasDerivAt f
      (fp * deriv (p0_param lam) v + fz * deriv (z_param lam) v + fk * deriv (k_param lam) v) v) :
    dot_r lam f v =
      fp * dot_r lam (p0_param lam) v + fz * dot_r lam (z_param lam) v +
        fk * dot_r lam (k_param lam) v := by
  unfold dot_r
  rw [hf.deriv]
  ring

private lemma hasDerivAt_X_alg {p0 z k : ℝ → ℝ} {p0' z' k' t : ℝ}
    (hp0 : HasDerivAt p0 p0' t) (hz : HasDerivAt z z' t) (hk : HasDerivAt k k' t)
    (hkz : 1 + k t * z t ≠ 0) :
    HasDerivAt (fun s ↦ X_alg (p0 s) (z s) (k s))
      (((1 - z t ^ 2) * (1 - k t * z t) / (1 + k t * z t)) * p0' +
        (-2 * p0 t * (z t * (1 - k t ^ 2 * z t ^ 2) + k t * (1 - z t ^ 2)) / (1 + k t * z t) ^ 2) * z' +
        (-2 * p0 t * z t * (1 - z t ^ 2) / (1 + k t * z t) ^ 2) * k') t := by
  have h1z2 : HasDerivAt (fun s ↦ 1 - z s ^ 2) (-2 * z t * z') t := by
    simpa [mul_comm, mul_assoc] using (hasDerivAt_const t 1).fun_sub (hz.fun_pow 2)
  have h1mkz : HasDerivAt (fun s ↦ 1 - k s * z s) (-(k' * z t + k t * z')) t := by
    simpa using (hasDerivAt_const t 1).fun_sub (hk.fun_mul hz)
  have h1pkz : HasDerivAt (fun s ↦ 1 + k s * z s) (k' * z t + k t * z') t := by
    simpa using (hasDerivAt_const t 1).fun_add (hk.fun_mul hz)
  have hnum := (hp0.fun_mul h1z2).fun_mul h1mkz
  have hq := hnum.fun_div h1pkz hkz
  refine hq.congr_deriv ?_
  field_simp [hkz]
  ring

private lemma hasDerivAt_Y_alg {p0 z k : ℝ → ℝ} {p0' z' k' t : ℝ}
    (hp0 : HasDerivAt p0 p0' t) (hz : HasDerivAt z z' t) (hk : HasDerivAt k k' t)
    (hp0_ne : p0 t ≠ 0) (hz2_ne : 1 - z t ^ 2 ≠ 0) (hkz : 1 + k t * z t ≠ 0) :
    HasDerivAt (fun s ↦ Y_alg (p0 s) (z s) (k s))
      ((-(1 + 3 * z t ^ 2 + k t * z t * (3 + z t ^ 2)) /
          (p0 t ^ 2 * (1 - z t ^ 2) ^ 2 * (1 + k t * z t))) * p0' +
        (2 * (k t ^ 2 * z t ^ 5 + 7 * k t ^ 2 * z t ^ 3 + 5 * k t * z t ^ 4 +
            10 * k t * z t ^ 2 + k t + 3 * z t ^ 3 + 5 * z t) /
          (p0 t * (1 - z t ^ 2) ^ 3 * (1 + k t * z t) ^ 2)) * z' +
        (2 * z t / (p0 t * (1 - z t ^ 2) * (1 + k t * z t) ^ 2)) * k') t := by
  have hz2 : HasDerivAt (fun s ↦ z s ^ 2) (2 * z t * z') t := by
    simpa using hz.fun_pow 2
  have hnum : HasDerivAt (fun s ↦ 1 + 3 * z s ^ 2 + k s * z s * (3 + z s ^ 2))
      (3 * (2 * z t * z') + ((k' * z t + k t * z') * (3 + z t ^ 2) +
        k t * z t * (2 * z t * z'))) t := by
    have h1 := (hasDerivAt_const t 1).fun_add (hz2.const_mul 3)
    have h2 := (hk.fun_mul hz).fun_mul ((hasDerivAt_const t 3).fun_add hz2)
    simpa using h1.fun_add h2
  have h1z2 : HasDerivAt (fun s ↦ (1 - z s ^ 2) ^ 2) (2 * (1 - z t ^ 2) * (-2 * z t * z')) t := by
    have h := (hasDerivAt_const t 1).fun_sub hz2
    simpa [pow_one] using h.fun_pow 2
  have h1pkz : HasDerivAt (fun s ↦ 1 + k s * z s) (k' * z t + k t * z') t := by
    simpa using (hasDerivAt_const t 1).fun_add (hk.fun_mul hz)
  have hden := (hp0.fun_mul h1z2).fun_mul h1pkz
  have hden_ne : p0 t * (1 - z t ^ 2) ^ 2 * (1 + k t * z t) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero hp0_ne (pow_ne_zero 2 hz2_ne)) hkz
  have hq := hnum.fun_div hden hden_ne
  refine hq.congr_deriv ?_
  field_simp [hp0_ne, hz2_ne, hkz]
  ring

lemma dot_r_X_dens {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    dot_r lam (X_dens lam) v = X1_alg (p0_param lam v) (z_param lam v) (k_param lam v) := by
  have hev : (fun t ↦ X_alg (p0_param lam t) (z_param lam t) (k_param lam t)) =ᶠ[𝓝 v] X_dens lam := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with t ht
    exact (X_dens_eq_alg ht).symm
  have hp0_d := (analyticAt_p0_param hv).differentiableAt.hasDerivAt
  have hz_d := (analyticAt_z_param hv).differentiableAt.hasDerivAt
  have hk_d := (analyticAt_k_param hv).differentiableAt.hasDerivAt
  have hz_mem := z_param_mem_Ioo hv
  have hk_lt := abs_k_param_lt_one hv
  have hkz : 1 + k_param lam v * z_param lam v ≠ 0 := (one_add_k_mul_z_pos hz_mem hk_lt).ne'
  have hX_d := (hasDerivAt_X_alg hp0_d hz_d hk_d hkz).congr_of_eventuallyEq hev.symm
  rw [dot_r_comp3 hv hX_d, dot_r_p0_param hv, dot_r_z_param hv, dot_r_k_param hv]
  have h1z2 : 1 - z_param lam v ^ 2 ≠ 0 := by nlinarith [hz_mem.1, hz_mem.2]
  unfold X1_alg N_alg
  field_simp [hkz, h1z2]
  ring

lemma dot_r_Y_dens {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    dot_r lam (Y_dens lam) v = Y1_alg (p0_param lam v) (z_param lam v) (k_param lam v) := by
  have hev : (fun t ↦ Y_alg (p0_param lam t) (z_param lam t) (k_param lam t)) =ᶠ[𝓝 v] Y_dens lam := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with t ht
    exact (Y_dens_eq_alg ht).symm
  have hp0_d := (analyticAt_p0_param hv).differentiableAt.hasDerivAt
  have hz_d := (analyticAt_z_param hv).differentiableAt.hasDerivAt
  have hk_d := (analyticAt_k_param hv).differentiableAt.hasDerivAt
  have hz_mem := z_param_mem_Ioo hv
  have hk_lt := abs_k_param_lt_one hv
  have hp0_ne : p0_param lam v ≠ 0 := (p0_param_pos hv).ne'
  have h1z2 : 1 - z_param lam v ^ 2 ≠ 0 := by nlinarith [hz_mem.1, hz_mem.2]
  have hkz : 1 + k_param lam v * z_param lam v ≠ 0 := (one_add_k_mul_z_pos hz_mem hk_lt).ne'
  have hY_d := (hasDerivAt_Y_alg hp0_d hz_d hk_d hp0_ne h1z2 hkz).congr_of_eventuallyEq hev.symm
  rw [dot_r_comp3 hv hY_d, dot_r_p0_param hv, dot_r_z_param hv, dot_r_k_param hv]
  unfold Y1_alg Y1_num
  field_simp [hp0_ne, h1z2, hkz]
  ring

private lemma hasDerivAt_X1_alg {p0 z k : ℝ → ℝ} {p0' z' k' t : ℝ}
    (hp0 : HasDerivAt p0 p0' t) (hz : HasDerivAt z z' t) (hk : HasDerivAt k k' t)
    (hz2_ne : 1 - z t ^ 2 ≠ 0) (hkz : 1 + k t * z t ≠ 0) :
    HasDerivAt (fun s ↦ X1_alg (p0 s) (z s) (k s))
      (let p0v := p0 t; let zv := z t; let kv := k t
       let Nv := 3 * kv + 2 * zv - kv * zv ^ 2
       let Fv := 1 + kv ^ 2 - 2 * kv ^ 2 * zv ^ 2
       let den := (1 - zv ^ 2) * (1 + kv * zv) ^ 2
       let dNum_z := -2 * p0v * ((Nv + zv * (2 - 2 * kv * zv)) * Fv + Nv * zv * (-4 * kv ^ 2 * zv))
       let dNum_k := -2 * p0v * zv * ((3 - zv ^ 2) * Fv + Nv * (2 * kv - 4 * kv * zv ^ 2))
       let dDen_z := -2 * zv * (1 + kv * zv) ^ 2 + (1 - zv ^ 2) * (2 * (1 + kv * zv) * kv)
       let dDen_k := (1 - zv ^ 2) * (2 * (1 + kv * zv) * zv)
       let num := -2 * p0v * zv * Nv * Fv
       ((-2 * zv * Nv * Fv / den) * p0') +
         (((dNum_z * den - num * dDen_z) / den ^ 2) * z') +
         (((dNum_k * den - num * dDen_k) / den ^ 2) * k')) t := by
  have hz2 : HasDerivAt (fun s ↦ z s ^ 2) (2 * z t * z') t := by simpa using hz.fun_pow 2
  have hk2 : HasDerivAt (fun s ↦ k s ^ 2) (2 * k t * k') t := by simpa using hk.fun_pow 2
  have hN : HasDerivAt (fun s ↦ N_alg (z s) (k s))
      (3 * k' + 2 * z' - (k' * z t ^ 2 + k t * (2 * z t * z'))) t := by
    simpa [N_alg] using ((hk.const_mul 3).fun_add (hz.const_mul 2)).fun_sub (hk.fun_mul hz2)
  have hF : HasDerivAt (fun s ↦ 1 + k s ^ 2 - 2 * k s ^ 2 * z s ^ 2)
      (2 * k t * k' - 2 * (2 * k t * k' * z t ^ 2 + k t ^ 2 * (2 * z t * z'))) t := by
    have h1 := (hasDerivAt_const t 1).fun_add hk2
    have h2 := (hk2.const_mul 2).fun_mul hz2
    refine (h1.fun_sub h2).congr_deriv ?_
    ring
  have hNum : HasDerivAt (fun s ↦ -2 * p0 s * z s * N_alg (z s) (k s) *
      (1 + k s ^ 2 - 2 * k s ^ 2 * z s ^ 2))
      (((-2 * p0' * z t - 2 * p0 t * z') * N_alg (z t) (k t) +
          (-2 * p0 t * z t) * (3 * k' + 2 * z' - (k' * z t ^ 2 + k t * (2 * z t * z')))) *
          (1 + k t ^ 2 - 2 * k t ^ 2 * z t ^ 2) +
        (-2 * p0 t * z t * N_alg (z t) (k t)) *
          (2 * k t * k' - 2 * (2 * k t * k' * z t ^ 2 + k t ^ 2 * (2 * z t * z')))) t := by
    simpa [mul_assoc, sub_eq_add_neg] using
      ((((hp0.const_mul (-2)).fun_mul hz).fun_mul hN).fun_mul hF)
  have h1z2 : HasDerivAt (fun s ↦ 1 - z s ^ 2) (-(2 * z t * z')) t := by
    simpa using (hasDerivAt_const t 1).fun_sub hz2
  have h1kz2 : HasDerivAt (fun s ↦ (1 + k s * z s) ^ 2)
      (2 * (1 + k t * z t) * (k' * z t + k t * z')) t := by
    have h := (hasDerivAt_const t 1).fun_add (hk.fun_mul hz)
    simpa [pow_one] using h.fun_pow 2
  have hDen := h1z2.fun_mul h1kz2
  have hden_ne : (1 - z t ^ 2) * (1 + k t * z t) ^ 2 ≠ 0 := mul_ne_zero hz2_ne (pow_ne_zero 2 hkz)
  have hq := hNum.fun_div hDen hden_ne
  change HasDerivAt (fun s ↦ X1_alg (p0 s) (z s) (k s)) _ t
  refine hq.congr_deriv ?_
  dsimp only [N_alg]
  field_simp [hz2_ne, hkz]
  ring

private lemma hasDerivAt_Y1_alg {p0 z k : ℝ → ℝ} {p0' z' k' t : ℝ}
    (hp0 : HasDerivAt p0 p0' t) (hz : HasDerivAt z z' t) (hk : HasDerivAt k k' t)
    (hp0_ne : p0 t ≠ 0) (hz2_ne : 1 - z t ^ 2 ≠ 0) (hkz : 1 + k t * z t ≠ 0) :
    HasDerivAt (fun s ↦ Y1_alg (p0 s) (z s) (k s))
      (let p0v := p0 t; let zv := z t; let kv := k t
       let Q0 := -6 * zv - 10 * zv ^ 3
       let Q1 := -3 - 24 * zv ^ 2 - 21 * zv ^ 4
       let Q2 := -6 * zv - 30 * zv ^ 3 - 12 * zv ^ 5
       let Q3 := -3 + 6 * zv ^ 2 - 21 * zv ^ 4 + 2 * zv ^ 6
       let Yn := Q0 + Q1 * kv + Q2 * kv ^ 2 + Q3 * kv ^ 3
       let dQ0 := -6 - 30 * zv ^ 2
       let dQ1 := -48 * zv - 84 * zv ^ 3
       let dQ2 := -6 - 90 * zv ^ 2 - 60 * zv ^ 4
       let dQ3 := 12 * zv - 84 * zv ^ 3 + 12 * zv ^ 5
       let dYn_z := dQ0 + dQ1 * kv + dQ2 * kv ^ 2 + dQ3 * kv ^ 3
       let dYn_k := Q1 + 2 * Q2 * kv + 3 * Q3 * kv ^ 2
       let den := p0v * (1 - zv ^ 2) ^ 4 * (1 + kv * zv) ^ 2
       let num := -2 * zv * Yn
       let dNum_z := -2 * (Yn + zv * dYn_z)
       let dNum_k := -2 * zv * dYn_k
       let dDen_z := p0v * (4 * (1 - zv ^ 2) ^ 3 * (-2 * zv) * (1 + kv * zv) ^ 2 +
         (1 - zv ^ 2) ^ 4 * (2 * (1 + kv * zv) * kv))
       let dDen_k := p0v * (1 - zv ^ 2) ^ 4 * (2 * (1 + kv * zv) * zv)
       (2 * zv * Yn / (p0v * den)) * p0' +
         ((dNum_z * den - num * dDen_z) / den ^ 2) * z' +
         ((dNum_k * den - num * dDen_k) / den ^ 2) * k') t := by
  have hz2 : HasDerivAt (fun s ↦ z s ^ 2) (2 * z t * z') t := by simpa using hz.fun_pow 2
  have hz3 : HasDerivAt (fun s ↦ z s ^ 3) (3 * z t ^ 2 * z') t := by simpa using hz.fun_pow 3
  have hz4 : HasDerivAt (fun s ↦ z s ^ 4) (4 * z t ^ 3 * z') t := by simpa using hz.fun_pow 4
  have hz5 : HasDerivAt (fun s ↦ z s ^ 5) (5 * z t ^ 4 * z') t := by simpa using hz.fun_pow 5
  have hz6 : HasDerivAt (fun s ↦ z s ^ 6) (6 * z t ^ 5 * z') t := by simpa using hz.fun_pow 6
  have hk2 : HasDerivAt (fun s ↦ k s ^ 2) (2 * k t * k') t := by simpa using hk.fun_pow 2
  have hk3 : HasDerivAt (fun s ↦ k s ^ 3) (3 * k t ^ 2 * k') t := by simpa using hk.fun_pow 3
  have hQ0 : HasDerivAt (fun s ↦ -6 * z s - 10 * z s ^ 3) (-6 * z' - 10 * (3 * z t ^ 2 * z')) t :=
    (hz.const_mul (-6)).fun_sub (hz3.const_mul 10)
  have hQ1 : HasDerivAt (fun s ↦ -3 - 24 * z s ^ 2 - 21 * z s ^ 4)
      (-24 * (2 * z t * z') - 21 * (4 * z t ^ 3 * z')) t := by
    simpa using ((hasDerivAt_const t (-3 : ℝ)).fun_sub (hz2.const_mul 24)).fun_sub (hz4.const_mul 21)
  have hQ2 : HasDerivAt (fun s ↦ -6 * z s - 30 * z s ^ 3 - 12 * z s ^ 5)
      (-6 * z' - 30 * (3 * z t ^ 2 * z') - 12 * (5 * z t ^ 4 * z')) t :=
    ((hz.const_mul (-6)).fun_sub (hz3.const_mul 30)).fun_sub (hz5.const_mul 12)
  have hQ3 : HasDerivAt (fun s ↦ -3 + 6 * z s ^ 2 - 21 * z s ^ 4 + 2 * z s ^ 6)
      (6 * (2 * z t * z') - 21 * (4 * z t ^ 3 * z') + 2 * (6 * z t ^ 5 * z')) t := by
    simpa using (((hasDerivAt_const t (-3 : ℝ)).fun_add (hz2.const_mul 6)).fun_sub
      (hz4.const_mul 21)).fun_add (hz6.const_mul 2)
  have hYn : HasDerivAt (fun s ↦ Y1_num (z s) (k s)) _ t :=
    ((hQ0.fun_add (hQ1.fun_mul hk)).fun_add (hQ2.fun_mul hk2)).fun_add (hQ3.fun_mul hk3)
  have hNum := (hz.const_mul (-2)).fun_mul hYn
  have h1z2_4 : HasDerivAt (fun s ↦ (1 - z s ^ 2) ^ 4) (4 * (1 - z t ^ 2) ^ 3 * (-2 * z t * z')) t := by
    have h := (hasDerivAt_const t 1).fun_sub hz2
    simpa [neg_mul] using h.fun_pow 4
  have h1kz2 : HasDerivAt (fun s ↦ (1 + k s * z s) ^ 2)
      (2 * (1 + k t * z t) * (k' * z t + k t * z')) t := by
    have h := (hasDerivAt_const t 1).fun_add (hk.fun_mul hz)
    simpa [pow_one] using h.fun_pow 2
  have hDen := (hp0.fun_mul h1z2_4).fun_mul h1kz2
  have hden_ne : p0 t * (1 - z t ^ 2) ^ 4 * (1 + k t * z t) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp0_ne (pow_ne_zero 4 hz2_ne)) (pow_ne_zero 2 hkz)
  have hq := hNum.fun_div hDen hden_ne
  change HasDerivAt (fun s ↦ Y1_alg (p0 s) (z s) (k s)) _ t
  refine hq.congr_deriv ?_
  dsimp only [Y1_num]
  field_simp [hp0_ne, hz2_ne, hkz]
  ring

/-- `eq:factor`: `dot_r X * dot_r(dot_r Y) - dot_r Y * dot_r(dot_r X) = -32 z^4 N^2 P(z, k) / ((1 - z^2)^7 (1 + k z)^3)`. -/
lemma dot_r_det_eq_factor {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    dot_r lam (X_dens lam) v * dot_r lam (dot_r lam (Y_dens lam)) v -
      dot_r lam (Y_dens lam) v * dot_r lam (dot_r lam (X_dens lam)) v =
      -32 * z_param lam v ^ 4 * N_alg (z_param lam v) (k_param lam v) ^ 2 *
        P_poly (z_param lam v) (k_param lam v) /
        ((1 - z_param lam v ^ 2) ^ 7 * (1 + k_param lam v * z_param lam v) ^ 3) := by
  have hevX : (fun t ↦ X1_alg (p0_param lam t) (z_param lam t) (k_param lam t)) =ᶠ[𝓝 v]
      dot_r lam (X_dens lam) := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with t ht
    exact (dot_r_X_dens ht).symm
  have hevY : (fun t ↦ Y1_alg (p0_param lam t) (z_param lam t) (k_param lam t)) =ᶠ[𝓝 v]
      dot_r lam (Y_dens lam) := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with t ht
    exact (dot_r_Y_dens ht).symm
  have hp0_d := (analyticAt_p0_param hv).differentiableAt.hasDerivAt
  have hz_d := (analyticAt_z_param hv).differentiableAt.hasDerivAt
  have hk_d := (analyticAt_k_param hv).differentiableAt.hasDerivAt
  have hz_mem := z_param_mem_Ioo hv
  have hk_lt := abs_k_param_lt_one hv
  have hp0_ne : p0_param lam v ≠ 0 := (p0_param_pos hv).ne'
  have h1z2 : 1 - z_param lam v ^ 2 ≠ 0 := by nlinarith [hz_mem.1, hz_mem.2]
  have hkz : 1 + k_param lam v * z_param lam v ≠ 0 := (one_add_k_mul_z_pos hz_mem hk_lt).ne'
  have hX2_d := (hasDerivAt_X1_alg hp0_d hz_d hk_d h1z2 hkz).congr_of_eventuallyEq hevX.symm
  have hY2_d := (hasDerivAt_Y1_alg hp0_d hz_d hk_d hp0_ne h1z2 hkz).congr_of_eventuallyEq hevY.symm
  have hkz' : 1 + z_param lam v * k_param lam v ≠ 0 := by rw [mul_comm]; exact hkz
  rw [dot_r_X_dens hv, dot_r_Y_dens hv, dot_r_comp3 hv hX2_d, dot_r_comp3 hv hY2_d,
    dot_r_p0_param hv, dot_r_z_param hv, dot_r_k_param hv]
  dsimp only [X1_alg, Y1_alg, Y1_num, N_alg, P_poly]
  field_simp [hp0_ne, h1z2, hkz, hkz']
  ring

/-- Relation between ordinary second-order curvature determinant and `dot_r` determinant. -/
private lemma dot_r_det_eq_mul_det {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam))
    {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f v) (hg : ContDiffAt ℝ 2 g v) :
    dot_r lam f v * dot_r lam (dot_r lam g) v - dot_r lam g v * dot_r lam (dot_r lam f) v =
      (r_param lam v / deriv (r_param lam) v) ^ 3 *
        (deriv f v * iteratedDeriv 2 g v - deriv g v * iteratedDeriv 2 f v) := by
  let c := fun t ↦ r_param lam t / deriv (r_param lam) t
  have hc_ana : AnalyticAt ℝ c v :=
    (analyticAt_r_param hv).div (analyticAt_r_param hv).deriv (deriv_r_param_pos hv).ne'
  have hc_d : DifferentiableAt ℝ c v := hc_ana.differentiableAt
  have h_dd (u : ℝ → ℝ) (hu : ContDiffAt ℝ 2 u v) :
      dot_r lam (dot_r lam u) v =
        c v * (deriv c v * deriv u v + c v * iteratedDeriv 2 u v) := by
    have hu_d1 : DifferentiableAt ℝ u v := hu.differentiableAt (by norm_num)
    have hu_d2 : DifferentiableAt ℝ (deriv u) v :=
      (hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hmul_d : HasDerivAt (fun t ↦ c t * deriv u t)
        (deriv c v * deriv u v + c v * deriv (deriv u) v) v :=
      hc_d.hasDerivAt.mul hu_d2.hasDerivAt
    have hid2 : deriv (deriv u) v = iteratedDeriv 2 u v := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hid2] at hmul_d
    change c v * deriv (fun t ↦ c t * deriv u t) v = _
    rw [hmul_d.deriv]
  rw [h_dd f hf, h_dd g hg]
  change (c v * deriv f v) * _ - (c v * deriv g v) * _ = _
  ring

/-- `eq:turning-sign` for `X_dens` on `(0, h_bnd lam)`. -/
lemma deriv_X_dens_pos {lam v : ℝ} (hlam : lam < -1 / 3) (hv : v ∈ Ioo 0 (h_bnd lam)) :
    0 < deriv (X_dens lam) v := by
  have hdot := dot_r_X_dens hv
  have hz := z_param_mem_Ioo hv
  have hk := abs_k_param_lt_one hv
  have hp0 := p0_param_pos hv
  have hN : N_alg (z_param lam v) (k_param lam v) < 0 := (N_alg_neg_iff hv).mpr (by linarith)
  have hF : 0 < 1 + k_param lam v ^ 2 - 2 * k_param lam v ^ 2 * z_param lam v ^ 2 := by
    have hk2 : k_param lam v ^ 2 < 1 := by nlinarith [(abs_lt.mp hk).1, (abs_lt.mp hk).2]
    have hz2 : z_param lam v ^ 2 < 1 := by nlinarith [hz.1, hz.2]
    have hkz2 : k_param lam v ^ 2 * z_param lam v ^ 2 ≤ k_param lam v ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) hz2.le
    linarith
  have hden : 0 < (1 - z_param lam v ^ 2) * (1 + k_param lam v * z_param lam v) ^ 2 :=
    mul_pos (by nlinarith [hz.1, hz.2]) (sq_pos_of_pos (one_add_k_mul_z_pos hz hk))
  have hX1_pos : 0 < X1_alg (p0_param lam v) (z_param lam v) (k_param lam v) := by
    unfold X1_alg
    exact div_pos (mul_pos (mul_pos_of_neg_of_neg (by nlinarith [hz.1]) hN) hF) hden
  rw [← hdot] at hX1_pos
  have hc : 0 < r_param lam v / deriv (r_param lam) v :=
    div_pos (r_param_pos hv) (deriv_r_param_pos hv)
  unfold dot_r at hX1_pos
  by_contra! hle
  have := mul_nonpos_of_nonneg_of_nonpos hc.le hle
  linarith

lemma deriv_X_dens_neg {lam v : ℝ} (hlam : -1 / 3 < lam) (hv : v ∈ Ioo 0 (h_bnd lam)) :
    deriv (X_dens lam) v < 0 := by
  have hdot := dot_r_X_dens hv
  have hz := z_param_mem_Ioo hv
  have hk := abs_k_param_lt_one hv
  have hp0 := p0_param_pos hv
  have hN : 0 < N_alg (z_param lam v) (k_param lam v) := (N_alg_pos_iff hv).mpr (by linarith)
  have hF : 0 < 1 + k_param lam v ^ 2 - 2 * k_param lam v ^ 2 * z_param lam v ^ 2 := by
    have hk2 : k_param lam v ^ 2 < 1 := by nlinarith [(abs_lt.mp hk).1, (abs_lt.mp hk).2]
    have hz2 : z_param lam v ^ 2 < 1 := by nlinarith [hz.1, hz.2]
    have hkz2 : k_param lam v ^ 2 * z_param lam v ^ 2 ≤ k_param lam v ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) hz2.le
    linarith
  have hden : 0 < (1 - z_param lam v ^ 2) * (1 + k_param lam v * z_param lam v) ^ 2 :=
    mul_pos (by nlinarith [hz.1, hz.2]) (sq_pos_of_pos (one_add_k_mul_z_pos hz hk))
  have hX1_neg : X1_alg (p0_param lam v) (z_param lam v) (k_param lam v) < 0 := by
    unfold X1_alg
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by nlinarith [hp0, hz.1]) hN) hF) hden
  rw [← hdot] at hX1_neg
  have hc : 0 < r_param lam v / deriv (r_param lam) v :=
    div_pos (r_param_pos hv) (deriv_r_param_pos hv)
  unfold dot_r at hX1_neg
  by_contra! hle
  have := mul_nonneg hc.le hle
  linarith

/-- `eq:turning-sign` curvature determinant: `X' Y'' - Y' X'' < 0` for `lam ≠ -1/3` on `(0, h_bnd lam)`. -/
lemma curvature_det_X_Y_neg {lam v : ℝ} (hlam : lam ≠ -1 / 3) (hv : v ∈ Ioo 0 (h_bnd lam)) :
    deriv (X_dens lam) v * iteratedDeriv 2 (Y_dens lam) v -
      deriv (Y_dens lam) v * iteratedDeriv 2 (X_dens lam) v < 0 := by
  have hdot_det := dot_r_det_eq_factor hv
  have hrel := dot_r_det_eq_mul_det hv (analyticAt_X_dens hv).contDiffAt (analyticAt_Y_dens hv).contDiffAt
  have hz := z_param_mem_Ioo hv
  have hk := abs_k_param_lt_one hv
  have hN_ne : N_alg (z_param lam v) (k_param lam v) ≠ 0 := N_alg_ne_zero_of_ne hlam hv
  have hP := P_poly_pos hz hk
  have hden : 0 < (1 - z_param lam v ^ 2) ^ 7 * (1 + k_param lam v * z_param lam v) ^ 3 :=
    mul_pos (pow_pos (by nlinarith [hz.1, hz.2]) 7) (pow_pos (one_add_k_mul_z_pos hz hk) 3)
  have hnum : -32 * z_param lam v ^ 4 * N_alg (z_param lam v) (k_param lam v) ^ 2 *
      P_poly (z_param lam v) (k_param lam v) < 0 := by
    have hz4 : 0 < z_param lam v ^ 4 := pow_pos hz.1 4
    have hN2 : 0 < N_alg (z_param lam v) (k_param lam v) ^ 2 := sq_pos_of_ne_zero hN_ne
    have hpos : 0 < z_param lam v ^ 4 * N_alg (z_param lam v) (k_param lam v) ^ 2 *
        P_poly (z_param lam v) (k_param lam v) := mul_pos (mul_pos hz4 hN2) hP
    linarith
  have hdot_neg :
      dot_r lam (X_dens lam) v * dot_r lam (dot_r lam (Y_dens lam)) v -
        dot_r lam (Y_dens lam) v * dot_r lam (dot_r lam (X_dens lam)) v < 0 := by
    rw [hdot_det]
    exact div_neg_of_neg_of_pos hnum hden
  rw [hrel] at hdot_neg
  have hc3 : 0 < (r_param lam v / deriv (r_param lam) v) ^ 3 :=
    pow_pos (div_pos (r_param_pos hv) (deriv_r_param_pos hv)) 3
  nlinarith

/-- Smooth/analytic extension of `T_norm lam i` across `v = 0` to `(-r^2, h_bnd lam)`. -/
noncomputable def T_ext (lam : ℝ) (i : ℤ) (v : ℝ) : ℝ :=
  if 0 ≤ v then T_norm lam i v else ∑' n : ℕ, a_coeff lam i n * v ^ n

/-- Smooth extension of `X_dens lam` at `v = 0` via `T_ext lam 1 / T_ext lam 0`. -/
noncomputable def X_ext (lam v : ℝ) : ℝ := T_ext lam 1 v / T_ext lam 0 v

/-- Smooth extension of `Y_dens lam` at `v = 0` via `T_ext lam (-1) / T_ext lam 0`. -/
noncomputable def Y_ext (lam v : ℝ) : ℝ := T_ext lam (-1) v / T_ext lam 0 v

lemma T_ext_eq_T_norm {lam v : ℝ} (i : ℤ) (hv : 0 ≤ v) : T_ext lam i v = T_norm lam i v := by
  simp [T_ext, hv]

lemma T_ext_pos {lam v : ℝ} (i : ℤ) (hv : v ∈ Ico 0 (h_bnd lam)) : 0 < T_ext lam i v := by
  rw [T_ext_eq_T_norm i hv.1]
  rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
  · simp [T_norm_zero]
  · rw [T_norm_eq_sqrt_mul_D_norm i ⟨hv_pos, hv.2⟩]
    exact mul_pos (Real.sqrt_pos.mpr hv_pos) (D_norm_pos i ⟨hv_pos, hv.2⟩)

lemma X_ext_eq_X_dens {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    X_ext lam v = X_dens lam v := by
  unfold X_ext X_dens
  rw [T_ext_eq_T_norm 1 hv.1.le, T_ext_eq_T_norm 0 hv.1.le,
    T_norm_eq_sqrt_mul_D_norm 1 hv, T_norm_eq_sqrt_mul_D_norm 0 hv]
  have hsq : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv.1).ne'
  field_simp [hsq]

lemma Y_ext_eq_Y_dens {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) :
    Y_ext lam v = Y_dens lam v := by
  unfold Y_ext Y_dens
  rw [T_ext_eq_T_norm (-1) hv.1.le, T_ext_eq_T_norm 0 hv.1.le,
    T_norm_eq_sqrt_mul_D_norm (-1) hv, T_norm_eq_sqrt_mul_D_norm 0 hv]
  have hsq : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv.1).ne'
  field_simp [hsq]

lemma hasFPowerSeriesAt_T_ext_zero (lam : ℝ) (i : ℤ) :
    HasFPowerSeriesAt (T_ext lam i)
      (FormalMultilinearSeries.ofScalars ℝ (a_coeff lam i)) 0 := by
  have ha_G : AnalyticAt ℝ (G_dens lam i) 0 :=
    analyticAt_G_dens i (by simpa using Real.sqrt_pos.mpr (h_bnd_pos lam))
  obtain ⟨r_rad, hp⟩ := ha_G.hasFPowerSeriesAt
  obtain ⟨r', hr'0, hr'R⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := NNReal.coe_pos.mp (ENNReal.coe_pos.mp hr'0)
  let r : ℝ := (r' : ℝ) * (3 / 4 : ℝ)
  have hr_pos : 0 < r := by positivity
  have hr_lt_r' : r < (r' : ℝ) := by dsimp [r]; linarith
  let g : ℕ → ℝ := fun k ↦ iteratedDeriv k (G_dens lam i) 0 / (k ! : ℝ)
  have hr'_ball : (r' : ℝ) ∈ Metric.eball (0 : ℝ) r_rad := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_pos hr'_pos,
      ENNReal.ofReal_coe_nnreal]
    exact hr'R
  have hsum_r' := (hp.hasSum hr'_ball).summable
  have htend : Tendsto (fun k : ℕ ↦ g k * (r' : ℝ) ^ k) atTop (𝓝 0) := by
    have h' : (fun k : ℕ ↦ g k * (r' : ℝ) ^ k) =
        fun k ↦ ((FormalMultilinearSeries.ofScalars ℝ fun n ↦
          iteratedDeriv n (G_dens lam i) 0 / (n ! : ℝ)) k fun _ ↦ (r' : ℝ)) := by
      ext k
      simp [g, FormalMultilinearSeries.apply_eq_prod_smul_coeff, mul_comm]
    rw [h']
    simpa [Nat.cofinite_eq_atTop] using hsum_r'.tendsto_cofinite_zero
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 one_pos
  have hr_sum_norm : Summable (fun k : ℕ ↦ |g k| * r ^ k) := by
    have hgeom : Summable (fun k : ℕ ↦ ((3 : ℝ) / 4) ^ k) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    rw [← summable_nat_add_iff N] at hgeom ⊢
    refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hNk := hN (k + N) (Nat.le_add_left N k)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_pow, abs_of_pos hr'_pos] at hNk
    have hreq : r = ((3 : ℝ) / 4) * (r' : ℝ) := by dsimp [r]; ring
    rw [hreq, mul_pow]
    calc
      |g (k + N)| * (((3 : ℝ) / 4) ^ (k + N) * (r' : ℝ) ^ (k + N))
        = (|g (k + N)| * (r' : ℝ) ^ (k + N)) * ((3 : ℝ) / 4) ^ (k + N) := by ring
      _ ≤ 1 * ((3 : ℝ) / 4) ^ (k + N) := by gcongr
      _ = ((3 : ℝ) / 4) ^ (k + N) := one_mul _
  have hlt_rad : ENNReal.ofReal r < r_rad := by
    calc
      ENNReal.ofReal r < (r' : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hr'_pos).mpr hr_lt_r'
      _ < r_rad := hr'R
  have h_even_sum : ∀ s : ℝ, |s| ≤ r →
      HasSum (fun n : ℕ ↦ a_coeff lam i n * s ^ (2 * n))
        ((G_dens lam i s + G_dens lam i (-s)) / 2) := by
    intro s hs
    have hball_of : ∀ y : ℝ, |y| ≤ r → y ∈ Metric.eball (0 : ℝ) r_rad := fun y hy ↦ by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
      exact (ENNReal.ofReal_le_ofReal hy).trans_lt hlt_rad
    have hs1 := hp.hasSum (hball_of s hs)
    have hs2 := hp.hasSum (hball_of (-s) (by simpa [abs_neg] using hs))
    rw [zero_add] at hs1 hs2
    have h1' : HasSum (fun k : ℕ ↦ g k * s ^ k) (G_dens lam i s) := by
      convert hs1 using 1
      ext k; simp [g, FormalMultilinearSeries.apply_eq_prod_smul_coeff, mul_comm]
    have h2' : HasSum (fun k : ℕ ↦ g k * (-s) ^ k) (G_dens lam i (-s)) := by
      convert hs2 using 1
      ext k; simp [g, FormalMultilinearSeries.apply_eq_prod_smul_coeff, mul_comm]
    have h_avg : HasSum (fun k : ℕ ↦ (g k * s ^ k + g k * (-s) ^ k) / 2)
        ((G_dens lam i s + G_dens lam i (-s)) / 2) := (h1'.add h2').div_const 2
    have h_abs : Summable (fun k : ℕ ↦ (g k * s ^ k + g k * (-s) ^ k) / 2) := h_avg.summable
    have h_odd : ∀ k : ℕ, (g (2 * k + 1) * s ^ (2 * k + 1) +
        g (2 * k + 1) * (-s) ^ (2 * k + 1)) / 2 = 0 := fun k ↦ by
      rw [neg_pow, show (-1 : ℝ) ^ (2 * k + 1) = -1 by simp [pow_add]]; ring
    have h_even : ∀ n : ℕ, (g (2 * n) * s ^ (2 * n) +
        g (2 * n) * (-s) ^ (2 * n)) / 2 = a_coeff lam i n * s ^ (2 * n) := fun n ↦ by
      rw [neg_pow, show (-1 : ℝ) ^ (2 * n) = 1 by simp, a_coeff]; dsimp [g]; ring
    have h_even_sum1 :=
      h_abs.comp_injective (fun a b (hab : 2 * a = 2 * b) ↦ Nat.mul_left_cancel two_pos hab)
    have h_odd_sum1 :=
      h_abs.comp_injective (fun a b (hab : 2 * a + 1 = 2 * b + 1) ↦
        Nat.mul_left_cancel two_pos (Nat.succ.inj hab))
    have h_tsum := tsum_even_add_odd (f := fun k : ℕ ↦ (g k * s ^ k + g k * (-s) ^ k) / 2)
      h_even_sum1 h_odd_sum1
    simp_rw [h_odd, h_even] at h_tsum
    rw [tsum_zero, add_zero] at h_tsum
    have h_even_sum' : Summable (fun n : ℕ ↦ a_coeff lam i n * s ^ (2 * n)) := by
      have hcomp := hr_sum_norm.comp_injective
        (fun a b (hab : 2 * a = 2 * b) ↦ Nat.mul_left_cancel two_pos hab)
      refine Summable.of_norm_bounded (g := fun n ↦ |g (2 * n)| * r ^ (2 * n)) hcomp fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, show |a_coeff lam i n| = |g (2 * n)| by
        simp only [a_coeff, g]]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs (2 * n)) (abs_nonneg _)
    rw [← h_avg.tsum_eq, ← h_tsum]
    exact h_even_sum'.hasSum
  let q := FormalMultilinearSeries.ofScalars ℝ (a_coeff lam i)
  let r0 : ℝ≥0 := ⟨r ^ 2 / 2, by positivity⟩
  have hr0_pos : 0 < r0 := by change 0 < r ^ 2 / 2; positivity
  have hsum_even_r : Summable (fun n : ℕ ↦ |a_coeff lam i n| * (r ^ 2) ^ n) := by
    have hcomp := hr_sum_norm.comp_injective
      (fun a b (hab : 2 * a = 2 * b) ↦ Nat.mul_left_cancel two_pos hab)
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [pow_mul, show |a_coeff lam i n| = |g (2 * n)| by simp only [a_coeff, g]]
  have hbound : Summable (fun n : ℕ ↦ ‖q n‖ * (r0 : ℝ) ^ n) := by
    have hq_le : ∀ n : ℕ, ‖q n‖ ≤ |a_coeff lam i n| := fun n ↦ by
      refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun v ↦ ?_
      simp only [q, FormalMultilinearSeries.ofScalars, smul_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
      rw [List.prod_ofFn, Finset.abs_prod]
    have hcn : Summable (fun n : ℕ ↦ |a_coeff lam i n| * (r0 : ℝ) ^ n) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum_even_r
      have hle : (r0 : ℝ) ≤ r ^ 2 := by change r ^ 2 / 2 ≤ r ^ 2; nlinarith [sq_nonneg r]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0.2 hle n) (abs_nonneg _)
    exact hcn.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      mul_le_mul_of_nonneg_right (hq_le n) (pow_nonneg r0.2 n)
  have hrad : (r0 : ℝ≥0∞) ≤ q.radius := q.le_radius_of_summable_norm hbound
  have hr0_epos : (0 : ℝ≥0∞) < r0 := ENNReal.coe_pos.mpr hr0_pos
  have hfps : HasFPowerSeriesOnBall q.sum q 0 r0 :=
    (q.hasFPowerSeriesOnBall (hr0_epos.trans_le hrad)).mono hr0_epos hrad
  have hev : q.sum =ᶠ[𝓝 0] T_ext lam i := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (NNReal.coe_pos.mpr hr0_pos)] with v hv
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hv
    have hv_lt : |v| < r ^ 2 := hv.trans (by
      change r ^ 2 / 2 < r ^ 2
      have : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      linarith)
    have hball : v ∈ Metric.eball (0 : ℝ) r0 := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr0_pos)).mpr hv
    have hs := hfps.hasSum hball
    rw [zero_add] at hs
    have hq_eq : q.sum v = ∑' n : ℕ, a_coeff lam i n * v ^ n := by
      rw [← hs.tsum_eq]
      congr 1 with n
      simp [q, FormalMultilinearSeries.apply_eq_prod_smul_coeff, smul_eq_mul, mul_comm]
    rw [hq_eq]
    by_cases hv0 : 0 ≤ v
    · rw [T_ext_eq_T_norm i hv0]
      have hsq_le : |Real.sqrt v| ≤ r := by
        rw [abs_of_nonneg (Real.sqrt_nonneg v)]
        exact Real.sqrt_le_iff.mpr ⟨hr_pos.le, ((le_abs_self v).trans_lt hv_lt).le⟩
      have h_es := h_even_sum (Real.sqrt v) hsq_le
      have hv_pow : ∀ n : ℕ, (Real.sqrt v) ^ (2 * n) = v ^ n := fun n ↦ by
        rw [pow_mul, Real.sq_sqrt hv0]
      simp_rw [hv_pow] at h_es
      exact h_es.tsum_eq
    · simp [T_ext, hv0]
  exact hfps.hasFPowerSeriesAt.congr hev

lemma analyticAt_T_ext {lam v : ℝ} (i : ℤ) (hv : v ∈ Ico 0 (h_bnd lam)) :
    AnalyticAt ℝ (T_ext lam i) v := by
  rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
  · exact (hasFPowerSeriesAt_T_ext_zero lam i).analyticAt
  · have hsq := analyticAt_sqrt hv_pos
    have hG1 := (analyticAt_G_dens i (abs_sqrt_lt_of_mem_Ioo ⟨hv_pos, hv.2⟩)).comp (f := Real.sqrt) hsq
    have hG2 := (analyticAt_G_dens i (abs_neg_sqrt_lt_of_mem_Ioo ⟨hv_pos, hv.2⟩)).comp
      (f := fun t ↦ -Real.sqrt t) hsq.neg
    have hT : AnalyticAt ℝ (T_norm lam i) v := (hG1.fun_add hG2).div_const
    refine hT.congr ?_
    filter_upwards [eventually_ge_nhds hv_pos] with t ht
    exact (T_ext_eq_T_norm i ht).symm

lemma iteratedDeriv_T_ext_zero (lam : ℝ) (i : ℤ) (n : ℕ) :
    iteratedDeriv n (T_ext lam i) 0 = n ! * a_coeff lam i n := by
  have h1 := (hasFPowerSeriesAt_T_ext_zero lam i).analyticAt.hasFPowerSeriesAt
  have heq := h1.eq_formalMultilinearSeries (hasFPowerSeriesAt_T_ext_zero lam i)
  have hc := congr_arg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q.coeff n) heq
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hc
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))] at hc
  linarith

@[simp]
lemma T_ext_zero (lam : ℝ) (i : ℤ) : T_ext lam i 0 = 1 := by
  simp [T_ext, T_norm_zero]

@[simp]
lemma deriv_T_ext_zero (lam : ℝ) (i : ℤ) : deriv (T_ext lam i) 0 = a_coeff lam i 1 := by
  rw [← iteratedDeriv_one, iteratedDeriv_T_ext_zero]
  norm_num

lemma analyticAt_X_ext {lam v : ℝ} (hv : v ∈ Ico 0 (h_bnd lam)) :
    AnalyticAt ℝ (X_ext lam) v :=
  (analyticAt_T_ext 1 hv).fun_div (analyticAt_T_ext 0 hv) (T_ext_pos 0 hv).ne'

lemma analyticAt_Y_ext {lam v : ℝ} (hv : v ∈ Ico 0 (h_bnd lam)) :
    AnalyticAt ℝ (Y_ext lam) v :=
  (analyticAt_T_ext (-1) hv).fun_div (analyticAt_T_ext 0 hv) (T_ext_pos 0 hv).ne'

@[simp]
lemma deriv_X_ext_zero (lam : ℝ) : deriv (X_ext lam) 0 = -(1 + 3 * lam) / 2 := by
  unfold X_ext
  rw [deriv_div_eq (analyticAt_T_ext 0 ⟨le_rfl, h_bnd_pos lam⟩).differentiableAt
    (analyticAt_T_ext 1 ⟨le_rfl, h_bnd_pos lam⟩).differentiableAt
    (by simp), T_ext_zero, T_ext_zero, deriv_T_ext_zero, deriv_T_ext_zero,
    a_coeff_one_one, a_coeff_zero_one]
  ring

@[simp]
lemma deriv_Y_ext_zero (lam : ℝ) : deriv (Y_ext lam) 0 = 3 * (1 + lam) / 2 := by
  unfold Y_ext
  rw [deriv_div_eq (analyticAt_T_ext 0 ⟨le_rfl, h_bnd_pos lam⟩).differentiableAt
    (analyticAt_T_ext (-1) ⟨le_rfl, h_bnd_pos lam⟩).differentiableAt
    (by simp), T_ext_zero, T_ext_zero, deriv_T_ext_zero, deriv_T_ext_zero,
    a_coeff_neg_one_one, a_coeff_zero_one]
  ring

/-- On `(0, h_bnd lam)`, for `-1/3 < lam ≤ 2/3` we have `Y_dens'(v) > 0`. -/
lemma deriv_Y_dens_pos {lam v : ℝ} (h1 : -1 / 3 < lam) (hv : v ∈ Ioo 0 (h_bnd lam)) :
    0 < deriv (Y_dens lam) v := by
  let q : ℝ → ℝ := fun t ↦ deriv (Y_ext lam) t / deriv (X_ext lam) t
  have hX'_neg_Ico : ∀ t ∈ Icc 0 v, deriv (X_ext lam) t < 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [deriv_X_ext_zero]; linarith
    · have ht_mem : t ∈ Ioo 0 (h_bnd lam) := ⟨ht_pos, ht.2.trans_lt hv.2⟩
      have hev : X_ext lam =ᶠ[𝓝 t] X_dens lam := by
        filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
        exact X_ext_eq_X_dens hs
      rw [hev.deriv_eq]
      exact deriv_X_dens_neg h1 ht_mem
  have hq_cont : ContinuousOn q (Icc 0 v) := by
    intro t ht
    have ht_mem : t ∈ Ico 0 (h_bnd lam) := ⟨ht.1, ht.2.trans_lt hv.2⟩
    have hX : ContinuousWithinAt (deriv (X_ext lam)) (Icc 0 v) t :=
      (analyticAt_X_ext ht_mem).deriv.continuousAt.continuousWithinAt
    have hY : ContinuousWithinAt (deriv (Y_ext lam)) (Icc 0 v) t :=
      (analyticAt_Y_ext ht_mem).deriv.continuousAt.continuousWithinAt
    exact hY.div hX (hX'_neg_Ico t ht).ne
  have hq_anti : StrictAntiOn q (Icc 0 v) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 v) hq_cont ?_
    intro t ht
    rw [interior_Icc] at ht
    have ht_mem : t ∈ Ioo 0 (h_bnd lam) := ⟨ht.1, ht.2.trans hv.2⟩
    have hevX : X_ext lam =ᶠ[𝓝 t] X_dens lam := by
      filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs; exact X_ext_eq_X_dens hs
    have hevY : Y_ext lam =ᶠ[𝓝 t] Y_dens lam := by
      filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs; exact Y_ext_eq_Y_dens hs
    have hX_d2 := (analyticAt_X_ext ⟨ht_mem.1.le, ht_mem.2⟩).deriv.differentiableAt.hasDerivAt
    have hY_d2 := (analyticAt_Y_ext ⟨ht_mem.1.le, ht_mem.2⟩).deriv.differentiableAt.hasDerivAt
    have hX'_ne : deriv (X_ext lam) t ≠ 0 := (hX'_neg_Ico t ⟨ht.1.le, ht.2.le⟩).ne
    have hq_d := (hY_d2.fun_div hX_d2 hX'_ne).deriv
    change deriv (fun s ↦ deriv (Y_ext lam) s / deriv (X_ext lam) s) t < 0
    rw [hq_d]
    have hid2 : ∀ f : ℝ → ℝ, deriv (deriv f) t = iteratedDeriv 2 f t := fun f ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hid2 (Y_ext lam), hid2 (X_ext lam), hevX.deriv_eq, hevY.deriv_eq,
      Filter.EventuallyEq.iteratedDeriv_eq 2 hevX, Filter.EventuallyEq.iteratedDeriv_eq 2 hevY]
    have hdet := curvature_det_X_Y_neg (by linarith : lam ≠ -1 / 3) ht_mem
    have hnum : iteratedDeriv 2 (Y_dens lam) t * deriv (X_dens lam) t -
        deriv (Y_dens lam) t * iteratedDeriv 2 (X_dens lam) t < 0 := by linarith
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_ne_zero (by
      rw [← hevX.deriv_eq]; exact hX'_ne))
  have hq_lt : q v < q 0 := hq_anti ⟨le_rfl, hv.1.le⟩ ⟨hv.1.le, le_rfl⟩ hv.1
  have hq0 : q 0 < 0 := by
    dsimp [q]
    rw [deriv_Y_ext_zero, deriv_X_ext_zero]
    exact div_neg_of_pos_of_neg (by linarith) (by linarith)
  have hqv_neg : q v < 0 := hq_lt.trans hq0
  have hevX : X_ext lam =ᶠ[𝓝 v] X_dens lam := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with s hs; exact X_ext_eq_X_dens hs
  have hevY : Y_ext lam =ᶠ[𝓝 v] Y_dens lam := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with s hs; exact Y_ext_eq_Y_dens hs
  have hX'_neg : deriv (X_dens lam) v < 0 := deriv_X_dens_neg h1 hv
  have hqv_eq : q v = deriv (Y_dens lam) v / deriv (X_dens lam) v := by
    dsimp [q]; rw [hevX.deriv_eq, hevY.deriv_eq]
  rw [hqv_eq] at hqv_neg
  by_contra! hle
  have hnonneg : 0 ≤ deriv (Y_dens lam) v / deriv (X_dens lam) v :=
    div_nonneg_of_nonpos hle hX'_neg.le
  linarith

end TurningPointCurvature

/-! ## Section 6: Weight lemma (Appendix A.3, `lem:weight`) -/

section WeightLemma

/-- Cauchy-Schwarz inequality on `intervalIntegral` for continuous functions on `[a, b]`. -/
lemma intervalIntegral_mul_sq_le_sq_mul_sq {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  let A := ∫ x in a..b, f x ^ 2
  let B := ∫ x in a..b, g x ^ 2
  let C := ∫ x in a..b, f x * g x
  have hf_int : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hg_int : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfg_int : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * C * t + B := fun t ↦ by
    have h_nn : 0 ≤ ∫ x in a..b, (t * f x - g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have h_exp : (fun x ↦ (t * f x - g x) ^ 2) =
        fun x ↦ t ^ 2 * f x ^ 2 - 2 * t * (f x * g x) + g x ^ 2 := by
      ext x; ring
    rw [h_exp, intervalIntegral.integral_add
        ((hf_int.const_mul (t ^ 2)).sub (hfg_int.const_mul (2 * t))) hg_int,
      intervalIntegral.integral_sub (hf_int.const_mul (t ^ 2)) (hfg_int.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h_nn
    dsimp only [A, B, C]
    linarith
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have hquad2 : ∀ s : ℝ, 0 ≤ -2 * C * s + B * s ^ 2 := fun s ↦ by
      have h_nn : 0 ≤ ∫ x in a..b, (f x - s * g x) ^ 2 :=
        intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
      have h_exp : (fun x ↦ (f x - s * g x) ^ 2) =
          fun x ↦ f x ^ 2 - 2 * s * (f x * g x) + s ^ 2 * g x ^ 2 := by
        ext x; ring
      rw [h_exp, intervalIntegral.integral_add
          (hf_int.sub (hfg_int.const_mul (2 * s))) (hg_int.const_mul (s ^ 2)),
        intervalIntegral.integral_sub hf_int (hfg_int.const_mul (2 * s)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h_nn
      dsimp only [A, B, C] at hA0 ⊢
      linarith
    have hq := hquad2 (C / (B + 1))
    have hB1 : 0 < B + 1 := by linarith
    have hclear : -2 * C * (C / (B + 1)) + B * (C / (B + 1)) ^ 2 =
        -(C ^ 2 * (B + 2) / (B + 1) ^ 2) := by
      field_simp [hB1.ne']; ring
    rw [hclear] at hq
    have hpos : 0 < (B + 2) / (B + 1) ^ 2 := by positivity
    have hC2 : C ^ 2 ≤ 0 := by
      have hq' : C ^ 2 * ((B + 2) / (B + 1) ^ 2) ≤ 0 := by
        rw [← mul_div_assoc]; linarith
      by_contra! hgt
      have : 0 < C ^ 2 * ((B + 2) / (B + 1) ^ 2) := mul_pos hgt hpos
      linarith
    have hC0 : C ^ 2 = 0 := le_antisymm hC2 (sq_nonneg _)
    change C ^ 2 ≤ A * B
    rw [hC0, ← hA0, zero_mul]
  · have hq := hquad (C / A)
    have hclear : A * (C / A) ^ 2 - 2 * C * (C / A) + B = B - C ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hclear] at hq
    have hle : C ^ 2 / A ≤ B := by linarith
    exact (div_le_iff₀ hA_pos).mp hle |>.trans_eq (mul_comm B A)

lemma integral_sin_pow_even_half_pi (n : ℕ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * n)) =
      (Real.pi / 2) * ((2 * n).choose n : ℝ) / 4 ^ n := by
  have hprod : (∏ i ∈ Finset.range n, (2 * (i : ℝ) + 1) / (2 * i + 2)) =
      ((2 * n).choose n : ℝ) / 4 ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      have hc : ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 =
          (2 * (k : ℝ) + 2) * (2 * k + 1) * ((2 * k).choose k : ℝ) := by
        have hL := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ 2 * (k + 1))
        have hR := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
        rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega] at hL
        rw [show 2 * k - k = k by omega] at hR
        have hnat : (2 * (k + 1)).choose (k + 1) * (k + 1) ^ 2 * (k ! * k !) =
            (2 * k + 2) * (2 * k + 1) * (2 * k).choose k * (k ! * k !) := by
          calc
            (2 * (k + 1)).choose (k + 1) * (k + 1) ^ 2 * (k ! * k !)
              = (2 * (k + 1)).choose (k + 1) * ((k + 1) * k !) * ((k + 1) * k !) := by ring
            _ = (2 * (k + 1)).choose (k + 1) * (k + 1)! * (k + 1)! := by rw [← Nat.factorial_succ k]
            _ = (2 * k + 2)! := by rw [show 2 * k + 2 = 2 * (k + 1) by omega, hL]
            _ = (2 * k + 2) * (2 * k + 1) * (2 * k)! := by
                rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
                  show 2 * k + 1 = (2 * k) + 1 by omega, Nat.factorial_succ]
                ring
            _ = (2 * k + 2) * (2 * k + 1) * ((2 * k).choose k * k ! * k !) := by rw [hR]
            _ = _ := by ring
        have hne : k ! * k ! ≠ 0 := mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
        exact_mod_cast Nat.mul_right_cancel (Nat.pos_of_ne_zero hne) hnat
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2k2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
      calc
        ((2 * k).choose k : ℝ) / 4 ^ k * ((2 * (k : ℝ) + 1) / (2 * k + 2))
          = ((2 * k).choose k : ℝ) * (2 * (k : ℝ) + 1) * (2 * k + 2) /
              (4 ^ k * (2 * k + 2) ^ 2) := by
            field_simp [h2k2]
        _ = ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) ^ 2 /
              (4 ^ k * 4 * ((k : ℝ) + 1) ^ 2) := by
            have hden : (4 : ℝ) ^ k * (2 * (k : ℝ) + 2) ^ 2 =
                4 ^ k * 4 * ((k : ℝ) + 1) ^ 2 := by ring
            rw [hden]
            congr 1
            push_cast at hc
            linear_combination -hc
        _ = ((2 * (k + 1)).choose (k + 1) : ℝ) / 4 ^ (k + 1) := by
            rw [pow_succ]
            field_simp [hk1]
            ring
  have h_symm : (∫ θ in (Real.pi / 2)..Real.pi, Real.sin θ ^ (2 * n)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * n) := by
    have h := intervalIntegral.integral_comp_sub_left (fun θ ↦ Real.sin θ ^ (2 * n)) Real.pi
      (a := 0) (b := Real.pi / 2)
    simp only [Real.sin_pi_sub, sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
    exact h.symm
  have h_add := intervalIntegral.integral_add_adjacent_intervals
    ((Real.continuous_sin.pow (2 * n)).intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    ((Real.continuous_sin.pow (2 * n)).intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
  simp only [Pi.pow_apply] at h_add
  rw [h_symm, ← two_mul, integral_sin_pow_even] at h_add
  rw [hprod] at h_add
  linear_combination h_add / 2

/-- Trigonometric beta integral identity:
`∫ θ in 0..(π/2), sin θ ^ (2n) / (a cos^2 θ + b sin^2 θ) ^ (n + 1) = a^(-1/2) * b^(-n - 1/2) * ∫ ph in 0..(π/2), sin ph ^ (2n)`. -/
lemma integral_trig_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ (2 * n) / (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) ^ (n + 1)) =
      a ^ (-1 / 2 : ℝ) * b ^ (-(n : ℝ) - 1 / 2) *
        ∫ ph in (0 : ℝ)..(Real.pi / 2), Real.sin ph ^ (2 * n) := by
  let g : ℝ → ℝ := fun θ ↦ Real.arctan (Real.sqrt (b / a) * Real.tan θ)
  have hden_pos : ∀ θ : ℝ, 0 < a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2 := fun θ ↦ by
    have hcs := Real.cos_sq_add_sin_sq θ
    have hc : 0 ≤ Real.cos θ ^ 2 := sq_nonneg _
    have hs : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
    by_cases h0 : Real.cos θ ^ 2 = 0
    · rw [h0] at hcs ⊢; nlinarith
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (lt_of_le_of_ne hc (Ne.symm h0))) (mul_nonneg hb.le hs)
  have h_sub : ∀ c ∈ Ioo (0 : ℝ) (Real.pi / 2),
      (∫ θ in (0 : ℝ)..c,
          Real.sin θ ^ (2 * n) / (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) ^ (n + 1)) =
        a ^ (-1 / 2 : ℝ) * b ^ (-(n : ℝ) - 1 / 2) *
          ∫ ph in (0 : ℝ)..(g c), Real.sin ph ^ (2 * n) := by
    intro c hc
    have h_deriv : ∀ θ ∈ uIcc 0 c,
        HasDerivAt g (Real.sqrt (a * b) / (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2)) θ := by
      intro θ hθ
      rw [uIcc_of_le hc.1.le] at hθ
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.trans_lt hc.2⟩
      have htan : HasDerivAt Real.tan (1 / Real.cos θ ^ 2) θ :=
        Real.hasDerivAt_tan hcos_pos.ne'
      have hm : HasDerivAt (fun t ↦ Real.sqrt (b / a) * Real.tan t)
          (Real.sqrt (b / a) * (1 / Real.cos θ ^ 2)) θ := htan.const_mul _
      have hat := hm.arctan
      refine hat.congr_deriv ?_
      have h1t : 1 + (Real.sqrt (b / a) * Real.tan θ) ^ 2 =
          (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) / (a * Real.cos θ ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hb.le ha.le), Real.tan_eq_sin_div_cos, div_pow]
        field_simp [ha.ne', hcos_pos.ne']
      rw [h1t]
      have hsq_eq : a * Real.sqrt (b / a) = Real.sqrt (a * b) := by
        calc
          a * Real.sqrt (b / a)
            = Real.sqrt a ^ 2 * (Real.sqrt b / Real.sqrt a) := by
              rw [Real.sq_sqrt ha.le, Real.sqrt_div hb.le]
          _ = Real.sqrt a * Real.sqrt b := by field_simp [(Real.sqrt_pos.mpr ha).ne']
          _ = Real.sqrt (a * b) := (Real.sqrt_mul ha.le b).symm
      have hden_ne : (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) ≠ 0 := (hden_pos θ).ne'
      field_simp [hcos_pos.ne', hden_ne]
      rw [hsq_eq]
    have hg'_cont : ContinuousOn
        (fun θ ↦ Real.sqrt (a * b) / (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2)) (uIcc 0 c) := by
      have hden_cont : Continuous (fun θ : ℝ ↦ a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) :=
        (continuous_const.mul (Real.continuous_cos.pow 2)).add
          (continuous_const.mul (Real.continuous_sin.pow 2))
      exact continuousOn_const.div hden_cont.continuousOn fun θ _ ↦ (hden_pos θ).ne'
    have hcov := intervalIntegral.integral_comp_mul_deriv h_deriv hg'_cont
      (Real.continuous_sin.pow (2 * n) : Continuous fun ph : ℝ ↦ Real.sin ph ^ (2 * n))
    simp only [Function.comp_def, Pi.pow_apply] at hcov
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at hcov
    have h_integrand : (∫ θ in (0 : ℝ)..c,
        Real.sin (g θ) ^ (2 * n) *
          (Real.sqrt (a * b) / (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2))) =
        (a ^ (1 / 2 : ℝ) * b ^ ((n : ℝ) + 1 / 2)) *
          ∫ θ in (0 : ℝ)..c,
            Real.sin θ ^ (2 * n) / (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) ^ (n + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hc.1.le] at hθ
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.trans_lt hc.2⟩
      have hsin_g : Real.sin (g θ) ^ 2 =
          b * Real.sin θ ^ 2 / (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) := by
        dsimp [g]
        rw [Real.sin_arctan, div_pow, Real.sq_sqrt (by positivity)]
        have h1 : 1 + (Real.sqrt (b / a) * Real.tan θ) ^ 2 =
            (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) / (a * Real.cos θ ^ 2) := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg hb.le ha.le), Real.tan_eq_sin_div_cos, div_pow]
          field_simp [ha.ne', hcos_pos.ne']
        rw [h1, mul_pow, Real.sq_sqrt (div_nonneg hb.le ha.le), Real.tan_eq_sin_div_cos, div_pow]
        have hden_ne : a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2 ≠ 0 := (hden_pos θ).ne'
        field_simp [ha.ne', hcos_pos.ne', hden_ne]
      have hsin_2n : Real.sin (g θ) ^ (2 * n) =
          b ^ n * Real.sin θ ^ (2 * n) / (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) ^ n := by
        rw [pow_mul, hsin_g, div_pow, mul_pow, ← pow_mul]
      rw [hsin_2n]
      have hsq_ab : Real.sqrt (a * b) = a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul ha.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      have hbn : b ^ ((n : ℝ) + 1 / 2) = (b ^ n : ℝ) * b ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_add hb, Real.rpow_natCast]
      rw [hsq_ab, hbn, pow_succ]
      have hden_ne : a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2 ≠ 0 := (hden_pos θ).ne'
      field_simp [hden_ne]
      ring
    rw [← hcov, h_integrand]
    have ha_ne : a ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    have hb_ne : b ^ ((n : ℝ) + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
    have ha_neg : a ^ (-1 / 2 : ℝ) = (a ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg ha.le]; norm_num
    have hb_neg : b ^ (-(n : ℝ) - 1 / 2) = (b ^ ((n : ℝ) + 1 / 2))⁻¹ := by
      rw [← Real.rpow_neg hb.le]; congr 1; ring
    rw [ha_neg, hb_neg]
    field_simp [ha_ne, hb_ne]
  have h_lhs_tend : Tendsto (fun c : ℝ ↦ ∫ θ in (0 : ℝ)..c,
        Real.sin θ ^ (2 * n) / (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) ^ (n + 1))
      (𝓝[<] (Real.pi / 2))
      (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ (2 * n) / (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) ^ (n + 1))) := by
    have hcont : Continuous (fun c : ℝ ↦ ∫ θ in (0 : ℝ)..c,
        Real.sin θ ^ (2 * n) / (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) ^ (n + 1)) := by
      have hden_cont : Continuous (fun θ : ℝ ↦ a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) :=
        (continuous_const.mul (Real.continuous_cos.pow 2)).add
          (continuous_const.mul (Real.continuous_sin.pow 2))
      have hint_cont : Continuous (fun θ : ℝ ↦
          Real.sin θ ^ (2 * n) / (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) ^ (n + 1)) :=
        (Real.continuous_sin.pow (2 * n)).div (hden_cont.pow (n + 1)) fun θ ↦
          pow_ne_zero _ (hden_pos θ).ne'
      exact intervalIntegral.continuous_primitive (fun _ _ ↦ hint_cont.intervalIntegrable _ _) 0
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hg_tend : Tendsto g (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) := by
    have htan : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := Real.tendsto_tan_pi_div_two
    have hmul : Tendsto (fun θ ↦ Real.sqrt (b / a) * Real.tan θ) (𝓝[<] (Real.pi / 2)) atTop :=
      htan.const_mul_atTop (Real.sqrt_pos.mpr (div_pos hb ha))
    exact (Real.tendsto_arctan_atTop.comp hmul).mono_right nhdsWithin_le_nhds
  have h_rhs_tend : Tendsto (fun c : ℝ ↦ a ^ (-1 / 2 : ℝ) * b ^ (-(n : ℝ) - 1 / 2) *
        ∫ ph in (0 : ℝ)..(g c), Real.sin ph ^ (2 * n))
      (𝓝[<] (Real.pi / 2))
      (𝓝 (a ^ (-1 / 2 : ℝ) * b ^ (-(n : ℝ) - 1 / 2) *
        ∫ ph in (0 : ℝ)..(Real.pi / 2), Real.sin ph ^ (2 * n))) := by
    have hcont : Continuous (fun u : ℝ ↦ ∫ ph in (0 : ℝ)..u, Real.sin ph ^ (2 * n)) :=
      intervalIntegral.continuous_primitive
        (fun _ _ ↦ (Real.continuous_sin.pow (2 * n)).intervalIntegrable _ _) 0
    exact (tendsto_const_nhds.mul (hcont.continuousAt.tendsto.comp hg_tend))
  have hev : (fun c : ℝ ↦ ∫ θ in (0 : ℝ)..c,
        Real.sin θ ^ (2 * n) / (a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) ^ (n + 1)) =ᶠ[𝓝[<] (Real.pi / 2)]
      fun c : ℝ ↦ a ^ (-1 / 2 : ℝ) * b ^ (-(n : ℝ) - 1 / 2) *
        ∫ ph in (0 : ℝ)..(g c), Real.sin ph ^ (2 * n) := by
    filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with c hc
    exact h_sub c hc
  exact tendsto_nhds_unique (h_lhs_tend.congr' hev) h_rhs_tend

/-- `eq:beta` (trigonometric form on `[0, π/2]`). -/
lemma a_coeff_zero_eq_trig (lam : ℝ) (n : ℕ) :
    a_coeff lam 0 n =
      ((3 * n).choose n : ℝ) * 4 ^ n / ((2 * n).choose n : ℝ) * (2 / Real.pi) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (Real.sin θ ^ 2 * (Real.cos θ ^ 2 + lam * Real.sin θ ^ 2) ^ 2) ^ n := by
  let f : ℝ → ℝ := fun t ↦ (1 + t) ^ (-1 / 2 : ℝ) * (1 + lam * t) ^ (-(n : ℝ) - 1 / 2)
  have hf_series : a_coeff lam 0 n = iteratedDeriv (2 * n) f 0 / ((2 * n)! : ℝ) := by
    have h10 : 0 < 1 + lam * (0 : ℝ) := by norm_num
    have ha1 : AnalyticAt ℝ (fun t : ℝ ↦ (1 + t) ^ (-1 / 2 : ℝ)) 0 :=
      Real.one_add_rpow_hasFPowerSeriesAt_zero.analyticAt
    have ha2 : AnalyticAt ℝ (fun t : ℝ ↦ (1 + lam * t) ^ (-(n : ℝ) - 1 / 2)) 0 :=
      (analyticAt_rpow_const h10 (-(n : ℝ) - 1 / 2)).comp
        (f := fun t : ℝ ↦ 1 + lam * t) (analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id))
    have ha_f : AnalyticAt ℝ f 0 := ha1.fun_mul ha2
    rw [a_coeff_eq_powerSeries, show ((0 : ℤ) : ℝ) - 1 / 2 = -1 / 2 by norm_num,
      ← toPowerSeries_one_add_rpow, ← toPowerSeries_one_add_lam_rpow,
      ← toPowerSeries_mul ha1 ha2, coeff_toPowerSeries]
  let c : ℝ → ℝ := fun θ ↦ Real.cos θ ^ 2 + lam * Real.sin θ ^ 2
  let rt : ℝ := 1 / (2 * (1 + |lam|))
  have hrt_pos : 0 < rt := by positivity
  have hc_bound : ∀ θ : ℝ, |c θ| ≤ 1 + |lam| := fun θ ↦ by
    have hcs := Real.cos_sq_add_sin_sq θ
    have hc1 : |Real.cos θ ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (Real.sin θ)]
    have hs1 : |Real.sin θ ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (Real.cos θ)]
    calc
      |Real.cos θ ^ 2 + lam * Real.sin θ ^ 2|
        ≤ |Real.cos θ ^ 2| + |lam * Real.sin θ ^ 2| := abs_add_le _ _
      _ = |Real.cos θ ^ 2| + |lam| * |Real.sin θ ^ 2| := by rw [abs_mul]
      _ ≤ 1 + |lam| * 1 := by gcongr
      _ = 1 + |lam| := by ring
  have hpos_den : ∀ t θ : ℝ, |t| < rt → 0 < 1 + t * c θ := fun t θ ht ↦ by
    have h1 : |t * c θ| ≤ |t| * (1 + |lam|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc_bound θ) (abs_nonneg t)
    have h2 : |t| * (1 + |lam|) < 1 / 2 := by
      have hrt_eq : rt = (1 / 2) / (1 + |lam|) := by
        dsimp [rt]; rw [div_div, mul_comm 2 (1 + |lam|)]
      rw [hrt_eq, lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + |lam|)] at ht
      linarith
    linarith [abs_lt.mp (h1.trans_lt h2)]
  let In : ℝ := ∫ ph in (0 : ℝ)..(Real.pi / 2), Real.sin ph ^ (2 * n)
  have hIn_eq : In = (Real.pi / 2) * ((2 * n).choose n : ℝ) / 4 ^ n :=
    integral_sin_pow_even_half_pi n
  have hIn_pos : 0 < In := by
    rw [hIn_eq]
    have hc : 0 < ((2 * n).choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    positivity
  let poch : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, ((n : ℝ) + 1 + j)
  let Φ : ℕ → ℝ → ℝ → ℝ := fun k t θ ↦
    Real.sin θ ^ (2 * n) * (-1 : ℝ) ^ k * poch k * c θ ^ k *
      (1 + t * c θ) ^ (-((n + 1 + k : ℕ) : ℝ))
  have h_eq_f : ∀ t : ℝ, |t| < rt → f t = (1 / In) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Φ 0 t θ := by
    intro t ht
    have h1t : 0 < 1 + t := by
      have hle : |t| < 1 / 2 := ht.trans_le (by
        dsimp [rt]; rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [abs_nonneg lam])
      linarith [abs_lt.mp hle]
    have h1lam : 0 < 1 + lam * t := by
      have hle : |lam * t| < 1 / 2 := by
        rw [abs_mul]
        have h1 : |lam| * |t| ≤ (1 + |lam|) * |t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
        have h2 : (1 + |lam|) * |t| < 1 / 2 := by
          have := mul_lt_mul_of_pos_left ht (by positivity : (0 : ℝ) < 1 + |lam|)
          simpa [rt, div_eq_mul_inv, mul_assoc] using this.trans_le (by
            rw [← mul_div_assoc]; field_simp [(by positivity : 1 + |lam| ≠ 0)]; ring_nf; rfl)
        linarith
      linarith [abs_lt.mp hle]
    have htrig := integral_trig_beta h1t h1lam n
    have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2), Φ 0 t θ) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ ^ (2 * n) / ((1 + t) * Real.cos θ ^ 2 + (1 + lam * t) * Real.sin θ ^ 2) ^ (n + 1) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hlin : (1 + t) * Real.cos θ ^ 2 + (1 + lam * t) * Real.sin θ ^ 2 = 1 + t * c θ := by
        have hcs := Real.cos_sq_add_sin_sq θ
        dsimp [c]; linear_combination hcs
      have hpos := hpos_den t θ ht
      dsimp [Φ, poch]
      simp only [pow_zero, mul_one, Nat.cast_add, Nat.cast_one]
      rw [hlin, Real.rpow_neg hpos.le, Real.rpow_add_one hpos.ne', Real.rpow_natCast, div_eq_mul_inv]
      ring
    rw [hcongr, htrig]
    change f t = (1 / In) * (f t * In)
    field_simp [hIn_pos.ne']
  have h_deriv_step : ∀ k : ℕ, ∀ t₀ : ℝ, |t₀| < rt →
      HasDerivAt (fun t ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), Φ k t θ)
        (∫ θ in (0 : ℝ)..(Real.pi / 2), Φ (k + 1) t₀ θ) t₀ := by
    intro k t₀ ht₀
    let r₁ : ℝ := (|t₀| + rt) / 2
    have hr₁_lt : r₁ < rt := by dsimp [r₁]; linarith
    have ht₀_lt : |t₀| < r₁ := by dsimp [r₁]; linarith
    have h_ball_mem : Metric.ball t₀ (r₁ - |t₀|) ∈ 𝓝 t₀ :=
      Metric.ball_mem_nhds t₀ (sub_pos.mpr ht₀_lt)
    let M : ℝ := (1 + |lam|) ^ (k + 1) * poch (k + 1) *
      ((1 - r₁ * (1 + |lam|))⁻¹) ^ (n + 1 + k + 1)
    have hpos_r₁ : 0 < 1 - r₁ * (1 + |lam|) := by
      have : r₁ * (1 + |lam|) < 1 / 2 := by
        have := mul_lt_mul_of_pos_right hr₁_lt (by positivity : (0 : ℝ) < 1 + |lam|)
        dsimp [rt] at this
        have hlt : 1 / (2 * (1 + |lam|)) * (1 + |lam|) = 1 / 2 := by
          field_simp [(by positivity : (1 + |lam|) ≠ 0)]
        linarith
      linarith
    have hc_cont : Continuous c :=
      (Real.continuous_cos.pow 2).add (continuous_const.mul (Real.continuous_sin.pow 2))
    have hΦ_cont : ∀ k' : ℕ, ∀ t' : ℝ, |t'| < rt → Continuous (fun θ ↦ Φ k' t' θ) :=
      fun k' t' ht' ↦
        ((((Real.continuous_sin.pow (2 * n)).mul continuous_const).mul continuous_const).mul
          (hc_cont.pow k')).mul
          ((continuous_const.add (continuous_const.mul hc_cont)).rpow_const fun θ ↦
            Or.inl (hpos_den t' θ ht').ne')
    have h_meas : ∀ᶠ t in 𝓝 t₀,
        AEStronglyMeasurable (fun θ ↦ Φ k t θ) (volume.restrict (uIoc 0 (Real.pi / 2))) := by
      filter_upwards [h_ball_mem] with t ht
      have ht_rt : |t| < rt := by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        linarith [abs_sub_abs_le_abs_sub t t₀, ht₀_lt, hr₁_lt]
      exact (hΦ_cont k t ht_rt).continuousOn.aestronglyMeasurable measurableSet_uIoc
    have h_int : IntervalIntegrable (fun θ ↦ Φ k t₀ θ) volume 0 (Real.pi / 2) :=
      (hΦ_cont k t₀ ht₀).continuousOn.intervalIntegrable
    have h_meas' : AEStronglyMeasurable (fun θ ↦ Φ (k + 1) t₀ θ)
        (volume.restrict (uIoc 0 (Real.pi / 2))) :=
      (hΦ_cont (k + 1) t₀ ht₀).continuousOn.aestronglyMeasurable measurableSet_uIoc
    have h_bound : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (Real.pi / 2) →
        ∀ t ∈ Metric.ball t₀ (r₁ - |t₀|), ‖Φ (k + 1) t θ‖ ≤ M := by
      refine ae_of_all _ fun θ _ t ht ↦ ?_
      have ht_r₁ : |t| < r₁ := by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        linarith [abs_sub_abs_le_abs_sub t t₀]
      have h1tc : 1 - r₁ * (1 + |lam|) ≤ 1 + t * c θ := by
        have h1 : |t * c θ| ≤ r₁ * (1 + |lam|) := by
          rw [abs_mul]; exact mul_le_mul ht_r₁.le (hc_bound θ) (abs_nonneg _) (by
            have : 0 ≤ |t₀| := abs_nonneg _; dsimp [r₁]; linarith)
        linarith [abs_le.mp h1]
      have hpos_tc : 0 < 1 + t * c θ := hpos_r₁.trans_le h1tc
      dsimp only [Φ]
      have hsin_nn : 0 ≤ Real.sin θ ^ (2 * n) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg hsin_nn, abs_pow (-1 : ℝ) (k + 1),
        show |(-1 : ℝ)| = 1 by norm_num, one_pow, mul_one,
        abs_pow (c θ) (k + 1),
        abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ by positivity : 0 ≤ poch (k + 1))]
      have hsin_le : |Real.sin θ| ^ (2 * n) ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
      have hpow_sin : Real.sin θ ^ (2 * n) ≤ 1 := by
        rw [pow_mul]
        exact pow_le_one₀ (sq_nonneg _) (Real.sin_sq_le_one θ)
      have hpow_c : |c θ| ^ (k + 1) ≤ (1 + |lam|) ^ (k + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) (hc_bound θ) (k + 1)
      have hden_le : ‖(1 + t * c θ) ^ (-((n + 1 + (k + 1) : ℕ) : ℝ))‖ ≤
          ((1 - r₁ * (1 + |lam|))⁻¹) ^ (n + 1 + k + 1) := by
        rw [Real.norm_eq_abs, Real.rpow_neg hpos_tc.le, Real.rpow_natCast, abs_of_pos (by positivity),
          ← inv_pow]
        exact pow_le_pow_left₀ (by positivity)
          ((inv_le_inv₀ hpos_tc hpos_r₁).mpr h1tc) _
      rw [Real.norm_eq_abs] at hden_le
      calc
        Real.sin θ ^ (2 * n) * poch (k + 1) * |c θ| ^ (k + 1) *
            |(1 + t * c θ) ^ (-((n + 1 + (k + 1) : ℕ) : ℝ))|
          ≤ 1 * poch (k + 1) * (1 + |lam|) ^ (k + 1) *
              ((1 - r₁ * (1 + |lam|))⁻¹) ^ (n + 1 + k + 1) := by gcongr
        _ = M := by dsimp [M]; ring
    have h_diff : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (Real.pi / 2) →
        ∀ t ∈ Metric.ball t₀ (r₁ - |t₀|),
          HasDerivAt (fun t' ↦ Φ k t' θ) (Φ (k + 1) t θ) t := by
      refine ae_of_all _ fun θ _ t ht ↦ ?_
      have ht_rt : |t| < rt := by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        linarith [abs_sub_abs_le_abs_sub t t₀, ht₀_lt, hr₁_lt]
      have hpos_t := hpos_den t θ ht_rt
      have hlin : HasDerivAt (fun t' ↦ 1 + t' * c θ) (c θ) t := by
        simpa using ((hasDerivAt_id t).mul_const (c θ)).const_add 1
      have hpow := hlin.rpow_const (Or.inl hpos_t.ne') (p := -((n + 1 + k : ℕ) : ℝ))
      have hmul := hpow.const_mul (Real.sin θ ^ (2 * n) * (-1 : ℝ) ^ k * poch k * c θ ^ k)
      refine hmul.congr_deriv ?_
      dsimp only [Φ]
      have hpoch : poch (k + 1) = poch k * ((n : ℝ) + 1 + k) := by
        dsimp [poch]; rw [Finset.prod_range_succ]
      rw [hpoch, pow_succ (-1 : ℝ) k, pow_succ (c θ) k]
      have hexp : -((n + 1 + k : ℕ) : ℝ) - 1 = -((n + 1 + (k + 1) : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp]
      push_cast
      ring
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      h_ball_mem h_meas h_int h_meas' h_bound intervalIntegrable_const h_diff).2
  have h_iter : ∀ k : ℕ, ∀ t : ℝ, |t| < rt →
      iteratedDeriv k (fun u ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), Φ 0 u θ) t =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Φ k t θ := by
    intro k
    induction k with
    | zero =>
      intro t _
      simp
    | succ k ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have hev : (iteratedDeriv k fun u ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), Φ 0 u θ) =ᶠ[𝓝 t]
          fun u ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), Φ k u θ := by
        filter_upwards [continuous_abs.continuousAt.eventually (Iio_mem_nhds ht)] with u hu
        exact ih u hu
      rw [hev.deriv_eq]
      exact (h_deriv_step k t ht).deriv
  have hf_iter : iteratedDeriv (2 * n) f 0 =
      (1 / In) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Φ (2 * n) 0 θ := by
    have hev : f =ᶠ[𝓝 (0 : ℝ)] fun t ↦ (1 / In) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Φ 0 t θ := by
      filter_upwards [continuous_abs.continuousAt.eventually (Iio_mem_nhds (show |(0 : ℝ)| < rt by simpa using hrt_pos))] with t ht
      exact h_eq_f t ht
    rw [hev.iteratedDeriv_eq (2 * n), iteratedDeriv_const_mul_field,
      h_iter (2 * n) 0 (by simpa using hrt_pos)]
  rw [hf_series, hf_iter]
  have hΦ2n : (∫ θ in (0 : ℝ)..(Real.pi / 2), Φ (2 * n) 0 θ) =
      poch (2 * n) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.sin θ ^ 2 * (Real.cos θ ^ 2 + lam * Real.sin θ ^ 2) ^ 2) ^ n := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [Φ, c]
    rw [show (-1 : ℝ) ^ (2 * n) = 1 by simp, zero_mul, add_zero, Real.one_rpow, mul_one, mul_one,
      mul_pow, ← pow_mul, ← pow_mul]
    ring
  have hpoch_eq : poch (2 * n) / ((2 * n)! : ℝ) = ((3 * n).choose n : ℝ) := by
    have hnat : n ! * ∏ j ∈ Finset.range (2 * n), (n + 1 + j) = (3 * n)! := by
      have hgen : ∀ m : ℕ, n ! * ∏ j ∈ Finset.range m, (n + 1 + j) = (n + m)! := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.prod_range_succ, ← mul_assoc, ihm, show n + (m + 1) = (n + m) + 1 by omega,
            Nat.factorial_succ]
          ring
      simpa [show n + 2 * n = 3 * n by omega] using hgen (2 * n)
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 3 * n)
    rw [show 3 * n - n = 2 * n by omega] at hch
    have hpoch_nat : ((∏ j ∈ Finset.range (2 * n), (n + 1 + j) : ℕ) : ℝ) = poch (2 * n) := by
      dsimp [poch]; push_cast; rfl
    have hfact_n : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfact_2n : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
    rw [← hpoch_nat, div_eq_iff hfact_2n]
    have h1 : (n ! : ℝ) * ((∏ j ∈ Finset.range (2 * n), (n + 1 + j) : ℕ) : ℝ) = ((3 * n)! : ℝ) := by
      exact_mod_cast hnat
    have h2 : ((3 * n).choose n : ℝ) * (n ! : ℝ) * ((2 * n)! : ℝ) = ((3 * n)! : ℝ) := by
      exact_mod_cast hch
    have h3 : (n ! : ℝ) * ((∏ j ∈ Finset.range (2 * n), (n + 1 + j) : ℕ) : ℝ) =
        (n ! : ℝ) * (((3 * n).choose n : ℝ) * ((2 * n)! : ℝ)) := by
      linear_combination h1 - h2
    exact mul_left_cancel₀ hfact_n h3
  rw [hΦ2n, hIn_eq]
  have hcho_ne : ((2 * n).choose n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  set J_trig : ℝ := ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (Real.sin θ ^ 2 * (Real.cos θ ^ 2 + lam * Real.sin θ ^ 2) ^ 2) ^ n
  calc
    1 / (Real.pi / 2 * ((2 * n).choose n : ℝ) / 4 ^ n) * (poch (2 * n) * J_trig) / ((2 * n)! : ℝ)
      = (poch (2 * n) / ((2 * n)! : ℝ)) * 4 ^ n / ((2 * n).choose n : ℝ) * (2 / Real.pi) * J_trig := by
          field_simp [Real.pi_ne_zero, hcho_ne]
    _ = ((3 * n).choose n : ℝ) * 4 ^ n / ((2 * n).choose n : ℝ) * (2 / Real.pi) * J_trig := by
          rw [hpoch_eq]

/-- `eq:beta` on `[0, 1]`. -/
lemma a_coeff_zero_eq_beta (lam : ℝ) (n : ℕ) :
    a_coeff lam 0 n =
      ((3 * n).choose n : ℝ) * 4 ^ n / ((2 * n).choose n : ℝ) *
        ∫ r in (0 : ℝ)..1, (r * (1 - r + lam * r) ^ 2) ^ n / (Real.pi * Real.sqrt (r * (1 - r))) := by
  rw [a_coeff_zero_eq_trig, mul_assoc]
  congr 1
  let F : ℝ → ℝ := fun r ↦
    (r * (1 - r + lam * r) ^ 2) ^ n / (Real.pi * Real.sqrt (r * (1 - r)))
  let C_bnd : ℝ := ((1 + |lam|) ^ 2) ^ n * 2 / Real.pi
  have hC_nn : 0 ≤ C_bnd := by positivity
  have h_inv_int : IntervalIntegrable (fun r : ℝ ↦ r ^ (-1 / 2 : ℝ) + (1 - r) ^ (-1 / 2 : ℝ))
      volume 0 1 := by
    have h1 : IntervalIntegrable (fun r : ℝ ↦ r ^ (-1 / 2 : ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ (-1 / 2 : ℝ)) volume 0 1 := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := (-1 / 2 : ℝ))
        (by norm_num)).comp_sub_left 1
      simpa using this.symm
    exact h1.add h2
  have hF_meas : AEStronglyMeasurable F (volume.restrict (uIoc 0 1)) := by
    have hm1 : Continuous (fun r : ℝ ↦ (r * (1 - r + lam * r) ^ 2) ^ n) :=
      (continuous_id.mul (((continuous_const.sub continuous_id).add
        (continuous_const.mul continuous_id)).pow 2)).pow n
    have hm2 : Continuous (fun r : ℝ ↦ Real.pi * Real.sqrt (r * (1 - r))) :=
      continuous_const.mul ((continuous_id.mul (continuous_const.sub continuous_id)).sqrt)
    exact (hm1.measurable.div hm2.measurable).aestronglyMeasurable
  have hF_int : IntervalIntegrable F volume 0 1 := by
    refine (h_inv_int.const_mul C_bnd).mono_fun hF_meas ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 < r := hr.1
    have hr1 : r ≤ 1 := hr.2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [F]
    rw [abs_of_nonneg (by positivity)]
    rcases eq_or_lt_of_le hr1 with rfl | hr1_lt
    · simp only [sub_self, mul_zero, Real.sqrt_zero, div_zero]
      exact abs_nonneg _
    · have h1r : 0 < 1 - r := sub_pos.mpr hr1_lt
      have h_base : r * (1 - r + lam * r) ^ 2 ≤ (1 + |lam|) ^ 2 := by
        have habs : |1 - r + lam * r| ≤ 1 + |lam| := by
          calc
            |1 - r + lam * r| ≤ |1 - r| + |lam * r| := abs_add_le _ _
            _ = (1 - r) + |lam| * r := by rw [abs_of_pos h1r, abs_mul, abs_of_pos hr0]
            _ ≤ 1 + |lam| * 1 := by nlinarith [abs_nonneg lam]
            _ = 1 + |lam| := by ring
        have hsq : (1 - r + lam * r) ^ 2 ≤ (1 + |lam|) ^ 2 := by
          rw [← sq_abs (1 - r + lam * r)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        exact mul_le_mul hr1_lt.le hsq (sq_nonneg _) zero_le_one |>.trans_eq (one_mul _)
      have hnum_le : (r * (1 - r + lam * r) ^ 2) ^ n ≤ ((1 + |lam|) ^ 2) ^ n :=
        pow_le_pow_left₀ (mul_nonneg hr0.le (sq_nonneg _)) h_base n
      have hden_ge : 1 / Real.sqrt (r * (1 - r)) ≤ 2 * (r ^ (-1 / 2 : ℝ) + (1 - r) ^ (-1 / 2 : ℝ)) := by
        have hsq_eq : Real.sqrt (r * (1 - r)) = Real.sqrt r * Real.sqrt (1 - r) :=
          Real.sqrt_mul hr0.le _
        rw [hsq_eq, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        have hneg : (-1 / 2 : ℝ) = -(1 / 2) := by ring
        by_cases hhalf : r ≤ 1 / 2
        · have h1r_ge : 1 / 2 ≤ 1 - r := by linarith
          have hinv : (1 - r) ^ (-1 / 2 : ℝ) ≤ 2 := by
            rw [hneg, Real.rpow_neg h1r.le, ← Real.sqrt_eq_rpow,
              inv_le_comm₀ (Real.sqrt_pos.mpr h1r) two_pos]
            calc (2 : ℝ)⁻¹ = Real.sqrt ((1 / 2 : ℝ) ^ 2) := by
                  rw [Real.sqrt_sq (by norm_num)]; norm_num
              _ ≤ Real.sqrt (1 - r) := Real.sqrt_le_sqrt (by linarith)
          calc
            1 / (r ^ (1 / 2 : ℝ) * (1 - r) ^ (1 / 2 : ℝ))
              = r ^ (-1 / 2 : ℝ) * (1 - r) ^ (-1 / 2 : ℝ) := by
                rw [one_div, mul_inv, hneg, Real.rpow_neg hr0.le, Real.rpow_neg h1r.le]
            _ ≤ r ^ (-1 / 2 : ℝ) * 2 := by gcongr
            _ ≤ 2 * (r ^ (-1 / 2 : ℝ) + (1 - r) ^ (-1 / 2 : ℝ)) := by
                have := Real.rpow_nonneg h1r.le (-1 / 2 : ℝ)
                linarith
        · have hr_ge : 1 / 2 ≤ r := by linarith
          have hinv : r ^ (-1 / 2 : ℝ) ≤ 2 := by
            rw [hneg, Real.rpow_neg hr0.le, ← Real.sqrt_eq_rpow,
              inv_le_comm₀ (Real.sqrt_pos.mpr hr0) two_pos]
            calc (2 : ℝ)⁻¹ = Real.sqrt ((1 / 2 : ℝ) ^ 2) := by
                  rw [Real.sqrt_sq (by norm_num)]; norm_num
              _ ≤ Real.sqrt r := Real.sqrt_le_sqrt (by linarith)
          calc
            1 / (r ^ (1 / 2 : ℝ) * (1 - r) ^ (1 / 2 : ℝ))
              = r ^ (-1 / 2 : ℝ) * (1 - r) ^ (-1 / 2 : ℝ) := by
                rw [one_div, mul_inv, hneg, Real.rpow_neg hr0.le, Real.rpow_neg h1r.le]
            _ ≤ 2 * (1 - r) ^ (-1 / 2 : ℝ) := by gcongr
            _ ≤ 2 * (r ^ (-1 / 2 : ℝ) + (1 - r) ^ (-1 / 2 : ℝ)) := by
                have := Real.rpow_nonneg hr0.le (-1 / 2 : ℝ)
                linarith
      calc
        (r * (1 - r + lam * r) ^ 2) ^ n / (Real.pi * Real.sqrt (r * (1 - r)))
          = (r * (1 - r + lam * r) ^ 2) ^ n / Real.pi * (1 / Real.sqrt (r * (1 - r))) := by ring
        _ ≤ ((1 + |lam|) ^ 2) ^ n / Real.pi * (2 * (r ^ (-1 / 2 : ℝ) + (1 - r) ^ (-1 / 2 : ℝ))) := by
            gcongr
        _ = |C_bnd * (r ^ (-1 / 2 : ℝ) + (1 - r) ^ (-1 / 2 : ℝ))| := by
            rw [abs_of_nonneg (mul_nonneg hC_nn
              (add_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg h1r.le _)))]
            dsimp [C_bnd]; ring
  have h_sub : ∀ ε ∈ Ioo (0 : ℝ) (Real.pi / 4),
      (∫ r in (Real.sin ε ^ 2)..(Real.sin (Real.pi / 2 - ε) ^ 2), F r) =
        (2 / Real.pi) * ∫ θ in ε..(Real.pi / 2 - ε),
          (Real.sin θ ^ 2 * (Real.cos θ ^ 2 + lam * Real.sin θ ^ 2) ^ 2) ^ n := by
    intro ε hε
    have hab : ε ≤ Real.pi / 2 - ε := by linarith [hε.2]
    have hsin_pos : ∀ θ ∈ Icc ε (Real.pi / 2 - ε), 0 < Real.sin θ := fun θ hθ ↦
      Real.sin_pos_of_pos_of_lt_pi (hε.1.trans_le hθ.1) (by linarith [hθ.2, hε.1, Real.pi_pos])
    have hcos_pos : ∀ θ ∈ Icc ε (Real.pi / 2 - ε), 0 < Real.cos θ := fun θ hθ ↦
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.1, hθ.1, Real.pi_pos], by linarith [hε.1, hθ.2]⟩
    have hg_cont : ContinuousOn F ((fun θ ↦ Real.sin θ ^ 2) '' uIcc ε (Real.pi / 2 - ε)) := by
      rintro r ⟨θ, hθ, rfl⟩
      rw [uIcc_of_le hab] at hθ
      have hs := hsin_pos θ hθ
      have hc := hcos_pos θ hθ
      have hden_pos : 0 < Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) := by
        rw [show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by linarith [Real.cos_sq_add_sin_sq θ]]
        positivity
      have hF_cont : ContinuousAt F (Real.sin θ ^ 2) := by
        dsimp [F]
        have h1 : Continuous (fun r : ℝ ↦ (r * (1 - r + lam * r) ^ 2) ^ n) :=
          (continuous_id.mul (((continuous_const.sub continuous_id).add
            (continuous_const.mul continuous_id)).pow 2)).pow n
        have h2 : Continuous (fun r : ℝ ↦ Real.pi * Real.sqrt (r * (1 - r))) :=
          continuous_const.mul ((continuous_id.mul (continuous_const.sub continuous_id)).sqrt)
        exact h1.continuousAt.div h2.continuousAt (mul_pos Real.pi_pos (Real.sqrt_pos.mpr hden_pos)).ne'
      exact hF_cont.continuousWithinAt
    have hcov := intervalIntegral.integral_comp_mul_deriv'
      (f' := fun θ ↦ 2 * Real.sin θ * Real.cos θ)
      (fun θ _ ↦ ((Real.hasDerivAt_sin θ).pow 2).congr_deriv (by
        simp only [Nat.cast_ofNat]; ring))
      ((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos).continuousOn hg_cont
    simp only [Function.comp_def, Pi.pow_apply] at hcov
    rw [← hcov, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hab] at hθ
    have hs := hsin_pos θ hθ
    have hc := hcos_pos θ hθ
    have h1s : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq θ]
    dsimp [Function.comp_def, F]
    rw [h1s, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le, Real.sqrt_sq hc.le]
    field_simp [Real.pi_ne_zero, hs.ne', hc.ne']
  have h_lhs_tend : Tendsto (fun ε : ℝ ↦
        ∫ r in (Real.sin ε ^ 2)..(Real.sin (Real.pi / 2 - ε) ^ 2), F r)
      (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..1, F r)) := by
    have hcont_I : ContinuousOn (fun b : ℝ ↦ ∫ r in (0 : ℝ)..b, F r) (Icc 0 1) := by
      simpa [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval' hF_int (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
    have h_split : ∀ ε ∈ Ioo (0 : ℝ) (Real.pi / 4),
        (∫ r in (Real.sin ε ^ 2)..(Real.sin (Real.pi / 2 - ε) ^ 2), F r) =
          (∫ r in (0 : ℝ)..(Real.sin (Real.pi / 2 - ε) ^ 2), F r) -
            (∫ r in (0 : ℝ)..(Real.sin ε ^ 2), F r) := fun ε hε ↦ by
      have ha : Real.sin ε ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
      have hb : Real.sin (Real.pi / 2 - ε) ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
      have ha_le_hb : Real.sin ε ^ 2 ≤ Real.sin (Real.pi / 2 - ε) ^ 2 := by
        have h1 : 0 ≤ Real.sin ε :=
          Real.sin_nonneg_of_mem_Icc ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩
        have h2 : Real.sin ε ≤ Real.sin (Real.pi / 2 - ε) :=
          Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [hε.1, Real.pi_pos], by linarith [hε.2, Real.pi_pos]⟩
            ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩
            (by linarith [hε.2])
        exact sq_le_sq' (by linarith) h2
      have hi1 := hF_int.mono_set (by
        rw [uIcc_of_le ha.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl ha.2)
      have hi2 := hF_int.mono_set (by
        rw [uIcc_of_le ha_le_hb, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha.1 hb.2)
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have h_lim_b : Tendsto (fun ε : ℝ ↦ ∫ r in (0 : ℝ)..(Real.sin (Real.pi / 2 - ε) ^ 2), F r)
        (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..1, F r)) := by
      have h_tend_pt : Tendsto (fun ε : ℝ ↦ Real.sin (Real.pi / 2 - ε) ^ 2) (𝓝[>] 0) (𝓝[Icc 0 1] 1) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun ε ↦ ⟨sq_nonneg _, Real.sin_sq_le_one _⟩⟩
        have hcont : Continuous (fun ε : ℝ ↦ Real.sin (Real.pi / 2 - ε) ^ 2) :=
          (Real.continuous_sin.comp (continuous_const.sub continuous_id)).pow 2
        have hval : Real.sin (Real.pi / 2 - 0) ^ 2 = 1 := by simp
        simpa [hval] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact (hcont_I 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp h_tend_pt
    have h_lim_a : Tendsto (fun ε : ℝ ↦ ∫ r in (0 : ℝ)..(Real.sin ε ^ 2), F r)
        (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..0, F r)) := by
      have h_tend_pt : Tendsto (fun ε : ℝ ↦ Real.sin ε ^ 2) (𝓝[>] 0) (𝓝[Icc 0 1] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun ε ↦ ⟨sq_nonneg _, Real.sin_sq_le_one _⟩⟩
        have hcont : Continuous (fun ε : ℝ ↦ Real.sin ε ^ 2) := Real.continuous_sin.pow 2
        have hval : Real.sin 0 ^ 2 = 0 := by simp
        simpa [hval] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact (hcont_I 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp h_tend_pt
    simp only [intervalIntegral.integral_same] at h_lim_a
    have hev : (fun ε : ℝ ↦ ∫ r in (Real.sin ε ^ 2)..(Real.sin (Real.pi / 2 - ε) ^ 2), F r) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ (∫ r in (0 : ℝ)..(Real.sin (Real.pi / 2 - ε) ^ 2), F r) -
          (∫ r in (0 : ℝ)..(Real.sin ε ^ 2), F r) := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε hε
      exact h_split ε hε
    simpa only [sub_zero] using (h_lim_b.sub h_lim_a).congr' hev.symm
  have h_rhs_tend : Tendsto (fun ε : ℝ ↦ (2 / Real.pi) * ∫ θ in ε..(Real.pi / 2 - ε),
        (Real.sin θ ^ 2 * (Real.cos θ ^ 2 + lam * Real.sin θ ^ 2) ^ 2) ^ n)
      (𝓝[>] 0)
      (𝓝 ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.sin θ ^ 2 * (Real.cos θ ^ 2 + lam * Real.sin θ ^ 2) ^ 2) ^ n)) := by
    let G : ℝ → ℝ := fun θ ↦ (Real.sin θ ^ 2 * (Real.cos θ ^ 2 + lam * Real.sin θ ^ 2) ^ 2) ^ n
    have hG_int : Continuous G :=
      ((Real.continuous_sin.pow 2).mul (((Real.continuous_cos.pow 2).add
        (continuous_const.mul (Real.continuous_sin.pow 2))).pow 2)).pow n
    have h_prim : Continuous (fun b : ℝ ↦ ∫ θ in (0 : ℝ)..b, G θ) :=
      intervalIntegral.continuous_primitive (fun _ _ ↦ hG_int.intervalIntegrable _ _) 0
    have h_diff : ∀ ε : ℝ, (∫ θ in ε..(Real.pi / 2 - ε), G θ) =
        (∫ θ in (0 : ℝ)..(Real.pi / 2 - ε), G θ) - (∫ θ in (0 : ℝ)..ε, G θ) := fun ε ↦ by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hG_int.intervalIntegrable (μ := volume) 0 ε)
        (hG_int.intervalIntegrable (μ := volume) ε (Real.pi / 2 - ε))
      exact eq_sub_of_add_eq' h1
    have h_rew : (fun ε : ℝ ↦ (2 / Real.pi) * ∫ θ in ε..(Real.pi / 2 - ε),
          (Real.sin θ ^ 2 * (Real.cos θ ^ 2 + lam * Real.sin θ ^ 2) ^ 2) ^ n) =
        fun ε : ℝ ↦ (2 / Real.pi) *
          ((∫ θ in (0 : ℝ)..(Real.pi / 2 - ε), G θ) - (∫ θ in (0 : ℝ)..ε, G θ)) :=
      funext fun ε ↦ by dsimp [G]; rw [h_diff ε]
    rw [h_rew]
    have h1 : Tendsto (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2 - ε), G θ) (𝓝[>] 0)
        (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 2), G θ)) := by
      have hsub : Tendsto (fun ε : ℝ ↦ Real.pi / 2 - ε) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
        have hcont : Continuous (fun ε : ℝ ↦ Real.pi / 2 - ε) := continuous_const.sub continuous_id
        simpa only [sub_zero] using
          (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      exact (h_prim.continuousAt (x := Real.pi / 2)).tendsto.comp hsub
    have h2 : Tendsto (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..ε, G θ) (𝓝[>] 0) (𝓝 0) := by
      simpa only [intervalIntegral.integral_same] using
        (h_prim.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using (tendsto_const_nhds (x := 2 / Real.pi)).mul (h1.sub h2)
  have hev : (fun ε : ℝ ↦ ∫ r in (Real.sin ε ^ 2)..(Real.sin (Real.pi / 2 - ε) ^ 2), F r) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ (2 / Real.pi) * ∫ θ in ε..(Real.pi / 2 - ε),
        (Real.sin θ ^ 2 * (Real.cos θ ^ 2 + lam * Real.sin θ ^ 2) ^ 2) ^ n := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε hε
    exact h_sub ε hε
  exact tendsto_nhds_unique (h_lhs_tend.congr' hev) h_rhs_tend |>.symm

/-- `a_coeff lam 0 n > 0` for all `lam : ℝ` and `n : ℕ`. -/
lemma a_coeff_zero_pos (lam : ℝ) (n : ℕ) : 0 < a_coeff lam 0 n := by
  rw [a_coeff_zero_eq_trig]
  have h1 : 0 < ((3 * n).choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h2 : 0 < ((2 * n).choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h_int : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (Real.sin θ ^ 2 * (Real.cos θ ^ 2 + lam * Real.sin θ ^ 2) ^ 2) ^ n := by
    have hcont : ContinuousOn (fun θ : ℝ ↦
        (Real.sin θ ^ 2 * (Real.cos θ ^ 2 + lam * Real.sin θ ^ 2) ^ 2) ^ n)
        (Icc 0 (Real.pi / 2)) :=
      (((Real.continuous_sin.pow 2).mul (((Real.continuous_cos.pow 2).add
        (continuous_const.mul (Real.continuous_sin.pow 2))).pow 2)).pow n).continuousOn
    have hnn : ∀ θ ∈ Icc 0 (Real.pi / 2),
        0 ≤ (Real.sin θ ^ 2 * (Real.cos θ ^ 2 + lam * Real.sin θ ^ 2) ^ 2) ^ n := fun θ _ ↦
      pow_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) n
    by_cases hlam : lam = -1
    · refine intervalIntegral.integral_pos (half_pos Real.pi_pos) hcont
        (fun θ hθ ↦ hnn θ (Ioc_subset_Icc_self hθ)) ⟨Real.pi / 6, ?_, ?_⟩
      · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
      · have hs : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
        have hc : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
          have := Real.cos_sq_add_sin_sq (Real.pi / 6); rw [hs] at this; linarith
        rw [hlam, hc, hs]
        norm_num
    · refine intervalIntegral.integral_pos (half_pos Real.pi_pos) hcont
        (fun θ hθ ↦ hnn θ (Ioc_subset_Icc_self hθ)) ⟨Real.pi / 4, ?_, ?_⟩
      · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
      · have hs : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
          rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have hc : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
          rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        rw [hc, hs]
        have hnz : (1 / 2 : ℝ) + lam * (1 / 2) ≠ 0 := fun h ↦ hlam (by linarith)
        have hsq : 0 < ((1 / 2 : ℝ) + lam * (1 / 2)) ^ 2 := sq_pos_of_ne_zero hnz
        positivity
  positivity

/-- Log-convexity of `a_{0,n}` (`a_{n+1}^2 ≤ a_n a_{n+2}`), proved via Cauchy--Schwarz and the
increasing prefactor ratio `3(3n+2)(3n+1)/(2n+1)^2`. -/
lemma a_coeff_zero_log_convex (lam : ℝ) (n : ℕ) :
    a_coeff lam 0 (n + 1) ^ 2 ≤ a_coeff lam 0 n * a_coeff lam 0 (n + 2) := by
  let w : ℝ → ℝ := fun θ ↦ Real.sin θ ^ 2 * (Real.cos θ ^ 2 + lam * Real.sin θ ^ 2) ^ 2
  have hw_nn : ∀ θ : ℝ, 0 ≤ w θ := fun θ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  let J : ℕ → ℝ := fun k ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ ^ k
  have hCS : J (n + 1) ^ 2 ≤ J n * J (n + 2) := by
    let f : ℝ → ℝ := fun θ ↦ Real.sqrt (w θ ^ n)
    let g : ℝ → ℝ := fun θ ↦ Real.sqrt (w θ ^ (n + 2))
    have hf : ContinuousOn f (Icc 0 (Real.pi / 2)) :=
      ((((Real.continuous_sin.pow 2).mul (((Real.continuous_cos.pow 2).add
        (continuous_const.mul (Real.continuous_sin.pow 2))).pow 2)).pow n).sqrt).continuousOn
    have hg : ContinuousOn g (Icc 0 (Real.pi / 2)) :=
      ((((Real.continuous_sin.pow 2).mul (((Real.continuous_cos.pow 2).add
        (continuous_const.mul (Real.continuous_sin.pow 2))).pow 2)).pow (n + 2)).sqrt).continuousOn
    have hcs := intervalIntegral_mul_sq_le_sq_mul_sq (half_pos Real.pi_pos).le hf hg
    have hfg : (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ * g θ) = J (n + 1) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp [f, g]
      rw [← Real.sqrt_mul (pow_nonneg (hw_nn θ) n), ← pow_add,
        show n + (n + 2) = 2 * (n + 1) by omega, pow_mul', Real.sqrt_sq (pow_nonneg (hw_nn θ) (n + 1))]
    have hf2 : (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ ^ 2) = J n := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      exact Real.sq_sqrt (pow_nonneg (hw_nn θ) n)
    have hg2 : (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ ^ 2) = J (n + 2) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      exact Real.sq_sqrt (pow_nonneg (hw_nn θ) (n + 2))
    rwa [hfg, hf2, hg2] at hcs
  let P : ℕ → ℝ := fun k ↦ ((3 * k).choose k : ℝ) * 4 ^ k / ((2 * k).choose k : ℝ)
  have hP_pos : ∀ k : ℕ, 0 < P k := fun k ↦ by
    dsimp [P]
    have h1 : 0 < ((3 * k).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h2 : 0 < ((2 * k).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    positivity
  have hP_ratio : ∀ m : ℕ,
      P (m + 1) / P m = 3 * (3 * (m : ℝ) + 2) * (3 * m + 1) / (2 * m + 1) ^ 2 := by
    intro m
    have h_3n : ((3 * (m + 1)).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) *
        ((2 * m + 1 : ℕ) : ℝ) =
        ((3 * m + 3 : ℕ) : ℝ) * ((3 * m + 2 : ℕ) : ℝ) * ((3 * m + 1 : ℕ) : ℝ) * ((3 * m).choose m : ℝ) := by
      have hL := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 3 * (m + 1))
      have hR := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 3 * m)
      rw [show 3 * (m + 1) - (m + 1) = (2 * m + 2) by omega] at hL
      rw [show 3 * m - m = 2 * m by omega] at hR
      have hnat : (3 * (m + 1)).choose (m + 1) * (m + 1) * (2 * m + 2) * (2 * m + 1) *
          (m ! * (2 * m)!) =
          (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (3 * m).choose m * (m ! * (2 * m)!) := by
        calc
          (3 * (m + 1)).choose (m + 1) * (m + 1) * (2 * m + 2) * (2 * m + 1) * (m ! * (2 * m)!)
            = (3 * (m + 1)).choose (m + 1) * ((m + 1) * m !) *
                ((2 * m + 2) * (2 * m + 1) * (2 * m)!) := by ring
          _ = (3 * (m + 1)).choose (m + 1) * (m + 1)! * (2 * m + 2)! := by
              rw [← Nat.factorial_succ m,
                show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 1),
                show 2 * m + 1 = (2 * m) + 1 by omega, Nat.factorial_succ (2 * m)]
              ring
          _ = (3 * m + 3)! := by rw [show 3 * m + 3 = 3 * (m + 1) by omega, hL]
          _ = (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (3 * m)! := by
              rw [show 3 * m + 3 = (3 * m + 2) + 1 by omega, Nat.factorial_succ,
                show 3 * m + 2 = (3 * m + 1) + 1 by omega, Nat.factorial_succ,
                show 3 * m + 1 = (3 * m) + 1 by omega, Nat.factorial_succ]
              ring
          _ = (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * ((3 * m).choose m * m ! * (2 * m)!) := by
              rw [hR]
          _ = _ := by ring
      have hne : m ! * (2 * m)! ≠ 0 := mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
      exact_mod_cast Nat.mul_right_cancel (Nat.pos_of_ne_zero hne) hnat
    have h_2n : ((2 * (m + 1)).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 =
        ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ) := by
      have hL := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 2 * (m + 1))
      have hR := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
      rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at hL
      rw [show 2 * m - m = m by omega] at hR
      have hnat : (2 * (m + 1)).choose (m + 1) * (m + 1) ^ 2 * (m ! * m !) =
          (2 * m + 2) * (2 * m + 1) * (2 * m).choose m * (m ! * m !) := by
        calc
          (2 * (m + 1)).choose (m + 1) * (m + 1) ^ 2 * (m ! * m !)
            = (2 * (m + 1)).choose (m + 1) * ((m + 1) * m !) * ((m + 1) * m !) := by ring
          _ = (2 * (m + 1)).choose (m + 1) * (m + 1)! * (m + 1)! := by rw [← Nat.factorial_succ m]
          _ = (2 * m + 2)! := by rw [show 2 * m + 2 = 2 * (m + 1) by omega, hL]
          _ = (2 * m + 2) * (2 * m + 1) * (2 * m)! := by
              rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ,
                show 2 * m + 1 = (2 * m) + 1 by omega, Nat.factorial_succ]
              ring
          _ = (2 * m + 2) * (2 * m + 1) * ((2 * m).choose m * m ! * m !) := by rw [hR]
          _ = _ := by ring
      have hne : m ! * m ! ≠ 0 := mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
      exact_mod_cast Nat.mul_right_cancel (Nat.pos_of_ne_zero hne) hnat
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    have hc3 : ((3 * m).choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hc2 : ((2 * m).choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hc2s : ((2 * (m + 1)).choose (m + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have h3n' : ((3 * (m + 1)).choose (m + 1) : ℝ) =
        3 * (3 * (m : ℝ) + 2) * (3 * m + 1) * ((3 * m).choose m : ℝ) /
          (2 * ((m : ℝ) + 1) * (2 * m + 1)) := by
      push_cast at h_3n
      rw [eq_div_iff (by positivity)]
      apply mul_right_cancel₀ hm1
      linear_combination h_3n
    have h2n' : ((2 * (m + 1)).choose (m + 1) : ℝ) =
        2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) / ((m : ℝ) + 1) := by
      push_cast at h_2n
      rw [eq_div_iff hm1]
      apply mul_right_cancel₀ hm1
      linear_combination h_2n
    dsimp only [P]
    rw [h3n', h2n', pow_succ (4 : ℝ) m]
    field_simp [hm1, h2m1, hc3, hc2]
    ring
  have hP_mono : P (n + 1) / P n ≤ P (n + 2) / P (n + 1) := by
    rw [hP_ratio n, hP_ratio (n + 1)]
    have hd1 : (0 : ℝ) < (2 * (n : ℝ) + 1) ^ 2 := by positivity
    have hd2 : (0 : ℝ) < (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by positivity
    rw [div_le_div_iff₀ hd1 hd2]
    push_cast
    have hdiff :
        3 * (3 * ((n : ℝ) + 1) + 2) * (3 * ((n : ℝ) + 1) + 1) * (2 * (n : ℝ) + 1) ^ 2 -
          3 * (3 * (n : ℝ) + 2) * (3 * (n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1) ^ 2 =
        6 * (n : ℝ) + 6 := by ring
    linarith [show 0 ≤ 6 * (n : ℝ) + 6 by positivity]
  have hP_sq : P (n + 1) ^ 2 ≤ P n * P (n + 2) := by
    have := (div_le_div_iff₀ (hP_pos n) (hP_pos (n + 1))).mp hP_mono
    linarith
  have ha_eq : ∀ k : ℕ, a_coeff lam 0 k = P k * (2 / Real.pi) * J k := fun k ↦
    a_coeff_zero_eq_trig lam k
  rw [ha_eq n, ha_eq (n + 1), ha_eq (n + 2)]
  have hJ_nn : ∀ k : ℕ, 0 ≤ J k := fun k ↦
    intervalIntegral.integral_nonneg (half_pos Real.pi_pos).le fun θ _ ↦ pow_nonneg (hw_nn θ) k
  have hpi2 : 0 ≤ (2 / Real.pi) ^ 2 := by positivity
  calc
    (P (n + 1) * (2 / Real.pi) * J (n + 1)) ^ 2
      = (2 / Real.pi) ^ 2 * (P (n + 1) ^ 2 * J (n + 1) ^ 2) := by ring
    _ ≤ (2 / Real.pi) ^ 2 * ((P n * P (n + 2)) * (J n * J (n + 2))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hP_sq hCS (sq_nonneg _) (mul_nonneg (hP_pos n).le (hP_pos (n + 2)).le)) hpi2
    _ = (P n * (2 / Real.pi) * J n) * (P (n + 2) * (2 / Real.pi) * J (n + 2)) := by ring

/-- Summability of `k`-th formal derivative series on `[0, R)`. -/
private lemma summable_descFactorial_pow {a : ℕ → ℝ} {R r : ℝ} (hr0 : 0 < r) (hrR : r < R)
    (hsum : ∀ r' : ℝ, 0 < r' → r' < R → Summable (fun n : ℕ ↦ |a n| * r' ^ n))
    (k : ℕ) :
    Summable (fun n : ℕ ↦ ((n + k).descFactorial k : ℝ) * |a (n + k)| * r ^ n) := by
  let r' : ℝ := (r + R) / 2
  have hr'_pos : 0 < r' := by dsimp [r']; linarith
  have hr'_lt : r' < R := by dsimp [r']; linarith
  have hr_lt_r' : r < r' := by dsimp [r']; linarith
  have hsum_r' := hsum r' hr'_pos hr'_lt
  have htend : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ k * (r / r') ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one k (by positivity) ((div_lt_one hr'_pos).mpr hr_lt_r')
  have htend_shift : Tendsto (fun n : ℕ ↦ ((n + k : ℕ) : ℝ) ^ k * (r / r') ^ (n + k)) atTop (𝓝 0) :=
    htend.comp (tendsto_add_atTop_nat k)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_shift) 1 one_pos
  have hsum_shift : Summable (fun n : ℕ ↦ |a (n + k)| * r' ^ (n + k)) :=
    (summable_nat_add_iff k).mpr hsum_r'
  have h_bound := hsum_shift.mul_left (1 / r ^ k)
  rw [← summable_nat_add_iff N] at h_bound ⊢
  refine h_bound.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hNk := hN (n + N) (Nat.le_add_left N n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNk
  have hdesc : ((n + N + k).descFactorial k : ℝ) ≤ ((n + N + k : ℕ) : ℝ) ^ k := by
    exact_mod_cast Nat.descFactorial_le_pow (n + N + k) k
  have hpow_le : ((n + N + k).descFactorial k : ℝ) * (r / r') ^ (n + N + k) ≤ 1 := by
    calc
      ((n + N + k).descFactorial k : ℝ) * (r / r') ^ (n + N + k)
        ≤ ((n + N + k : ℕ) : ℝ) ^ k * (r / r') ^ (n + N + k) := by gcongr
      _ ≤ 1 := hNk.le
  have hr_eq : r ^ (n + N) = (r / r') ^ (n + N + k) * r' ^ (n + N + k) / r ^ k := by
    rw [div_pow, pow_add r' (n + N) k, pow_add r (n + N) k]
    field_simp [hr'_pos.ne', hr0.ne']
  calc
    ((n + N + k).descFactorial k : ℝ) * |a (n + N + k)| * r ^ (n + N)
      = (1 / r ^ k) * (|a (n + N + k)| * r' ^ (n + N + k)) *
          (((n + N + k).descFactorial k : ℝ) * (r / r') ^ (n + N + k)) := by
          rw [hr_eq]; ring
    _ ≤ (1 / r ^ k) * (|a (n + N + k)| * r' ^ (n + N + k)) * 1 := by gcongr
    _ = 1 / r ^ k * (|a (n + N + k)| * r' ^ (n + N + k)) := mul_one _

/-- Term-by-term `m`-th derivative of a real power series on `(-R, R)`. -/
lemma powerSeries_iteratedDeriv_hasSum {a : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ r : ℝ, 0 < r → r < R → Summable (fun n : ℕ ↦ |a n| * r ^ n))
    (m : ℕ) {x : ℝ} (hx : |x| < R) :
    HasSum (fun n : ℕ ↦ ((n + m).descFactorial m : ℝ) * a (n + m) * x ^ n)
      (iteratedDeriv m (fun y ↦ ∑' n : ℕ, a n * y ^ n) x) := by
  induction m generalizing x with
  | zero =>
    simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul, add_zero, iteratedDeriv_zero]
    let r : ℝ := (|x| + R) / 2
    have hr0 : 0 < r := by dsimp [r]; linarith [abs_nonneg x]
    have hrR : r < R := by dsimp [r]; linarith
    have hs : Summable (fun n : ℕ ↦ a n * x ^ n) := by
      refine Summable.of_norm_bounded (g := fun n ↦ |a n| * r ^ n) (hsum r hr0 hrR) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (by dsimp [r]; linarith) n)
        (abs_nonneg _)
    exact hs.hasSum
  | succ m ih =>
    let r : ℝ := (|x| + R) / 2
    have hr0 : 0 < r := by dsimp [r]; linarith [abs_nonneg x]
    have hrR : r < R := by dsimp [r]; linarith
    have hx_ball : x ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; dsimp [r]; linarith
    let b : ℕ → ℝ := fun n ↦ ((n + m).descFactorial m : ℝ) * a (n + m)
    have hb_sum : ∀ y ∈ Metric.ball (0 : ℝ) r,
        Summable (fun n : ℕ ↦ b n * y ^ n) ∧
        iteratedDeriv m (fun z ↦ ∑' n : ℕ, a n * z ^ n) y = ∑' n : ℕ, b n * y ^ n := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      have h_ih := ih (hy.trans hrR)
      exact ⟨h_ih.summable, h_ih.tsum_eq.symm⟩
    let u : ℕ → ℝ := fun n ↦ (n : ℝ) * |b n| * r ^ (n - 1)
    have hu_sum : Summable u := by
      have h_desc := summable_descFactorial_pow hr0 hrR hsum (m + 1)
      rw [← summable_nat_add_iff (f := u) 1]
      refine h_desc.congr fun k ↦ ?_
      dsimp [u, b]
      rw [show k + (m + 1) - m = k + 1 by omega, show k + (m + 1) = k + 1 + m by omega]
      push_cast
      rw [abs_mul, abs_of_nonneg (a := ((k + 1 + m).descFactorial m : ℝ)) (Nat.cast_nonneg _)]
      ring
    have hf_unif : TendstoUniformlyOn
        (fun N y ↦ ∑ n ∈ Finset.range N, (n : ℝ) * b n * y ^ (n - 1))
        (fun y ↦ ∑' n : ℕ, (n : ℝ) * b n * y ^ (n - 1)) atTop (Metric.ball (0 : ℝ) r) := by
      refine tendstoUniformlyOn_tsum_nat hu_sum fun n y hy ↦ ?_
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg n)]
      dsimp [u]
      gcongr
    have h_deriv : HasDerivAt (fun y ↦ ∑' n : ℕ, b n * y ^ n)
        (∑' n : ℕ, (n : ℝ) * b n * x ^ (n - 1)) x := by
      refine hasDerivAt_of_tendstoUniformlyOn (f := fun N y ↦ ∑ n ∈ Finset.range N, b n * y ^ n)
        Metric.isOpen_ball hf_unif ?_ ?_ hx_ball
      · refine Filter.Eventually.of_forall fun N y _ ↦ ?_
        have hterm : ∀ n ∈ Finset.range N,
            HasDerivAt (fun z : ℝ ↦ b n * z ^ n) ((n : ℝ) * b n * y ^ (n - 1)) y := fun n _ ↦ by
          have hd := (hasDerivAt_pow n y).const_mul (b n)
          refine hd.congr_deriv ?_
          ring
        simpa [Finset.sum_fn] using HasDerivAt.sum hterm
      · intro y hy
        exact (hb_sum y hy).1.hasSum.tendsto_sum_nat
    have hev : iteratedDeriv m (fun z ↦ ∑' n : ℕ, a n * z ^ n) =ᶠ[𝓝 x]
        fun y ↦ ∑' n : ℕ, b n * y ^ n := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with y hy
      exact (hb_sum y hy).2
    have h_step : iteratedDeriv (m + 1) (fun z ↦ ∑' n : ℕ, a n * z ^ n) x =
        ∑' n : ℕ, (n : ℝ) * b n * x ^ (n - 1) := by
      rw [iteratedDeriv_succ, hev.deriv_eq, h_deriv.deriv]
    rw [h_step]
    have h_sum_deriv : Summable (fun n : ℕ ↦ (n : ℝ) * b n * x ^ (n - 1)) := by
      refine Summable.of_norm_bounded (g := u) hu_sum fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg n)]
      dsimp [u]
      gcongr
      exact (Metric.mem_ball.mp hx_ball |> fun h ↦ by simpa [Real.norm_eq_abs] using h.le)
    have h_reidx : (∑' n : ℕ, (n : ℝ) * b n * x ^ (n - 1)) =
        ∑' n : ℕ, ((n + (m + 1)).descFactorial (m + 1) : ℝ) * a (n + (m + 1)) * x ^ n := by
      rw [h_sum_deriv.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      refine tsum_congr fun n ↦ ?_
      have hnat : (n + 1) * (n + 1 + m).descFactorial m = (n + (m + 1)).descFactorial (m + 1) := by
        have hs := Nat.descFactorial_succ (n + 1 + m) m
        rw [show n + 1 + m - m = n + 1 by omega] at hs
        simpa [Nat.add_assoc, Nat.add_comm 1 m] using hs.symm
      have hcast : ((n + 1 : ℕ) : ℝ) * ((n + 1 + m).descFactorial m : ℝ) =
          ((n + (m + 1)).descFactorial (m + 1) : ℝ) := by exact_mod_cast hnat
      dsimp [b]
      rw [← mul_assoc, hcast, show n + 1 + m = n + (m + 1) by omega, Nat.descFactorial_succ]
    rw [h_reidx]
    exact ((summable_nat_add_iff 1).mpr h_sum_deriv).congr (fun n ↦ by
      have hnat : (n + 1) * (n + 1 + m).descFactorial m = (n + (m + 1)).descFactorial (m + 1) := by
        have hs := Nat.descFactorial_succ (n + 1 + m) m
        rw [show n + 1 + m - m = n + 1 by omega] at hs
        simpa [Nat.add_assoc, Nat.add_comm 1 m] using hs.symm
      have hcast : ((n + 1 : ℕ) : ℝ) * ((n + 1 + m).descFactorial m : ℝ) =
          ((n + (m + 1)).descFactorial (m + 1) : ℝ) := by exact_mod_cast hnat
      dsimp [b]
      rw [← mul_assoc, hcast, show n + 1 + m = n + (m + 1) by omega, Nat.descFactorial_succ]) |>.hasSum

/-- Pringsheim-type real convergence: `T_ext lam 0 v = ∑' n, a_{0,n} v^n` on `[0, h_bnd lam)`. -/
lemma T_ext_zero_hasSum (lam : ℝ) {v : ℝ} (hv : v ∈ Ico 0 (h_bnd lam)) :
    HasSum (fun n : ℕ ↦ a_coeff lam 0 n * v ^ n) (T_ext lam 0 v) := by
  let S : Set ℝ := {R : ℝ | 0 ≤ R ∧ R ≤ h_bnd lam ∧ Summable (fun n : ℕ ↦ a_coeff lam 0 n * R ^ n)}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, (h_bnd_pos lam).le, by
    refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [hn]⟩
  have hS_bdd : BddAbove S := ⟨h_bnd lam, fun _ h ↦ h.2.1⟩
  let R0 : ℝ := sSup S
  obtain ⟨r_init, hr_init_pos, hr_init_fps⟩ :
      ∃ r0 : ℝ, 0 < r0 ∧ ∀ x : ℝ, |x| < r0 →
        HasSum (fun n : ℕ ↦ a_coeff lam 0 n * x ^ n) (T_ext lam 0 x) := by
    obtain ⟨r_rad, hr_ball⟩ := hasFPowerSeriesAt_T_ext_zero lam 0
    obtain ⟨r', hr'0, hr'R⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr_ball.r_pos
    have hr'_pos : (0 : ℝ) < (r' : ℝ) := NNReal.coe_pos.mp (ENNReal.coe_pos.mp hr'0)
    refine ⟨(r' : ℝ), hr'_pos, fun x hx ↦ ?_⟩
    have hball : x ∈ Metric.eball (0 : ℝ) r_rad := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
      exact ((ENNReal.ofReal_lt_ofReal_iff hr'_pos).mpr hx).trans (by
        rw [ENNReal.ofReal_coe_nnreal]; exact hr'R)
    have hs := hr_ball.hasSum hball
    rw [zero_add] at hs
    convert hs using 1
    ext n
    simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff, mul_comm]
  have hR0_pos : 0 < R0 := by
    let r1 : ℝ := min (r_init / 2) (h_bnd lam)
    have hr1_pos : 0 < r1 := lt_min (half_pos hr_init_pos) (h_bnd_pos lam)
    have hr1_mem : r1 ∈ S := ⟨hr1_pos.le, min_le_right _ _,
      (hr_init_fps r1 (by rw [abs_of_pos hr1_pos]; exact (min_le_left _ _).trans_lt (by linarith))).summable⟩
    exact lt_of_lt_of_le hr1_pos (le_csSup hS_bdd hr1_mem)
  have hR0_le : R0 ≤ h_bnd lam := csSup_le hS_ne fun _ h ↦ h.2.1
  have h_summ_lt : ∀ x : ℝ, |x| < R0 → Summable (fun n : ℕ ↦ a_coeff lam 0 n * x ^ n) := by
    intro x hx
    obtain ⟨R, hR_mem, hR_gt⟩ := exists_lt_of_lt_csSup hS_ne hx
    refine Summable.of_norm_bounded (g := fun n ↦ a_coeff lam 0 n * R ^ n) hR_mem.2.2 fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (a_coeff_zero_pos lam n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hR_gt.le n)
      (a_coeff_zero_pos lam n).le
  have h_abs_lt : ∀ r : ℝ, 0 < r → r < R0 → Summable (fun n : ℕ ↦ |a_coeff lam 0 n| * r ^ n) := by
    intro r hr0 hrR
    refine (h_summ_lt r (by rwa [abs_of_pos hr0])).congr fun n ↦ ?_
    rw [abs_of_pos (a_coeff_zero_pos lam n)]
  have h_eq_lt : ∀ x : ℝ, |x| < R0 →
      HasSum (fun n : ℕ ↦ a_coeff lam 0 n * x ^ n) (T_ext lam 0 x) := by
    intro x hx
    let q := FormalMultilinearSeries.ofScalars ℝ (a_coeff lam 0)
    let fsum : ℝ → ℝ := fun y ↦ ∑' n : ℕ, a_coeff lam 0 n * y ^ n
    have hq_rad_ge : ∀ r : ℝ, 0 < r → r < R0 → ENNReal.ofReal r ≤ q.radius := by
      intro r hr0 hrR
      let r_nn : ℝ≥0 := ⟨r, hr0.le⟩
      have hbound : Summable (fun n : ℕ ↦ ‖q n‖ * (r_nn : ℝ) ^ n) := by
        have hq_le : ∀ n : ℕ, ‖q n‖ ≤ |a_coeff lam 0 n| := fun n ↦ by
          refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun v ↦ ?_
          simp only [q, FormalMultilinearSeries.ofScalars, smul_apply,
            ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
          rw [List.prod_ofFn, Finset.abs_prod]
        exact (h_abs_lt r hr0 hrR).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
          mul_le_mul_of_nonneg_right (hq_le n) (pow_nonneg hr0.le n)
      have hr_coe : ENNReal.ofReal r = (r_nn : ℝ≥0∞) := @ENNReal.ofReal_coe_nnreal r_nn
      rw [hr_coe]
      exact q.le_radius_of_summable_norm hbound
    have hfsum_ana : AnalyticOnNhd ℝ fsum (Ioo (-R0) R0) := by
      intro y hy
      let u : ℝ := (|y| + R0) / 2
      have hu_pos : 0 < u := by dsimp [u]; linarith [abs_nonneg y]
      have hu_lt : u < R0 := by dsimp [u]; linarith [abs_lt.mpr hy]
      let u_nn : ℝ≥0 := ⟨u, hu_pos.le⟩
      have hu_rad : (u_nn : ℝ≥0∞) ≤ q.radius := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact hq_rad_ge u hu_pos hu_lt
      have hu_epos : (0 : ℝ≥0∞) < (u_nn : ℝ≥0∞) := ENNReal.coe_pos.mpr hu_pos
      have hfps := (q.hasFPowerSeriesOnBall (hu_epos.trans_le hu_rad)).mono hu_epos hu_rad
      have hy_ball : y ∈ Metric.eball (0 : ℝ) u_nn := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hu_pos).mpr (by dsimp [u]; linarith [abs_lt.mpr hy])
      have h_ana := hfps.analyticAt_of_mem hy_ball
      refine h_ana.congr ?_
      filter_upwards [Ioo_mem_nhds
        (by dsimp [u]; linarith [neg_le_abs y, abs_lt.mpr hy] : -u < y)
        (by dsimp [u]; linarith [le_abs_self y, abs_lt.mpr hy] : y < u)] with z hz
      have hz_ball : z ∈ Metric.eball (0 : ℝ) u_nn := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hu_pos).mpr (abs_lt.mpr hz)
      have hs := hfps.hasSum hz_ball
      rw [zero_add] at hs
      rw [← hs.tsum_eq]
      dsimp [fsum]
      refine tsum_congr fun n ↦ ?_
      simp [q, FormalMultilinearSeries.apply_eq_prod_smul_coeff, mul_comm]
    let m0 : ℝ := min r_init R0
    have hm0_pos : 0 < m0 := lt_min hr_init_pos hR0_pos
    have hT_ana : AnalyticOnNhd ℝ (T_ext lam 0) (Ioo (-m0) (h_bnd lam)) := by
      intro y hy
      rcases le_or_gt 0 y with hy0 | hy0
      · exact analyticAt_T_ext 0 ⟨hy0, hy.2⟩
      · have hy_init : |y| < r_init := by
          rw [abs_of_neg hy0]
          have : -m0 < y := hy.1
          linarith [min_le_left r_init R0]
        have hev : fsum =ᶠ[𝓝 y] T_ext lam 0 := by
          filter_upwards [Ioo_mem_nhds (by linarith [abs_lt.mp hy_init] : -r_init < y) hy0] with z hz
          exact (hr_init_fps z (abs_lt.mpr ⟨hz.1, hz.2.trans (by linarith [hr_init_pos])⟩)).tsum_eq
        exact (hfsum_ana y ⟨by linarith [hy.1, min_le_right r_init R0], hy0.trans hR0_pos⟩).congr hev
    have hU_pre : IsPreconnected (Ioo (-m0) R0) := isPreconnected_Ioo
    have h_eqOn := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hfsum_ana.mono (Ioo_subset_Ioo_left (by linarith [min_le_right r_init R0])))
      (hT_ana.mono (Ioo_subset_Ioo_right hR0_le))
      hU_pre ⟨by linarith, hR0_pos⟩ (by
        filter_upwards [Ioo_mem_nhds (by linarith : -m0 < 0) hm0_pos] with z hz
        exact (hr_init_fps z (abs_lt.mpr ⟨by linarith [hz.1, min_le_left r_init R0],
          by linarith [hz.2, min_le_left r_init R0]⟩)).tsum_eq)
    by_cases hx_neg : -m0 < x
    · have hx_mem : x ∈ Ioo (-m0) R0 := ⟨hx_neg, (abs_lt.mp hx).2⟩
      have h_eq := h_eqOn hx_mem
      dsimp [fsum] at h_eq
      rw [← h_eq]
      exact (h_summ_lt x hx).hasSum
    · -- Actually `hU_pre` on `Ioo (-r_init) R0` works for all `x ∈ Ioo (-r_init) R0`,
      -- Wait: in `h_eq_lt`, for `x ≥ 0` we have `-m0 < 0 ≤ x`! What if `x ≤ -m0`?
      --Wait: we only ever need `x ≥ 0` or `|x| < R0`! Let's prove for `0 ≤ x` first or note `T_ext` for `x < 0` IS `fsum x`!
      have hx_neg0 : x < 0 := by linarith
      simp only [T_ext, hx_neg0.not_ge, ↓reduceIte]
      exact (h_summ_lt x hx).hasSum
  have hR0_eq : R0 = h_bnd lam := by
    by_contra hlt_ne
    have hR0_lt : R0 < h_bnd lam := lt_of_le_of_ne hR0_le hlt_ne
    have ha_T_R0 : AnalyticAt ℝ (T_ext lam 0) R0 := analyticAt_T_ext 0 ⟨hR0_pos.le, hR0_lt⟩
    obtain ⟨rR0, hR0_ball⟩ := ha_T_R0.hasFPowerSeriesAt
    obtain ⟨δ', hδ'_pos, hδ'_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR0_ball.r_pos
    have hδ'p : (0 : ℝ) < (δ' : ℝ) := NNReal.coe_pos.mp (ENNReal.coe_pos.mp hδ'_pos)
    let δ : ℝ := min ((δ' : ℝ) / 2) ((h_bnd lam - R0) / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
    have hR0_plus_lt : R0 + δ ≤ h_bnd lam := by dsimp [δ]; linarith [min_le_right ((δ' : ℝ) / 2) ((h_bnd lam - R0) / 2)]
    have hδ_ball : δ ∈ Metric.eball (0 : ℝ) rR0 := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_pos hδ_pos]
      have h1 : δ < (δ' : ℝ) := (min_le_left _ _).trans_lt (by linarith)
      exact ((ENNReal.ofReal_lt_ofReal_iff hδ'p).mpr h1).trans (by
        rw [ENNReal.ofReal_coe_nnreal]; exact hδ'_lt)
    have h_R0_sum : Summable (fun m : ℕ ↦ iteratedDeriv m (T_ext lam 0) R0 / (m ! : ℝ) * δ ^ m) := by
      have hs := (hR0_ball.hasSum hδ_ball).summable
      refine hs.congr fun m ↦ ?_
      simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff, mul_comm]
    have h_partial_le : ∀ m M : ℕ,
        ∑ n ∈ Finset.range M, ((n + m).descFactorial m : ℝ) * a_coeff lam 0 (n + m) * R0 ^ n ≤
          iteratedDeriv m (T_ext lam 0) R0 := by
      intro m M
      have h_le_y : ∀ y ∈ Ioo 0 R0,
          ∑ n ∈ Finset.range M, ((n + m).descFactorial m : ℝ) * a_coeff lam 0 (n + m) * y ^ n ≤
            iteratedDeriv m (T_ext lam 0) y := by
        intro y hy
        let fsum : ℝ → ℝ := fun z ↦ ∑' n : ℕ, a_coeff lam 0 n * z ^ n
        have hev : fsum =ᶠ[𝓝 y] T_ext lam 0 := by
          filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
          exact (h_eq_lt z (by rw [abs_of_pos hz.1]; exact hz.2)).tsum_eq
        have h_hs := powerSeries_iteratedDeriv_hasSum hR0_pos h_abs_lt m (by rw [abs_of_pos hy.1]; exact hy.2)
        rw [hev.iteratedDeriv_eq m] at h_hs
        exact (h_hs.summable.sum_le_tsum (Finset.range M) fun n _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (a_coeff_zero_pos lam _).le)
            (pow_nonneg hy.1.le n)).trans_eq h_hs.tsum_eq
      have h_lhs_tend : Tendsto (fun y : ℝ ↦
            ∑ n ∈ Finset.range M, ((n + m).descFactorial m : ℝ) * a_coeff lam 0 (n + m) * y ^ n)
          (𝓝[<] R0)
          (𝓝 (∑ n ∈ Finset.range M, ((n + m).descFactorial m : ℝ) * a_coeff lam 0 (n + m) * R0 ^ n)) := by
        have hcont : Continuous (fun y : ℝ ↦
            ∑ n ∈ Finset.range M, ((n + m).descFactorial m : ℝ) * a_coeff lam 0 (n + m) * y ^ n) :=
          continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_pow n)
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h_rhs_tend : Tendsto (fun y : ℝ ↦ iteratedDeriv m (T_ext lam 0) y) (𝓝[<] R0)
          (𝓝 (iteratedDeriv m (T_ext lam 0) R0)) := by
        have h_ana_iter : ∀ k : ℕ, ∀ {f : ℝ → ℝ}, AnalyticAt ℝ f R0 →
            AnalyticAt ℝ (iteratedDeriv k f) R0 := fun k ↦ by
          induction k with
          | zero => intro f hf; simpa using hf
          | succ k ih =>
            intro f hf
            have heq : iteratedDeriv (k + 1) f = iteratedDeriv k (deriv f) := iteratedDeriv_succ'
            rw [heq]
            exact ih hf.deriv
        exact (h_ana_iter m ha_T_R0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto h_lhs_tend h_rhs_tend (by
        filter_upwards [Ioo_mem_nhdsLT hR0_pos] with y hy
        exact h_le_y y hy)
    have h_R0_nn : ∀ m : ℕ, 0 ≤ iteratedDeriv m (T_ext lam 0) R0 := fun m ↦ by
      have := h_partial_le m 0
      simpa using this
    let B_sum : ℝ := ∑' m : ℕ, iteratedDeriv m (T_ext lam 0) R0 / (m ! : ℝ) * δ ^ m
    have h_extend : Summable (fun k : ℕ ↦ a_coeff lam 0 k * (R0 + δ) ^ k) := by
      refine summable_of_sum_range_le (c := B_sum) (fun k ↦
        mul_nonneg (a_coeff_zero_pos lam k).le (pow_nonneg (by linarith) k)) fun N ↦ ?_
      have h_binom : ∑ k ∈ Finset.range N, a_coeff lam 0 k * (R0 + δ) ^ k =
          ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1),
            ((k.choose m : ℝ) * a_coeff lam 0 k * R0 ^ (k - m)) * δ ^ m := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [add_comm R0 δ, add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      rw [h_binom]
      have h_swap : ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1),
            ((k.choose m : ℝ) * a_coeff lam 0 k * R0 ^ (k - m)) * δ ^ m ≤
          ∑ m ∈ Finset.range N,
            (∑ n ∈ Finset.range N, ((n + m).descFactorial m : ℝ) * a_coeff lam 0 (n + m) * R0 ^ n) /
              (m ! : ℝ) * δ ^ m := by
        let term : ℕ → ℕ → ℝ := fun m k ↦
          if m ≤ k then ((k.choose m : ℝ) * a_coeff lam 0 k * R0 ^ (k - m)) * δ ^ m else 0
        have h_lhs_eq : ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1),
              ((k.choose m : ℝ) * a_coeff lam 0 k * R0 ^ (k - m)) * δ ^ m =
            ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N, term m k := by
          calc
            ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1),
                ((k.choose m : ℝ) * a_coeff lam 0 k * R0 ^ (k - m)) * δ ^ m
              = ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range N, term m k := by
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                rw [Finset.mem_range] at hk
                rw [← Finset.sum_filter]
                have hf : Finset.filter (fun m ↦ m ≤ k) (Finset.range N) = Finset.range (k + 1) := by
                  ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
                rw [hf]
            _ = ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N, term m k := Finset.sum_comm
        rw [h_lhs_eq]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        have h_inner : ∑ k ∈ Finset.range N, term m k ≤
            (∑ n ∈ Finset.range N, ((n + m).descFactorial m : ℝ) * a_coeff lam 0 (n + m) * R0 ^ n) /
              (m ! : ℝ) * δ ^ m := by
          have hmN : m ≤ N := hm.le
          have hN_split : N = m + (N - m) := (Nat.add_sub_cancel' hmN).symm
          have h_sum_split : ∑ k ∈ Finset.range N, term m k =
              ∑ n ∈ Finset.range (N - m),
                (((n + m).descFactorial m : ℝ) * a_coeff lam 0 (n + m) * R0 ^ n) / (m ! : ℝ) * δ ^ m := by
            conv_lhs => rw [hN_split, Finset.sum_range_add]
            have h0 : ∑ k ∈ Finset.range m, term m k = 0 := by
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              rw [Finset.mem_range] at hk
              simp [term, hk.not_ge]
            rw [h0, zero_add]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            have hmn : m ≤ m + n := Nat.le_add_right m n
            simp only [term, hmn, ↓reduceIte, Nat.add_sub_cancel_left]
            have hch : ((m + n).choose m : ℝ) = ((m + n).descFactorial m : ℝ) / (m ! : ℝ) := by
              rw [Nat.descFactorial_eq_factorial_mul_choose (m + n) m]
              have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
              push_cast; field_simp [hmf]
            rw [hch, add_comm m n]
            ring
          rw [h_sum_split]
          calc
            ∑ n ∈ Finset.range (N - m),
                (((n + m).descFactorial m : ℝ) * a_coeff lam 0 (n + m) * R0 ^ n) / (m ! : ℝ) * δ ^ m
              ≤ ∑ n ∈ Finset.range N,
                  (((n + m).descFactorial m : ℝ) * a_coeff lam 0 (n + m) * R0 ^ n) / (m ! : ℝ) * δ ^ m := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N m)) ?_
                intro n _ _
                have := a_coeff_zero_pos lam (n + m)
                positivity
            _ = (∑ n ∈ Finset.range N, ((n + m).descFactorial m : ℝ) * a_coeff lam 0 (n + m) * R0 ^ n) /
                  (m ! : ℝ) * δ ^ m := by
                rw [← Finset.sum_mul, ← Finset.sum_div]
        exact h_inner
      calc
        ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1),
            ((k.choose m : ℝ) * a_coeff lam 0 k * R0 ^ (k - m)) * δ ^ m
          ≤ ∑ m ∈ Finset.range N,
              (∑ n ∈ Finset.range N, ((n + m).descFactorial m : ℝ) * a_coeff lam 0 (n + m) * R0 ^ n) /
                (m ! : ℝ) * δ ^ m := h_swap
        _ ≤ ∑ m ∈ Finset.range N, iteratedDeriv m (T_ext lam 0) R0 / (m ! : ℝ) * δ ^ m := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            gcongr
            exact h_partial_le m N
        _ ≤ B_sum := h_R0_sum.sum_le_tsum (Finset.range N) fun m _ ↦ by
            have := h_R0_nn m; positivity
    have h_mem : R0 + δ ∈ S := ⟨by linarith, hR0_plus_lt, h_extend⟩
    have h_le := le_csSup hS_bdd h_mem
    linarith
  rw [← hR0_eq] at hv
  exact h_eq_lt v (by rw [abs_of_nonneg hv.1]; exact hv.2)

lemma T_norm_zero_pos {lam v : ℝ} (hv : v ∈ Ico 0 (h_bnd lam)) : 0 < T_norm lam 0 v := by
  rw [← T_ext_eq_T_norm 0 hv.1]
  exact T_ext_pos 0 hv

lemma strictMonoOn_T_norm_zero (lam : ℝ) : StrictMonoOn (T_norm lam 0) (Ico 0 (h_bnd lam)) := by
  intro u hu v hv huv
  rw [← T_ext_eq_T_norm 0 hu.1, ← T_ext_eq_T_norm 0 hv.1]
  have hsu := (T_ext_zero_hasSum lam hu).summable
  have hsv := (T_ext_zero_hasSum lam hv).summable
  rw [← (T_ext_zero_hasSum lam hu).tsum_eq, ← (T_ext_zero_hasSum lam hv).tsum_eq]
  refine hsu.tsum_lt_tsum (i := 1) ?_ ?_ hsv
  · intro n
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 huv.le n) (a_coeff_zero_pos lam n).le
  · simp only [pow_one]
    exact mul_lt_mul_of_pos_left huv (a_coeff_zero_pos lam 1)

lemma deriv_T_ext_zero_hasSum (lam : ℝ) {v : ℝ} (hv : v ∈ Ico 0 (h_bnd lam)) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * a_coeff lam 0 (n + 1) * v ^ n)
      (deriv (T_ext lam 0) v) := by
  have h_abs : ∀ r : ℝ, 0 < r → r < h_bnd lam → Summable (fun n : ℕ ↦ |a_coeff lam 0 n| * r ^ n) :=
    fun r hr0 hrR ↦ by
      refine (T_ext_zero_hasSum lam ⟨hr0.le, hrR⟩).summable.congr fun n ↦ ?_
      rw [abs_of_pos (a_coeff_zero_pos lam n)]
  have h_ps := powerSeries_iteratedDeriv_hasSum (h_bnd_pos lam) h_abs 1
    (by rw [abs_of_nonneg hv.1]; exact hv.2)
  have hev : (fun y : ℝ ↦ ∑' n : ℕ, a_coeff lam 0 n * y ^ n) =ᶠ[𝓝 v] T_ext lam 0 := by
    rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
    · obtain ⟨r_rad, hr_ball⟩ := hasFPowerSeriesAt_T_ext_zero lam 0
      obtain ⟨r', hr'0, hr'R⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr_ball.r_pos
      have hr'_pos : (0 : ℝ) < (r' : ℝ) := NNReal.coe_pos.mp (ENNReal.coe_pos.mp hr'0)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr'_pos] with y hy
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      have hball : y ∈ Metric.eball (0 : ℝ) r_rad := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
        exact ((ENNReal.ofReal_lt_ofReal_iff hr'_pos).mpr hy).trans (by
          rw [ENNReal.ofReal_coe_nnreal]; exact hr'R)
      have hs := hr_ball.hasSum hball
      rw [zero_add] at hs
      rw [← hs.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff, mul_comm]
    · filter_upwards [Ioo_mem_nhds hv_pos hv.2] with y hy
      exact (T_ext_zero_hasSum lam ⟨hy.1.le, hy.2⟩).tsum_eq
  rw [hev.iteratedDeriv_eq 1, iteratedDeriv_one] at h_ps
  simpa [add_comm 1] using h_ps

lemma deriv_T_ext_zero_pos {lam v : ℝ} (hv : v ∈ Ico 0 (h_bnd lam)) :
    0 < deriv (T_ext lam 0) v := by
  have hs := deriv_T_ext_zero_hasSum lam hv
  rw [← hs.tsum_eq]
  have hterm0 : 0 < ((0 + 1 : ℕ) : ℝ) * a_coeff lam 0 (0 + 1) * v ^ 0 := by
    simpa using a_coeff_zero_pos lam 1
  have hterm_nn : ∀ n : ℕ, 0 ≤ ((n + 1 : ℕ) : ℝ) * a_coeff lam 0 (n + 1) * v ^ n := fun n ↦ by
    have := a_coeff_zero_pos lam (n + 1)
    have := hv.1
    positivity
  exact lt_of_lt_of_le hterm0 (hs.summable.le_tsum 0 fun k _ ↦ hterm_nn k)

/-- Weight function `ψ(v) = v * T'(v) / T(v)` on `[0, h_bnd lam)`. -/
noncomputable def ψ_weight (lam v : ℝ) : ℝ :=
  v * deriv (T_ext lam 0) v / T_ext lam 0 v

/-- Taylor coefficients `c_n` of `ψ(v) = ∑_{n≥1} c_n v^n` defined recursively by `c_0 = 0`,
`n * a_n = ∑_{j=0}^n c_j * a_{n-j}`. -/
noncomputable def c_weight_step (lam : ℝ) (n : ℕ) (f : ∀ m, m < n → ℝ) : ℝ :=
  match n with
  | 0 => 0
  | m + 1 => (m + 1 : ℝ) * a_coeff lam 0 (m + 1) -
      ∑ j ∈ (Finset.range m).attach,
        f (j.1 + 1) (Nat.succ_lt_succ (Finset.mem_range.mp j.2)) * a_coeff lam 0 (m - j.1)

noncomputable def c_weight (lam : ℝ) : ℕ → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf (c_weight_step lam)

@[simp]
lemma c_weight_zero (lam : ℝ) : c_weight lam 0 = 0 := by
  unfold c_weight
  rw [WellFounded.fix_eq]
  rfl

lemma c_weight_succ (lam : ℝ) (n : ℕ) :
    c_weight lam (n + 1) = (n + 1 : ℝ) * a_coeff lam 0 (n + 1) -
      ∑ j ∈ Finset.range n, c_weight lam (j + 1) * a_coeff lam 0 (n - j) := by
  unfold c_weight
  rw [WellFounded.fix_eq]
  dsimp only [c_weight_step]
  congr 1
  exact Finset.sum_attach (Finset.range n) fun j ↦
    WellFounded.fix Nat.lt_wfRel.wf (c_weight_step lam) (j + 1) * a_coeff lam 0 (n - j)

lemma c_weight_one (lam : ℝ) : c_weight lam 1 = a_coeff lam 0 1 := by
  rw [c_weight_succ]
  simp

lemma c_weight_cauchy_eq (lam : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), c_weight lam j * a_coeff lam 0 (n - j) =
      (n : ℝ) * a_coeff lam 0 n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ, Nat.sub_self, a_coeff_zero, mul_one,
      Finset.sum_range_succ', c_weight_zero, zero_mul, add_zero, c_weight_succ]
    have h_sub : ∑ j ∈ Finset.range m, c_weight lam (j + 1) * a_coeff lam 0 (m + 1 - (j + 1)) =
        ∑ j ∈ Finset.range m, c_weight lam (j + 1) * a_coeff lam 0 (m - j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.add_sub_add_right]
    rw [h_sub]
    push_cast
    ring

/-- Core induction from Appendix A.3: `a_n ≤ c_n ≤ n * a_n` for all `n ≥ 1`. -/
lemma c_weight_bounds (lam : ℝ) :
    ∀ n : ℕ, 1 ≤ n → a_coeff lam 0 n ≤ c_weight lam n ∧ c_weight lam n ≤ (n : ℝ) * a_coeff lam 0 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [c_weight_one]
      norm_num
    · rcases n with _ | _ | m
      · omega
      · omega
      · have hm1 : 1 ≤ m + 1 := by omega
        have hc_def : c_weight lam (m + 2) = (m + 2 : ℝ) * a_coeff lam 0 (m + 2) -
            ∑ j ∈ Finset.range (m + 1), c_weight lam (j + 1) * a_coeff lam 0 (m + 1 - j) := by
          rw [c_weight_succ]; push_cast; ring
        have h_term_nn : ∀ j ∈ Finset.range (m + 1),
            0 ≤ c_weight lam (j + 1) * a_coeff lam 0 (m + 1 - j) := fun j hj ↦ by
          rw [Finset.mem_range] at hj
          have hc_ge := (ih (j + 1) (by omega) (by omega)).1
          exact mul_nonneg ((a_coeff_zero_pos lam _).le.trans hc_ge) (a_coeff_zero_pos lam _).le
        have h_upper : c_weight lam (m + 2) ≤ ((m + 2 : ℕ) : ℝ) * a_coeff lam 0 (m + 2) := by
          rw [hc_def]
          have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (m + 1),
              c_weight lam (j + 1) * a_coeff lam 0 (m + 1 - j) :=
            Finset.sum_nonneg h_term_nn
          push_cast
          linarith
        have h_ratio_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
            a_coeff lam 0 (k₁ + 1) / a_coeff lam 0 k₁ ≤
              a_coeff lam 0 (k₂ + 1) / a_coeff lam 0 k₂ := by
          intro k₁ k₂ hk
          have hstep : ∀ k : ℕ, a_coeff lam 0 (k + 1) / a_coeff lam 0 k ≤
              a_coeff lam 0 (k + 2) / a_coeff lam 0 (k + 1) := fun k ↦ by
            rw [div_le_div_iff₀ (a_coeff_zero_pos lam k) (a_coeff_zero_pos lam (k + 1))]
            simpa [sq, mul_comm (a_coeff lam 0 (k + 2))] using a_coeff_zero_log_convex lam k
          have hind : ∀ d : ℕ, a_coeff lam 0 (k₁ + 1) / a_coeff lam 0 k₁ ≤
              a_coeff lam 0 (k₁ + d + 1) / a_coeff lam 0 (k₁ + d) := fun d ↦ by
            induction d with
            | zero => simp
            | succ d ihd =>
              calc
                a_coeff lam 0 (k₁ + 1) / a_coeff lam 0 k₁
                  ≤ a_coeff lam 0 (k₁ + d + 1) / a_coeff lam 0 (k₁ + d) := ihd
                _ ≤ a_coeff lam 0 (k₁ + (d + 1) + 1) / a_coeff lam 0 (k₁ + (d + 1)) := by
                    simpa [Nat.add_assoc] using hstep (k₁ + d)
          simpa [Nat.add_sub_cancel' hk] using hind (k₂ - k₁)
        have ha_m1_pos : 0 < a_coeff lam 0 (m + 1) := a_coeff_zero_pos lam (m + 1)
        have h_sum_le : ∑ j ∈ Finset.range (m + 1),
              c_weight lam (j + 1) * a_coeff lam 0 (m + 1 - j) ≤
            (a_coeff lam 0 (m + 2) / a_coeff lam 0 (m + 1)) *
              ∑ j ∈ Finset.range (m + 1), c_weight lam (j + 1) * a_coeff lam 0 (m - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hc_nn : 0 ≤ c_weight lam (j + 1) :=
            (a_coeff_zero_pos lam _).le.trans (ih (j + 1) (by omega) (by omega)).1
          have h_idx : m + 1 - j = (m - j) + 1 := by omega
          rw [h_idx]
          have hr := h_ratio_mono (m - j) (m + 1) (by omega)
          have ha_mj_pos : 0 < a_coeff lam 0 (m - j) := a_coeff_zero_pos lam (m - j)
          have h_prod_le : a_coeff lam 0 (m - j + 1) ≤
              (a_coeff lam 0 (m + 2) / a_coeff lam 0 (m + 1)) * a_coeff lam 0 (m - j) := by
            rwa [div_le_iff₀ ha_mj_pos] at hr
          calc
            c_weight lam (j + 1) * a_coeff lam 0 (m - j + 1)
              ≤ c_weight lam (j + 1) *
                  ((a_coeff lam 0 (m + 2) / a_coeff lam 0 (m + 1)) * a_coeff lam 0 (m - j)) :=
                mul_le_mul_of_nonneg_left h_prod_le hc_nn
            _ = a_coeff lam 0 (m + 2) / a_coeff lam 0 (m + 1) *
                  (c_weight lam (j + 1) * a_coeff lam 0 (m - j)) := by ring
        have h_cauchy := c_weight_cauchy_eq lam (m + 1)
        rw [Finset.sum_range_succ', c_weight_zero, zero_mul, add_zero] at h_cauchy
        have h_cauchy' : ∑ j ∈ Finset.range (m + 1), c_weight lam (j + 1) * a_coeff lam 0 (m - j) =
            ((m + 1 : ℕ) : ℝ) * a_coeff lam 0 (m + 1) := by
          simpa [Nat.add_sub_add_right] using h_cauchy
        rw [h_cauchy'] at h_sum_le
        have h_simp : a_coeff lam 0 (m + 2) / a_coeff lam 0 (m + 1) *
            (((m + 1 : ℕ) : ℝ) * a_coeff lam 0 (m + 1)) =
            ((m + 1 : ℕ) : ℝ) * a_coeff lam 0 (m + 2) := by
          field_simp [ha_m1_pos.ne']
        rw [h_simp] at h_sum_le
        have h_lower : a_coeff lam 0 (m + 2) ≤ c_weight lam (m + 2) := by
          rw [hc_def]
          push_cast at h_sum_le ⊢
          linarith
        exact ⟨h_lower, h_upper⟩

lemma ψ_weight_hasSum (lam : ℝ) {v : ℝ} (hv : v ∈ Ico 0 (h_bnd lam)) :
    HasSum (fun n : ℕ ↦ c_weight lam n * v ^ n) (ψ_weight lam v) := by
  have hT_deriv := deriv_T_ext_zero_hasSum lam hv
  have hvT_deriv : HasSum (fun n : ℕ ↦ (n : ℝ) * a_coeff lam 0 n * v ^ n)
      (v * deriv (T_ext lam 0) v) := by
    have hmul := hT_deriv.mul_left v
    have hsum_shift : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * a_coeff lam 0 (n + 1) * v ^ (n + 1)) := by
      refine hmul.summable.congr fun n ↦ ?_
      rw [pow_succ]; ring
    have h_full : Summable (fun n : ℕ ↦ (n : ℝ) * a_coeff lam 0 n * v ^ n) :=
      (summable_nat_add_iff 1).mp (by simpa using hsum_shift)
    have h_tsum : ∑' n : ℕ, (n : ℝ) * a_coeff lam 0 n * v ^ n = v * deriv (T_ext lam 0) v := by
      rw [h_full.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      rw [← hmul.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      rw [pow_succ]; ring
    rw [← h_tsum]
    exact h_full.hasSum
  have h_c_sum : Summable (fun n : ℕ ↦ c_weight lam n * v ^ n) := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hvT_deriv.summable
    · rcases n with _ | n
      · simp
      · have h1 := (c_weight_bounds lam (n + 1) (by omega)).1
        exact mul_nonneg ((a_coeff_zero_pos lam _).le.trans h1) (pow_nonneg hv.1 _)
    · rcases n with _ | n
      · simp
      · have h2 := (c_weight_bounds lam (n + 1) (by omega)).2
        exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hv.1 _)
  -- Use `tsum_mul_tsum_eq_tsum_sum_antidiagonal` via Cauchy product!
  have h_prod_eq : (∑' n : ℕ, c_weight lam n * v ^ n) * T_ext lam 0 v = v * deriv (T_ext lam 0) v := by
    have h_c_abs : Summable (fun n : ℕ ↦ ‖c_weight lam n * v ^ n‖) := by
      refine h_c_sum.congr fun n ↦ ?_
      rcases n with _ | n
      · simp
      · have hc_nn : 0 ≤ c_weight lam (n + 1) :=
          (a_coeff_zero_pos lam _).le.trans (c_weight_bounds lam (n + 1) (by omega)).1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc_nn (pow_nonneg hv.1 _))]
    have h_a_abs : Summable (fun n : ℕ ↦ ‖a_coeff lam 0 n * v ^ n‖) := by
      refine (T_ext_zero_hasSum lam hv).summable.congr fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (a_coeff_zero_pos lam n).le (pow_nonneg hv.1 _))]
    rw [← (T_ext_zero_hasSum lam hv).tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h_c_abs h_a_abs]
    rw [← hvT_deriv.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hsum_term : ∑ j ∈ Finset.range (n + 1),
          (c_weight lam j * v ^ j) * (a_coeff lam 0 (n - j) * v ^ (n - j)) =
        (∑ j ∈ Finset.range (n + 1), c_weight lam j * a_coeff lam 0 (n - j)) * v ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hj
      calc
        (c_weight lam j * v ^ j) * (a_coeff lam 0 (n - j) * v ^ (n - j))
          = (c_weight lam j * a_coeff lam 0 (n - j)) * (v ^ j * v ^ (n - j)) := by ring
        _ = (c_weight lam j * a_coeff lam 0 (n - j)) * v ^ n := by
            rw [← pow_add, Nat.add_sub_cancel' hj]
    rw [hsum_term, c_weight_cauchy_eq]
  have hT_pos : 0 < T_ext lam 0 v := T_ext_pos 0 hv
  have h_psi : ∑' n : ℕ, c_weight lam n * v ^ n = ψ_weight lam v := by
    unfold ψ_weight
    rw [eq_div_iff hT_pos.ne']
    exact h_prod_eq
  rw [← h_psi]
  exact h_c_sum.hasSum

lemma ψ_weight_zero (lam : ℝ) : ψ_weight lam 0 = 0 := by
  simp [ψ_weight]

lemma ψ_weight_pos {lam v : ℝ} (hv : v ∈ Ioo 0 (h_bnd lam)) : 0 < ψ_weight lam v := by
  unfold ψ_weight
  exact div_pos (mul_pos hv.1 (deriv_T_ext_zero_pos ⟨hv.1.le, hv.2⟩))
    (T_ext_pos 0 ⟨hv.1.le, hv.2⟩)

lemma ψ_weight_nonneg {lam v : ℝ} (hv : v ∈ Ico 0 (h_bnd lam)) : 0 ≤ ψ_weight lam v := by
  rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
  · simp [ψ_weight_zero]
  · exact (ψ_weight_pos ⟨hv_pos, hv.2⟩).le

lemma strictMonoOn_ψ_weight (lam : ℝ) : StrictMonoOn (ψ_weight lam) (Ico 0 (h_bnd lam)) := by
  intro u hu v hv huv
  have hsu := (ψ_weight_hasSum lam hu).summable
  have hsv := (ψ_weight_hasSum lam hv).summable
  rw [← (ψ_weight_hasSum lam hu).tsum_eq, ← (ψ_weight_hasSum lam hv).tsum_eq]
  refine hsu.tsum_lt_tsum (i := 1) ?_ ?_ hsv
  · intro n
    rcases n with _ | n
    · simp
    · have hc_nn : 0 ≤ c_weight lam (n + 1) :=
        (a_coeff_zero_pos lam _).le.trans (c_weight_bounds lam (n + 1) (by omega)).1
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 huv.le (n + 1)) hc_nn
  · simp only [pow_one, c_weight_one]
    exact mul_lt_mul_of_pos_left huv (a_coeff_zero_pos lam 1)

lemma convexOn_ψ_weight (lam : ℝ) : ConvexOn ℝ (Ico 0 (h_bnd lam)) (ψ_weight lam) := by
  refine ⟨convex_Ico 0 (h_bnd lam), fun u hu v hv a b ha hb hab ↦ ?_⟩
  have huv : a • u + b • v ∈ Ico 0 (h_bnd lam) :=
    (convex_Ico 0 (h_bnd lam)) hu hv ha hb hab
  have hsu := ψ_weight_hasSum lam hu
  have hsv := ψ_weight_hasSum lam hv
  have hsab := ψ_weight_hasSum lam huv
  rw [← hsu.tsum_eq, ← hsv.tsum_eq, ← hsab.tsum_eq]
  have h_lhs : HasSum (fun n : ℕ ↦ c_weight lam n * (a • u + b • v) ^ n)
      (∑' n : ℕ, c_weight lam n * (a • u + b • v) ^ n) := hsab.summable.hasSum
  have h_rhs : HasSum (fun n : ℕ ↦ a * (c_weight lam n * u ^ n) + b * (c_weight lam n * v ^ n))
      (a • (∑' n : ℕ, c_weight lam n * u ^ n) + b • (∑' n : ℕ, c_weight lam n * v ^ n)) := by
    simp only [smul_eq_mul]
    exact (hsu.summable.hasSum.mul_left a).add (hsv.summable.hasSum.mul_left b)
  simp only [smul_eq_mul] at h_rhs ⊢
  rw [← h_rhs.tsum_eq]
  exact h_lhs.summable.tsum_le_tsum (fun n ↦ by
    rcases n with _ | n
    · simp [c_weight_zero]
    · have hc_nn : 0 ≤ c_weight lam (n + 1) :=
        (a_coeff_zero_pos lam _).le.trans (c_weight_bounds lam (n + 1) (by omega)).1
      have hpow_conv : (a • u + b • v) ^ (n + 1) ≤ a * u ^ (n + 1) + b * v ^ (n + 1) := by
        have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (n + 1)) :=
          convexOn_pow (n + 1)
        exact hconv.2 hu.1 hv.1 ha hb hab
      have h1 := mul_le_mul_of_nonneg_left hpow_conv hc_nn
      simp only [smul_eq_mul] at h1 ⊢
      linarith) h_rhs.summable

/-- `lem:weight` (Appendix A.3): `T_norm lam 0 > 0` is strictly increasing, and `ψ_weight lam`
is strictly increasing and convex on `[0, h_bnd lam)`. -/
lemma lem_weight (lam : ℝ) :
    (∀ v ∈ Ico 0 (h_bnd lam), 0 < T_norm lam 0 v) ∧
      StrictMonoOn (T_norm lam 0) (Ico 0 (h_bnd lam)) ∧
      StrictMonoOn (ψ_weight lam) (Ico 0 (h_bnd lam)) ∧
      ConvexOn ℝ (Ico 0 (h_bnd lam)) (ψ_weight lam) :=
  ⟨fun _ hv ↦ T_norm_zero_pos hv, strictMonoOn_T_norm_zero lam,
    strictMonoOn_ψ_weight lam, convexOn_ψ_weight lam⟩

end WeightLemma

/-! ### Section 7: Smoothness on `[0, h_bnd lam)`, `eq:derivs`, `S_3`-symmetrization, `τ(t)` IBP, and Proposition 3.1 -/

section AreaCurvature

/-- Analyticity is preserved by iterated derivatives. -/
private lemma analyticAt_iteratedDeriv_self {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (k : ℕ) :
    AnalyticAt ℝ (iteratedDeriv k f) x := by
  induction k generalizing f with
  | zero => simpa using hf
  | succ k ih =>
    have heq : iteratedDeriv (k + 1) f = iteratedDeriv k (deriv f) := iteratedDeriv_succ'
    rw [heq]
    exact ih hf.deriv

private lemma continuousAt_comp_u_mul_sin_sq {g : ℝ → ℝ} {u θ : ℝ}
    (hg : ContinuousAt g (u * Real.sin θ ^ 2)) :
    ContinuousAt (fun t : ℝ ↦ g (u * Real.sin t ^ 2)) θ := by
  have hf : ContinuousAt (fun t : ℝ ↦ u * Real.sin t ^ 2) θ := by fun_prop
  exact ContinuousAt.comp (g := g) (f := fun t : ℝ ↦ u * Real.sin t ^ 2) hg hf

private lemma hasDerivAt_T_ext {lam v : ℝ} (i : ℤ) (hv : v ∈ Ico 0 (h_bnd lam)) :
    HasDerivAt (T_ext lam i) (deriv (T_ext lam i) v) v :=
  (analyticAt_T_ext i hv).differentiableAt.hasDerivAt

private lemma hasDerivAt_comp_mul_const {g : ℝ → ℝ} {g' u c : ℝ}
    (hg : HasDerivAt g g' (u * c)) :
    HasDerivAt (fun t : ℝ ↦ g (t * c)) (g' * c) u := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t * c) c u := by
    simpa using (hasDerivAt_id u).mul_const c
  exact HasDerivAt.comp (h₂ := g) (h := fun t : ℝ ↦ t * c) u hg hlin

private lemma hasDerivAt_comp_u_mul_sin_sq {g : ℝ → ℝ} {g' u θ : ℝ}
    (hg : HasDerivAt g g' (u * Real.sin θ ^ 2)) :
    HasDerivAt (fun t : ℝ ↦ g (u * Real.sin t ^ 2))
      (g' * (u * (2 * Real.sin θ * Real.cos θ))) θ := by
  have hp : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    have hsq : HasDerivAt (fun t : ℝ ↦ Real.sin t * Real.sin t)
        (Real.cos θ * Real.sin θ + Real.sin θ * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)
    exact (hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ sq (Real.sin t))).congr_deriv (by ring)
  exact HasDerivAt.comp (h₂ := g) (h := fun t : ℝ ↦ u * Real.sin t ^ 2) θ hg (hp.const_mul u)

private lemma hasDerivAt_T_ext_mul_sin_sq {lam u θ : ℝ} (i : ℤ)
    (hv : u * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam)) :
    HasDerivAt (fun t : ℝ ↦ T_ext lam i (t * Real.sin θ ^ 2))
      (deriv (T_ext lam i) (u * Real.sin θ ^ 2) * Real.sin θ ^ 2) u :=
  hasDerivAt_comp_mul_const (hasDerivAt_T_ext i hv)

/-- Trigonometric representation `K_norm lam i u = 2 ∫_0^{π/2} cos^2 θ T_ext(i, u sin^2 θ) dθ`
on `[0, h_bnd lam)`. -/
lemma K_norm_eq_trig {lam u : ℝ} (i : ℤ) (hu : u ∈ Ico 0 (h_bnd lam)) :
    K_norm lam i u =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * T_ext lam i (u * Real.sin θ ^ 2) := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · rw [K_norm_zero]
    have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * T_ext lam i (0 * Real.sin θ ^ 2)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [zero_mul, T_ext_zero, mul_one]
    have hcos_sin : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 := by
      have h := intervalIntegral.integral_comp_sub_left (fun θ : ℝ ↦ Real.cos θ ^ 2) (Real.pi / 2)
        (a := 0) (b := Real.pi / 2)
      simp only [Real.cos_pi_div_two_sub, sub_zero, sub_self] at h
      exact h.symm
    have hsin2 : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2) = Real.pi / 4 := by
      have h := integral_sin_pow_even_half_pi 1
      simp only [mul_one, Nat.choose_one_right, Nat.cast_ofNat, pow_one] at h
      linarith
    rw [hcongr, hcos_sin, hsin2]
    ring
  · have hu_oo : u ∈ Ioo 0 (h_bnd lam) := ⟨hu_pos, hu.2⟩
    rw [K_norm_eq_J_norm_div i hu_oo, J_norm_eq_mul_H_moment i hu_oo,
      mul_div_cancel_left₀ _ hu_pos.ne']
    unfold H_moment
    have hs_lt : Real.sqrt u < Real.sqrt (h_bnd lam) := Real.sqrt_lt_sqrt hu_pos.le hu.2
    have hG_cont : ContinuousOn (fun y : ℝ ↦ G_dens lam i (Real.sqrt u * y) * Real.sqrt (1 - y ^ 2))
        (Icc (-1) 1) := by
      refine ContinuousOn.mul ?_ ?_
      · intro y hy
        have hsy : |Real.sqrt u * y| < Real.sqrt (h_bnd lam) := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg u)]
          have hy1 : |y| ≤ 1 := abs_le.mpr ⟨hy.1, hy.2⟩
          exact (mul_le_of_le_one_right (Real.sqrt_nonneg u) hy1).trans_lt hs_lt
        exact ((analyticAt_G_dens i hsy).continuousAt.comp
          (continuousAt_const.mul continuousAt_id : ContinuousAt (fun z ↦ Real.sqrt u * z) y)).continuousWithinAt
      · exact ((continuous_const.sub (continuous_pow 2)).sqrt).continuousOn
    have hi1 : IntervalIntegrable (fun y : ℝ ↦ G_dens lam i (Real.sqrt u * y) * Real.sqrt (1 - y ^ 2))
        volume (-1) 0 :=
      (hG_cont.mono (by rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]; exact Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable
    have hi2 : IntervalIntegrable (fun y : ℝ ↦ G_dens lam i (Real.sqrt u * y) * Real.sqrt (1 - y ^ 2))
        volume 0 1 :=
      (hG_cont.mono (by rw [uIcc_of_le zero_le_one]; exact Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hneg : (∫ y in (-1 : ℝ)..0, G_dens lam i (Real.sqrt u * y) * Real.sqrt (1 - y ^ 2)) =
        ∫ y in (0 : ℝ)..1, G_dens lam i (-(Real.sqrt u * y)) * Real.sqrt (1 - y ^ 2) := by
      have h := intervalIntegral.integral_comp_neg (fun y : ℝ ↦
        G_dens lam i (Real.sqrt u * y) * Real.sqrt (1 - y ^ 2)) (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero, mul_neg, neg_sq] at h
      exact h.symm
    rw [hneg, ← intervalIntegral.integral_add
      (by
        have hsub : ContinuousOn (fun y : ℝ ↦ G_dens lam i (-(Real.sqrt u * y)) * Real.sqrt (1 - y ^ 2))
            (uIcc 0 1) := by
          rw [uIcc_of_le zero_le_one]
          refine ContinuousOn.mul ?_ ((continuous_const.sub (continuous_pow 2)).sqrt).continuousOn
          intro y hy
          have hsy : |-(Real.sqrt u * y)| < Real.sqrt (h_bnd lam) := by
            rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg u)]
            exact (mul_le_of_le_one_right (Real.sqrt_nonneg u)
              (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)).trans_lt hs_lt
          have harg : ContinuousAt (fun z : ℝ ↦ -(Real.sqrt u * z)) y :=
            (continuousAt_const.mul continuousAt_id).neg
          have hc_G : ContinuousAt (fun z : ℝ ↦ G_dens lam i (-z)) (Real.sqrt u * y) :=
            (analyticAt_G_dens i hsy).continuousAt.comp continuousAt_neg
          exact (hc_G.comp (continuousAt_const.mul continuousAt_id :
            ContinuousAt (fun z : ℝ ↦ Real.sqrt u * z) y)).continuousWithinAt
        exact hsub.intervalIntegrable) hi2]
    have h_eq_T : (∫ y in (0 : ℝ)..1,
        (G_dens lam i (-(Real.sqrt u * y)) * Real.sqrt (1 - y ^ 2) +
          G_dens lam i (Real.sqrt u * y) * Real.sqrt (1 - y ^ 2))) =
        ∫ y in (0 : ℝ)..1, 2 * T_ext lam i (u * y ^ 2) * Real.sqrt (1 - y ^ 2) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le zero_le_one] at hy
      have huy_nn : 0 ≤ u * y ^ 2 := mul_nonneg hu_pos.le (sq_nonneg y)
      rw [T_ext_eq_T_norm i huy_nn]
      have hsq_uy : Real.sqrt (u * y ^ 2) = Real.sqrt u * y := by
        rw [Real.sqrt_mul hu_pos.le, Real.sqrt_sq hy.1]
      have hT_def : T_norm lam i (u * y ^ 2) =
          (G_dens lam i (Real.sqrt (u * y ^ 2)) + G_dens lam i (-Real.sqrt (u * y ^ 2))) / 2 := rfl
      rw [hT_def, hsq_uy]
      ring
    rw [h_eq_T]
    have hT_cont : ContinuousOn (fun y : ℝ ↦ 2 * T_ext lam i (u * y ^ 2) * Real.sqrt (1 - y ^ 2))
        (Real.sin '' uIcc 0 (Real.pi / 2)) := by
      rintro y ⟨θ, hθ, rfl⟩
      rw [uIcc_of_le (half_pos Real.pi_pos).le] at hθ
      have hu_sin : u * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam) :=
        ⟨mul_nonneg hu_pos.le (sq_nonneg _),
          (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one θ)).trans_lt hu.2⟩
      have ha_T : ContinuousAt (fun z : ℝ ↦ T_ext lam i (u * z ^ 2)) (Real.sin θ) :=
        (analyticAt_T_ext i hu_sin).continuousAt.comp (f := fun z : ℝ ↦ u * z ^ 2)
          (((hasDerivAt_id (Real.sin θ)).pow 2).const_mul u).continuousAt
      have ha_s : ContinuousAt (fun z : ℝ ↦ Real.sqrt (1 - z ^ 2)) (Real.sin θ) :=
        ((hasDerivAt_id (Real.sin θ)).pow 2).const_sub 1 |>.continuousAt.sqrt
      exact ((continuousAt_const.mul ha_T).mul ha_s).continuousWithinAt
    have hcov := intervalIntegral.integral_comp_mul_deriv'
      (a := (0 : ℝ)) (b := Real.pi / 2)
      (f := Real.sin) (f' := Real.cos)
      (g := fun y ↦ 2 * T_ext lam i (u * y ^ 2) * Real.sqrt (1 - y ^ 2))
      (fun θ _ ↦ Real.hasDerivAt_sin θ) Real.continuous_cos.continuousOn hT_cont
    simp only [Real.sin_zero, Real.sin_pi_div_two] at hcov
    rw [← hcov, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (half_pos Real.pi_pos).le] at hθ
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have h1s : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
    dsimp only [Function.comp_def]
    rw [h1s, Real.sqrt_sq hcos_nn]
    ring

/-- Trigonometric representation of `J_norm` on `[0, h_bnd lam)`. -/
lemma J_norm_eq_trig {lam u : ℝ} (i : ℤ) (hu : u ∈ Ico 0 (h_bnd lam)) :
    J_norm lam i u =
      2 * u * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * T_ext lam i (u * Real.sin θ ^ 2) := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp [J_norm, L_turn, R_turn, w_param_zero]
  · have hu_oo : u ∈ Ioo 0 (h_bnd lam) := ⟨hu_pos, hu.2⟩
    rw [mul_comm 2 u, mul_assoc, ← K_norm_eq_trig i hu, K_norm_eq_J_norm_div i hu_oo]
    field_simp [hu_pos.ne']

/-- Local uniform Taylor bound for `T_ext lam i` on compact `[0, u₀]` (`u₀ < h_bnd lam`). -/
private lemma T_ext_uniform_taylor_bound {lam u₀ : ℝ} (i : ℤ) (hu₀ : u₀ ∈ Ico 0 (h_bnd lam)) :
    ∃ (r_unif C_unif : ℝ), 0 < r_unif ∧ 0 ≤ C_unif ∧
      ∀ x ∈ Icc 0 u₀,
        (∀ k : ℕ, |iteratedDeriv k (T_ext lam i) x / (k ! : ℝ)| * r_unif ^ k ≤ C_unif) ∧
        (∀ h : ℝ, |h| < r_unif →
          HasSum (fun k : ℕ ↦ (iteratedDeriv k (T_ext lam i) x / (k ! : ℝ)) * h ^ k)
            (T_ext lam i (x + h))) := by
  have hloc : ∀ v ∈ Icc (0 : ℝ) u₀, ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ x ∈ Metric.ball v r,
        (∀ k : ℕ, |iteratedDeriv k (T_ext lam i) x / (k ! : ℝ)| * r ^ k ≤ C) ∧
        (∀ h : ℝ, |h| < r →
          HasSum (fun k : ℕ ↦ (iteratedDeriv k (T_ext lam i) x / (k ! : ℝ)) * h ^ k)
            (T_ext lam i (x + h))) := by
    intro v hv
    have hv_mem : v ∈ Ico 0 (h_bnd lam) := ⟨hv.1, hv.2.trans_lt hu₀.2⟩
    obtain ⟨R_rad, hball⟩ := (analyticAt_T_ext i hv_mem).hasFPowerSeriesAt
    obtain ⟨r', hr'0, hr'R⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hball.r_pos
    have hr'_pos : (0 : ℝ) < (r' : ℝ) := NNReal.coe_pos.mp (ENNReal.coe_pos.mp hr'0)
    let r : ℝ := (r' : ℝ) / 4
    have hr_pos : 0 < r := by positivity
    let a : ℕ → ℝ := fun n ↦ iteratedDeriv n (T_ext lam i) v / (n ! : ℝ)
    let r2_nn : ℝ≥0 := ⟨2 * r, by positivity⟩
    have hr2_lt : (r2_nn : ℝ≥0∞) < R_rad := by
      have hlt : 2 * r < (r' : ℝ) := by dsimp [r]; linarith
      have hr2_eq : (r2_nn : ℝ≥0∞) = ENNReal.ofReal (2 * r) :=
        (@ENNReal.ofReal_coe_nnreal r2_nn).symm
      rw [hr2_eq]
      exact ((ENNReal.ofReal_lt_ofReal_iff hr'_pos).mpr hlt).trans (by
        rw [ENNReal.ofReal_coe_nnreal]; exact hr'R)
    have hsum_2r : Summable (fun n : ℕ ↦ |a n| * (2 * r) ^ n) := by
      have hsn := (FormalMultilinearSeries.ofScalars ℝ a).summable_norm_mul_pow
        (r := r2_nn) (hr2_lt.trans_le hball.r_le)
      refine hsn.congr fun n ↦ ?_
      have hq : ‖FormalMultilinearSeries.ofScalars ℝ a n‖ = |a n| := by
        apply le_antisymm
        · refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun w ↦ ?_
          simp only [FormalMultilinearSeries.ofScalars, smul_apply,
            ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
          rw [List.prod_ofFn, Finset.abs_prod]
        · have h1 := (FormalMultilinearSeries.ofScalars ℝ a n).le_opNorm (fun _ ↦ (1 : ℝ))
          simpa [FormalMultilinearSeries.ofScalars, Real.norm_eq_abs] using h1
      rw [hq]
      rfl
    let C : ℝ := ∑' n : ℕ, |a n| * (2 * r) ^ n
    have hC_nn : 0 ≤ C := tsum_nonneg fun n ↦ by positivity
    refine ⟨r, C, hr_pos, hC_nn, fun x hx ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have h_abs_lt : ∀ r₁ : ℝ, 0 < r₁ → r₁ < 2 * r →
        Summable (fun n : ℕ ↦ |a n| * r₁ ^ n) := fun r₁ hr₁0 hr₁ ↦
      hsum_2r.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁0.le hr₁.le n) (abs_nonneg _)
    have h_eq_ball : ∀ y : ℝ, |y| < 2 * r →
        HasSum (fun n : ℕ ↦ a n * y ^ n) (T_ext lam i (v + y)) := by
      intro y hy
      have hball_y : y ∈ Metric.eball (0 : ℝ) R_rad := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
        have hlt : |y| < (r' : ℝ) := hy.trans (by dsimp [r]; linarith)
        exact ((ENNReal.ofReal_lt_ofReal_iff hr'_pos).mpr hlt).trans (by
          rw [ENNReal.ofReal_coe_nnreal]; exact hr'R)
      have hs := hball.hasSum hball_y
      convert hs using 1
      ext n
      simp [a, FormalMultilinearSeries.apply_eq_prod_smul_coeff, mul_comm]
    have h_series_x : ∀ k : ℕ,
        HasSum (fun m : ℕ ↦ ((m + k).descFactorial k : ℝ) * a (m + k) * (x - v) ^ m)
          (iteratedDeriv k (T_ext lam i) x) := by
      intro k
      have hps := powerSeries_iteratedDeriv_hasSum (R := 2 * r) (by positivity) h_abs_lt k
        (by linarith : |x - v| < 2 * r)
      have hev : (fun y : ℝ ↦ ∑' n : ℕ, a n * y ^ n) =ᶠ[𝓝 (x - v)]
          (fun y : ℝ ↦ T_ext lam i (v + y)) := by
        have hball_nhds : Metric.ball (0 : ℝ) (2 * r) ∈ 𝓝 (x - v) :=
          Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
        filter_upwards [hball_nhds] with y hy
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
        exact (h_eq_ball y hy).tsum_eq
      have hcomp_deriv : ∀ m : ℕ, ∀ z : ℝ,
          iteratedDeriv m (fun y : ℝ ↦ T_ext lam i (v + y)) z = iteratedDeriv m (T_ext lam i) (v + z) := by
        intro m
        induction m with
        | zero => intro z; simp
        | succ m ihm =>
          intro z
          rw [iteratedDeriv_succ, iteratedDeriv_succ]
          have hcongr : iteratedDeriv m (fun y : ℝ ↦ T_ext lam i (v + y)) =
              fun t : ℝ ↦ iteratedDeriv m (T_ext lam i) (v + t) := funext ihm
          rw [hcongr]
          by_cases hd : DifferentiableAt ℝ (iteratedDeriv m (T_ext lam i)) (v + z)
          · have h1 : HasDerivAt (fun t : ℝ ↦ iteratedDeriv m (T_ext lam i) (v + t))
                (deriv (iteratedDeriv m (T_ext lam i)) (v + z) * 1) z :=
              hd.hasDerivAt.comp z ((hasDerivAt_id z).const_add v)
            simpa using h1.deriv
          · have h2 : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ iteratedDeriv m (T_ext lam i) (v + t)) z := by
              intro hda
              have hda' : DifferentiableAt ℝ (fun w : ℝ ↦ iteratedDeriv m (T_ext lam i) (v + w))
                  ((v + z) - v) := by
                simpa only [add_sub_cancel_left] using hda
              have hc : DifferentiableAt ℝ
                  (fun t : ℝ ↦ (fun w : ℝ ↦ iteratedDeriv m (T_ext lam i) (v + w)) (t - v)) (v + z) :=
                DifferentiableAt.comp (g := fun w : ℝ ↦ iteratedDeriv m (T_ext lam i) (v + w))
                  (f := fun t : ℝ ↦ t - v) (v + z) hda'
                  ((hasDerivAt_id (v + z)).sub_const v).differentiableAt
              have heq : (fun t : ℝ ↦ iteratedDeriv m (T_ext lam i) (v + (t - v))) =
                  iteratedDeriv m (T_ext lam i) := by ext t; simp
              rw [heq] at hc
              exact hd hc
            rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt h2]
      have hcomp_k := hcomp_deriv k (x - v)
      rw [add_sub_cancel] at hcomp_k
      rw [hev.iteratedDeriv_eq k, hcomp_k] at hps
      exact hps
    have h_coeff_bound : ∀ k : ℕ, |iteratedDeriv k (T_ext lam i) x / (k ! : ℝ)| * r ^ k ≤ C := by
      intro k
      have hsum_x := h_series_x k
      have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h_div : HasSum (fun m : ℕ ↦
          (((m + k).choose k : ℝ) * a (m + k) * (x - v) ^ m) * r ^ k)
          ((iteratedDeriv k (T_ext lam i) x / (k ! : ℝ)) * r ^ k) := by
        have h1 := (hsum_x.div_const (k ! : ℝ)).mul_right (r ^ k)
        refine h1.congr_fun fun m ↦ ?_
        have hch : ((m + k).descFactorial k : ℝ) / (k ! : ℝ) = ((m + k).choose k : ℝ) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose (m + k) k]
          push_cast; field_simp [hk_ne]
        rw [← div_mul_eq_mul_div, mul_div_assoc, ← hch]
        ring
      have h_term : ∀ m : ℕ,
          ‖((m + k).choose k : ℝ) * a (m + k) * (x - v) ^ m * r ^ k‖ ≤
            |a (m + k)| * (2 * r) ^ (m + k) := fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hr_pos.le]
        have hch_le : ((m + k).choose k : ℝ) ≤ (2 : ℝ) ^ (m + k) := by
          have hnat : (m + k).choose k ≤ 2 ^ (m + k) :=
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_range.mpr (by omega))).trans_eq (Nat.sum_range_choose (m + k))
          exact_mod_cast hnat
        have hx_le : |x - v| ^ m ≤ r ^ m := pow_le_pow_left₀ (abs_nonneg _) hx.le m
        calc
          ((m + k).choose k : ℝ) * |a (m + k)| * |x - v| ^ m * r ^ k
            ≤ (2 : ℝ) ^ (m + k) * |a (m + k)| * r ^ m * r ^ k := by gcongr
          _ = |a (m + k)| * (2 * r) ^ (m + k) := by rw [mul_pow, pow_add]; ring
      have h_norm_sum : Summable (fun m : ℕ ↦
          ‖((m + k).choose k : ℝ) * a (m + k) * (x - v) ^ m * r ^ k‖) :=
        ((summable_nat_add_iff k).mpr hsum_2r).of_nonneg_of_le (fun _ ↦ by positivity) h_term
      rw [← abs_of_nonneg (pow_nonneg hr_pos.le k), ← abs_mul, ← h_div.tsum_eq]
      calc
        |∑' m : ℕ, ((m + k).choose k : ℝ) * a (m + k) * (x - v) ^ m * r ^ k|
          ≤ ∑' m : ℕ, ‖((m + k).choose k : ℝ) * a (m + k) * (x - v) ^ m * r ^ k‖ :=
            norm_tsum_le_tsum_norm h_norm_sum
        _ ≤ ∑' m : ℕ, |a (m + k)| * (2 * r) ^ (m + k) :=
            h_norm_sum.tsum_le_tsum h_term ((summable_nat_add_iff k).mpr hsum_2r)
        _ ≤ C := by
            have hsplit := hsum_2r.sum_add_tsum_nat_add k
            have hnn : 0 ≤ ∑ n ∈ Finset.range k, |a n| * (2 * r) ^ n :=
              Finset.sum_nonneg fun n _ ↦ by positivity
            dsimp [C]; linarith
    refine ⟨h_coeff_bound, fun h hh ↦ ?_⟩
    let q_x := FormalMultilinearSeries.ofScalars ℝ
      (fun k : ℕ ↦ iteratedDeriv k (T_ext lam i) x / (k ! : ℝ))
    have h_ana_ball : AnalyticOn ℝ (T_ext lam i) (Metric.eball x (ENNReal.ofReal r)) := by
      intro z hz
      rw [Metric.mem_eball, eDist_eq_eNorm_sub, Real.eNorm_eq_ofReal_abs] at hz
      have hz_r : |z - x| < r := (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hz
      have hz_v : z ∈ Metric.eball v R_rad := by
        rw [Metric.mem_eball, eDist_eq_eNorm_sub, Real.eNorm_eq_ofReal_abs]
        have hlt : |z - v| < (r' : ℝ) := by
          have : |z - v| ≤ |z - x| + |x - v| := by simpa using abs_add_le (z - x) (x - v)
          dsimp [r] at *; linarith
        exact ((ENNReal.ofReal_lt_ofReal_iff hr'_pos).mpr hlt).trans (by
          rw [ENNReal.ofReal_coe_nnreal]; exact hr'R)
      exact (hball.analyticAt_of_mem hz_v).analyticWithinAt
    have h_rad_x : ENNReal.ofReal r ≤ q_x.radius := by
      refine ENNReal.le_of_forall_nnreal_lt fun r₁ hr₁ ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal] at hr₁
      have hr₁_lt : (r₁ : ℝ) < r := (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hr₁
      have h_summ_x : Summable (fun k : ℕ ↦ ‖q_x k‖ * (r₁ : ℝ) ^ k) := by
        refine (Summable.mul_left C (summable_geometric_of_lt_one (div_nonneg (NNReal.coe_nonneg _) hr_pos.le)
          ((div_lt_one hr_pos).mpr hr₁_lt))).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
        have hqn : ‖q_x k‖ = |iteratedDeriv k (T_ext lam i) x / (k ! : ℝ)| := by
          apply le_antisymm
          · refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun w ↦ ?_
            simp only [q_x, FormalMultilinearSeries.ofScalars, smul_apply,
              ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
            rw [List.prod_ofFn, Finset.abs_prod]
          · have h1 := (q_x k).le_opNorm (fun _ ↦ (1 : ℝ))
            simp only [q_x, FormalMultilinearSeries.ofScalars, smul_apply,
              ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul,
              List.prod_ofFn, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              one_pow, mul_one, Real.norm_eq_abs, abs_one] at h1
            exact h1
        rw [hqn]
        have hpow_r : (r₁ : ℝ) ^ k = r ^ k * ((r₁ : ℝ) / r) ^ k := by
          have hdiv : ((r₁ : ℝ) / r) ^ k * r ^ k = (r₁ : ℝ) ^ k := by
            rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hr_pos.ne')]
          rw [mul_comm (r ^ k), hdiv]
        calc
          |iteratedDeriv k (T_ext lam i) x / (k ! : ℝ)| * (r₁ : ℝ) ^ k
            = (|iteratedDeriv k (T_ext lam i) x / (k ! : ℝ)| * r ^ k) * ((r₁ : ℝ) / r) ^ k := by
                rw [hpow_r, mul_assoc]
          _ ≤ C * ((r₁ : ℝ) / r) ^ k := by gcongr; exact h_coeff_bound k
      exact q_x.le_radius_of_summable_norm h_summ_x
    have h_sub_fps := h_ana_ball.hasFPowerSeriesOnSubball (ENNReal.ofReal_pos.mpr hr_pos) h_rad_x
    have hh_ball : h ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal r) := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hh
    have hs := h_sub_fps.hasSum hh_ball
    convert hs using 1
    ext k
    simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff, mul_comm]
  choose r C hr_pos hC_nn hprop using fun v : {v : ℝ // v ∈ Icc (0 : ℝ) u₀} ↦ hloc v.1 v.2
  have hcov : Icc (0 : ℝ) u₀ ⊆ ⋃ v : {v : ℝ // v ∈ Icc (0 : ℝ) u₀}, Metric.ball v.1 (r v) :=
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun v : {v : ℝ // v ∈ Icc (0 : ℝ) u₀} ↦ Metric.ball v.1 (r v))
    (fun _ ↦ Metric.isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    have h0 : (0 : ℝ) ∈ Icc 0 u₀ := ⟨le_rfl, hu₀.1⟩
    obtain ⟨v, hv_mem, _⟩ := Set.mem_iUnion₂.mp (hs h0)
    exact ⟨v, hv_mem⟩
  let r_unif : ℝ := s.inf' hs_ne r
  let C_unif : ℝ := s.sup' hs_ne C
  have hr_unif_pos : 0 < r_unif := by
    rw [Finset.lt_inf'_iff]; exact fun v _ ↦ hr_pos v
  have hC_unif_nn : 0 ≤ C_unif := by
    obtain ⟨v, hv⟩ := hs_ne
    exact (hC_nn v).trans (Finset.le_sup' C hv)
  refine ⟨r_unif, C_unif, hr_unif_pos, hC_unif_nn, fun x hx ↦ ?_⟩
  obtain ⟨v, hv_mem, hx_ball⟩ := Set.mem_iUnion₂.mp (hs hx)
  have hrv : r_unif ≤ r v := Finset.inf'_le r hv_mem
  have hCv : C v ≤ C_unif := Finset.le_sup' C hv_mem
  have hp := hprop v x hx_ball
  refine ⟨fun k ↦ ?_, fun h hh ↦ hp.2 h (hh.trans_le hrv)⟩
  calc
    |iteratedDeriv k (T_ext lam i) x / (k ! : ℝ)| * r_unif ^ k
      ≤ |iteratedDeriv k (T_ext lam i) x / (k ! : ℝ)| * (r v) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_unif_pos.le hrv k) (abs_nonneg _)
    _ ≤ C v := hp.1 k
    _ ≤ C_unif := hCv

/-- `K_norm lam i` is analytic at every `u₀ ∈ [0, h_bnd lam)`. -/
lemma analyticAt_K_norm {lam u₀ : ℝ} (i : ℤ) (hu₀ : u₀ ∈ Ico 0 (h_bnd lam)) :
    AnalyticAt ℝ (K_norm lam i) u₀ := by
  rcases eq_or_lt_of_le hu₀.1 with rfl | hu₀_pos
  · exact analyticAt_K_norm_zero lam i
  · obtain ⟨r_unif, C_unif, hr_pos, hC_nn, hbound⟩ := T_ext_uniform_taylor_bound i hu₀
    let K_trig : ℝ → ℝ := fun u ↦
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * T_ext lam i (u * Real.sin θ ^ 2)
    let c_ser : ℕ → ℝ := fun k ↦
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ ^ 2 * Real.sin θ ^ (2 * k) *
          (iteratedDeriv k (T_ext lam i) (u₀ * Real.sin θ ^ 2) / (k ! : ℝ))
    have h_ana_K : AnalyticAt ℝ K_trig u₀ := by
      let p := FormalMultilinearSeries.ofScalars ℝ c_ser
      have h_rad : ENNReal.ofReal (r_unif / 2) ≤ p.radius := by
        let r_half : ℝ≥0 := ⟨r_unif / 2, by positivity⟩
        have h_sum : Summable (fun k : ℕ ↦ ‖p k‖ * (r_half : ℝ) ^ k) := by
          refine (Summable.mul_left (Real.pi * C_unif) (summable_geometric_of_lt_one (by norm_num)
            (by norm_num : (1 / 2 : ℝ) < 1))).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
          have hpn : ‖p k‖ = |c_ser k| := by
            apply le_antisymm
            · refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun w ↦ ?_
              simp only [p, FormalMultilinearSeries.ofScalars, smul_apply,
                ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
              rw [List.prod_ofFn, Finset.abs_prod]
            · have h1 := (p k).le_opNorm (fun _ ↦ (1 : ℝ))
              simpa [p, FormalMultilinearSeries.ofScalars, Real.norm_eq_abs] using h1
          have hc_le : |c_ser k| * (r_unif / 2) ^ k ≤ Real.pi * C_unif * (1 / 2 : ℝ) ^ k := by
            dsimp [c_ser]
            rw [abs_mul, abs_of_nonneg zero_le_two]
            have h_int_le : |∫ θ in (0 : ℝ)..(Real.pi / 2),
                Real.cos θ ^ 2 * Real.sin θ ^ (2 * k) *
                  (iteratedDeriv k (T_ext lam i) (u₀ * Real.sin θ ^ 2) / (k ! : ℝ))| ≤
                (C_unif / r_unif ^ k) * (Real.pi / 2) := by
              have h_bound_pt : ∀ θ ∈ uIoc (0 : ℝ) (Real.pi / 2),
                  ‖Real.cos θ ^ 2 * Real.sin θ ^ (2 * k) *
                    (iteratedDeriv k (T_ext lam i) (u₀ * Real.sin θ ^ 2) / (k ! : ℝ))‖ ≤
                    C_unif / r_unif ^ k := fun θ _ ↦ by
                have hv_mem : u₀ * Real.sin θ ^ 2 ∈ Icc 0 u₀ :=
                  ⟨mul_nonneg hu₀.1 (sq_nonneg _),
                    mul_le_of_le_one_right hu₀.1 (Real.sin_sq_le_one θ)⟩
                have hk_le : |iteratedDeriv k (T_ext lam i) (u₀ * Real.sin θ ^ 2) / (k ! : ℝ)| ≤
                    C_unif / r_unif ^ k := (le_div_iff₀ (pow_pos hr_pos k)).mpr ((hbound _ hv_mem).1 k)
                have hcos_le : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
                have hsin_le : Real.sin θ ^ (2 * k) ≤ 1 := by
                  rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) (Real.sin_sq_le_one θ)
                rw [Real.norm_eq_abs, abs_mul, abs_mul,
                  abs_of_nonneg (sq_nonneg _),
                  abs_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k)]
                calc
                  Real.cos θ ^ 2 * Real.sin θ ^ (2 * k) *
                      |iteratedDeriv k (T_ext lam i) (u₀ * Real.sin θ ^ 2) / (k ! : ℝ)|
                    ≤ 1 * 1 * (C_unif / r_unif ^ k) := by
                      gcongr
                      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
                  _ = C_unif / r_unif ^ k := by ring
              simpa [Real.norm_eq_abs, abs_of_nonneg (half_pos Real.pi_pos).le, mul_comm] using
                intervalIntegral.norm_integral_le_of_norm_le_const h_bound_pt
            calc
              2 * |∫ θ in (0 : ℝ)..(Real.pi / 2), _| * (r_unif / 2) ^ k
                ≤ 2 * ((C_unif / r_unif ^ k) * (Real.pi / 2)) * (r_unif / 2) ^ k := by gcongr
              _ = Real.pi * C_unif * (1 / 2 : ℝ) ^ k := by
                  rw [div_pow, one_div_pow]
                  have hr_ne : r_unif ^ k ≠ 0 := pow_ne_zero k hr_pos.ne'
                  calc
                    2 * (C_unif / r_unif ^ k * (Real.pi / 2)) * (r_unif ^ k / 2 ^ k)
                      = Real.pi * C_unif * (r_unif ^ k / r_unif ^ k) * (2 ^ k)⁻¹ := by ring
                    _ = Real.pi * C_unif * (1 / 2 ^ k) := by rw [div_self hr_ne, mul_one, one_div]
          rw [hpn]
          exact hc_le
        have h_coe : ENNReal.ofReal (r_unif / 2) = (r_half : ℝ≥0∞) := @ENNReal.ofReal_coe_nnreal r_half
        rw [h_coe]
        exact p.le_radius_of_summable_norm h_sum
      have h_fps : HasFPowerSeriesOnBall K_trig p u₀ (ENNReal.ofReal (r_unif / 2)) := by
        refine ⟨h_rad, ENNReal.ofReal_pos.mpr (by positivity), fun {h} hh ↦ ?_⟩
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs] at hh
        have hh_lt : |h| < r_unif / 2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hh
        have hh_r : |h| < r_unif := hh_lt.trans (by linarith)
        let F : ℕ → ℝ → ℝ := fun k θ ↦
          2 * (Real.cos θ ^ 2 * Real.sin θ ^ (2 * k) *
            (iteratedDeriv k (T_ext lam i) (u₀ * Real.sin θ ^ 2) / (k ! : ℝ)) * h ^ k)
        let f_lim : ℝ → ℝ := fun θ ↦ 2 * (Real.cos θ ^ 2 * T_ext lam i ((u₀ + h) * Real.sin θ ^ 2))
        let B : ℕ → ℝ := fun k ↦ 2 * C_unif * (|h| / r_unif) ^ k
        have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (volume.restrict (uIoc 0 (Real.pi / 2))) := by
          intro k
          have hv_cont : Continuous (fun θ : ℝ ↦ iteratedDeriv k (T_ext lam i) (u₀ * Real.sin θ ^ 2)) := by
            rw [continuous_iff_continuousAt]
            intro θ
            have hv_mem : u₀ * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam) :=
              ⟨mul_nonneg hu₀.1 (sq_nonneg _),
                (mul_le_of_le_one_right hu₀.1 (Real.sin_sq_le_one θ)).trans_lt hu₀.2⟩
            exact continuousAt_comp_u_mul_sin_sq
              (analyticAt_iteratedDeriv_self (analyticAt_T_ext i hv_mem) k).continuousAt
          have hFc : Continuous (F k) :=
            continuous_const.mul (((((Real.continuous_cos.pow 2).mul
              (Real.continuous_sin.pow (2 * k))).mul (hv_cont.div_const _))).mul continuous_const)
          exact hFc.continuousOn.aestronglyMeasurable measurableSet_uIoc
        have h_bound_pt : ∀ k : ℕ, ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (Real.pi / 2) → ‖F k θ‖ ≤ B k := by
          intro k
          refine Filter.Eventually.of_forall fun θ _ ↦ ?_
          have hv_mem : u₀ * Real.sin θ ^ 2 ∈ Icc 0 u₀ :=
            ⟨mul_nonneg hu₀.1 (sq_nonneg _),
              mul_le_of_le_one_right hu₀.1 (Real.sin_sq_le_one θ)⟩
          have hk_le : |iteratedDeriv k (T_ext lam i) (u₀ * Real.sin θ ^ 2) / (k ! : ℝ)| ≤
              C_unif / r_unif ^ k := (le_div_iff₀ (pow_pos hr_pos k)).mpr ((hbound _ hv_mem).1 k)
          have hcos_le : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
          have hsin_le : Real.sin θ ^ (2 * k) ≤ 1 := by
            rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) (Real.sin_sq_le_one θ)
          dsimp [F, B]
          rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2),
            abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (sq_nonneg (Real.cos θ)),
            abs_pow (Real.sin θ) (2 * k), abs_pow h k]
          have habs_sin : |Real.sin θ| ^ (2 * k) ≤ 1 := by
            rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) (by simpa [sq_abs] using Real.sin_sq_le_one θ)
          calc
            2 * (Real.cos θ ^ 2 * |Real.sin θ| ^ (2 * k) *
                |iteratedDeriv k (T_ext lam i) (u₀ * Real.sin θ ^ 2) / (k ! : ℝ)| * |h| ^ k)
              ≤ 2 * (1 * 1 * (C_unif / r_unif ^ k) * |h| ^ k) := by gcongr
            _ = 2 * C_unif * (|h| / r_unif) ^ k := by rw [div_pow]; ring
        have hB_sum : Summable B :=
          (summable_geometric_of_lt_one (by positivity) ((div_lt_one hr_pos).mpr hh_r)).mul_left _
        have h_pt_hasSum : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (Real.pi / 2) →
            HasSum (fun k : ℕ ↦ F k θ) (f_lim θ) := by
          refine Filter.Eventually.of_forall fun θ _ ↦ ?_
          have hv_mem : u₀ * Real.sin θ ^ 2 ∈ Icc 0 u₀ :=
            ⟨mul_nonneg hu₀.1 (sq_nonneg _),
              mul_le_of_le_one_right hu₀.1 (Real.sin_sq_le_one θ)⟩
          have hh_sin : |h * Real.sin θ ^ 2| < r_unif := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin θ))]
            exact (mul_le_of_le_one_right (abs_nonneg h) (Real.sin_sq_le_one θ)).trans_lt hh_r
          have hs_t := ((hbound _ hv_mem).2 (h * Real.sin θ ^ 2) hh_sin).mul_left (2 * Real.cos θ ^ 2)
          have h_lim_eq : f_lim θ = 2 * Real.cos θ ^ 2 * T_ext lam i (u₀ * Real.sin θ ^ 2 + h * Real.sin θ ^ 2) := by
            dsimp [f_lim]; rw [add_mul, mul_assoc]
          rw [h_lim_eq]
          exact hs_t.congr_fun fun k ↦ by
            dsimp [F]
            rw [mul_pow, ← pow_mul]
            ring
        have h_int_sum := intervalIntegral.hasSum_integral_of_dominated_convergence
          (fun k _ ↦ B k) hF_meas h_bound_pt (Filter.Eventually.of_forall fun _ _ ↦ hB_sum)
          intervalIntegrable_const h_pt_hasSum
        have h_lim_int : (∫ θ in (0 : ℝ)..(Real.pi / 2), f_lim θ) = K_trig (u₀ + h) := by
          dsimp [f_lim, K_trig]
          rw [intervalIntegral.integral_const_mul]
        rw [h_lim_int] at h_int_sum
        refine h_int_sum.congr_fun fun k ↦ ?_
        have hF_eq : (∫ θ in (0 : ℝ)..(Real.pi / 2), F k θ) = p k (fun _ ↦ h) := by
          have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2), F k θ) =
              2 * (∫ θ in (0 : ℝ)..(Real.pi / 2),
                Real.cos θ ^ 2 * Real.sin θ ^ (2 * k) *
                  (iteratedDeriv k (T_ext lam i) (u₀ * Real.sin θ ^ 2) / (k ! : ℝ))) * h ^ k := by
            dsimp [F]
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
            ring
          rw [hcongr]
          simp [p, c_ser, FormalMultilinearSeries.apply_eq_prod_smul_coeff, mul_comm]
        exact hF_eq.symm
      exact h_fps.analyticAt
    have hev : K_trig =ᶠ[𝓝 u₀] K_norm lam i := by
      filter_upwards [Ioo_mem_nhds hu₀_pos hu₀.2] with u hu
      exact (K_norm_eq_trig i ⟨hu.1.le, hu.2⟩).symm
    exact h_ana_K.congr hev

lemma contDiffAt_K_norm {lam u : ℝ} (i : ℤ) (hu : u ∈ Ico 0 (h_bnd lam)) :
    ContDiffAt ℝ ⊤ (K_norm lam i) u :=
  (analyticAt_K_norm i hu).contDiffAt

lemma contDiffOn_K_norm (lam : ℝ) (i : ℤ) :
    ContDiffOn ℝ ⊤ (K_norm lam i) (Ico 0 (h_bnd lam)) :=
  fun _ hu ↦ (contDiffAt_K_norm i hu).contDiffWithinAt

lemma K_norm_pos {lam u : ℝ} (hu : u ∈ Ico 0 (h_bnd lam)) : 0 < K_norm lam 0 u := by
  rw [K_norm_eq_trig 0 hu]
  have hcont : ContinuousOn (fun θ : ℝ ↦ Real.cos θ ^ 2 * T_ext lam 0 (u * Real.sin θ ^ 2))
      (Icc 0 (Real.pi / 2)) := by
    refine ContinuousOn.mul (Real.continuous_cos.pow 2).continuousOn ?_
    intro θ _
    have hv_mem : u * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam) :=
      ⟨mul_nonneg hu.1 (sq_nonneg _),
        (mul_le_of_le_one_right hu.1 (Real.sin_sq_le_one θ)).trans_lt hu.2⟩
    exact (continuousAt_comp_u_mul_sin_sq (analyticAt_T_ext 0 hv_mem).continuousAt).continuousWithinAt
  have hnn : ∀ θ ∈ Ioc (0 : ℝ) (Real.pi / 2),
      0 ≤ Real.cos θ ^ 2 * T_ext lam 0 (u * Real.sin θ ^ 2) := fun θ _ ↦ by
    have hv_mem : u * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam) :=
      ⟨mul_nonneg hu.1 (sq_nonneg _),
        (mul_le_of_le_one_right hu.1 (Real.sin_sq_le_one θ)).trans_lt hu.2⟩
    exact mul_nonneg (sq_nonneg _) (T_ext_pos 0 hv_mem).le
  have hpos : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * T_ext lam 0 (u * Real.sin θ ^ 2) := by
    refine intervalIntegral.integral_pos (half_pos Real.pi_pos) hcont hnn ⟨Real.pi / 4,
      ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    have hcos : 0 < Real.cos (Real.pi / 4) ^ 2 := by
      rw [Real.cos_pi_div_four]; positivity
    have hv_mem : u * Real.sin (Real.pi / 4) ^ 2 ∈ Ico 0 (h_bnd lam) :=
      ⟨mul_nonneg hu.1 (sq_nonneg _),
        (mul_le_of_le_one_right hu.1 (Real.sin_sq_le_one _)).trans_lt hu.2⟩
    exact mul_pos hcos (T_ext_pos 0 hv_mem)
  linarith

lemma analyticAt_ξ_norm {lam u : ℝ} (hu : u ∈ Ico 0 (h_bnd lam)) :
    AnalyticAt ℝ (ξ_norm lam) u :=
  (analyticAt_K_norm 1 hu).div (analyticAt_K_norm 0 hu) (K_norm_pos hu).ne'

lemma analyticAt_η_norm {lam u : ℝ} (hu : u ∈ Ico 0 (h_bnd lam)) :
    AnalyticAt ℝ (η_norm lam) u :=
  (analyticAt_K_norm (-1) hu).div (analyticAt_K_norm 0 hu) (K_norm_pos hu).ne'

lemma contDiffAt_ξ_norm {lam u : ℝ} (hu : u ∈ Ico 0 (h_bnd lam)) :
    ContDiffAt ℝ ⊤ (ξ_norm lam) u :=
  (analyticAt_ξ_norm hu).contDiffAt

lemma contDiffOn_ξ_norm (lam : ℝ) :
    ContDiffOn ℝ ⊤ (ξ_norm lam) (Ico 0 (h_bnd lam)) :=
  fun _ hu ↦ (contDiffAt_ξ_norm hu).contDiffWithinAt

lemma contDiffAt_η_norm {lam u : ℝ} (hu : u ∈ Ico 0 (h_bnd lam)) :
    ContDiffAt ℝ ⊤ (η_norm lam) u :=
  (analyticAt_η_norm hu).contDiffAt

lemma contDiffOn_η_norm (lam : ℝ) :
    ContDiffOn ℝ ⊤ (η_norm lam) (Ico 0 (h_bnd lam)) :=
  fun _ hu ↦ (contDiffAt_η_norm hu).contDiffWithinAt

lemma contDiffOn_J_norm (lam : ℝ) (i : ℤ) :
    ContDiffOn ℝ ⊤ (J_norm lam i) (Ico 0 (h_bnd lam)) := by
  have h_eq : Set.EqOn (J_norm lam i) (fun u ↦ u * K_norm lam i u) (Ico 0 (h_bnd lam)) := by
    intro u hu
    dsimp only
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · simp [J_norm, L_turn, R_turn, w_param_zero]
    · rw [K_norm_eq_J_norm_div i ⟨hu_pos, hu.2⟩]
      field_simp [hu_pos.ne']
  exact (contDiffOn_id.mul (contDiffOn_K_norm lam i)).congr h_eq

lemma contDiffOn_ξ_ratio {V : ℝ → ℝ} {p c_p lam : ℝ} (hp : 0 < p) (hc : 0 < c_p)
    (hV : ∀ x, V (p * x) - V p = c_p * U0 lam x) :
    ContDiffOn ℝ ⊤ (ξ_ratio V p) (Ico (V p) (V p + c_p * h_bnd lam)) := by
  have h_eq : Set.EqOn (ξ_ratio V p) (fun h ↦ p * ξ_norm lam ((h - V p) / c_p))
      (Ico (V p) (V p + c_p * h_bnd lam)) := fun h hh ↦ ξ_ratio_scaling hp hc hV hh
  have hmaps : Set.MapsTo (fun h : ℝ ↦ (h - V p) / c_p) (Ico (V p) (V p + c_p * h_bnd lam))
      (Ico 0 (h_bnd lam)) := fun h hh ↦
    ⟨div_nonneg (sub_nonneg.mpr hh.1) hc.le, (div_lt_iff₀ hc).mpr (by linarith [hh.2])⟩
  have hlin : ContDiff ℝ ⊤ (fun h : ℝ ↦ (h - V p) / c_p) :=
    (contDiff_id.sub contDiff_const).div_const c_p
  exact (contDiffOn_const.mul ((contDiffOn_ξ_norm lam).comp hlin.contDiffOn hmaps)).congr h_eq

lemma contDiffOn_η_ratio {V : ℝ → ℝ} {p c_p lam : ℝ} (hp : 0 < p) (hc : 0 < c_p)
    (hV : ∀ x, V (p * x) - V p = c_p * U0 lam x) :
    ContDiffOn ℝ ⊤ (η_ratio V p) (Ico (V p) (V p + c_p * h_bnd lam)) := by
  have h_eq : Set.EqOn (η_ratio V p) (fun h ↦ (1 / p) * η_norm lam ((h - V p) / c_p))
      (Ico (V p) (V p + c_p * h_bnd lam)) := fun h hh ↦ η_ratio_scaling hp hc hV hh
  have hmaps : Set.MapsTo (fun h : ℝ ↦ (h - V p) / c_p) (Ico (V p) (V p + c_p * h_bnd lam))
      (Ico 0 (h_bnd lam)) := fun h hh ↦
    ⟨div_nonneg (sub_nonneg.mpr hh.1) hc.le, (div_lt_iff₀ hc).mpr (by linarith [hh.2])⟩
  have hlin : ContDiff ℝ ⊤ (fun h : ℝ ↦ (h - V p) / c_p) :=
    (contDiff_id.sub contDiff_const).div_const c_p
  exact (contDiffOn_const.mul ((contDiffOn_η_norm lam).comp hlin.contDiffOn hmaps)).congr h_eq

/-- Differentiation under the integral sign on `[0, π/2]` for `w θ * T_ext(i, u sin^2 θ)`. -/
private lemma hasDerivAt_integral_sin_sq_T_ext {lam u₀ : ℝ} (i : ℤ) (hu₀ : u₀ ∈ Ioo 0 (h_bnd lam))
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 (Real.pi / 2))) :
    HasDerivAt
      (fun u ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * T_ext lam i (u * Real.sin θ ^ 2))
      (∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * Real.sin θ ^ 2 * deriv (T_ext lam i) (u₀ * Real.sin θ ^ 2))
      u₀ := by
  let u₁ : ℝ := (u₀ + h_bnd lam) / 2
  have hu₁_mem : u₁ ∈ Ico 0 (h_bnd lam) :=
    ⟨by dsimp [u₁]; linarith [hu₀.1, hu₀.2], by dsimp [u₁]; linarith [hu₀.2]⟩
  obtain ⟨r_unif, C_unif, hr_pos, hC_nn, hbound⟩ := T_ext_uniform_taylor_bound i hu₁_mem
  let δ : ℝ := min (u₀ / 2) ((h_bnd lam - u₀) / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hu₀.1) (by linarith [hu₀.2])
  obtain ⟨Cw, hCw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hCw_nn : 0 ≤ Cw := by
    have := hCw 0 ⟨le_rfl, (half_pos Real.pi_pos).le⟩
    exact (norm_nonneg _).trans this
  let M : ℝ := Cw * (C_unif / r_unif)
  have h_ball_mem : Metric.ball u₀ δ ∈ 𝓝 u₀ := Metric.ball_mem_nhds u₀ hδ_pos
  have hu_in : ∀ u ∈ Metric.ball u₀ δ, u ∈ Icc 0 u₁ := fun u hu ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have h1 : |u - u₀| < u₀ / 2 := (lt_min_iff.mp hu).1
    have h2 : |u - u₀| < (h_bnd lam - u₀) / 4 := (lt_min_iff.mp hu).2
    refine ⟨by linarith [abs_lt.mp h1], by dsimp [u₁]; linarith [abs_lt.mp h2]⟩
  have hw_uIoc : ContinuousOn w (uIoc 0 (Real.pi / 2)) :=
    hw.mono (by rw [uIoc_of_le (half_pos Real.pi_pos).le]; exact Ioc_subset_Icc_self)
  have hw_uIcc : ContinuousOn w (uIcc 0 (Real.pi / 2)) :=
    hw.mono (by rw [uIcc_of_le (half_pos Real.pi_pos).le])
  have h_meas : ∀ᶠ u in 𝓝 u₀,
      AEStronglyMeasurable (fun θ ↦ w θ * T_ext lam i (u * Real.sin θ ^ 2))
        (volume.restrict (uIoc 0 (Real.pi / 2))) := by
    filter_upwards [h_ball_mem] with u hu
    have hu_mem := hu_in u hu
    refine ContinuousOn.aestronglyMeasurable (fun θ hθ ↦ ?_) measurableSet_uIoc
    rw [uIoc_of_le (half_pos Real.pi_pos).le] at hθ
    have hv_mem : u * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam) :=
      ⟨mul_nonneg hu_mem.1 (sq_nonneg _),
        (mul_le_of_le_one_right hu_mem.1 (Real.sin_sq_le_one θ)).trans_lt (hu_mem.2.trans_lt hu₁_mem.2)⟩
    exact (hw_uIoc θ (by rwa [uIoc_of_le (half_pos Real.pi_pos).le])).mul
      (continuousAt_comp_u_mul_sin_sq (analyticAt_T_ext i hv_mem).continuousAt).continuousWithinAt
  have h_int : IntervalIntegrable (fun θ ↦ w θ * T_ext lam i (u₀ * Real.sin θ ^ 2))
      volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable fun θ hθ ↦ ?_
    rw [uIcc_of_le (half_pos Real.pi_pos).le] at hθ
    have hv_mem : u₀ * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam) :=
      ⟨mul_nonneg hu₀.1.le (sq_nonneg _),
        (mul_le_of_le_one_right hu₀.1.le (Real.sin_sq_le_one θ)).trans_lt hu₀.2⟩
    exact (hw_uIcc θ (by rwa [uIcc_of_le (half_pos Real.pi_pos).le])).mul
      (continuousAt_comp_u_mul_sin_sq (analyticAt_T_ext i hv_mem).continuousAt).continuousWithinAt
  have h_meas' : AEStronglyMeasurable
      (fun θ ↦ w θ * Real.sin θ ^ 2 * deriv (T_ext lam i) (u₀ * Real.sin θ ^ 2))
      (volume.restrict (uIoc 0 (Real.pi / 2))) := by
    refine ContinuousOn.aestronglyMeasurable (fun θ hθ ↦ ?_) measurableSet_uIoc
    rw [uIoc_of_le (half_pos Real.pi_pos).le] at hθ
    have hv_mem : u₀ * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam) :=
      ⟨mul_nonneg hu₀.1.le (sq_nonneg _),
        (mul_le_of_le_one_right hu₀.1.le (Real.sin_sq_le_one θ)).trans_lt hu₀.2⟩
    exact ((hw_uIoc θ (by rwa [uIoc_of_le (half_pos Real.pi_pos).le])).mul
      (((Real.hasDerivAt_sin θ).pow 2).continuousAt.continuousWithinAt)).mul
      (continuousAt_comp_u_mul_sin_sq (analyticAt_T_ext i hv_mem).deriv.continuousAt).continuousWithinAt
  have h_bound : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (Real.pi / 2) →
      ∀ u ∈ Metric.ball u₀ δ,
        ‖w θ * Real.sin θ ^ 2 * deriv (T_ext lam i) (u * Real.sin θ ^ 2)‖ ≤ M := by
    refine Filter.Eventually.of_forall fun θ hθ u hu ↦ ?_
    rw [uIoc_of_le (half_pos Real.pi_pos).le] at hθ
    have hu_mem := hu_in u hu
    have hv_mem : u * Real.sin θ ^ 2 ∈ Icc 0 u₁ :=
      ⟨mul_nonneg hu_mem.1 (sq_nonneg _), mul_le_of_le_one_right hu_mem.1 (Real.sin_sq_le_one θ) |>.trans hu_mem.2⟩
    have h1 : |deriv (T_ext lam i) (u * Real.sin θ ^ 2)| ≤ C_unif / r_unif := by
      have hk := (hbound _ hv_mem).1 1
      simp only [Nat.factorial_one, Nat.cast_one, div_one, pow_one] at hk
      rw [iteratedDeriv_one] at hk
      exact (le_div_iff₀ hr_pos).mpr hk
    have hsin_le : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    have hcw : ‖w θ‖ ≤ Cw := hCw θ ⟨hθ.1.le, hθ.2⟩
    rw [Real.norm_eq_abs] at hcw
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.sin θ))]
    calc
      |w θ| * Real.sin θ ^ 2 * |deriv (T_ext lam i) (u * Real.sin θ ^ 2)|
        ≤ Cw * 1 * (C_unif / r_unif) := by gcongr
      _ = M := by dsimp [M]; ring
  have h_diff : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (Real.pi / 2) →
      ∀ u ∈ Metric.ball u₀ δ,
        HasDerivAt (fun t ↦ w θ * T_ext lam i (t * Real.sin θ ^ 2))
          (w θ * Real.sin θ ^ 2 * deriv (T_ext lam i) (u * Real.sin θ ^ 2)) u := by
    refine Filter.Eventually.of_forall fun θ _ u hu ↦ ?_
    have hu_mem := hu_in u hu
    have hv_mem : u * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam) :=
      ⟨mul_nonneg hu_mem.1 (sq_nonneg _),
        (mul_le_of_le_one_right hu_mem.1 (Real.sin_sq_le_one θ)).trans_lt (hu_mem.2.trans_lt hu₁_mem.2)⟩
    have hT := hasDerivAt_T_ext_mul_sin_sq i hv_mem
    exact (hT.const_mul (w θ)).congr_deriv (by ring)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    h_ball_mem h_meas h_int h_meas' h_bound intervalIntegrable_const h_diff).2

private lemma integral_cos_sq_add_sin_sq_deriv {g g' : ℝ → ℝ} (u : ℝ)
    (h_int_g : IntervalIntegrable (fun θ ↦ g (u * Real.sin θ ^ 2)) volume 0 (Real.pi / 2))
    (h_int_dg : IntervalIntegrable (fun θ ↦ 2 * u * Real.cos θ ^ 2 * Real.sin θ ^ 2 * g' (u * Real.sin θ ^ 2))
      volume 0 (Real.pi / 2))
    (h_deriv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x : ℝ ↦ g (u * Real.sin x ^ 2))
        (g' (u * Real.sin θ ^ 2) * (u * (2 * Real.sin θ * Real.cos θ))) θ) :
    2 * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * g (u * Real.sin θ ^ 2)) +
      (2 * u) * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * Real.sin θ ^ 2 * g' (u * Real.sin θ ^ 2)) =
    ∫ θ in (0 : ℝ)..(Real.pi / 2), g (u * Real.sin θ ^ 2) := by
  let F : ℝ → ℝ := fun θ ↦ Real.sin θ * Real.cos θ * g (u * Real.sin θ ^ 2)
  let F' : ℝ → ℝ := fun θ ↦
    (Real.cos θ ^ 2 - Real.sin θ ^ 2) * g (u * Real.sin θ ^ 2) +
      2 * u * Real.cos θ ^ 2 * Real.sin θ ^ 2 * g' (u * Real.sin θ ^ 2)
  have hF_deriv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt F (F' θ) θ := by
    intro θ hθ
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.sin x * Real.cos x)
        (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
    exact (h1.mul (h_deriv θ hθ)).congr_deriv (by dsimp [F']; ring)
  have h_int_cs : IntervalIntegrable
      (fun θ ↦ (Real.cos θ ^ 2 - Real.sin θ ^ 2) * g (u * Real.sin θ ^ 2))
      volume 0 (Real.pi / 2) :=
    h_int_g.continuousOn_mul ((Real.continuous_cos.pow 2).sub (Real.continuous_sin.pow 2)).continuousOn
  have hF'_int : IntervalIntegrable F' volume 0 (Real.pi / 2) := h_int_cs.add h_int_dg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int
  have hF0 : F 0 = 0 := by simp [F]
  have hFpi : F (Real.pi / 2) = 0 := by simp [F]
  rw [hFpi, hF0, sub_zero] at hFTC
  have h_int_cos : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 2 * g (u * Real.sin θ ^ 2))
      volume 0 (Real.pi / 2) :=
    h_int_g.continuousOn_mul (Real.continuous_cos.pow 2).continuousOn
  have h_int_dg' : IntervalIntegrable
      (fun θ ↦ 2 * u * (Real.cos θ ^ 2 * Real.sin θ ^ 2 * g' (u * Real.sin θ ^ 2)))
      volume 0 (Real.pi / 2) := by
    simpa [mul_assoc] using h_int_dg
  have hFTC_split : (∫ θ in (0 : ℝ)..(Real.pi / 2),
      (Real.cos θ ^ 2 - Real.sin θ ^ 2) * g (u * Real.sin θ ^ 2)) +
      (2 * u) * (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ ^ 2 * Real.sin θ ^ 2 * g' (u * Real.sin θ ^ 2)) = 0 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h_int_cs h_int_dg']
    have heq : (∫ θ in (0 : ℝ)..(Real.pi / 2),
          (Real.cos θ ^ 2 - Real.sin θ ^ 2) * g (u * Real.sin θ ^ 2) +
            2 * u * (Real.cos θ ^ 2 * Real.sin θ ^ 2 * g' (u * Real.sin θ ^ 2))) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), F' θ := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp [F']; ring
    rw [heq]
    exact hFTC
  have h_comb : 2 * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * g (u * Real.sin θ ^ 2)) -
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.cos θ ^ 2 - Real.sin θ ^ 2) * g (u * Real.sin θ ^ 2)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), g (u * Real.sin θ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (h_int_cos.const_mul 2) h_int_cs]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination g (u * Real.sin θ ^ 2) * hcs
  linarith

private lemma deriv_two_mul_integral_cos_sq {F g g' : ℝ → ℝ} (u : ℝ)
    (h_eq : F =ᶠ[𝓝 u] fun t ↦ 2 * t * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * g (t * Real.sin θ ^ 2))
    (hd_int : HasDerivAt
      (fun t ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * g (t * Real.sin θ ^ 2))
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * Real.sin θ ^ 2 * g' (u * Real.sin θ ^ 2)) u)
    (h_int_g : IntervalIntegrable (fun θ ↦ g (u * Real.sin θ ^ 2)) volume 0 (Real.pi / 2))
    (h_int_dg : IntervalIntegrable
      (fun θ ↦ 2 * u * Real.cos θ ^ 2 * Real.sin θ ^ 2 * g' (u * Real.sin θ ^ 2))
      volume 0 (Real.pi / 2))
    (h_deriv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x : ℝ ↦ g (u * Real.sin x ^ 2))
        (g' (u * Real.sin θ ^ 2) * (u * (2 * Real.sin θ * Real.cos θ))) θ) :
    deriv F u = ∫ θ in (0 : ℝ)..(Real.pi / 2), g (u * Real.sin θ ^ 2) := by
  rw [h_eq.deriv_eq]
  have hm1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u := by
    simpa using (hasDerivAt_id u).const_mul 2
  have hmul : HasDerivAt
      (fun t ↦ 2 * t * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * g (t * Real.sin θ ^ 2))
      (2 * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * g (u * Real.sin θ ^ 2)) +
        (2 * u) * (∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.cos θ ^ 2 * Real.sin θ ^ 2 * g' (u * Real.sin θ ^ 2))) u :=
    ((hm1.mul hd_int).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  rw [hmul.deriv]
  exact integral_cos_sq_add_sin_sq_deriv u h_int_g h_int_dg h_deriv

/-- `eq:derivs` (first part): `J_norm'(u) = ∫_0^{π/2} T_ext(i, u sin^2 θ) dθ` on `(0, h_bnd lam)`. -/
lemma deriv_J_norm_eq {lam u : ℝ} (i : ℤ) (hu : u ∈ Ioo 0 (h_bnd lam)) :
    deriv (J_norm lam i) u = ∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam i (u * Real.sin θ ^ 2) := by
  have hev : J_norm lam i =ᶠ[𝓝 u]
      fun t ↦ 2 * t * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * T_ext lam i (t * Real.sin θ ^ 2) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    exact J_norm_eq_trig i ⟨ht.1.le, ht.2⟩
  have hw_cos : ContinuousOn (fun θ : ℝ ↦ Real.cos θ ^ 2) (Icc 0 (Real.pi / 2)) :=
    fun θ _ ↦ (Real.continuous_cos.continuousAt.pow 2).continuousWithinAt
  have hd_int : HasDerivAt
      (fun t ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * T_ext lam i (t * Real.sin θ ^ 2))
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * Real.sin θ ^ 2 * deriv (T_ext lam i) (u * Real.sin θ ^ 2))
      u :=
    hasDerivAt_integral_sin_sq_T_ext i hu (fun θ ↦ Real.cos θ ^ 2) hw_cos
  have h_int_T : IntervalIntegrable (fun θ ↦ T_ext lam i (u * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable fun θ _ ↦ ?_
    have hv_mem : u * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam) :=
      ⟨mul_nonneg hu.1.le (sq_nonneg _),
        (mul_le_of_le_one_right hu.1.le (Real.sin_sq_le_one θ)).trans_lt hu.2⟩
    exact (continuousAt_comp_u_mul_sin_sq (analyticAt_T_ext i hv_mem).continuousAt).continuousWithinAt
  have h_int_dT : IntervalIntegrable
      (fun θ ↦ 2 * u * Real.cos θ ^ 2 * Real.sin θ ^ 2 * deriv (T_ext lam i) (u * Real.sin θ ^ 2))
      volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable fun θ _ ↦ ?_
    have hv_mem : u * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam) :=
      ⟨mul_nonneg hu.1.le (sq_nonneg _),
        (mul_le_of_le_one_right hu.1.le (Real.sin_sq_le_one θ)).trans_lt hu.2⟩
    have hc2 : ContinuousAt (fun x : ℝ ↦ deriv (T_ext lam i) (u * Real.sin x ^ 2)) θ :=
      continuousAt_comp_u_mul_sin_sq (analyticAt_T_ext i hv_mem).deriv.continuousAt
    have hcs2 : ContinuousAt (fun x : ℝ ↦ 2 * u * Real.cos x ^ 2 * Real.sin x ^ 2) θ :=
      (continuousAt_const.mul (Real.continuous_cos.continuousAt.pow 2)).mul
        (Real.continuous_sin.continuousAt.pow 2)
    exact (hcs2.mul hc2).continuousWithinAt
  have h_deriv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x : ℝ ↦ T_ext lam i (u * Real.sin x ^ 2))
        (deriv (T_ext lam i) (u * Real.sin θ ^ 2) * (u * (2 * Real.sin θ * Real.cos θ))) θ := by
    intro θ _
    have hv_mem : u * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam) :=
      ⟨mul_nonneg hu.1.le (sq_nonneg _),
        (mul_le_of_le_one_right hu.1.le (Real.sin_sq_le_one θ)).trans_lt hu.2⟩
    exact hasDerivAt_comp_u_mul_sin_sq (hasDerivAt_T_ext i hv_mem)
  exact deriv_two_mul_integral_cos_sq u hev hd_int h_int_T h_int_dT h_deriv

/-- `eq:derivs` (second part): `J_norm''(u) = ∫_0^{π/2} sin^2 θ * T_ext'(i, u sin^2 θ) dθ` on `(0, h_bnd lam)`. -/
lemma iteratedDeriv_two_J_norm_eq {lam u : ℝ} (i : ℤ) (hu : u ∈ Ioo 0 (h_bnd lam)) :
    iteratedDeriv 2 (J_norm lam i) u =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * deriv (T_ext lam i) (u * Real.sin θ ^ 2) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (J_norm lam i) =ᶠ[𝓝 u]
      fun t ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam i (t * Real.sin θ ^ 2) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    exact deriv_J_norm_eq i ht
  rw [hev.deriv_eq]
  have hd := hasDerivAt_integral_sin_sq_T_ext i hu (fun _ ↦ (1 : ℝ)) continuousOn_const
  simpa using hd.deriv

/-! ### Step 7B: Monotonicity and strict convexity on `[0, h_bnd lam)` -/

lemma X_ext_pos {lam v : ℝ} (hv : v ∈ Ico 0 (h_bnd lam)) : 0 < X_ext lam v := by
  unfold X_ext
  exact div_pos (T_ext_pos 1 hv) (T_ext_pos 0 hv)

lemma deriv_X_ext_neg {lam v : ℝ} (hlam : -1 / 3 < lam) (hv : v ∈ Ico 0 (h_bnd lam)) :
    deriv (X_ext lam) v < 0 := by
  rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
  · rw [deriv_X_ext_zero]; linarith
  · have hv_oo : v ∈ Ioo 0 (h_bnd lam) := ⟨hv_pos, hv.2⟩
    have hev : X_ext lam =ᶠ[𝓝 v] X_dens lam := by
      filter_upwards [Ioo_mem_nhds hv_oo.1 hv_oo.2] with s hs
      exact X_ext_eq_X_dens hs
    rw [hev.deriv_eq]
    exact deriv_X_dens_neg hlam hv_oo

lemma deriv_X_ext_pos {lam v : ℝ} (hlam : lam < -1 / 3) (hv : v ∈ Ico 0 (h_bnd lam)) :
    0 < deriv (X_ext lam) v := by
  rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
  · rw [deriv_X_ext_zero]; linarith
  · have hv_oo : v ∈ Ioo 0 (h_bnd lam) := ⟨hv_pos, hv.2⟩
    have hev : X_ext lam =ᶠ[𝓝 v] X_dens lam := by
      filter_upwards [Ioo_mem_nhds hv_oo.1 hv_oo.2] with s hs
      exact X_ext_eq_X_dens hs
    rw [hev.deriv_eq]
    exact deriv_X_dens_pos hlam hv_oo

lemma deriv_X_ext_ne_zero {lam v : ℝ} (hlam : lam ≠ -1 / 3) (hv : v ∈ Ico 0 (h_bnd lam)) :
    deriv (X_ext lam) v ≠ 0 := by
  rcases lt_or_gt_of_ne hlam with hlt | hgt
  · exact (deriv_X_ext_pos hlt hv).ne'
  · exact (deriv_X_ext_neg hgt hv).ne

lemma deriv_Y_ext_pos {lam v : ℝ} (hlam : -1 / 3 < lam) (hv : v ∈ Ico 0 (h_bnd lam)) :
    0 < deriv (Y_ext lam) v := by
  rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
  · rw [deriv_Y_ext_zero]; linarith
  · have hv_oo : v ∈ Ioo 0 (h_bnd lam) := ⟨hv_pos, hv.2⟩
    have hev : Y_ext lam =ᶠ[𝓝 v] Y_dens lam := by
      filter_upwards [Ioo_mem_nhds hv_oo.1 hv_oo.2] with s hs
      exact Y_ext_eq_Y_dens hs
    rw [hev.deriv_eq]
    exact deriv_Y_dens_pos hlam hv_oo

lemma strictAntiOn_X_ext {lam : ℝ} (hlam : -1 / 3 < lam) :
    StrictAntiOn (X_ext lam) (Ico 0 (h_bnd lam)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 (h_bnd lam)) ?_ ?_
  · exact fun v hv ↦ (analyticAt_X_ext hv).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ico] at hv
    exact deriv_X_ext_neg hlam ⟨hv.1.le, hv.2⟩

lemma strictMonoOn_X_ext {lam : ℝ} (hlam : lam < -1 / 3) :
    StrictMonoOn (X_ext lam) (Ico 0 (h_bnd lam)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 (h_bnd lam)) ?_ ?_
  · exact fun v hv ↦ (analyticAt_X_ext hv).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ico] at hv
    exact deriv_X_ext_pos hlam ⟨hv.1.le, hv.2⟩

lemma strictMonoOn_Y_ext {lam : ℝ} (hlam : -1 / 3 < lam) :
    StrictMonoOn (Y_ext lam) (Ico 0 (h_bnd lam)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 (h_bnd lam)) ?_ ?_
  · exact fun v hv ↦ (analyticAt_Y_ext hv).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ico] at hv
    exact deriv_Y_ext_pos hlam ⟨hv.1.le, hv.2⟩

lemma strictAntiOn_deriv_Y_div_X_ext {lam : ℝ} (hlam : lam ≠ -1 / 3) :
    StrictAntiOn (fun v ↦ deriv (Y_ext lam) v / deriv (X_ext lam) v) (Ico 0 (h_bnd lam)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 (h_bnd lam)) ?_ ?_
  · intro v hv
    have hX : ContinuousWithinAt (deriv (X_ext lam)) (Ico 0 (h_bnd lam)) v :=
      (analyticAt_X_ext hv).deriv.continuousAt.continuousWithinAt
    have hY : ContinuousWithinAt (deriv (Y_ext lam)) (Ico 0 (h_bnd lam)) v :=
      (analyticAt_Y_ext hv).deriv.continuousAt.continuousWithinAt
    exact hY.div hX (deriv_X_ext_ne_zero hlam hv)
  · intro t ht
    rw [interior_Ico] at ht
    have hevX : X_ext lam =ᶠ[𝓝 t] X_dens lam := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact X_ext_eq_X_dens hs
    have hevY : Y_ext lam =ᶠ[𝓝 t] Y_dens lam := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact Y_ext_eq_Y_dens hs
    have hX_d2 := (analyticAt_X_ext ⟨ht.1.le, ht.2⟩).deriv.differentiableAt.hasDerivAt
    have hY_d2 := (analyticAt_Y_ext ⟨ht.1.le, ht.2⟩).deriv.differentiableAt.hasDerivAt
    have hX'_ne : deriv (X_ext lam) t ≠ 0 := deriv_X_ext_ne_zero hlam ⟨ht.1.le, ht.2⟩
    have hq_d := (hY_d2.fun_div hX_d2 hX'_ne).deriv
    change deriv (fun s ↦ deriv (Y_ext lam) s / deriv (X_ext lam) s) t < 0
    rw [hq_d]
    have hid2 : ∀ f : ℝ → ℝ, deriv (deriv f) t = iteratedDeriv 2 f t := fun f ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hid2 (Y_ext lam), hid2 (X_ext lam), hevX.deriv_eq, hevY.deriv_eq,
      Filter.EventuallyEq.iteratedDeriv_eq 2 hevX, Filter.EventuallyEq.iteratedDeriv_eq 2 hevY]
    have hdet := curvature_det_X_Y_neg hlam ht
    have hnum : iteratedDeriv 2 (Y_dens lam) t * deriv (X_dens lam) t -
        deriv (Y_dens lam) t * iteratedDeriv 2 (X_dens lam) t < 0 := by linarith
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_ne_zero (by rw [← hevX.deriv_eq]; exact hX'_ne))

lemma deriv_X_ext_mul_deriv_Y_ext_sub_lt {lam v₁ v₂ : ℝ} (hlam : lam ≠ -1 / 3)
    (hv₁ : v₁ ∈ Ico 0 (h_bnd lam)) (hv₂ : v₂ ∈ Ico 0 (h_bnd lam)) (hlt : v₁ < v₂) :
    deriv (X_ext lam) v₁ * deriv (Y_ext lam) v₂ - deriv (Y_ext lam) v₁ * deriv (X_ext lam) v₂ < 0 := by
  have hq : deriv (Y_ext lam) v₂ / deriv (X_ext lam) v₂ < deriv (Y_ext lam) v₁ / deriv (X_ext lam) v₁ :=
    strictAntiOn_deriv_Y_div_X_ext hlam hv₁ hv₂ hlt
  have hprod : 0 < deriv (X_ext lam) v₁ * deriv (X_ext lam) v₂ := by
    rcases lt_or_gt_of_ne hlam with hlt_l | hgt_l
    · exact mul_pos (deriv_X_ext_pos hlt_l hv₁) (deriv_X_ext_pos hlt_l hv₂)
    · exact mul_pos_of_neg_of_neg (deriv_X_ext_neg hgt_l hv₁) (deriv_X_ext_neg hgt_l hv₂)
  have hdiff : 0 < deriv (Y_ext lam) v₁ / deriv (X_ext lam) v₁ - deriv (Y_ext lam) v₂ / deriv (X_ext lam) v₂ :=
    sub_pos.mpr hq
  have hmul := mul_pos hdiff hprod
  have hX1 := deriv_X_ext_ne_zero hlam hv₁
  have hX2 := deriv_X_ext_ne_zero hlam hv₂
  have hid : (deriv (Y_ext lam) v₁ / deriv (X_ext lam) v₁ - deriv (Y_ext lam) v₂ / deriv (X_ext lam) v₂) *
      (deriv (X_ext lam) v₁ * deriv (X_ext lam) v₂) =
      deriv (Y_ext lam) v₁ * deriv (X_ext lam) v₂ - deriv (X_ext lam) v₁ * deriv (Y_ext lam) v₂ := by
    field_simp [hX1, hX2]
  linarith

lemma det3_one_X_Y_neg {lam v₁ v₂ v₃ : ℝ} (hlam : lam ≠ -1 / 3)
    (hv₁ : v₁ ∈ Ico 0 (h_bnd lam)) (hv₂ : v₂ ∈ Ico 0 (h_bnd lam)) (hv₃ : v₃ ∈ Ico 0 (h_bnd lam))
    (h12 : v₁ < v₂) (h23 : v₂ < v₃) :
    (X_ext lam v₂ - X_ext lam v₁) * (Y_ext lam v₃ - Y_ext lam v₁) -
      (Y_ext lam v₂ - Y_ext lam v₁) * (X_ext lam v₃ - X_ext lam v₁) < 0 := by
  have hc1_mem : ∀ x ∈ Icc v₁ v₂, x ∈ Ico 0 (h_bnd lam) := fun x hx ↦
    ⟨hv₁.1.trans hx.1, hx.2.trans_lt hv₂.2⟩
  have hc2_mem : ∀ x ∈ Icc v₂ v₃, x ∈ Ico 0 (h_bnd lam) := fun x hx ↦
    ⟨hv₂.1.trans hx.1, hx.2.trans_lt hv₃.2⟩
  obtain ⟨c₁, hc₁, hrat₁⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (Y_ext lam) (deriv (Y_ext lam)) h12
    (fun x hx ↦ (analyticAt_Y_ext (hc1_mem x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (analyticAt_Y_ext (hc1_mem x ⟨hx.1.le, hx.2.le⟩)).differentiableAt.hasDerivAt)
    (X_ext lam) (deriv (X_ext lam))
    (fun x hx ↦ (analyticAt_X_ext (hc1_mem x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (analyticAt_X_ext (hc1_mem x ⟨hx.1.le, hx.2.le⟩)).differentiableAt.hasDerivAt)
  obtain ⟨c₂, hc₂, hrat₂⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (Y_ext lam) (deriv (Y_ext lam)) h23
    (fun x hx ↦ (analyticAt_Y_ext (hc2_mem x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (analyticAt_Y_ext (hc2_mem x ⟨hx.1.le, hx.2.le⟩)).differentiableAt.hasDerivAt)
    (X_ext lam) (deriv (X_ext lam))
    (fun x hx ↦ (analyticAt_X_ext (hc2_mem x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (analyticAt_X_ext (hc2_mem x ⟨hx.1.le, hx.2.le⟩)).differentiableAt.hasDerivAt)
  have hc₁_mem : c₁ ∈ Ico 0 (h_bnd lam) := hc1_mem c₁ ⟨hc₁.1.le, hc₁.2.le⟩
  have hc₂_mem : c₂ ∈ Ico 0 (h_bnd lam) := hc2_mem c₂ ⟨hc₂.1.le, hc₂.2.le⟩
  have hc12 : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hq : deriv (Y_ext lam) c₂ / deriv (X_ext lam) c₂ < deriv (Y_ext lam) c₁ / deriv (X_ext lam) c₁ :=
    strictAntiOn_deriv_Y_div_X_ext hlam hc₁_mem hc₂_mem hc12
  have hX_c1 := deriv_X_ext_ne_zero hlam hc₁_mem
  have hX_c2 := deriv_X_ext_ne_zero hlam hc₂_mem
  have h_slope1 : (Y_ext lam v₂ - Y_ext lam v₁) / (X_ext lam v₂ - X_ext lam v₁) =
      deriv (Y_ext lam) c₁ / deriv (X_ext lam) c₁ := by
    rcases lt_or_gt_of_ne hlam with hlt_l | hgt_l
    · have hne : X_ext lam v₂ - X_ext lam v₁ ≠ 0 :=
        sub_ne_zero.mpr (strictMonoOn_X_ext hlt_l hv₁ hv₂ h12).ne'
      rw [div_eq_div_iff hne hX_c1]; linarith [hrat₁]
    · have hne : X_ext lam v₂ - X_ext lam v₁ ≠ 0 :=
        sub_ne_zero.mpr (strictAntiOn_X_ext hgt_l hv₁ hv₂ h12).ne
      rw [div_eq_div_iff hne hX_c1]; linarith [hrat₁]
  have h_slope2 : (Y_ext lam v₃ - Y_ext lam v₂) / (X_ext lam v₃ - X_ext lam v₂) =
      deriv (Y_ext lam) c₂ / deriv (X_ext lam) c₂ := by
    rcases lt_or_gt_of_ne hlam with hlt_l | hgt_l
    · have hne : X_ext lam v₃ - X_ext lam v₂ ≠ 0 :=
        sub_ne_zero.mpr (strictMonoOn_X_ext hlt_l hv₂ hv₃ h23).ne'
      rw [div_eq_div_iff hne hX_c2]; linarith [hrat₂]
    · have hne : X_ext lam v₃ - X_ext lam v₂ ≠ 0 :=
        sub_ne_zero.mpr (strictAntiOn_X_ext hgt_l hv₂ hv₃ h23).ne
      rw [div_eq_div_iff hne hX_c2]; linarith [hrat₂]
  have h_diff_slope : 0 < (Y_ext lam v₂ - Y_ext lam v₁) / (X_ext lam v₂ - X_ext lam v₁) -
      (Y_ext lam v₃ - Y_ext lam v₂) / (X_ext lam v₃ - X_ext lam v₂) := by
    rw [h_slope1, h_slope2]; exact sub_pos.mpr hq
  have hprodX : 0 < (X_ext lam v₂ - X_ext lam v₁) * (X_ext lam v₃ - X_ext lam v₂) := by
    rcases lt_or_gt_of_ne hlam with hlt_l | hgt_l
    · exact mul_pos (sub_pos.mpr (strictMonoOn_X_ext hlt_l hv₁ hv₂ h12))
        (sub_pos.mpr (strictMonoOn_X_ext hlt_l hv₂ hv₃ h23))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (strictAntiOn_X_ext hgt_l hv₁ hv₂ h12))
        (sub_neg.mpr (strictAntiOn_X_ext hgt_l hv₂ hv₃ h23))
  have hmul := mul_pos h_diff_slope hprodX
  have hne12 : X_ext lam v₂ - X_ext lam v₁ ≠ 0 := by rintro h; rw [h, zero_mul] at hprodX; exact lt_irrefl _ hprodX
  have hne23 : X_ext lam v₃ - X_ext lam v₂ ≠ 0 := by rintro h; rw [h, mul_zero] at hprodX; exact lt_irrefl _ hprodX
  have hid : ((Y_ext lam v₂ - Y_ext lam v₁) / (X_ext lam v₂ - X_ext lam v₁) -
      (Y_ext lam v₃ - Y_ext lam v₂) / (X_ext lam v₃ - X_ext lam v₂)) *
      ((X_ext lam v₂ - X_ext lam v₁) * (X_ext lam v₃ - X_ext lam v₂)) =
      (Y_ext lam v₂ - Y_ext lam v₁) * (X_ext lam v₃ - X_ext lam v₁) -
      (X_ext lam v₂ - X_ext lam v₁) * (Y_ext lam v₃ - Y_ext lam v₁) := by
    field_simp [hne12, hne23]; ring
  linarith

private lemma integral_cov_sq {a b : ℝ} (w f g : ℝ → ℝ)
    (hw : ContinuousOn w (uIcc a b)) (hf : ContinuousOn f (uIcc a b)) (hg : ContinuousOn g (uIcc a b)) :
    2 * ((∫ x in a..b, w x) * (∫ x in a..b, w x * f x * g x) -
      (∫ x in a..b, w x * f x) * (∫ x in a..b, w x * g x)) =
      ∫ x in a..b, ∫ y in a..b, w x * w y * (f x - f y) * (g x - g y) := by
  have iw : IntervalIntegrable w volume a b := hw.intervalIntegrable
  have iwf : IntervalIntegrable (fun x ↦ w x * f x) volume a b := (hw.mul hf).intervalIntegrable
  have iwg : IntervalIntegrable (fun x ↦ w x * g x) volume a b := (hw.mul hg).intervalIntegrable
  have iwfg : IntervalIntegrable (fun x ↦ w x * f x * g x) volume a b :=
    ((hw.mul hf).mul hg).intervalIntegrable
  have hinner : ∀ x ∈ uIcc a b,
      (∫ y in a..b, w x * w y * (f x - f y) * (g x - g y)) =
        (w x * f x * g x) * (∫ y in a..b, w y) -
        (w x * f x) * (∫ y in a..b, w y * g y) -
        (w x * g x) * (∫ y in a..b, w y * f y) +
        w x * (∫ y in a..b, w y * f y * g y) := by
    intro x _
    have h1 : IntervalIntegrable (fun y ↦ (w x * f x * g x) * w y) volume a b := iw.const_mul _
    have h2 : IntervalIntegrable (fun y ↦ (w x * f x) * (w y * g y)) volume a b := iwg.const_mul _
    have h3 : IntervalIntegrable (fun y ↦ (w x * g x) * (w y * f y)) volume a b := iwf.const_mul _
    have h4 : IntervalIntegrable (fun y ↦ w x * (w y * f y * g y)) volume a b := iwfg.const_mul _
    have hcongr : (∫ y in a..b, w x * w y * (f x - f y) * (g x - g y)) =
        ∫ y in a..b, ((w x * f x * g x) * w y - (w x * f x) * (w y * g y) -
          (w x * g x) * (w y * f y) + w x * (w y * f y * g y)) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      ring
    rw [hcongr, intervalIntegral.integral_add ((h1.sub h2).sub h3) h4,
      intervalIntegral.integral_sub (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_congr hinner]
  have j1 : IntervalIntegrable (fun x ↦ (w x * f x * g x) * (∫ y in a..b, w y)) volume a b :=
    iwfg.mul_const _
  have j2 : IntervalIntegrable (fun x ↦ (w x * f x) * (∫ y in a..b, w y * g y)) volume a b :=
    iwf.mul_const _
  have j3 : IntervalIntegrable (fun x ↦ (w x * g x) * (∫ y in a..b, w y * f y)) volume a b :=
    iwg.mul_const _
  have j4 : IntervalIntegrable (fun x ↦ w x * (∫ y in a..b, w y * f y * g y)) volume a b :=
    iw.mul_const _
  rw [intervalIntegral.integral_add ((j1.sub j2).sub j3) j4,
    intervalIntegral.integral_sub (j1.sub j2) j3,
    intervalIntegral.integral_sub j1 j2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  ring

private lemma cov_sin_sq_T_ext_sign {lam u : ℝ} (f : ℝ → ℝ) (hf_cont : ContinuousOn f (Ico 0 (h_bnd lam)))
    (hu : u ∈ Ioo 0 (h_bnd lam))
    (h_nn : ∀ θ₁ ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ θ₂ ∈ Icc (0 : ℝ) (Real.pi / 2),
      0 ≤ (Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2) * (f (u * Real.sin θ₁ ^ 2) - f (u * Real.sin θ₂ ^ 2)))
    (h_pt : 0 < (Real.sin (Real.pi / 6) ^ 2 - Real.sin (Real.pi / 3) ^ 2) *
      (f (u * Real.sin (Real.pi / 6) ^ 2) - f (u * Real.sin (Real.pi / 3) ^ 2))) :
    0 < (∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam 0 (u * Real.sin θ ^ 2)) *
          (∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam 0 (u * Real.sin θ ^ 2) * Real.sin θ ^ 2 * f (u * Real.sin θ ^ 2)) -
        (∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam 0 (u * Real.sin θ ^ 2) * Real.sin θ ^ 2) *
          (∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam 0 (u * Real.sin θ ^ 2) * f (u * Real.sin θ ^ 2)) := by
  let w : ℝ → ℝ := fun θ ↦ T_ext lam 0 (u * Real.sin θ ^ 2)
  let s : ℝ → ℝ := fun θ ↦ Real.sin θ ^ 2
  let g : ℝ → ℝ := fun θ ↦ f (u * Real.sin θ ^ 2)
  have hv_mem : ∀ θ : ℝ, u * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam) := fun θ ↦
    ⟨mul_nonneg hu.1.le (sq_nonneg _),
      (mul_le_of_le_one_right hu.1.le (Real.sin_sq_le_one θ)).trans_lt hu.2⟩
  have hw : ContinuousOn w (uIcc 0 (Real.pi / 2)) := fun θ _ ↦
    (continuousAt_comp_u_mul_sin_sq (analyticAt_T_ext 0 (hv_mem θ)).continuousAt).continuousWithinAt
  have hs : ContinuousOn s (uIcc 0 (Real.pi / 2)) := fun θ _ ↦
    (Real.continuous_sin.continuousAt.pow 2).continuousWithinAt
  have hg : ContinuousOn g (uIcc 0 (Real.pi / 2)) := fun θ _ ↦ by
    have hf_at : ContinuousWithinAt f (Ico 0 (h_bnd lam)) (u * Real.sin θ ^ 2) :=
      hf_cont _ (hv_mem θ)
    have hsin_cont : ContinuousWithinAt (fun x : ℝ ↦ u * Real.sin x ^ 2) (uIcc 0 (Real.pi / 2)) θ :=
      (continuousAt_const.mul (Real.continuous_sin.continuousAt.pow 2)).continuousWithinAt
    exact ContinuousWithinAt.comp (g := f) (f := fun x : ℝ ↦ u * Real.sin x ^ 2) hf_at hsin_cont
      (fun x _ ↦ hv_mem x)
  have hcov := integral_cov_sq w s g hw hs hg
  let Iw : ℝ := ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ
  let Iws : ℝ := ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * s θ
  let Iwg : ℝ := ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * g θ
  let Iwsg : ℝ := ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * s θ * g θ
  have iw : IntervalIntegrable w volume 0 (Real.pi / 2) := hw.intervalIntegrable
  have iws : IntervalIntegrable (fun x ↦ w x * s x) volume 0 (Real.pi / 2) := (hw.mul hs).intervalIntegrable
  have iwg : IntervalIntegrable (fun x ↦ w x * g x) volume 0 (Real.pi / 2) := (hw.mul hg).intervalIntegrable
  have iwsg : IntervalIntegrable (fun x ↦ w x * s x * g x) volume 0 (Real.pi / 2) :=
    ((hw.mul hs).mul hg).intervalIntegrable
  let K : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦ w θ₁ * w θ₂ * (s θ₁ - s θ₂) * (g θ₁ - g θ₂)
  have hinner_eq : ∀ θ₁ : ℝ, (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), K θ₁ θ₂) =
      (w θ₁ * s θ₁ * g θ₁) * Iw - (w θ₁ * s θ₁) * Iwg - (w θ₁ * g θ₁) * Iws + w θ₁ * Iwsg := by
    intro θ₁
    have h1 : IntervalIntegrable (fun y ↦ (w θ₁ * s θ₁ * g θ₁) * w y) volume 0 (Real.pi / 2) := iw.const_mul _
    have h2 : IntervalIntegrable (fun y ↦ (w θ₁ * s θ₁) * (w y * g y)) volume 0 (Real.pi / 2) := iwg.const_mul _
    have h3 : IntervalIntegrable (fun y ↦ (w θ₁ * g θ₁) * (w y * s y)) volume 0 (Real.pi / 2) := iws.const_mul _
    have h4 : IntervalIntegrable (fun y ↦ w θ₁ * (w y * s y * g y)) volume 0 (Real.pi / 2) := iwsg.const_mul _
    have hcongr : (∫ y in (0 : ℝ)..(Real.pi / 2), K θ₁ y) =
        ∫ y in (0 : ℝ)..(Real.pi / 2), ((w θ₁ * s θ₁ * g θ₁) * w y - (w θ₁ * s θ₁) * (w y * g y) -
          (w θ₁ * g θ₁) * (w y * s y) + w θ₁ * (w y * s y * g y)) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp [K]; ring
    rw [hcongr, intervalIntegral.integral_add ((h1.sub h2).sub h3) h4,
      intervalIntegral.integral_sub (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  let J_outer : ℝ → ℝ := fun θ₁ ↦
    (w θ₁ * s θ₁ * g θ₁) * Iw - (w θ₁ * s θ₁) * Iwg - (w θ₁ * g θ₁) * Iws + w θ₁ * Iwsg
  have hJ_cont : ContinuousOn J_outer (Icc 0 (Real.pi / 2)) := by
    rw [uIcc_of_le (half_pos Real.pi_pos).le] at hw hs hg
    exact ((((hw.mul hs).mul hg).mul continuousOn_const).sub ((hw.mul hs).mul continuousOn_const)).sub
      ((hw.mul hg).mul continuousOn_const) |>.add (hw.mul continuousOn_const)
  have hK_nn : ∀ θ₁ ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ θ₂ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 ≤ K θ₁ θ₂ :=
    fun θ₁ h₁ θ₂ h₂ ↦ by
      dsimp [K, w, s, g]
      rw [mul_assoc]
      exact mul_nonneg (mul_pos (T_ext_pos 0 (hv_mem θ₁)) (T_ext_pos 0 (hv_mem θ₂))).le
        (h_nn θ₁ h₁ θ₂ h₂)
  have hJ_nn : ∀ θ₁ ∈ Ioc (0 : ℝ) (Real.pi / 2), 0 ≤ J_outer θ₁ := fun θ₁ h₁ ↦ by
    change 0 ≤ (w θ₁ * s θ₁ * g θ₁) * Iw - (w θ₁ * s θ₁) * Iwg - (w θ₁ * g θ₁) * Iws + w θ₁ * Iwsg
    rw [← hinner_eq θ₁]
    exact intervalIntegral.integral_nonneg (half_pos Real.pi_pos).le fun θ₂ h₂ ↦ hK_nn θ₁ ⟨h₁.1.le, h₁.2⟩ θ₂ h₂
  have hpi6 : Real.pi / 6 ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hpi3 : Real.pi / 3 ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hJ_pos_pi6 : 0 < J_outer (Real.pi / 6) := by
    change 0 < (w (Real.pi / 6) * s (Real.pi / 6) * g (Real.pi / 6)) * Iw -
      (w (Real.pi / 6) * s (Real.pi / 6)) * Iwg - (w (Real.pi / 6) * g (Real.pi / 6)) * Iws +
      w (Real.pi / 6) * Iwsg
    rw [← hinner_eq (Real.pi / 6)]
    have hK_pi6_cont : ContinuousOn (fun θ₂ ↦ K (Real.pi / 6) θ₂) (Icc 0 (Real.pi / 2)) := by
      rw [uIcc_of_le (half_pos Real.pi_pos).le] at hw hs hg
      exact ((continuousOn_const.mul hw).mul (continuousOn_const.sub hs)).mul (continuousOn_const.sub hg)
    refine intervalIntegral.integral_pos (half_pos Real.pi_pos) hK_pi6_cont
      (fun θ₂ h₂ ↦ hK_nn _ hpi6 θ₂ ⟨h₂.1.le, h₂.2⟩) ⟨Real.pi / 3, hpi3, ?_⟩
    dsimp [K, w, s, g]
    rw [mul_assoc]
    exact mul_pos (mul_pos (T_ext_pos 0 (hv_mem _)) (T_ext_pos 0 (hv_mem _))) h_pt
  have h_outer_pos : 0 < ∫ θ₁ in (0 : ℝ)..(Real.pi / 2), J_outer θ₁ :=
    intervalIntegral.integral_pos (half_pos Real.pi_pos) hJ_cont hJ_nn ⟨Real.pi / 6, hpi6, hJ_pos_pi6⟩
  have heq : (∫ θ₁ in (0 : ℝ)..(Real.pi / 2), J_outer θ₁) =
      ∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), K θ₁ θ₂ := by
    refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
    exact (hinner_eq θ₁).symm
  rw [heq, ← hcov] at h_outer_pos
  change 0 < Iw * Iwsg - Iws * Iwg
  linarith

private lemma deriv_ratio_J_norm_pos {lam u : ℝ} (i : ℤ) (hu : u ∈ Ioo 0 (h_bnd lam))
    (f : ℝ → ℝ) (hf_eq : ∀ v ∈ Ico 0 (h_bnd lam), T_ext lam i v = T_ext lam 0 v * f v) :
    deriv (J_norm lam i) u * J_norm lam 0 u - J_norm lam i u * deriv (J_norm lam 0) u =
      2 * u *
        ((∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam 0 (u * Real.sin θ ^ 2)) *
            (∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam 0 (u * Real.sin θ ^ 2) * Real.sin θ ^ 2 * f (u * Real.sin θ ^ 2)) -
          (∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam 0 (u * Real.sin θ ^ 2) * Real.sin θ ^ 2) *
            (∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam 0 (u * Real.sin θ ^ 2) * f (u * Real.sin θ ^ 2))) := by
  have hv_mem : ∀ θ : ℝ, u * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam) := fun θ ↦
    ⟨mul_nonneg hu.1.le (sq_nonneg _),
      (mul_le_of_le_one_right hu.1.le (Real.sin_sq_le_one θ)).trans_lt hu.2⟩
  have hT_cont : ∀ k : ℤ, ContinuousOn (fun θ ↦ T_ext lam k (u * Real.sin θ ^ 2)) (uIcc 0 (Real.pi / 2)) :=
    fun k θ _ ↦ (continuousAt_comp_u_mul_sin_sq (analyticAt_T_ext k (hv_mem θ)).continuousAt).continuousWithinAt
  have hT_int : ∀ k : ℤ, IntervalIntegrable (fun θ ↦ T_ext lam k (u * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
    fun k ↦ (hT_cont k).intervalIntegrable
  have hJ_split : ∀ k : ℤ, J_norm lam k u =
      2 * u * ((∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam k (u * Real.sin θ ^ 2)) -
        ∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam k (u * Real.sin θ ^ 2) * Real.sin θ ^ 2) := by
    intro k
    rw [J_norm_eq_trig k ⟨hu.1.le, hu.2⟩]
    have h1 := hT_int k
    have h2 : IntervalIntegrable (fun θ ↦ T_ext lam k (u * Real.sin θ ^ 2) * Real.sin θ ^ 2)
        volume 0 (Real.pi / 2) :=
      ((hT_cont k).mul (fun θ _ ↦ (Real.continuous_sin.continuousAt.pow 2).continuousWithinAt)).intervalIntegrable
    rw [← intervalIntegral.integral_sub h1 h2]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination T_ext lam k (u * Real.sin θ ^ 2) * hcs
  rw [deriv_J_norm_eq i hu, deriv_J_norm_eq 0 hu, hJ_split i, hJ_split 0]
  have ha_i : (∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam i (u * Real.sin θ ^ 2)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam 0 (u * Real.sin θ ^ 2) * f (u * Real.sin θ ^ 2) :=
    intervalIntegral.integral_congr fun θ _ ↦ hf_eq _ (hv_mem θ)
  have hb_i : (∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam i (u * Real.sin θ ^ 2) * Real.sin θ ^ 2) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam 0 (u * Real.sin θ ^ 2) * Real.sin θ ^ 2 * f (u * Real.sin θ ^ 2) :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [hf_eq _ (hv_mem θ)]; ring
  rw [ha_i, hb_i]
  ring

lemma J_norm_pos {lam u : ℝ} (i : ℤ) (hu : u ∈ Ioo 0 (h_bnd lam)) : 0 < J_norm lam i u := by
  rw [J_norm_eq_trig i ⟨hu.1.le, hu.2⟩]
  refine mul_pos (mul_pos zero_lt_two hu.1) ?_
  have hv_mem : ∀ θ : ℝ, u * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam) := fun θ ↦
    ⟨mul_nonneg hu.1.le (sq_nonneg _),
      (mul_le_of_le_one_right hu.1.le (Real.sin_sq_le_one θ)).trans_lt hu.2⟩
  have hcont : ContinuousOn (fun θ ↦ Real.cos θ ^ 2 * T_ext lam i (u * Real.sin θ ^ 2)) (Icc 0 (Real.pi / 2)) :=
    fun θ _ ↦ ((Real.continuous_cos.continuousAt.pow 2).mul
      (continuousAt_comp_u_mul_sin_sq (analyticAt_T_ext i (hv_mem θ)).continuousAt)).continuousWithinAt
  have hnn : ∀ θ ∈ Ioc (0 : ℝ) (Real.pi / 2),
      0 ≤ Real.cos θ ^ 2 * T_ext lam i (u * Real.sin θ ^ 2) :=
    fun θ _ ↦ mul_nonneg (sq_nonneg _) (T_ext_pos i (hv_mem θ)).le
  refine intervalIntegral.integral_pos (half_pos Real.pi_pos) hcont hnn ⟨Real.pi / 4,
    ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  have hcos : 0 < Real.cos (Real.pi / 4) ^ 2 := by rw [Real.cos_pi_div_four]; positivity
  exact mul_pos hcos (T_ext_pos i (hv_mem _))

lemma ξ_norm_pos {lam u : ℝ} (hu : u ∈ Ico 0 (h_bnd lam)) : 0 < ξ_norm lam u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp [ξ_norm_zero]
  · have hu_oo : u ∈ Ioo 0 (h_bnd lam) := ⟨hu_pos, hu.2⟩
    rw [ξ_norm_eq_div hu_oo]
    exact div_pos (J_norm_pos 1 hu_oo) (J_norm_pos 0 hu_oo)

lemma deriv_ξ_norm_neg {lam u : ℝ} (hlam : -1 / 3 < lam) (hu : u ∈ Ico 0 (h_bnd lam)) :
    deriv (ξ_norm lam) u < 0 := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · rw [deriv_ξ_norm_zero]; linarith
  · have hu_oo : u ∈ Ioo 0 (h_bnd lam) := ⟨hu_pos, hu.2⟩
    have hev : ξ_norm lam =ᶠ[𝓝 u] fun t ↦ J_norm lam 1 t / J_norm lam 0 t := by
      filter_upwards [Ioo_mem_nhds hu_oo.1 hu_oo.2] with t ht
      exact ξ_norm_eq_div ht
    have hJ_nhds : Ico 0 (h_bnd lam) ∈ 𝓝 u :=
      Filter.mem_of_superset (Ioo_mem_nhds hu_oo.1 hu_oo.2) Ioo_subset_Ico_self
    rw [hev.deriv_eq, deriv_div_eq
      ((contDiffOn_J_norm lam 0).contDiffAt hJ_nhds |>.differentiableAt (by norm_num))
      ((contDiffOn_J_norm lam 1).contDiffAt hJ_nhds |>.differentiableAt (by norm_num))
      (J_norm_pos 0 hu_oo).ne']
    have hcov_neg : (∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam 0 (u * Real.sin θ ^ 2)) *
          (∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam 0 (u * Real.sin θ ^ 2) * Real.sin θ ^ 2 * X_ext lam (u * Real.sin θ ^ 2)) -
        (∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam 0 (u * Real.sin θ ^ 2) * Real.sin θ ^ 2) *
          (∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam 0 (u * Real.sin θ ^ 2) * X_ext lam (u * Real.sin θ ^ 2)) < 0 := by
      have hpos := cov_sin_sq_T_ext_sign (fun v ↦ -X_ext lam v)
        (fun v hv ↦ (analyticAt_X_ext hv).continuousAt.continuousWithinAt.neg) hu_oo
        (fun θ₁ h₁ θ₂ h₂ ↦ by
          rcases lt_trichotomy (Real.sin θ₁ ^ 2) (Real.sin θ₂ ^ 2) with hlt | heq | hgt
          · have hv1 : u * Real.sin θ₁ ^ 2 ∈ Ico 0 (h_bnd lam) :=
              ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one θ₁)).trans_lt hu.2⟩
            have hv2 : u * Real.sin θ₂ ^ 2 ∈ Ico 0 (h_bnd lam) :=
              ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one θ₂)).trans_lt hu.2⟩
            have hX : X_ext lam (u * Real.sin θ₂ ^ 2) < X_ext lam (u * Real.sin θ₁ ^ 2) :=
              strictAntiOn_X_ext hlam hv1 hv2 (mul_lt_mul_of_pos_left hlt hu_pos)
            exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (by linarith)
          · simp [heq]
          · have hv1 : u * Real.sin θ₁ ^ 2 ∈ Ico 0 (h_bnd lam) :=
              ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one θ₁)).trans_lt hu.2⟩
            have hv2 : u * Real.sin θ₂ ^ 2 ∈ Ico 0 (h_bnd lam) :=
              ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one θ₂)).trans_lt hu.2⟩
            have hX : X_ext lam (u * Real.sin θ₁ ^ 2) < X_ext lam (u * Real.sin θ₂ ^ 2) :=
              strictAntiOn_X_ext hlam hv2 hv1 (mul_lt_mul_of_pos_left hgt hu_pos)
            exact mul_nonneg (sub_nonneg.mpr hgt.le) (by linarith))
        (by
          have hv1 : u * Real.sin (Real.pi / 6) ^ 2 ∈ Ico 0 (h_bnd lam) :=
            ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one _)).trans_lt hu.2⟩
          have hv2 : u * Real.sin (Real.pi / 3) ^ 2 ∈ Ico 0 (h_bnd lam) :=
            ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one _)).trans_lt hu.2⟩
          have hs_lt : Real.sin (Real.pi / 6) ^ 2 < Real.sin (Real.pi / 3) ^ 2 := by
            rw [Real.sin_pi_div_six, Real.sin_pi_div_three]
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          have hX : X_ext lam (u * Real.sin (Real.pi / 3) ^ 2) < X_ext lam (u * Real.sin (Real.pi / 6) ^ 2) :=
            strictAntiOn_X_ext hlam hv1 hv2 (mul_lt_mul_of_pos_left hs_lt hu_pos)
          exact mul_pos_of_neg_of_neg (sub_neg.mpr hs_lt) (by linarith))
      have hid : ∀ a b c d : ℝ, a * (-b) - c * (-d) = -(a * b - c * d) := fun _ _ _ _ ↦ by ring
      simp only [mul_neg, intervalIntegral.integral_neg] at hpos
      linarith
    have hnum_eq := deriv_ratio_J_norm_pos 1 hu_oo (X_ext lam) (fun v hv ↦ by
      unfold X_ext; rw [mul_div_cancel₀ _ (T_ext_pos 0 hv).ne'])
    have hnum : deriv (J_norm lam 1) u * J_norm lam 0 u - J_norm lam 1 u * deriv (J_norm lam 0) u < 0 := by
      rw [hnum_eq]
      exact mul_neg_of_pos_of_neg (by positivity) hcov_neg
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_ne_zero (J_norm_pos 0 hu_oo).ne')

lemma deriv_ξ_norm_pos {lam u : ℝ} (hlam : lam < -1 / 3) (hu : u ∈ Ico 0 (h_bnd lam)) :
    0 < deriv (ξ_norm lam) u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · rw [deriv_ξ_norm_zero]; linarith
  · have hu_oo : u ∈ Ioo 0 (h_bnd lam) := ⟨hu_pos, hu.2⟩
    have hev : ξ_norm lam =ᶠ[𝓝 u] fun t ↦ J_norm lam 1 t / J_norm lam 0 t := by
      filter_upwards [Ioo_mem_nhds hu_oo.1 hu_oo.2] with t ht
      exact ξ_norm_eq_div ht
    have hJ_nhds : Ico 0 (h_bnd lam) ∈ 𝓝 u :=
      Filter.mem_of_superset (Ioo_mem_nhds hu_oo.1 hu_oo.2) Ioo_subset_Ico_self
    rw [hev.deriv_eq, deriv_div_eq
      ((contDiffOn_J_norm lam 0).contDiffAt hJ_nhds |>.differentiableAt (by norm_num))
      ((contDiffOn_J_norm lam 1).contDiffAt hJ_nhds |>.differentiableAt (by norm_num))
      (J_norm_pos 0 hu_oo).ne']
    have hcov_pos := cov_sin_sq_T_ext_sign (X_ext lam)
      (fun v hv ↦ (analyticAt_X_ext hv).continuousAt.continuousWithinAt) hu_oo
      (fun θ₁ _ θ₂ _ ↦ by
        rcases lt_trichotomy (Real.sin θ₁ ^ 2) (Real.sin θ₂ ^ 2) with hlt | heq | hgt
        · have hv1 : u * Real.sin θ₁ ^ 2 ∈ Ico 0 (h_bnd lam) :=
            ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one θ₁)).trans_lt hu.2⟩
          have hv2 : u * Real.sin θ₂ ^ 2 ∈ Ico 0 (h_bnd lam) :=
            ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one θ₂)).trans_lt hu.2⟩
          have hX : X_ext lam (u * Real.sin θ₁ ^ 2) < X_ext lam (u * Real.sin θ₂ ^ 2) :=
            strictMonoOn_X_ext hlam hv1 hv2 (mul_lt_mul_of_pos_left hlt hu_pos)
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (sub_nonpos.mpr hX.le)
        · simp [heq]
        · have hv1 : u * Real.sin θ₁ ^ 2 ∈ Ico 0 (h_bnd lam) :=
            ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one θ₁)).trans_lt hu.2⟩
          have hv2 : u * Real.sin θ₂ ^ 2 ∈ Ico 0 (h_bnd lam) :=
            ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one θ₂)).trans_lt hu.2⟩
          have hX : X_ext lam (u * Real.sin θ₂ ^ 2) < X_ext lam (u * Real.sin θ₁ ^ 2) :=
            strictMonoOn_X_ext hlam hv2 hv1 (mul_lt_mul_of_pos_left hgt hu_pos)
          exact mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr hX.le))
      (by
        have hv1 : u * Real.sin (Real.pi / 6) ^ 2 ∈ Ico 0 (h_bnd lam) :=
          ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one _)).trans_lt hu.2⟩
        have hv2 : u * Real.sin (Real.pi / 3) ^ 2 ∈ Ico 0 (h_bnd lam) :=
          ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one _)).trans_lt hu.2⟩
        have hs_lt : Real.sin (Real.pi / 6) ^ 2 < Real.sin (Real.pi / 3) ^ 2 := by
          rw [Real.sin_pi_div_six, Real.sin_pi_div_three]
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        have hX : X_ext lam (u * Real.sin (Real.pi / 6) ^ 2) < X_ext lam (u * Real.sin (Real.pi / 3) ^ 2) :=
          strictMonoOn_X_ext hlam hv1 hv2 (mul_lt_mul_of_pos_left hs_lt hu_pos)
        exact mul_pos_of_neg_of_neg (sub_neg.mpr hs_lt) (sub_neg.mpr hX))
    have hnum_eq := deriv_ratio_J_norm_pos 1 hu_oo (X_ext lam) (fun v hv ↦ by
      unfold X_ext; rw [mul_div_cancel₀ _ (T_ext_pos 0 hv).ne'])
    have hnum : 0 < deriv (J_norm lam 1) u * J_norm lam 0 u - J_norm lam 1 u * deriv (J_norm lam 0) u := by
      rw [hnum_eq]
      exact mul_pos (by positivity) hcov_pos
    exact div_pos hnum (sq_pos_of_ne_zero (J_norm_pos 0 hu_oo).ne')

lemma deriv_η_norm_pos {lam u : ℝ} (hlam : -1 / 3 < lam) (hu : u ∈ Ico 0 (h_bnd lam)) :
    0 < deriv (η_norm lam) u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · rw [deriv_η_norm_zero]; linarith
  · have hu_oo : u ∈ Ioo 0 (h_bnd lam) := ⟨hu_pos, hu.2⟩
    have hev : η_norm lam =ᶠ[𝓝 u] fun t ↦ J_norm lam (-1) t / J_norm lam 0 t := by
      filter_upwards [Ioo_mem_nhds hu_oo.1 hu_oo.2] with t ht
      exact η_norm_eq_div ht
    have hJ_nhds : Ico 0 (h_bnd lam) ∈ 𝓝 u :=
      Filter.mem_of_superset (Ioo_mem_nhds hu_oo.1 hu_oo.2) Ioo_subset_Ico_self
    rw [hev.deriv_eq, deriv_div_eq
      ((contDiffOn_J_norm lam 0).contDiffAt hJ_nhds |>.differentiableAt (by norm_num))
      ((contDiffOn_J_norm lam (-1)).contDiffAt hJ_nhds |>.differentiableAt (by norm_num))
      (J_norm_pos 0 hu_oo).ne']
    have hcov_pos := cov_sin_sq_T_ext_sign (Y_ext lam)
      (fun v hv ↦ (analyticAt_Y_ext hv).continuousAt.continuousWithinAt) hu_oo
      (fun θ₁ _ θ₂ _ ↦ by
        rcases lt_trichotomy (Real.sin θ₁ ^ 2) (Real.sin θ₂ ^ 2) with hlt | heq | hgt
        · have hv1 : u * Real.sin θ₁ ^ 2 ∈ Ico 0 (h_bnd lam) :=
            ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one θ₁)).trans_lt hu.2⟩
          have hv2 : u * Real.sin θ₂ ^ 2 ∈ Ico 0 (h_bnd lam) :=
            ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one θ₂)).trans_lt hu.2⟩
          have hY : Y_ext lam (u * Real.sin θ₁ ^ 2) < Y_ext lam (u * Real.sin θ₂ ^ 2) :=
            strictMonoOn_Y_ext hlam hv1 hv2 (mul_lt_mul_of_pos_left hlt hu_pos)
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (sub_nonpos.mpr hY.le)
        · simp [heq]
        · have hv1 : u * Real.sin θ₁ ^ 2 ∈ Ico 0 (h_bnd lam) :=
            ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one θ₁)).trans_lt hu.2⟩
          have hv2 : u * Real.sin θ₂ ^ 2 ∈ Ico 0 (h_bnd lam) :=
            ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one θ₂)).trans_lt hu.2⟩
          have hY : Y_ext lam (u * Real.sin θ₂ ^ 2) < Y_ext lam (u * Real.sin θ₁ ^ 2) :=
            strictMonoOn_Y_ext hlam hv2 hv1 (mul_lt_mul_of_pos_left hgt hu_pos)
          exact mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr hY.le))
      (by
        have hv1 : u * Real.sin (Real.pi / 6) ^ 2 ∈ Ico 0 (h_bnd lam) :=
          ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one _)).trans_lt hu.2⟩
        have hv2 : u * Real.sin (Real.pi / 3) ^ 2 ∈ Ico 0 (h_bnd lam) :=
          ⟨mul_nonneg hu_pos.le (sq_nonneg _), (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one _)).trans_lt hu.2⟩
        have hs_lt : Real.sin (Real.pi / 6) ^ 2 < Real.sin (Real.pi / 3) ^ 2 := by
          rw [Real.sin_pi_div_six, Real.sin_pi_div_three]
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        have hY : Y_ext lam (u * Real.sin (Real.pi / 6) ^ 2) < Y_ext lam (u * Real.sin (Real.pi / 3) ^ 2) :=
          strictMonoOn_Y_ext hlam hv1 hv2 (mul_lt_mul_of_pos_left hs_lt hu_pos)
        exact mul_pos_of_neg_of_neg (sub_neg.mpr hs_lt) (sub_neg.mpr hY))
    have hnum_eq := deriv_ratio_J_norm_pos (-1) hu_oo (Y_ext lam) (fun v hv ↦ by
      unfold Y_ext; rw [mul_div_cancel₀ _ (T_ext_pos 0 hv).ne'])
    have hnum : 0 < deriv (J_norm lam (-1)) u * J_norm lam 0 u - J_norm lam (-1) u * deriv (J_norm lam 0) u := by
      rw [hnum_eq]
      exact mul_pos (by positivity) hcov_pos
    exact div_pos hnum (sq_pos_of_ne_zero (J_norm_pos 0 hu_oo).ne')

/-! ### Step 7B (Part 2): S3-symmetrization (`I₁ ≤ 0`), `τ`-IBP (`I₂ < 0`), and `prop:curvature` -/

private def det3 (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℝ) : ℝ :=
  a₀ * (b₁ * c₂ - b₂ * c₁) - a₁ * (b₀ * c₂ - b₂ * c₀) + a₂ * (b₀ * c₁ - b₁ * c₀)

private lemma det3_one_t_ψ_nonneg {lam v₁ v₂ v₃ : ℝ} (hv₁ : 0 ≤ v₁) (h12 : v₁ ≤ v₂)
    (h23 : v₂ ≤ v₃) (hv₃ : v₃ < h_bnd lam) :
    0 ≤ det3 1 v₁ (ψ_weight lam v₁) 1 v₂ (ψ_weight lam v₂) 1 v₃ (ψ_weight lam v₃) := by
  rcases eq_or_lt_of_le h12 with rfl | h12_lt
  · unfold det3; ring_nf; exact le_rfl
  rcases eq_or_lt_of_le h23 with rfl | h23_lt
  · unfold det3; ring_nf; exact le_rfl
  have hv₁_mem : v₁ ∈ Ico 0 (h_bnd lam) := ⟨hv₁, (h12_lt.trans h23_lt).trans hv₃⟩
  have hv₃_mem : v₃ ∈ Ico 0 (h_bnd lam) := ⟨hv₁.trans (h12_lt.le.trans h23_lt.le), hv₃⟩
  have h13 : 0 < v₃ - v₁ := sub_pos.mpr (h12_lt.trans h23_lt)
  let a : ℝ := (v₃ - v₂) / (v₃ - v₁)
  let b : ℝ := (v₂ - v₁) / (v₃ - v₁)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h23_lt.le) h13.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr h12_lt.le) h13.le
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [h13.ne']; ring
  have hcomb : a * v₁ + b * v₃ = v₂ := by dsimp [a, b]; field_simp [h13.ne']; ring
  have hconv := (convexOn_ψ_weight lam).2 hv₁_mem hv₃_mem ha hb hab
  simp only [smul_eq_mul] at hconv
  rw [hcomb] at hconv
  have hmul : (v₃ - v₁) * ψ_weight lam v₂ ≤
      (v₃ - v₁) * (a * ψ_weight lam v₁ + b * ψ_weight lam v₃) :=
    mul_le_mul_of_nonneg_left hconv h13.le
  have hsimp : (v₃ - v₁) * (a * ψ_weight lam v₁ + b * ψ_weight lam v₃) =
      (v₃ - v₂) * ψ_weight lam v₁ + (v₂ - v₁) * ψ_weight lam v₃ := by
    dsimp [a, b]; field_simp [h13.ne']
  rw [hsimp] at hmul
  unfold det3
  linarith

private lemma triple_integral_det3_X_Y {a b : ℝ} (f₁ f₂ f₃ X Y : ℝ → ℝ)
    (hf₁ : ContinuousOn f₁ (uIcc a b)) (hf₂ : ContinuousOn f₂ (uIcc a b))
    (hf₃ : ContinuousOn f₃ (uIcc a b)) (hX : ContinuousOn X (uIcc a b))
    (hY : ContinuousOn Y (uIcc a b)) :
    (∫ x₁ in a..b, ∫ x₂ in a..b, ∫ x₃ in a..b,
      f₁ x₁ * f₂ x₂ * f₃ x₃ * det3 1 (X x₁) (Y x₁) 1 (X x₂) (Y x₂) 1 (X x₃) (Y x₃)) =
    det3 (∫ x in a..b, f₁ x) (∫ x in a..b, f₁ x * X x) (∫ x in a..b, f₁ x * Y x)
      (∫ x in a..b, f₂ x) (∫ x in a..b, f₂ x * X x) (∫ x in a..b, f₂ x * Y x)
      (∫ x in a..b, f₃ x) (∫ x in a..b, f₃ x * X x) (∫ x in a..b, f₃ x * Y x) := by
  let I : (ℝ → ℝ) → ℕ → ℝ := fun f _ ↦ ∫ x in a..b, f x
  have i1 : IntervalIntegrable f₁ volume a b := hf₁.intervalIntegrable
  have i1X : IntervalIntegrable (fun x ↦ f₁ x * X x) volume a b := (hf₁.mul hX).intervalIntegrable
  have i1Y : IntervalIntegrable (fun x ↦ f₁ x * Y x) volume a b := (hf₁.mul hY).intervalIntegrable
  have i2 : IntervalIntegrable f₂ volume a b := hf₂.intervalIntegrable
  have i2X : IntervalIntegrable (fun x ↦ f₂ x * X x) volume a b := (hf₂.mul hX).intervalIntegrable
  have i2Y : IntervalIntegrable (fun x ↦ f₂ x * Y x) volume a b := (hf₂.mul hY).intervalIntegrable
  have i3 : IntervalIntegrable f₃ volume a b := hf₃.intervalIntegrable
  have i3X : IntervalIntegrable (fun x ↦ f₃ x * X x) volume a b := (hf₃.mul hX).intervalIntegrable
  have i3Y : IntervalIntegrable (fun x ↦ f₃ x * Y x) volume a b := (hf₃.mul hY).intervalIntegrable
  have hinner2 : ∀ x₁ x₂ : ℝ,
      (∫ x₃ in a..b, f₁ x₁ * f₂ x₂ * f₃ x₃ * det3 1 (X x₁) (Y x₁) 1 (X x₂) (Y x₂) 1 (X x₃) (Y x₃)) =
      (f₁ x₁ * (f₂ x₂ * X x₂)) * (∫ x₃ in a..b, f₃ x₃ * Y x₃) -
      (f₁ x₁ * (f₂ x₂ * Y x₂)) * (∫ x₃ in a..b, f₃ x₃ * X x₃) -
      ((f₁ x₁ * X x₁) * f₂ x₂) * (∫ x₃ in a..b, f₃ x₃ * Y x₃) +
      ((f₁ x₁ * X x₁) * (f₂ x₂ * Y x₂)) * (∫ x₃ in a..b, f₃ x₃) +
      ((f₁ x₁ * Y x₁) * f₂ x₂) * (∫ x₃ in a..b, f₃ x₃ * X x₃) -
      ((f₁ x₁ * Y x₁) * (f₂ x₂ * X x₂)) * (∫ x₃ in a..b, f₃ x₃) := by
    intro x₁ x₂
    have heq : (∫ x₃ in a..b, f₁ x₁ * f₂ x₂ * f₃ x₃ * det3 1 (X x₁) (Y x₁) 1 (X x₂) (Y x₂) 1 (X x₃) (Y x₃)) =
        ∫ x₃ in a..b,
          ((f₁ x₁ * (f₂ x₂ * X x₂)) * (f₃ x₃ * Y x₃) -
          (f₁ x₁ * (f₂ x₂ * Y x₂)) * (f₃ x₃ * X x₃) -
          ((f₁ x₁ * X x₁) * f₂ x₂) * (f₃ x₃ * Y x₃) +
          ((f₁ x₁ * X x₁) * (f₂ x₂ * Y x₂)) * f₃ x₃ +
          ((f₁ x₁ * Y x₁) * f₂ x₂) * (f₃ x₃ * X x₃) -
          ((f₁ x₁ * Y x₁) * (f₂ x₂ * X x₂)) * f₃ x₃) := by
      refine intervalIntegral.integral_congr fun x₃ _ ↦ ?_
      unfold det3; ring
    rw [heq]
    have t1 := i3Y.const_mul (f₁ x₁ * (f₂ x₂ * X x₂))
    have t2 := i3X.const_mul (f₁ x₁ * (f₂ x₂ * Y x₂))
    have t3 := i3Y.const_mul ((f₁ x₁ * X x₁) * f₂ x₂)
    have t4 := i3.const_mul ((f₁ x₁ * X x₁) * (f₂ x₂ * Y x₂))
    have t5 := i3X.const_mul ((f₁ x₁ * Y x₁) * f₂ x₂)
    have t6 := i3.const_mul ((f₁ x₁ * Y x₁) * (f₂ x₂ * X x₂))
    rw [intervalIntegral.integral_sub ((((t1.sub t2).sub t3).add t4).add t5) t6,
      intervalIntegral.integral_add (((t1.sub t2).sub t3).add t4) t5,
      intervalIntegral.integral_add ((t1.sub t2).sub t3) t4,
      intervalIntegral.integral_sub (t1.sub t2) t3,
      intervalIntegral.integral_sub t1 t2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hinner1 : ∀ x₁ : ℝ,
      (∫ x₂ in a..b, ∫ x₃ in a..b,
        f₁ x₁ * f₂ x₂ * f₃ x₃ * det3 1 (X x₁) (Y x₁) 1 (X x₂) (Y x₂) 1 (X x₃) (Y x₃)) =
      (f₁ x₁ * (∫ x₃ in a..b, f₃ x₃ * Y x₃)) * (∫ x₂ in a..b, f₂ x₂ * X x₂) -
      (f₁ x₁ * (∫ x₃ in a..b, f₃ x₃ * X x₃)) * (∫ x₂ in a..b, f₂ x₂ * Y x₂) -
      ((f₁ x₁ * X x₁) * (∫ x₃ in a..b, f₃ x₃ * Y x₃)) * (∫ x₂ in a..b, f₂ x₂) +
      ((f₁ x₁ * X x₁) * (∫ x₃ in a..b, f₃ x₃)) * (∫ x₂ in a..b, f₂ x₂ * Y x₂) +
      ((f₁ x₁ * Y x₁) * (∫ x₃ in a..b, f₃ x₃ * X x₃)) * (∫ x₂ in a..b, f₂ x₂) -
      ((f₁ x₁ * Y x₁) * (∫ x₃ in a..b, f₃ x₃)) * (∫ x₂ in a..b, f₂ x₂ * X x₂) := by
    intro x₁
    rw [intervalIntegral.integral_congr (fun x₂ _ ↦ hinner2 x₁ x₂)]
    have heq : (∫ x₂ in a..b,
          ((f₁ x₁ * (f₂ x₂ * X x₂)) * (∫ x₃ in a..b, f₃ x₃ * Y x₃) -
          (f₁ x₁ * (f₂ x₂ * Y x₂)) * (∫ x₃ in a..b, f₃ x₃ * X x₃) -
          ((f₁ x₁ * X x₁) * f₂ x₂) * (∫ x₃ in a..b, f₃ x₃ * Y x₃) +
          ((f₁ x₁ * X x₁) * (f₂ x₂ * Y x₂)) * (∫ x₃ in a..b, f₃ x₃) +
          ((f₁ x₁ * Y x₁) * f₂ x₂) * (∫ x₃ in a..b, f₃ x₃ * X x₃) -
          ((f₁ x₁ * Y x₁) * (f₂ x₂ * X x₂)) * (∫ x₃ in a..b, f₃ x₃))) =
        ∫ x₂ in a..b,
          ((f₁ x₁ * (∫ x₃ in a..b, f₃ x₃ * Y x₃)) * (f₂ x₂ * X x₂) -
          (f₁ x₁ * (∫ x₃ in a..b, f₃ x₃ * X x₃)) * (f₂ x₂ * Y x₂) -
          ((f₁ x₁ * X x₁) * (∫ x₃ in a..b, f₃ x₃ * Y x₃)) * f₂ x₂ +
          ((f₁ x₁ * X x₁) * (∫ x₃ in a..b, f₃ x₃)) * (f₂ x₂ * Y x₂) +
          ((f₁ x₁ * Y x₁) * (∫ x₃ in a..b, f₃ x₃ * X x₃)) * f₂ x₂ -
          ((f₁ x₁ * Y x₁) * (∫ x₃ in a..b, f₃ x₃)) * (f₂ x₂ * X x₂)) := by
      refine intervalIntegral.integral_congr fun x₂ _ ↦ ?_
      ring
    rw [heq]
    have s1 := i2X.const_mul (f₁ x₁ * (∫ x₃ in a..b, f₃ x₃ * Y x₃))
    have s2 := i2Y.const_mul (f₁ x₁ * (∫ x₃ in a..b, f₃ x₃ * X x₃))
    have s3 := i2.const_mul ((f₁ x₁ * X x₁) * (∫ x₃ in a..b, f₃ x₃ * Y x₃))
    have s4 := i2Y.const_mul ((f₁ x₁ * X x₁) * (∫ x₃ in a..b, f₃ x₃))
    have s5 := i2.const_mul ((f₁ x₁ * Y x₁) * (∫ x₃ in a..b, f₃ x₃ * X x₃))
    have s6 := i2X.const_mul ((f₁ x₁ * Y x₁) * (∫ x₃ in a..b, f₃ x₃))
    rw [intervalIntegral.integral_sub ((((s1.sub s2).sub s3).add s4).add s5) s6,
      intervalIntegral.integral_add (((s1.sub s2).sub s3).add s4) s5,
      intervalIntegral.integral_add ((s1.sub s2).sub s3) s4,
      intervalIntegral.integral_sub (s1.sub s2) s3,
      intervalIntegral.integral_sub s1 s2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_congr (fun x₁ _ ↦ hinner1 x₁)]
  have r1 := i1.mul_const ((∫ x₃ in a..b, f₃ x₃ * Y x₃) * (∫ x₂ in a..b, f₂ x₂ * X x₂))
  have r2 := i1.mul_const ((∫ x₃ in a..b, f₃ x₃ * X x₃) * (∫ x₂ in a..b, f₂ x₂ * Y x₂))
  have r3 := i1X.mul_const ((∫ x₃ in a..b, f₃ x₃ * Y x₃) * (∫ x₂ in a..b, f₂ x₂))
  have r4 := i1X.mul_const ((∫ x₃ in a..b, f₃ x₃) * (∫ x₂ in a..b, f₂ x₂ * Y x₂))
  have r5 := i1Y.mul_const ((∫ x₃ in a..b, f₃ x₃ * X x₃) * (∫ x₂ in a..b, f₂ x₂))
  have r6 := i1Y.mul_const ((∫ x₃ in a..b, f₃ x₃) * (∫ x₂ in a..b, f₂ x₂ * X x₂))
  have heq0 : (∫ x₁ in a..b,
        ((f₁ x₁ * (∫ x₃ in a..b, f₃ x₃ * Y x₃)) * (∫ x₂ in a..b, f₂ x₂ * X x₂) -
        (f₁ x₁ * (∫ x₃ in a..b, f₃ x₃ * X x₃)) * (∫ x₂ in a..b, f₂ x₂ * Y x₂) -
        ((f₁ x₁ * X x₁) * (∫ x₃ in a..b, f₃ x₃ * Y x₃)) * (∫ x₂ in a..b, f₂ x₂) +
        ((f₁ x₁ * X x₁) * (∫ x₃ in a..b, f₃ x₃)) * (∫ x₂ in a..b, f₂ x₂ * Y x₂) +
        ((f₁ x₁ * Y x₁) * (∫ x₃ in a..b, f₃ x₃ * X x₃)) * (∫ x₂ in a..b, f₂ x₂) -
        ((f₁ x₁ * Y x₁) * (∫ x₃ in a..b, f₃ x₃)) * (∫ x₂ in a..b, f₂ x₂ * X x₂))) =
      ∫ x₁ in a..b,
        (f₁ x₁ * ((∫ x₃ in a..b, f₃ x₃ * Y x₃) * (∫ x₂ in a..b, f₂ x₂ * X x₂)) -
        f₁ x₁ * ((∫ x₃ in a..b, f₃ x₃ * X x₃) * (∫ x₂ in a..b, f₂ x₂ * Y x₂)) -
        (f₁ x₁ * X x₁) * ((∫ x₃ in a..b, f₃ x₃ * Y x₃) * (∫ x₂ in a..b, f₂ x₂)) +
        (f₁ x₁ * X x₁) * ((∫ x₃ in a..b, f₃ x₃) * (∫ x₂ in a..b, f₂ x₂ * Y x₂)) +
        (f₁ x₁ * Y x₁) * ((∫ x₃ in a..b, f₃ x₃ * X x₃) * (∫ x₂ in a..b, f₂ x₂)) -
        (f₁ x₁ * Y x₁) * ((∫ x₃ in a..b, f₃ x₃) * (∫ x₂ in a..b, f₂ x₂ * X x₂))) := by
    refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
    ring
  rw [heq0, intervalIntegral.integral_sub ((((r1.sub r2).sub r3).add r4).add r5) r6,
    intervalIntegral.integral_add (((r1.sub r2).sub r3).add r4) r5,
    intervalIntegral.integral_add ((r1.sub r2).sub r3) r4,
    intervalIntegral.integral_sub (r1.sub r2) r3,
    intervalIntegral.integral_sub r1 r2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  unfold det3; ring

private lemma integral_det3_symmetrize {a b : ℝ} (w t ψ X Y : ℝ → ℝ)
    (hw : ContinuousOn w (uIcc a b)) (ht : ContinuousOn t (uIcc a b))
    (hψ : ContinuousOn ψ (uIcc a b)) (hX : ContinuousOn X (uIcc a b)) (hY : ContinuousOn Y (uIcc a b)) :
    6 * det3 (∫ x in a..b, w x) (∫ x in a..b, w x * X x) (∫ x in a..b, w x * Y x)
        (∫ x in a..b, t x * w x) (∫ x in a..b, (t x * w x) * X x) (∫ x in a..b, (t x * w x) * Y x)
        (∫ x in a..b, ψ x * w x) (∫ x in a..b, (ψ x * w x) * X x) (∫ x in a..b, (ψ x * w x) * Y x) =
      ∫ x₁ in a..b, ∫ x₂ in a..b, ∫ x₃ in a..b,
        w x₁ * w x₂ * w x₃ * det3 1 (t x₁) (ψ x₁) 1 (t x₂) (ψ x₂) 1 (t x₃) (ψ x₃) *
          det3 1 (X x₁) (Y x₁) 1 (X x₂) (Y x₂) 1 (X x₃) (Y x₃) := by
  have htw : ContinuousOn (fun x ↦ t x * w x) (uIcc a b) := ht.mul hw
  have hψw : ContinuousOn (fun x ↦ ψ x * w x) (uIcc a b) := hψ.mul hw
  have p1 := triple_integral_det3_X_Y w (fun x ↦ t x * w x) (fun x ↦ ψ x * w x) X Y hw htw hψw hX hY
  have p2 := triple_integral_det3_X_Y w (fun x ↦ ψ x * w x) (fun x ↦ t x * w x) X Y hw hψw htw hX hY
  have p3 := triple_integral_det3_X_Y (fun x ↦ t x * w x) w (fun x ↦ ψ x * w x) X Y htw hw hψw hX hY
  have p4 := triple_integral_det3_X_Y (fun x ↦ t x * w x) (fun x ↦ ψ x * w x) w X Y htw hψw hw hX hY
  have p5 := triple_integral_det3_X_Y (fun x ↦ ψ x * w x) w (fun x ↦ t x * w x) X Y hψw hw htw hX hY
  have p6 := triple_integral_det3_X_Y (fun x ↦ ψ x * w x) (fun x ↦ t x * w x) w X Y hψw htw hw hX hY
  have h_det_perm :
      det3 (∫ x in a..b, w x) (∫ x in a..b, w x * X x) (∫ x in a..b, w x * Y x)
          (∫ x in a..b, t x * w x) (∫ x in a..b, (t x * w x) * X x) (∫ x in a..b, (t x * w x) * Y x)
          (∫ x in a..b, ψ x * w x) (∫ x in a..b, (ψ x * w x) * X x) (∫ x in a..b, (ψ x * w x) * Y x) =
        -det3 (∫ x in a..b, w x) (∫ x in a..b, w x * X x) (∫ x in a..b, w x * Y x)
          (∫ x in a..b, ψ x * w x) (∫ x in a..b, (ψ x * w x) * X x) (∫ x in a..b, (ψ x * w x) * Y x)
          (∫ x in a..b, t x * w x) (∫ x in a..b, (t x * w x) * X x) (∫ x in a..b, (t x * w x) * Y x) := by
    unfold det3; ring
  let D : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ := fun f₁ f₂ f₃ x₁ x₂ x₃ ↦
    f₁ x₁ * f₂ x₂ * f₃ x₃ * det3 1 (X x₁) (Y x₁) 1 (X x₂) (Y x₂) 1 (X x₃) (Y x₃)
  have h_int_D : ∀ f₁ f₂ f₃ : ℝ → ℝ, ContinuousOn f₁ (uIcc a b) → ContinuousOn f₂ (uIcc a b) →
      ContinuousOn f₃ (uIcc a b) →
      (IntervalIntegrable (fun x₁ ↦ ∫ x₂ in a..b, ∫ x₃ in a..b, D f₁ f₂ f₃ x₁ x₂ x₃) volume a b) ∧
      (∀ x₁ : ℝ, IntervalIntegrable (fun x₂ ↦ ∫ x₃ in a..b, D f₁ f₂ f₃ x₁ x₂ x₃) volume a b) ∧
      (∀ x₁ x₂ : ℝ, IntervalIntegrable (fun x₃ ↦ D f₁ f₂ f₃ x₁ x₂ x₃) volume a b) := by
    intro f₁ f₂ f₃ hf₁ hf₂ hf₃
    have hD_cont : ∀ x₁ x₂ : ℝ, ContinuousOn (fun x₃ ↦ D f₁ f₂ f₃ x₁ x₂ x₃) (uIcc a b) := fun x₁ x₂ ↦ by
      have hdet : ContinuousOn (fun x₃ ↦ det3 1 (X x₁) (Y x₁) 1 (X x₂) (Y x₂) 1 (X x₃) (Y x₃)) (uIcc a b) := by
        have heq : (fun x₃ ↦ det3 1 (X x₁) (Y x₁) 1 (X x₂) (Y x₂) 1 (X x₃) (Y x₃)) =
            fun x₃ ↦ (X x₂ - X x₁) * Y x₃ - (Y x₂ - Y x₁) * X x₃ + (X x₁ * Y x₂ - Y x₁ * X x₂) := by
          ext x₃; unfold det3; ring
        rw [heq]
        exact (((continuousOn_const.mul hY).sub (continuousOn_const.mul hX)).add continuousOn_const)
      exact (continuousOn_const.mul hf₃).mul hdet
    have h_inner_x₂ : ∀ x₁ : ℝ, ContinuousOn (fun x₂ ↦ ∫ x₃ in a..b, D f₁ f₂ f₃ x₁ x₂ x₃) (uIcc a b) := by
      intro x₁
      have heq : (fun x₂ ↦ ∫ x₃ in a..b, D f₁ f₂ f₃ x₁ x₂ x₃) = fun x₂ ↦
          (f₁ x₁ * (f₂ x₂ * X x₂)) * (∫ x₃ in a..b, f₃ x₃ * Y x₃) -
          (f₁ x₁ * (f₂ x₂ * Y x₂)) * (∫ x₃ in a..b, f₃ x₃ * X x₃) -
          ((f₁ x₁ * X x₁) * f₂ x₂) * (∫ x₃ in a..b, f₃ x₃ * Y x₃) +
          ((f₁ x₁ * X x₁) * (f₂ x₂ * Y x₂)) * (∫ x₃ in a..b, f₃ x₃) +
          ((f₁ x₁ * Y x₁) * f₂ x₂) * (∫ x₃ in a..b, f₃ x₃ * X x₃) -
          ((f₁ x₁ * Y x₁) * (f₂ x₂ * X x₂)) * (∫ x₃ in a..b, f₃ x₃) := by
        ext x₂
        have hcon : (∫ x₃ in a..b, D f₁ f₂ f₃ x₁ x₂ x₃) = ∫ x₃ in a..b,
            ((f₁ x₁ * (f₂ x₂ * X x₂)) * (f₃ x₃ * Y x₃) -
            (f₁ x₁ * (f₂ x₂ * Y x₂)) * (f₃ x₃ * X x₃) -
            ((f₁ x₁ * X x₁) * f₂ x₂) * (f₃ x₃ * Y x₃) +
            ((f₁ x₁ * X x₁) * (f₂ x₂ * Y x₂)) * f₃ x₃ +
            ((f₁ x₁ * Y x₁) * f₂ x₂) * (f₃ x₃ * X x₃) -
            ((f₁ x₁ * Y x₁) * (f₂ x₂ * X x₂)) * f₃ x₃) := by
          refine intervalIntegral.integral_congr fun x₃ _ ↦ ?_; dsimp [D]; unfold det3; ring
        rw [hcon]
        have i3 : IntervalIntegrable f₃ volume a b := hf₃.intervalIntegrable
        have i3X : IntervalIntegrable (fun x ↦ f₃ x * X x) volume a b := (hf₃.mul hX).intervalIntegrable
        have i3Y : IntervalIntegrable (fun x ↦ f₃ x * Y x) volume a b := (hf₃.mul hY).intervalIntegrable
        have t1 := i3Y.const_mul (f₁ x₁ * (f₂ x₂ * X x₂))
        have t2 := i3X.const_mul (f₁ x₁ * (f₂ x₂ * Y x₂))
        have t3 := i3Y.const_mul ((f₁ x₁ * X x₁) * f₂ x₂)
        have t4 := i3.const_mul ((f₁ x₁ * X x₁) * (f₂ x₂ * Y x₂))
        have t5 := i3X.const_mul ((f₁ x₁ * Y x₁) * f₂ x₂)
        have t6 := i3.const_mul ((f₁ x₁ * Y x₁) * (f₂ x₂ * X x₂))
        rw [intervalIntegral.integral_sub ((((t1.sub t2).sub t3).add t4).add t5) t6,
          intervalIntegral.integral_add (((t1.sub t2).sub t3).add t4) t5,
          intervalIntegral.integral_add ((t1.sub t2).sub t3) t4,
          intervalIntegral.integral_sub (t1.sub t2) t3,
          intervalIntegral.integral_sub t1 t2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [heq]
      exact (((((continuousOn_const.mul (hf₂.mul hX)).mul continuousOn_const).sub
        ((continuousOn_const.mul (hf₂.mul hY)).mul continuousOn_const)).sub
        ((continuousOn_const.mul hf₂).mul continuousOn_const)).add
        ((continuousOn_const.mul (hf₂.mul hY)).mul continuousOn_const)).add
        ((continuousOn_const.mul hf₂).mul continuousOn_const) |>.sub
        ((continuousOn_const.mul (hf₂.mul hX)).mul continuousOn_const)
    have h_outer : ContinuousOn (fun x₁ ↦ ∫ x₂ in a..b, ∫ x₃ in a..b, D f₁ f₂ f₃ x₁ x₂ x₃) (uIcc a b) := by
      have heq : (fun x₁ ↦ ∫ x₂ in a..b, ∫ x₃ in a..b, D f₁ f₂ f₃ x₁ x₂ x₃) = fun x₁ ↦
          (f₁ x₁ * (∫ x₃ in a..b, f₃ x₃ * Y x₃)) * (∫ x₂ in a..b, f₂ x₂ * X x₂) -
          (f₁ x₁ * (∫ x₃ in a..b, f₃ x₃ * X x₃)) * (∫ x₂ in a..b, f₂ x₂ * Y x₂) -
          ((f₁ x₁ * X x₁) * (∫ x₃ in a..b, f₃ x₃ * Y x₃)) * (∫ x₂ in a..b, f₂ x₂) +
          ((f₁ x₁ * X x₁) * (∫ x₃ in a..b, f₃ x₃)) * (∫ x₂ in a..b, f₂ x₂ * Y x₂) +
          ((f₁ x₁ * Y x₁) * (∫ x₃ in a..b, f₃ x₃ * X x₃)) * (∫ x₂ in a..b, f₂ x₂) -
          ((f₁ x₁ * Y x₁) * (∫ x₃ in a..b, f₃ x₃)) * (∫ x₂ in a..b, f₂ x₂ * X x₂) := by
        ext x₁
        have i2 : IntervalIntegrable f₂ volume a b := hf₂.intervalIntegrable
        have i2X : IntervalIntegrable (fun x ↦ f₂ x * X x) volume a b := (hf₂.mul hX).intervalIntegrable
        have i2Y : IntervalIntegrable (fun x ↦ f₂ x * Y x) volume a b := (hf₂.mul hY).intervalIntegrable
        have hcon : (∫ x₂ in a..b, ∫ x₃ in a..b, D f₁ f₂ f₃ x₁ x₂ x₃) = ∫ x₂ in a..b,
            ((f₁ x₁ * (∫ x₃ in a..b, f₃ x₃ * Y x₃)) * (f₂ x₂ * X x₂) -
            (f₁ x₁ * (∫ x₃ in a..b, f₃ x₃ * X x₃)) * (f₂ x₂ * Y x₂) -
            ((f₁ x₁ * X x₁) * (∫ x₃ in a..b, f₃ x₃ * Y x₃)) * f₂ x₂ +
            ((f₁ x₁ * X x₁) * (∫ x₃ in a..b, f₃ x₃)) * (f₂ x₂ * Y x₂) +
            ((f₁ x₁ * Y x₁) * (∫ x₃ in a..b, f₃ x₃ * X x₃)) * f₂ x₂ -
            ((f₁ x₁ * Y x₁) * (∫ x₃ in a..b, f₃ x₃)) * (f₂ x₂ * X x₂)) := by
          refine intervalIntegral.integral_congr fun x₂ _ ↦ ?_
          have hcon3 : (∫ x₃ in a..b, D f₁ f₂ f₃ x₁ x₂ x₃) = ∫ x₃ in a..b,
              ((f₁ x₁ * (f₂ x₂ * X x₂)) * (f₃ x₃ * Y x₃) -
              (f₁ x₁ * (f₂ x₂ * Y x₂)) * (f₃ x₃ * X x₃) -
              ((f₁ x₁ * X x₁) * f₂ x₂) * (f₃ x₃ * Y x₃) +
              ((f₁ x₁ * X x₁) * (f₂ x₂ * Y x₂)) * f₃ x₃ +
              ((f₁ x₁ * Y x₁) * f₂ x₂) * (f₃ x₃ * X x₃) -
              ((f₁ x₁ * Y x₁) * (f₂ x₂ * X x₂)) * f₃ x₃) := by
            refine intervalIntegral.integral_congr fun x₃ _ ↦ ?_; dsimp [D]; unfold det3; ring
          rw [hcon3]
          have i3 : IntervalIntegrable f₃ volume a b := hf₃.intervalIntegrable
          have i3X : IntervalIntegrable (fun x ↦ f₃ x * X x) volume a b := (hf₃.mul hX).intervalIntegrable
          have i3Y : IntervalIntegrable (fun x ↦ f₃ x * Y x) volume a b := (hf₃.mul hY).intervalIntegrable
          have t1 := i3Y.const_mul (f₁ x₁ * (f₂ x₂ * X x₂))
          have t2 := i3X.const_mul (f₁ x₁ * (f₂ x₂ * Y x₂))
          have t3 := i3Y.const_mul ((f₁ x₁ * X x₁) * f₂ x₂)
          have t4 := i3.const_mul ((f₁ x₁ * X x₁) * (f₂ x₂ * Y x₂))
          have t5 := i3X.const_mul ((f₁ x₁ * Y x₁) * f₂ x₂)
          have t6 := i3.const_mul ((f₁ x₁ * Y x₁) * (f₂ x₂ * X x₂))
          rw [intervalIntegral.integral_sub ((((t1.sub t2).sub t3).add t4).add t5) t6,
            intervalIntegral.integral_add (((t1.sub t2).sub t3).add t4) t5,
            intervalIntegral.integral_add ((t1.sub t2).sub t3) t4,
            intervalIntegral.integral_sub (t1.sub t2) t3,
            intervalIntegral.integral_sub t1 t2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          ring
        rw [hcon]
        have s1 := i2X.const_mul (f₁ x₁ * (∫ x₃ in a..b, f₃ x₃ * Y x₃))
        have s2 := i2Y.const_mul (f₁ x₁ * (∫ x₃ in a..b, f₃ x₃ * X x₃))
        have s3 := i2.const_mul ((f₁ x₁ * X x₁) * (∫ x₃ in a..b, f₃ x₃ * Y x₃))
        have s4 := i2Y.const_mul ((f₁ x₁ * X x₁) * (∫ x₃ in a..b, f₃ x₃))
        have s5 := i2.const_mul ((f₁ x₁ * Y x₁) * (∫ x₃ in a..b, f₃ x₃ * X x₃))
        have s6 := i2X.const_mul ((f₁ x₁ * Y x₁) * (∫ x₃ in a..b, f₃ x₃))
        rw [intervalIntegral.integral_sub ((((s1.sub s2).sub s3).add s4).add s5) s6,
          intervalIntegral.integral_add (((s1.sub s2).sub s3).add s4) s5,
          intervalIntegral.integral_add ((s1.sub s2).sub s3) s4,
          intervalIntegral.integral_sub (s1.sub s2) s3,
          intervalIntegral.integral_sub s1 s2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [heq]
      exact ((((((hf₁.mul continuousOn_const).mul continuousOn_const).sub
        ((hf₁.mul continuousOn_const).mul continuousOn_const)).sub
        (((hf₁.mul hX).mul continuousOn_const).mul continuousOn_const)).add
        (((hf₁.mul hX).mul continuousOn_const).mul continuousOn_const)).add
        (((hf₁.mul hY).mul continuousOn_const).mul continuousOn_const)).sub
        (((hf₁.mul hY).mul continuousOn_const).mul continuousOn_const)
    exact ⟨h_outer.intervalIntegrable, fun x₁ ↦ (h_inner_x₂ x₁).intervalIntegrable,
      fun x₁ x₂ ↦ (hD_cont x₁ x₂).intervalIntegrable⟩
  obtain ⟨o1, m1, i1⟩ := h_int_D w (fun x ↦ t x * w x) (fun x ↦ ψ x * w x) hw htw hψw
  obtain ⟨o2, m2, i2⟩ := h_int_D w (fun x ↦ ψ x * w x) (fun x ↦ t x * w x) hw hψw htw
  obtain ⟨o3, m3, i3⟩ := h_int_D (fun x ↦ t x * w x) w (fun x ↦ ψ x * w x) htw hw hψw
  obtain ⟨o4, m4, i4⟩ := h_int_D (fun x ↦ t x * w x) (fun x ↦ ψ x * w x) w htw hψw hw
  obtain ⟨o5, m5, i5⟩ := h_int_D (fun x ↦ ψ x * w x) w (fun x ↦ t x * w x) hψw hw htw
  obtain ⟨o6, m6, i6⟩ := h_int_D (fun x ↦ ψ x * w x) (fun x ↦ t x * w x) w hψw htw hw
  have hsum_eq : (∫ x₁ in a..b, ∫ x₂ in a..b, ∫ x₃ in a..b,
        w x₁ * w x₂ * w x₃ * det3 1 (t x₁) (ψ x₁) 1 (t x₂) (ψ x₂) 1 (t x₃) (ψ x₃) *
          det3 1 (X x₁) (Y x₁) 1 (X x₂) (Y x₂) 1 (X x₃) (Y x₃)) =
      (∫ x₁ in a..b, ∫ x₂ in a..b, ∫ x₃ in a..b, D w (fun x ↦ t x * w x) (fun x ↦ ψ x * w x) x₁ x₂ x₃) -
      (∫ x₁ in a..b, ∫ x₂ in a..b, ∫ x₃ in a..b, D w (fun x ↦ ψ x * w x) (fun x ↦ t x * w x) x₁ x₂ x₃) -
      (∫ x₁ in a..b, ∫ x₂ in a..b, ∫ x₃ in a..b, D (fun x ↦ t x * w x) w (fun x ↦ ψ x * w x) x₁ x₂ x₃) +
      (∫ x₁ in a..b, ∫ x₂ in a..b, ∫ x₃ in a..b, D (fun x ↦ t x * w x) (fun x ↦ ψ x * w x) w x₁ x₂ x₃) +
      (∫ x₁ in a..b, ∫ x₂ in a..b, ∫ x₃ in a..b, D (fun x ↦ ψ x * w x) w (fun x ↦ t x * w x) x₁ x₂ x₃) -
      (∫ x₁ in a..b, ∫ x₂ in a..b, ∫ x₃ in a..b, D (fun x ↦ ψ x * w x) (fun x ↦ t x * w x) w x₁ x₂ x₃) := by
    have hpt : ∀ x₁ x₂ x₃ : ℝ,
        w x₁ * w x₂ * w x₃ * det3 1 (t x₁) (ψ x₁) 1 (t x₂) (ψ x₂) 1 (t x₃) (ψ x₃) *
          det3 1 (X x₁) (Y x₁) 1 (X x₂) (Y x₂) 1 (X x₃) (Y x₃) =
        D w (fun x ↦ t x * w x) (fun x ↦ ψ x * w x) x₁ x₂ x₃ -
        D w (fun x ↦ ψ x * w x) (fun x ↦ t x * w x) x₁ x₂ x₃ -
        D (fun x ↦ t x * w x) w (fun x ↦ ψ x * w x) x₁ x₂ x₃ +
        D (fun x ↦ t x * w x) (fun x ↦ ψ x * w x) w x₁ x₂ x₃ +
        D (fun x ↦ ψ x * w x) w (fun x ↦ t x * w x) x₁ x₂ x₃ -
        D (fun x ↦ ψ x * w x) (fun x ↦ t x * w x) w x₁ x₂ x₃ := by
      intro x₁ x₂ x₃; dsimp [D]; unfold det3; ring
    have hstep3 : ∀ x₁ x₂ : ℝ,
        (∫ x₃ in a..b, w x₁ * w x₂ * w x₃ * det3 1 (t x₁) (ψ x₁) 1 (t x₂) (ψ x₂) 1 (t x₃) (ψ x₃) *
          det3 1 (X x₁) (Y x₁) 1 (X x₂) (Y x₂) 1 (X x₃) (Y x₃)) =
        (∫ x₃ in a..b, D w (fun x ↦ t x * w x) (fun x ↦ ψ x * w x) x₁ x₂ x₃) -
        (∫ x₃ in a..b, D w (fun x ↦ ψ x * w x) (fun x ↦ t x * w x) x₁ x₂ x₃) -
        (∫ x₃ in a..b, D (fun x ↦ t x * w x) w (fun x ↦ ψ x * w x) x₁ x₂ x₃) +
        (∫ x₃ in a..b, D (fun x ↦ t x * w x) (fun x ↦ ψ x * w x) w x₁ x₂ x₃) +
        (∫ x₃ in a..b, D (fun x ↦ ψ x * w x) w (fun x ↦ t x * w x) x₁ x₂ x₃) -
        (∫ x₃ in a..b, D (fun x ↦ ψ x * w x) (fun x ↦ t x * w x) w x₁ x₂ x₃) := by
      intro x₁ x₂
      rw [intervalIntegral.integral_congr fun x₃ _ ↦ hpt x₁ x₂ x₃,
        intervalIntegral.integral_sub ((((i1 x₁ x₂).sub (i2 x₁ x₂)).sub (i3 x₁ x₂)).add (i4 x₁ x₂) |>.add (i5 x₁ x₂)) (i6 x₁ x₂),
        intervalIntegral.integral_add ((((i1 x₁ x₂).sub (i2 x₁ x₂)).sub (i3 x₁ x₂)).add (i4 x₁ x₂)) (i5 x₁ x₂),
        intervalIntegral.integral_add (((i1 x₁ x₂).sub (i2 x₁ x₂)).sub (i3 x₁ x₂)) (i4 x₁ x₂),
        intervalIntegral.integral_sub ((i1 x₁ x₂).sub (i2 x₁ x₂)) (i3 x₁ x₂),
        intervalIntegral.integral_sub (i1 x₁ x₂) (i2 x₁ x₂)]
    have hstep2 : ∀ x₁ : ℝ,
        (∫ x₂ in a..b, ∫ x₃ in a..b,
          w x₁ * w x₂ * w x₃ * det3 1 (t x₁) (ψ x₁) 1 (t x₂) (ψ x₂) 1 (t x₃) (ψ x₃) *
            det3 1 (X x₁) (Y x₁) 1 (X x₂) (Y x₂) 1 (X x₃) (Y x₃)) =
        (∫ x₂ in a..b, ∫ x₃ in a..b, D w (fun x ↦ t x * w x) (fun x ↦ ψ x * w x) x₁ x₂ x₃) -
        (∫ x₂ in a..b, ∫ x₃ in a..b, D w (fun x ↦ ψ x * w x) (fun x ↦ t x * w x) x₁ x₂ x₃) -
        (∫ x₂ in a..b, ∫ x₃ in a..b, D (fun x ↦ t x * w x) w (fun x ↦ ψ x * w x) x₁ x₂ x₃) +
        (∫ x₂ in a..b, ∫ x₃ in a..b, D (fun x ↦ t x * w x) (fun x ↦ ψ x * w x) w x₁ x₂ x₃) +
        (∫ x₂ in a..b, ∫ x₃ in a..b, D (fun x ↦ ψ x * w x) w (fun x ↦ t x * w x) x₁ x₂ x₃) -
        (∫ x₂ in a..b, ∫ x₃ in a..b, D (fun x ↦ ψ x * w x) (fun x ↦ t x * w x) w x₁ x₂ x₃) := by
      intro x₁
      rw [intervalIntegral.integral_congr fun x₂ _ ↦ hstep3 x₁ x₂,
        intervalIntegral.integral_sub ((((m1 x₁).sub (m2 x₁)).sub (m3 x₁)).add (m4 x₁) |>.add (m5 x₁)) (m6 x₁),
        intervalIntegral.integral_add ((((m1 x₁).sub (m2 x₁)).sub (m3 x₁)).add (m4 x₁)) (m5 x₁),
        intervalIntegral.integral_add (((m1 x₁).sub (m2 x₁)).sub (m3 x₁)) (m4 x₁),
        intervalIntegral.integral_sub ((m1 x₁).sub (m2 x₁)) (m3 x₁),
        intervalIntegral.integral_sub (m1 x₁) (m2 x₁)]
    rw [intervalIntegral.integral_congr fun x₁ _ ↦ hstep2 x₁,
      intervalIntegral.integral_sub ((((o1.sub o2).sub o3).add o4).add o5) o6,
      intervalIntegral.integral_add (((o1.sub o2).sub o3).add o4) o5,
      intervalIntegral.integral_add ((o1.sub o2).sub o3) o4,
      intervalIntegral.integral_sub (o1.sub o2) o3,
      intervalIntegral.integral_sub o1 o2]
  rw [hsum_eq]
  change 6 * det3 _ _ _ _ _ _ _ _ _ = _
  rw [p1, p2, p3, p4, p5, p6]
  unfold det3; ring

private lemma I1_curv_nonpos {lam u : ℝ} (hlam : lam ≠ -1 / 3) (hu : u ∈ Ioo 0 (h_bnd lam)) :
    det3 (∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam 0 (u * Real.sin θ ^ 2))
        (∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam 0 (u * Real.sin θ ^ 2) * X_ext lam (u * Real.sin θ ^ 2))
        (∫ θ in (0 : ℝ)..(Real.pi / 2), T_ext lam 0 (u * Real.sin θ ^ 2) * Y_ext lam (u * Real.sin θ ^ 2))
        (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * T_ext lam 0 (u * Real.sin θ ^ 2))
        (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ ^ 2 * T_ext lam 0 (u * Real.sin θ ^ 2)) * X_ext lam (u * Real.sin θ ^ 2))
        (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ ^ 2 * T_ext lam 0 (u * Real.sin θ ^ 2)) * Y_ext lam (u * Real.sin θ ^ 2))
        (∫ θ in (0 : ℝ)..(Real.pi / 2), ψ_weight lam (u * Real.sin θ ^ 2) * T_ext lam 0 (u * Real.sin θ ^ 2))
        (∫ θ in (0 : ℝ)..(Real.pi / 2), (ψ_weight lam (u * Real.sin θ ^ 2) * T_ext lam 0 (u * Real.sin θ ^ 2)) * X_ext lam (u * Real.sin θ ^ 2))
        (∫ θ in (0 : ℝ)..(Real.pi / 2), (ψ_weight lam (u * Real.sin θ ^ 2) * T_ext lam 0 (u * Real.sin θ ^ 2)) * Y_ext lam (u * Real.sin θ ^ 2)) ≤ 0 := by
  let w : ℝ → ℝ := fun θ ↦ T_ext lam 0 (u * Real.sin θ ^ 2)
  let t : ℝ → ℝ := fun θ ↦ Real.sin θ ^ 2
  let ψ : ℝ → ℝ := fun θ ↦ ψ_weight lam (u * Real.sin θ ^ 2)
  let X : ℝ → ℝ := fun θ ↦ X_ext lam (u * Real.sin θ ^ 2)
  let Y : ℝ → ℝ := fun θ ↦ Y_ext lam (u * Real.sin θ ^ 2)
  have hv_mem : ∀ θ : ℝ, u * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam) := fun θ ↦
    ⟨mul_nonneg hu.1.le (sq_nonneg _),
      (mul_le_of_le_one_right hu.1.le (Real.sin_sq_le_one θ)).trans_lt hu.2⟩
  have hw : ContinuousOn w (uIcc 0 (Real.pi / 2)) := fun θ _ ↦
    (continuousAt_comp_u_mul_sin_sq (analyticAt_T_ext 0 (hv_mem θ)).continuousAt).continuousWithinAt
  have ht : ContinuousOn t (uIcc 0 (Real.pi / 2)) := fun θ _ ↦
    (Real.continuous_sin.continuousAt.pow 2).continuousWithinAt
  have hX : ContinuousOn X (uIcc 0 (Real.pi / 2)) := fun θ _ ↦
    (continuousAt_comp_u_mul_sin_sq (analyticAt_X_ext (hv_mem θ)).continuousAt).continuousWithinAt
  have hY : ContinuousOn Y (uIcc 0 (Real.pi / 2)) := fun θ _ ↦
    (continuousAt_comp_u_mul_sin_sq (analyticAt_Y_ext (hv_mem θ)).continuousAt).continuousWithinAt
  have hψ : ContinuousOn ψ (uIcc 0 (Real.pi / 2)) := fun θ _ ↦ by
    have hψ_at : ContinuousAt (ψ_weight lam) (u * Real.sin θ ^ 2) := by
      unfold ψ_weight
      exact ((continuousAt_id.mul (analyticAt_T_ext 0 (hv_mem θ)).deriv.continuousAt).div
        (analyticAt_T_ext 0 (hv_mem θ)).continuousAt (T_ext_pos 0 (hv_mem θ)).ne')
    exact (continuousAt_comp_u_mul_sin_sq hψ_at).continuousWithinAt
  have hsym := integral_det3_symmetrize w t ψ X Y hw ht hψ hX hY
  have h_pt_nonpos : ∀ θ₁ θ₂ θ₃ : ℝ,
      w θ₁ * w θ₂ * w θ₃ * det3 1 (t θ₁) (ψ θ₁) 1 (t θ₂) (ψ θ₂) 1 (t θ₃) (ψ θ₃) *
        det3 1 (X θ₁) (Y θ₁) 1 (X θ₂) (Y θ₂) 1 (X θ₃) (Y θ₃) ≤ 0 := by
    let F : ℝ → ℝ → ℝ → ℝ := fun a b c ↦
      det3 1 (t a) (ψ a) 1 (t b) (ψ b) 1 (t c) (ψ c) *
        det3 1 (X a) (Y a) 1 (X b) (Y b) 1 (X c) (Y c)
    have hF_ord : ∀ a b c : ℝ, t a ≤ t b → t b ≤ t c → F a b c ≤ 0 := by
      intro a b c hab hbc
      have h1 : 0 ≤ det3 1 (t a) (ψ a) 1 (t b) (ψ b) 1 (t c) (ψ c) := by
        have h_eq : u * det3 1 (t a) (ψ a) 1 (t b) (ψ b) 1 (t c) (ψ c) =
            det3 1 (u * t a) (ψ a) 1 (u * t b) (ψ b) 1 (u * t c) (ψ c) := by
          unfold det3; ring
        have h_nn := det3_one_t_ψ_nonneg (hv_mem a).1 (mul_le_mul_of_nonneg_left hab hu.1.le)
          (mul_le_mul_of_nonneg_left hbc hu.1.le) (hv_mem c).2
        rw [← h_eq] at h_nn
        exact nonneg_of_mul_nonneg_right h_nn hu.1
      have h2 : det3 1 (X a) (Y a) 1 (X b) (Y b) 1 (X c) (Y c) ≤ 0 := by
        rcases eq_or_lt_of_le hab with heq1 | hlt1
        · have h_eq : Real.sin a ^ 2 = Real.sin b ^ 2 := heq1
          dsimp [X, Y]; rw [h_eq]; unfold det3; ring_nf; exact le_rfl
        rcases eq_or_lt_of_le hbc with heq2 | hlt2
        · have h_eq : Real.sin b ^ 2 = Real.sin c ^ 2 := heq2
          dsimp [X, Y]; rw [h_eq]; unfold det3; ring_nf; exact le_rfl
        have hdet := det3_one_X_Y_neg hlam (hv_mem a) (hv_mem b) (hv_mem c)
          (mul_lt_mul_of_pos_left hlt1 hu.1) (mul_lt_mul_of_pos_left hlt2 hu.1)
        have hid : det3 1 (X a) (Y a) 1 (X b) (Y b) 1 (X c) (Y c) =
            (X b - X a) * (Y c - Y a) - (Y b - Y a) * (X c - X a) := by
          unfold det3; ring
        rw [hid]; exact hdet.le
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    have hF_swap12 : ∀ a b c : ℝ, F a b c = F b a c := fun a b c ↦ by dsimp [F]; unfold det3; ring
    have hF_swap23 : ∀ a b c : ℝ, F a b c = F a c b := fun a b c ↦ by dsimp [F]; unfold det3; ring
    intro θ₁ θ₂ θ₃
    have hF_all : F θ₁ θ₂ θ₃ ≤ 0 := by
      rcases le_total (t θ₁) (t θ₂) with h12 | h21
      · rcases le_total (t θ₂) (t θ₃) with h23 | h32
        · exact hF_ord θ₁ θ₂ θ₃ h12 h23
        · rcases le_total (t θ₁) (t θ₃) with h13 | h31
          · rw [hF_swap23]; exact hF_ord θ₁ θ₃ θ₂ h13 h32
          · rw [hF_swap23, hF_swap12]; exact hF_ord θ₃ θ₁ θ₂ h31 h12
      · rcases le_total (t θ₁) (t θ₃) with h13 | h31
        · rw [hF_swap12]; exact hF_ord θ₂ θ₁ θ₃ h21 h13
        · rcases le_total (t θ₂) (t θ₃) with h23 | h32
          · rw [hF_swap12, hF_swap23]; exact hF_ord θ₂ θ₃ θ₁ h23 h31
          · rw [hF_swap12, hF_swap23, hF_swap12]; exact hF_ord θ₃ θ₂ θ₁ h32 h21
    have hw_pos : 0 ≤ w θ₁ * w θ₂ * w θ₃ :=
      mul_nonneg (mul_pos (T_ext_pos 0 (hv_mem θ₁)) (T_ext_pos 0 (hv_mem θ₂))).le
        (T_ext_pos 0 (hv_mem θ₃)).le
    rw [mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos hw_pos hF_all
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := (half_pos Real.pi_pos).le
  have h_int_nonpos : (∫ x₁ in (0 : ℝ)..(Real.pi / 2), ∫ x₂ in (0 : ℝ)..(Real.pi / 2),
      ∫ x₃ in (0 : ℝ)..(Real.pi / 2),
        w x₁ * w x₂ * w x₃ * det3 1 (t x₁) (ψ x₁) 1 (t x₂) (ψ x₂) 1 (t x₃) (ψ x₃) *
          det3 1 (X x₁) (Y x₁) 1 (X x₂) (Y x₂) 1 (X x₃) (Y x₃)) ≤ 0 := by
    have h_pos_neg : 0 ≤ -(∫ x₁ in (0 : ℝ)..(Real.pi / 2), ∫ x₂ in (0 : ℝ)..(Real.pi / 2),
        ∫ x₃ in (0 : ℝ)..(Real.pi / 2),
          w x₁ * w x₂ * w x₃ * det3 1 (t x₁) (ψ x₁) 1 (t x₂) (ψ x₂) 1 (t x₃) (ψ x₃) *
            det3 1 (X x₁) (Y x₁) 1 (X x₂) (Y x₂) 1 (X x₃) (Y x₃)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hpi fun x₁ _ ↦ ?_
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hpi fun x₂ _ ↦ ?_
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hpi fun x₃ _ ↦ neg_nonneg.mpr (h_pt_nonpos x₁ x₂ x₃)
    linarith
  rw [← hsym] at h_int_nonpos
  change 6 * det3 _ _ _ _ _ _ _ _ _ ≤ 0 at h_int_nonpos
  linarith

private lemma sin_rpow_bound_aux {p θ : ℝ} (hp : 0 < p) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    Real.sin θ * Real.cos θ <
      (1 + 2 * p * Real.cos θ ^ 2) * ∫ x in (0 : ℝ)..θ, (Real.sin x / Real.sin θ) ^ (2 * p) := by
  have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have hcos_θ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨(by linarith [hθ.1, Real.pi_pos]), hθ.2⟩
  have h_sin_nn : ∀ x ∈ Icc (0 : ℝ) θ, 0 ≤ Real.sin x := fun x hx ↦
    Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans (hθ.2.le.trans (by linarith [Real.pi_pos])))
  have h_sin_pos_oo : ∀ x ∈ Ioo (0 : ℝ) θ, 0 < Real.sin x := fun x hx ↦
    Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (hθ.2.trans (by linarith [Real.pi_pos])))
  have h_cos_pos_cc : ∀ x ∈ Icc (0 : ℝ) θ, 0 < Real.cos x := fun x hx ↦
    Real.cos_pos_of_mem_Ioo ⟨(by linarith [hx.1, Real.pi_pos]), hx.2.trans_lt hθ.2⟩
  have h_int_div : (∫ x in (0 : ℝ)..θ, (Real.sin x / Real.sin θ) ^ (2 * p)) =
      (∫ x in (0 : ℝ)..θ, Real.sin x ^ (2 * p)) / Real.sin θ ^ (2 * p) := by
    have heq : (∫ x in (0 : ℝ)..θ, (Real.sin x / Real.sin θ) ^ (2 * p)) =
        ∫ x in (0 : ℝ)..θ, Real.sin x ^ (2 * p) * (Real.sin θ ^ (2 * p))⁻¹ := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hθ.1.le] at hx
      rw [Real.div_rpow (h_sin_nn x hx) hsin_θ.le, div_eq_mul_inv]
    rw [heq, intervalIntegral.integral_mul_const, div_eq_mul_inv]
  rw [h_int_div, mul_div_assoc', lt_div_iff₀ (Real.rpow_pos_of_pos hsin_θ _)]
  have h_rpow_split : Real.sin θ * Real.cos θ * Real.sin θ ^ (2 * p) =
      Real.sin θ ^ (2 * p + 1) * Real.cos θ := by
    rw [Real.rpow_add hsin_θ, Real.rpow_one]; ring
  rw [h_rpow_split]
  have hF_cont : ContinuousOn (fun x : ℝ ↦ Real.sin x ^ (2 * p + 1) * Real.cos x) (Icc 0 θ) :=
    ((Real.continuous_sin.rpow_const (fun _ ↦ Or.inr (by linarith))).mul Real.continuous_cos).continuousOn
  have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) θ,
      HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (2 * p + 1) * Real.cos t)
        ((2 * p + 1) * Real.sin x ^ (2 * p) - (2 * p + 2) * (Real.sin x ^ (2 * p) * Real.sin x ^ 2)) x := by
    intro x hx
    have hsx := h_sin_pos_oo x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (2 * p + 1))
        ((2 * p + 1) * Real.sin x ^ (2 * p) * Real.cos x) x :=
      ((Real.hasDerivAt_sin x).rpow_const (p := 2 * p + 1) (Or.inl hsx.ne')).congr_deriv
        (by simp [add_sub_cancel_right]; ring)
    have hprod := h1.mul (Real.hasDerivAt_cos x)
    refine hprod.congr_deriv ?_
    have hcs : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.cos_sq_add_sin_sq x]
    have hsq : Real.sin x ^ (2 * p + 1) * Real.sin x = Real.sin x ^ (2 * p) * Real.sin x ^ 2 := by
      rw [Real.rpow_add hsx, Real.rpow_one]; ring
    calc
      (2 * p + 1) * Real.sin x ^ (2 * p) * Real.cos x * Real.cos x +
          Real.sin x ^ (2 * p + 1) * (-Real.sin x)
        = (2 * p + 1) * Real.sin x ^ (2 * p) * Real.cos x ^ 2 - Real.sin x ^ (2 * p + 1) * Real.sin x := by ring
      _ = (2 * p + 1) * Real.sin x ^ (2 * p) * (1 - Real.sin x ^ 2) - Real.sin x ^ (2 * p) * Real.sin x ^ 2 := by
          rw [hcs, hsq]
      _ = (2 * p + 1) * Real.sin x ^ (2 * p) - (2 * p + 2) * (Real.sin x ^ (2 * p) * Real.sin x ^ 2) := by ring
  have h2p_cont : Continuous (fun x : ℝ ↦ Real.sin x ^ (2 * p)) :=
    Real.continuous_sin.rpow_const (fun _ ↦ Or.inr (by linarith))
  have h2p_int : IntervalIntegrable (fun x : ℝ ↦ Real.sin x ^ (2 * p)) volume 0 θ :=
    h2p_cont.intervalIntegrable 0 θ
  have h2p2_int : IntervalIntegrable (fun x : ℝ ↦ Real.sin x ^ (2 * p) * Real.sin x ^ 2) volume 0 θ :=
    (h2p_cont.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 θ
  have hF'_int : IntervalIntegrable
      (fun x : ℝ ↦ (2 * p + 1) * Real.sin x ^ (2 * p) - (2 * p + 2) * (Real.sin x ^ (2 * p) * Real.sin x ^ 2))
      volume 0 θ :=
    (h2p_int.const_mul _).sub (h2p2_int.const_mul _)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1.le hF_cont hF_deriv hF'_int
  have hF0 : Real.sin 0 ^ (2 * p + 1) * Real.cos 0 = 0 := by
    simp [Real.zero_rpow (by linarith : (2 * p + 1) ≠ 0)]
  rw [hF0, sub_zero, intervalIntegral.integral_sub (h2p_int.const_mul _) (h2p2_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hFTC
  let S : ℝ → ℝ := fun x ↦ (p + 1) * Real.sin x ^ 2 - p * Real.sin θ ^ 2
  have h_diff_eq : (1 + 2 * p * Real.cos θ ^ 2) * (∫ x in (0 : ℝ)..θ, Real.sin x ^ (2 * p)) -
      Real.sin θ ^ (2 * p + 1) * Real.cos θ =
      2 * ∫ x in (0 : ℝ)..θ, S x * Real.sin x ^ (2 * p) := by
    rw [← hFTC]
    have hcs_θ : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
    have h_alg : (1 + 2 * p * Real.cos θ ^ 2) * (∫ x in (0 : ℝ)..θ, Real.sin x ^ (2 * p)) -
        ((2 * p + 1) * (∫ x in (0 : ℝ)..θ, Real.sin x ^ (2 * p)) -
          (2 * p + 2) * (∫ x in (0 : ℝ)..θ, Real.sin x ^ (2 * p) * Real.sin x ^ 2)) =
        2 * ((p + 1) * (∫ x in (0 : ℝ)..θ, Real.sin x ^ (2 * p) * Real.sin x ^ 2) -
          p * Real.sin θ ^ 2 * (∫ x in (0 : ℝ)..θ, Real.sin x ^ (2 * p))) := by
      rw [hcs_θ]; ring
    rw [h_alg]
    congr 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (h2p2_int.const_mul _) (h2p_int.const_mul _)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [S]; ring
  have hc0_arg : 0 < 1 - p / (p + 1) * Real.sin θ ^ 2 := by
    have h1 : p / (p + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h2 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    have h3 : p / (p + 1) * Real.sin θ ^ 2 ≤ p / (p + 1) :=
      mul_le_of_le_one_right (div_pos hp (by linarith)).le h2
    linarith
  let c₀ : ℝ := Real.sqrt (1 - p / (p + 1) * Real.sin θ ^ 2)
  have hc0_pos : 0 < c₀ := Real.sqrt_pos.mpr hc0_arg
  have hc0_sq : c₀ ^ 2 = 1 - p / (p + 1) * Real.sin θ ^ 2 := Real.sq_sqrt hc0_arg.le
  have h_pt_ineq : ∀ x ∈ Icc (0 : ℝ) θ,
      (Real.cos x / c₀) * (S x * Real.sin x ^ (2 * p)) ≤ S x * Real.sin x ^ (2 * p) := by
    intro x hx
    have hsin_x_nn : 0 ≤ Real.sin x ^ (2 * p) := Real.rpow_nonneg (h_sin_nn x hx) _
    have hcos_x_pos : 0 < Real.cos x := h_cos_pos_cc x hx
    have hdiff_S : S x - (Real.cos x / c₀) * S x =
        S x ^ 2 / (c₀ * (c₀ + Real.cos x) * (p + 1)) := by
      have hc0_cos : c₀ + Real.cos x ≠ 0 := (add_pos hc0_pos hcos_x_pos).ne'
      have hp1 : p + 1 ≠ 0 := by linarith
      have hcs_x : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.cos_sq_add_sin_sq x]
      have hdiff_sq : (c₀ - Real.cos x) * (c₀ + Real.cos x) = S x / (p + 1) := by
        calc
          (c₀ - Real.cos x) * (c₀ + Real.cos x) = c₀ ^ 2 - Real.cos x ^ 2 := by ring
          _ = (1 - p / (p + 1) * Real.sin θ ^ 2) - (1 - Real.sin x ^ 2) := by rw [hc0_sq, hcs_x]
          _ = ((p + 1) * Real.sin x ^ 2 - p * Real.sin θ ^ 2) / (p + 1) := by field_simp [hp1]; ring
          _ = S x / (p + 1) := rfl
      have h1 : S x - (Real.cos x / c₀) * S x = (c₀ - Real.cos x) * S x / c₀ := by
        field_simp [hc0_pos.ne']
      have h2 : (c₀ - Real.cos x) * S x * ((c₀ + Real.cos x) * (p + 1)) = S x ^ 2 := by
        calc
          (c₀ - Real.cos x) * S x * ((c₀ + Real.cos x) * (p + 1))
            = (c₀ - Real.cos x) * (c₀ + Real.cos x) * (p + 1) * S x := by ring
          _ = (S x / (p + 1)) * (p + 1) * S x := by rw [hdiff_sq]
          _ = S x ^ 2 := by field_simp [hp1]
      have h3 : (c₀ - Real.cos x) * S x = S x ^ 2 / ((c₀ + Real.cos x) * (p + 1)) := by
        rw [eq_div_iff (mul_ne_zero hc0_cos hp1)]; exact h2
      rw [h1, h3, div_div]
      ring_nf
    have hS_ge : (Real.cos x / c₀) * S x ≤ S x := by
      have hnn : 0 ≤ S x ^ 2 / (c₀ * (c₀ + Real.cos x) * (p + 1)) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_right hS_ge hsin_x_nn
    simpa [mul_assoc] using hmul
  let G : ℝ → ℝ := fun x ↦
    ((p + 1) / (2 * p + 3) * Real.sin x ^ 2 - p / (2 * p + 1) * Real.sin θ ^ 2) * Real.sin x ^ (2 * p + 1)
  have hG_cont : ContinuousOn G (Icc 0 θ) :=
    (((continuous_const.mul (Real.continuous_sin.pow 2)).sub continuous_const).mul
      (Real.continuous_sin.rpow_const (fun _ ↦ Or.inr (by linarith)))).continuousOn
  have hG_deriv : ∀ x ∈ Ioo (0 : ℝ) θ,
      HasDerivAt G (S x * Real.sin x ^ (2 * p) * Real.cos x) x := by
    intro x hx
    have hsx := h_sin_pos_oo x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ (p + 1) / (2 * p + 3) * Real.sin t ^ 2 - p / (2 * p + 1) * Real.sin θ ^ 2)
        ((p + 1) / (2 * p + 3) * (2 * Real.sin x * Real.cos x)) x := by
      have hp2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin x * Real.cos x) x := by
        have hsq := (Real.hasDerivAt_sin x).mul (Real.hasDerivAt_sin x)
        exact (hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ sq (Real.sin t))).congr_deriv (by ring)
      exact (hp2.const_mul _).sub_const _
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (2 * p + 1))
        ((2 * p + 1) * Real.sin x ^ (2 * p) * Real.cos x) x :=
      ((Real.hasDerivAt_sin x).rpow_const (p := 2 * p + 1) (Or.inl hsx.ne')).congr_deriv
        (by simp [add_sub_cancel_right]; ring)
    refine (h1.mul h2).congr_deriv ?_
    have hr1 : Real.sin x * Real.sin x ^ (2 * p + 1) = Real.sin x ^ 2 * Real.sin x ^ (2 * p) := by
      rw [Real.rpow_add hsx, Real.rpow_one]; ring
    have hp23 : 2 * p + 3 ≠ 0 := by linarith
    have hp21 : 2 * p + 1 ≠ 0 := by linarith
    calc
      (p + 1) / (2 * p + 3) * (2 * Real.sin x * Real.cos x) * Real.sin x ^ (2 * p + 1) +
          ((p + 1) / (2 * p + 3) * Real.sin x ^ 2 - p / (2 * p + 1) * Real.sin θ ^ 2) *
            ((2 * p + 1) * Real.sin x ^ (2 * p) * Real.cos x)
        = (2 * (p + 1) / (2 * p + 3)) * (Real.sin x * Real.sin x ^ (2 * p + 1)) * Real.cos x +
            ((2 * p + 1) * (p + 1) / (2 * p + 3) * Real.sin x ^ 2 - p * Real.sin θ ^ 2) *
              Real.sin x ^ (2 * p) * Real.cos x := by
          field_simp [hp21, hp23]
      _ = ((2 * (p + 1) + (2 * p + 1) * (p + 1)) / (2 * p + 3) * Real.sin x ^ 2 - p * Real.sin θ ^ 2) *
            Real.sin x ^ (2 * p) * Real.cos x := by
          rw [hr1]; ring
      _ = S x * Real.sin x ^ (2 * p) * Real.cos x := by
          dsimp [S]; field_simp [hp23]; ring
  have hS_int : IntervalIntegrable (fun x ↦ S x * Real.sin x ^ (2 * p)) volume 0 θ :=
    (((continuous_const.mul (Real.continuous_sin.pow 2)).sub continuous_const).mul h2p_cont).intervalIntegrable 0 θ
  have hScos_int : IntervalIntegrable (fun x ↦ S x * Real.sin x ^ (2 * p) * Real.cos x) volume 0 θ :=
    hS_int.mul_continuousOn Real.continuous_cos.continuousOn
  have hFTC_G := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1.le hG_cont hG_deriv hScos_int
  have hG0 : G 0 = 0 := by simp [G, Real.zero_rpow (by linarith : (2 * p + 1) ≠ 0)]
  have hGθ : 0 < G θ := by
    dsimp [G]
    have hcoeff : (p + 1) / (2 * p + 3) * Real.sin θ ^ 2 - p / (2 * p + 1) * Real.sin θ ^ 2 =
        Real.sin θ ^ 2 / ((2 * p + 3) * (2 * p + 1)) := by
      have hp23 : 2 * p + 3 ≠ 0 := by linarith
      have hp21 : 2 * p + 1 ≠ 0 := by linarith
      field_simp [hp23, hp21]; ring
    rw [hcoeff]
    exact mul_pos (div_pos (sq_pos_of_pos hsin_θ) (by positivity)) (Real.rpow_pos_of_pos hsin_θ _)
  have h_lhs_pos : 0 < (∫ x in (0 : ℝ)..θ, (Real.cos x / c₀) * (S x * Real.sin x ^ (2 * p))) := by
    have heq : (∫ x in (0 : ℝ)..θ, (Real.cos x / c₀) * (S x * Real.sin x ^ (2 * p))) =
        (∫ x in (0 : ℝ)..θ, S x * Real.sin x ^ (2 * p) * Real.cos x) / c₀ := by
      have heq2 : (∫ x in (0 : ℝ)..θ, (Real.cos x / c₀) * (S x * Real.sin x ^ (2 * p))) =
          ∫ x in (0 : ℝ)..θ, (S x * Real.sin x ^ (2 * p) * Real.cos x) * c₀⁻¹ :=
        intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [heq2, intervalIntegral.integral_mul_const, div_eq_mul_inv]
    rw [heq, hFTC_G, hG0, sub_zero]
    exact div_pos hGθ hc0_pos
  have h_rhs_ge : (∫ x in (0 : ℝ)..θ, (Real.cos x / c₀) * (S x * Real.sin x ^ (2 * p))) ≤
      ∫ x in (0 : ℝ)..θ, S x * Real.sin x ^ (2 * p) := by
    have h_l_int : IntervalIntegrable (fun x ↦ (Real.cos x / c₀) * (S x * Real.sin x ^ (2 * p))) volume 0 θ :=
      ((Real.continuous_cos.div_const c₀).mul
        (((continuous_const.mul (Real.continuous_sin.pow 2)).sub continuous_const).mul h2p_cont)).intervalIntegrable 0 θ
    refine intervalIntegral.integral_mono_on hθ.1.le h_l_int hS_int ?_
    exact fun x hx ↦ h_pt_ineq x hx
  have h_int_pos : 0 < ∫ x in (0 : ℝ)..θ, S x * Real.sin x ^ (2 * p) := h_lhs_pos.trans_le h_rhs_ge
  linarith [h_diff_eq]

private lemma antitoneOn_mul_sin_rpow_neg {w w' ψw : ℝ → ℝ} {u p θ : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (hw_cont : ContinuousOn w (Ioc 0 θ))
    (hw_nn : ∀ y ∈ Ioo 0 θ, 0 ≤ w y)
    (hw_d : ∀ y ∈ Ioo 0 θ, HasDerivAt w (w' y * (u * (2 * Real.sin y * Real.cos y))) y)
    (hψ : ∀ y ∈ Ioo 0 θ, u * Real.sin y ^ 2 * w' y = w y * ψw y)
    (h_le : ∀ y ∈ Ioo 0 θ, ψw y ≤ p) :
    AntitoneOn (fun y ↦ w y * Real.sin y ^ (-2 * p)) (Ioc 0 θ) := by
  have hg_cont : ContinuousOn (fun y ↦ w y * Real.sin y ^ (-2 * p)) (Ioc 0 θ) := by
    refine ContinuousOn.mul hw_cont ?_
    intro y hy
    have hsy : Real.sin y ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hy.1 (hy.2.trans_lt (hθ.2.trans (by linarith [Real.pi_pos])))).ne'
    exact (Real.continuous_sin.continuousAt.rpow continuousAt_const (Or.inl hsy)).continuousWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 θ) hg_cont ?_ ?_
  · intro y hy
    rw [interior_Ioc] at hy
    have hsy : 0 < Real.sin y :=
      Real.sin_pos_of_pos_of_lt_pi hy.1 (hy.2.trans (hθ.2.trans (by linarith [Real.pi_pos])))
    have hrp_d : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (-2 * p))
        ((-2 * p) * Real.sin y ^ (-2 * p - 1) * Real.cos y) y :=
      ((Real.hasDerivAt_sin y).rpow_const (p := -2 * p) (Or.inl hsy.ne')).congr_deriv (by ring)
    have hg_d : HasDerivAt (fun t ↦ w t * Real.sin t ^ (-2 * p))
        (w' y * (u * (2 * Real.sin y * Real.cos y)) * Real.sin y ^ (-2 * p) +
          w y * ((-2 * p) * Real.sin y ^ (-2 * p - 1) * Real.cos y)) y :=
      (hw_d y hy).mul hrp_d
    exact hg_d.differentiableAt.differentiableWithinAt
  intro y hy
  rw [interior_Ioc] at hy
  have hsy : 0 < Real.sin y :=
    Real.sin_pos_of_pos_of_lt_pi hy.1 (hy.2.trans (hθ.2.trans (by linarith [Real.pi_pos])))
  have hcy : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo ⟨(by linarith [hy.1, Real.pi_pos]), hy.2.trans hθ.2⟩
  have hrp_d : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (-2 * p))
      ((-2 * p) * Real.sin y ^ (-2 * p - 1) * Real.cos y) y :=
    ((Real.hasDerivAt_sin y).rpow_const (p := -2 * p) (Or.inl hsy.ne')).congr_deriv (by ring)
  have hg_d : HasDerivAt (fun t ↦ w t * Real.sin t ^ (-2 * p))
      (w' y * (u * (2 * Real.sin y * Real.cos y)) * Real.sin y ^ (-2 * p) +
        w y * ((-2 * p) * Real.sin y ^ (-2 * p - 1) * Real.cos y)) y :=
    (hw_d y hy).mul hrp_d
  rw [hg_d.deriv]
  have hrp_split : Real.sin y ^ (-2 * p) = Real.sin y ^ (-2 * p - 1) * Real.sin y := by
    nth_rw 3 [← Real.rpow_one (Real.sin y)]
    rw [← Real.rpow_add hsy, show (-2 * p - 1) + 1 = -2 * p by ring]
  have h_deriv_eq : w' y * (u * (2 * Real.sin y * Real.cos y)) * Real.sin y ^ (-2 * p) +
        w y * ((-2 * p) * Real.sin y ^ (-2 * p - 1) * Real.cos y) =
      2 * Real.cos y * w y * Real.sin y ^ (-2 * p - 1) * (ψw y - p) := by
    rw [hrp_split]
    calc
      w' y * (u * (2 * Real.sin y * Real.cos y)) * (Real.sin y ^ (-2 * p - 1) * Real.sin y) +
          w y * ((-2 * p) * Real.sin y ^ (-2 * p - 1) * Real.cos y)
        = 2 * Real.cos y * Real.sin y ^ (-2 * p - 1) * (u * Real.sin y ^ 2 * w' y) -
          2 * Real.cos y * w y * Real.sin y ^ (-2 * p - 1) * p := by ring
      _ = 2 * Real.cos y * Real.sin y ^ (-2 * p - 1) * (w y * ψw y) -
          2 * Real.cos y * w y * Real.sin y ^ (-2 * p - 1) * p := by rw [hψ y hy]
      _ = 2 * Real.cos y * w y * Real.sin y ^ (-2 * p - 1) * (ψw y - p) := by ring
  rw [h_deriv_eq]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (by linarith [hcy]) (hw_nn y hy)) (Real.rpow_nonneg hsy.le _))
    (sub_nonpos.mpr (h_le y hy))

private lemma nonpos_pair_of_continuous {K : ℝ → ℝ → ℝ} {a b : ℝ} (_hab : a < b)
    (hK_cont : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hK_lt : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y → K x y ≤ 0)
    (hK_sym : ∀ x y : ℝ, K x y = K y x)
    (hK_diag : ∀ x : ℝ, K x x = 0) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, K x y ≤ 0 := by
  have h_cc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → K x y ≤ 0 := by
    intro x hx y hy hxy
    let s1 : ℕ → ℝ := fun n ↦ x + (y - x) / ((n : ℝ) + 3)
    let s2 : ℕ → ℝ := fun n ↦ y - (y - x) / ((n : ℝ) + 3)
    have hyx : 0 < y - x := sub_pos.mpr hxy
    have h_seq : ∀ n : ℕ, K (s1 n) (s2 n) ≤ 0 := fun n ↦ by
      have h3 : (2 : ℝ) < (n : ℝ) + 3 := by linarith
      have hd1 : 0 < (y - x) / ((n : ℝ) + 3) := div_pos hyx (by linarith)
      have hd2 : 2 * ((y - x) / ((n : ℝ) + 3)) < y - x := by
        have hmul : 2 * ((y - x) / ((n : ℝ) + 3)) = (y - x) * (2 / ((n : ℝ) + 3)) := by ring
        rw [hmul]; exact mul_lt_of_lt_one_right hyx ((div_lt_one (by linarith)).mpr h3)
      exact hK_lt (s1 n) ⟨by dsimp [s1]; linarith [hx.1], by dsimp [s1]; linarith [hy.2]⟩
        (s2 n) ⟨by dsimp [s2]; linarith [hx.1], by dsimp [s2]; linarith [hy.2]⟩
        (by dsimp [s1, s2]; linarith)
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (y - x) / ((n : ℝ) + 3)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    have hlim1 : Filter.Tendsto s1 Filter.atTop (𝓝 x) := by
      simpa [s1] using tendsto_const_nhds.add h0
    have hlim2 : Filter.Tendsto s2 Filter.atTop (𝓝 y) := by
      simpa [s2] using tendsto_const_nhds.sub h0
    have hlimK : Filter.Tendsto (fun n : ℕ ↦ K (s1 n) (s2 n)) Filter.atTop (𝓝 (K x y)) :=
      (hK_cont.tendsto (x, y)).comp (hlim1.prodMk_nhds hlim2)
    exact le_of_tendsto hlimK (Filter.Eventually.of_forall h_seq)
  intro x hx y hy
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact h_cc x hx y hy hlt
  · rw [hK_diag]
  · rw [hK_sym]; exact h_cc y hy x hx hgt

private lemma I2_curv_neg {lam u : ℝ} (hlam : lam ≠ -1 / 3) (hu : u ∈ Ioo 0 (h_bnd lam)) :
    let w := fun θ : ℝ ↦ T_ext lam 0 (u * Real.sin θ ^ 2)
    let a₀ := ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ
    let b₀ := ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * w θ
    let a₁ := ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * X_ext lam (u * Real.sin θ ^ 2)
    let b₁ := ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ ^ 2 * w θ) * X_ext lam (u * Real.sin θ ^ 2)
    let a₂ := ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * Y_ext lam (u * Real.sin θ ^ 2)
    let b₂ := ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ ^ 2 * w θ) * Y_ext lam (u * Real.sin θ ^ 2)
    let d₂₁ := ∫ θ in (0 : ℝ)..(Real.pi / 2), u * Real.sin θ ^ 2 * w θ * deriv (X_ext lam) (u * Real.sin θ ^ 2)
    let d₂₂ := ∫ θ in (0 : ℝ)..(Real.pi / 2), u * Real.sin θ ^ 2 * w θ * deriv (Y_ext lam) (u * Real.sin θ ^ 2)
    d₂₂ * (a₀ * b₁ - b₀ * a₁) - d₂₁ * (a₀ * b₂ - b₀ * a₂) < 0 := by
  intro w a₀ b₀ a₁ b₁ a₂ b₂ d₂₁ d₂₂
  have hv_mem : ∀ θ : ℝ, u * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam) := fun θ ↦
    ⟨mul_nonneg hu.1.le (sq_nonneg _),
      (mul_le_of_le_one_right hu.1.le (Real.sin_sq_le_one θ)).trans_lt hu.2⟩
  have hw_cont : Continuous w := by
    rw [continuous_iff_continuousAt]
    intro θ
    exact continuousAt_comp_u_mul_sin_sq (analyticAt_T_ext 0 (hv_mem θ)).continuousAt
  have hw_pos : ∀ θ : ℝ, 0 < w θ := fun θ ↦ T_ext_pos 0 (hv_mem θ)
  have hX'_cont : Continuous (fun θ : ℝ ↦ deriv (X_ext lam) (u * Real.sin θ ^ 2)) := by
    rw [continuous_iff_continuousAt]
    intro θ
    exact continuousAt_comp_u_mul_sin_sq (analyticAt_X_ext (hv_mem θ)).deriv.continuousAt
  have hY'_cont : Continuous (fun θ : ℝ ↦ deriv (Y_ext lam) (u * Real.sin θ ^ 2)) := by
    rw [continuous_iff_continuousAt]
    intro θ
    exact continuousAt_comp_u_mul_sin_sq (analyticAt_Y_ext (hv_mem θ)).deriv.continuousAt
  have hsw_cont : Continuous (fun θ : ℝ ↦ Real.sin θ ^ 2 * w θ) :=
    (Real.continuous_sin.pow 2).mul hw_cont
  have ha0_pos : 0 < a₀ := by
    refine intervalIntegral.integral_pos (half_pos Real.pi_pos) hw_cont.continuousOn
      (fun θ _ ↦ (hw_pos θ).le) ⟨0, ⟨le_rfl, (half_pos Real.pi_pos).le⟩, hw_pos 0⟩
  let τ : ℝ → ℝ := fun θ ↦ b₀ * (∫ x in (0 : ℝ)..θ, w x) - a₀ * (∫ x in (0 : ℝ)..θ, Real.sin x ^ 2 * w x)
  have hτ_0 : τ 0 = 0 := by simp [τ]
  have hτ_pi : τ (Real.pi / 2) = 0 := by dsimp [τ, a₀, b₀]; ring
  have hτ_deriv : ∀ θ : ℝ, HasDerivAt τ ((b₀ - a₀ * Real.sin θ ^ 2) * w θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, w x) (w θ) θ :=
      intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 θ)
        (hw_cont.stronglyMeasurableAtFilter _ _) hw_cont.continuousAt
    have h2 : HasDerivAt (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, Real.sin x ^ 2 * w x) (Real.sin θ ^ 2 * w θ) θ :=
      intervalIntegral.integral_hasDerivAt_right (hsw_cont.intervalIntegrable 0 θ)
        (hsw_cont.stronglyMeasurableAtFilter _ _) hsw_cont.continuousAt
    exact ((h1.const_mul b₀).sub (h2.const_mul a₀)).congr_deriv (by ring)
  have hτ_int_eq : ∀ θ : ℝ, τ θ = ∫ x in (0 : ℝ)..θ, (b₀ - a₀ * Real.sin x ^ 2) * w x := by
    intro θ
    have hcon : (∫ x in (0 : ℝ)..θ, (b₀ - a₀ * Real.sin x ^ 2) * w x) =
        b₀ * (∫ x in (0 : ℝ)..θ, w x) - a₀ * (∫ x in (0 : ℝ)..θ, Real.sin x ^ 2 * w x) := by
      have i1 : IntervalIntegrable (fun x ↦ b₀ * w x) volume 0 θ := (hw_cont.intervalIntegrable 0 θ).const_mul _
      have i2 : IntervalIntegrable (fun x ↦ a₀ * (Real.sin x ^ 2 * w x)) volume 0 θ :=
        (hsw_cont.intervalIntegrable 0 θ).const_mul _
      have heq : (∫ x in (0 : ℝ)..θ, (b₀ - a₀ * Real.sin x ^ 2) * w x) =
          ∫ x in (0 : ℝ)..θ, (b₀ * w x - a₀ * (Real.sin x ^ 2 * w x)) :=
        intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [heq, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    exact hcon.symm
  have hτ_pos : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), 0 < τ θ := by
    intro θ hθ
    have hintegr_cont : Continuous (fun x : ℝ ↦ (b₀ - a₀ * Real.sin x ^ 2) * w x) :=
      (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).mul hw_cont
    by_cases hsign : 0 ≤ b₀ - a₀ * Real.sin θ ^ 2
    · rw [hτ_int_eq θ]
      refine intervalIntegral.integral_pos hθ.1 hintegr_cont.continuousOn (fun x hx ↦ ?_) ⟨0, ⟨le_rfl, hθ.1.le⟩, ?_⟩
      · have hs_le : Real.sin x ^ 2 ≤ Real.sin θ ^ 2 := by
          have hs_mono : Real.sin x ≤ Real.sin θ :=
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, Real.pi_pos]) hθ.2.le hx.2
          exact sq_le_sq' (by linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (hx.2.trans (hθ.2.le.trans (by linarith [Real.pi_pos])))]) hs_mono
        have hpos_x : 0 ≤ b₀ - a₀ * Real.sin x ^ 2 := by nlinarith [ha0_pos]
        exact mul_nonneg hpos_x (hw_pos x).le
      · have hsin_0 : Real.sin 0 ^ 2 = 0 := by simp
        have hsin_θ : 0 < Real.sin θ ^ 2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos])))
        have h0_pos : 0 < b₀ - a₀ * Real.sin 0 ^ 2 := by rw [hsin_0]; nlinarith [ha0_pos, hsin_θ]
        exact mul_pos h0_pos (hw_pos 0)
    · rw [not_le] at hsign
      have h_i1 : IntervalIntegrable (fun x : ℝ ↦ (b₀ - a₀ * Real.sin x ^ 2) * w x) volume 0 θ :=
        hintegr_cont.intervalIntegrable 0 θ
      have h_i2 : IntervalIntegrable (fun x : ℝ ↦ (b₀ - a₀ * Real.sin x ^ 2) * w x) volume θ (Real.pi / 2) :=
        hintegr_cont.intervalIntegrable θ (Real.pi / 2)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals h_i1 h_i2
      rw [← hτ_int_eq θ, ← hτ_int_eq (Real.pi / 2), hτ_pi] at hsplit
      have h_tail_neg : (∫ x in θ..(Real.pi / 2), (b₀ - a₀ * Real.sin x ^ 2) * w x) < 0 := by
        have h_pos_neg : 0 < ∫ x in θ..(Real.pi / 2), -((b₀ - a₀ * Real.sin x ^ 2) * w x) := by
          refine intervalIntegral.integral_pos hθ.2 hintegr_cont.neg.continuousOn (fun x hx ↦ ?_)
            ⟨Real.pi / 2, ⟨hθ.2.le, le_rfl⟩, ?_⟩
          · have hs_le : Real.sin θ ^ 2 ≤ Real.sin x ^ 2 := by
              have hs_mono : Real.sin θ ≤ Real.sin x :=
                Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1, Real.pi_pos]) hx.2 hx.1.le
              exact sq_le_sq' (by linarith [Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (hθ.2.le.trans (by linarith [Real.pi_pos]))]) hs_mono
            have hneg_x : b₀ - a₀ * Real.sin x ^ 2 < 0 := by nlinarith [ha0_pos]
            exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hneg_x.le (hw_pos x).le)
          · have hsin_θ : Real.sin θ ^ 2 < Real.sin (Real.pi / 2) ^ 2 := by
              have hsin_lt : Real.sin θ < Real.sin (Real.pi / 2) :=
                Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ.1, Real.pi_pos]) le_rfl hθ.2
              have hsin_nn : 0 ≤ Real.sin θ :=
                Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (hθ.2.le.trans (by linarith [Real.pi_pos]))
              nlinarith [Real.sin_pi_div_two]
            have hneg_pi : b₀ - a₀ * Real.sin (Real.pi / 2) ^ 2 < 0 := by nlinarith [ha0_pos]
            exact neg_pos.mpr (mul_neg_of_neg_of_pos hneg_pi (hw_pos (Real.pi / 2)))
        rw [intervalIntegral.integral_neg] at h_pos_neg
        linarith
      linarith
  let A : ℝ → ℝ := fun θ ↦ 2 * u * Real.sin θ * Real.cos θ * τ θ
  let B : ℝ → ℝ := fun θ ↦ u * Real.sin θ ^ 2 * w θ
  have hIBP : ∀ F : ℝ → ℝ, (∀ v ∈ Ico 0 (h_bnd lam), AnalyticAt ℝ F v) →
      a₀ * (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ ^ 2 * w θ) * F (u * Real.sin θ ^ 2)) -
      b₀ * (∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * F (u * Real.sin θ ^ 2)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), A θ * deriv F (u * Real.sin θ ^ 2) := by
    intro F hF_ana
    have hF_comp : ∀ θ : ℝ, HasDerivAt (fun x : ℝ ↦ F (u * Real.sin x ^ 2))
        (deriv F (u * Real.sin θ ^ 2) * (u * (2 * Real.sin θ * Real.cos θ))) θ := fun θ ↦
      hasDerivAt_comp_u_mul_sin_sq (hF_ana _ (hv_mem θ)).differentiableAt.hasDerivAt
    have hF_cont : Continuous (fun θ : ℝ ↦ F (u * Real.sin θ ^ 2)) := by
      rw [continuous_iff_continuousAt]
      intro θ
      exact continuousAt_comp_u_mul_sin_sq (hF_ana _ (hv_mem θ)).continuousAt
    have hdF_cont : Continuous (fun θ : ℝ ↦ deriv F (u * Real.sin θ ^ 2)) := by
      rw [continuous_iff_continuousAt]
      intro θ
      exact continuousAt_comp_u_mul_sin_sq (hF_ana _ (hv_mem θ)).deriv.continuousAt
    have hτ_cont : Continuous τ := continuous_iff_continuousAt.mpr fun θ ↦ (hτ_deriv θ).continuousAt
    have hprod_deriv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x : ℝ ↦ τ x * F (u * Real.sin x ^ 2))
          ((b₀ - a₀ * Real.sin θ ^ 2) * w θ * F (u * Real.sin θ ^ 2) +
            A θ * deriv F (u * Real.sin θ ^ 2)) θ := fun θ _ ↦
      ((hτ_deriv θ).mul (hF_comp θ)).congr_deriv (by dsimp [A]; ring)
    have h1_int : IntervalIntegrable (fun θ ↦ (b₀ - a₀ * Real.sin θ ^ 2) * w θ * F (u * Real.sin θ ^ 2))
        volume 0 (Real.pi / 2) :=
      ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).mul hw_cont |>.mul hF_cont).intervalIntegrable 0 (Real.pi / 2)
    have h2_int : IntervalIntegrable (fun θ ↦ A θ * deriv F (u * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
      ((((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos).mul hτ_cont).mul hdF_cont).intervalIntegrable 0 (Real.pi / 2)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (h1_int.add h2_int)
    rw [hτ_pi, hτ_0, zero_mul, zero_mul, sub_zero, intervalIntegral.integral_add h1_int h2_int] at hFTC
    have h1_eq : (∫ θ in (0 : ℝ)..(Real.pi / 2), (b₀ - a₀ * Real.sin θ ^ 2) * w θ * F (u * Real.sin θ ^ 2)) =
        b₀ * (∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * F (u * Real.sin θ ^ 2)) -
        a₀ * (∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ ^ 2 * w θ) * F (u * Real.sin θ ^ 2)) := by
      have ia : IntervalIntegrable (fun θ ↦ b₀ * (w θ * F (u * Real.sin θ ^ 2))) volume 0 (Real.pi / 2) :=
        ((hw_cont.mul hF_cont).intervalIntegrable 0 (Real.pi / 2)).const_mul b₀
      have ib : IntervalIntegrable (fun θ ↦ a₀ * ((Real.sin θ ^ 2 * w θ) * F (u * Real.sin θ ^ 2))) volume 0 (Real.pi / 2) :=
        ((hsw_cont.mul hF_cont).intervalIntegrable 0 (Real.pi / 2)).const_mul a₀
      have hcon : (∫ θ in (0 : ℝ)..(Real.pi / 2), (b₀ - a₀ * Real.sin θ ^ 2) * w θ * F (u * Real.sin θ ^ 2)) =
          ∫ θ in (0 : ℝ)..(Real.pi / 2), (b₀ * (w θ * F (u * Real.sin θ ^ 2)) -
            a₀ * ((Real.sin θ ^ 2 * w θ) * F (u * Real.sin θ ^ 2))) :=
        intervalIntegral.integral_congr fun θ _ ↦ by ring
      rw [hcon, intervalIntegral.integral_sub ia ib, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    linarith
  have hIBP_X := hIBP (X_ext lam) (fun _ hv ↦ analyticAt_X_ext hv)
  have hIBP_Y := hIBP (Y_ext lam) (fun _ hv ↦ analyticAt_Y_ext hv)
  have hQ_anti : StrictAntiOn (fun θ : ℝ ↦ (Real.cos θ * τ θ) / (Real.sin θ * w θ)) (Ioo 0 (Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (Real.pi / 2)) ?_ ?_
    · intro θ hθ
      have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))).ne'
      have h_num : ContinuousAt (fun x ↦ Real.cos x * τ x) θ :=
        Real.continuous_cos.continuousAt.mul (continuous_iff_continuousAt.mpr fun x ↦ (hτ_deriv x).continuousAt).continuousAt
      have h_den : ContinuousAt (fun x ↦ Real.sin x * w x) θ :=
        Real.continuous_sin.continuousAt.mul hw_cont.continuousAt
      exact (h_num.div h_den (mul_ne_zero hs (hw_pos θ).ne')).continuousWithinAt
    · intro θ hθ
      rw [interior_Ioo] at hθ
      have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
      have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨(by linarith [hθ.1, Real.pi_pos]), hθ.2⟩
      have hw_θ : 0 < w θ := hw_pos θ
      have h_num_d : HasDerivAt (fun x ↦ Real.cos x * τ x)
          (-Real.sin θ * τ θ + Real.cos θ * ((b₀ - a₀ * Real.sin θ ^ 2) * w θ)) θ :=
        (Real.hasDerivAt_cos θ).mul (hτ_deriv θ)
      have hw_d : HasDerivAt w (deriv (T_ext lam 0) (u * Real.sin θ ^ 2) * (u * (2 * Real.sin θ * Real.cos θ))) θ :=
        hasDerivAt_comp_u_mul_sin_sq (hasDerivAt_T_ext 0 (hv_mem θ))
      have hψ_id : u * Real.sin θ ^ 2 * deriv (T_ext lam 0) (u * Real.sin θ ^ 2) =
          w θ * ψ_weight lam (u * Real.sin θ ^ 2) := by
        change u * Real.sin θ ^ 2 * deriv (T_ext lam 0) (u * Real.sin θ ^ 2) =
          T_ext lam 0 (u * Real.sin θ ^ 2) * ψ_weight lam (u * Real.sin θ ^ 2)
        unfold ψ_weight
        rw [mul_div_cancel₀ _ (T_ext_pos 0 (hv_mem θ)).ne']
      have h_den_d : HasDerivAt (fun x ↦ Real.sin x * w x)
          (Real.cos θ * w θ * (1 + 2 * ψ_weight lam (u * Real.sin θ ^ 2))) θ := by
        refine ((Real.hasDerivAt_sin θ).mul hw_d).congr_deriv ?_
        calc
          Real.cos θ * w θ + Real.sin θ * (deriv (T_ext lam 0) (u * Real.sin θ ^ 2) * (u * (2 * Real.sin θ * Real.cos θ)))
            = Real.cos θ * w θ + 2 * Real.cos θ * (u * Real.sin θ ^ 2 * deriv (T_ext lam 0) (u * Real.sin θ ^ 2)) := by ring
          _ = Real.cos θ * w θ + 2 * Real.cos θ * (w θ * ψ_weight lam (u * Real.sin θ ^ 2)) := by rw [hψ_id]
          _ = Real.cos θ * w θ * (1 + 2 * ψ_weight lam (u * Real.sin θ ^ 2)) := by ring
      have hquot : HasDerivAt (fun x ↦ (Real.cos x * τ x) / (Real.sin x * w x))
          (((-Real.sin θ * τ θ + Real.cos θ * ((b₀ - a₀ * Real.sin θ ^ 2) * w θ)) * (Real.sin θ * w θ) -
            (Real.cos θ * τ θ) * (Real.cos θ * w θ * (1 + 2 * ψ_weight lam (u * Real.sin θ ^ 2)))) /
              (Real.sin θ * w θ) ^ 2) θ :=
        h_num_d.div h_den_d (mul_pos hs_pos hw_θ).ne'
      rw [hquot.deriv]
      have hnum_eq : (-Real.sin θ * τ θ + Real.cos θ * ((b₀ - a₀ * Real.sin θ ^ 2) * w θ)) * (Real.sin θ * w θ) -
          (Real.cos θ * τ θ) * (Real.cos θ * w θ * (1 + 2 * ψ_weight lam (u * Real.sin θ ^ 2))) =
          w θ * (-(1 + 2 * Real.cos θ ^ 2 * ψ_weight lam (u * Real.sin θ ^ 2)) * τ θ +
            Real.sin θ * Real.cos θ * w θ * (b₀ - a₀ * Real.sin θ ^ 2)) := by
        have hcs := Real.cos_sq_add_sin_sq θ
        linear_combination (-τ θ * w θ) * hcs
      rw [hnum_eq]
      refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw_θ ?_) (sq_pos_of_ne_zero (mul_pos hs_pos hw_θ).ne')
      let p : ℝ := ψ_weight lam (u * Real.sin θ ^ 2)
      have hp_pos : 0 < p := ψ_weight_pos (lam := lam) ⟨mul_pos hu.1 (sq_pos_of_pos hs_pos), (hv_mem θ).2⟩
      have hτ_θ : 0 < τ θ := hτ_pos θ hθ
      by_cases hb_neg : b₀ - a₀ * Real.sin θ ^ 2 ≤ 0
      · have h1 : -(1 + 2 * Real.cos θ ^ 2 * p) * τ θ < 0 :=
          mul_neg_of_neg_of_pos (by linarith [mul_nonneg (sq_nonneg (Real.cos θ)) hp_pos.le]) hτ_θ
        have h2 : Real.sin θ * Real.cos θ * w θ * (b₀ - a₀ * Real.sin θ ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_pos (mul_pos hs_pos hc_pos) hw_θ).le hb_neg
        linarith
      · rw [not_le] at hb_neg
        have hτ_lb : (b₀ - a₀ * Real.sin θ ^ 2) * (∫ x in (0 : ℝ)..θ, w x) < τ θ := by
          rw [hτ_int_eq θ]
          have heq_l : (b₀ - a₀ * Real.sin θ ^ 2) * (∫ x in (0 : ℝ)..θ, w x) =
              ∫ x in (0 : ℝ)..θ, (b₀ - a₀ * Real.sin θ ^ 2) * w x := by
            rw [intervalIntegral.integral_const_mul]
          rw [heq_l, ← sub_pos]
          have i_l : IntervalIntegrable (fun x : ℝ ↦ (b₀ - a₀ * Real.sin θ ^ 2) * w x) volume 0 θ :=
            (hw_cont.intervalIntegrable 0 θ).const_mul (b₀ - a₀ * Real.sin θ ^ 2)
          have i_r : IntervalIntegrable (fun x ↦ (b₀ - a₀ * Real.sin x ^ 2) * w x) volume 0 θ :=
            ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).mul hw_cont).intervalIntegrable 0 θ
          rw [← intervalIntegral.integral_sub i_r i_l]
          have hsub_cont : Continuous (fun x : ℝ ↦ (b₀ - a₀ * Real.sin x ^ 2) * w x - (b₀ - a₀ * Real.sin θ ^ 2) * w x) :=
            ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).mul hw_cont).sub
              (hw_cont.const_mul _)
          refine intervalIntegral.integral_pos hθ.1 hsub_cont.continuousOn (fun x hx ↦ ?_) ⟨0, ⟨le_rfl, hθ.1.le⟩, ?_⟩
          · have hs_le : Real.sin x ^ 2 ≤ Real.sin θ ^ 2 := by
              have hs_mono : Real.sin x ≤ Real.sin θ :=
                Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, Real.pi_pos]) hθ.2.le hx.2
              exact sq_le_sq' (by linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (hx.2.trans (hθ.2.le.trans (by linarith [Real.pi_pos])))]) hs_mono
            have hdiff : 0 ≤ (b₀ - a₀ * Real.sin x ^ 2) - (b₀ - a₀ * Real.sin θ ^ 2) := by nlinarith [ha0_pos]
            nlinarith [hw_pos x]
          · simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
            have : (b₀ - (b₀ - a₀ * Real.sin θ ^ 2)) * w 0 = a₀ * Real.sin θ ^ 2 * w 0 := by ring
            have heq0 : b₀ * w 0 - (b₀ - a₀ * Real.sin θ ^ 2) * w 0 = a₀ * Real.sin θ ^ 2 * w 0 := by ring
            rw [heq0]
            exact mul_pos (mul_pos ha0_pos (sq_pos_of_pos hs_pos)) (hw_pos 0)
        have hw_ratio : ∀ x ∈ Icc (0 : ℝ) θ, w θ * (Real.sin x / Real.sin θ) ^ (2 * p) ≤ w x := by
          intro x hx
          rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
          · simp [Real.zero_rpow (by linarith : 2 * p ≠ 0), (hw_pos 0).le]
          · have hg_anti := antitoneOn_mul_sin_rpow_neg
              (w := w) (w' := fun y ↦ deriv (T_ext lam 0) (u * Real.sin y ^ 2))
              (ψw := fun y ↦ ψ_weight lam (u * Real.sin y ^ 2)) (u := u) (p := p) hθ
              hw_cont.continuousOn (fun y _ ↦ (hw_pos y).le)
              (fun y _ ↦ hasDerivAt_comp_u_mul_sin_sq (hasDerivAt_T_ext 0 (hv_mem y)))
              (fun y _ ↦ by
                change u * Real.sin y ^ 2 * deriv (T_ext lam 0) (u * Real.sin y ^ 2) =
                  T_ext lam 0 (u * Real.sin y ^ 2) * ψ_weight lam (u * Real.sin y ^ 2)
                unfold ψ_weight
                rw [mul_div_cancel₀ _ (T_ext_pos 0 (hv_mem y)).ne'])
              (fun y hy ↦ by
                refine (strictMonoOn_ψ_weight lam).monotoneOn (hv_mem y) (hv_mem θ) ?_
                have hsy := Real.sin_pos_of_pos_of_lt_pi hy.1 (hy.2.trans (hθ.2.trans (by linarith [Real.pi_pos])))
                have hs_le : Real.sin y ≤ Real.sin θ :=
                  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hy.1, Real.pi_pos]) hθ.2.le hy.2.le
                have hs_sq : Real.sin y ^ 2 ≤ Real.sin θ ^ 2 :=
                  sq_le_sq' (by linarith [hsy]) hs_le
                exact mul_le_mul_of_nonneg_left hs_sq hu.1.le)
            have hgle : w θ * Real.sin θ ^ (-2 * p) ≤ w x * Real.sin x ^ (-2 * p) :=
              hg_anti ⟨hx_pos, hx.2⟩ ⟨hθ.1, le_rfl⟩ hx.2
            have hsy_pos : 0 < Real.sin x :=
              Real.sin_pos_of_pos_of_lt_pi hx_pos (hx.2.trans_lt (hθ.2.trans (by linarith [Real.pi_pos])))
            have hmul := mul_le_mul_of_nonneg_right hgle (Real.rpow_pos_of_pos hsy_pos (2 * p)).le
            have hid1 : (w x * Real.sin x ^ (-2 * p)) * Real.sin x ^ (2 * p) = w x := by
              rw [mul_assoc, ← Real.rpow_add hsy_pos]; simp
            have hid2 : (w θ * Real.sin θ ^ (-2 * p)) * Real.sin x ^ (2 * p) =
                w θ * (Real.sin x / Real.sin θ) ^ (2 * p) := by
              rw [Real.div_rpow hsy_pos.le hs_pos.le, show (-2 : ℝ) * p = -(2 * p) by ring,
                Real.rpow_neg hs_pos.le]
              ring
            rw [hid1, hid2] at hmul
            exact hmul
        have h_int_lb : w θ * ∫ x in (0 : ℝ)..θ, (Real.sin x / Real.sin θ) ^ (2 * p) ≤
            ∫ x in (0 : ℝ)..θ, w x := by
          have hr_int : IntervalIntegrable (fun x ↦ w θ * (Real.sin x / Real.sin θ) ^ (2 * p)) volume 0 θ :=
            (continuous_const.mul ((Real.continuous_sin.div_const _).rpow_const
              (fun _ ↦ Or.inr (by linarith)))).intervalIntegrable 0 θ
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on hθ.1.le hr_int (hw_cont.intervalIntegrable 0 θ) hw_ratio
        have h_trig_bound := sin_rpow_bound_aux hp_pos hθ
        have h_comb1 : Real.sin θ * Real.cos θ * w θ <
            (1 + 2 * Real.cos θ ^ 2 * p) * ∫ x in (0 : ℝ)..θ, w x := by
          have hm1 : Real.sin θ * Real.cos θ * w θ <
              (1 + 2 * p * Real.cos θ ^ 2) * (w θ * ∫ x in (0 : ℝ)..θ, (Real.sin x / Real.sin θ) ^ (2 * p)) := by
            calc
              Real.sin θ * Real.cos θ * w θ
                < ((1 + 2 * p * Real.cos θ ^ 2) * ∫ x in (0 : ℝ)..θ, (Real.sin x / Real.sin θ) ^ (2 * p)) * w θ :=
                  mul_lt_mul_of_pos_right h_trig_bound hw_θ
              _ = (1 + 2 * p * Real.cos θ ^ 2) * (w θ * ∫ x in (0 : ℝ)..θ, (Real.sin x / Real.sin θ) ^ (2 * p)) := by ring
          have hm2 : (1 + 2 * p * Real.cos θ ^ 2) * (w θ * ∫ x in (0 : ℝ)..θ, (Real.sin x / Real.sin θ) ^ (2 * p)) ≤
              (1 + 2 * Real.cos θ ^ 2 * p) * ∫ x in (0 : ℝ)..θ, w x := by
            have hfac_pos : 0 ≤ 1 + 2 * p * Real.cos θ ^ 2 := by positivity
            have hm2' := mul_le_mul_of_nonneg_left h_int_lb hfac_pos
            have heq : 1 + 2 * p * Real.cos θ ^ 2 = 1 + 2 * Real.cos θ ^ 2 * p := by ring
            calc
              (1 + 2 * p * Real.cos θ ^ 2) * (w θ * ∫ x in (0 : ℝ)..θ, (Real.sin x / Real.sin θ) ^ (2 * p))
                ≤ (1 + 2 * p * Real.cos θ ^ 2) * ∫ x in (0 : ℝ)..θ, w x := hm2'
              _ = (1 + 2 * Real.cos θ ^ 2 * p) * ∫ x in (0 : ℝ)..θ, w x := by rw [heq]
          exact hm1.trans_le hm2
        have h_comb2 := mul_lt_mul_of_pos_right h_comb1 hb_neg
        have h_comb3 := mul_lt_mul_of_pos_left hτ_lb (by positivity : 0 < 1 + 2 * Real.cos θ ^ 2 * p)
        linarith only [h_comb2, h_comb3]
  have hAB_pos : ∀ θ₁ ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ θ₂ ∈ Ioo (0 : ℝ) (Real.pi / 2), θ₁ < θ₂ →
      0 < A θ₁ * B θ₂ - A θ₂ * B θ₁ := by
    intro θ₁ h₁ θ₂ h₂ hlt
    have hs₁ : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi h₁.1 (h₁.2.trans (by linarith [Real.pi_pos]))
    have hs₂ : 0 < Real.sin θ₂ := Real.sin_pos_of_pos_of_lt_pi h₂.1 (h₂.2.trans (by linarith [Real.pi_pos]))
    have hq : (Real.cos θ₂ * τ θ₂) / (Real.sin θ₂ * w θ₂) <
        (Real.cos θ₁ * τ θ₁) / (Real.sin θ₁ * w θ₁) := hQ_anti h₁ h₂ hlt
    have hden : 0 < 2 * u ^ 2 * (Real.sin θ₁ * w θ₁) * (Real.sin θ₂ * w θ₂) * (Real.sin θ₁ * Real.sin θ₂) :=
      mul_pos (mul_pos (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hu.1)) (mul_pos hs₁ (hw_pos θ₁)))
        (mul_pos hs₂ (hw_pos θ₂))) (mul_pos hs₁ hs₂)
    have hdiff : 0 < (Real.cos θ₁ * τ θ₁) / (Real.sin θ₁ * w θ₁) - (Real.cos θ₂ * τ θ₂) / (Real.sin θ₂ * w θ₂) :=
      sub_pos.mpr hq
    have hmul := mul_pos hdiff hden
    have hid : ((Real.cos θ₁ * τ θ₁) / (Real.sin θ₁ * w θ₁) - (Real.cos θ₂ * τ θ₂) / (Real.sin θ₂ * w θ₂)) *
        (2 * u ^ 2 * (Real.sin θ₁ * w θ₁) * (Real.sin θ₂ * w θ₂) * (Real.sin θ₁ * Real.sin θ₂)) =
        A θ₁ * B θ₂ - A θ₂ * B θ₁ := by
      dsimp [A, B]
      field_simp [hs₁.ne', hs₂.ne', (hw_pos θ₁).ne', (hw_pos θ₂).ne']
    linarith
  let M : ℝ → ℝ → ℝ := fun θ₁ θ₂ ↦
    (A θ₁ * B θ₂ - A θ₂ * B θ₁) *
      (deriv (X_ext lam) (u * Real.sin θ₁ ^ 2) * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2) -
       deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2) * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2))
  have hA_cont : Continuous A :=
    (((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos).mul
      (continuous_iff_continuousAt.mpr fun θ ↦ (hτ_deriv θ).continuousAt))
  have hB_cont : Continuous B :=
    (continuous_const.mul (Real.continuous_sin.pow 2)).mul hw_cont
  have iAX : IntervalIntegrable (fun θ ↦ A θ * deriv (X_ext lam) (u * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
    (hA_cont.mul hX'_cont).intervalIntegrable 0 (Real.pi / 2)
  have iAY : IntervalIntegrable (fun θ ↦ A θ * deriv (Y_ext lam) (u * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
    (hA_cont.mul hY'_cont).intervalIntegrable 0 (Real.pi / 2)
  have iBX : IntervalIntegrable (fun θ ↦ B θ * deriv (X_ext lam) (u * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
    (hB_cont.mul hX'_cont).intervalIntegrable 0 (Real.pi / 2)
  have iBY : IntervalIntegrable (fun θ ↦ B θ * deriv (Y_ext lam) (u * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
    (hB_cont.mul hY'_cont).intervalIntegrable 0 (Real.pi / 2)
  have hI2_eq : 2 * (d₂₂ * (a₀ * b₁ - b₀ * a₁) - d₂₁ * (a₀ * b₂ - b₀ * a₂)) =
      ∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), M θ₁ θ₂ := by
    have ha_X : a₀ * b₁ - b₀ * a₁ = ∫ θ in (0 : ℝ)..(Real.pi / 2), A θ * deriv (X_ext lam) (u * Real.sin θ ^ 2) :=
      hIBP_X
    have ha_Y : a₀ * b₂ - b₀ * a₂ = ∫ θ in (0 : ℝ)..(Real.pi / 2), A θ * deriv (Y_ext lam) (u * Real.sin θ ^ 2) :=
      hIBP_Y
    have h_inner : ∀ θ₁ : ℝ, (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), M θ₁ θ₂) =
        (A θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2)) *
            (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), B θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2)) -
          (A θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2)) *
            (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), B θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2)) -
          (B θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2)) *
            (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), A θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2)) +
          (B θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2)) *
            (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), A θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2)) := by
      intro θ₁
      have hcon : (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), M θ₁ θ₂) = ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
          ((A θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2)) * (B θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2)) -
          (A θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2)) * (B θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2)) -
          (B θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2)) * (A θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2)) +
          (B θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2)) * (A θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2))) := by
        refine intervalIntegral.integral_congr fun θ₂ _ ↦ ?_; dsimp [M]; ring
      rw [hcon]
      have t1 := iBY.const_mul (A θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2))
      have t2 := iBX.const_mul (A θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2))
      have t3 := iAY.const_mul (B θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2))
      have t4 := iAX.const_mul (B θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2))
      rw [intervalIntegral.integral_add ((t1.sub t2).sub t3) t4,
        intervalIntegral.integral_sub (t1.sub t2) t3,
        intervalIntegral.integral_sub t1 t2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_congr fun θ₁ _ ↦ h_inner θ₁]
    have r1 := iAX.mul_const (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), B θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2))
    have r2 := iAY.mul_const (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), B θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2))
    have r3 := iBX.mul_const (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), A θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2))
    have r4 := iBY.mul_const (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), A θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2))
    have hcon0 : (∫ θ₁ in (0 : ℝ)..(Real.pi / 2),
          (A θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2)) *
              (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), B θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2)) -
            (A θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2)) *
              (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), B θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2)) -
            (B θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2)) *
              (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), A θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2)) +
            (B θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2)) *
              (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), A θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2))) =
        ∫ θ₁ in (0 : ℝ)..(Real.pi / 2),
          ((A θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2)) *
              (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), B θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2)) -
            (A θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2)) *
              (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), B θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2)) -
            (B θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2)) *
              (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), A θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2))) +
            (B θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2)) *
              (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), A θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2)) := rfl
    rw [hcon0, intervalIntegral.integral_add ((r1.sub r2).sub r3) r4,
      intervalIntegral.integral_sub (r1.sub r2) r3,
      intervalIntegral.integral_sub r1 r2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    have hd21_eq : d₂₁ = ∫ θ in (0 : ℝ)..(Real.pi / 2), B θ * deriv (X_ext lam) (u * Real.sin θ ^ 2) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_; dsimp [B]
    have hd22_eq : d₂₂ = ∫ θ in (0 : ℝ)..(Real.pi / 2), B θ * deriv (Y_ext lam) (u * Real.sin θ ^ 2) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_; dsimp [B]
    rw [ha_X, ha_Y, hd21_eq, hd22_eq]
    ring
  have hM_nonpos : ∀ θ₁ ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ θ₂ ∈ Icc (0 : ℝ) (Real.pi / 2), M θ₁ θ₂ ≤ 0 := by
    have hM_lt : ∀ a ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ b ∈ Ioo (0 : ℝ) (Real.pi / 2), a < b → M a b < 0 := by
      intro a ha b hb hab
      have hAB := hAB_pos a ha b hb hab
      have hXY : deriv (X_ext lam) (u * Real.sin a ^ 2) * deriv (Y_ext lam) (u * Real.sin b ^ 2) -
          deriv (Y_ext lam) (u * Real.sin a ^ 2) * deriv (X_ext lam) (u * Real.sin b ^ 2) < 0 := by
        have hsa : Real.sin a < Real.sin b :=
          Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1, Real.pi_pos]) hb.2.le hab
        have hsa_sq : Real.sin a ^ 2 < Real.sin b ^ 2 := by
          have ha_pos := Real.sin_pos_of_pos_of_lt_pi ha.1 (ha.2.trans (by linarith [Real.pi_pos]))
          nlinarith
        exact deriv_X_ext_mul_deriv_Y_ext_sub_lt hlam (hv_mem a) (hv_mem b)
          (mul_lt_mul_of_pos_left hsa_sq hu.1)
      exact mul_neg_of_pos_of_neg hAB hXY
    have hM_sym : ∀ x y : ℝ, M x y = M y x := fun x y ↦ by dsimp [M]; ring
    have hM_cont : Continuous (fun p : ℝ × ℝ ↦ M p.1 p.2) := by
      have hA1 : Continuous (fun p : ℝ × ℝ ↦ A p.1) := hA_cont.comp continuous_fst
      have hA2 : Continuous (fun p : ℝ × ℝ ↦ A p.2) := hA_cont.comp continuous_snd
      have hB1 : Continuous (fun p : ℝ × ℝ ↦ B p.1) := hB_cont.comp continuous_fst
      have hB2 : Continuous (fun p : ℝ × ℝ ↦ B p.2) := hB_cont.comp continuous_snd
      have hX1 : Continuous (fun p : ℝ × ℝ ↦ deriv (X_ext lam) (u * Real.sin p.1 ^ 2)) := hX'_cont.comp continuous_fst
      have hX2 : Continuous (fun p : ℝ × ℝ ↦ deriv (X_ext lam) (u * Real.sin p.2 ^ 2)) := hX'_cont.comp continuous_snd
      have hY1 : Continuous (fun p : ℝ × ℝ ↦ deriv (Y_ext lam) (u * Real.sin p.1 ^ 2)) := hY'_cont.comp continuous_fst
      have hY2 : Continuous (fun p : ℝ × ℝ ↦ deriv (Y_ext lam) (u * Real.sin p.2 ^ 2)) := hY'_cont.comp continuous_snd
      exact ((hA1.mul hB2).sub (hA2.mul hB1)).mul ((hX1.mul hY2).sub (hY1.mul hX2))
    exact nonpos_pair_of_continuous (half_pos Real.pi_pos) hM_cont
      (fun a ha b hb hab ↦ (hM_lt a ha b hb hab).le) hM_sym (fun x ↦ by dsimp [M]; norm_num)
  let K_outer : ℝ → ℝ := fun θ₁ ↦
    (A θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2)) *
        (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), B θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2)) -
      (A θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2)) *
        (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), B θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2)) -
      (B θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2)) *
        (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), A θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2)) +
      (B θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2)) *
        (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), A θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2))
  have hK_cont : Continuous K_outer :=
    ((((hA_cont.mul hX'_cont).mul continuous_const).sub ((hA_cont.mul hY'_cont).mul continuous_const)).sub
      ((hB_cont.mul hX'_cont).mul continuous_const)).add ((hB_cont.mul hY'_cont).mul continuous_const)
  have hK_neg : ∀ θ₁ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 ≤ -K_outer θ₁ := fun θ₁ h₁ ↦ by
    have h1 : (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), M θ₁ θ₂) ≤ 0 := by
      have hpos : 0 ≤ -(∫ θ₂ in (0 : ℝ)..(Real.pi / 2), M θ₁ θ₂) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_nonneg (half_pos Real.pi_pos).le
          fun θ₂ h₂ ↦ neg_nonneg.mpr (hM_nonpos θ₁ h₁ θ₂ h₂)
      linarith
    have heq : K_outer θ₁ = ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), M θ₁ θ₂ := by
      have h_in : (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), M θ₁ θ₂) = K_outer θ₁ := by
        have hcon : (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), M θ₁ θ₂) = ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
            ((A θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2)) * (B θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2)) -
            (A θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2)) * (B θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2)) -
            (B θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2)) * (A θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2)) +
            (B θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2)) * (A θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2))) := by
          refine intervalIntegral.integral_congr fun θ₂ _ ↦ ?_; dsimp [M]; ring
        rw [hcon]
        have t1 := iBY.const_mul (A θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2))
        have t2 := iBX.const_mul (A θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2))
        have t3 := iAY.const_mul (B θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2))
        have t4 := iAX.const_mul (B θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2))
        rw [intervalIntegral.integral_add ((t1.sub t2).sub t3) t4,
          intervalIntegral.integral_sub (t1.sub t2) t3,
          intervalIntegral.integral_sub t1 t2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      exact h_in.symm
    rw [heq]; linarith
  have hpi6 : Real.pi / 6 ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hpi3 : Real.pi / 3 ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hpi6_oo : Real.pi / 6 ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hpi3_oo : Real.pi / 3 ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hK_pi6_pos : 0 < -K_outer (Real.pi / 6) := by
    have hM_pi6 : Continuous (fun θ₂ ↦ -M (Real.pi / 6) θ₂) :=
      (((continuous_const.mul hB_cont).sub (hA_cont.mul continuous_const)).mul
        ((continuous_const.mul hY'_cont).sub (continuous_const.mul hX'_cont))).neg
    have h_pos_in : 0 < ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), -M (Real.pi / 6) θ₂ := by
      refine intervalIntegral.integral_pos (half_pos Real.pi_pos) hM_pi6.continuousOn
        (fun θ₂ h₂ ↦ neg_nonneg.mpr (hM_nonpos _ hpi6 θ₂ ⟨h₂.1.le, h₂.2⟩)) ⟨Real.pi / 3, hpi3, ?_⟩
      have hAB := hAB_pos _ hpi6_oo _ hpi3_oo (by linarith [Real.pi_pos])
      have hs_lt : Real.sin (Real.pi / 6) ^ 2 < Real.sin (Real.pi / 3) ^ 2 := by
        rw [Real.sin_pi_div_six, Real.sin_pi_div_three]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hXY := deriv_X_ext_mul_deriv_Y_ext_sub_lt hlam (hv_mem _) (hv_mem _)
        (mul_lt_mul_of_pos_left hs_lt hu.1)
      exact neg_pos.mpr (mul_neg_of_pos_of_neg hAB hXY)
    have h_in_eq : -K_outer (Real.pi / 6) = ∫ θ₂ in (0 : ℝ)..(Real.pi / 2), -M (Real.pi / 6) θ₂ := by
      rw [intervalIntegral.integral_neg]
      have hcon : (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), M (Real.pi / 6) θ₂) = K_outer (Real.pi / 6) := by
        have hcon0 : (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), M (Real.pi / 6) θ₂) = ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
            ((A (Real.pi / 6) * deriv (X_ext lam) (u * Real.sin (Real.pi / 6) ^ 2)) * (B θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2)) -
            (A (Real.pi / 6) * deriv (Y_ext lam) (u * Real.sin (Real.pi / 6) ^ 2)) * (B θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2)) -
            (B (Real.pi / 6) * deriv (X_ext lam) (u * Real.sin (Real.pi / 6) ^ 2)) * (A θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2)) +
            (B (Real.pi / 6) * deriv (Y_ext lam) (u * Real.sin (Real.pi / 6) ^ 2)) * (A θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2))) := by
          refine intervalIntegral.integral_congr fun θ₂ _ ↦ ?_; dsimp [M]; ring
        rw [hcon0]
        have t1 := iBY.const_mul (A (Real.pi / 6) * deriv (X_ext lam) (u * Real.sin (Real.pi / 6) ^ 2))
        have t2 := iBX.const_mul (A (Real.pi / 6) * deriv (Y_ext lam) (u * Real.sin (Real.pi / 6) ^ 2))
        have t3 := iAY.const_mul (B (Real.pi / 6) * deriv (X_ext lam) (u * Real.sin (Real.pi / 6) ^ 2))
        have t4 := iAX.const_mul (B (Real.pi / 6) * deriv (Y_ext lam) (u * Real.sin (Real.pi / 6) ^ 2))
        rw [intervalIntegral.integral_add ((t1.sub t2).sub t3) t4,
          intervalIntegral.integral_sub (t1.sub t2) t3,
          intervalIntegral.integral_sub t1 t2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hcon]
    rw [h_in_eq]; exact h_pos_in
  have h_outer_pos : 0 < ∫ θ₁ in (0 : ℝ)..(Real.pi / 2), -K_outer θ₁ :=
    intervalIntegral.integral_pos (half_pos Real.pi_pos) hK_cont.neg.continuousOn
      (fun θ₁ h₁ ↦ hK_neg θ₁ ⟨h₁.1.le, h₁.2⟩) ⟨Real.pi / 6, hpi6, hK_pi6_pos⟩
  rw [intervalIntegral.integral_neg] at h_outer_pos
  have h_eq_fin : (∫ θ₁ in (0 : ℝ)..(Real.pi / 2), K_outer θ₁) =
      2 * (d₂₂ * (a₀ * b₁ - b₀ * a₁) - d₂₁ * (a₀ * b₂ - b₀ * a₂)) := by
    rw [hI2_eq]
    refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
    have hcon : (∫ θ₂ in (0 : ℝ)..(Real.pi / 2), M θ₁ θ₂) = ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
        ((A θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2)) * (B θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2)) -
        (A θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2)) * (B θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2)) -
        (B θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2)) * (A θ₂ * deriv (Y_ext lam) (u * Real.sin θ₂ ^ 2)) +
        (B θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2)) * (A θ₂ * deriv (X_ext lam) (u * Real.sin θ₂ ^ 2))) := by
      refine intervalIntegral.integral_congr fun θ₂ _ ↦ ?_; dsimp [M]; ring
    rw [hcon]
    have t1 := iBY.const_mul (A θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2))
    have t2 := iBX.const_mul (A θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2))
    have t3 := iAY.const_mul (B θ₁ * deriv (X_ext lam) (u * Real.sin θ₁ ^ 2))
    have t4 := iAX.const_mul (B θ₁ * deriv (Y_ext lam) (u * Real.sin θ₁ ^ 2))
    rw [intervalIntegral.integral_add ((t1.sub t2).sub t3) t4,
      intervalIntegral.integral_sub (t1.sub t2) t3,
      intervalIntegral.integral_sub t1 t2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith

/-- Strict curvature determinant inequality `ξ' η'' - η' ξ'' < 0` on `[0, h_bnd lam)` for `lam ≠ -1/3`. -/
lemma curvature_det_ξ_η_neg {lam u : ℝ} (hlam : lam ≠ -1 / 3) (hu : u ∈ Ico 0 (h_bnd lam)) :
    deriv (ξ_norm lam) u * iteratedDeriv 2 (η_norm lam) u -
      deriv (η_norm lam) u * iteratedDeriv 2 (ξ_norm lam) u < 0 := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · rw [curvature_det_ξ_η_zero]
    have hne : 1 + 3 * lam ≠ 0 := by intro h; apply hlam; linarith
    exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero hne)
  · have hu_oo : u ∈ Ioo 0 (h_bnd lam) := ⟨hu_pos, hu.2⟩
    have hJ_nhds : Ico 0 (h_bnd lam) ∈ 𝓝 u :=
      Filter.mem_of_superset (Ioo_mem_nhds hu_oo.1 hu_oo.2) Ioo_subset_Ico_self
    have hev_ξ : ξ_norm lam =ᶠ[𝓝 u] fun t ↦ J_norm lam 1 t / J_norm lam 0 t := by
      filter_upwards [Ioo_mem_nhds hu_oo.1 hu_oo.2] with t ht; exact ξ_norm_eq_div ht
    have hev_η : η_norm lam =ᶠ[𝓝 u] fun t ↦ J_norm lam (-1) t / J_norm lam 0 t := by
      filter_upwards [Ioo_mem_nhds hu_oo.1 hu_oo.2] with t ht; exact η_norm_eq_div ht
    rw [hev_ξ.deriv_eq, hev_η.deriv_eq,
      Filter.EventuallyEq.iteratedDeriv_eq 2 hev_ξ, Filter.EventuallyEq.iteratedDeriv_eq 2 hev_η]
    have hcd0 : ContDiffAt ℝ 2 (J_norm lam 0) u := ((contDiffOn_J_norm lam 0).contDiffAt hJ_nhds).of_le (by norm_num)
    have hcd1 : ContDiffAt ℝ 2 (J_norm lam 1) u := ((contDiffOn_J_norm lam 1).contDiffAt hJ_nhds).of_le (by norm_num)
    have hcd2 : ContDiffAt ℝ 2 (J_norm lam (-1)) u := ((contDiffOn_J_norm lam (-1)).contDiffAt hJ_nhds).of_le (by norm_num)
    rw [det_ratio_eq hcd0 hcd1 hcd2 (J_norm_pos 0 hu_oo).ne']
    refine div_neg_of_neg_of_pos ?_ (pow_pos (J_norm_pos 0 hu_oo) 3)
    have hv_mem : ∀ θ : ℝ, u * Real.sin θ ^ 2 ∈ Ico 0 (h_bnd lam) := fun θ ↦
      ⟨mul_nonneg hu_pos.le (sq_nonneg _),
        (mul_le_of_le_one_right hu_pos.le (Real.sin_sq_le_one θ)).trans_lt hu.2⟩
    let w : ℝ → ℝ := fun θ ↦ T_ext lam 0 (u * Real.sin θ ^ 2)
    let a₀ := ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ
    let b₀ := ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * w θ
    let a₁ := ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * X_ext lam (u * Real.sin θ ^ 2)
    let b₁ := ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ ^ 2 * w θ) * X_ext lam (u * Real.sin θ ^ 2)
    let a₂ := ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * Y_ext lam (u * Real.sin θ ^ 2)
    let b₂ := ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ ^ 2 * w θ) * Y_ext lam (u * Real.sin θ ^ 2)
    let d₁₀ := ∫ θ in (0 : ℝ)..(Real.pi / 2), ψ_weight lam (u * Real.sin θ ^ 2) * w θ
    let d₁₁ := ∫ θ in (0 : ℝ)..(Real.pi / 2), (ψ_weight lam (u * Real.sin θ ^ 2) * w θ) * X_ext lam (u * Real.sin θ ^ 2)
    let d₁₂ := ∫ θ in (0 : ℝ)..(Real.pi / 2), (ψ_weight lam (u * Real.sin θ ^ 2) * w θ) * Y_ext lam (u * Real.sin θ ^ 2)
    let d₂₁ := ∫ θ in (0 : ℝ)..(Real.pi / 2), u * Real.sin θ ^ 2 * w θ * deriv (X_ext lam) (u * Real.sin θ ^ 2)
    let d₂₂ := ∫ θ in (0 : ℝ)..(Real.pi / 2), u * Real.sin θ ^ 2 * w θ * deriv (Y_ext lam) (u * Real.sin θ ^ 2)
    have hw_cont : Continuous w := by
      rw [continuous_iff_continuousAt]
      intro θ; exact continuousAt_comp_u_mul_sin_sq (analyticAt_T_ext 0 (hv_mem θ)).continuousAt
    have hX_cont : Continuous (fun θ : ℝ ↦ X_ext lam (u * Real.sin θ ^ 2)) := by
      rw [continuous_iff_continuousAt]
      intro θ; exact continuousAt_comp_u_mul_sin_sq (analyticAt_X_ext (hv_mem θ)).continuousAt
    have hY_cont : Continuous (fun θ : ℝ ↦ Y_ext lam (u * Real.sin θ ^ 2)) := by
      rw [continuous_iff_continuousAt]
      intro θ; exact continuousAt_comp_u_mul_sin_sq (analyticAt_Y_ext (hv_mem θ)).continuousAt
    have hψ_cont : Continuous (fun θ : ℝ ↦ ψ_weight lam (u * Real.sin θ ^ 2)) := by
      rw [continuous_iff_continuousAt]
      intro θ
      have hψ_at : ContinuousAt (ψ_weight lam) (u * Real.sin θ ^ 2) := by
        unfold ψ_weight
        exact (continuousAt_id.mul (analyticAt_T_ext 0 (hv_mem θ)).deriv.continuousAt).div
          (analyticAt_T_ext 0 (hv_mem θ)).continuousAt (T_ext_pos 0 (hv_mem θ)).ne'
      exact continuousAt_comp_u_mul_sin_sq hψ_at
    have hX'_cont : Continuous (fun θ : ℝ ↦ deriv (X_ext lam) (u * Real.sin θ ^ 2)) := by
      rw [continuous_iff_continuousAt]
      intro θ; exact continuousAt_comp_u_mul_sin_sq (analyticAt_X_ext (hv_mem θ)).deriv.continuousAt
    have hY'_cont : Continuous (fun θ : ℝ ↦ deriv (Y_ext lam) (u * Real.sin θ ^ 2)) := by
      rw [continuous_iff_continuousAt]
      intro θ; exact continuousAt_comp_u_mul_sin_sq (analyticAt_Y_ext (hv_mem θ)).deriv.continuousAt
    have hT_eq1 : ∀ θ : ℝ, T_ext lam 1 (u * Real.sin θ ^ 2) = w θ * X_ext lam (u * Real.sin θ ^ 2) := fun θ ↦ by
      unfold X_ext; dsimp [w]; rw [mul_div_cancel₀ _ (T_ext_pos 0 (hv_mem θ)).ne']
    have hT_eq2 : ∀ θ : ℝ, T_ext lam (-1) (u * Real.sin θ ^ 2) = w θ * Y_ext lam (u * Real.sin θ ^ 2) := fun θ ↦ by
      unfold Y_ext; dsimp [w]; rw [mul_div_cancel₀ _ (T_ext_pos 0 (hv_mem θ)).ne']
    have hJ0 : J_norm lam 0 u = 2 * u * (a₀ - b₀) := by
      rw [J_norm_eq_trig 0 hu]
      have i1 : IntervalIntegrable w volume 0 (Real.pi / 2) :=
        hw_cont.intervalIntegrable 0 (Real.pi / 2)
      have i2 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ 2 * w θ) volume 0 (Real.pi / 2) :=
        ((Real.continuous_sin.pow 2).mul hw_cont).intervalIntegrable 0 (Real.pi / 2)
      rw [← intervalIntegral.integral_sub i1 i2]
      congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hcs := Real.cos_sq_add_sin_sq θ
      linear_combination w θ * hcs
    have hJ1 : J_norm lam 1 u = 2 * u * (a₁ - b₁) := by
      rw [J_norm_eq_trig 1 hu]
      have i1 : IntervalIntegrable (fun θ ↦ w θ * X_ext lam (u * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
        (hw_cont.mul hX_cont).intervalIntegrable 0 (Real.pi / 2)
      have i2 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ 2 * w θ * X_ext lam (u * Real.sin θ ^ 2))
          volume 0 (Real.pi / 2) :=
        (((Real.continuous_sin.pow 2).mul hw_cont).mul hX_cont).intervalIntegrable 0 (Real.pi / 2)
      rw [← intervalIntegral.integral_sub i1 i2]
      congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [hT_eq1 θ]
      have hcs := Real.cos_sq_add_sin_sq θ
      linear_combination (w θ * X_ext lam (u * Real.sin θ ^ 2)) * hcs
    have hJ2 : J_norm lam (-1) u = 2 * u * (a₂ - b₂) := by
      rw [J_norm_eq_trig (-1) hu]
      have i1 : IntervalIntegrable (fun θ ↦ w θ * Y_ext lam (u * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
        (hw_cont.mul hY_cont).intervalIntegrable 0 (Real.pi / 2)
      have i2 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ 2 * w θ * Y_ext lam (u * Real.sin θ ^ 2))
          volume 0 (Real.pi / 2) :=
        (((Real.continuous_sin.pow 2).mul hw_cont).mul hY_cont).intervalIntegrable 0 (Real.pi / 2)
      rw [← intervalIntegral.integral_sub i1 i2]
      congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [hT_eq2 θ]
      have hcs := Real.cos_sq_add_sin_sq θ
      linear_combination (w θ * Y_ext lam (u * Real.sin θ ^ 2)) * hcs
    have hdJ0 : deriv (J_norm lam 0) u = a₀ := deriv_J_norm_eq 0 hu_oo
    have hdJ1 : deriv (J_norm lam 1) u = a₁ := by
      rw [deriv_J_norm_eq 1 hu_oo]
      exact intervalIntegral.integral_congr fun θ _ ↦ hT_eq1 θ
    have hdJ2 : deriv (J_norm lam (-1)) u = a₂ := by
      rw [deriv_J_norm_eq (-1) hu_oo]
      exact intervalIntegral.integral_congr fun θ _ ↦ hT_eq2 θ
    have huJ0 : u * iteratedDeriv 2 (J_norm lam 0) u = d₁₀ := by
      rw [iteratedDeriv_two_J_norm_eq 0 hu_oo, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      unfold ψ_weight; dsimp [w]
      rw [div_mul_cancel₀ _ (T_ext_pos 0 (hv_mem θ)).ne']
      ring
    have h_deriv_T1 : ∀ v ∈ Ico 0 (h_bnd lam), deriv (T_ext lam 1) v =
        deriv (T_ext lam 0) v * X_ext lam v + T_ext lam 0 v * deriv (X_ext lam) v := fun v hv ↦ by
      have hdX : deriv (X_ext lam) v =
          (deriv (T_ext lam 1) v * T_ext lam 0 v - T_ext lam 1 v * deriv (T_ext lam 0) v) /
            T_ext lam 0 v ^ 2 := by
        unfold X_ext
        exact ((hasDerivAt_T_ext 1 hv).div (hasDerivAt_T_ext 0 hv) (T_ext_pos 0 hv).ne').deriv
      have h0 : T_ext lam 0 v ≠ 0 := (T_ext_pos 0 hv).ne'
      have hX_def : X_ext lam v = T_ext lam 1 v / T_ext lam 0 v := rfl
      rw [hdX, hX_def]
      field_simp [h0]
      ring
    have h_deriv_T2 : ∀ v ∈ Ico 0 (h_bnd lam), deriv (T_ext lam (-1)) v =
        deriv (T_ext lam 0) v * Y_ext lam v + T_ext lam 0 v * deriv (Y_ext lam) v := fun v hv ↦ by
      have hdY : deriv (Y_ext lam) v =
          (deriv (T_ext lam (-1)) v * T_ext lam 0 v - T_ext lam (-1) v * deriv (T_ext lam 0) v) /
            T_ext lam 0 v ^ 2 := by
        unfold Y_ext
        exact ((hasDerivAt_T_ext (-1) hv).div (hasDerivAt_T_ext 0 hv) (T_ext_pos 0 hv).ne').deriv
      have h0 : T_ext lam 0 v ≠ 0 := (T_ext_pos 0 hv).ne'
      have hY_def : Y_ext lam v = T_ext lam (-1) v / T_ext lam 0 v := rfl
      rw [hdY, hY_def]
      field_simp [h0]
      ring
    have huJ1 : u * iteratedDeriv 2 (J_norm lam 1) u = d₁₁ + d₂₁ := by
      rw [iteratedDeriv_two_J_norm_eq 1 hu_oo, ← intervalIntegral.integral_const_mul]
      have i1 : IntervalIntegrable (fun θ ↦ (ψ_weight lam (u * Real.sin θ ^ 2) * w θ) *
          X_ext lam (u * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
        ((hψ_cont.mul hw_cont).mul hX_cont).intervalIntegrable 0 (Real.pi / 2)
      have i2 : IntervalIntegrable (fun θ ↦ u * Real.sin θ ^ 2 * w θ *
          deriv (X_ext lam) (u * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
        (((continuous_const.mul (Real.continuous_sin.pow 2)).mul hw_cont).mul hX'_cont).intervalIntegrable 0 (Real.pi / 2)
      rw [← intervalIntegral.integral_add i1 i2]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hv := hv_mem θ
      rw [h_deriv_T1 _ hv]
      have hψ_id : u * Real.sin θ ^ 2 * deriv (T_ext lam 0) (u * Real.sin θ ^ 2) =
          w θ * ψ_weight lam (u * Real.sin θ ^ 2) := by
        change u * Real.sin θ ^ 2 * deriv (T_ext lam 0) (u * Real.sin θ ^ 2) =
          T_ext lam 0 (u * Real.sin θ ^ 2) * ψ_weight lam (u * Real.sin θ ^ 2)
        unfold ψ_weight; rw [mul_div_cancel₀ _ (T_ext_pos 0 hv).ne']
      calc
        u * (Real.sin θ ^ 2 * (deriv (T_ext lam 0) (u * Real.sin θ ^ 2) * X_ext lam (u * Real.sin θ ^ 2) +
            T_ext lam 0 (u * Real.sin θ ^ 2) * deriv (X_ext lam) (u * Real.sin θ ^ 2)))
          = (u * Real.sin θ ^ 2 * deriv (T_ext lam 0) (u * Real.sin θ ^ 2)) * X_ext lam (u * Real.sin θ ^ 2) +
            u * Real.sin θ ^ 2 * w θ * deriv (X_ext lam) (u * Real.sin θ ^ 2) := by dsimp [w]; ring
        _ = (ψ_weight lam (u * Real.sin θ ^ 2) * w θ) * X_ext lam (u * Real.sin θ ^ 2) +
            u * Real.sin θ ^ 2 * w θ * deriv (X_ext lam) (u * Real.sin θ ^ 2) := by rw [hψ_id]; ring
    have huJ2 : u * iteratedDeriv 2 (J_norm lam (-1)) u = d₁₂ + d₂₂ := by
      rw [iteratedDeriv_two_J_norm_eq (-1) hu_oo, ← intervalIntegral.integral_const_mul]
      have i1 : IntervalIntegrable (fun θ ↦ (ψ_weight lam (u * Real.sin θ ^ 2) * w θ) *
          Y_ext lam (u * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
        ((hψ_cont.mul hw_cont).mul hY_cont).intervalIntegrable 0 (Real.pi / 2)
      have i2 : IntervalIntegrable (fun θ ↦ u * Real.sin θ ^ 2 * w θ *
          deriv (Y_ext lam) (u * Real.sin θ ^ 2)) volume 0 (Real.pi / 2) :=
        (((continuous_const.mul (Real.continuous_sin.pow 2)).mul hw_cont).mul hY'_cont).intervalIntegrable 0 (Real.pi / 2)
      rw [← intervalIntegral.integral_add i1 i2]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hv := hv_mem θ
      rw [h_deriv_T2 _ hv]
      have hψ_id : u * Real.sin θ ^ 2 * deriv (T_ext lam 0) (u * Real.sin θ ^ 2) =
          w θ * ψ_weight lam (u * Real.sin θ ^ 2) := by
        change u * Real.sin θ ^ 2 * deriv (T_ext lam 0) (u * Real.sin θ ^ 2) =
          T_ext lam 0 (u * Real.sin θ ^ 2) * ψ_weight lam (u * Real.sin θ ^ 2)
        unfold ψ_weight; rw [mul_div_cancel₀ _ (T_ext_pos 0 hv).ne']
      calc
        u * (Real.sin θ ^ 2 * (deriv (T_ext lam 0) (u * Real.sin θ ^ 2) * Y_ext lam (u * Real.sin θ ^ 2) +
            T_ext lam 0 (u * Real.sin θ ^ 2) * deriv (Y_ext lam) (u * Real.sin θ ^ 2)))
          = (u * Real.sin θ ^ 2 * deriv (T_ext lam 0) (u * Real.sin θ ^ 2)) * Y_ext lam (u * Real.sin θ ^ 2) +
            u * Real.sin θ ^ 2 * w θ * deriv (Y_ext lam) (u * Real.sin θ ^ 2) := by dsimp [w]; ring
        _ = (ψ_weight lam (u * Real.sin θ ^ 2) * w θ) * Y_ext lam (u * Real.sin θ ^ 2) +
            u * Real.sin θ ^ 2 * w θ * deriv (Y_ext lam) (u * Real.sin θ ^ 2) := by rw [hψ_id]; ring
    have hI1 := I1_curv_nonpos hlam hu_oo
    have hI2 := I2_curv_neg hlam hu_oo
    have hdet_alg : u * (J_norm lam 0 u * (deriv (J_norm lam 1) u * iteratedDeriv 2 (J_norm lam (-1)) u -
          deriv (J_norm lam (-1)) u * iteratedDeriv 2 (J_norm lam 1) u) -
        deriv (J_norm lam 0) u * (J_norm lam 1 u * iteratedDeriv 2 (J_norm lam (-1)) u -
          J_norm lam (-1) u * iteratedDeriv 2 (J_norm lam 1) u) +
        iteratedDeriv 2 (J_norm lam 0) u * (J_norm lam 1 u * deriv (J_norm lam (-1)) u -
          J_norm lam (-1) u * deriv (J_norm lam 1) u)) =
        2 * u * (det3 a₀ a₁ a₂ b₀ b₁ b₂ d₁₀ d₁₁ d₁₂ + (d₂₂ * (a₀ * b₁ - b₀ * a₁) - d₂₁ * (a₀ * b₂ - b₀ * a₂))) := by
      have h0 : J_norm lam 0 u * (deriv (J_norm lam 1) u * (u * iteratedDeriv 2 (J_norm lam (-1)) u) -
          deriv (J_norm lam (-1)) u * (u * iteratedDeriv 2 (J_norm lam 1) u)) -
        deriv (J_norm lam 0) u * (J_norm lam 1 u * (u * iteratedDeriv 2 (J_norm lam (-1)) u) -
          J_norm lam (-1) u * (u * iteratedDeriv 2 (J_norm lam 1) u)) +
        (u * iteratedDeriv 2 (J_norm lam 0) u) * (J_norm lam 1 u * deriv (J_norm lam (-1)) u -
          J_norm lam (-1) u * deriv (J_norm lam 1) u) =
        2 * u * (det3 a₀ a₁ a₂ b₀ b₁ b₂ d₁₀ d₁₁ d₁₂ + (d₂₂ * (a₀ * b₁ - b₀ * a₁) - d₂₁ * (a₀ * b₂ - b₀ * a₂))) := by
        rw [hJ0, hJ1, hJ2, hdJ0, hdJ1, hdJ2, huJ0, huJ1, huJ2]
        unfold det3; ring
      linarith
    have hprod_neg : 2 * u * (det3 a₀ a₁ a₂ b₀ b₁ b₂ d₁₀ d₁₁ d₁₂ +
        (d₂₂ * (a₀ * b₁ - b₀ * a₁) - d₂₁ * (a₀ * b₂ - b₀ * a₂))) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    rw [← hdet_alg] at hprod_neg
    exact neg_of_mul_neg_right hprod_neg hu_pos.le

lemma strictAntiOn_ξ_norm {lam : ℝ} (hlam : -1 / 3 < lam) :
    StrictAntiOn (ξ_norm lam) (Ico 0 (h_bnd lam)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 (h_bnd lam))
    (contDiffOn_ξ_norm lam).continuousOn ?_
  intro u hu
  rw [interior_Ico] at hu
  exact deriv_ξ_norm_neg hlam ⟨hu.1.le, hu.2⟩

lemma strictMonoOn_ξ_norm {lam : ℝ} (hlam : lam < -1 / 3) :
    StrictMonoOn (ξ_norm lam) (Ico 0 (h_bnd lam)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 (h_bnd lam))
    (contDiffOn_ξ_norm lam).continuousOn ?_
  intro u hu
  rw [interior_Ico] at hu
  exact deriv_ξ_norm_pos hlam ⟨hu.1.le, hu.2⟩

lemma strictMonoOn_η_norm {lam : ℝ} (hlam : -1 / 3 < lam) :
    StrictMonoOn (η_norm lam) (Ico 0 (h_bnd lam)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 (h_bnd lam))
    (contDiffOn_η_norm lam).continuousOn ?_
  intro u hu
  rw [interior_Ico] at hu
  exact deriv_η_norm_pos hlam ⟨hu.1.le, hu.2⟩

/-- Monotonicity `eq:order` for normalized `ξ_norm`: if `0 ≤ u₁ < u₂ < h_bnd lam` and `-1/3 < lam`,
then `0 < ξ_norm lam u₂ < ξ_norm lam u₁`. -/
lemma ξ_norm_gt_of_lt {lam u₁ u₂ : ℝ} (hlam : -1 / 3 < lam)
    (hu₁ : u₁ ∈ Ico 0 (h_bnd lam)) (hu₂ : u₂ ∈ Ico 0 (h_bnd lam)) (hlt : u₁ < u₂) :
    0 < ξ_norm lam u₂ ∧ ξ_norm lam u₂ < ξ_norm lam u₁ :=
  ⟨ξ_norm_pos hu₂, strictAntiOn_ξ_norm hlam hu₁ hu₂ hlt⟩

/-- Monotonicity `eq:order` for normalized `η_norm`: if `0 ≤ u₁ < u₂ < h_bnd lam` and `-1/3 < lam`,
then `η_norm lam u₁ < η_norm lam u₂`. -/
lemma η_norm_lt_of_lt {lam u₁ u₂ : ℝ} (hlam : -1 / 3 < lam)
    (hu₁ : u₁ ∈ Ico 0 (h_bnd lam)) (hu₂ : u₂ ∈ Ico 0 (h_bnd lam)) (hlt : u₁ < u₂) :
    η_norm lam u₁ < η_norm lam u₂ :=
  strictMonoOn_η_norm hlam hu₁ hu₂ hlt

/-- **Proposition 3.1 (`prop:curvature`)**: smoothness, derivative signs, and strict convexity
`ξ' η'' - η' ξ'' < 0` for normalized moments on `[0, h_bnd lam)`. -/
theorem prop_curvature {lam : ℝ} (hlam : lam ≠ -1 / 3) :
    ContDiffOn ℝ ⊤ (ξ_norm lam) (Ico 0 (h_bnd lam)) ∧
    ContDiffOn ℝ ⊤ (η_norm lam) (Ico 0 (h_bnd lam)) ∧
    (∀ u ∈ Ico 0 (h_bnd lam),
      deriv (ξ_norm lam) u * iteratedDeriv 2 (η_norm lam) u -
        deriv (η_norm lam) u * iteratedDeriv 2 (ξ_norm lam) u < 0) ∧
    (∀ u ∈ Ico 0 (h_bnd lam), -1 / 3 < lam →
      deriv (ξ_norm lam) u < 0 ∧ 0 < deriv (η_norm lam) u ∧ 0 < ξ_norm lam u) ∧
    (∀ u ∈ Ico 0 (h_bnd lam), lam < -1 / 3 → 0 < deriv (ξ_norm lam) u) := by
  refine ⟨contDiffOn_ξ_norm lam, contDiffOn_η_norm lam, ?_, ?_, ?_⟩
  · intro u hu; exact curvature_det_ξ_η_neg hlam hu
  · intro u hu hgt; exact ⟨deriv_ξ_norm_neg hgt hu, deriv_η_norm_pos hgt hu, ξ_norm_pos hu⟩
  · intro u hu hlt; exact deriv_ξ_norm_pos hlt hu

lemma strictAntiOn_ξ_ratio {V : ℝ → ℝ} {p c_p lam : ℝ} (hp : 0 < p) (hc : 0 < c_p)
    (hV : ∀ x, V (p * x) - V p = c_p * U0 lam x) (hlam : -1 / 3 < lam) :
    StrictAntiOn (ξ_ratio V p) (Ico (V p) (V p + c_p * h_bnd lam)) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  rw [ξ_ratio_scaling hp hc hV hh₁, ξ_ratio_scaling hp hc hV hh₂]
  have hu₁ : (h₁ - V p) / c_p ∈ Ico 0 (h_bnd lam) :=
    ⟨div_nonneg (sub_nonneg.mpr hh₁.1) hc.le, (div_lt_iff₀ hc).mpr (by linarith [hh₁.2])⟩
  have hu₂ : (h₂ - V p) / c_p ∈ Ico 0 (h_bnd lam) :=
    ⟨div_nonneg (sub_nonneg.mpr hh₂.1) hc.le, (div_lt_iff₀ hc).mpr (by linarith [hh₂.2])⟩
  have hult : (h₁ - V p) / c_p < (h₂ - V p) / c_p := div_lt_div_of_pos_right (by linarith) hc
  exact mul_lt_mul_of_pos_left (strictAntiOn_ξ_norm hlam hu₁ hu₂ hult) hp

lemma strictMonoOn_η_ratio {V : ℝ → ℝ} {p c_p lam : ℝ} (hp : 0 < p) (hc : 0 < c_p)
    (hV : ∀ x, V (p * x) - V p = c_p * U0 lam x) (hlam : -1 / 3 < lam) :
    StrictMonoOn (η_ratio V p) (Ico (V p) (V p + c_p * h_bnd lam)) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  rw [η_ratio_scaling hp hc hV hh₁, η_ratio_scaling hp hc hV hh₂]
  have hu₁ : (h₁ - V p) / c_p ∈ Ico 0 (h_bnd lam) :=
    ⟨div_nonneg (sub_nonneg.mpr hh₁.1) hc.le, (div_lt_iff₀ hc).mpr (by linarith [hh₁.2])⟩
  have hu₂ : (h₂ - V p) / c_p ∈ Ico 0 (h_bnd lam) :=
    ⟨div_nonneg (sub_nonneg.mpr hh₂.1) hc.le, (div_lt_iff₀ hc).mpr (by linarith [hh₂.2])⟩
  have hult : (h₁ - V p) / c_p < (h₂ - V p) / c_p := div_lt_div_of_pos_right (by linarith) hc
  exact mul_lt_mul_of_pos_left (strictMonoOn_η_norm hlam hu₁ hu₂ hult) (one_div_pos.mpr hp)

lemma ξ_ratio_gt_of_lt {V : ℝ → ℝ} {p c_p lam h₁ h₂ : ℝ} (hp : 0 < p) (hc : 0 < c_p)
    (hV : ∀ x, V (p * x) - V p = c_p * U0 lam x) (hlam : -1 / 3 < lam)
    (hh₁ : h₁ ∈ Ico (V p) (V p + c_p * h_bnd lam))
    (hh₂ : h₂ ∈ Ico (V p) (V p + c_p * h_bnd lam)) (hlt : h₁ < h₂) :
    0 < ξ_ratio V p h₂ ∧ ξ_ratio V p h₂ < ξ_ratio V p h₁ := by
  have hpos : 0 < ξ_ratio V p h₂ := by
    rw [ξ_ratio_scaling hp hc hV hh₂]
    exact mul_pos hp (ξ_norm_pos ⟨div_nonneg (sub_nonneg.mpr hh₂.1) hc.le,
      (div_lt_iff₀ hc).mpr (by linarith [hh₂.2])⟩)
  exact ⟨hpos, strictAntiOn_ξ_ratio hp hc hV hlam hh₁ hh₂ hlt⟩

lemma η_ratio_lt_of_lt {V : ℝ → ℝ} {p c_p lam h₁ h₂ : ℝ} (hp : 0 < p) (hc : 0 < c_p)
    (hV : ∀ x, V (p * x) - V p = c_p * U0 lam x) (hlam : -1 / 3 < lam)
    (hh₁ : h₁ ∈ Ico (V p) (V p + c_p * h_bnd lam))
    (hh₂ : h₂ ∈ Ico (V p) (V p + c_p * h_bnd lam)) (hlt : h₁ < h₂) :
    η_ratio V p h₁ < η_ratio V p h₂ :=
  strictMonoOn_η_ratio hp hc hV hlam hh₁ hh₂ hlt

private lemma hasDerivAt_const_mul_comp_sub_div {f : ℝ → ℝ} {f' c a b h : ℝ} (hb : b ≠ 0)
    (hf : HasDerivAt f f' ((h - a) / b)) :
    HasDerivAt (fun t : ℝ ↦ c * f ((t - a) / b)) ((c / b) * f') h := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (t - a) / b) (1 / b) h := by
    simpa [one_div] using ((hasDerivAt_id h).sub_const a).div_const b
  exact (((hf.comp h hlin).const_mul c).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by field_simp [hb])

/-- Scaled version of Proposition 3.1 for `V` satisfying `V (p * x) - V p = c_p * U0 lam x`. -/
theorem prop_curvature_scaled {V : ℝ → ℝ} {p c_p lam : ℝ} (hp : 0 < p) (hc : 0 < c_p)
    (hV : ∀ x, V (p * x) - V p = c_p * U0 lam x) (hlam : -1 / 3 < lam) :
    ContDiffOn ℝ ⊤ (ξ_ratio V p) (Ico (V p) (V p + c_p * h_bnd lam)) ∧
    ContDiffOn ℝ ⊤ (η_ratio V p) (Ico (V p) (V p + c_p * h_bnd lam)) ∧
    (∀ h ∈ Ioo (V p) (V p + c_p * h_bnd lam),
      deriv (ξ_ratio V p) h < 0 ∧ 0 < deriv (η_ratio V p) h ∧
      deriv (ξ_ratio V p) h * iteratedDeriv 2 (η_ratio V p) h -
        deriv (η_ratio V p) h * iteratedDeriv 2 (ξ_ratio V p) h < 0) := by
  refine ⟨contDiffOn_ξ_ratio hp hc hV, contDiffOn_η_ratio hp hc hV, fun h hh ↦ ?_⟩
  let u : ℝ := (h - V p) / c_p
  have hu : u ∈ Ico 0 (h_bnd lam) :=
    ⟨div_nonneg (sub_nonneg.mpr hh.1.le) hc.le, (div_lt_iff₀ hc).mpr (by linarith [hh.2])⟩
  have hev_ξ : ξ_ratio V p =ᶠ[𝓝 h] fun t ↦ p * ξ_norm lam ((t - V p) / c_p) := by
    filter_upwards [Ioo_mem_nhds hh.1 hh.2] with t ht
    exact ξ_ratio_scaling hp hc hV ⟨ht.1.le, ht.2⟩
  have hev_η : η_ratio V p =ᶠ[𝓝 h] fun t ↦ (1 / p) * η_norm lam ((t - V p) / c_p) := by
    filter_upwards [Ioo_mem_nhds hh.1 hh.2] with t ht
    exact η_ratio_scaling hp hc hV ⟨ht.1.le, ht.2⟩
  have h_ana_ξ := analyticAt_ξ_norm (lam := lam) hu
  have h_ana_η := analyticAt_η_norm (lam := lam) hu
  have hd1_ξ : deriv (ξ_ratio V p) h = (p / c_p) * deriv (ξ_norm lam) u := by
    rw [hev_ξ.deriv_eq]
    exact (hasDerivAt_const_mul_comp_sub_div (c := p) hc.ne' h_ana_ξ.differentiableAt.hasDerivAt).deriv
  have hd1_η : deriv (η_ratio V p) h = ((1 / p) / c_p) * deriv (η_norm lam) u := by
    rw [hev_η.deriv_eq]
    exact (hasDerivAt_const_mul_comp_sub_div (c := 1 / p) hc.ne' h_ana_η.differentiableAt.hasDerivAt).deriv
  have hd2_ξ : iteratedDeriv 2 (ξ_ratio V p) h = (p / c_p ^ 2) * iteratedDeriv 2 (ξ_norm lam) u := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hev_d1 : deriv (ξ_ratio V p) =ᶠ[𝓝 h] fun t ↦ (p / c_p) * deriv (ξ_norm lam) ((t - V p) / c_p) := by
      filter_upwards [Ioo_mem_nhds hh.1 hh.2] with t ht
      have htu : (t - V p) / c_p ∈ Ico 0 (h_bnd lam) :=
        ⟨div_nonneg (sub_nonneg.mpr ht.1.le) hc.le, (div_lt_iff₀ hc).mpr (by linarith [ht.2])⟩
      have hevt : ξ_ratio V p =ᶠ[𝓝 t] fun s ↦ p * ξ_norm lam ((s - V p) / c_p) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact ξ_ratio_scaling hp hc hV ⟨hs.1.le, hs.2⟩
      rw [hevt.deriv_eq]
      exact (hasDerivAt_const_mul_comp_sub_div (c := p) hc.ne'
        (analyticAt_ξ_norm htu).differentiableAt.hasDerivAt).deriv
    rw [hev_d1.deriv_eq]
    have h2 := (hasDerivAt_const_mul_comp_sub_div (c := p / c_p) hc.ne'
      h_ana_ξ.deriv.differentiableAt.hasDerivAt).deriv
    rw [h2, show deriv (deriv (ξ_norm lam)) u = iteratedDeriv 2 (ξ_norm lam) u from by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
    ring
  have hd2_η : iteratedDeriv 2 (η_ratio V p) h = (((1 / p) / c_p) / c_p) * iteratedDeriv 2 (η_norm lam) u := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hev_d1 : deriv (η_ratio V p) =ᶠ[𝓝 h] fun t ↦ ((1 / p) / c_p) * deriv (η_norm lam) ((t - V p) / c_p) := by
      filter_upwards [Ioo_mem_nhds hh.1 hh.2] with t ht
      have htu : (t - V p) / c_p ∈ Ico 0 (h_bnd lam) :=
        ⟨div_nonneg (sub_nonneg.mpr ht.1.le) hc.le, (div_lt_iff₀ hc).mpr (by linarith [ht.2])⟩
      have hevt : η_ratio V p =ᶠ[𝓝 t] fun s ↦ (1 / p) * η_norm lam ((s - V p) / c_p) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact η_ratio_scaling hp hc hV ⟨hs.1.le, hs.2⟩
      rw [hevt.deriv_eq]
      exact (hasDerivAt_const_mul_comp_sub_div (c := 1 / p) hc.ne'
        (analyticAt_η_norm htu).differentiableAt.hasDerivAt).deriv
    rw [hev_d1.deriv_eq]
    have h2 := (hasDerivAt_const_mul_comp_sub_div (c := (1 / p) / c_p) hc.ne'
      h_ana_η.deriv.differentiableAt.hasDerivAt).deriv
    rw [h2, show deriv (deriv (η_norm lam)) u = iteratedDeriv 2 (η_norm lam) u from by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
  have h1 := deriv_ξ_norm_neg hlam hu
  have h2 := deriv_η_norm_pos hlam hu
  have hdet := curvature_det_ξ_η_neg (by linarith : lam ≠ -1 / 3) hu
  refine ⟨?_, ?_, ?_⟩
  · rw [hd1_ξ]; exact mul_neg_of_pos_of_neg (div_pos hp hc) h1
  · rw [hd1_η]; exact mul_pos (div_pos (one_div_pos.mpr hp) hc) h2
  · rw [hd1_ξ, hd1_η, hd2_ξ, hd2_η]
    have h_alg : ((p / c_p) * deriv (ξ_norm lam) u) * ((((1 / p) / c_p) / c_p) * iteratedDeriv 2 (η_norm lam) u) -
        (((1 / p) / c_p) * deriv (η_norm lam) u) * ((p / c_p ^ 2) * iteratedDeriv 2 (ξ_norm lam) u) =
        (1 / c_p ^ 3) * (deriv (ξ_norm lam) u * iteratedDeriv 2 (η_norm lam) u -
          deriv (η_norm lam) u * iteratedDeriv 2 (ξ_norm lam) u) := by
      field_simp [hp.ne', hc.ne']
    rw [h_alg]
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr (pow_pos hc 3)) hdet

end AreaCurvature

/-! ### Section 8: Endpoint Behavior (`eq:explicit` and Finite-Well Blowup) -/

section EndpointBehavior

private lemma U0_strictAntiOn_zero_one {lam : ℝ} (_h1 : -1 / 3 < lam) (h2 : lam < 2 / 3) :
    StrictAntiOn (U0 lam) (Icc 0 1) :=
  U0_strictAntiOn_left (by norm_num) (by linarith)

private lemma U0_le_of_mem_Icc_turn {lam h x : ℝ} (hh : h ∈ Ioo 0 (h_bnd lam))
    (hx : x ∈ Icc (L_turn lam h) (R_turn lam h)) :
    U0 lam x ≤ h := by
  rcases le_total x 1 with hx1 | h1x
  · have hL_lt : L_turn lam h < 1 := L_turn_lt_one hh
    have hL_deriv : 0 < 2 + 3 * lam * (L_turn lam h - 1) := by
      have hneg := deriv_U0_L_turn_neg hh
      rw [deriv_U0] at hneg
      have hL1 : L_turn lam h - 1 < 0 := sub_neg.mpr hL_lt
      exact pos_of_mul_neg_right hneg hL1.le
    have hanti := U0_strictAntiOn_left hL_lt hL_deriv
    calc
      U0 lam x ≤ U0 lam (L_turn lam h) := hanti.antitoneOn ⟨le_rfl, hL_lt.le⟩ ⟨hx.1, hx1⟩ hx.1
      _ = h := U0_L_turn hh
  · have hR_gt : 1 < R_turn lam h := one_lt_R_turn hh
    have hR_deriv : 0 < 2 + 3 * lam * (R_turn lam h - 1) := by
      have hpos := deriv_U0_R_turn_pos hh
      rw [deriv_U0] at hpos
      have hR1 : 0 < R_turn lam h - 1 := sub_pos.mpr hR_gt
      exact pos_of_mul_pos_right hpos hR1.le
    have hmono := U0_strictMonoOn_right hR_gt hR_deriv
    calc
      U0 lam x ≤ U0 lam (R_turn lam h) := hmono.monotoneOn ⟨h1x, hx.2⟩ ⟨hR_gt.le, le_rfl⟩ hx.2
      _ = h := U0_R_turn hh

private lemma U0_nonneg_of_mem_Icc_turn {lam h x : ℝ} (_h1 : -1 / 3 ≤ lam) (h2 : lam ≤ 2 / 3)
    (hh : h ∈ Ioo 0 (h_bnd lam)) (hx : x ∈ Icc (L_turn lam h) (R_turn lam h)) :
    0 ≤ U0 lam x := by
  unfold U0
  refine mul_nonneg (sq_nonneg _) ?_
  have hL_pos : 0 < L_turn lam h := L_turn_pos hh
  rcases le_or_gt lam 0 with hlam_le | hlam_pos
  · have hR_eq := U0_R_turn hh
    unfold U0 at hR_eq
    have hR_gt : 1 < R_turn lam h := one_lt_R_turn hh
    have hpos_R : 0 < 1 + lam * (R_turn lam h - 1) := by
      by_contra! hle
      have : (R_turn lam h - 1) ^ 2 * (1 + lam * (R_turn lam h - 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
      linarith [hh.1, hR_eq]
    nlinarith [hx.2, hlam_le]
  · have hL_lt_x : 0 < x := hL_pos.trans_le hx.1
    nlinarith [hL_lt_x, hlam_pos, h2]

/-- As `h → (1 - lam)⁻` in the finite-well regime `-1/3 < lam < 2/3`, `L_turn lam h → 0⁺`. -/
lemma L_turn_tendsto_zero {lam : ℝ} (h1 : -1 / 3 < lam) (h2 : lam < 2 / 3) :
    Filter.Tendsto (L_turn lam) (𝓝[<] (1 - lam)) (𝓝[>] 0) := by
  have hb : h_bnd lam = 1 - lam := h_bnd_eq_one_sub h1.le h2.le
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := min ε (1 / 2)
    have hδ_pos : 0 < δ := lt_min hε (by norm_num)
    have hδ_lt : δ < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
    have hUδ_pos : 0 < U0 lam δ := by
      unfold U0
      have h1_lam : 0 < 1 + lam * (δ - 1) := by nlinarith
      exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hδ_lt.ne)) h1_lam
    have hUδ_lt : U0 lam δ < 1 - lam := by
      have hU0 : U0 lam 0 = 1 - lam := by unfold U0; ring
      rw [← hU0]
      exact U0_strictAntiOn_zero_one h1 h2 ⟨le_rfl, zero_le_one⟩ ⟨hδ_pos.le, hδ_lt.le⟩ hδ_pos
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨Ioo (U0 lam δ) (1 - lam), Ioo_mem_nhdsLT hUδ_lt, fun h hh ↦ ?_⟩
    have hh_mem : h ∈ Ioo 0 (h_bnd lam) := ⟨hUδ_pos.trans hh.1, hb ▸ hh.2⟩
    have hL_pos : 0 < L_turn lam h := L_turn_pos hh_mem
    have hL_lt_one : L_turn lam h < 1 := L_turn_lt_one hh_mem
    have hL_lt_δ : L_turn lam h < δ := by
      by_contra! h_ge
      have hU_le := (U0_strictAntiOn_zero_one h1 h2).antitoneOn ⟨hδ_pos.le, hδ_lt.le⟩
        ⟨hL_pos.le, hL_lt_one.le⟩ h_ge
      rw [U0_L_turn hh_mem] at hU_le
      linarith [hh.1]
    rw [Real.dist_eq, sub_zero, abs_of_pos hL_pos]
    exact hL_lt_δ.trans_le (min_le_left _ _)
  · refine Filter.eventually_iff_exists_mem.mpr ⟨Ioo 0 (1 - lam), Ioo_mem_nhdsLT (by linarith), fun h hh ↦ ?_⟩
    exact L_turn_pos ⟨hh.1, hb ▸ hh.2⟩

private lemma J_norm_zero_bounded_above {lam : ℝ} (h1 : -1 / 3 < lam) (h2 : lam < 2 / 3) :
    ∃ C > 0, ∀ h ∈ Ioo 0 (1 - lam), J_norm lam 0 h ≤ C := by
  have hb : h_bnd lam = 1 - lam := h_bnd_eq_one_sub h1.le h2.le
  let R_cap : ℝ := if 0 ≤ lam then 3 else 1 - 1 / lam
  have hR_cap_gt : 1 < R_cap := by
    by_cases h0 : 0 ≤ lam
    · simp [R_cap, h0]
    · have hR_eq : R_cap = 1 - 1 / lam := by dsimp [R_cap]; split_ifs; rfl
      rw [hR_eq]
      have : 1 / lam < 0 := div_neg_of_pos_of_neg one_pos (not_le.mp h0)
      linarith
  have hR_bound : ∀ h ∈ Ioo 0 (1 - lam), R_turn lam h < R_cap := by
    intro h hh
    have hh_mem : h ∈ Ioo 0 (h_bnd lam) := ⟨hh.1, hb ▸ hh.2⟩
    have hR_gt : 1 < R_turn lam h := one_lt_R_turn hh_mem
    have hUR := U0_R_turn hh_mem
    unfold U0 at hUR
    by_cases h0 : 0 ≤ lam
    · have hR_eq : R_cap = 3 := by dsimp [R_cap]; split_ifs; rfl
      rw [hR_eq]
      have hsq : (R_turn lam h - 1) ^ 2 ≤ h := by
        have h1_ge : 1 ≤ 1 + lam * (R_turn lam h - 1) := by nlinarith
        nlinarith [sq_nonneg (R_turn lam h - 1)]
      have hlt4 : (R_turn lam h - 1) ^ 2 < 4 := by linarith [hh.2]
      nlinarith
    · have hR_eq : R_cap = 1 - 1 / lam := by dsimp [R_cap]; split_ifs; rfl
      rw [hR_eq]
      have hpos : 0 < 1 + lam * (R_turn lam h - 1) := by
        by_contra! hle
        have : (R_turn lam h - 1) ^ 2 * (1 + lam * (R_turn lam h - 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
        linarith [hh.1, hUR]
      have hmul : (-lam) * (R_turn lam h - 1) < 1 := by linarith
      have hdiv : R_turn lam h - 1 < 1 / (-lam) :=
        (lt_div_iff₀' (by linarith : 0 < -lam)).mpr hmul
      have hneg_eq : 1 / (-lam) = -(1 / lam) := by ring
      linarith
  let C : ℝ := Real.sqrt (1 - lam) * ∫ x in (0 : ℝ)..R_cap, x ^ (-1 / 2 : ℝ)
  have hint_rpow : IntervalIntegrable (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) volume 0 R_cap :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hC_pos : 0 < C := by
    have h_int_pos : 0 < ∫ x in (0 : ℝ)..R_cap, x ^ (-1 / 2 : ℝ) := by
      have h_sub : (∫ x in (1 : ℝ)..R_cap, x ^ (-1 / 2 : ℝ)) ≤
          ∫ x in (0 : ℝ)..R_cap, x ^ (-1 / 2 : ℝ) := by
        have i01 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) volume 0 1 :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have i1R : IntervalIntegrable (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) volume 1 R_cap :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have h01_nn : 0 ≤ ∫ x in (0 : ℝ)..1, x ^ (-1 / 2 : ℝ) :=
          intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ Real.rpow_nonneg hx.1 _
        rw [← intervalIntegral.integral_add_adjacent_intervals i01 i1R]
        linarith
      have h1R_pos : 0 < ∫ x in (1 : ℝ)..R_cap, x ^ (-1 / 2 : ℝ) := by
        refine intervalIntegral.integral_pos (by linarith) ?_ (fun x hx ↦ Real.rpow_nonneg (by linarith [hx.1]) _)
          ⟨1, ⟨le_rfl, hR_cap_gt.le⟩, by simp⟩
        exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by linarith [hx.1])
      exact h1R_pos.trans_le h_sub
    exact mul_pos (Real.sqrt_pos.mpr (by linarith)) h_int_pos
  refine ⟨C, hC_pos, fun h hh ↦ ?_⟩
  have hh_mem : h ∈ Ioo 0 (h_bnd lam) := ⟨hh.1, hb ▸ hh.2⟩
  have hL_pos := L_turn_pos hh_mem
  have hL_lt_R := L_turn_lt_R_turn hh_mem
  have hR_lt := hR_bound h hh
  have hJ_le : J_norm lam 0 h ≤ Real.sqrt (1 - lam) * ∫ x in (L_turn lam h)..(R_turn lam h), x ^ (-1 / 2 : ℝ) := by
    unfold J_norm
    rw [← intervalIntegral.integral_const_mul]
    have h_lhs_int : IntervalIntegrable (fun x ↦ x ^ ((0 : ℤ) - 1 / 2 : ℝ) * Real.sqrt (h - U0 lam x))
        volume (L_turn lam h) (R_turn lam h) := by
      refine ContinuousOn.intervalIntegrable_of_Icc hL_lt_R.le ?_
      refine ContinuousOn.mul ?_ ((continuousOn_const.sub (contDiff_U0 lam).continuous.continuousOn).sqrt)
      exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hL_pos.trans_le hx.1).ne'
    have h_rhs_int : IntervalIntegrable (fun x ↦ Real.sqrt (1 - lam) * x ^ (-1 / 2 : ℝ))
        volume (L_turn lam h) (R_turn lam h) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    refine intervalIntegral.integral_mono_on hL_lt_R.le h_lhs_int h_rhs_int fun x hx ↦ ?_
    have hx_pos : 0 < x := hL_pos.trans_le hx.1
    have hU_nn : 0 ≤ U0 lam x := U0_nonneg_of_mem_Icc_turn h1.le h2.le hh_mem hx
    have h_sq_le : Real.sqrt (h - U0 lam x) ≤ Real.sqrt (1 - lam) :=
      Real.sqrt_le_sqrt (by linarith [hh.2])
    have h_rp_eq : x ^ ((0 : ℤ) - 1 / 2 : ℝ) = x ^ (-1 / 2 : ℝ) := by norm_num
    rw [h_rp_eq, mul_comm (Real.sqrt (1 - lam))]
    exact mul_le_mul_of_nonneg_left h_sq_le (Real.rpow_nonneg hx_pos.le _)
  have h_int_sub : (∫ x in (L_turn lam h)..(R_turn lam h), x ^ (-1 / 2 : ℝ)) ≤
      ∫ x in (0 : ℝ)..R_cap, x ^ (-1 / 2 : ℝ) := by
    have i0L : IntervalIntegrable (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) volume 0 (L_turn lam h) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have iLR : IntervalIntegrable (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) volume (L_turn lam h) (R_turn lam h) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have iRR : IntervalIntegrable (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) volume (R_turn lam h) R_cap :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have i0R : IntervalIntegrable (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) volume 0 (R_turn lam h) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h0L_nn : 0 ≤ ∫ x in (0 : ℝ)..(L_turn lam h), x ^ (-1 / 2 : ℝ) :=
      intervalIntegral.integral_nonneg hL_pos.le fun x hx ↦ Real.rpow_nonneg hx.1 _
    have hRR_nn : 0 ≤ ∫ x in (R_turn lam h)..R_cap, x ^ (-1 / 2 : ℝ) :=
      intervalIntegral.integral_nonneg hR_lt.le fun x hx ↦ Real.rpow_nonneg (hL_pos.trans_le (hL_lt_R.le.trans hx.1)).le _
    have h1 := intervalIntegral.integral_add_adjacent_intervals i0L iLR
    have h2 := intervalIntegral.integral_add_adjacent_intervals i0R iRR
    linarith
  have hm := mul_le_mul_of_nonneg_left h_int_sub (Real.sqrt_nonneg (1 - lam))
  exact hJ_le.trans hm

private lemma J_norm_neg_one_tendsto_atTop {lam : ℝ} (h1 : -1 / 3 < lam) (h2 : lam < 2 / 3) :
    Filter.Tendsto (J_norm lam (-1)) (𝓝[<] (1 - lam)) Filter.atTop := by
  have hb : h_bnd lam = 1 - lam := h_bnd_eq_one_sub h1.le h2.le
  let m_u : ℝ := min 2 (2 - 3 * lam)
  let M_u : ℝ := 2 + 3 * |lam|
  have hm_u_pos : 0 < m_u := lt_min (by norm_num) (by linarith)
  have hM_u_pos : 0 < M_u := by positivity
  let K : ℝ := 4 * M_u / m_u
  have hK_pos : 0 < K := by positivity
  have h_U0_bounds : ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      (m_u / 2) * x ≤ (1 - lam) - U0 lam x ∧ (1 - lam) - U0 lam x ≤ M_u * x := by
    intro x hx
    have h_deriv_bnd : ∀ t ∈ Icc (0 : ℝ) x, m_u / 2 ≤ -deriv (U0 lam) t ∧ -deriv (U0 lam) t ≤ M_u := by
      intro t ht
      rw [deriv_U0]
      have ht_half : t ≤ 1 / 2 := ht.2.trans hx.2
      have h1t_lb : 1 / 2 ≤ 1 - t := by linarith
      have h1t_ub : 1 - t ≤ 1 := by linarith [ht.1]
      have hlin_lb : m_u ≤ 2 + 3 * lam * (t - 1) := by
        by_cases hlam0 : 0 ≤ lam
        · have : 2 - 3 * lam ≤ 2 + 3 * lam * (t - 1) := by nlinarith [ht.1]
          exact (min_le_right 2 (2 - 3 * lam)).trans this
        · rw [not_le] at hlam0
          have : 2 ≤ 2 + 3 * lam * (t - 1) := by nlinarith
          exact (min_le_left 2 (2 - 3 * lam)).trans this
      have hlin_ub : 2 + 3 * lam * (t - 1) ≤ M_u := by
        have h_abs : |3 * lam * (t - 1)| ≤ 3 * |lam| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
          have h1t_abs : |t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.1]⟩
          calc
            3 * |lam| * |t - 1| ≤ 3 * |lam| * 1 := mul_le_mul_of_nonneg_left h1t_abs (by positivity)
            _ = 3 * |lam| := mul_one _
        linarith [(abs_le.mp h_abs).2]
      have h_eq : -((t - 1) * (2 + 3 * lam * (t - 1))) = (1 - t) * (2 + 3 * lam * (t - 1)) := by ring
      rw [h_eq]
      refine ⟨?_, ?_⟩
      · calc
          m_u / 2 = (1 / 2) * m_u := by ring
          _ ≤ (1 - t) * (2 + 3 * lam * (t - 1)) := mul_le_mul h1t_lb hlin_lb hm_u_pos.le (by linarith)
      · calc
          (1 - t) * (2 + 3 * lam * (t - 1)) ≤ 1 * M_u := mul_le_mul h1t_ub hlin_ub (hm_u_pos.le.trans hlin_lb) (by norm_num)
          _ = M_u := one_mul _
    have hU0_0 : -(U0 lam 0) = -(1 - lam) := by unfold U0; ring
    have h_cont : ContinuousOn (fun t : ℝ ↦ -U0 lam t) (Icc 0 x) :=
      (contDiff_U0 lam).continuous.neg.continuousOn
    have h_diff : ∀ t ∈ interior (Icc (0 : ℝ) x), DifferentiableAt ℝ (fun t ↦ -U0 lam t) t := fun t _ ↦
      (contDiff_U0 lam).differentiable (by norm_num) |>.neg.differentiableAt
    have h_d_eq : ∀ t ∈ Icc (0 : ℝ) x, deriv (fun t ↦ -U0 lam t) t = -deriv (U0 lam) t := fun t _ ↦
      ((contDiff_U0 lam).differentiable (by norm_num) |>.differentiableAt.hasDerivAt.neg).deriv
    have h_lb := (convex_Icc 0 x).mul_sub_le_image_sub_of_le_deriv h_cont
      (fun t ht ↦ (h_diff t ht).differentiableWithinAt)
      (fun t ht ↦ by
        rw [h_d_eq t (interior_subset ht)]
        exact (h_deriv_bnd t (interior_subset ht)).1)
      0 ⟨le_rfl, hx.1⟩ x ⟨hx.1, le_rfl⟩ hx.1
    have h_ub := (convex_Icc 0 x).image_sub_le_mul_sub_of_deriv_le h_cont
      (fun t ht ↦ (h_diff t ht).differentiableWithinAt)
      (fun t ht ↦ by
        rw [h_d_eq t (interior_subset ht)]
        exact (h_deriv_bnd t (interior_subset ht)).2)
      0 ⟨le_rfl, hx.1⟩ x ⟨hx.1, le_rfl⟩ hx.1
    simp only [sub_zero] at h_lb h_ub
    have h0_eq : -U0 lam x - (-U0 lam 0) = (1 - lam) - U0 lam x := by
      unfold U0; ring
    rw [h0_eq] at h_lb h_ub
    exact ⟨h_lb, h_ub⟩
  rw [Filter.tendsto_atTop]
  intro A
  let c_lo : ℝ := Real.sqrt (m_u / 4)
  have hc_lo_pos : 0 < c_lo := Real.sqrt_pos.mpr (by positivity)
  let δ_L : ℝ := min (1 / (4 * K)) (Real.exp (-A / c_lo) / (2 * K))
  have hδ_L_pos : 0 < δ_L := lt_min (by positivity) (by positivity)
  have h_ev_L : ∀ᶠ h in 𝓝[<] (1 - lam), h ∈ Ioo 0 (1 - lam) ∧ L_turn lam h < δ_L := by
    have hL_ev := (L_turn_tendsto_zero h1 h2).eventually (Ioo_mem_nhdsGT hδ_L_pos)
    have hh_ev : ∀ᶠ h in 𝓝[<] (1 - lam), h ∈ Ioo 0 (1 - lam) := Ioo_mem_nhdsLT (by linarith)
    filter_upwards [hh_ev, hL_ev] with h hh hL
    exact ⟨hh, hL.2⟩
  filter_upwards [h_ev_L] with h ⟨hh, hL_lt⟩
  have hh_mem : h ∈ Ioo 0 (h_bnd lam) := ⟨hh.1, hb ▸ hh.2⟩
  have hL_pos : 0 < L_turn lam h := L_turn_pos hh_mem
  have hR_gt : 1 < R_turn lam h := one_lt_R_turn hh_mem
  have hL_half : L_turn lam h < 1 / 2 := by
    have hK_ge_2 : 2 ≤ K := by
      have hm_le : m_u ≤ 2 := min_le_left _ _
      have hM_ge : 2 ≤ M_u := by dsimp [M_u]; linarith [abs_nonneg lam]
      dsimp [K]
      rw [le_div_iff₀ hm_u_pos]
      nlinarith
    have : δ_L ≤ 1 / (4 * K) := min_le_left _ _
    have h4K : 8 ≤ 4 * K := by linarith
    have : 1 / (4 * K) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h4K
    linarith
  have hKL_lt : K * L_turn lam h < 1 / 2 := by
    have : L_turn lam h < 1 / (4 * K) := hL_lt.trans_le (min_le_left _ _)
    calc
      K * L_turn lam h < K * (1 / (4 * K)) := mul_lt_mul_of_pos_left this hK_pos
      _ = 1 / 4 := by field_simp [hK_pos.ne']
      _ < 1 / 2 := by norm_num
  have hKL_gt_L : L_turn lam h < K * L_turn lam h := by
    have hK_gt_1 : 1 < K := by
      have hm_le : m_u ≤ 2 := min_le_left _ _
      have hM_ge : 2 ≤ M_u := by dsimp [M_u]; linarith [abs_nonneg lam]
      dsimp [K]
      rw [lt_div_iff₀ hm_u_pos]
      nlinarith
    exact lt_mul_of_one_lt_left hL_pos hK_gt_1
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ x ^ ((-1 : ℤ) - 1 / 2 : ℝ) * Real.sqrt (h - U0 lam x))
      volume (L_turn lam h) (K * L_turn lam h) :=
    ContinuousOn.intervalIntegrable_of_Icc hKL_gt_L.le (ContinuousOn.mul
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hL_pos.trans_le hx.1).ne')
      ((continuousOn_const.sub (contDiff_U0 lam).continuous.continuousOn).sqrt))
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ x ^ ((-1 : ℤ) - 1 / 2 : ℝ) * Real.sqrt (h - U0 lam x))
      volume (K * L_turn lam h) (1 / 2) :=
    ContinuousOn.intervalIntegrable_of_Icc hKL_lt.le (ContinuousOn.mul
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ((hL_pos.trans hKL_gt_L).trans_le hx.1).ne')
      ((continuousOn_const.sub (contDiff_U0 lam).continuous.continuousOn).sqrt))
  have h_split1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hi3 : IntervalIntegrable (fun x : ℝ ↦ x ^ ((-1 : ℤ) - 1 / 2 : ℝ) * Real.sqrt (h - U0 lam x))
      volume (L_turn lam h) (1 / 2) :=
    ContinuousOn.intervalIntegrable_of_Icc hL_half.le (ContinuousOn.mul
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hL_pos.trans_le hx.1).ne')
      ((continuousOn_const.sub (contDiff_U0 lam).continuous.continuousOn).sqrt))
  have hi4 : IntervalIntegrable (fun x : ℝ ↦ x ^ ((-1 : ℤ) - 1 / 2 : ℝ) * Real.sqrt (h - U0 lam x))
      volume (1 / 2) (R_turn lam h) :=
    ContinuousOn.intervalIntegrable_of_Icc (by linarith) (ContinuousOn.mul
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ((by linarith : (0 : ℝ) < 1 / 2).trans_le hx.1).ne')
      ((continuousOn_const.sub (contDiff_U0 lam).continuous.continuousOn).sqrt))
  have h_split2 := intervalIntegral.integral_add_adjacent_intervals hi3 hi4
  have h_sub_ge : (∫ x in (K * L_turn lam h)..(1 / 2), x ^ ((-1 : ℤ) - 1 / 2 : ℝ) * Real.sqrt (h - U0 lam x)) ≤
      J_norm lam (-1) h := by
    unfold J_norm
    have hnn1 : 0 ≤ ∫ x in (L_turn lam h)..(K * L_turn lam h),
        x ^ ((-1 : ℤ) - 1 / 2 : ℝ) * Real.sqrt (h - U0 lam x) :=
      intervalIntegral.integral_nonneg hKL_gt_L.le fun x hx ↦
        mul_nonneg (Real.rpow_nonneg (hL_pos.trans_le hx.1).le _) (Real.sqrt_nonneg _)
    have hnn2 : 0 ≤ ∫ x in (1 / 2 : ℝ)..(R_turn lam h),
        x ^ ((-1 : ℤ) - 1 / 2 : ℝ) * Real.sqrt (h - U0 lam x) :=
      intervalIntegral.integral_nonneg (by linarith) fun x hx ↦
        mul_nonneg (Real.rpow_nonneg ((by linarith : (0 : ℝ) < 1 / 2).trans_le hx.1).le _) (Real.sqrt_nonneg _)
    linarith
  have h_inv_lb : c_lo * ∫ x in (K * L_turn lam h)..(1 / 2), x⁻¹ ≤
      ∫ x in (K * L_turn lam h)..(1 / 2), x ^ ((-1 : ℤ) - 1 / 2 : ℝ) * Real.sqrt (h - U0 lam x) := by
    rw [← intervalIntegral.integral_const_mul]
    have h_l_int : IntervalIntegrable (fun x : ℝ ↦ c_lo * x⁻¹) volume (K * L_turn lam h) (1 / 2) := by
      refine ContinuousOn.intervalIntegrable_of_Icc hKL_lt.le ?_
      exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx ↦
        ((mul_pos hK_pos hL_pos).trans_le hx.1).ne')
    have h_r_int : IntervalIntegrable (fun x ↦ x ^ ((-1 : ℤ) - 1 / 2 : ℝ) * Real.sqrt (h - U0 lam x))
        volume (K * L_turn lam h) (1 / 2) :=
      ContinuousOn.intervalIntegrable_of_Icc hKL_lt.le (ContinuousOn.mul
        (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ((mul_pos hK_pos hL_pos).trans_le hx.1).ne')
        ((continuousOn_const.sub (contDiff_U0 lam).continuous.continuousOn).sqrt))
    refine intervalIntegral.integral_mono_on hKL_lt.le h_l_int h_r_int fun x hx ↦ ?_
    have hx_pos : 0 < x := (mul_pos hK_pos hL_pos).trans_le hx.1
    have hL_ub := (h_U0_bounds (L_turn lam h) ⟨hL_pos.le, hL_half.le⟩).2
    have hx_lb := (h_U0_bounds x ⟨hx_pos.le, hx.2⟩).1
    rw [U0_L_turn hh_mem] at hL_ub
    have hKL_eq : M_u * L_turn lam h = (m_u / 4) * (K * L_turn lam h) := by
      dsimp [K]; field_simp [hm_u_pos.ne']
    have h_gap : (m_u / 4) * x ≤ h - U0 lam x := by
      have : M_u * L_turn lam h ≤ (m_u / 4) * x := by
        rw [hKL_eq]; exact mul_le_mul_of_nonneg_left hx.1 (by positivity)
      linarith
    have h_sq_ge : c_lo * Real.sqrt x ≤ Real.sqrt (h - U0 lam x) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ m_u / 4)]
      exact Real.sqrt_le_sqrt h_gap
    have h_rpow_eq : x ^ ((-1 : ℤ) - 1 / 2 : ℝ) * Real.sqrt x = x⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
      have hexp : ((-1 : ℤ) - 1 / 2 : ℝ) + 1 / 2 = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]
    calc
      c_lo * x⁻¹ = x ^ ((-1 : ℤ) - 1 / 2 : ℝ) * (c_lo * Real.sqrt x) := by
          rw [← h_rpow_eq]; ring
      _ ≤ x ^ ((-1 : ℤ) - 1 / 2 : ℝ) * Real.sqrt (h - U0 lam x) :=
          mul_le_mul_of_nonneg_left h_sq_ge (Real.rpow_nonneg hx_pos.le _)
  have h_log_eq : (∫ x in (K * L_turn lam h)..(1 / 2), x⁻¹) =
      Real.log ((1 / 2) / (K * L_turn lam h)) := by
    rw [integral_inv_of_pos (mul_pos hK_pos hL_pos) (by norm_num)]
  have h_log_ge : A ≤ c_lo * Real.log ((1 / 2) / (K * L_turn lam h)) := by
    have hL_exp : L_turn lam h < Real.exp (-A / c_lo) / (2 * K) := hL_lt.trans_le (min_le_right _ _)
    have h_arg : Real.exp (A / c_lo) < (1 / 2) / (K * L_turn lam h) := by
      have h1_lt : K * L_turn lam h < Real.exp (-A / c_lo) / 2 := by
        have := mul_lt_mul_of_pos_left hL_exp hK_pos
        calc
          K * L_turn lam h < K * (Real.exp (-A / c_lo) / (2 * K)) := this
          _ = Real.exp (-A / c_lo) / 2 := by field_simp [hK_pos.ne']
      rw [lt_div_iff₀ (mul_pos hK_pos hL_pos)]
      have h_mul := mul_lt_mul_of_pos_left h1_lt (Real.exp_pos (A / c_lo))
      have hexp_mul : Real.exp (A / c_lo) * (Real.exp (-A / c_lo) / 2) = 1 / 2 := by
        rw [mul_div_assoc', ← Real.exp_add, show A / c_lo + -A / c_lo = 0 by ring, Real.exp_zero]
      linarith
    have h_log : A / c_lo < Real.log ((1 / 2) / (K * L_turn lam h)) := by
      rw [← Real.log_exp (A / c_lo)]
      exact Real.log_lt_log (Real.exp_pos _) h_arg
    have := mul_lt_mul_of_pos_left h_log hc_lo_pos
    rw [mul_div_cancel₀ _ hc_lo_pos.ne'] at this
    exact this.le
  rw [h_log_eq] at h_inv_lb
  linarith

/-- Finite-well blowup: for `-1/3 < lam < 2/3`, `η_norm lam h → +∞` as `h → (1 - lam)⁻`. -/
theorem η_norm_tendsto_atTop {lam : ℝ} (h1 : -1 / 3 < lam) (h2 : lam < 2 / 3) :
    Filter.Tendsto (η_norm lam) (𝓝[<] (1 - lam)) Filter.atTop := by
  have hb : h_bnd lam = 1 - lam := h_bnd_eq_one_sub h1.le h2.le
  obtain ⟨C, hC_pos, hC_bnd⟩ := J_norm_zero_bounded_above h1 h2
  have h_lim_div : Filter.Tendsto (fun h ↦ J_norm lam (-1) h / C) (𝓝[<] (1 - lam)) Filter.atTop :=
    (J_norm_neg_one_tendsto_atTop h1 h2).atTop_div_const hC_pos
  refine Filter.tendsto_atTop_mono' _ ?_ h_lim_div
  refine Filter.eventually_iff_exists_mem.mpr ⟨Ioo 0 (1 - lam), Ioo_mem_nhdsLT (by linarith), fun h hh ↦ ?_⟩
  have hh_mem : h ∈ Ioo 0 (h_bnd lam) := ⟨hh.1, hb ▸ hh.2⟩
  rw [η_norm_eq_div hh_mem]
  have hJ0_pos : 0 < J_norm lam 0 h := J_norm_pos 0 hh_mem
  have hJ2_pos : 0 < J_norm lam (-1) h := J_norm_pos (-1) hh_mem
  exact div_le_div_of_nonneg_left hJ2_pos.le hJ0_pos (hC_bnd h hh)

/-- Scaled finite-well blowup: for `-1/3 < lam < 2/3`, `η_ratio V p h → +∞` as `h → (V p + c_p * (1 - lam))⁻`. -/
theorem η_ratio_tendsto_atTop {V : ℝ → ℝ} {p c_p lam : ℝ} (hp : 0 < p) (hc : 0 < c_p)
    (hV : ∀ x, V (p * x) - V p = c_p * U0 lam x) (h1 : -1 / 3 < lam) (h2 : lam < 2 / 3) :
    Filter.Tendsto (η_ratio V p) (𝓝[<] (V p + c_p * (1 - lam))) Filter.atTop := by
  have hb : h_bnd lam = 1 - lam := h_bnd_eq_one_sub h1.le h2.le
  have h_u_tend : Filter.Tendsto (fun h : ℝ ↦ (h - V p) / c_p)
      (𝓝[<] (V p + c_p * (1 - lam))) (𝓝[<] (1 - lam)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc_eq : (1 - lam : ℝ) = ((V p + c_p * (1 - lam)) - V p) / c_p := by
        field_simp [hc.ne']; ring
      have h_cont : Continuous (fun h : ℝ ↦ (h - V p) / c_p) :=
        (continuous_id.sub continuous_const).div_const c_p
      have ht := (h_cont.tendsto (V p + c_p * (1 - lam))).mono_left
        (nhdsWithin_le_nhds (s := Iio (V p + c_p * (1 - lam))))
      rwa [← hc_eq] at ht
    · filter_upwards [self_mem_nhdsWithin] with h hh
      rw [mem_Iio, div_lt_iff₀ hc]
      linarith [hh.out]
  have h_comp := ((η_norm_tendsto_atTop h1 h2).comp h_u_tend).const_mul_atTop (one_div_pos.mpr hp)
  refine h_comp.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith [mul_pos hc (by linarith : (0 : ℝ) < 1 - lam)] :
    V p < V p + c_p * (1 - lam))] with h hh
  have hh_mem : h ∈ Ico (V p) (V p + c_p * h_bnd lam) := ⟨hh.1.le, hb ▸ hh.2⟩
  exact (η_ratio_scaling hp hc hV hh_mem).symm

/-! ### Part 8B: Distant well `lam = 2/3` (`eq:explicit`) -/

lemma U0_two_thirds_sub (x : ℝ) : 1 / 3 - U0 (2 / 3) x = (2 / 3) * x ^ 2 * (3 / 2 - x) := by
  unfold U0; ring

private lemma h_bnd_two_thirds : h_bnd (2 / 3) = 1 / 3 := by
  rw [h_bnd_eq_one_sub (by norm_num) (by norm_num)]; norm_num

private lemma R_turn_two_thirds_lt {h : ℝ} (hh : h ∈ Ioo 0 (1 / 3)) :
    R_turn (2 / 3) h < 3 / 2 := by
  have hh_mem : h ∈ Ioo 0 (h_bnd (2 / 3)) := h_bnd_two_thirds ▸ hh
  have hR_gt : 1 < R_turn (2 / 3) h := one_lt_R_turn hh_mem
  have hU_32 : U0 (2 / 3) (3 / 2) = 1 / 3 := by unfold U0; norm_num
  have h_mono : StrictMonoOn (U0 (2 / 3)) (Icc 1 (3 / 2)) :=
    U0_strictMonoOn_right (by norm_num) (by norm_num)
  by_contra! h_ge
  have h_le : U0 (2 / 3) (3 / 2) ≤ U0 (2 / 3) (R_turn (2 / 3) h) := by
    have h_mono_R : StrictMonoOn (U0 (2 / 3)) (Icc 1 (R_turn (2 / 3) h)) :=
      U0_strictMonoOn_right hR_gt (by
        have hp := deriv_U0_R_turn_pos hh_mem
        rw [deriv_U0] at hp
        exact pos_of_mul_pos_right hp (sub_pos.mpr hR_gt).le)
    exact h_mono_R.monotoneOn ⟨by norm_num, h_ge⟩ ⟨hR_gt.le, le_rfl⟩ h_ge
  rw [U0_R_turn hh_mem, hU_32] at h_le
  linarith [hh.2]

private lemma L_turn_two_thirds_tendsto_zero :
    Filter.Tendsto (L_turn (2 / 3)) (𝓝[<] (1 / 3)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_lt : δ < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
  have hUδ_pos : 0 < U0 (2 / 3) δ := by
    have := U0_two_thirds_sub δ
    have h1 : (2 / 3 : ℝ) * δ ^ 2 * (3 / 2 - δ) < 1 / 3 := by
      unfold U0 at this
      have h0 : (δ - 1) ^ 2 * (1 + 2 / 3 * (δ - 1)) > 0 :=
        mul_pos (sq_pos_of_ne_zero (by linarith)) (by linarith)
      linarith
    linarith
  have hUδ_lt : U0 (2 / 3) δ < 1 / 3 := by
    have := U0_two_thirds_sub δ
    have h1 : 0 < (2 / 3 : ℝ) * δ ^ 2 * (3 / 2 - δ) := by
      refine mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hδ_pos)) (by linarith)
    linarith
  have h_anti : StrictAntiOn (U0 (2 / 3)) (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (contDiff_U0 _).continuous.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [deriv_U0]
    nlinarith [hx.1, hx.2]
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨Ioo (U0 (2 / 3) δ) (1 / 3), Ioo_mem_nhdsLT hUδ_lt, fun h hh ↦ ?_⟩
  have hh_mem : h ∈ Ioo 0 (h_bnd (2 / 3)) := ⟨hUδ_pos.trans hh.1, h_bnd_two_thirds ▸ hh.2⟩
  have hL_pos := L_turn_pos hh_mem
  have hL_lt := L_turn_lt_one hh_mem
  have hL_lt_δ : L_turn (2 / 3) h < δ := by
    by_contra! h_ge
    have hU := h_anti.antitoneOn ⟨hδ_pos.le, hδ_lt.le⟩ ⟨hL_pos.le, hL_lt.le⟩ h_ge
    rw [U0_L_turn hh_mem] at hU
    linarith [hh.1]
  rw [Real.dist_eq, sub_zero, abs_of_pos hL_pos]
  exact hL_lt_δ.trans_le (min_le_left _ _)

private lemma R_turn_two_thirds_tendsto :
    Filter.Tendsto (R_turn (2 / 3)) (𝓝[<] (1 / 3)) (𝓝 (3 / 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := 3 / 2 - min (ε / 2) (1 / 4)
  have hδ_gt : 1 < δ := by dsimp [δ]; linarith [min_le_right (ε / 2) (1 / 4)]
  have hδ_lt : δ < 3 / 2 := by dsimp [δ]; linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 4)]
  have hUδ_pos : 0 < U0 (2 / 3) δ := by
    unfold U0
    exact mul_pos (sq_pos_of_ne_zero (by linarith)) (by linarith)
  have hUδ_lt : U0 (2 / 3) δ < 1 / 3 := by
    have := U0_two_thirds_sub δ
    have : 0 < (2 / 3 : ℝ) * δ ^ 2 * (3 / 2 - δ) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith))) (by linarith)
    linarith
  have h_mono : StrictMonoOn (U0 (2 / 3)) (Icc 1 (3 / 2)) :=
    U0_strictMonoOn_right (by norm_num) (by norm_num)
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨Ioo (U0 (2 / 3) δ) (1 / 3), Ioo_mem_nhdsLT hUδ_lt, fun h hh ↦ ?_⟩
  have hh_mem : h ∈ Ioo 0 (h_bnd (2 / 3)) := ⟨hUδ_pos.trans hh.1, h_bnd_two_thirds ▸ hh.2⟩
  have hR_gt := one_lt_R_turn hh_mem
  have hR_lt := R_turn_two_thirds_lt ⟨hh_mem.1, h_bnd_two_thirds ▸ hh_mem.2⟩
  have hδ_lt_R : δ < R_turn (2 / 3) h := by
    by_contra! h_le
    have hU := h_mono.monotoneOn ⟨hR_gt.le, hR_lt.le⟩ ⟨hδ_gt.le, hδ_lt.le⟩ h_le
    rw [U0_R_turn hh_mem] at hU
    linarith [hh.1]
  rw [Real.dist_eq, abs_of_neg (by linarith), neg_sub]
  dsimp [δ] at hδ_lt_R
  linarith [min_le_left (ε / 2) (1 / 4), hε]

private lemma integrable_distant_lim (i : ℤ) (hi : -1 ≤ i) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ ((i : ℝ) - 1 / 2) * Real.sqrt (1 / 3 - U0 (2 / 3) x))
      volume 0 (3 / 2) := by
  let B : ℝ → ℝ := fun x ↦ (3 / 2 : ℝ) ^ ((i : ℝ) + 1) * x ^ (-1 / 2 : ℝ)
  have hB_int : IntervalIntegrable B volume 0 (3 / 2) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have h_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ x ^ ((i : ℝ) - 1 / 2) * Real.sqrt (1 / 3 - U0 (2 / 3) x))
      (volume.restrict (uIoc 0 (3 / 2))) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ ((i : ℝ) - 1 / 2) * Real.sqrt (1 / 3 - U0 (2 / 3) x))
        (Ioc 0 (3 / 2)) := by
      refine ContinuousOn.mul ?_ ((continuousOn_const.sub (contDiff_U0 _).continuous.continuousOn).sqrt)
      exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl hx.1.ne'
    rw [uIoc_of_le (by norm_num)]
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  refine hB_int.mono_fun' h_meas ?_
  rw [uIoc_of_le (by norm_num)]
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
  · have hx_pos : 0 < x := hx.1
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.sqrt_nonneg _)),
      U0_two_thirds_sub]
    have h_sq_eq : Real.sqrt ((2 / 3) * x ^ 2 * (3 / 2 - x)) = x * Real.sqrt ((2 / 3) * (3 / 2 - x)) := by
      rw [show (2 / 3 : ℝ) * x ^ 2 * (3 / 2 - x) = x ^ 2 * ((2 / 3) * (3 / 2 - x)) by ring,
        Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx_pos.le]
    have h_sq_le : Real.sqrt ((2 / 3) * (3 / 2 - x)) ≤ 1 := by
      rw [Real.sqrt_le_one]
      nlinarith [hx.1]
    have h_x_pow : x ^ ((i : ℝ) - 1 / 2) * x = x ^ ((i : ℝ) + 1) * x ^ (-1 / 2 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      congr 1; ring
    have h_pow_le : x ^ ((i : ℝ) + 1) ≤ (3 / 2 : ℝ) ^ ((i : ℝ) + 1) := by
      have hexp : (0 : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast (by linarith : (0 : ℤ) ≤ i + 1)
      exact Real.rpow_le_rpow hx_pos.le hx.2 hexp
    rw [h_sq_eq, ← mul_assoc, h_x_pow]
    calc
      x ^ ((i : ℝ) + 1) * x ^ (-1 / 2 : ℝ) * Real.sqrt ((2 / 3) * (3 / 2 - x))
        ≤ x ^ ((i : ℝ) + 1) * x ^ (-1 / 2 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h_sq_le (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hx_pos.le _))
      _ = x ^ ((i : ℝ) + 1) * x ^ (-1 / 2 : ℝ) := mul_one _
      _ ≤ B x := mul_le_mul_of_nonneg_right h_pow_le (Real.rpow_nonneg hx_pos.le _)

lemma J_norm_two_thirds_tendsto (i : ℤ) (hi : -1 ≤ i) :
    Filter.Tendsto (J_norm (2 / 3) i) (𝓝[<] (1 / 3))
      (𝓝 (∫ x in (0 : ℝ)..(3 / 2), x ^ ((i : ℝ) - 1 / 2) * Real.sqrt (1 / 3 - U0 (2 / 3) x))) := by
  let g : ℝ → ℝ := fun x ↦ x ^ ((i : ℝ) - 1 / 2) * Real.sqrt (1 / 3 - U0 (2 / 3) x)
  let F : ℝ → ℝ → ℝ := fun h x ↦
    Set.indicator (Ioc (L_turn (2 / 3) h) (R_turn (2 / 3) h))
      (fun y ↦ y ^ ((i : ℝ) - 1 / 2) * Real.sqrt (h - U0 (2 / 3) y)) x
  have hF_eq : ∀ᶠ h in 𝓝[<] (1 / 3),
      J_norm (2 / 3) i h = ∫ x in (0 : ℝ)..(3 / 2), F h x := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 3)] with h hh
    have hh_mem : h ∈ Ioo 0 (h_bnd (2 / 3)) := h_bnd_two_thirds ▸ hh
    have hL_pos := L_turn_pos hh_mem
    have hL_lt_R := L_turn_lt_R_turn hh_mem
    have hR_lt := R_turn_two_thirds_lt hh
    unfold J_norm
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2),
      intervalIntegral.integral_of_le hL_lt_R.le]
    have heq_set : (Ioc (L_turn (2 / 3) h) (R_turn (2 / 3) h)) =
        Ioc (0 : ℝ) (3 / 2) ∩ Ioc (L_turn (2 / 3) h) (R_turn (2 / 3) h) := by
      ext x
      exact ⟨fun hx ↦ ⟨⟨hL_pos.trans hx.1, hx.2.trans hR_lt.le⟩, hx⟩, fun hx ↦ hx.2⟩
    dsimp [F]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, ← heq_set]
  refine (Filter.Tendsto.congr' (EventuallyEq.symm hF_eq) ?_)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := g) ?_ ?_
    (integrable_distant_lim i hi) ?_
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 3)] with h hh
    have hh_mem : h ∈ Ioo 0 (h_bnd (2 / 3)) := h_bnd_two_thirds ▸ hh
    have hL_pos := L_turn_pos hh_mem
    have hcont : ContinuousOn (fun y : ℝ ↦ y ^ ((i : ℝ) - 1 / 2) * Real.sqrt (h - U0 (2 / 3) y))
        (Ioc (L_turn (2 / 3) h) (R_turn (2 / 3) h)) := by
      refine ContinuousOn.mul ?_ ((continuousOn_const.sub (contDiff_U0 _).continuous.continuousOn).sqrt)
      exact ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl (hL_pos.trans hy.1).ne'
    dsimp [F]
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2),
      aestronglyMeasurable_indicator_iff measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
    exact (hcont.aestronglyMeasurable measurableSet_Ioc).mono_measure
      (Measure.restrict_mono Set.inter_subset_left le_rfl)
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 3)] with h hh
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [uIoc_of_le (by norm_num)] at hx
    dsimp [F, g]
    by_cases hmem : x ∈ Ioc (L_turn (2 / 3) h) (R_turn (2 / 3) h)
    · rw [Set.indicator_of_mem hmem,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hh.2])) (Real.rpow_nonneg hx.1.le _)
    · rw [Set.indicator_of_notMem hmem, abs_zero]
      exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.sqrt_nonneg _)
  · refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [uIoc_of_le (by norm_num)] at hx
    rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · have hF0 : ∀ᶠ h in 𝓝[<] (1 / 3), F h (3 / 2) = 0 := by
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 3)] with h hh
        have hR_lt := R_turn_two_thirds_lt hh
        dsimp [F]
        rw [Set.indicator_of_notMem]; exact fun hm ↦ hR_lt.not_ge hm.2
      have hg0 : g (3 / 2) = 0 := by
        dsimp [g]; rw [U0_two_thirds_sub]; norm_num
      change Filter.Tendsto (fun n ↦ F n (3 / 2)) (𝓝[<] (1 / 3)) (𝓝 (g (3 / 2)))
      rw [hg0]
      exact tendsto_const_nhds.congr' (hF0.mono fun h hh ↦ hh.symm)
    · have hL_lt := L_turn_two_thirds_tendsto_zero.eventually (eventually_lt_nhds hx.1)
      have hx_lt_R := R_turn_two_thirds_tendsto.eventually (eventually_gt_nhds hx_lt)
      have h_ev_mem : ∀ᶠ h in 𝓝[<] (1 / 3),
          F h x = x ^ ((i : ℝ) - 1 / 2) * Real.sqrt (h - U0 (2 / 3) x) := by
        filter_upwards [hL_lt, hx_lt_R] with h hLx hxR
        dsimp [F]
        rw [Set.indicator_of_mem]; exact ⟨hLx, hxR.le⟩
      refine Filter.Tendsto.congr' (h_ev_mem.mono fun _ h ↦ h.symm) ?_
      refine Filter.Tendsto.const_mul _ ?_
      have hcont_sub : Continuous (fun t : ℝ ↦ t - U0 (2 / 3) x) := continuous_id.sub continuous_const
      exact (Real.continuous_sqrt.continuousAt.tendsto.comp
        (hcont_sub.continuousAt.tendsto)).mono_left nhdsWithin_le_nhds

private lemma integral_distant_trig (i : ℤ) (hi : -1 ≤ i) :
    (∫ x in (0 : ℝ)..(3 / 2), x ^ ((i : ℝ) - 1 / 2) * Real.sqrt (1 / 3 - U0 (2 / 3) x)) =
      3 * (3 / 2 : ℝ) ^ ((i : ℝ) + 1 / 2) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * (i + 1).toNat) * Real.cos θ ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ x ^ ((i : ℝ) - 1 / 2) * Real.sqrt (1 / 3 - U0 (2 / 3) x)
  let N : ℕ := (i + 1).toNat
  have hN_cast : (N : ℝ) = (i : ℝ) + 1 := by
    have : (0 : ℤ) ≤ i + 1 := by linarith
    dsimp [N]
    exact_mod_cast Int.toNat_of_nonneg this
  let h_trig : ℝ → ℝ := fun θ ↦ 3 * (3 / 2 : ℝ) ^ ((i : ℝ) + 1 / 2) * Real.sin θ ^ (2 * N) * Real.cos θ ^ 2
  have h_sub_eq : ∀ ε ∈ Ioo (0 : ℝ) (Real.pi / 4),
      (∫ x in ((3 / 2) * Real.sin ε ^ 2)..(3 / 2), g x) = ∫ θ in ε..(Real.pi / 2), h_trig θ := by
    intro ε hε
    let f : ℝ → ℝ := fun θ ↦ (3 / 2) * Real.sin θ ^ 2
    let f' : ℝ → ℝ := fun θ ↦ 3 * Real.sin θ * Real.cos θ
    have hf_deriv : ∀ θ ∈ uIcc ε (Real.pi / 2), HasDerivAt f (f' θ) θ := fun θ _ ↦ by
      have hp2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
        have hsq := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)
        exact (hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ sq (Real.sin t))).congr_deriv (by ring)
      exact (hp2.const_mul (3 / 2 : ℝ)).congr_deriv (by dsimp [f']; ring)
    have hf'_cont : ContinuousOn f' (uIcc ε (Real.pi / 2)) :=
      ((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos).continuousOn
    have hg_cont : ContinuousOn g (f '' uIcc ε (Real.pi / 2)) := by
      have h_sub : f '' uIcc ε (Real.pi / 2) ⊆ Icc ((3 / 2) * Real.sin ε ^ 2) (3 / 2) := by
        rw [uIcc_of_le (by linarith [hε.2, Real.pi_pos] : ε ≤ Real.pi / 2)]
        rintro y ⟨θ, hθ, rfl⟩
        have hs_pos := Real.sin_nonneg_of_nonneg_of_le_pi (hε.1.le.trans hθ.1) (hθ.2.trans (by linarith [Real.pi_pos]))
        have hs_le : Real.sin ε ≤ Real.sin θ :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hε.1, Real.pi_pos]) (hθ.2) hθ.1
        have hs_ε_nn := Real.sin_nonneg_of_nonneg_of_le_pi hε.1.le (hε.2.le.trans (by linarith [Real.pi_pos]))
        exact ⟨mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hs_le) (by norm_num),
          mul_le_of_le_one_right (by norm_num) (Real.sin_sq_le_one θ)⟩
      refine (ContinuousOn.mul ?_ ((continuousOn_const.sub (contDiff_U0 _).continuous.continuousOn).sqrt)).mono h_sub
      refine ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_
      have hsin_ε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε.1 (hε.2.trans (by linarith [Real.pi_pos]))
      exact ((mul_pos (by norm_num) (sq_pos_of_pos hsin_ε)).trans_le hx.1).ne'
    have hcov := intervalIntegral.integral_comp_mul_deriv' hf_deriv hf'_cont hg_cont
    have hf_ε : f ε = (3 / 2) * Real.sin ε ^ 2 := rfl
    have hf_pi : f (Real.pi / 2) = 3 / 2 := by simp [f]
    rw [hf_ε, hf_pi] at hcov
    rw [← hcov]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by linarith [hε.2, Real.pi_pos] : ε ≤ Real.pi / 2)] at hθ
    have hsin_θ : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi (hε.1.trans_le hθ.1) (hθ.2.trans_lt (by linarith [Real.pi_pos]))
    have hcos_θ : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hε.1, hθ.1, Real.pi_pos], hθ.2⟩
    dsimp only [Function.comp_def, g, f, f', h_trig]
    rw [U0_two_thirds_sub]
    have h_diff_cs : 3 / 2 - 3 / 2 * Real.sin θ ^ 2 = (3 / 2) * Real.cos θ ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq θ
      linarith
    rw [h_diff_cs, show (2 / 3 : ℝ) * (3 / 2 * Real.sin θ ^ 2) ^ 2 * (3 / 2 * Real.cos θ ^ 2) =
        (3 / 2 * Real.sin θ ^ 2 * Real.cos θ) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hcos_θ),
      Real.mul_rpow (by norm_num) (sq_nonneg _)]
    have h_sin_rpow : (Real.sin θ ^ 2) ^ ((i : ℝ) - 1 / 2) * Real.sin θ ^ 2 * Real.sin θ =
        Real.sin θ ^ (2 * N) := by
      have h1 : Real.sin θ ^ 2 = Real.sin θ ^ (2 : ℝ) := (Real.rpow_two _).symm
      have h2 : Real.sin θ = Real.sin θ ^ (1 : ℝ) := (Real.rpow_one _).symm
      conv_lhs =>
        rw [h1]
        rhs; rw [h2]
      rw [← Real.rpow_mul hsin_θ.le, ← Real.rpow_add hsin_θ, ← Real.rpow_add hsin_θ,
        show 2 * ((i : ℝ) - 1 / 2) + 2 + 1 = ((2 * N : ℕ) : ℝ) by push_cast [hN_cast]; ring,
        Real.rpow_natCast]
    have h_c32 : (3 / 2 : ℝ) ^ ((i : ℝ) - 1 / 2) * (3 / 2) = (3 / 2 : ℝ) ^ ((i : ℝ) + 1 / 2) := by
      have h1 : (3 / 2 : ℝ) = (3 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      conv_lhs => rhs; rw [h1]
      rw [← Real.rpow_add (by norm_num)]
      congr 1; ring
    calc
      (3 / 2 : ℝ) ^ ((i : ℝ) - 1 / 2) * (Real.sin θ ^ 2) ^ ((i : ℝ) - 1 / 2) *
          (3 / 2 * Real.sin θ ^ 2 * Real.cos θ) * (3 * Real.sin θ * Real.cos θ)
        = 3 * ((3 / 2 : ℝ) ^ ((i : ℝ) - 1 / 2) * (3 / 2)) *
            ((Real.sin θ ^ 2) ^ ((i : ℝ) - 1 / 2) * Real.sin θ ^ 2 * Real.sin θ) * Real.cos θ ^ 2 := by ring
      _ = 3 * (3 / 2 : ℝ) ^ ((i : ℝ) + 1 / 2) * Real.sin θ ^ (2 * N) * Real.cos θ ^ 2 := by
          rw [h_c32, h_sin_rpow]
  have h_lhs_tend : Filter.Tendsto (fun ε : ℝ ↦ ∫ x in ((3 / 2) * Real.sin ε ^ 2)..(3 / 2), g x)
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..(3 / 2), g x)) := by
    let G : ℝ → ℝ → ℝ := fun ε x ↦ Set.indicator (Ioc ((3 / 2) * Real.sin ε ^ 2) (3 / 2)) g x
    have hG_eq : ∀ᶠ ε in 𝓝[>] 0,
        (∫ x in ((3 / 2) * Real.sin ε ^ 2)..(3 / 2), g x) = ∫ x in (0 : ℝ)..(3 / 2), G ε x := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε hε
      have hsin_ε := Real.sin_pos_of_pos_of_lt_pi hε.1 (hε.2.trans (by linarith [Real.pi_pos]))
      have ha_pos : 0 < (3 / 2) * Real.sin ε ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hsin_ε)
      have ha_le : (3 / 2) * Real.sin ε ^ 2 ≤ 3 / 2 := mul_le_of_le_one_right (by norm_num) (Real.sin_sq_le_one _)
      rw [intervalIntegral.integral_of_le ha_le, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      have hset : Ioc ((3 / 2) * Real.sin ε ^ 2) (3 / 2) =
          Ioc (0 : ℝ) (3 / 2) ∩ Ioc ((3 / 2) * Real.sin ε ^ 2) (3 / 2) := by
        ext x; exact ⟨fun hx ↦ ⟨⟨ha_pos.trans hx.1, hx.2⟩, hx⟩, fun hx ↦ hx.2⟩
      dsimp [G]
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, ← hset]
    refine Filter.Tendsto.congr' (EventuallyEq.symm hG_eq) ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := g) ?_ ?_
      (integrable_distant_lim i hi) ?_
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε hε
      have hsin_ε := Real.sin_pos_of_pos_of_lt_pi hε.1 (hε.2.trans (by linarith [Real.pi_pos]))
      have ha_pos : 0 < (3 / 2) * Real.sin ε ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hsin_ε)
      have hcont : ContinuousOn g (Ioc ((3 / 2) * Real.sin ε ^ 2) (3 / 2)) := by
        refine ContinuousOn.mul ?_ ((continuousOn_const.sub (contDiff_U0 _).continuous.continuousOn).sqrt)
        exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ha_pos.trans hx.1).ne'
      dsimp [G]
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2),
        aestronglyMeasurable_indicator_iff measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
      exact (hcont.aestronglyMeasurable measurableSet_Ioc).mono_measure
        (Measure.restrict_mono Set.inter_subset_left le_rfl)
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε _
      refine Filter.Eventually.of_forall fun x hx ↦ ?_
      rw [uIoc_of_le (by norm_num)] at hx
      have hg_nn : 0 ≤ g x := mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.sqrt_nonneg _)
      dsimp [G]
      by_cases hm : x ∈ Ioc ((3 / 2) * Real.sin ε ^ 2) (3 / 2)
      · rw [Set.indicator_of_mem hm, abs_of_nonneg hg_nn]
      · rw [Set.indicator_of_notMem hm, abs_zero]; exact hg_nn
    · refine Filter.Eventually.of_forall fun x hx ↦ ?_
      rw [uIoc_of_le (by norm_num)] at hx
      have ha_tend : Filter.Tendsto (fun ε : ℝ ↦ (3 / 2) * Real.sin ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hcont : Continuous (fun ε : ℝ ↦ (3 / 2) * Real.sin ε ^ 2) := by fun_prop
        have hc : Filter.Tendsto (fun ε : ℝ ↦ (3 / 2) * Real.sin ε ^ 2) (𝓝 0) (𝓝 0) := by
          simpa using (hcont.tendsto 0)
        exact hc.mono_left nhdsWithin_le_nhds
      have h_ev : ∀ᶠ ε in 𝓝[>] 0, G ε x = g x := by
        filter_upwards [ha_tend.eventually (eventually_lt_nhds hx.1)] with ε hε
        dsimp [G]
        rw [Set.indicator_of_mem]; exact ⟨hε, hx.2⟩
      exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
  have h_rhs_tend : Filter.Tendsto (fun ε : ℝ ↦ ∫ θ in ε..(Real.pi / 2), h_trig θ)
      (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 2), h_trig θ)) := by
    have h_cont_h : Continuous h_trig :=
      ((continuous_const.mul (Real.continuous_sin.pow (2 * N))).mul (Real.continuous_cos.pow 2))
    have h_deriv_left : HasDerivAt (fun a : ℝ ↦ ∫ θ in a..(Real.pi / 2), h_trig θ) (-h_trig 0) 0 :=
      intervalIntegral.integral_hasDerivAt_left (h_cont_h.intervalIntegrable 0 (Real.pi / 2))
        (h_cont_h.stronglyMeasurableAtFilter _ _) h_cont_h.continuousAt
    exact (h_deriv_left.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have h_eq_tend : Filter.Tendsto (fun ε : ℝ ↦ ∫ x in ((3 / 2) * Real.sin ε ^ 2)..(3 / 2), g x)
      (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 2), h_trig θ)) := by
    refine h_rhs_tend.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4)] with ε hε
    exact (h_sub_eq ε hε).symm
  have hres := tendsto_nhds_unique h_lhs_tend h_eq_tend
  dsimp [h_trig] at hres
  have hconst_mul : (∫ θ in (0 : ℝ)..(Real.pi / 2),
        3 * (3 / 2 : ℝ) ^ ((i : ℝ) + 1 / 2) * Real.sin θ ^ (2 * N) * Real.cos θ ^ 2) =
      3 * (3 / 2 : ℝ) ^ ((i : ℝ) + 1 / 2) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * N) * Real.cos θ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_; ring
  rw [hconst_mul] at hres
  exact hres

private lemma integral_sin_pow_two_mul_cos_sq (n : ℕ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * n) * Real.cos θ ^ 2) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * n)) -
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * (n + 1)) := by
  have i1 : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ (2 * n)) volume 0 (Real.pi / 2) :=
    (Real.continuous_sin.pow (2 * n)).intervalIntegrable 0 (Real.pi / 2)
  have i2 : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ (2 * (n + 1))) volume 0 (Real.pi / 2) :=
    (Real.continuous_sin.pow (2 * (n + 1))).intervalIntegrable 0 (Real.pi / 2)
  rw [← intervalIntegral.integral_sub i1 i2]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hcs := Real.cos_sq_add_sin_sq θ
  rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
  linear_combination Real.sin θ ^ (2 * n) * hcs

lemma J_norm_two_thirds_lim_zero :
    Filter.Tendsto (J_norm (2 / 3) 0) (𝓝[<] (1 / 3))
      (𝓝 (3 * Real.sqrt 3 * Real.pi / (16 * Real.sqrt 2))) := by
  have ht := J_norm_two_thirds_tendsto 0 (by norm_num)
  rw [integral_distant_trig 0 (by norm_num)] at ht
  simp only [Int.cast_zero, zero_add, show (1 : ℤ).toNat = 1 from rfl, mul_one] at ht
  have h_trig : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 2 * Real.cos θ ^ 2) = Real.pi / 16 := by
    rw [integral_sin_pow_two_mul_cos_sq 1]
    have h1 := integral_sin_pow_even_half_pi 1
    have h2 := integral_sin_pow_even_half_pi 2
    rw [show (2 * 1 : ℕ) = 2 by rfl] at h1
    rw [show (2 * 2 : ℕ) = 4 by rfl] at h2
    rw [show (2 * 1 : ℕ) = 2 by rfl, show (2 * (1 + 1) : ℕ) = 4 by rfl, h1, h2]
    norm_num [Nat.choose]; ring
  rw [h_trig] at ht
  have h_val : 3 * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) * (Real.pi / 16) =
      3 * Real.sqrt 3 * Real.pi / (16 * Real.sqrt 2) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
    ring
  rwa [h_val] at ht

lemma J_norm_two_thirds_lim_one :
    Filter.Tendsto (J_norm (2 / 3) 1) (𝓝[<] (1 / 3))
      (𝓝 ((3 / 4) * (3 * Real.sqrt 3 * Real.pi / (16 * Real.sqrt 2)))) := by
  have ht := J_norm_two_thirds_tendsto 1 (by norm_num)
  rw [integral_distant_trig 1 (by norm_num)] at ht
  simp only [Int.cast_one, show (1 + 1 : ℤ).toNat = 2 from rfl] at ht
  have h_trig : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 4 * Real.cos θ ^ 2) = Real.pi / 32 := by
    rw [integral_sin_pow_two_mul_cos_sq 2]
    have h2 := integral_sin_pow_even_half_pi 2
    have h3 := integral_sin_pow_even_half_pi 3
    rw [show (2 * 2 : ℕ) = 4 by rfl] at h2
    rw [show (2 * 3 : ℕ) = 6 by rfl] at h3
    rw [show (2 * 2 : ℕ) = 4 by rfl, show (2 * (2 + 1) : ℕ) = 6 by rfl, h2, h3]
    norm_num [Nat.choose]; ring
  rw [h_trig] at ht
  have h_pow : (3 / 2 : ℝ) ^ ((1 : ℝ) + 1 / 2) = (3 / 2 : ℝ) * Real.sqrt (3 / 2) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  have h_val : 3 * (3 / 2 : ℝ) ^ ((1 : ℝ) + 1 / 2) * (Real.pi / 32) =
      (3 / 4) * (3 * Real.sqrt 3 * Real.pi / (16 * Real.sqrt 2)) := by
    rw [h_pow, Real.sqrt_div (by norm_num)]
    ring
  rwa [h_val] at ht

lemma J_norm_two_thirds_lim_neg_one :
    Filter.Tendsto (J_norm (2 / 3) (-1)) (𝓝[<] (1 / 3))
      (𝓝 ((8 / 3) * (3 * Real.sqrt 3 * Real.pi / (16 * Real.sqrt 2)))) := by
  have ht := J_norm_two_thirds_tendsto (-1) (by norm_num)
  rw [integral_distant_trig (-1) (by norm_num)] at ht
  simp only [Int.cast_neg, Int.cast_one, show (-1 + 1 : ℤ).toNat = 0 from rfl, mul_zero, pow_zero, one_mul] at ht
  have h_trig : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2) = Real.pi / 4 := by
    have h0 := integral_sin_pow_two_mul_cos_sq 0
    simp only [mul_zero, pow_zero, one_mul, zero_add] at h0
    have h0_s : (∫ θ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ)) = Real.pi / 2 := by simp
    have h1 := integral_sin_pow_even_half_pi 1
    rw [show (2 * 1 : ℕ) = 2 by rfl] at h0 h1
    rw [h0, h0_s, h1]
    norm_num [Nat.choose]; ring
  rw [h_trig] at ht
  have h_pow : (3 / 2 : ℝ) ^ ((-1 : ℝ) + 1 / 2) = (2 / 3 : ℝ) * Real.sqrt (3 / 2) := by
    rw [show (-1 : ℝ) + 1 / 2 = -1 + 1 - 1 / 2 by ring]
    have hex : (-1 : ℝ) + 1 - 1 / 2 = -(1 / 2 : ℝ) := by norm_num
    rw [hex, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith
  have h_val : 3 * (3 / 2 : ℝ) ^ ((-1 : ℝ) + 1 / 2) * (Real.pi / 4) =
      (8 / 3) * (3 * Real.sqrt 3 * Real.pi / (16 * Real.sqrt 2)) := by
    rw [h_pow, Real.sqrt_div (by norm_num)]
    ring
  rwa [h_val] at ht

lemma ξ_norm_distant_tendsto :
    Filter.Tendsto (ξ_norm (2 / 3)) (𝓝[<] (1 / 3)) (𝓝 (3 / 4)) := by
  have h_div := J_norm_two_thirds_lim_one.div J_norm_two_thirds_lim_zero (by positivity)
  have heq : (3 / 4) * (3 * Real.sqrt 3 * Real.pi / (16 * Real.sqrt 2)) /
      (3 * Real.sqrt 3 * Real.pi / (16 * Real.sqrt 2)) = 3 / 4 := by
    have hpos : 3 * Real.sqrt 3 * Real.pi / (16 * Real.sqrt 2) ≠ 0 := by positivity
    rw [mul_div_cancel_right₀ _ hpos]
  rw [heq] at h_div
  refine h_div.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 3)] with h hh
  exact (ξ_norm_eq_div (h_bnd_two_thirds ▸ hh)).symm

lemma η_norm_distant_tendsto :
    Filter.Tendsto (η_norm (2 / 3)) (𝓝[<] (1 / 3)) (𝓝 (8 / 3)) := by
  have h_div := J_norm_two_thirds_lim_neg_one.div J_norm_two_thirds_lim_zero (by positivity)
  have heq : (8 / 3) * (3 * Real.sqrt 3 * Real.pi / (16 * Real.sqrt 2)) /
      (3 * Real.sqrt 3 * Real.pi / (16 * Real.sqrt 2)) = 8 / 3 := by
    have hpos : 3 * Real.sqrt 3 * Real.pi / (16 * Real.sqrt 2) ≠ 0 := by positivity
    rw [mul_div_cancel_right₀ _ hpos]
  rw [heq] at h_div
  refine h_div.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 3)] with h hh
  exact (η_norm_eq_div (h_bnd_two_thirds ▸ hh)).symm

/-- Explicit distant-well endpoint values `eq:explicit` for `V(q) = -q^2 + q^3/3` at `p = 2, c_p = 4, lam = 2/3`:
`J_0(0⁻) = 3√3 π / 8`, `ξ(0⁻) = 3/2`, `η(0⁻) = 4/3`. -/
theorem distant_well_explicit :
    let V : ℝ → ℝ := fun q ↦ -q ^ 2 + q ^ 3 / 3
    Filter.Tendsto (J_moment V 2 0) (𝓝[<] 0) (𝓝 (3 * Real.sqrt 3 * Real.pi / 8)) ∧
    Filter.Tendsto (ξ_ratio V 2) (𝓝[<] 0) (𝓝 (3 / 2)) ∧
    Filter.Tendsto (η_ratio V 2) (𝓝[<] 0) (𝓝 (4 / 3)) := by
  intro V
  have hV : ∀ x, V (2 * x) - V 2 = 4 * U0 (2 / 3) x := fun x ↦ by
    dsimp [V]; unfold U0; ring
  have h_u_tend : Filter.Tendsto (fun h : ℝ ↦ (h - V 2) / 4) (𝓝[<] 0) (𝓝[<] (1 / 3)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : (1 / 3 : ℝ) = (0 - V 2) / 4 := by dsimp [V]; norm_num
      rw [h0]
      exact (((continuous_id.sub continuous_const).div_const 4).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hV2 : V 2 = -4 / 3 := by dsimp [V]; norm_num
      rw [mem_Iio, hV2]
      linarith [mem_Iio.mp hh]
  have hJ0 : Filter.Tendsto (J_moment V 2 0) (𝓝[<] 0) (𝓝 (3 * Real.sqrt 3 * Real.pi / 8)) := by
    have hcomp := (J_norm_two_thirds_lim_zero.comp h_u_tend).const_mul (Real.sqrt 4 * (2 : ℝ) ^ ((0 : ℝ) + 1 / 2))
    have hval : Real.sqrt 4 * (2 : ℝ) ^ ((0 : ℝ) + 1 / 2) * (3 * Real.sqrt 3 * Real.pi / (16 * Real.sqrt 2)) =
        3 * Real.sqrt 3 * Real.pi / 8 := by
      have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h2 : (2 : ℝ) ^ ((0 : ℝ) + 1 / 2) = Real.sqrt 2 := by rw [zero_add, ← Real.sqrt_eq_rpow]
      rw [h4, h2]
      have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [hsq2]; ring
    rw [hval] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by dsimp [V]; norm_num : V 2 < 0)] with h hh
    have hu : (h - V 2) / 4 ∈ Ioo 0 (h_bnd (2 / 3)) := by
      rw [h_bnd_two_thirds]
      dsimp [V] at hh ⊢
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
    simpa [Int.cast_zero] using (J_moment_scaling (by norm_num) (by norm_num) hV 0 hu).symm
  have hξ : Filter.Tendsto (ξ_ratio V 2) (𝓝[<] 0) (𝓝 (3 / 2)) := by
    have hcomp := (ξ_norm_distant_tendsto.comp h_u_tend).const_mul 2
    rw [show (2 : ℝ) * (3 / 4) = 3 / 2 by norm_num] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by dsimp [V]; norm_num : V 2 < 0)] with h hh
    have hh_mem : h ∈ Ico (V 2) (V 2 + 4 * h_bnd (2 / 3)) := by
      rw [h_bnd_two_thirds]
      dsimp [V] at hh ⊢
      exact ⟨hh.1.le, by linarith [hh.2]⟩
    exact (ξ_ratio_scaling (by norm_num) (by norm_num) hV hh_mem).symm
  have hη : Filter.Tendsto (η_ratio V 2) (𝓝[<] 0) (𝓝 (4 / 3)) := by
    have hcomp := (η_norm_distant_tendsto.comp h_u_tend).const_mul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * (8 / 3) = 4 / 3 by norm_num] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by dsimp [V]; norm_num : V 2 < 0)] with h hh
    have hh_mem : h ∈ Ico (V 2) (V 2 + 4 * h_bnd (2 / 3)) := by
      rw [h_bnd_two_thirds]
      dsimp [V] at hh ⊢
      exact ⟨hh.1.le, by linarith [hh.2]⟩
    exact (η_ratio_scaling (by norm_num) (by norm_num) hV hh_mem).symm
  exact ⟨hJ0, hξ, hη⟩

end EndpointBehavior

end TwoSaddlePairs
