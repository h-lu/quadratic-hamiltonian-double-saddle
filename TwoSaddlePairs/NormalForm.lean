module

public import TwoSaddlePairs.Defs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Normal Forms and Geometry of Two-Saddle Loops

This file formalizes:
1. Base parameters `(b₀, c₀)`, the base Hamiltonian `baseCubic b₀ c₀`, the first positive
   root `baseFirstRoot b₀ c₀`, the unique interior center `(baseCenterX b₀ c₀, 0)`,
   and the base loop `baseLoop b₀ c₀` and interior `baseInterior b₀ c₀`.
2. `base_normal_form`: every planar cubic Hamiltonian two-saddle loop reduces via an
   affine change and positive constant time scaling to `(baseCubic b₀ c₀).hamField`
   with `(b₀, c₀)` satisfying `ValidBaseParams` and `(c₀ = 0 → b₀ = -2)`.
3. Explicit geometry of `baseLoop b₀ c₀` without the Jordan Curve Theorem:
   `isTwoSaddleLoop_baseLoop`, `interiorRegion_baseLoop`, `periodAnnulus_baseCubic`,
   and `closedPeriodAnnulus_baseCubic`.
4. `nearby_normal_form`: smooth (and globally continuous via retraction) reduction of all
   quadratic vector fields near `(baseCubic b₀ c₀).hamField` to the 7-parameter family
   `normalField p`.
-/

noncomputable section

open Filter Topology Set Metric

namespace TwoSaddlePairs

/-! ## 1. Base parameters, base cubic Hamiltonian, and base loop -/

/-- Base potential `f(x) = 1 + b₀ x / 2 + c₀ x² / 3`. -/
def baseF (b₀ c₀ x : ℝ) : ℝ :=
  1 + b₀ * x / 2 + c₀ * x ^ 2 / 3

/-- Base cubic Hamiltonian `H(x, y) = x (y² - baseF b₀ c₀ x)`. -/
def baseCubic (b₀ c₀ : ℝ) : CubicPoly where
  c00 := 0
  c10 := -1
  c01 := 0
  c20 := -b₀ / 2
  c11 := 0
  c02 := 0
  c30 := -c₀ / 3
  c21 := 0
  c12 := 1
  c03 := 0

@[simp]
lemma baseCubic_eval (b₀ c₀ : ℝ) (p : ℝ × ℝ) :
    (baseCubic b₀ c₀).eval p = p.1 * (p.2 ^ 2 - baseF b₀ c₀ p.1) := by
  simp [baseCubic, CubicPoly.eval, baseF]
  ring

@[simp]
lemma hamField_baseCubic_eval (b₀ c₀ : ℝ) (p : ℝ × ℝ) :
    (baseCubic b₀ c₀).hamField.eval p =
      (2 * p.1 * p.2, 1 + b₀ * p.1 + c₀ * p.1 ^ 2 - p.2 ^ 2) := by
  simp [baseCubic, CubicPoly.hamField_eval, CubicPoly.dx, CubicPoly.dy]
  ring

lemma hasDerivAt_baseF (b₀ c₀ x : ℝ) :
    HasDerivAt (baseF b₀ c₀) (b₀ / 2 + 2 * c₀ * x / 3) x := by
  have hx : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h1 : HasDerivAt (fun t : ℝ => 1 + b₀ * t / 2) (b₀ / 2) x := by
    convert (hasDerivAt_const x (1 : ℝ)).add ((hx.const_mul b₀).div_const 2) using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ => c₀ * t ^ 2 / 3) (2 * c₀ * x / 3) x := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ 1) x := hasDerivAt_pow 2 x
    convert ((hp.const_mul c₀).div_const 3) using 1
    ring
  exact h1.add h2

lemma deriv_baseF (b₀ c₀ x : ℝ) :
    deriv (baseF b₀ c₀) x = b₀ / 2 + 2 * c₀ * x / 3 :=
  (hasDerivAt_baseF b₀ c₀ x).deriv

lemma continuous_baseF (b₀ c₀ : ℝ) : Continuous (baseF b₀ c₀) := by
  unfold baseF
  fun_prop

/-- Parameter region for which `baseF b₀ c₀` has a simple first positive root. -/
def ValidBaseParams (b₀ c₀ : ℝ) : Prop :=
  c₀ < 0 ∨ (c₀ = 0 ∧ b₀ < 0) ∨ (0 < c₀ ∧ b₀ < 0 ∧ 16 * c₀ < 3 * b₀ ^ 2)

/-- First positive root `x₁` of `baseF b₀ c₀` (for `ValidBaseParams b₀ c₀`). -/
def baseFirstRoot (b₀ c₀ : ℝ) : ℝ :=
  if c₀ = 0 then -2 / b₀
  else (3 * b₀ + Real.sqrt (9 * b₀ ^ 2 - 48 * c₀)) / (-4 * c₀)

/-- Unique center coordinate `xc ∈ (0, x₁)` where `1 + b₀ xc + c₀ xc² = 0`. -/
def baseCenterX (b₀ c₀ : ℝ) : ℝ :=
  if c₀ = 0 then -1 / b₀
  else (b₀ + Real.sqrt (b₀ ^ 2 - 4 * c₀)) / (-2 * c₀)

/-- Value `xc * baseF b₀ c₀ xc` (equals `-(baseCubic b₀ c₀).eval (xc, 0)`). -/
def baseCenterVal (b₀ c₀ : ℝ) : ℝ :=
  baseCenterX b₀ c₀ * baseF b₀ c₀ (baseCenterX b₀ c₀)

private lemma baseF_disc_pos {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) (hc : c₀ ≠ 0) :
    0 < 9 * b₀ ^ 2 - 48 * c₀ := by
  rcases h with hcneg | ⟨hc0, _⟩ | ⟨_, _, hdisc⟩
  · have : 0 ≤ 9 * b₀ ^ 2 := by positivity
    linarith
  · exact absurd hc0 hc
  · linarith

private lemma center_disc_pos {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) (hc : c₀ ≠ 0) :
    0 < b₀ ^ 2 - 4 * c₀ := by
  rcases h with hcneg | ⟨hc0, _⟩ | ⟨_, _, hdisc⟩
  · have : 0 ≤ b₀ ^ 2 := sq_nonneg b₀
    linarith
  · exact absurd hc0 hc
  · linarith

lemma baseFirstRoot_pos {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) :
    0 < baseFirstRoot b₀ c₀ := by
  unfold baseFirstRoot
  by_cases hc : c₀ = 0
  · simp only [hc, ↓reduceIte]
    rcases h with hlt | ⟨_, hb⟩ | ⟨hgt, _⟩
    · exact absurd hc hlt.ne
    · rw [show (-2 : ℝ) / b₀ = 2 / (-b₀) by ring]
      exact div_pos (by norm_num) (neg_pos.2 hb)
    · exact absurd hc hgt.ne'
  · simp only [hc, ↓reduceIte]
    have hD : 0 < 9 * b₀ ^ 2 - 48 * c₀ := baseF_disc_pos h hc
    rcases h with hcneg | ⟨hc0, _⟩ | ⟨hcpos, hbneg, hdisc⟩
    · have hsq : (3 * |b₀|) ^ 2 < (Real.sqrt (9 * b₀ ^ 2 - 48 * c₀)) ^ 2 := by
        rw [Real.sq_sqrt hD.le, mul_pow, sq_abs]
        linarith
      have hlt : 3 * |b₀| < Real.sqrt (9 * b₀ ^ 2 - 48 * c₀) := by
        nlinarith [Real.sqrt_nonneg (9 * b₀ ^ 2 - 48 * c₀), abs_nonneg b₀]
      have hnum : 0 < 3 * b₀ + Real.sqrt (9 * b₀ ^ 2 - 48 * c₀) := by
        linarith [neg_abs_le b₀]
      exact div_pos hnum (by linarith)
    · exact absurd hc0 hc
    · have hsq : (Real.sqrt (9 * b₀ ^ 2 - 48 * c₀)) ^ 2 < (-3 * b₀) ^ 2 := by
        rw [Real.sq_sqrt hD.le]
        linarith
      have hlt : Real.sqrt (9 * b₀ ^ 2 - 48 * c₀) < -3 * b₀ := by
        nlinarith [Real.sqrt_nonneg (9 * b₀ ^ 2 - 48 * c₀)]
      have hnum : 3 * b₀ + Real.sqrt (9 * b₀ ^ 2 - 48 * c₀) < 0 := by linarith
      exact div_pos_of_neg_of_neg hnum (by linarith)

lemma baseF_baseFirstRoot {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) :
    baseF b₀ c₀ (baseFirstRoot b₀ c₀) = 0 := by
  unfold baseF baseFirstRoot
  by_cases hc : c₀ = 0
  · simp only [hc, ↓reduceIte]
    rcases h with hlt | ⟨_, hb⟩ | ⟨hgt, _⟩
    · exact absurd hc hlt.ne
    · field_simp [hb.ne]; ring
    · exact absurd hc hgt.ne'
  · simp only [hc, ↓reduceIte]
    have hD : 0 ≤ 9 * b₀ ^ 2 - 48 * c₀ := (baseF_disc_pos h hc).le
    set s := Real.sqrt (9 * b₀ ^ 2 - 48 * c₀)
    have hsq : s ^ 2 = 9 * b₀ ^ 2 - 48 * c₀ := Real.sq_sqrt hD
    calc 1 + b₀ * ((3 * b₀ + s) / (-4 * c₀)) / 2 +
          c₀ * ((3 * b₀ + s) / (-4 * c₀)) ^ 2 / 3
        = (48 * c₀ - 9 * b₀ ^ 2 + s ^ 2) / (48 * c₀) := by field_simp [hc]; ring
      _ = 0 := by rw [hsq]; ring_nf

lemma deriv_baseF_baseFirstRoot_neg {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) :
    deriv (baseF b₀ c₀) (baseFirstRoot b₀ c₀) < 0 := by
  rw [deriv_baseF]
  unfold baseFirstRoot
  by_cases hc : c₀ = 0
  · simp only [hc, ↓reduceIte]
    rcases h with hlt | ⟨_, hb⟩ | ⟨hgt, _⟩
    · exact absurd hc hlt.ne
    · linarith
    · exact absurd hc hgt.ne'
  · simp only [hc, ↓reduceIte]
    have hD : 0 < 9 * b₀ ^ 2 - 48 * c₀ := baseF_disc_pos h hc
    have hsqrt : 0 < Real.sqrt (9 * b₀ ^ 2 - 48 * c₀) := Real.sqrt_pos.2 hD
    have heq : b₀ / 2 + 2 * c₀ * ((3 * b₀ + Real.sqrt (9 * b₀ ^ 2 - 48 * c₀)) / (-4 * c₀)) / 3 =
        -Real.sqrt (9 * b₀ ^ 2 - 48 * c₀) / 6 := by
      field_simp [hc]
      ring
    rw [heq]
    linarith

lemma baseF_pos_of_mem_Ico {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) {x : ℝ}
    (hx : x ∈ Set.Ico 0 (baseFirstRoot b₀ c₀)) :
    0 < baseF b₀ c₀ x := by
  rcases hx with ⟨hx0, hxx1⟩
  unfold baseF
  by_cases hc : c₀ = 0
  · simp only [baseFirstRoot, hc, ↓reduceIte] at hxx1
    rw [hc, zero_mul, zero_div, add_zero]
    rcases h with hlt | ⟨_, hb⟩ | ⟨hgt, _⟩
    · exact absurd hc hlt.ne
    · have : b₀ * x / 2 > -1 := by
        have h1 : x * (-b₀) < (-2 / b₀) * (-b₀) := mul_lt_mul_of_pos_right hxx1 (neg_pos.2 hb)
        have h2 : (-2 / b₀) * (-b₀) = 2 := by field_simp [hb.ne]
        linarith
      linarith
    · exact absurd hc hgt.ne'
  · simp only [baseFirstRoot, hc, ↓reduceIte] at hxx1
    have hD : 0 < 9 * b₀ ^ 2 - 48 * c₀ := baseF_disc_pos h hc
    set s := Real.sqrt (9 * b₀ ^ 2 - 48 * c₀)
    have hs_pos : 0 < s := Real.sqrt_pos.2 hD
    have hs_sq : s ^ 2 = 9 * b₀ ^ 2 - 48 * c₀ := Real.sq_sqrt hD.le
    set x₁ := (3 * b₀ + s) / (-4 * c₀)
    set x₂ := (3 * b₀ - s) / (-4 * c₀)
    have hfact : 1 + b₀ * x / 2 + c₀ * x ^ 2 / 3 = (c₀ / 3) * (x - x₁) * (x - x₂) := by
      calc 1 + b₀ * x / 2 + c₀ * x ^ 2 / 3
          = c₀ / 3 * x ^ 2 + b₀ / 2 * x + (9 * b₀ ^ 2 - s ^ 2) / (48 * c₀) := by
            rw [hs_sq]; field_simp [hc]; ring
        _ = (c₀ / 3) * (x - x₁) * (x - x₂) := by dsimp [x₁, x₂]; field_simp [hc]; ring
    rw [hfact]
    rcases h with hcneg | ⟨hc0, _⟩ | ⟨hcpos, hbneg, hdisc⟩
    · have hx2 : x₂ < 0 := by
        have hsq : (3 * |b₀|) ^ 2 < s ^ 2 := by
          rw [hs_sq, mul_pow, sq_abs]
          linarith
        have hlt : 3 * |b₀| < s := by nlinarith [abs_nonneg b₀]
        have hnum : 3 * b₀ - s < 0 := by linarith [le_abs_self b₀]
        exact div_neg_of_neg_of_pos hnum (by linarith)
      have h1 : c₀ / 3 < 0 := by linarith
      have h2 : x - x₁ < 0 := sub_neg.2 hxx1
      have h3 : 0 < x - x₂ := by linarith
      exact mul_pos (mul_pos_of_neg_of_neg h1 h2) h3
    · exact absurd hc0 hc
    · have hx12 : x₁ < x₂ := by
        rw [← sub_pos]
        have : x₂ - x₁ = s / (2 * c₀) := by dsimp [x₁, x₂]; field_simp [hc]; ring
        rw [this]
        exact div_pos hs_pos (by linarith)
      have h1 : 0 < c₀ / 3 := by linarith
      have h2 : x - x₁ < 0 := sub_neg.2 hxx1
      have h3 : x - x₂ < 0 := by linarith
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h1 h2) h3

lemma baseF_neg_near_baseFirstRoot {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) :
    ∃ δ > 0, ∀ x ∈ Set.Ioc (baseFirstRoot b₀ c₀) (baseFirstRoot b₀ c₀ + δ),
      baseF b₀ c₀ x < 0 := by
  have hd : HasDerivAt (baseF b₀ c₀) (deriv (baseF b₀ c₀) (baseFirstRoot b₀ c₀))
      (baseFirstRoot b₀ c₀) := by
    rw [deriv_baseF]
    exact hasDerivAt_baseF b₀ c₀ _
  have hneg := deriv_baseF_baseFirstRoot_neg h
  have hlim : Tendsto (slope (baseF b₀ c₀) (baseFirstRoot b₀ c₀)) (𝓝[≠] baseFirstRoot b₀ c₀)
      (𝓝 (deriv (baseF b₀ c₀) (baseFirstRoot b₀ c₀))) :=
    hasDerivAt_iff_tendsto_slope.1 hd
  have hev := (tendsto_order.1 hlim).2 0 hneg
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hprop⟩ := hev
  refine ⟨δ / 2, half_pos hδ, fun x hx => ?_⟩
  have hxne : x ≠ baseFirstRoot b₀ c₀ := ne_of_gt hx.1
  have hdist : dist x (baseFirstRoot b₀ c₀) < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hx.1)]
    linarith [hx.2]
  have hsl := hprop hdist hxne
  rw [slope_def_field, baseF_baseFirstRoot h, sub_zero] at hsl
  rcases div_neg_iff.1 hsl with ⟨_, hden⟩ | ⟨hnum, _⟩
  · linarith [hx.1]
  · exact hnum

lemma validBaseParams_iff (b₀ c₀ : ℝ) :
    ValidBaseParams b₀ c₀ ↔
      ∃ x₁ > 0, (∀ x ∈ Set.Ico 0 x₁, 0 < baseF b₀ c₀ x) ∧
        baseF b₀ c₀ x₁ = 0 ∧ deriv (baseF b₀ c₀) x₁ < 0 := by
  constructor
  · intro h
    exact ⟨baseFirstRoot b₀ c₀, baseFirstRoot_pos h, fun x hx => baseF_pos_of_mem_Ico h hx,
      baseF_baseFirstRoot h, deriv_baseF_baseFirstRoot_neg h⟩
  · rintro ⟨x₁, hx₁, _, hroot, hderiv⟩
    rw [deriv_baseF] at hderiv
    unfold baseF at hroot
    rcases lt_trichotomy c₀ 0 with hcneg | rfl | hcpos
    · exact Or.inl hcneg
    · right; left
      refine ⟨rfl, ?_⟩
      simp only [zero_mul, zero_div, add_zero] at hroot
      nlinarith
    · right; right
      refine ⟨hcpos, ?_, ?_⟩
      · have h1 : b₀ / 2 < -(2 * c₀ * x₁ / 3) := by linarith
        have h2 : 0 < 2 * c₀ * x₁ / 3 := by positivity
        linarith
      · have hid : (b₀ / 2 + 2 * c₀ * x₁ / 3) ^ 2 = b₀ ^ 2 / 4 - 4 * c₀ / 3 := by
          linear_combination (4 * c₀ / 3) * hroot
        have hsq : 0 < (b₀ / 2 + 2 * c₀ * x₁ / 3) ^ 2 := sq_pos_of_neg hderiv
        linarith

lemma eq_baseFirstRoot_of_spec {b₀ c₀ x₁ : ℝ} (h : ValidBaseParams b₀ c₀)
    (hx₁ : 0 < x₁) (hpos : ∀ x ∈ Set.Ico 0 x₁, 0 < baseF b₀ c₀ x)
    (hroot : baseF b₀ c₀ x₁ = 0) :
    x₁ = baseFirstRoot b₀ c₀ := by
  rcases lt_trichotomy x₁ (baseFirstRoot b₀ c₀) with hlt | rfl | hgt
  · have := baseF_pos_of_mem_Ico h ⟨hx₁.le, hlt⟩
    linarith
  · rfl
  · have := hpos (baseFirstRoot b₀ c₀) ⟨(baseFirstRoot_pos h).le, hgt⟩
    linarith [baseF_baseFirstRoot h]

lemma baseCenterX_eq {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) :
    1 + b₀ * baseCenterX b₀ c₀ + c₀ * (baseCenterX b₀ c₀) ^ 2 = 0 := by
  unfold baseCenterX
  by_cases hc : c₀ = 0
  · simp only [hc, ↓reduceIte]
    rcases h with hlt | ⟨_, hb⟩ | ⟨hgt, _⟩
    · exact absurd hc hlt.ne
    · field_simp [hb.ne]; ring
    · exact absurd hc hgt.ne'
  · simp only [hc, ↓reduceIte]
    have hD : 0 ≤ b₀ ^ 2 - 4 * c₀ := (center_disc_pos h hc).le
    set s := Real.sqrt (b₀ ^ 2 - 4 * c₀)
    have hsq : s ^ 2 = b₀ ^ 2 - 4 * c₀ := Real.sq_sqrt hD
    calc 1 + b₀ * ((b₀ + s) / (-2 * c₀)) + c₀ * ((b₀ + s) / (-2 * c₀)) ^ 2
        = (4 * c₀ - b₀ ^ 2 + s ^ 2) / (4 * c₀) := by field_simp [hc]; ring
      _ = 0 := by rw [hsq]; ring_nf

lemma baseCenterX_pos {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) :
    0 < baseCenterX b₀ c₀ := by
  unfold baseCenterX
  by_cases hc : c₀ = 0
  · simp only [hc, ↓reduceIte]
    rcases h with hlt | ⟨_, hb⟩ | ⟨hgt, _⟩
    · exact absurd hc hlt.ne
    · rw [show (-1 : ℝ) / b₀ = 1 / (-b₀) by ring]
      exact div_pos one_pos (neg_pos.2 hb)
    · exact absurd hc hgt.ne'
  · simp only [hc, ↓reduceIte]
    have hD : 0 < b₀ ^ 2 - 4 * c₀ := center_disc_pos h hc
    rcases h with hcneg | ⟨hc0, _⟩ | ⟨hcpos, hbneg, _⟩
    · have hsq : |b₀| ^ 2 < (Real.sqrt (b₀ ^ 2 - 4 * c₀)) ^ 2 := by
        rw [Real.sq_sqrt hD.le, sq_abs]
        linarith
      have hlt : |b₀| < Real.sqrt (b₀ ^ 2 - 4 * c₀) := by
        nlinarith [Real.sqrt_nonneg (b₀ ^ 2 - 4 * c₀), abs_nonneg b₀]
      have hnum : 0 < b₀ + Real.sqrt (b₀ ^ 2 - 4 * c₀) := by
        linarith [neg_abs_le b₀]
      exact div_pos hnum (by linarith)
    · exact absurd hc0 hc
    · have hsq : (Real.sqrt (b₀ ^ 2 - 4 * c₀)) ^ 2 < (-b₀) ^ 2 := by
        rw [Real.sq_sqrt hD.le]
        linarith
      have hlt : Real.sqrt (b₀ ^ 2 - 4 * c₀) < -b₀ := by
        nlinarith [Real.sqrt_nonneg (b₀ ^ 2 - 4 * c₀)]
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)

lemma baseCenterX_lt_baseFirstRoot {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) :
    baseCenterX b₀ c₀ < baseFirstRoot b₀ c₀ := by
  set x₁ := baseFirstRoot b₀ c₀
  set xc := baseCenterX b₀ c₀
  have hx₁_pos := baseFirstRoot_pos h
  have hxc_pos := baseCenterX_pos h
  have hdx : 1 + b₀ * x₁ + c₀ * x₁ ^ 2 < 0 := by
    have h1 : baseF b₀ c₀ x₁ + x₁ * deriv (baseF b₀ c₀) x₁ = 1 + b₀ * x₁ + c₀ * x₁ ^ 2 := by
      rw [deriv_baseF]; dsimp [baseF]; ring
    rw [baseF_baseFirstRoot h, zero_add] at h1
    rw [← h1]
    exact mul_neg_of_pos_of_neg hx₁_pos (deriv_baseF_baseFirstRoot_neg h)
  by_contra hge
  push Not at hge
  have hx₁_lt_or_eq := eq_or_lt_of_le hge
  rcases hx₁_lt_or_eq with heq | hlt
  · rw [heq] at hdx
    linarith [baseCenterX_eq h]
  · rcases lt_trichotomy c₀ 0 with hcneg | rfl | hcpos
    · have hchord2 : (xc - x₁) * 1 + x₁ * (1 + b₀ * xc + c₀ * xc ^ 2) -
          xc * (1 + b₀ * x₁ + c₀ * x₁ ^ 2) = c₀ * x₁ * xc * (xc - x₁) := by ring
      have hpos1 : 0 < (xc - x₁) * 1 + x₁ * (1 + b₀ * xc + c₀ * xc ^ 2) -
          xc * (1 + b₀ * x₁ + c₀ * x₁ ^ 2) := by
        rw [baseCenterX_eq h, mul_zero, add_zero, mul_one]
        nlinarith [mul_neg_of_pos_of_neg hxc_pos hdx]
      have hneg2 : c₀ * x₁ * xc * (xc - x₁) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hcneg hx₁_pos) hxc_pos)
          (sub_pos.2 hlt)
      linarith
    · have hx1' : x₁ = -2 / b₀ := by simp [x₁, baseFirstRoot]
      have hxc' : xc = -1 / b₀ := by simp [xc, baseCenterX]
      rcases h with hlt' | ⟨_, hb⟩ | ⟨hgt', _⟩
      · linarith
      · rw [hx1', hxc'] at hlt
        have hsub : xc - x₁ = 1 / b₀ := by rw [hxc', hx1']; ring
        have hneg : 1 / b₀ < 0 := div_neg_of_pos_of_neg one_pos hb
        linarith
      · linarith
    · have hD : 0 < b₀ ^ 2 - 4 * c₀ := center_disc_pos h hcpos.ne'
      have hsqrt : 0 < Real.sqrt (b₀ ^ 2 - 4 * c₀) := Real.sqrt_pos.2 hD
      have hderiv_xc : b₀ + 2 * c₀ * xc < 0 := by
        have : b₀ + 2 * c₀ * xc = -Real.sqrt (b₀ ^ 2 - 4 * c₀) := by
          dsimp [xc, baseCenterX]
          simp only [hcpos.ne', ↓reduceIte]
          field_simp [hcpos.ne']
          ring
        linarith
      have hpos_x₁ : 1 + b₀ * x₁ + c₀ * x₁ ^ 2 =
          (1 + b₀ * xc + c₀ * xc ^ 2) + (b₀ + 2 * c₀ * xc) * (x₁ - xc) + c₀ * (x₁ - xc) ^ 2 := by
        ring
      rw [hpos_x₁, baseCenterX_eq h, zero_add] at hdx
      have ht1 : 0 < (b₀ + 2 * c₀ * xc) * (x₁ - xc) := mul_pos_of_neg_of_neg hderiv_xc (sub_neg.2 hlt)
      have ht2 : 0 < c₀ * (x₁ - xc) ^ 2 := mul_pos hcpos (sq_pos_of_neg (sub_neg.2 hlt))
      linarith

lemma baseCenter_deriv_x_pos_neg {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) :
    (∀ x ∈ Set.Ico 0 (baseCenterX b₀ c₀), 0 < 1 + b₀ * x + c₀ * x ^ 2) ∧
    (∀ x ∈ Set.Ioc (baseCenterX b₀ c₀) (baseFirstRoot b₀ c₀), 1 + b₀ * x + c₀ * x ^ 2 < 0) := by
  set xc := baseCenterX b₀ c₀
  set x₁ := baseFirstRoot b₀ c₀
  have hxc_pos := baseCenterX_pos h
  have hxc_lt := baseCenterX_lt_baseFirstRoot h
  have hxc_eq := baseCenterX_eq h
  have hg'_xc : b₀ + 2 * c₀ * xc < 0 := by
    dsimp only [xc]
    unfold baseCenterX
    by_cases hc : c₀ = 0
    · rw [hc]
      simp only [mul_zero, zero_mul, add_zero]
      rcases h with hlt | ⟨_, hb⟩ | ⟨hgt, _⟩
      · exact absurd hc hlt.ne
      · exact hb
      · exact absurd hc hgt.ne'
    · simp only [hc, ↓reduceIte]
      have hD : 0 < b₀ ^ 2 - 4 * c₀ := center_disc_pos h hc
      have hsqrt : 0 < Real.sqrt (b₀ ^ 2 - 4 * c₀) := Real.sqrt_pos.2 hD
      have : b₀ + 2 * c₀ * ((b₀ + Real.sqrt (b₀ ^ 2 - 4 * c₀)) / (-2 * c₀)) =
          -Real.sqrt (b₀ ^ 2 - 4 * c₀) := by
        field_simp [hc]; ring
      linarith
  have hx₁_neg : 1 + b₀ * x₁ + c₀ * x₁ ^ 2 < 0 := by
    have h1 : baseF b₀ c₀ x₁ + x₁ * deriv (baseF b₀ c₀) x₁ = 1 + b₀ * x₁ + c₀ * x₁ ^ 2 := by
      rw [deriv_baseF]; dsimp [baseF]; ring
    rw [baseF_baseFirstRoot h, zero_add] at h1
    rw [← h1]
    exact mul_neg_of_pos_of_neg (baseFirstRoot_pos h) (deriv_baseF_baseFirstRoot_neg h)
  have hfactor : ∀ x, 1 + b₀ * x + c₀ * x ^ 2 = (x - xc) * ((b₀ + 2 * c₀ * xc) + c₀ * (x - xc)) := by
    intro x
    linear_combination hxc_eq
  have hlin_neg : ∀ x ∈ Set.Icc 0 x₁, (b₀ + 2 * c₀ * xc) + c₀ * (x - xc) < 0 := by
    have h0 : (b₀ + 2 * c₀ * xc) + c₀ * (0 - xc) < 0 := by
      have := hfactor 0
      simp only [mul_zero, add_zero, zero_sub] at this
      nlinarith
    have h1 : (b₀ + 2 * c₀ * xc) + c₀ * (x₁ - xc) < 0 := by
      have := hfactor x₁
      rw [this] at hx₁_neg
      nlinarith [sub_pos.2 hxc_lt]
    intro x hx
    rcases le_or_gt c₀ 0 with hc | hc
    · nlinarith [hx.1]
    · nlinarith [hx.2]
  constructor
  · intro x hx
    rw [hfactor x]
    exact mul_pos_of_neg_of_neg (sub_neg.2 hx.2) (hlin_neg x ⟨hx.1, hx.2.le.trans hxc_lt.le⟩)
  · intro x hx
    rw [hfactor x]
    exact mul_neg_of_pos_of_neg (sub_pos.2 hx.1) (hlin_neg x ⟨hxc_pos.le.trans hx.1.le, hx.2⟩)

lemma baseCenterVal_pos {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) :
    0 < baseCenterVal b₀ c₀ := by
  unfold baseCenterVal
  exact mul_pos (baseCenterX_pos h)
    (baseF_pos_of_mem_Ico h ⟨(baseCenterX_pos h).le, baseCenterX_lt_baseFirstRoot h⟩)

lemma hasDerivAt_x_mul_baseF (b₀ c₀ x : ℝ) :
    HasDerivAt (fun t => t * baseF b₀ c₀ t) (1 + b₀ * x + c₀ * x ^ 2) x := by
  have h1 : HasDerivAt (fun t => t * baseF b₀ c₀ t)
      (1 * baseF b₀ c₀ x + x * (b₀ / 2 + 2 * c₀ * x / 3)) x :=
    (hasDerivAt_id x).mul (hasDerivAt_baseF b₀ c₀ x)
  exact h1.congr_deriv (by simp [baseF]; ring)

lemma x_mul_baseF_strictMonoOn {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) :
    StrictMonoOn (fun x => x * baseF b₀ c₀ x) (Set.Icc 0 (baseCenterX b₀ c₀)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold baseF; fun_prop) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_x_mul_baseF b₀ c₀ x).deriv]
  exact (baseCenter_deriv_x_pos_neg h).1 x ⟨hx.1.le, hx.2⟩

lemma x_mul_baseF_strictAntiOn {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) :
    StrictAntiOn (fun x => x * baseF b₀ c₀ x) (Set.Icc (baseCenterX b₀ c₀) (baseFirstRoot b₀ c₀)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold baseF; fun_prop) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_x_mul_baseF b₀ c₀ x).deriv]
  exact (baseCenter_deriv_x_pos_neg h).2 x ⟨hx.1, hx.2.le⟩

lemma x_mul_baseF_le_baseCenterVal {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (baseFirstRoot b₀ c₀)) :
    x * baseF b₀ c₀ x ≤ baseCenterVal b₀ c₀ := by
  unfold baseCenterVal
  rcases le_total x (baseCenterX b₀ c₀) with hle | hge
  · exact (x_mul_baseF_strictMonoOn h).monotoneOn ⟨hx.1, hle⟩
      ⟨(baseCenterX_pos h).le, le_rfl⟩ hle
  · exact (x_mul_baseF_strictAntiOn h).antitoneOn
      ⟨le_rfl, (baseCenterX_lt_baseFirstRoot h).le⟩ ⟨hge, hx.2⟩ hge

/-- The canonical base two-saddle loop. -/
def baseLoop (b₀ c₀ : ℝ) : Set (ℝ × ℝ) :=
  ({0} ×ˢ Set.Icc (-1 : ℝ) 1) ∪
    { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ baseFirstRoot b₀ c₀ ∧ p.2 ^ 2 = baseF b₀ c₀ p.1 }

/-- The open interior bounded by `baseLoop b₀ c₀`. -/
def baseInterior (b₀ c₀ : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | 0 < p.1 ∧ p.1 < baseFirstRoot b₀ c₀ ∧ p.2 ^ 2 < baseF b₀ c₀ p.1 }

/-! ## 2. Base normal form reduction -/

/-- Pull back a `CubicPoly` along an affine map `B : ℝ × ℝ → ℝ × ℝ`, producing `H ∘ B`. -/
def CubicPoly.compAffine (H : CubicPoly) (B : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) : CubicPoly :=
  let u := B (0, 0)
  let v := B.linear (1, 0)
  let w := B.linear (0, 1)
  let x₀ := u.1; let y₀ := u.2
  let a := v.1; let d := v.2
  let b := w.1; let e := w.2
  { c00 := H.eval (x₀, y₀)
    c10 := H.c10 * a + H.c01 * d + 2 * H.c20 * x₀ * a + H.c11 * (x₀ * d + y₀ * a) +
      2 * H.c02 * y₀ * d + 3 * H.c30 * x₀ ^ 2 * a +
      H.c21 * (2 * x₀ * a * y₀ + x₀ ^ 2 * d) +
      H.c12 * (a * y₀ ^ 2 + 2 * x₀ * y₀ * d) + 3 * H.c03 * y₀ ^ 2 * d
    c01 := H.c10 * b + H.c01 * e + 2 * H.c20 * x₀ * b + H.c11 * (x₀ * e + y₀ * b) +
      2 * H.c02 * y₀ * e + 3 * H.c30 * x₀ ^ 2 * b +
      H.c21 * (2 * x₀ * b * y₀ + x₀ ^ 2 * e) +
      H.c12 * (b * y₀ ^ 2 + 2 * x₀ * y₀ * e) + 3 * H.c03 * y₀ ^ 2 * e
    c20 := H.c20 * a ^ 2 + H.c11 * a * d + H.c02 * d ^ 2 + 3 * H.c30 * x₀ * a ^ 2 +
      H.c21 * (a ^ 2 * y₀ + 2 * x₀ * a * d) +
      H.c12 * (2 * a * y₀ * d + x₀ * d ^ 2) + 3 * H.c03 * y₀ * d ^ 2
    c11 := 2 * H.c20 * a * b + H.c11 * (a * e + b * d) + 2 * H.c02 * d * e +
      6 * H.c30 * x₀ * a * b +
      H.c21 * (2 * a * b * y₀ + 2 * x₀ * (a * e + b * d)) +
      H.c12 * (2 * y₀ * (a * e + b * d) + 2 * x₀ * d * e) + 6 * H.c03 * y₀ * d * e
    c02 := H.c20 * b ^ 2 + H.c11 * b * e + H.c02 * e ^ 2 + 3 * H.c30 * x₀ * b ^ 2 +
      H.c21 * (b ^ 2 * y₀ + 2 * x₀ * b * e) +
      H.c12 * (2 * b * y₀ * e + x₀ * e ^ 2) + 3 * H.c03 * y₀ * e ^ 2
    c30 := H.c30 * a ^ 3 + H.c21 * a ^ 2 * d + H.c12 * a * d ^ 2 + H.c03 * d ^ 3
    c21 := 3 * H.c30 * a ^ 2 * b + H.c21 * (a ^ 2 * e + 2 * a * b * d) +
      H.c12 * (b * d ^ 2 + 2 * a * d * e) + 3 * H.c03 * d ^ 2 * e
    c12 := 3 * H.c30 * a * b ^ 2 + H.c21 * (2 * a * b * e + b ^ 2 * d) +
      H.c12 * (a * e ^ 2 + 2 * b * d * e) + 3 * H.c03 * d * e ^ 2
    c03 := H.c30 * b ^ 3 + H.c21 * b ^ 2 * e + H.c12 * b * e ^ 2 + H.c03 * e ^ 3 }

lemma CubicPoly.compAffine_eval (H : CubicPoly) (B : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ))
    (p : ℝ × ℝ) :
    (H.compAffine B).eval p = H.eval (B p) := by
  have hp : B p = B (0, 0) + p.1 • B.linear (1, 0) + p.2 • B.linear (0, 1) := by
    have h0 : p = (0, 0) + (p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ))) := by
      ext <;> simp
    conv_lhs => rw [h0, QuadField.affineEquiv_apply_add]
    rw [map_add, map_smul, map_smul, ← add_assoc]
  have h1 : (B p).1 = (B (0, 0)).1 + p.1 * (B.linear (1, 0)).1 + p.2 * (B.linear (0, 1)).1 := by
    rw [hp]; simp [smul_eq_mul]
  have h2 : (B p).2 = (B (0, 0)).2 + p.1 * (B.linear (1, 0)).2 + p.2 * (B.linear (0, 1)).2 := by
    rw [hp]; simp [smul_eq_mul]
  dsimp [CubicPoly.compAffine, CubicPoly.eval]
  rw [h1, h2]
  ring

/-- Scale and shift a `CubicPoly`: `s * H - c₀`. -/
def CubicPoly.scaleSubConst (H : CubicPoly) (s c₀ : ℝ) : CubicPoly where
  c00 := s * H.c00 - c₀
  c10 := s * H.c10
  c01 := s * H.c01
  c20 := s * H.c20
  c11 := s * H.c11
  c02 := s * H.c02
  c30 := s * H.c30
  c21 := s * H.c21
  c12 := s * H.c12
  c03 := s * H.c03

@[simp]
lemma CubicPoly.scaleSubConst_eval (H : CubicPoly) (s c₀ : ℝ) (p : ℝ × ℝ) :
    (H.scaleSubConst s c₀).eval p = s * H.eval p - c₀ := by
  simp [CubicPoly.scaleSubConst, CubicPoly.eval]
  ring

private lemma det2_hamField_eval (H : CubicPoly) (p v : ℝ × ℝ) :
    det2 (H.hamField.eval p) v = H.dx p * v.1 + H.dy p * v.2 := by
  simp [CubicPoly.hamField_eval, det2]
  ring

lemma hamField_pushforward (H : CubicPoly) (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (c c₀ : ℝ) :
    H.hamField.pushforward A c =
      ((H.compAffine A.symm).scaleSubConst
        (c * det2 (A.linear (1, 0)) (A.linear (0, 1))) c₀).hamField := by
  set s : ℝ := c * det2 (A.linear (1, 0)) (A.linear (0, 1))
  set H' : CubicPoly := (H.compAffine A.symm).scaleSubConst s c₀
  refine QuadField.ext_of_eval_eq fun p => ?_
  have hd_H' : HasFDerivAt H'.eval
      (H'.dx p • ContinuousLinearMap.fst ℝ ℝ ℝ + H'.dy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    H'.hasFDerivAt_eval p
  have hd_comp : HasFDerivAt H'.eval
      ((s • (H.dx (A.symm p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        H.dy (A.symm p) • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
        A.symm.linear.toContinuousLinearMap) p := by
    have hfun : H'.eval = fun q => s * H.eval (A.symm q) - c₀ := by
      funext q
      simp [H', CubicPoly.compAffine_eval]
    rw [hfun]
    have hA := QuadField.hasFDerivAt_affineEquiv A.symm p
    have hH := (H.hasFDerivAt_eval (A.symm p)).comp p hA
    exact ((hH.const_smul s).sub_const c₀)
  have huniq := hd_H'.unique hd_comp
  have hdet_eq : ∀ v : ℝ × ℝ,
      det2 ((H.hamField.pushforward A c).eval p) v = det2 (H'.hamField.eval p) v := by
    intro v
    have hv := congrArg (fun f => f v) huniq
    change H'.dx p * v.1 + H'.dy p * v.2 =
        s * (H.dx (A.symm p) * (A.symm.linear v).1 + H.dy (A.symm p) * (A.symm.linear v).2) at hv
    rw [det2_hamField_eval, hv, QuadField.pushforward_eval]
    have h1 : det2 (c • A.linear (H.hamField.eval (A.symm p))) v =
        c * det2 (A.linear (H.hamField.eval (A.symm p))) (A.linear (A.symm.linear v)) := by
      simp [det2, AffineEquiv.linear_symm]; ring
    rw [h1, det2_linearEquiv A.linear, det2_hamField_eval]
    ring
  have h1 := hdet_eq (1, 0)
  have h2 := hdet_eq (0, 1)
  simp only [det2] at h1 h2
  ext <;> linarith

private lemma sq_zero_of_integralCurve_baseCubic {b₀ c₀ : ℝ} {γ : ℝ → ℝ × ℝ} {a b t₀ : ℝ}
    (hode : ∀ t ∈ Set.Icc a b, HasDerivAt γ ((baseCubic b₀ c₀).hamField.eval (γ t)) t)
    (ht₀ : t₀ ∈ Set.Icc a b) (hx0 : (γ t₀).1 = 0) :
    ∀ t ∈ Set.Icc a b, (γ t).1 = 0 := by
  have hcont : ContinuousOn (fun t => (γ t).2) (Set.Icc a b) :=
    ContinuousOn.snd fun t ht => (hode t ht).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.subset_closedBall 0
  set K : ℝ := 4 * max M 0
  have hK : 0 ≤ K := by positivity
  have hbound : ∀ t ∈ Set.Icc a b, 4 * |(γ t).2| ≤ K := by
    intro t ht
    have hm := mem_closedBall_zero_iff.1 (hM ⟨t, ht, rfl⟩)
    rw [Real.norm_eq_abs] at hm
    have : |(γ t).2| ≤ max M 0 := hm.trans (le_max_left M 0)
    dsimp [K]; linarith
  have hsq_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s => (γ s).1 ^ 2) (4 * (γ t).2 * (γ t).1 ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => (γ s).1) (2 * (γ t).1 * (γ t).2) t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hode t ht)).congr_deriv
        (by dsimp; rw [hamField_baseCubic_eval])
    exact (h1.pow 2).congr_deriv (by ring)
  intro t ht
  rcases le_total t₀ t with hle | hge
  · have hcont_f : ContinuousOn (fun s => (γ s).1 ^ 2 * Real.exp (-K * s)) (Set.Icc t₀ t) := by
      refine ContinuousOn.mul ?_ (by fun_prop)
      exact (ContinuousOn.fst fun s (hs : s ∈ Set.Icc t₀ t) =>
        (hode s ⟨ht₀.1.trans hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt).pow 2
    have hdiff_f : DifferentiableOn ℝ (fun s => (γ s).1 ^ 2 * Real.exp (-K * s))
        (interior (Set.Icc t₀ t)) := by
      intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Set.Icc a b := ⟨ht₀.1.trans hs.1.le, hs.2.le.trans ht.2⟩
      have hexp : HasDerivAt (fun x => Real.exp (-K * x)) (Real.exp (-K * s) * (-K)) s :=
        ((hasDerivAt_id s).const_mul (-K)).exp.congr_deriv (by simp)
      exact ((hsq_deriv s hs').mul hexp).differentiableAt.differentiableWithinAt
    have hmono : AntitoneOn (fun s => (γ s).1 ^ 2 * Real.exp (-K * s)) (Set.Icc t₀ t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) hcont_f hdiff_f fun s hs => ?_
      rw [interior_Icc] at hs
      have hs' : s ∈ Set.Icc a b := ⟨ht₀.1.trans hs.1.le, hs.2.le.trans ht.2⟩
      have hexp : HasDerivAt (fun x => Real.exp (-K * x)) (Real.exp (-K * s) * (-K)) s :=
        ((hasDerivAt_id s).const_mul (-K)).exp.congr_deriv (by simp)
      have hd : HasDerivAt (fun x => (γ x).1 ^ 2 * Real.exp (-K * x))
          ((4 * (γ s).2 - K) * (γ s).1 ^ 2 * Real.exp (-K * s)) s :=
        ((hsq_deriv s hs').mul hexp).congr_deriv (by ring)
      rw [hd.deriv]
      have hbd := hbound s hs'
      have hsub : 4 * (γ s).2 - K ≤ 0 := by
        have : 4 * (γ s).2 ≤ 4 * |(γ s).2| := by linarith [le_abs_self (γ s).2]
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hsub (sq_nonneg _)) (Real.exp_pos _).le
    have hle0 := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    dsimp only at hle0
    rw [hx0, zero_pow two_ne_zero, zero_mul] at hle0
    have hnn : 0 ≤ (γ t).1 ^ 2 * Real.exp (-K * t) := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have heq0 : (γ t).1 ^ 2 * Real.exp (-K * t) = 0 := le_antisymm hle0 hnn
    rcases mul_eq_zero.1 heq0 with h1 | h2
    · exact sq_eq_zero_iff.1 h1
    · exact absurd h2 (Real.exp_pos _).ne'
  · have hcont_f : ContinuousOn (fun s => (γ s).1 ^ 2 * Real.exp (K * s)) (Set.Icc t t₀) := by
      refine ContinuousOn.mul ?_ (by fun_prop)
      exact (ContinuousOn.fst fun s (hs : s ∈ Set.Icc t t₀) =>
        (hode s ⟨ht.1.trans hs.1, hs.2.trans ht₀.2⟩).continuousAt.continuousWithinAt).pow 2
    have hdiff_f : DifferentiableOn ℝ (fun s => (γ s).1 ^ 2 * Real.exp (K * s))
        (interior (Set.Icc t t₀)) := by
      intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Set.Icc a b := ⟨ht.1.trans hs.1.le, hs.2.le.trans ht₀.2⟩
      have hexp : HasDerivAt (fun x => Real.exp (K * x)) (Real.exp (K * s) * K) s :=
        ((hasDerivAt_id s).const_mul K).exp.congr_deriv (by simp)
      exact ((hsq_deriv s hs').mul hexp).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn (fun s => (γ s).1 ^ 2 * Real.exp (K * s)) (Set.Icc t t₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t t₀) hcont_f hdiff_f fun s hs => ?_
      rw [interior_Icc] at hs
      have hs' : s ∈ Set.Icc a b := ⟨ht.1.trans hs.1.le, hs.2.le.trans ht₀.2⟩
      have hexp : HasDerivAt (fun x => Real.exp (K * x)) (Real.exp (K * s) * K) s :=
        ((hasDerivAt_id s).const_mul K).exp.congr_deriv (by simp)
      have hd : HasDerivAt (fun x => (γ x).1 ^ 2 * Real.exp (K * x))
          ((4 * (γ s).2 + K) * (γ s).1 ^ 2 * Real.exp (K * s)) s :=
        ((hsq_deriv s hs').mul hexp).congr_deriv (by ring)
      rw [hd.deriv]
      have hbd := hbound s hs'
      have hadd : 0 ≤ 4 * (γ s).2 + K := by
        have : -|(γ s).2| ≤ (γ s).2 := neg_abs_le _
        linarith
      exact mul_nonneg (mul_nonneg hadd (sq_nonneg _)) (Real.exp_pos _).le
    have hle0 := hmono ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
    dsimp only at hle0
    rw [hx0, zero_pow two_ne_zero, zero_mul] at hle0
    have hnn : 0 ≤ (γ t).1 ^ 2 * Real.exp (K * t) := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have heq0 : (γ t).1 ^ 2 * Real.exp (K * t) = 0 := le_antisymm hle0 hnn
    rcases mul_eq_zero.1 heq0 with h1 | h2
    · exact sq_eq_zero_iff.1 h1
    · exact absurd h2 (Real.exp_pos _).ne'

private lemma integralCurve_baseCubic_fst_zero_of_univ {b₀ c₀ : ℝ} {γ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (hode : ∀ t, HasDerivAt γ ((baseCubic b₀ c₀).hamField.eval (γ t)) t)
    (hx0 : (γ t₀).1 = 0) :
    ∀ t, (γ t).1 = 0 := by
  intro t
  exact sq_zero_of_integralCurve_baseCubic (a := min t₀ t) (b := max t₀ t)
    (fun s _ => hode s) ⟨min_le_left _ _, le_max_left _ _⟩ hx0 t ⟨min_le_right _ _, le_max_right _ _⟩

private lemma neg_of_hasDerivAt_zero_neg {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 < 0) (hcrit : ∀ t, f t = 0 → deriv f t < 0) :
    (∀ t > 0, f t < 0) ∧ (∀ t < 0, 0 < f t) := by
  have hpos_gen : ∀ {g : ℝ → ℝ}, Differentiable ℝ g → g 0 = 0 → deriv g 0 < 0 →
      (∀ t, g t = 0 → deriv g t < 0) → ∀ t > 0, g t < 0 := by
    intro g hg hg0 hdg0 hgcrit t ht
    by_contra hge
    push Not at hge
    have h0_lt : ∃ δ > 0, ∀ s ∈ Set.Ioo 0 δ, g s < 0 := by
      have hlim : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (deriv g 0)) :=
        (hasDerivAt_iff_tendsto_slope.1 (hg 0).hasDerivAt).mono_left
          (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hx))
      have hev := (tendsto_order.1 hlim).2 0 hdg0
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hp⟩ := hev
      refine ⟨δ, hδ, fun s hs => ?_⟩
      have hs' := hp (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2) hs.1
      rw [slope_def_field, hg0, sub_zero, sub_zero] at hs'
      rcases div_neg_iff.1 hs' with ⟨_, hden⟩ | ⟨hnum, _⟩
      · linarith [hs.1]
      · exact hnum
    obtain ⟨δ, hδ, hnegδ⟩ := h0_lt
    let S : Set ℝ := { s ∈ Set.Icc 0 t | min (δ / 2) t ≤ s ∧ 0 ≤ g s }
    have hS_ne : S.Nonempty := ⟨t, ⟨ht.le, le_rfl⟩, min_le_right _ _, hge⟩
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_Ici.inter (isClosed_le continuous_const hg.continuous))
    have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ hs => hs.1)
    set t₂ := sInf S
    have ht₂_mem : t₂ ∈ S := hS_compact.sInf_mem hS_ne
    have ht₂_pos : 0 < t₂ := lt_of_lt_of_le (lt_min (half_pos hδ) ht) ht₂_mem.2.1
    have hneg_before : ∀ s ∈ Set.Ioo 0 t₂, g s < 0 := by
      intro s hs
      by_contra hns
      push Not at hns
      rcases le_or_gt s (min (δ / 2) t) with hle | hgt
      · have hs_lt : s < δ := hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
        exact (hnegδ s ⟨hs.1, hs_lt⟩).not_ge hns
      · have hsS : s ∈ S := ⟨⟨hs.1.le, hs.2.le.trans ht₂_mem.1.2⟩, hgt.le, hns⟩
        have := csInf_le hS_compact.bddBelow hsS
        linarith [hs.2]
    have hIoo_mem : Set.Ioo 0 t₂ ∈ 𝓝[<] t₂ := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Set.Ioi 0, Ioi_mem_nhds ht₂_pos, fun s hs => ⟨hs.1, hs.2⟩⟩
    have hgt₂ : g t₂ = 0 := by
      refine le_antisymm ?_ ht₂_mem.2.2
      have hlim : Tendsto g (𝓝[<] t₂) (𝓝 (g t₂)) := hg.continuous.continuousAt.continuousWithinAt
      exact le_of_tendsto hlim (eventually_of_mem hIoo_mem fun s hs => (hneg_before s hs).le)
    have hslope : Tendsto (slope g t₂) (𝓝[<] t₂) (𝓝 (deriv g t₂)) :=
      (hasDerivAt_iff_tendsto_slope.1 (hg t₂).hasDerivAt).mono_left
        (nhdsWithin_mono t₂ fun x (hx : x ∈ Set.Iio t₂) => ne_of_lt hx)
    have hderiv_nonneg : 0 ≤ deriv g t₂ := by
      refine ge_of_tendsto hslope (eventually_of_mem hIoo_mem fun s hs => ?_)
      rw [slope_def_field]
      have hnum : g s - g t₂ < 0 := by rw [hgt₂, sub_zero]; exact hneg_before s hs
      have hden : s - t₂ < 0 := sub_neg.2 hs.2
      exact (div_pos_of_neg_of_neg hnum hden).le
    exact (hgcrit t₂ hgt₂).not_ge hderiv_nonneg
  refine ⟨hpos_gen hf hf0 hdf0 hcrit, fun t ht => ?_⟩
  let g : ℝ → ℝ := fun s => -f (-s)
  have hg : Differentiable ℝ g := fun s => ((hf (-s)).comp s (differentiableAt_id.neg)).neg
  have hdg : ∀ s, deriv g s = deriv f (-s) := by
    intro s
    have h1 : HasDerivAt (fun u => f (-u)) (-deriv f (-s)) s :=
      ((hf (-s)).hasDerivAt.comp s (hasDerivAt_id s).neg).congr_deriv (by ring)
    exact (h1.neg.congr_deriv (by ring)).deriv
  have hg_neg := hpos_gen hg (by simp [g, hf0]) (by simpa [hdg] using hdf0)
    (fun s hs => by
      have hfs : f (-s) = 0 := by dsimp [g] at hs; linarith
      rw [hdg]; exact hcrit (-s) hfs) (-t) (neg_pos.2 ht)
  dsimp [g] at hg_neg
  simp only [neg_neg] at hg_neg
  linarith

private lemma line_orbit_of_baseCubic {b₀ c₀ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hode : ∀ t, HasDerivAt γ ((baseCubic b₀ c₀).hamField.eval (γ t)) t)
    (hne : ∃ t, γ t ≠ γ 0)
    (hbot : Tendsto γ atBot (𝓝 (0, -1)))
    (htop : Tendsto γ atTop (𝓝 (0, 1))) :
    Set.range γ = {0} ×ˢ Set.Ioo (-1 : ℝ) 1 := by
  have hfst_zero : ∀ t, (γ t).1 = 0 := by
    have hev_y : ∀ᶠ t in atTop, (1 / 2 : ℝ) < (γ t).2 :=
      ((continuous_snd.tendsto (0, (1 : ℝ))).comp htop).eventually (Ioi_mem_nhds (by norm_num))
    rw [eventually_atTop] at hev_y
    obtain ⟨T, hT⟩ := hev_y
    have hsq_deriv : ∀ t, HasDerivAt (fun s => (γ s).1 ^ 2) (4 * (γ t).2 * (γ t).1 ^ 2) t := by
      intro t
      have h1 : HasDerivAt (fun s => (γ s).1) (2 * (γ t).1 * (γ t).2) t :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hode t)).congr_deriv
          (by dsimp; rw [hamField_baseCubic_eval])
      exact (h1.pow 2).congr_deriv (by ring)
    have hcont_sq : ContinuousOn (fun s => (γ s).1 ^ 2) (Set.Ici T) :=
      (continuous_fst.comp (continuous_iff_continuousAt.2 fun t => (hode t).continuousAt)).pow 2 |>.continuousOn
    have hdiff_sq : DifferentiableOn ℝ (fun s => (γ s).1 ^ 2) (interior (Set.Ici T)) :=
      fun s _ => (hsq_deriv s).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn (fun s => (γ s).1 ^ 2) (Set.Ici T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici T) hcont_sq hdiff_sq fun s hs => ?_
      rw [interior_Ici] at hs
      rw [(hsq_deriv s).deriv]
      have hy : 0 ≤ (γ s).2 := by linarith [hT s hs.le]
      exact mul_nonneg (mul_nonneg (by positivity) hy) (sq_nonneg _)
    have hlim0 : Tendsto (fun s => (γ s).1 ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s => (γ s).1) atTop (𝓝 0) :=
        (continuous_fst.tendsto (0, (1 : ℝ))).comp htop
      simpa using h1.pow 2
    have hle0 : (γ T).1 ^ 2 ≤ 0 :=
      ge_of_tendsto hlim0 (eventually_atTop.2 ⟨T, fun s hs => hmono self_mem_Ici hs hs⟩)
    have hT0 : (γ T).1 = 0 := sq_eq_zero_iff.1 (le_antisymm hle0 (sq_nonneg _))
    exact integralCurve_baseCubic_fst_zero_of_univ hode hT0
  have hsnd_ne_pm1 : ∀ t, (γ t).2 ≠ 1 ∧ (γ t).2 ≠ -1 := by
    intro t
    constructor <;> intro heq
    · have heq_pt : γ t = (0, 1) := Prod.ext (hfst_zero t) heq
      have hconst : ∀ s, HasDerivAt (fun _ : ℝ => (0, (1 : ℝ)))
          ((baseCubic b₀ c₀).hamField.eval (0, 1)) s := fun s =>
        (hasDerivAt_const s ((0 : ℝ), (1 : ℝ))).congr_deriv (by rw [hamField_baseCubic_eval]; ext <;> norm_num)
      have hsame := quadField_ode_unique_univ hode hconst heq_pt
      rcases hne with ⟨t₁, ht₁⟩
      exact ht₁ (by rw [hsame t₁, hsame 0])
    · have heq_pt : γ t = (0, -1) := Prod.ext (hfst_zero t) heq
      have hconst : ∀ s, HasDerivAt (fun _ : ℝ => (0, (-1 : ℝ)))
          ((baseCubic b₀ c₀).hamField.eval (0, -1)) s := fun s =>
        (hasDerivAt_const s ((0 : ℝ), (-1 : ℝ))).congr_deriv (by rw [hamField_baseCubic_eval]; ext <;> norm_num)
      have hsame := quadField_ode_unique_univ hode hconst heq_pt
      rcases hne with ⟨t₁, ht₁⟩
      exact ht₁ (by rw [hsame t₁, hsame 0])
  have hcont_y : Continuous (fun t => (γ t).2) :=
    continuous_snd.comp (continuous_iff_continuousAt.2 fun t => (hode t).continuousAt)
  have hlim_bot : Tendsto (fun t => (γ t).2) atBot (𝓝 (-1)) :=
    (continuous_snd.tendsto (0, (-1 : ℝ))).comp hbot
  have hlim_top : Tendsto (fun t => (γ t).2) atTop (𝓝 1) :=
    (continuous_snd.tendsto (0, (1 : ℝ))).comp htop
  have hy_in : ∀ t, (γ t).2 ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro t
    constructor
    · by_contra hle
      push Not at hle
      have hlt : (γ t).2 < -1 := lt_of_le_of_ne hle (hsnd_ne_pm1 t).2
      obtain ⟨s, hs⟩ := eventually_atTop.1 (hlim_top.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
      have hts : t ≤ max t s := le_max_left t s
      have h_at_max : -1 < (γ (max t s)).2 := hs (max t s) (le_max_right t s)
      have hmem : (-1 : ℝ) ∈ Set.Icc (γ t).2 (γ (max t s)).2 := ⟨hlt.le, h_at_max.le⟩
      obtain ⟨u, _, hu⟩ := intermediate_value_Icc hts hcont_y.continuousOn hmem
      exact (hsnd_ne_pm1 u).2 hu
    · by_contra hge
      push Not at hge
      have hgt : 1 < (γ t).2 := lt_of_le_of_ne hge (hsnd_ne_pm1 t).1.symm
      obtain ⟨s, hs⟩ := eventually_atBot.1 (hlim_bot.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
      have hst : min t s ≤ t := min_le_left t s
      have h_at_min : (γ (min t s)).2 < 1 := hs (min t s) (min_le_right t s)
      have hmem : (1 : ℝ) ∈ Set.Icc (γ (min t s)).2 (γ t).2 := ⟨h_at_min.le, hgt.le⟩
      obtain ⟨u, _, hu⟩ := intermediate_value_Icc hst hcont_y.continuousOn hmem
      exact (hsnd_ne_pm1 u).1 hu
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨hfst_zero t, hy_in t⟩
  · rintro ⟨hx0, hy⟩
    have hp1 : p = (0, p.2) := Prod.ext hx0 rfl
    rw [hp1]
    obtain ⟨s₁, hs₁⟩ := eventually_atBot.1 (hlim_bot.eventually (Iio_mem_nhds hy.1))
    obtain ⟨s₂, hs₂⟩ := eventually_atTop.1 (hlim_top.eventually (Ioi_mem_nhds hy.2))
    let a := min s₁ s₂
    let b := max s₁ s₂
    have hab : a ≤ b := (min_le_left s₁ s₂).trans (le_max_left s₁ s₂)
    have ha : (γ a).2 < p.2 := hs₁ a (min_le_left _ _)
    have hb : p.2 < (γ b).2 := hs₂ b (le_max_right _ _)
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hcont_y.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨t, Prod.ext (hfst_zero t) ht⟩

private lemma twoSaddleLoop_ham_const {H : CubicPoly} {γ : ℝ → ℝ × ℝ} {p₁ : ℝ × ℝ}
    (hode : ∀ t, HasDerivAt γ (H.hamField.eval (γ t)) t)
    (hbot : Tendsto γ atBot (𝓝 p₁)) :
    ∀ t, H.eval (γ t) = H.eval p₁ := by
  have hconst : ∀ t, H.eval (γ t) = H.eval (γ 0) := by
    have hd : ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (H.eval ∘ γ) 0 t :=
      H.hamField_const_along_integralCurve fun t _ => hode t
    intro t
    exact is_const_of_deriv_eq_zero (fun s => (hd s (mem_univ s)).differentiableAt)
      (fun s => (hd s (mem_univ s)).deriv) t 0
  have hlim : Tendsto (H.eval ∘ γ) atBot (𝓝 (H.eval p₁)) :=
    (H.continuous_eval.tendsto p₁).comp hbot
  have h0 : H.eval (γ 0) = H.eval p₁ := by
    have hconst_tend : Tendsto (fun _ : ℝ => H.eval (γ 0)) atBot (𝓝 (H.eval (γ 0))) := tendsto_const_nhds
    have heq_fn : (H.eval ∘ γ) = fun _ : ℝ => H.eval (γ 0) := funext hconst
    rw [heq_fn] at hlim
    exact tendsto_nhds_unique hconst_tend hlim
  intro t
  rw [hconst t, h0]

private noncomputable def affinePairToAxis (p₁ p₂ : ℝ × ℝ) (hne : p₁ ≠ p₂) :
    AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ) :=
  let m : ℝ × ℝ := ((1 / 2 : ℝ) • (p₁ + p₂))
  let u₂ : ℝ × ℝ := ((1 / 2 : ℝ) • (p₂ - p₁))
  let u₁ : ℝ × ℝ := (-u₂.2, u₂.1)
  let d : ℝ := det2 u₁ u₂
  have hd_eq : d = -(u₂.1 ^ 2 + u₂.2 ^ 2) := by
    dsimp [d, u₁, det2]; ring
  have hd : d ≠ 0 := by
    have hu₂ : u₂ ≠ 0 := by
      intro h0
      apply hne
      have hsub : p₂ - p₁ = 0 := by
        have := congrArg (fun v : ℝ × ℝ => (2 : ℝ) • v) h0
        simpa [u₂, smul_smul] using this
      exact (sub_eq_zero.1 hsub).symm
    have hsum : u₂.1 ^ 2 + u₂.2 ^ 2 ≠ 0 := by
      intro h0
      apply hu₂
      have h1 : u₂.1 ^ 2 = 0 := by nlinarith [sq_nonneg u₂.1, sq_nonneg u₂.2]
      have h2 : u₂.2 ^ 2 = 0 := by nlinarith [sq_nonneg u₂.1, sq_nonneg u₂.2]
      exact Prod.ext (sq_eq_zero_iff.1 h1) (sq_eq_zero_iff.1 h2)
    rw [hd_eq]
    exact neg_ne_zero.2 hsum
  let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun v => v.1 • u₁ + v.2 • u₂
      invFun := fun w => (det2 w u₂ / d, det2 u₁ w / d)
      left_inv := fun v => by
        ext
        · dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          field_simp [hd]
          rw [hd_eq]; dsimp [u₁, det2]; ring
        · dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          field_simp [hd]
          rw [hd_eq]; dsimp [u₁, det2]; ring
      right_inv := fun w => by
        ext
        · dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          field_simp [hd]
          rw [hd_eq]; dsimp [u₁, det2]; ring
        · dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          field_simp [hd]
          rw [hd_eq]; dsimp [u₁, det2]; ring
      map_add' := fun v w => by ext <;> simp <;> ring
      map_smul' := fun c v => by ext <;> simp <;> ring }
  let B : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ) :=
    { toFun := fun v => L v + m
      invFun := fun w => L.symm (w - m)
      left_inv := fun v => by simp
      right_inv := fun w => by simp
      linear := L
      map_vadd' := fun p v => by
        change L (v + p) + m = L v + (L p + m)
        rw [map_add]
        abel }
  B.symm

private lemma affinePairToAxis_apply_left (p₁ p₂ : ℝ × ℝ) (hne : p₁ ≠ p₂) :
    affinePairToAxis p₁ p₂ hne p₁ = (0, -1) := by
  rw [affinePairToAxis, AffineEquiv.symm_apply_eq]
  ext <;> simp [smul_add, smul_sub] <;> ring

private lemma affinePairToAxis_apply_right (p₁ p₂ : ℝ × ℝ) (hne : p₁ ≠ p₂) :
    affinePairToAxis p₁ p₂ hne p₂ = (0, 1) := by
  rw [affinePairToAxis, AffineEquiv.symm_apply_eq]
  ext <;> simp [smul_add, smul_sub] <;> ring

private noncomputable def shearReflectY (σ m : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ) :=
  have hσsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1, σ * (p.2 - m * p.1))
      invFun := fun q => (q.1, σ * q.2 + m * q.1)
      left_inv := fun p => by
        ext
        · rfl
        · dsimp; linear_combination (p.2 - m * p.1) * hσsq
      right_inv := fun q => by
        ext
        · rfl
        · dsimp; linear_combination q.2 * hσsq
      map_add' := fun p q => by ext; simp; simp; ring
      map_smul' := fun c p => by ext; simp; simp; ring }
  L.toAffineEquiv

@[simp] private lemma shearReflectY_apply (σ m : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : ℝ × ℝ) :
    shearReflectY σ m hσ p = (p.1, σ * (p.2 - m * p.1)) := rfl

@[simp] private lemma shearReflectY_symm_apply (σ m : ℝ) (hσ : σ = 1 ∨ σ = -1) (q : ℝ × ℝ) :
    (shearReflectY σ m hσ).symm q = (q.1, σ * q.2 + m * q.1) := rfl

@[simp] private lemma shearReflectY_linear_apply (σ m : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : ℝ × ℝ) :
    (shearReflectY σ m hσ).linear p = (p.1, σ * (p.2 - m * p.1)) := rfl

@[simp] private lemma shearReflectY_symm_linear_apply (σ m : ℝ) (hσ : σ = 1 ∨ σ = -1) (q : ℝ × ℝ) :
    (shearReflectY σ m hσ).symm.linear q = (q.1, σ * q.2 + m * q.1) := rfl

@[simp] private lemma shearReflectY_linear_symm_apply (σ m : ℝ) (hσ : σ = 1 ∨ σ = -1) (q : ℝ × ℝ) :
    (shearReflectY σ m hσ).linear.symm q = (q.1, σ * q.2 + m * q.1) := rfl

private noncomputable def reflectX : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ) :=
  let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (-p.1, p.2)
      invFun := fun q => (-q.1, q.2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun q => by ext <;> simp
      map_add' := fun p q => by ext <;> simp [add_comm]
      map_smul' := fun c p => by ext <;> simp }
  L.toAffineEquiv

@[simp] private lemma reflectX_apply (p : ℝ × ℝ) : reflectX p = (-p.1, p.2) := rfl
@[simp] private lemma reflectX_symm_apply (q : ℝ × ℝ) : reflectX.symm q = (-q.1, q.2) := rfl
@[simp] private lemma reflectX_linear_apply (p : ℝ × ℝ) : reflectX.linear p = (-p.1, p.2) := rfl
@[simp] private lemma reflectX_symm_linear_apply (q : ℝ × ℝ) : reflectX.symm.linear q = (-q.1, q.2) := rfl
@[simp] private lemma reflectX_linear_symm_apply (q : ℝ × ℝ) : reflectX.linear.symm q = (-q.1, q.2) := rfl

private noncomputable def scaleX (s : ℝ) (hs : s ≠ 0) : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ) :=
  let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (s * p.1, p.2)
      invFun := fun q => (q.1 / s, q.2)
      left_inv := fun p => by ext <;> simp [hs]
      right_inv := fun q => by ext <;> simp [mul_div_cancel₀ _ hs]
      map_add' := fun p q => by ext <;> simp; ring
      map_smul' := fun c p => by ext <;> simp; ring }
  L.toAffineEquiv

@[simp] private lemma scaleX_apply (s : ℝ) (hs : s ≠ 0) (p : ℝ × ℝ) :
    scaleX s hs p = (s * p.1, p.2) := rfl
@[simp] private lemma scaleX_symm_apply (s : ℝ) (hs : s ≠ 0) (q : ℝ × ℝ) :
    (scaleX s hs).symm q = (q.1 / s, q.2) := rfl
@[simp] private lemma scaleX_linear_apply (s : ℝ) (hs : s ≠ 0) (p : ℝ × ℝ) :
    (scaleX s hs).linear p = (s * p.1, p.2) := rfl
@[simp] private lemma scaleX_symm_linear_apply (s : ℝ) (hs : s ≠ 0) (q : ℝ × ℝ) :
    (scaleX s hs).symm.linear q = (q.1 / s, q.2) := rfl
@[simp] private lemma scaleX_linear_symm_apply (s : ℝ) (hs : s ≠ 0) (q : ℝ × ℝ) :
    (scaleX s hs).linear.symm q = (q.1 / s, q.2) := rfl

private lemma shearReflectY_to_baseCubic (H₁ : CubicPoly)
    (hc00 : H₁.c00 = 0) (hc01 : H₁.c01 = 0) (hc02 : H₁.c02 = 0)
    (hc03 : H₁.c03 = 0) (hc11 : H₁.c11 = 0) (hc10 : H₁.c10 = -H₁.c12)
    (hlam : H₁.c12 ≠ 0) :
    ∃ (A₂ : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (c₂ b' c' : ℝ) (σ_y : ℝ),
      (σ_y = 1 ∨ σ_y = -1) ∧
      0 < c₂ ∧
      A₂ (0, -1) = (0, -σ_y) ∧
      A₂ (0, 1) = (0, σ_y) ∧
      H₁.hamField.pushforward A₂ c₂ = (baseCubic b' c').hamField := by
  set lam : ℝ := H₁.c12
  set σ_y : ℝ := if 0 < lam then 1 else -1
  have hσ_y : σ_y = 1 ∨ σ_y = -1 := by dsimp [σ_y]; split_ifs <;> simp
  have hσ_sq : σ_y ^ 2 = 1 := by rcases hσ_y with h | h <;> simp [h]
  set m_shear : ℝ := -H₁.c21 / (2 * lam)
  let A₂ := shearReflectY σ_y m_shear hσ_y
  set c₂ : ℝ := |lam|⁻¹
  have hc₂ : 0 < c₂ := inv_pos.2 (abs_pos.2 hlam)
  have hcσ_lam : c₂ * σ_y * lam = 1 := by
    dsimp [c₂, σ_y]
    split_ifs with h
    · rw [abs_of_pos h]; field_simp [h.ne']
    · have hneg : lam < 0 := lt_of_le_of_ne (not_lt.1 h) hlam
      rw [abs_of_neg hneg]; field_simp [hneg.ne]
  have hA2_det : det2 (A₂.linear (1, 0)) (A₂.linear (0, 1)) = σ_y := by
    simp [A₂, det2]
  let H₂ := (H₁.compAffine A₂.symm).scaleSubConst (c₂ * σ_y) 0
  have hpush2 : H₁.hamField.pushforward A₂ c₂ = H₂.hamField := by
    rw [hamField_pushforward H₁ A₂ c₂ 0, hA2_det]
  set b' : ℝ := -2 * H₂.c20
  set c' : ℝ := -3 * H₂.c30
  have hH₂_eq : H₂ = baseCubic b' c' := by
    have hm : 2 * lam * m_shear + H₁.c21 = 0 := by dsimp [m_shear]; field_simp [hlam]; ring
    ext
    · simp [H₂, baseCubic, CubicPoly.scaleSubConst, CubicPoly.compAffine, CubicPoly.eval, A₂, hc00]
    · simp only [H₂, baseCubic, CubicPoly.scaleSubConst, CubicPoly.compAffine, A₂,
        AffineEquiv.linear_symm, shearReflectY_symm_apply, shearReflectY_linear_symm_apply,
        hc01, hc02, hc03, hc11, hc10, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      linear_combination -hcσ_lam
    · simp [H₂, baseCubic, CubicPoly.scaleSubConst, CubicPoly.compAffine, A₂, hc01, hc02, hc03, hc11]
    · simp [baseCubic, b']
    · simp [H₂, baseCubic, CubicPoly.scaleSubConst, CubicPoly.compAffine, A₂, hc02, hc03, hc11]
    · simp [H₂, baseCubic, CubicPoly.scaleSubConst, CubicPoly.compAffine, A₂, hc02, hc03, hc11]
    · simp [baseCubic, c']
    · simp only [H₂, baseCubic, CubicPoly.scaleSubConst, CubicPoly.compAffine, A₂,
        AffineEquiv.linear_symm, shearReflectY_symm_apply, shearReflectY_linear_symm_apply, hc03,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, sub_zero]
      linear_combination c₂ * σ_y ^ 2 * hm
    · simp only [H₂, baseCubic, CubicPoly.scaleSubConst, CubicPoly.compAffine, A₂,
        AffineEquiv.linear_symm, shearReflectY_symm_apply, shearReflectY_linear_symm_apply, hc03,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero]
      linear_combination hcσ_lam + (c₂ * σ_y * lam) * hσ_sq
    · simp [H₂, baseCubic, CubicPoly.scaleSubConst, CubicPoly.compAffine, A₂, hc03]
  refine ⟨A₂, c₂, b', c', σ_y, hσ_y, hc₂, ?_, ?_, ?_⟩
  · simp [A₂]
  · simp [A₂]
  · rw [hpush2, hH₂_eq]

private lemma baseCubic_pushforward_reflectX (b' c' : ℝ) :
    (baseCubic b' c').hamField.pushforward reflectX 1 = (baseCubic (-b') c').hamField := by
  have h1 := hamField_pushforward (baseCubic b' c') reflectX 1 0
  rw [h1]
  congr 1
  have hdet_r : det2 (reflectX.linear (1, 0)) (reflectX.linear (0, 1)) = -1 := by
    simp [det2]
  rw [one_mul, hdet_r]
  ext <;> simp [CubicPoly.scaleSubConst, CubicPoly.compAffine, CubicPoly.eval, baseCubic] <;> ring

private lemma baseCubic_pushforward_scaleX (b'' : ℝ) {s_x : ℝ} (hsx : s_x ≠ 0)
    (hs_eq : b'' / s_x = -2) :
    (baseCubic b'' 0).hamField.pushforward (scaleX s_x hsx) 1 = (baseCubic (-2) 0).hamField := by
  have h1 := hamField_pushforward (baseCubic b'' 0) (scaleX s_x hsx) 1 0
  rw [h1]
  congr 1
  have hdet_s : det2 ((scaleX s_x hsx).linear (1, 0)) ((scaleX s_x hsx).linear (0, 1)) = s_x := by
    simp [det2]
  rw [one_mul, hdet_s]
  ext <;> simp [CubicPoly.scaleSubConst, CubicPoly.compAffine, CubicPoly.eval, baseCubic, hsx]
  have hcalc : s_x * (-b'' / 2 * (s_x ^ 2)⁻¹) = -(b'' / s_x) / 2 := by
    field_simp [hsx]
  rw [hcalc, hs_eq]; norm_num

private lemma base_normal_form_range {b₀ c₀ : ℝ} (hvalid : ValidBaseParams b₀ c₀)
    {γ_f : ℝ → ℝ × ℝ} {t_f : ℝ}
    (hode_f : ∀ t, HasDerivAt γ_f ((baseCubic b₀ c₀).hamField.eval (γ_f t)) t)
    (hpos_f : ∀ t, 0 < (γ_f t).1)
    (hle_f : ∀ t, (γ_f t).1 ≤ baseFirstRoot b₀ c₀)
    (htf : γ_f t_f = (baseFirstRoot b₀ c₀, 0))
    (hbot_f : Tendsto γ_f atBot (𝓝 (0, 1)))
    (htop_f : Tendsto γ_f atTop (𝓝 (0, -1)))
    (hfy_f : ∀ t, (γ_f t).2 ^ 2 = baseF b₀ c₀ (γ_f t).1) :
    {(0, (-1 : ℝ)), (0, 1)} ∪ ({0} ×ˢ Set.Ioo (-1 : ℝ) 1) ∪ Set.range γ_f = baseLoop b₀ c₀ := by
  set x₁ := baseFirstRoot b₀ c₀
  have hx₁_pos := baseFirstRoot_pos hvalid
  let g_y : ℝ → ℝ := fun t => (γ_f (t + t_f)).2
  have hg_diff : Differentiable ℝ g_y := fun t => by
    have h1 : HasDerivAt (fun s => γ_f (s + t_f)) ((baseCubic b₀ c₀).hamField.eval (γ_f (t + t_f))) t :=
      ((hode_f (t + t_f)).scomp t ((hasDerivAt_id t).add_const t_f)).congr_deriv (by simp)
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1).differentiableAt
  have hg_deriv : ∀ t, deriv g_y t = 1 + b₀ * (γ_f (t + t_f)).1 + c₀ * (γ_f (t + t_f)).1 ^ 2 - g_y t ^ 2 := by
    intro t
    have h1 : HasDerivAt (fun s => γ_f (s + t_f)) ((baseCubic b₀ c₀).hamField.eval (γ_f (t + t_f))) t :=
      ((hode_f (t + t_f)).scomp t ((hasDerivAt_id t).add_const t_f)).congr_deriv (by simp)
    have h2 : HasDerivAt g_y (1 + b₀ * (γ_f (t + t_f)).1 + c₀ * (γ_f (t + t_f)).1 ^ 2 - g_y t ^ 2) t :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1).congr_deriv
        (by dsimp [g_y]; rw [hamField_baseCubic_eval])
    exact h2.deriv
  have hx₁_deriv_neg : 1 + b₀ * x₁ + c₀ * x₁ ^ 2 < 0 := by
    have hrel : baseF b₀ c₀ x₁ + x₁ * deriv (baseF b₀ c₀) x₁ = 1 + b₀ * x₁ + c₀ * x₁ ^ 2 := by
      rw [deriv_baseF]; dsimp [baseF]; ring
    rw [baseF_baseFirstRoot hvalid, zero_add] at hrel
    rw [← hrel]
    exact mul_neg_of_pos_of_neg hx₁_pos (deriv_baseF_baseFirstRoot_neg hvalid)
  have hg0 : g_y 0 = 0 := by simp [g_y, htf]
  have hdg0 : deriv g_y 0 < 0 := by
    rw [hg_deriv 0, zero_add, htf, hg0]
    simpa [g_y, htf] using hx₁_deriv_neg
  have hg_crit : ∀ t, g_y t = 0 → deriv g_y t < 0 := by
    intro t ht
    have hf0 : baseF b₀ c₀ (γ_f (t + t_f)).1 = 0 := by
      have := hfy_f (t + t_f)
      change g_y t ^ 2 = _ at this
      rw [ht, zero_pow two_ne_zero] at this
      exact this.symm
    have hx_eq : (γ_f (t + t_f)).1 = x₁ := by
      rcases eq_or_lt_of_le (hle_f (t + t_f)) with heq | hlt
      · exact heq
      · have hpos := baseF_pos_of_mem_Ico hvalid ⟨(hpos_f (t + t_f)).le, hlt⟩
        linarith
    rw [hg_deriv t, hx_eq, ht]
    simpa using hx₁_deriv_neg
  obtain ⟨hy_neg_after, hy_pos_before⟩ := neg_of_hasDerivAt_zero_neg hg_diff hg0 hdg0 hg_crit
  have hrange_eq : {(0, (-1 : ℝ)), (0, 1)} ∪ Set.range γ_f =
      { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ x₁ ∧ p.2 ^ 2 = baseF b₀ c₀ p.1 } := by
    ext p
    constructor
    · rintro ((rfl | rfl) | ⟨t, rfl⟩)
      · exact ⟨le_rfl, hx₁_pos.le, by simp [baseF]⟩
      · exact ⟨le_rfl, hx₁_pos.le, by simp [baseF]⟩
      · exact ⟨(hpos_f t).le, hle_f t, hfy_f t⟩
    · rintro ⟨hx0, hxx1, hpy⟩
      rcases eq_or_lt_of_le hx0 with hx_eq0 | hx_pos
      · have hsq : p.2 ^ 2 = 1 := by rw [hpy, ← hx_eq0]; simp [baseF]
        rcases sq_eq_one_iff.1 hsq with hp2 | hp2
        · left; right; exact Prod.ext hx_eq0.symm hp2
        · left; left; exact Prod.ext hx_eq0.symm hp2
      · rcases eq_or_lt_of_le hxx1 with hx_eq1 | hxx1_lt
        · have hy0 : p.2 = 0 := sq_eq_zero_iff.1 (by rw [hpy, hx_eq1, baseF_baseFirstRoot hvalid])
          right; exact ⟨t_f, by rw [htf]; exact Prod.ext hx_eq1.symm hy0.symm⟩
        · have hcont_x : Continuous (fun t => (γ_f t).1) :=
            continuous_fst.comp (continuous_iff_continuousAt.2 fun t => (hode_f t).continuousAt)
          have hlim_bot : Tendsto (fun t => (γ_f t).1) atBot (𝓝 0) :=
            (continuous_fst.tendsto (0, (1 : ℝ))).comp hbot_f
          have hlim_top : Tendsto (fun t => (γ_f t).1) atTop (𝓝 0) :=
            (continuous_fst.tendsto (0, (-1 : ℝ))).comp htop_f
          rcases le_total 0 p.2 with hp2_pos | hp2_neg
          · obtain ⟨s, hs⟩ := eventually_atBot.1 (hlim_bot.eventually (Iio_mem_nhds hx_pos))
            let a := min s (t_f - 1)
            have hat : a ≤ t_f := (min_le_right _ _).trans (by linarith)
            have ha_lt : (γ_f a).1 < p.1 := hs a (min_le_left _ _)
            have htf_fst : (γ_f t_f).1 = x₁ := by rw [htf]
            obtain ⟨t, ht_mem, ht_x⟩ := intermediate_value_Icc hat hcont_x.continuousOn
              ⟨ha_lt.le, htf_fst ▸ hxx1_lt.le⟩
            dsimp only at ht_x
            have ht_lt : t < t_f := by
              refine lt_of_le_of_ne ht_mem.2 ?_
              intro heq
              rw [heq, htf_fst] at ht_x
              linarith
            have hy_pos : 0 < (γ_f t).2 := by
              simpa [g_y] using hy_pos_before (t - t_f) (sub_neg.2 ht_lt)
            have hy_sq : (γ_f t).2 ^ 2 = p.2 ^ 2 := by rw [hfy_f t, ht_x, hpy]
            have hy_eq : (γ_f t).2 = p.2 := by nlinarith only [hy_pos, hp2_pos, hy_sq]
            right; exact ⟨t, Prod.ext ht_x hy_eq⟩
          · obtain ⟨s, hs⟩ := eventually_atTop.1 (hlim_top.eventually (Iio_mem_nhds hx_pos))
            let b := max s (t_f + 1)
            have htb : t_f ≤ b := (by linarith : t_f ≤ t_f + 1).trans (le_max_right _ _)
            have hb_lt : (γ_f b).1 < p.1 := hs b (le_max_left _ _)
            have htf_fst : (γ_f t_f).1 = x₁ := by rw [htf]
            obtain ⟨t, ht_mem, ht_x⟩ := intermediate_value_Icc' htb hcont_x.continuousOn
              ⟨hb_lt.le, htf_fst ▸ hxx1_lt.le⟩
            dsimp only at ht_x
            have ht_gt : t_f < t := by
              refine lt_of_le_of_ne ht_mem.1 ?_
              intro heq
              rw [← heq, htf_fst] at ht_x
              linarith
            have hy_neg : (γ_f t).2 < 0 := by
              simpa [g_y] using hy_neg_after (t - t_f) (sub_pos.2 ht_gt)
            have hy_sq : (γ_f t).2 ^ 2 = p.2 ^ 2 := by rw [hfy_f t, ht_x, hpy]
            have hy_eq : (γ_f t).2 = p.2 := by nlinarith only [hy_neg, hp2_neg, hy_sq]
            right; exact ⟨t, Prod.ext ht_x hy_eq⟩
  ext p
  simp only [baseLoop, x₁] at hrange_eq ⊢
  constructor
  · rintro (((rfl | rfl) | hline) | hr)
    · left; exact ⟨rfl, by norm_num, by norm_num⟩
    · left; exact ⟨rfl, by norm_num, by norm_num⟩
    · left; exact ⟨hline.1, hline.2.1.le, hline.2.2.le⟩
    · right
      rw [← hrange_eq]
      exact Or.inr hr
  · rintro (⟨hx0, hy⟩ | hr)
    · rcases eq_or_lt_of_le hy.1 with hy1 | hy1
      · left; left; left; exact Prod.ext hx0 hy1.symm
      · rcases eq_or_lt_of_le hy.2 with hy2 | hy2
        · left; left; right; exact Prod.ext hx0 hy2
        · left; right; exact ⟨hx0, hy1, hy2⟩
    · rw [← hrange_eq] at hr
      rcases hr with (rfl | rfl) | hr
      · left; left; left; rfl
      · left; left; right; rfl
      · right; exact hr

theorem base_normal_form (H : CubicPoly) (K : Set (ℝ × ℝ))
    (hK : IsTwoSaddleLoop H.hamField K) :
    ∃ (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (c_time b₀ c₀ : ℝ),
      0 < c_time ∧ ValidBaseParams b₀ c₀ ∧ (c₀ = 0 → b₀ = -2) ∧
      H.hamField.pushforward A c_time = (baseCubic b₀ c₀).hamField ∧
      A '' K = baseLoop b₀ c₀ := by
  rcases hK with ⟨p₁, p₂, C₁₂, C₂₁, hp_ne, hs1, hs2, hh1, hh2, rfl, hcirc⟩
  -- Step 1: H(p₁) = H(p₂)
  have hHp_eq : H.eval p₁ = H.eval p₂ := by
    rcases hh1 with ⟨γ, hode, _, hbot, htop, _⟩
    have hconst := twoSaddleLoop_ham_const hode hbot
    have hlim : Tendsto (H.eval ∘ γ) atTop (𝓝 (H.eval p₂)) :=
      (H.continuous_eval.tendsto p₂).comp htop
    have heq_fn : (H.eval ∘ γ) = fun _ : ℝ => H.eval p₁ := funext hconst
    rw [heq_fn] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  -- Step 2: Map p₁ ↦ (0, -1), p₂ ↦ (0, 1)
  obtain ⟨A₁, hA1_p1, hA1_p2⟩ : ∃ A₁ : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ),
      A₁ p₁ = (0, -1) ∧ A₁ p₂ = (0, 1) :=
    ⟨affinePairToAxis p₁ p₂ hp_ne, affinePairToAxis_apply_left p₁ p₂ hp_ne,
      affinePairToAxis_apply_right p₁ p₂ hp_ne⟩
  have hH1_ex : ∃ H₁ : CubicPoly,
      H.hamField.pushforward A₁ 1 = H₁.hamField ∧ H₁.eval (0, -1) = 0 ∧ H₁.eval (0, 1) = 0 := by
    let s₁ := det2 (A₁.linear (1, 0)) (A₁.linear (0, 1))
    refine ⟨(H.compAffine A₁.symm).scaleSubConst s₁ (s₁ * H.eval p₁), ?_, ?_, ?_⟩
    · simpa [s₁] using hamField_pushforward H A₁ 1 (s₁ * H.eval p₁)
    · simp [CubicPoly.compAffine_eval, ← hA1_p1]
    · simp [CubicPoly.compAffine_eval, ← hA1_p2, hHp_eq]
  rcases hH1_ex with ⟨H₁, hpush1, hH1_p1, hH1_p2⟩
  have hs1' : IsNondegenSaddle H₁.hamField (0, -1) := by
    rw [← hpush1, ← hA1_p1]
    exact (QuadField.isNondegenSaddle_pushforward one_ne_zero).2 hs1
  have hs2' : IsNondegenSaddle H₁.hamField (0, 1) := by
    rw [← hpush1, ← hA1_p2]
    exact (QuadField.isNondegenSaddle_pushforward one_ne_zero).2 hs2
  have hdy_m1 : H₁.dy (0, -1) = 0 := by
    have h := congrArg Prod.fst hs1'.1
    rwa [CubicPoly.hamField_eval] at h
  have hdy_p1 : H₁.dy (0, 1) = 0 := by
    have h := congrArg Prod.fst hs2'.1
    rwa [CubicPoly.hamField_eval] at h
  have hdx_m1 : H₁.dx (0, -1) = 0 := by
    have h := congrArg Prod.snd hs1'.1
    rw [CubicPoly.hamField_eval] at h
    exact neg_eq_zero.1 h
  have hdx_p1 : H₁.dx (0, 1) = 0 := by
    have h := congrArg Prod.snd hs2'.1
    rw [CubicPoly.hamField_eval] at h
    exact neg_eq_zero.1 h
  simp only [CubicPoly.eval, CubicPoly.dx, CubicPoly.dy, mul_zero, add_zero,
    mul_one, mul_neg, neg_sq, one_pow] at hH1_p1 hH1_p2 hdy_m1 hdy_p1 hdx_m1 hdx_p1
  have hc00 : H₁.c00 = 0 := by linarith
  have hc01 : H₁.c01 = 0 := by linarith
  have hc02 : H₁.c02 = 0 := by linarith
  have hc03 : H₁.c03 = 0 := by linarith
  have hc11 : H₁.c11 = 0 := by linarith
  have hc10 : H₁.c10 = -H₁.c12 := by linarith
  have hlam : H₁.c12 ≠ 0 := by
    intro h0
    have hdet0 : Matrix.det (H₁.hamField.jacobian (0, 1)) = 0 := by
      simp [QuadField.jacobian, CubicPoly.hamField, Matrix.det_fin_two, hc02, hc03, hc11, h0]
    linarith [hs2'.2]
  -- Step 3: Shear y and normalize time
  obtain ⟨A₂, c₂, b', c', σ_y, hσ_y, hc₂, hA2_m1, hA2_p1, hpush2⟩ :=
    shearReflectY_to_baseCubic H₁ hc00 hc01 hc02 hc03 hc11 hc10 hlam
  obtain ⟨A₁₂, hA12_def, hpush12⟩ : ∃ A₁₂ : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ),
      A₁₂ = A₁.trans A₂ ∧ H.hamField.pushforward A₁₂ c₂ = (baseCubic b' c').hamField := by
    refine ⟨A₁.trans A₂, rfl, ?_⟩
    rw [← mul_one c₂, ← QuadField.pushforward_comp, hpush1, hpush2]
  -- Track saddles and heteroclinics under A₁₂
  have hD12 : IsHeteroclinicOrbit (baseCubic b' c').hamField (A₁₂ p₁) (A₁₂ p₂) (A₁₂ '' C₁₂) := by
    rw [← hpush12]
    exact (QuadField.isHeteroclinicOrbit_pushforward hc₂).2 hh1
  have hD21 : IsHeteroclinicOrbit (baseCubic b' c').hamField (A₁₂ p₂) (A₁₂ p₁) (A₁₂ '' C₂₁) := by
    rw [← hpush12]
    exact (QuadField.isHeteroclinicOrbit_pushforward hc₂).2 hh2
  have hA12_p : (A₁₂ p₁ = (0, -1) ∧ A₁₂ p₂ = (0, 1)) ∨ (A₁₂ p₁ = (0, 1) ∧ A₁₂ p₂ = (0, -1)) := by
    rw [hA12_def, AffineEquiv.trans_apply, AffineEquiv.trans_apply, hA1_p1, hA1_p2, hA2_m1, hA2_p1]
    rcases hσ_y with rfl | rfl
    · left; norm_num
    · right; norm_num
  have hsplit : ∃ D_ret : Set (ℝ × ℝ),
      IsHeteroclinicOrbit (baseCubic b' c').hamField (0, 1) (0, -1) D_ret ∧
      A₁₂ '' ({p₁, p₂} ∪ C₁₂ ∪ C₂₁) = ({(0, -1), (0, 1)} ∪ ({0} ×ˢ Set.Ioo (-1 : ℝ) 1)) ∪ D_ret := by
    rcases hA12_p with ⟨hp1', hp2'⟩ | ⟨hp1', hp2'⟩
    · rw [hp1', hp2'] at hD12 hD21
      rcases hD12 with ⟨γ_l, hode_l, hne_l, hbot_l, htop_l, hD12_range⟩
      have hline := line_orbit_of_baseCubic hode_l hne_l hbot_l htop_l
      refine ⟨A₁₂ '' C₂₁, hD21, ?_⟩
      simp only [image_union, image_insert_eq, image_singleton, hp1', hp2', hD12_range, hline]
    · rw [hp1', hp2'] at hD12 hD21
      rcases hD21 with ⟨γ_l, hode_l, hne_l, hbot_l, htop_l, hD21_range⟩
      have hline := line_orbit_of_baseCubic hode_l hne_l hbot_l htop_l
      refine ⟨A₁₂ '' C₁₂, hD12, ?_⟩
      simp only [image_union, image_insert_eq, image_singleton, hp1', hp2', hD21_range, hline]
      ext q; simp [or_comm, or_assoc]
  rcases hsplit with ⟨D_ret, ⟨γ_ret, hode_r, hne_r, hbot_r, htop_r, hD_ret_range⟩, hK_img⟩
  -- Check that γ_ret.1 never vanishes
  have hret_x_ne0 : ∀ t, (γ_ret t).1 ≠ 0 := by
    intro t₀ hx0
    have hfst0 := integralCurve_baseCubic_fst_zero_of_univ hode_r hx0
    have hy_ne : ∀ t, (γ_ret t).2 ≠ 1 ∧ (γ_ret t).2 ≠ -1 := by
      intro t
      constructor <;> intro heq
      · have hpt : γ_ret t = (0, 1) := Prod.ext (hfst0 t) heq
        have hconst : ∀ s, HasDerivAt (fun _ : ℝ => (0, (1 : ℝ)))
            ((baseCubic b' c').hamField.eval (0, 1)) s := fun s =>
          (hasDerivAt_const s ((0 : ℝ), (1 : ℝ))).congr_deriv (by rw [hamField_baseCubic_eval]; ext <;> norm_num)
        have hsame := quadField_ode_unique_univ hode_r hconst hpt
        rcases hne_r with ⟨t₁, ht₁⟩
        exact ht₁ (by rw [hsame t₁, hsame 0])
      · have hpt : γ_ret t = (0, -1) := Prod.ext (hfst0 t) heq
        have hconst : ∀ s, HasDerivAt (fun _ : ℝ => (0, (-1 : ℝ)))
            ((baseCubic b' c').hamField.eval (0, -1)) s := fun s =>
          (hasDerivAt_const s ((0 : ℝ), (-1 : ℝ))).congr_deriv (by rw [hamField_baseCubic_eval]; ext <;> norm_num)
        have hsame := quadField_ode_unique_univ hode_r hconst hpt
        rcases hne_r with ⟨t₁, ht₁⟩
        exact ht₁ (by rw [hsame t₁, hsame 0])
    have hcont_y : Continuous (fun t => (γ_ret t).2) :=
      continuous_snd.comp (continuous_iff_continuousAt.2 fun t => (hode_r t).continuousAt)
    have hlim_bot : Tendsto (fun t => (γ_ret t).2) atBot (𝓝 1) :=
      (continuous_snd.tendsto (0, (1 : ℝ))).comp hbot_r
    have hlim_top : Tendsto (fun t => (γ_ret t).2) atTop (𝓝 (-1)) :=
      (continuous_snd.tendsto (0, (-1 : ℝ))).comp htop_r
    obtain ⟨s₁, hs₁⟩ := eventually_atBot.1 (hlim_bot.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    obtain ⟨s₂, hs₂⟩ := eventually_atTop.1 (hlim_top.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
    have hy_in : ∀ t, (γ_ret t).2 ∈ Set.Ioo (-1 : ℝ) 1 := by
      intro t
      constructor
      · by_contra hle
        push Not at hle
        have hlt : (γ_ret t).2 < -1 := lt_of_le_of_ne hle (hy_ne t).2
        have hts : min t s₁ ≤ t := min_le_left t s₁
        have h_min : -1 < (γ_ret (min t s₁)).2 := by linarith [hs₁ (min t s₁) (min_le_right t s₁)]
        obtain ⟨u, _, hu⟩ := intermediate_value_Icc' hts hcont_y.continuousOn ⟨hlt.le, h_min.le⟩
        exact (hy_ne u).2 hu
      · by_contra hge
        push Not at hge
        have hgt : 1 < (γ_ret t).2 := lt_of_le_of_ne hge (hy_ne t).1.symm
        have hts : t ≤ max t s₂ := le_max_left t s₂
        have h_max : (γ_ret (max t s₂)).2 < 1 := by linarith [hs₂ (max t s₂) (le_max_right t s₂)]
        obtain ⟨u, _, hu⟩ := intermediate_value_Icc' hts hcont_y.continuousOn ⟨h_max.le, hgt.le⟩
        exact (hy_ne u).1 hu
    have hy_mono : StrictMono (fun t => (γ_ret t).2) := by
      refine strictMono_of_deriv_pos fun t => ?_
      have hd : HasDerivAt (fun s => (γ_ret s).2) (1 - (γ_ret t).2 ^ 2) t :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hode_r t)).congr_deriv
          (by dsimp; rw [hamField_baseCubic_eval, hfst0 t]; ring)
      rw [hd.deriv]
      have hy := hy_in t
      nlinarith only [hy.1, hy.2]
    let a := min s₁ s₂ - 1
    let b := max s₁ s₂ + 1
    have hab : a < b := by linarith [min_le_left s₁ s₂, le_max_left s₁ s₂]
    have ha : 0 < (γ_ret a).2 := hs₁ a (by linarith [min_le_left s₁ s₂])
    have hb : (γ_ret b).2 < 0 := hs₂ b (by linarith [le_max_right s₁ s₂])
    have hlt := hy_mono hab
    linarith
  -- γ_ret.1 has constant sign
  have hcont_x : Continuous (fun t => (γ_ret t).1) :=
    continuous_fst.comp (continuous_iff_continuousAt.2 fun t => (hode_r t).continuousAt)
  have hret_sign : (∀ t, 0 < (γ_ret t).1) ∨ (∀ t, (γ_ret t).1 < 0) := by
    rcases lt_or_gt_of_ne (hret_x_ne0 0) with hneg0 | hpos0
    · right
      intro t
      by_contra hge
      push Not at hge
      have hpos : 0 < (γ_ret t).1 := lt_of_le_of_ne hge (hret_x_ne0 t).symm
      rcases le_total 0 t with ht | ht
      · obtain ⟨u, _, hu⟩ := intermediate_value_Icc ht hcont_x.continuousOn ⟨hneg0.le, hpos.le⟩
        exact hret_x_ne0 u hu
      · obtain ⟨u, _, hu⟩ := intermediate_value_Icc' ht hcont_x.continuousOn ⟨hneg0.le, hpos.le⟩
        exact hret_x_ne0 u hu
    · left
      intro t
      by_contra hle
      push Not at hle
      have hneg : (γ_ret t).1 < 0 := lt_of_le_of_ne hle (hret_x_ne0 t)
      rcases le_total 0 t with ht | ht
      · obtain ⟨u, _, hu⟩ := intermediate_value_Icc' ht hcont_x.continuousOn ⟨hneg.le, hpos0.le⟩
        exact hret_x_ne0 u hu
      · obtain ⟨u, _, hu⟩ := intermediate_value_Icc ht hcont_x.continuousOn ⟨hneg.le, hpos0.le⟩
        exact hret_x_ne0 u hu
  -- Step 4: Reflect x if needed so γ_ret.1 > 0
  have hpos_step : ∃ (A₁₂₃ : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (c₃ b'' c'' : ℝ)
      (γ_r : ℝ → ℝ × ℝ),
      0 < c₃ ∧
      H.hamField.pushforward A₁₂₃ c₃ = (baseCubic b'' c'').hamField ∧
      A₁₂₃ '' ({p₁, p₂} ∪ C₁₂ ∪ C₂₁) =
        ({(0, -1), (0, 1)} ∪ ({0} ×ˢ Set.Ioo (-1 : ℝ) 1)) ∪ Set.range γ_r ∧
      (∀ t, HasDerivAt γ_r ((baseCubic b'' c'').hamField.eval (γ_r t)) t) ∧
      (∃ t, γ_r t ≠ γ_r 0) ∧
      Tendsto γ_r atBot (𝓝 (0, 1)) ∧
      Tendsto γ_r atTop (𝓝 (0, -1)) ∧
      (∀ t, 0 < (γ_r t).1) := by
    rcases hret_sign with hpos | hneg
    · exact ⟨A₁₂, c₂, b', c', γ_ret, hc₂, hpush12, by rw [hK_img, hD_ret_range],
        hode_r, hne_r, hbot_r, htop_r, hpos⟩
    · refine ⟨A₁₂.trans reflectX, c₂, -b', c', fun t => reflectX (γ_ret t), hc₂, ?_, ?_,
        ?_, ?_, ?_, ?_, fun t => by simp [hneg t]⟩
      · rw [← one_mul c₂, ← QuadField.pushforward_comp, hpush12, baseCubic_pushforward_reflectX]
      · rw [AffineEquiv.coe_trans, Set.image_comp, hK_img, hD_ret_range]
        have hfix : reflectX '' ({(0, (-1 : ℝ)), (0, 1)} ∪ ({0} ×ˢ Set.Ioo (-1 : ℝ) 1)) =
            {(0, -1), (0, 1)} ∪ ({0} ×ˢ Set.Ioo (-1 : ℝ) 1) := by
          ext q
          constructor
          · rintro ⟨p, hp, rfl⟩
            rcases hp with (rfl | rfl) | ⟨hx0, hy⟩
            · left; left; simp
            · left; right; simp
            · right; exact ⟨by simpa using neg_eq_zero.2 hx0, hy⟩
          · intro hq
            refine ⟨reflectX q, ?_, by simp⟩
            rcases hq with (rfl | rfl) | ⟨hx0, hy⟩
            · left; left; simp
            · left; right; simp
            · right; exact ⟨by simpa using neg_eq_zero.2 hx0, hy⟩
        rw [Set.image_union, hfix, ← Set.range_comp]
        rfl
      · intro t
        have hA := QuadField.hasFDerivAt_affineEquiv reflectX (γ_ret t)
        refine (hA.comp_hasDerivAt t (hode_r t)).congr_deriv ?_
        dsimp; rw [hamField_baseCubic_eval, hamField_baseCubic_eval]
        ext <;> simp
      · rcases hne_r with ⟨t, ht⟩
        exact ⟨t, fun heq => ht (reflectX.injective heq)⟩
      · simpa only [Function.comp_def, AffineEquiv.coe_toContinuousAffineEquiv, reflectX_apply, neg_zero] using
          (reflectX.toContinuousAffineEquiv.continuous.tendsto ((0, 1) : ℝ × ℝ)).comp hbot_r
      · simpa only [Function.comp_def, AffineEquiv.coe_toContinuousAffineEquiv, reflectX_apply, neg_zero] using
          (reflectX.toContinuousAffineEquiv.continuous.tendsto ((0, -1) : ℝ × ℝ)).comp htop_r
  rcases hpos_step with ⟨A₃, c₃, b'', c'', γ_r, hc₃, hpush3, hK_img3, hode3, hne3, hbot3, htop3, hpos3⟩
  -- Step 5: Analyze γ_r to get x₁ > 0, ValidBaseParams b'' c'', and scale if c'' = 0
  have hham_zero3 : ∀ t, (baseCubic b'' c'').eval (γ_r t) = 0 := by
    have := twoSaddleLoop_ham_const hode3 hbot3
    simpa [baseCubic_eval, baseF] using this
  have hcont_x3 : Continuous (fun t => (γ_r t).1) :=
    continuous_fst.comp (continuous_iff_continuousAt.2 fun t => (hode3 t).continuousAt)
  have hlim_bot_x : Tendsto (fun t => (γ_r t).1) atBot (𝓝 0) :=
    (continuous_fst.tendsto (0, (1 : ℝ))).comp hbot3
  have hlim_top_x : Tendsto (fun t => (γ_r t).1) atTop (𝓝 0) :=
    (continuous_fst.tendsto (0, (-1 : ℝ))).comp htop3
  have hmax_ex : ∃ t_max : ℝ, ∀ t : ℝ, (γ_r t).1 ≤ (γ_r t_max).1 := by
    set x0 := (γ_r 0).1
    have hx0 : 0 < x0 := hpos3 0
    obtain ⟨R₁, hR₁⟩ := eventually_atBot.1 (hlim_bot_x.eventually (Iio_mem_nhds (half_pos hx0)))
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 (hlim_top_x.eventually (Iio_mem_nhds (half_pos hx0)))
    let a := min (min R₁ 0) (min R₂ 0)
    let b := max (max R₁ 0) (max R₂ 0)
    have ha0 : a ≤ 0 := (min_le_left _ _).trans (min_le_right _ _)
    have h0b : 0 ≤ b := (le_max_right _ _).trans (le_max_left _ _)
    have hne_Icc : (Set.Icc a b).Nonempty := ⟨0, ha0, h0b⟩
    obtain ⟨t_max, _, ht_max_max⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hcont_x3.continuousOn
    refine ⟨t_max, fun t => ?_⟩
    by_cases ht : t ∈ Set.Icc a b
    · exact ht_max_max ht
    · have h0_le : x0 ≤ (γ_r t_max).1 := ht_max_max ⟨ha0, h0b⟩
      rcases not_and_or.1 ht with hlt | hgt
      · have htR1 : t ≤ R₁ := by linarith [min_le_left R₁ 0, min_le_left (min R₁ 0) (min R₂ 0)]
        have := hR₁ t htR1
        linarith
      · have htR2 : R₂ ≤ t := by linarith [le_max_left R₂ 0, le_max_right (max R₁ 0) (max R₂ 0)]
        have := hR₂ t htR2
        linarith
  rcases hmax_ex with ⟨t_max, ht_max_max⟩
  set x₁ := (γ_r t_max).1
  have hx₁_pos : 0 < x₁ := hpos3 t_max
  have hx₁_y0 : (γ_r t_max).2 = 0 := by
    have hd_max : HasDerivAt (fun t => (γ_r t).1) (2 * (γ_r t_max).1 * (γ_r t_max).2) t_max :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t_max (hode3 t_max)).congr_deriv
        (by dsimp; rw [hamField_baseCubic_eval])
    have hisMax : IsLocalMax (fun t => (γ_r t).1) t_max :=
      Filter.Eventually.of_forall ht_max_max
    have h0 : 2 * x₁ * (γ_r t_max).2 = 0 := by
      rw [← hd_max.deriv]
      exact hisMax.deriv_eq_zero
    rcases mul_eq_zero.1 h0 with h2x | hy
    · linarith
    · exact hy
  have hbaseF_x₁ : baseF b'' c'' x₁ = 0 := by
    have h0 := hham_zero3 t_max
    rw [baseCubic_eval, hx₁_y0, zero_pow two_ne_zero, zero_sub, mul_neg, neg_eq_zero] at h0
    rcases mul_eq_zero.1 h0 with hx | hf
    · linarith
    · exact hf
  have hbaseF_Ico_pos : ∀ x ∈ Set.Ico 0 x₁, 0 < baseF b'' c'' x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simp [baseF]
    · have hreach : ∃ t, (γ_r t).1 = x := by
        obtain ⟨s, hs⟩ := eventually_atTop.1 (hlim_top_x.eventually (Iio_mem_nhds hx_pos))
        let u := max t_max s
        have htu : t_max ≤ u := le_max_left _ _
        have hsu : (γ_r u).1 < x := hs u (le_max_right _ _)
        obtain ⟨t, _, ht⟩ := intermediate_value_Icc' htu hcont_x3.continuousOn ⟨hsu.le, hx.2.le⟩
        exact ⟨t, ht⟩
      rcases hreach with ⟨t, ht⟩
      have h0 := hham_zero3 t
      rw [baseCubic_eval] at h0
      have hfy : (γ_r t).2 ^ 2 = baseF b'' c'' x := by
        rcases mul_eq_zero.1 h0 with hx0 | hsub
        · exact absurd hx0 (hpos3 t).ne'
        · rw [ht] at hsub; linarith
      have hnn : 0 ≤ baseF b'' c'' x := hfy ▸ sq_nonneg _
      refine lt_of_le_of_ne hnn ?_
      intro hf0
      have hyt0 : (γ_r t).2 = 0 := sq_eq_zero_iff.1 (by rw [hfy, ← hf0])
      have hnn_all : ∀ z ∈ Set.Ioo 0 x₁, 0 ≤ baseF b'' c'' z := by
        intro z hz
        obtain ⟨s, hs⟩ := eventually_atTop.1 (hlim_top_x.eventually (Iio_mem_nhds hz.1))
        let u := max t_max s
        obtain ⟨t', _, ht'⟩ := intermediate_value_Icc' (le_max_left t_max s) hcont_x3.continuousOn
          ⟨(hs u (le_max_right _ _)).le, hz.2.le⟩
        have h0' := hham_zero3 t'
        rw [baseCubic_eval] at h0'
        rcases mul_eq_zero.1 h0' with hx0' | hsub'
        · exact absurd hx0' (hpos3 t').ne'
        · dsimp only at ht'
          have : (γ_r t').2 ^ 2 = baseF b'' c'' z := by rw [ht'] at hsub'; linarith
          rw [← this]; exact sq_nonneg _
      have hlocmin : IsLocalMin (baseF b'' c'') x := by
        have hmem : Set.Ioo 0 x₁ ∈ 𝓝 x := Ioo_mem_nhds hx_pos hx.2
        filter_upwards [hmem] with z hz
        rw [← hf0]
        exact hnn_all z hz
      have hderiv0 : deriv (baseF b'' c'') x = 0 := hlocmin.deriv_eq_zero
      have heq_eval : (baseCubic b'' c'').hamField.eval (x, 0) = 0 := by
        rw [hamField_baseCubic_eval]
        ext
        · simp
        · dsimp
          have hrel : 1 + b'' * x + c'' * x ^ 2 = baseF b'' c'' x + x * deriv (baseF b'' c'') x := by
            rw [deriv_baseF]; dsimp [baseF]; ring
          rw [hrel, ← hf0, hderiv0]; ring
      have hconst : ∀ s, HasDerivAt (fun _ : ℝ => (x, (0 : ℝ)))
          ((baseCubic b'' c'').hamField.eval (x, 0)) s := fun s =>
        (hasDerivAt_const s ((x : ℝ), (0 : ℝ))).congr_deriv heq_eval.symm
      have hpt : γ_r t = (x, 0) := Prod.ext ht hyt0
      have hsame := quadField_ode_unique_univ hode3 hconst hpt
      rcases hne3 with ⟨t₁, ht₁⟩
      exact ht₁ (by rw [hsame t₁, hsame 0])
  have hderiv_x₁_neg : deriv (baseF b'' c'') x₁ < 0 := by
    have hle0 : deriv (baseF b'' c'') x₁ ≤ 0 := by
      have hlim : Tendsto (slope (baseF b'' c'') x₁) (𝓝[<] x₁) (𝓝 (deriv (baseF b'' c'') x₁)) :=
        (hasDerivAt_iff_tendsto_slope.1 (by
          rw [deriv_baseF]
          exact hasDerivAt_baseF b'' c'' x₁)).mono_left
          (nhdsWithin_mono x₁ fun x (hx : x ∈ Set.Iio x₁) => ne_of_lt hx)
      have hmem : Set.Ioo 0 x₁ ∈ 𝓝[<] x₁ := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Set.Ioi 0, Ioi_mem_nhds hx₁_pos, fun _ h => ⟨h.1, h.2⟩⟩
      refine le_of_tendsto hlim (eventually_of_mem hmem fun x hx => ?_)
      rw [slope_def_field]
      have hpos := hbaseF_Ico_pos x ⟨hx.1.le, hx.2⟩
      rw [hbaseF_x₁, sub_zero]
      exact (div_neg_of_pos_of_neg hpos (sub_neg.2 hx.2)).le
    refine lt_of_le_of_ne hle0 ?_
    intro hderiv0
    have heq_eval : (baseCubic b'' c'').hamField.eval (x₁, 0) = 0 := by
      rw [hamField_baseCubic_eval]
      ext
      · simp
      · dsimp
        have hrel : 1 + b'' * x₁ + c'' * x₁ ^ 2 = baseF b'' c'' x₁ + x₁ * deriv (baseF b'' c'') x₁ := by
          rw [deriv_baseF]; dsimp [baseF]; ring
        rw [hrel, hbaseF_x₁, hderiv0]; ring
    have hconst : ∀ s, HasDerivAt (fun _ : ℝ => (x₁, (0 : ℝ)))
        ((baseCubic b'' c'').hamField.eval (x₁, 0)) s := fun s =>
      (hasDerivAt_const s ((x₁ : ℝ), (0 : ℝ))).congr_deriv heq_eval.symm
    have hpt : γ_r t_max = (x₁, 0) := Prod.ext rfl hx₁_y0
    have hsame := quadField_ode_unique_univ hode3 hconst hpt
    rcases hne3 with ⟨t₁, ht₁⟩
    exact ht₁ (by rw [hsame t₁, hsame 0])
  have hvalid'' : ValidBaseParams b'' c'' :=
    (validBaseParams_iff b'' c'').2 ⟨x₁, hx₁_pos, hbaseF_Ico_pos, hbaseF_x₁, hderiv_x₁_neg⟩
  -- Step 6: Rescale x if c'' = 0 so that c₀ = 0 → b₀ = -2
  have hx₁_eq : x₁ = baseFirstRoot b'' c'' :=
    eq_baseFirstRoot_of_spec hvalid'' hx₁_pos hbaseF_Ico_pos hbaseF_x₁
  have hfy'' : ∀ t, (γ_r t).2 ^ 2 = baseF b'' c'' (γ_r t).1 := by
    intro t
    have h0 := hham_zero3 t
    rw [baseCubic_eval] at h0
    rcases mul_eq_zero.1 h0 with hx0 | hsub
    · exact absurd hx0 (hpos3 t).ne'
    · linarith
  by_cases hc'' : c'' = 0
  · subst hc''
    have hb''_neg : b'' < 0 := by
      rcases hvalid'' with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
      · linarith
      · exact h2
      · linarith
    set s_x : ℝ := -b'' / 2
    have hsx_pos : 0 < s_x := by dsimp [s_x]; linarith
    let Ax := scaleX s_x hsx_pos.ne'
    have hs_eq : b'' / s_x = -2 := by dsimp [s_x]; field_simp [hb''_neg.ne]
    have hvalid_f : ValidBaseParams (-2) 0 := Or.inr (Or.inl ⟨rfl, by norm_num⟩)
    have hpush_f : H.hamField.pushforward (A₃.trans Ax) c₃ = (baseCubic (-2) 0).hamField := by
      rw [← one_mul c₃, ← QuadField.pushforward_comp, hpush3,
        baseCubic_pushforward_scaleX b'' hsx_pos.ne' hs_eq]
    have hode_f : ∀ t, HasDerivAt (fun s => Ax (γ_r s)) ((baseCubic (-2) 0).hamField.eval (Ax (γ_r t))) t := by
      intro t
      have hA := QuadField.hasFDerivAt_affineEquiv Ax (γ_r t)
      refine (hA.comp_hasDerivAt t (hode3 t)).congr_deriv ?_
      dsimp; rw [hamField_baseCubic_eval, hamField_baseCubic_eval]
      ext <;> simp [Ax]
      · ring
      · have hb_eq : -2 * (s_x * (γ_r t).1) = b'' * (γ_r t).1 := by
          dsimp [s_x]; ring
        linarith
    have hpos_f : ∀ t, 0 < (Ax (γ_r t)).1 := fun t => by simp [Ax]; exact mul_pos hsx_pos (hpos3 t)
    have hle_f : ∀ t, (Ax (γ_r t)).1 ≤ baseFirstRoot (-2) 0 := fun t => by
      have hroot_eq : baseFirstRoot (-2 : ℝ) 0 = 1 := by simp [baseFirstRoot]
      rw [hroot_eq]
      have hx1_val : x₁ = -2 / b'' := by rw [hx₁_eq]; simp [baseFirstRoot]
      have hle : (γ_r t).1 ≤ -2 / b'' := by rw [← hx1_val]; exact ht_max_max t
      simp only [Ax, scaleX_apply]
      calc s_x * (γ_r t).1 ≤ s_x * (-2 / b'') := mul_le_mul_of_nonneg_left hle hsx_pos.le
        _ = 1 := by dsimp [s_x]; field_simp [hb''_neg.ne]
    have htf : Ax (γ_r t_max) = (baseFirstRoot (-2) 0, 0) := by
      have hroot_eq : baseFirstRoot (-2 : ℝ) 0 = 1 := by simp [baseFirstRoot]
      rw [hroot_eq]
      have hx1_val : x₁ = -2 / b'' := by rw [hx₁_eq]; simp [baseFirstRoot]
      ext
      · simp only [Ax, scaleX_apply]
        change (γ_r t_max).1 = -2 / b'' at hx1_val
        rw [hx1_val]; dsimp [s_x]; field_simp [hb''_neg.ne]
      · simp [Ax, hx₁_y0]
    have hbot_f : Tendsto (fun t => Ax (γ_r t)) atBot (𝓝 (0, 1)) := by
      have h01 : Ax.toContinuousAffineEquiv (0, (1 : ℝ)) = (0, 1) := by simp [Ax]
      have hcomp := (Ax.toContinuousAffineEquiv.continuous.tendsto (0, (1 : ℝ))).comp hbot3
      rwa [h01] at hcomp
    have htop_f : Tendsto (fun t => Ax (γ_r t)) atTop (𝓝 (0, -1)) := by
      have h01 : Ax.toContinuousAffineEquiv (0, (-1 : ℝ)) = (0, -1) := by simp [Ax]
      have hcomp := (Ax.toContinuousAffineEquiv.continuous.tendsto (0, (-1 : ℝ))).comp htop3
      rwa [h01] at hcomp
    have hfy_f : ∀ t, (Ax (γ_r t)).2 ^ 2 = baseF (-2) 0 (Ax (γ_r t)).1 := fun t => by
      simp only [Ax, scaleX_apply, baseF, zero_mul, zero_div, add_zero]
      rw [hfy'' t]
      simp only [baseF, zero_mul, zero_div, add_zero]
      dsimp [s_x]
      ring
    refine ⟨A₃.trans Ax, c₃, -2, 0, hc₃, hvalid_f, fun _ => rfl, hpush_f, ?_⟩
    rw [AffineEquiv.coe_trans, Set.image_comp, hK_img3]
    have hfix : Ax '' ({(0, (-1 : ℝ)), (0, 1)} ∪ ({0} ×ˢ Set.Ioo (-1 : ℝ) 1)) =
        {(0, -1), (0, 1)} ∪ ({0} ×ˢ Set.Ioo (-1 : ℝ) 1) := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        rcases hp with (rfl | rfl) | ⟨hx0, hy⟩
        · left; left; simp [Ax]
        · left; right; simp [Ax]
        · right
          rw [Set.mem_singleton_iff] at hx0
          exact ⟨by simp [Ax, hx0], hy⟩
      · intro hq
        refine ⟨Ax.symm q, ?_, Ax.apply_symm_apply q⟩
        rcases hq with (rfl | rfl) | ⟨hx0, hy⟩
        · left; left; simp [Ax]
        · left; right; simp [Ax]
        · right
          rw [Set.mem_singleton_iff] at hx0
          exact ⟨by simp [Ax, hx0], hy⟩
    rw [Set.image_union, hfix, ← Set.range_comp]
    exact base_normal_form_range hvalid_f hode_f hpos_f hle_f htf hbot_f htop_f hfy_f
  · refine ⟨A₃, c₃, b'', c'', hc₃, hvalid'', fun h => absurd h hc'', hpush3, ?_⟩
    rw [hK_img3]
    exact base_normal_form_range hvalid'' hode3 hpos3 (fun t => hx₁_eq ▸ ht_max_max t)
      (Prod.ext hx₁_eq hx₁_y0) hbot3 htop3 hfy''

/-! ## 3. Explicit geometry of `baseLoop` without the Jordan Curve Theorem -/

private lemma quadField_lipschitzOn_closedBall (X : QuadField) (R : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K X.eval (Metric.closedBall 0 R) := by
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
              (|X.p01| + |X.p11| * |p.1| + 2 * |X.p02| * |p.2|)) * ‖v‖ := by nlinarith
          refine h'.trans ?_; gcongr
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
              (|X.q01| + |X.q11| * |p.1| + 2 * |X.q02| * |p.2|)) * ‖v‖ := by nlinarith
          refine h'.trans ?_; gcongr
      _ ≤ M * ‖v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
          dsimp [M]
          linarith [abs_nonneg X.p10, abs_nonneg X.p01, abs_nonneg X.p20, abs_nonneg X.p11,
            abs_nonneg X.p02, abs_nonneg X.q10, abs_nonneg X.q01, abs_nonneg X.q20,
            abs_nonneg X.q11, abs_nonneg X.q02,
            mul_nonneg (abs_nonneg X.p20) (le_max_right R 0),
            mul_nonneg (abs_nonneg X.p11) (le_max_right R 0),
            mul_nonneg (abs_nonneg X.p02) (le_max_right R 0)]

private lemma exists_local_integralCurve_quadField (X : QuadField) {R : ℝ} (_hR : 0 ≤ R) :
    ∃ ε > 0, ∀ p ∈ Metric.closedBall (0 : ℝ × ℝ) R,
      ∃ γ : ℝ → ℝ × ℝ, γ 0 = p ∧ ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt γ (X.eval (γ t)) t := by
  obtain ⟨K, hK⟩ := quadField_lipschitzOn_closedBall X (R + 1)
  have hcomp : IsCompact (X.eval '' Metric.closedBall 0 (R + 1)) :=
    (isCompact_closedBall (0 : ℝ × ℝ) (R + 1)).image X.continuous_eval
  obtain ⟨L_raw, hL_raw⟩ := hcomp.isBounded.subset_closedBall 0
  set L : NNReal := ⟨max L_raw 0, le_max_right _ _⟩
  have hbound : ∀ q ∈ Metric.closedBall (0 : ℝ × ℝ) (R + 1), ‖X.eval q‖ ≤ (L : ℝ) := by
    intro q hq
    have hm := mem_closedBall_zero_iff.1 (hL_raw ⟨q, hq, rfl⟩)
    exact hm.trans (le_max_left _ _)
  set ε : ℝ := 1 / ((L : ℝ) + 1)
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, fun p hp => ?_⟩
  have hsub_ball : Metric.closedBall p 1 ⊆ Metric.closedBall 0 (R + 1) := by
    intro q hq
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall_iff_norm] at hq
    have hp0 : ‖p‖ ≤ R := mem_closedBall_zero_iff.1 hp
    calc ‖q‖ = ‖(q - p) + p‖ := by ring_nf
      _ ≤ ‖q - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ 1 + R := add_le_add hq hp0
      _ = R + 1 := add_comm _ _
  have hPL : IsPicardLindelof (fun _ => X.eval) (tmin := -ε) (tmax := ε)
      ⟨0, ⟨(neg_lt_zero.2 hε).le, hε.le⟩⟩ p (1 : NNReal) 0 L K := by
    refine IsPicardLindelof.of_time_independent ?_ (hK.mono hsub_ball) ?_
    · intro q hq; exact hbound q (hsub_ball hq)
    · simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_one,
        NNReal.coe_zero, sub_zero, ε]
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL
    (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ (0 : NNReal)))
  refine ⟨α.compProj, ?_, fun t ht => ?_⟩
  · have h0 : α ⟨0, ⟨(neg_lt_zero.2 hε).le, hε.le⟩⟩ = p := by
      have := (ODE.FunSpace.isFixedPt_next_iff hPL
        (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ (0 : NNReal)))).1 hα
        ⟨0, ⟨(neg_lt_zero.2 hε).le, hε.le⟩⟩
      simpa using this
    rw [ODE.FunSpace.compProj_of_mem ⟨(neg_lt_zero.2 hε).le, hε.le⟩]
    exact h0
  · have hderiv_within : HasDerivWithinAt (ODE.picard (fun _ => X.eval) 0 p α.compProj)
        (X.eval (α.compProj t)) (Set.Icc (-ε) ε) t := by
      refine ODE.hasDerivWithinAt_picard_Icc ⟨(neg_lt_zero.2 hε).le, hε.le⟩ ?_
        α.continuous_compProj.continuousOn
        (fun s _ => α.compProj_mem_closedBall hPL.mul_max_le) p ⟨ht.1.le, ht.2.le⟩
      exact X.continuous_eval.comp continuous_snd |>.continuousOn
    have heq_on : Set.EqOn α.compProj (ODE.picard (fun _ => X.eval) 0 p α.compProj)
        (Set.Icc (-ε) ε) := by
      intro s hs
      have hfix := (ODE.FunSpace.isFixedPt_next_iff hPL
        (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ (0 : NNReal)))).1 hα ⟨s, hs⟩
      rw [ODE.FunSpace.compProj_of_mem hs]
      exact hfix
    have hderiv_within' : HasDerivWithinAt α.compProj (X.eval (α.compProj t)) (Set.Icc (-ε) ε) t :=
      hderiv_within.congr (fun s hs => heq_on hs) (heq_on ⟨ht.1.le, ht.2.le⟩)
    exact hderiv_within'.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private lemma exists_global_integralCurve_of_invariant (X : QuadField) {S : Set (ℝ × ℝ)}
    {R : ℝ} (_hR : 0 ≤ R) (_hS_bdd : S ⊆ Metric.closedBall 0 R)
    (hinv : ∃ ε > 0, ∀ p ∈ S, ∃ γ : ℝ → ℝ × ℝ,
      γ 0 = p ∧
      (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt γ (X.eval (γ t)) t) ∧
      (∀ t ∈ Set.Icc (-(ε / 2)) (ε / 2), γ t ∈ S))
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ S) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = p₀ ∧
      (∀ t, HasDerivAt γ (X.eval (γ t)) t) ∧
      (∀ t, γ t ∈ S) := by
  obtain ⟨ε, hε, hloc⟩ := hinv
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  choose locγ hloc0 hloc_ode hloc_S using fun p (hp : p ∈ S) => hloc p hp
  let stepFwd : S → S := fun q => ⟨locγ q.1 q.2 δ, hloc_S q.1 q.2 δ ⟨(neg_le_self hδ.le), le_rfl⟩⟩
  let stepBwd : S → S := fun q => ⟨locγ q.1 q.2 (-δ), hloc_S q.1 q.2 (-δ) ⟨le_rfl, neg_le_self hδ.le⟩⟩
  let pt : ℤ → S := fun k => match k with
    | Int.ofNat n => stepFwd^[n] ⟨p₀, hp₀⟩
    | Int.negSucc n => stepBwd^[n + 1] ⟨p₀, hp₀⟩
  let φ : ℤ → ℝ → ℝ × ℝ := fun k t => locγ (pt k).1 (pt k).2 (t - (k : ℝ) * δ)
  have hφ_ode : ∀ k : ℤ, ∀ t ∈ Set.Ioo (((k : ℝ) - 2) * δ) (((k : ℝ) + 2) * δ),
      HasDerivAt (φ k) (X.eval (φ k t)) t := by
    intro k t ht
    have hshift : t - (k : ℝ) * δ ∈ Set.Ioo (-ε) ε := by
      have hε2 : ε = 2 * δ := by dsimp [δ]; ring
      rw [hε2]
      constructor <;> linarith [ht.1, ht.2]
    have hd := hloc_ode (pt k).1 (pt k).2 (t - (k : ℝ) * δ) hshift
    have hm : HasDerivAt (fun s : ℝ => s - (k : ℝ) * δ) 1 t := by
      simpa using (hasDerivAt_id t).sub_const ((k : ℝ) * δ)
    have hcomp := hd.scomp t hm
    rw [one_smul] at hcomp
    exact hcomp
  have hstep_eq : ∀ k : ℤ, φ k (((k : ℝ) + 1) * δ) = φ (k + 1) (((k : ℝ) + 1) * δ) := by
    intro k
    have hrhs : φ (k + 1) (((k : ℝ) + 1) * δ) = (pt (k + 1)).1 := by
      dsimp [φ]
      push_cast
      rw [sub_self, hloc0]
    rw [hrhs]
    cases k with
    | ofNat n =>
      have hn : ((n : ℤ) + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
      have harg : (((n : ℤ) : ℝ) + 1) * δ - ((n : ℤ) : ℝ) * δ = δ := by ring
      change locγ (pt (n : ℤ)).1 (pt (n : ℤ)).2 ((((n : ℤ) : ℝ) + 1) * δ - ((n : ℤ) : ℝ) * δ) =
        (pt ((n : ℤ) + 1)).1
      rw [harg, hn]
      have hpt_r : (pt ((n + 1 : ℕ) : ℤ)).1 = (stepFwd^[n + 1] ⟨p₀, hp₀⟩).1 := by
        change (pt (Int.ofNat (n + 1))).1 = _; rfl
      rw [hpt_r, Function.iterate_succ_apply']
    | negSucc n =>
      cases n with
      | zero =>
        change locγ (stepBwd ⟨p₀, hp₀⟩).1 (stepBwd ⟨p₀, hp₀⟩).2 ((((-1 : ℤ) : ℝ) + 1) * δ - ((-1 : ℤ) : ℝ) * δ) =
          (pt 0).1
        have harg : ((((-1 : ℤ) : ℝ) + 1) * δ - ((-1 : ℤ) : ℝ) * δ) = δ := by norm_num
        rw [harg]
        -- Compare `s ↦ locγ p₀ (s - δ)` and `s ↦ locγ (stepBwd p₀) s` on `Ioo (-δ) (2 * δ)`!
        let ψ₁ : ℝ → ℝ × ℝ := fun s => locγ p₀ hp₀ (s - δ)
        let ψ₂ : ℝ → ℝ × ℝ := fun s => locγ (stepBwd ⟨p₀, hp₀⟩).1 (stepBwd ⟨p₀, hp₀⟩).2 s
        have hψ₁ : ∀ s ∈ Set.Ioo (-δ) (2 * δ),
            HasDerivWithinAt ψ₁ (X.eval (ψ₁ s)) (Set.Ioo (-δ) (2 * δ)) s := by
          intro s hs
          have hmem : s - δ ∈ Set.Ioo (-ε) ε := by
            have hε2 : ε = 2 * δ := by dsimp [δ]; ring
            rw [hε2]; constructor <;> linarith [hs.1, hs.2]
          have hd := hloc_ode p₀ hp₀ (s - δ) hmem
          have hm : HasDerivAt (fun u : ℝ => u - δ) 1 s := by simpa using (hasDerivAt_id s).sub_const δ
          have hcomp := hd.scomp s hm
          rw [one_smul] at hcomp
          exact hcomp.hasDerivWithinAt
        have hψ₂ : ∀ s ∈ Set.Ioo (-δ) (2 * δ),
            HasDerivWithinAt ψ₂ (X.eval (ψ₂ s)) (Set.Ioo (-δ) (2 * δ)) s := by
          intro s hs
          have hmem : s ∈ Set.Ioo (-ε) ε := by
            have hε2 : ε = 2 * δ := by dsimp [δ]; ring
            rw [hε2]; constructor <;> linarith [hs.1, hs.2]
          exact (hloc_ode _ _ s hmem).hasDerivWithinAt
        have h0 : ψ₁ 0 = ψ₂ 0 := by
          dsimp [ψ₁, ψ₂, stepBwd]
          rw [zero_sub, hloc0]
        have heq := quadField_ode_unique (convex_Ioo (-δ) (2 * δ)).isPreconnected
          ⟨neg_lt_zero.2 hδ, by linarith⟩ hψ₁ hψ₂ h0 δ ⟨by linarith, by linarith⟩
        dsimp [ψ₁, ψ₂] at heq
        rw [← heq, sub_self, hloc0]
        rfl
      | succ m =>
        -- `k = Int.negSucc (m + 1)`, `k + 1 = Int.negSucc m`
        have hk_cast : ((Int.negSucc (m + 1) : ℤ) : ℝ) = -((m : ℝ) + 2) := by
          push_cast; ring
        have hk1_cast : ((Int.negSucc (m + 1) + 1 : ℤ) : ℝ) = -((m : ℝ) + 1) := by
          have : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
          rw [this]; push_cast; ring
        have harg : (((Int.negSucc (m + 1) : ℤ) : ℝ) + 1) * δ - ((Int.negSucc (m + 1) : ℤ) : ℝ) * δ = δ := by
          ring
        dsimp [φ]
        rw [harg]
        let q := pt (Int.negSucc m)
        have hpt_succ : pt (Int.negSucc (m + 1)) = stepBwd q := by
          change stepBwd^[m + 1 + 1] ⟨p₀, hp₀⟩ = stepBwd (stepBwd^[m + 1] ⟨p₀, hp₀⟩)
          exact Function.iterate_succ_apply' stepBwd (m + 1) ⟨p₀, hp₀⟩
        have hpt_k1 : pt (Int.negSucc (m + 1) + 1) = q := by
          have : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
          rw [this]
        rw [hpt_k1, hpt_succ]
        let ψ₁ : ℝ → ℝ × ℝ := fun s => locγ q.1 q.2 (s - δ)
        let ψ₂ : ℝ → ℝ × ℝ := fun s => locγ (stepBwd q).1 (stepBwd q).2 s
        have hψ₁ : ∀ s ∈ Set.Ioo (-δ) (2 * δ),
            HasDerivWithinAt ψ₁ (X.eval (ψ₁ s)) (Set.Ioo (-δ) (2 * δ)) s := by
          intro s hs
          have hmem : s - δ ∈ Set.Ioo (-ε) ε := by
            have hε2 : ε = 2 * δ := by dsimp [δ]; ring
            rw [hε2]; constructor <;> linarith [hs.1, hs.2]
          have hd := hloc_ode q.1 q.2 (s - δ) hmem
          have hm : HasDerivAt (fun u : ℝ => u - δ) 1 s := by simpa using (hasDerivAt_id s).sub_const δ
          have hcomp := hd.scomp s hm
          rw [one_smul] at hcomp
          exact hcomp.hasDerivWithinAt
        have hψ₂ : ∀ s ∈ Set.Ioo (-δ) (2 * δ),
            HasDerivWithinAt ψ₂ (X.eval (ψ₂ s)) (Set.Ioo (-δ) (2 * δ)) s := by
          intro s hs
          have hmem : s ∈ Set.Ioo (-ε) ε := by
            have hε2 : ε = 2 * δ := by dsimp [δ]; ring
            rw [hε2]; constructor <;> linarith [hs.1, hs.2]
          exact (hloc_ode _ _ s hmem).hasDerivWithinAt
        have h0 : ψ₁ 0 = ψ₂ 0 := by
          dsimp [ψ₁, ψ₂, stepBwd]
          rw [zero_sub, hloc0]
        have heq := quadField_ode_unique (convex_Ioo (-δ) (2 * δ)).isPreconnected
          ⟨neg_lt_zero.2 hδ, by linarith⟩ hψ₁ hψ₂ h0 δ ⟨by linarith, by linarith⟩
        dsimp [ψ₁, ψ₂] at heq
        rw [← heq, sub_self, hloc0]
  have hφ_overlap : ∀ k : ℤ, ∀ t ∈ Set.Ioo (((k : ℝ) - 1) * δ) (((k : ℝ) + 2) * δ),
      φ k t = φ (k + 1) t := by
    intro k
    refine quadField_ode_unique (X := X) (convex_Ioo (((k : ℝ) - 1) * δ) (((k : ℝ) + 2) * δ)).isPreconnected
      ⟨by linarith, by linarith⟩ ?_ ?_ (hstep_eq k)
    · intro t ht
      exact (hφ_ode k t ⟨by linarith [ht.1], ht.2⟩).hasDerivWithinAt
    · intro t ht
      have h1 : (((k + 1 : ℤ) : ℝ) - 2) * δ < t := by push_cast; linarith [ht.1]
      have h2 : t < (((k + 1 : ℤ) : ℝ) + 2) * δ := by push_cast; linarith [ht.2]
      exact (hφ_ode (k + 1) t ⟨h1, h2⟩).hasDerivWithinAt
  let γ : ℝ → ℝ × ℝ := fun t => φ (Int.floor (t / δ)) t
  refine ⟨γ, ?_, fun t => ?_, fun t => ?_⟩
  · dsimp [γ, φ, pt]
    simp [hloc0]
  · set k : ℤ := Int.floor (t / δ)
    have hlo : (k : ℝ) * δ ≤ t := by
      have := Int.floor_le (t / δ)
      exact (le_div_iff₀ hδ).1 this
    have hhi : t < ((k : ℝ) + 1) * δ := by
      have := Int.lt_floor_add_one (t / δ)
      exact (div_lt_iff₀ hδ).1 this
    rcases eq_or_lt_of_le hlo with h_eq | h_lt
    · -- `t = k * δ`: `γ` agrees with `φ k` on `Ioo ((k - 1) * δ) ((k + 1) * δ)`
      have hmem_nhds : Set.Ioo (((k : ℝ) - 1) * δ) (((k : ℝ) + 1) * δ) ∈ 𝓝 t :=
        Ioo_mem_nhds (by linarith) hhi
      have heq_on : ∀ s ∈ Set.Ioo (((k : ℝ) - 1) * δ) (((k : ℝ) + 1) * δ), γ s = φ k s := by
        intro s hs
        by_cases hsk : (k : ℝ) * δ ≤ s
        · have hfl : Int.floor (s / δ) = k := by
            rw [Int.floor_eq_iff]
            exact ⟨(le_div_iff₀ hδ).2 hsk, (div_lt_iff₀ hδ).2 hs.2⟩
          dsimp [γ]; rw [hfl]
        · push Not at hsk
          have hfl : Int.floor (s / δ) = k - 1 := by
            rw [Int.floor_eq_iff]
            push_cast
            exact ⟨(le_div_iff₀ hδ).2 (by linarith [hs.1]), (div_lt_iff₀ hδ).2 (by linarith)⟩
          dsimp [γ]; rw [hfl]
          have h1 : (((k - 1 : ℤ) : ℝ) - 1) * δ < s := by push_cast; linarith [hs.1]
          have h2 : s < (((k - 1 : ℤ) : ℝ) + 2) * δ := by push_cast; linarith [hs.2]
          have h := hφ_overlap (k - 1) s ⟨h1, h2⟩
          simpa [sub_add_cancel] using h
      have hd_k := hφ_ode k t ⟨by linarith, by linarith⟩
      exact hd_k.congr_of_eventuallyEq (eventually_of_mem hmem_nhds heq_on)
    · -- `k * δ < t < (k + 1) * δ`: `γ` agrees with `φ k` on `Ioo (k * δ) ((k + 1) * δ)`
      have hmem_nhds : Set.Ioo ((k : ℝ) * δ) (((k : ℝ) + 1) * δ) ∈ 𝓝 t := Ioo_mem_nhds h_lt hhi
      have heq_on : ∀ s ∈ Set.Ioo ((k : ℝ) * δ) (((k : ℝ) + 1) * δ), γ s = φ k s := by
        intro s hs
        have hfl : Int.floor (s / δ) = k := by
          rw [Int.floor_eq_iff]
          exact ⟨(le_div_iff₀ hδ).2 hs.1.le, (div_lt_iff₀ hδ).2 hs.2⟩
        dsimp [γ]; rw [hfl]
      have hd_k := hφ_ode k t ⟨by linarith, by linarith⟩
      exact hd_k.congr_of_eventuallyEq (eventually_of_mem hmem_nhds heq_on)
  · set k : ℤ := Int.floor (t / δ)
    have hlo : (k : ℝ) * δ ≤ t := (le_div_iff₀ hδ).1 (Int.floor_le (t / δ))
    have hhi : t < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one (t / δ))
    exact hloc_S (pt k).1 (pt k).2 (t - (k : ℝ) * δ) ⟨by linarith, by linarith⟩

private lemma baseLoop_bounded_radius {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) :
    ∃ R ≥ 0, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ baseFirstRoot b₀ c₀ → p.2 ^ 2 ≤ baseF b₀ c₀ p.1 →
      p ∈ Metric.closedBall (0 : ℝ × ℝ) R := by
  set x₁ := baseFirstRoot b₀ c₀
  have hx₁_pos := baseFirstRoot_pos h
  have hcomp : IsCompact (baseF b₀ c₀ '' Set.Icc 0 x₁) :=
    isCompact_Icc.image (continuous_baseF b₀ c₀)
  obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall 0
  set R : ℝ := max x₁ (Real.sqrt (max M 0) + 1)
  refine ⟨R, by positivity, fun p hp0 hpx1 hpy => ?_⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg hp0]
    exact hpx1.trans (le_max_left _ _)
  · rw [Real.norm_eq_abs]
    have hfm : baseF b₀ c₀ p.1 ≤ max M 0 := by
      have hm := mem_closedBall_zero_iff.1 (hM ⟨p.1, ⟨hp0, hpx1⟩, rfl⟩)
      rw [Real.norm_eq_abs] at hm
      exact (le_abs_self _).trans (hm.trans (le_max_left M 0))
    have hsq : |p.2| ^ 2 ≤ (Real.sqrt (max M 0)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (le_max_right M 0)]
      exact hpy.trans hfm
    have habs : |p.2| ≤ Real.sqrt (max M 0) := by
      nlinarith [abs_nonneg p.2, Real.sqrt_nonneg (max M 0)]
    exact habs.trans (by linarith [le_max_right x₁ (Real.sqrt (max M 0) + 1)])

private noncomputable def loopToCircle (x₁ : ℝ) (p : ℝ × ℝ) : Circle :=
  if p.1 = 0 then Circle.exp (Real.pi * (1 - p.2 / 2))
  else if 0 ≤ p.2 then Circle.exp (Real.pi / 2 * (1 - p.1 / x₁))
  else Circle.exp (-Real.pi / 2 * (1 - p.1 / x₁))

private noncomputable def circleToLoop (b₀ c₀ : ℝ) (z : Circle) : ℝ × ℝ :=
  let x₁ := baseFirstRoot b₀ c₀
  if (z : ℂ).re ≤ 0 then (0, 2 / Real.pi * Real.arcsin (z : ℂ).im)
  else if 0 ≤ (z : ℂ).im then
    let x := x₁ * (1 - 2 / Real.pi * Real.arcsin (z : ℂ).im)
    (x, Real.sqrt (baseF b₀ c₀ x))
  else
    let x := x₁ * (1 + 2 / Real.pi * Real.arcsin (z : ℂ).im)
    (x, -Real.sqrt (baseF b₀ c₀ x))

private lemma circle_re_sq_add_im_sq (z : Circle) :
    (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h : Complex.normSq (z : ℂ) = 1 := by
    have hz : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
    rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  simpa [Complex.normSq_apply, sq] using h

private lemma circle_re_mem_Icc (z : Circle) : (z : ℂ).re ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := circle_re_sq_add_im_sq z
  have hsq : (z : ℂ).re ^ 2 ≤ 1 := by linarith [sq_nonneg (z : ℂ).im]
  exact abs_le.1 ((sq_le_one_iff_abs_le_one (z : ℂ).re).1 hsq)

private lemma circle_im_mem_Icc (z : Circle) : (z : ℂ).im ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := circle_re_sq_add_im_sq z
  have hsq : (z : ℂ).im ^ 2 ≤ 1 := by linarith [sq_nonneg (z : ℂ).re]
  exact abs_le.1 ((sq_le_one_iff_abs_le_one (z : ℂ).im).1 hsq)

private lemma circle_exp_re (θ : ℝ) : ((Circle.exp θ : Circle) : ℂ).re = Real.cos θ := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

private lemma circle_exp_im (θ : ℝ) : ((Circle.exp θ : Circle) : ℂ).im = Real.sin θ := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]

private lemma nonempty_baseLoop_homeomorph_circle {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) :
    Nonempty (baseLoop b₀ c₀ ≃ₜ Circle) := by
  set x₁ := baseFirstRoot b₀ c₀
  have hx₁_pos := baseFirstRoot_pos h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let S₁ : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 }
  let S₂ : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ x₁ ∧ 0 ≤ p.2 ∧ p.2 ^ 2 = baseF b₀ c₀ p.1 }
  let S₃ : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ x₁ ∧ p.2 ≤ 0 ∧ p.2 ^ 2 = baseF b₀ c₀ p.1 }
  have hS1_closed : IsClosed S₁ :=
    (isClosed_eq continuous_fst continuous_const).inter (isClosed_Icc.preimage continuous_snd)
  have hS2_closed : IsClosed S₂ := by
    have hS2_eq : S₂ = { p : ℝ × ℝ | 0 ≤ p.1 } ∩ { p : ℝ × ℝ | p.1 ≤ x₁ } ∩
        ({ p : ℝ × ℝ | 0 ≤ p.2 } ∩ { p : ℝ × ℝ | p.2 ^ 2 = baseF b₀ c₀ p.1 }) := by
      ext p; simp [S₂, and_assoc]
    rw [hS2_eq]
    exact ((isClosed_le (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : ℝ))) continuous_fst).inter
      (isClosed_le continuous_fst (continuous_const : Continuous (fun _ : ℝ × ℝ => x₁)))).inter
      ((isClosed_le (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : ℝ))) continuous_snd).inter
        (isClosed_eq (continuous_snd.pow 2) ((continuous_baseF b₀ c₀).comp continuous_fst)))
  have hS3_closed : IsClosed S₃ := by
    have hS3_eq : S₃ = { p : ℝ × ℝ | 0 ≤ p.1 } ∩ { p : ℝ × ℝ | p.1 ≤ x₁ } ∩
        ({ p : ℝ × ℝ | p.2 ≤ 0 } ∩ { p : ℝ × ℝ | p.2 ^ 2 = baseF b₀ c₀ p.1 }) := by
      ext p; simp [S₃, and_assoc]
    rw [hS3_eq]
    exact ((isClosed_le (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : ℝ))) continuous_fst).inter
      (isClosed_le continuous_fst (continuous_const : Continuous (fun _ : ℝ × ℝ => x₁)))).inter
      ((isClosed_le continuous_snd (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : ℝ)))).inter
        (isClosed_eq (continuous_snd.pow 2) ((continuous_baseF b₀ c₀).comp continuous_fst)))
  have hloop_eq : baseLoop b₀ c₀ = S₁ ∪ (S₂ ∪ S₃) := by
    ext p
    simp only [baseLoop, S₁, S₂, S₃, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hx0, hy⟩ | ⟨hx0, hxx1, hpy⟩)
      · left; exact ⟨hx0, hy⟩
      · rcases le_total 0 p.2 with hp2 | hp2
        · right; left; exact ⟨hx0, hxx1, hp2, hpy⟩
        · right; right; exact ⟨hx0, hxx1, hp2, hpy⟩
    · rintro (⟨hx0, hy⟩ | ⟨hx0, hxx1, _, hpy⟩ | ⟨hx0, hxx1, _, hpy⟩)
      · left; exact ⟨hx0, hy⟩
      · right; exact ⟨hx0, hxx1, hpy⟩
      · right; exact ⟨hx0, hxx1, hpy⟩
  have hcont_S1 : ContinuousOn (loopToCircle x₁) S₁ := by
    have hf : Continuous (fun p : ℝ × ℝ => Circle.exp (Real.pi * (1 - p.2 / 2))) := by fun_prop
    refine hf.continuousOn.congr fun p hp => ?_
    simp [loopToCircle, hp.1]
  have hcont_S2 : ContinuousOn (loopToCircle x₁) S₂ := by
    have hf : Continuous (fun p : ℝ × ℝ => Circle.exp (Real.pi / 2 * (1 - p.1 / x₁))) := by fun_prop
    refine hf.continuousOn.congr fun p hp => ?_
    by_cases hx0 : p.1 = 0
    · have hpy : p.2 ^ 2 = 1 := by rw [hp.2.2.2, hx0]; simp [baseF]
      have hp2 : p.2 = 1 := by nlinarith [hp.2.2.1, hpy]
      simp only [loopToCircle, hx0, ↓reduceIte, hp2]
      congr 1; ring
    · simp [loopToCircle, hx0, hp.2.2.1]
  have hcont_S3 : ContinuousOn (loopToCircle x₁) S₃ := by
    have hf : Continuous (fun p : ℝ × ℝ => Circle.exp (-Real.pi / 2 * (1 - p.1 / x₁))) := by fun_prop
    refine hf.continuousOn.congr fun p hp => ?_
    by_cases hx0 : p.1 = 0
    · have hpy : p.2 ^ 2 = 1 := by rw [hp.2.2.2, hx0]; simp [baseF]
      have hp2 : p.2 = -1 := by nlinarith [hp.2.2.1, hpy]
      simp only [loopToCircle, hx0, ↓reduceIte, hp2]
      apply Subtype.ext
      rw [Complex.ext_iff, circle_exp_re, circle_exp_re, circle_exp_im, circle_exp_im]
      have harg1 : Real.pi * (1 - (-1 : ℝ) / 2) = Real.pi / 2 + Real.pi := by ring
      have harg2 : -Real.pi / 2 * (1 - (0 : ℝ) / x₁) = -(Real.pi / 2) := by ring
      rw [harg1, harg2, Real.cos_add_pi, Real.sin_add_pi, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_two, Real.sin_pi_div_two, neg_zero]
      exact ⟨rfl, rfl⟩
    · simp only [loopToCircle, hx0, ↓reduceIte]
      by_cases hp2 : 0 ≤ p.2
      · have hp2_0 : p.2 = 0 := le_antisymm hp.2.2.1 hp2
        have hfx : baseF b₀ c₀ p.1 = 0 := by rw [← hp.2.2.2, hp2_0]; ring
        have hx_eq : p.1 = x₁ := by
          rcases eq_or_lt_of_le hp.2.1 with heq | hlt
          · exact heq
          · have := baseF_pos_of_mem_Ico h ⟨hp.1, hlt⟩
            linarith
        simp only [hp2, ↓reduceIte, hx_eq]
        have hzero : 1 - x₁ / x₁ = 0 := by rw [div_self hx₁_pos.ne', sub_self]
        rw [hzero, mul_zero, mul_zero]
      · exact ite_eq_right hp2
  have hcont_loop : Continuous (fun p : baseLoop b₀ c₀ => loopToCircle x₁ p.1) := by
    have hU := hcont_S1.union_of_isClosed (hcont_S2.union_of_isClosed hcont_S3 hS2_closed hS3_closed)
      hS1_closed (hS2_closed.union hS3_closed)
    rw [← hloop_eq] at hU
    exact continuousOn_iff_continuous_domRestrict.1 hU
  have hmap_back : ∀ z : Circle, circleToLoop b₀ c₀ z ∈ baseLoop b₀ c₀ := by
    intro z
    have him := circle_im_mem_Icc z
    have harcsin : Real.arcsin (z : ℂ).im ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    dsimp [circleToLoop]
    split_ifs with hre him0
    · left
      refine ⟨rfl, ?_⟩
      constructor
      · have hlb : -(Real.pi / 2) ≤ Real.arcsin (z : ℂ).im := Real.neg_pi_div_two_le_arcsin _
        have hmul : 2 / Real.pi * (-(Real.pi / 2)) ≤ 2 / Real.pi * Real.arcsin (z : ℂ).im :=
          mul_le_mul_of_nonneg_left hlb (by positivity)
        have heq : 2 / Real.pi * (-(Real.pi / 2)) = -1 := by field_simp [hpi]
        linarith
      · have hub : Real.arcsin (z : ℂ).im ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
        have hmul : 2 / Real.pi * Real.arcsin (z : ℂ).im ≤ 2 / Real.pi * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left hub (by positivity)
        have heq : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp [hpi]
        linarith
    · right
      have hratio : 2 / Real.pi * Real.arcsin (z : ℂ).im ∈ Set.Icc (0 : ℝ) 1 := by
        have h0 : 0 ≤ Real.arcsin (z : ℂ).im := Real.arcsin_nonneg.2 him0
        have hub : Real.arcsin (z : ℂ).im ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
        refine ⟨by positivity, ?_⟩
        calc 2 / Real.pi * Real.arcsin (z : ℂ).im ≤ 2 / Real.pi * (Real.pi / 2) :=
              mul_le_mul_of_nonneg_left hub (by positivity)
          _ = 1 := by field_simp [hpi]
      have hx0 : 0 ≤ x₁ * (1 - 2 / Real.pi * Real.arcsin (z : ℂ).im) :=
        mul_nonneg hx₁_pos.le (by linarith [hratio.2])
      have hxx1 : x₁ * (1 - 2 / Real.pi * Real.arcsin (z : ℂ).im) ≤ x₁ := by
        nlinarith [hratio.1, hx₁_pos]
      have hbf_nn : 0 ≤ baseF b₀ c₀ (x₁ * (1 - 2 / Real.pi * Real.arcsin (z : ℂ).im)) := by
        rcases eq_or_lt_of_le hxx1 with heq | hlt
        · rw [heq, baseF_baseFirstRoot h]
        · exact (baseF_pos_of_mem_Ico h ⟨hx0, hlt⟩).le
      exact ⟨hx0, hxx1, Real.sq_sqrt hbf_nn⟩
    · right
      have hlt_im : (z : ℂ).im < 0 := lt_of_not_ge him0
      have hratio : 2 / Real.pi * Real.arcsin (z : ℂ).im ∈ Set.Icc (-1 : ℝ) 0 := by
        have hlb : -(Real.pi / 2) ≤ Real.arcsin (z : ℂ).im := Real.neg_pi_div_two_le_arcsin _
        have h0 : Real.arcsin (z : ℂ).im ≤ 0 := Real.arcsin_nonpos.2 hlt_im.le
        refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos (by positivity) h0⟩
        calc -1 = 2 / Real.pi * (-(Real.pi / 2)) := by field_simp [hpi]
          _ ≤ 2 / Real.pi * Real.arcsin (z : ℂ).im := mul_le_mul_of_nonneg_left hlb (by positivity)
      have hx0 : 0 ≤ x₁ * (1 + 2 / Real.pi * Real.arcsin (z : ℂ).im) :=
        mul_nonneg hx₁_pos.le (by linarith [hratio.1])
      have hxx1 : x₁ * (1 + 2 / Real.pi * Real.arcsin (z : ℂ).im) ≤ x₁ := by
        nlinarith [hratio.2, hx₁_pos]
      have hbf_nn : 0 ≤ baseF b₀ c₀ (x₁ * (1 + 2 / Real.pi * Real.arcsin (z : ℂ).im)) := by
        rcases eq_or_lt_of_le hxx1 with heq | hlt
        · rw [heq, baseF_baseFirstRoot h]
        · exact (baseF_pos_of_mem_Ico h ⟨hx0, hlt⟩).le
      refine ⟨hx0, hxx1, ?_⟩
      rw [neg_sq, Real.sq_sqrt hbf_nn]
  have hleft_inv : ∀ p ∈ baseLoop b₀ c₀, circleToLoop b₀ c₀ (loopToCircle x₁ p) = p := by
    intro p hp
    rw [hloop_eq] at hp
    rcases hp with ⟨hx0, hy⟩ | ⟨hx0, hxx1, hp2, hpy⟩ | ⟨hx0, hxx1, hp2, hpy⟩
    · have heq_z : loopToCircle x₁ p = Circle.exp (Real.pi * (1 - p.2 / 2)) := by simp [loopToCircle, hx0]
      rw [heq_z]
      have hre : ((Circle.exp (Real.pi * (1 - p.2 / 2)) : Circle) : ℂ).re ≤ 0 := by
        rw [circle_exp_re]
        have harg : Real.pi * (1 - p.2 / 2) = Real.pi - Real.pi / 2 * p.2 := by ring
        rw [harg, Real.cos_pi_sub, neg_nonpos]
        exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hy.1, Real.pi_pos], by nlinarith [hy.2, Real.pi_pos]⟩
      have him : ((Circle.exp (Real.pi * (1 - p.2 / 2)) : Circle) : ℂ).im = Real.sin (Real.pi / 2 * p.2) := by
        rw [circle_exp_im]
        have harg : Real.pi * (1 - p.2 / 2) = Real.pi - Real.pi / 2 * p.2 := by ring
        rw [harg, Real.sin_pi_sub]
      rw [circleToLoop]
      split_ifs
      rw [him, Real.arcsin_sin (by nlinarith [hy.1, Real.pi_pos]) (by nlinarith [hy.2, Real.pi_pos])]
      ext
      · exact hx0.symm
      · dsimp; field_simp [hpi]
    · by_cases hx0' : p.1 = 0
      · have hpy1 : p.2 ^ 2 = 1 := by rw [hpy, hx0']; simp [baseF]
        have hp2_1 : p.2 = 1 := by nlinarith [hp2, hpy1]
        have hp_eq : p = (0, 1) := Prod.ext hx0' hp2_1
        rw [hp_eq]
        have heq_z : loopToCircle x₁ (0, 1) = Circle.exp (Real.pi / 2) := by
          simp only [loopToCircle, ↓reduceIte]; congr 1; ring
        rw [heq_z, circleToLoop]
        have hre0 : ((Circle.exp (Real.pi / 2) : Circle) : ℂ).re = 0 := by
          rw [circle_exp_re, Real.cos_pi_div_two]
        have him1 : ((Circle.exp (Real.pi / 2) : Circle) : ℂ).im = 1 := by
          rw [circle_exp_im, Real.sin_pi_div_two]
        rw [hre0, him1]
        simp only [le_refl, ↓reduceIte, Real.arcsin_one]
        ext
        · rfl
        · change 2 / Real.pi * (Real.pi / 2) = 1; field_simp [hpi]
      · have heq_z : loopToCircle x₁ p = Circle.exp (Real.pi / 2 * (1 - p.1 / x₁)) := by
          simp [loopToCircle, hx0', hp2]
        rw [heq_z]
        have h1 : 0 ≤ 1 - p.1 / x₁ := sub_nonneg.2 (div_le_one_of_le₀ hxx1 hx₁_pos.le)
        have h2 : 1 - p.1 / x₁ ≤ 1 := by linarith [div_nonneg hx0 hx₁_pos.le]
        have hre : 0 ≤ ((Circle.exp (Real.pi / 2 * (1 - p.1 / x₁)) : Circle) : ℂ).re := by
          rw [circle_exp_re]
          exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, h1], by nlinarith [Real.pi_pos, h2]⟩
        have him : 0 ≤ ((Circle.exp (Real.pi / 2 * (1 - p.1 / x₁)) : Circle) : ℂ).im := by
          rw [circle_exp_im]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, h1]) (by nlinarith [Real.pi_pos, h2])
        have harc : Real.arcsin ((Circle.exp (Real.pi / 2 * (1 - p.1 / x₁)) : Circle) : ℂ).im =
            Real.pi / 2 * (1 - p.1 / x₁) := by
          rw [circle_exp_im]
          exact Real.arcsin_sin (by nlinarith [Real.pi_pos, h1]) (by nlinarith [Real.pi_pos, h2])
        have hx_recov : x₁ * (1 - 2 / Real.pi * (Real.pi / 2 * (1 - p.1 / x₁))) = p.1 := by
          rw [show 2 / Real.pi * (Real.pi / 2 * (1 - p.1 / x₁)) = 1 - p.1 / x₁ by field_simp [hpi]]
          rw [show 1 - (1 - p.1 / x₁) = p.1 / x₁ by ring]
          exact mul_div_cancel₀ p.1 hx₁_pos.ne'
        have hsqrt_recov : Real.sqrt (baseF b₀ c₀ p.1) = p.2 := by
          rw [← hpy, Real.sqrt_sq hp2]
        rw [circleToLoop]
        split_ifs with hre0
        · exfalso
          have hcos0 : Real.cos (Real.pi / 2 * (1 - p.1 / x₁)) = 0 := by
            rw [← circle_exp_re]; exact le_antisymm hre0 hre
          have hsin1 : (Real.sin (Real.pi / 2 * (1 - p.1 / x₁))) ^ 2 = 1 := by
            nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 2 * (1 - p.1 / x₁)), hcos0]
          have hsin_eq1 : Real.sin (Real.pi / 2 * (1 - p.1 / x₁)) = 1 := by
            rw [← circle_exp_im] at *; nlinarith
          have hsin_eq2 : ((Circle.exp (Real.pi / 2 * (1 - p.1 / x₁)) : Circle) : ℂ).im = 1 := by
            rw [circle_exp_im]; exact hsin_eq1
          have harc1 : Real.pi / 2 * (1 - p.1 / x₁) = Real.pi / 2 := by
            rw [hsin_eq2, Real.arcsin_one] at harc
            exact harc.symm
          have : p.1 / x₁ = 0 := by
            have : 1 - p.1 / x₁ = 1 := by nlinarith [Real.pi_pos]
            linarith
          exact hx0' (by rw [div_eq_zero_iff] at this; exact this.resolve_right hx₁_pos.ne')
        · dsimp only; rw [harc, hx_recov]; exact Prod.ext rfl hsqrt_recov
    · by_cases hx0' : p.1 = 0
      · have hpy1 : p.2 ^ 2 = 1 := by rw [hpy, hx0']; simp [baseF]
        have hp2_1 : p.2 = -1 := by nlinarith [hp2, hpy1]
        have hp_eq : p = (0, -1) := Prod.ext hx0' hp2_1
        rw [hp_eq]
        have heq_z : loopToCircle x₁ (0, -1) = Circle.exp (Real.pi * (1 - (-1) / 2)) := by
          simp [loopToCircle]
        rw [heq_z, circleToLoop]
        have hre0 : ((Circle.exp (Real.pi * (1 - (-1 : ℝ) / 2)) : Circle) : ℂ).re = 0 := by
          rw [circle_exp_re]
          rw [show Real.pi * (1 - (-1 : ℝ) / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
            Real.cos_pi_div_two, neg_zero]
        have him_m1 : ((Circle.exp (Real.pi * (1 - (-1 : ℝ) / 2)) : Circle) : ℂ).im = -1 := by
          rw [circle_exp_im]
          rw [show Real.pi * (1 - (-1 : ℝ) / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
            Real.sin_pi_div_two]
        rw [hre0, him_m1]
        simp only [le_refl, ↓reduceIte, Real.arcsin_neg, Real.arcsin_one]
        ext
        · rfl
        · change 2 / Real.pi * -(Real.pi / 2) = -1; field_simp [hpi]
      · by_cases hp2_0 : 0 ≤ p.2
        · have hp2_eq0 : p.2 = 0 := le_antisymm hp2 hp2_0
          have hfx : baseF b₀ c₀ p.1 = 0 := by rw [← hpy, hp2_eq0]; ring
          have hx_eq : p.1 = x₁ := by
            rcases eq_or_lt_of_le hxx1 with heq | hlt
            · exact heq
            · have := baseF_pos_of_mem_Ico h ⟨hx0, hlt⟩
              linarith
          have hp_eq : p = (x₁, 0) := Prod.ext hx_eq hp2_eq0
          rw [hp_eq]
          have heq_z : loopToCircle x₁ (x₁, 0) = 1 := by
            simp only [loopToCircle, ↓reduceIte, le_refl]
            rw [ite_eq_right hx₁_pos.ne', div_self hx₁_pos.ne', sub_self, mul_zero, Circle.exp_zero]
          rw [heq_z, circleToLoop]
          have hre1 : ((1 : Circle) : ℂ).re = 1 := by simp
          have him0 : ((1 : Circle) : ℂ).im = 0 := by simp
          rw [hre1, him0]
          simp [x₁, baseF_baseFirstRoot h]
        · have heq_z : loopToCircle x₁ p = Circle.exp (-Real.pi / 2 * (1 - p.1 / x₁)) := by
            simp [loopToCircle, hx0', hp2_0]
          rw [heq_z]
          have hre_pos : 0 < ((Circle.exp (-Real.pi / 2 * (1 - p.1 / x₁)) : Circle) : ℂ).re := by
            rw [circle_exp_re, show -Real.pi / 2 * (1 - p.1 / x₁) = -(Real.pi / 2 * (1 - p.1 / x₁)) by ring, Real.cos_neg]
            have h1 : 0 ≤ 1 - p.1 / x₁ := sub_nonneg.2 (div_le_one_of_le₀ hxx1 hx₁_pos.le)
            have h2 : 1 - p.1 / x₁ < 1 := by linarith [div_pos (lt_of_le_of_ne hx0 (Ne.symm hx0')) hx₁_pos]
            exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, h1], by nlinarith [Real.pi_pos, h2]⟩
          have him_neg : ((Circle.exp (-Real.pi / 2 * (1 - p.1 / x₁)) : Circle) : ℂ).im < 0 := by
            rw [circle_exp_im, show -Real.pi / 2 * (1 - p.1 / x₁) = -(Real.pi / 2 * (1 - p.1 / x₁)) by ring, Real.sin_neg, neg_lt_zero]
            have h1 : 0 < 1 - p.1 / x₁ := by
              rcases eq_or_lt_of_le hxx1 with heq | hlt
              · exfalso; apply hp2_0
                have hsq0 : p.2 ^ 2 = 0 := by rw [hpy, heq, baseF_baseFirstRoot h]
                exact le_of_eq (sq_eq_zero_iff.mp hsq0).symm
              · exact sub_pos.2 ((div_lt_one hx₁_pos).2 hlt)
            have h2 : 1 - p.1 / x₁ ≤ 1 := by linarith [div_nonneg hx0 hx₁_pos.le]
            exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, h1]) (by nlinarith [Real.pi_pos, h2])
          have harc : Real.arcsin ((Circle.exp (-Real.pi / 2 * (1 - p.1 / x₁)) : Circle) : ℂ).im =
              -Real.pi / 2 * (1 - p.1 / x₁) := by
            rw [circle_exp_im]
            have h1 : 0 ≤ 1 - p.1 / x₁ := sub_nonneg.2 (div_le_one_of_le₀ hxx1 hx₁_pos.le)
            have h2 : 1 - p.1 / x₁ ≤ 1 := by linarith [div_nonneg hx0 hx₁_pos.le]
            exact Real.arcsin_sin (by nlinarith [Real.pi_pos, h2]) (by nlinarith [Real.pi_pos, h1])
          have hx_recov : baseFirstRoot b₀ c₀ * (1 + 2 / Real.pi * (-Real.pi / 2 * (1 - p.1 / x₁))) = p.1 := by
            change x₁ * (1 + 2 / Real.pi * (-Real.pi / 2 * (1 - p.1 / x₁))) = p.1
            rw [show 2 / Real.pi * (-Real.pi / 2 * (1 - p.1 / x₁)) = -(1 - p.1 / x₁) by field_simp [hpi]]
            rw [show 1 + -(1 - p.1 / x₁) = p.1 / x₁ by ring]
            exact mul_div_cancel₀ p.1 hx₁_pos.ne'
          have hsqrt_recov : -Real.sqrt (baseF b₀ c₀ p.1) = p.2 := by
            rw [← hpy, Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hp2_0), neg_neg]
          simp only [circleToLoop, not_le.2 hre_pos, not_le.2 him_neg, ↓reduceIte, harc, hx_recov]
          exact Prod.ext rfl hsqrt_recov
  have hright_inv : ∀ z : Circle, loopToCircle x₁ (circleToLoop b₀ c₀ z) = z := by
    intro z
    have hsq := circle_re_sq_add_im_sq z
    have him := circle_im_mem_Icc z
    dsimp [circleToLoop]
    split_ifs with hre him0
    · simp only [loopToCircle, ↓reduceIte]
      apply Subtype.ext
      rw [Complex.ext_iff, circle_exp_re, circle_exp_im]
      have harg : Real.pi * (1 - 2 / Real.pi * Real.arcsin (z : ℂ).im / 2) =
          Real.pi - Real.arcsin (z : ℂ).im := by field_simp [hpi]
      rw [harg, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_arcsin, Real.sin_arcsin him.1 him.2]
      constructor
      · have hsq_re : (z : ℂ).re ^ 2 = 1 - (z : ℂ).im ^ 2 := by linarith
        rw [← hsq_re, Real.sqrt_sq_eq_abs, abs_of_nonpos hre, neg_neg]
      · rfl
    · have hre_pos : 0 < (z : ℂ).re := lt_of_not_ge hre
      have hx_pos : 0 < x₁ * (1 - 2 / Real.pi * Real.arcsin (z : ℂ).im) := by
        have hlt_im : (z : ℂ).im < 1 := by
          by_contra hge
          have him1 : (z : ℂ).im = 1 := le_antisymm him.2 (not_lt.1 hge)
          rw [him1, one_pow] at hsq
          nlinarith [hre_pos]
        have harc_lt : Real.arcsin (z : ℂ).im < Real.pi / 2 := by
          rcases lt_or_eq_of_le (Real.arcsin_le_pi_div_two (z : ℂ).im) with hlt | heq
          · exact hlt
          · have := congrArg Real.sin heq
            rw [Real.sin_arcsin him.1 him.2, Real.sin_pi_div_two] at this
            linarith
        have : 2 / Real.pi * Real.arcsin (z : ℂ).im < 1 := by
          calc 2 / Real.pi * Real.arcsin (z : ℂ).im < 2 / Real.pi * (Real.pi / 2) :=
                mul_lt_mul_of_pos_left harc_lt (by positivity)
            _ = 1 := by field_simp [hpi]
        exact mul_pos hx₁_pos (sub_pos.2 this)
      have hx_pos' : baseFirstRoot b₀ c₀ * (1 - 2 / Real.pi * Real.arcsin (z : ℂ).im) ≠ 0 := hx_pos.ne'
      simp only [loopToCircle, hx_pos', Real.sqrt_nonneg, ↓reduceIte]
      apply Subtype.ext
      rw [Complex.ext_iff, circle_exp_re, circle_exp_im]
      have harg : Real.pi / 2 * (1 - x₁ * (1 - 2 / Real.pi * Real.arcsin (z : ℂ).im) / x₁) =
          Real.arcsin (z : ℂ).im := by
        rw [mul_div_cancel_left₀ _ hx₁_pos.ne']
        rw [show 1 - (1 - 2 / Real.pi * Real.arcsin (z : ℂ).im) = 2 / Real.pi * Real.arcsin (z : ℂ).im by ring]
        field_simp [hpi]
      rw [harg, Real.cos_arcsin, Real.sin_arcsin him.1 him.2]
      constructor
      · have hsq_re : (z : ℂ).re ^ 2 = 1 - (z : ℂ).im ^ 2 := by linarith
        rw [← hsq_re, Real.sqrt_sq hre_pos.le]
      · rfl
    · have hre_pos : 0 < (z : ℂ).re := lt_of_not_ge hre
      have him_neg : (z : ℂ).im < 0 := lt_of_not_ge him0
      have hx_pos : 0 < x₁ * (1 + 2 / Real.pi * Real.arcsin (z : ℂ).im) := by
        have hlt_im : -1 < (z : ℂ).im := by
          by_contra hle
          have him1 : (z : ℂ).im = -1 := le_antisymm (not_lt.1 hle) him.1
          rw [him1] at hsq
          nlinarith [hre_pos]
        have harc_gt : -(Real.pi / 2) < Real.arcsin (z : ℂ).im := by
          rcases lt_or_eq_of_le (Real.neg_pi_div_two_le_arcsin (z : ℂ).im) with hlt | heq
          · exact hlt
          · have := congrArg Real.sin heq
            rw [Real.sin_arcsin him.1 him.2, Real.sin_neg, Real.sin_pi_div_two] at this
            linarith
        have : -1 < 2 / Real.pi * Real.arcsin (z : ℂ).im := by
          calc -1 = 2 / Real.pi * (-(Real.pi / 2)) := by field_simp [hpi]
            _ < 2 / Real.pi * Real.arcsin (z : ℂ).im := mul_lt_mul_of_pos_left harc_gt (by positivity)
        exact mul_pos hx₁_pos (by linarith)
      have hxx1_lt : x₁ * (1 + 2 / Real.pi * Real.arcsin (z : ℂ).im) < x₁ := by
        have harc_neg : Real.arcsin (z : ℂ).im < 0 := Real.arcsin_lt_zero.2 him_neg
        have : 2 / Real.pi * Real.arcsin (z : ℂ).im < 0 := mul_neg_of_pos_of_neg (by positivity) harc_neg
        nlinarith [hx₁_pos]
      have hbf_pos : 0 < baseF b₀ c₀ (x₁ * (1 + 2 / Real.pi * Real.arcsin (z : ℂ).im)) :=
        baseF_pos_of_mem_Ico h ⟨hx_pos.le, hxx1_lt⟩
      have hsqrt_neg : ¬ (0 ≤ -Real.sqrt (baseF b₀ c₀ (x₁ * (1 + 2 / Real.pi * Real.arcsin (z : ℂ).im)))) :=
        not_le.2 (neg_lt_zero.2 (Real.sqrt_pos.2 hbf_pos))
      have hx_pos' : baseFirstRoot b₀ c₀ * (1 + 2 / Real.pi * Real.arcsin (z : ℂ).im) ≠ 0 := hx_pos.ne'
      have hsqrt_neg' : ¬ (0 ≤ -Real.sqrt (baseF b₀ c₀ (baseFirstRoot b₀ c₀ * (1 + 2 / Real.pi * Real.arcsin (z : ℂ).im)))) :=
        hsqrt_neg
      simp only [loopToCircle, hx_pos', hsqrt_neg', ↓reduceIte]
      apply Subtype.ext
      rw [Complex.ext_iff, circle_exp_re, circle_exp_im]
      have harg : -Real.pi / 2 * (1 - x₁ * (1 + 2 / Real.pi * Real.arcsin (z : ℂ).im) / x₁) =
          Real.arcsin (z : ℂ).im := by
        rw [mul_div_cancel_left₀ _ hx₁_pos.ne']
        rw [show 1 - (1 + 2 / Real.pi * Real.arcsin (z : ℂ).im) = -(2 / Real.pi * Real.arcsin (z : ℂ).im) by ring]
        field_simp [hpi]
      rw [harg, Real.cos_arcsin, Real.sin_arcsin him.1 him.2]
      constructor
      · have hsq_re : (z : ℂ).re ^ 2 = 1 - (z : ℂ).im ^ 2 := by linarith
        rw [← hsq_re, Real.sqrt_sq hre_pos.le]
      · rfl
  let eqv : baseLoop b₀ c₀ ≃ Circle :=
    { toFun := fun p => loopToCircle x₁ p.1
      invFun := fun z => ⟨circleToLoop b₀ c₀ z, hmap_back z⟩
      left_inv := fun ⟨p, hp⟩ => Subtype.ext (hleft_inv p hp)
      right_inv := fun z => hright_inv z }
  have hK_closed : IsClosed (baseLoop b₀ c₀) := by
    rw [hloop_eq]
    exact hS1_closed.union (hS2_closed.union hS3_closed)
  obtain ⟨R, _, hR_bd⟩ := baseLoop_bounded_radius h
  have hK_bdd : Bornology.IsBounded (baseLoop b₀ c₀) :=
    Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨R, fun p hp => by
      rcases hp with ⟨hx0, hy⟩ | ⟨hx0, hxx1, hpy⟩
      · have hx0' : p.1 = 0 := Set.mem_singleton_iff.1 hx0
        exact hR_bd p (le_of_eq hx0'.symm) (by rw [hx0']; exact (baseFirstRoot_pos h).le)
          (by rw [hx0']; simp only [baseF, mul_zero, zero_div, add_zero, zero_pow two_ne_zero]; nlinarith only [hy.1, hy.2])
      · exact hR_bd p hx0 hxx1 hpy.le⟩
  have hK_compact : CompactSpace (baseLoop b₀ c₀) :=
    isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd)
  exact ⟨hcont_loop.homeoOfEquivCompactToT2 (f := eqv)⟩

lemma isTwoSaddleLoop_baseLoop {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) :
    IsTwoSaddleLoop (baseCubic b₀ c₀).hamField (baseLoop b₀ c₀) := by
  set X := (baseCubic b₀ c₀).hamField
  set x₁ := baseFirstRoot b₀ c₀
  have hx₁_pos := baseFirstRoot_pos h
  have hp_ne : ((0 : ℝ), (-1 : ℝ)) ≠ ((0 : ℝ), (1 : ℝ)) := by norm_num
  have hs1 : IsNondegenSaddle X (0, -1) := by
    refine ⟨by rw [hamField_baseCubic_eval]; norm_num, ?_⟩
    simp [X, QuadField.jacobian, CubicPoly.hamField, baseCubic, Matrix.det_fin_two]
  have hs2 : IsNondegenSaddle X (0, 1) := by
    refine ⟨by rw [hamField_baseCubic_eval]; norm_num, ?_⟩
    simp [X, QuadField.jacobian, CubicPoly.hamField, baseCubic, Matrix.det_fin_two]
  -- Heteroclinic C₁₂ from (0, -1) to (0, 1) on x = 0 via tanh
  let γ₁₂ : ℝ → ℝ × ℝ := fun t => (0, (Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1))
  have hC12 : IsHeteroclinicOrbit X (0, -1) (0, 1) ({0} ×ˢ Set.Ioo (-1 : ℝ) 1) := by
    refine ⟨γ₁₂, fun t => ?_, ⟨1, ?_⟩, ?_, ?_, ?_⟩
    · have hexp : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (2 * Real.exp (2 * t)) t :=
        ((hasDerivAt_id t).const_mul 2).exp.congr_deriv (by simp; ring)
      have hden_ne : Real.exp (2 * t) + 1 ≠ 0 := (by positivity : 0 < Real.exp (2 * t) + 1).ne'
      have hquot := (hexp.sub_const 1).div (hexp.add_const 1) hden_ne
      have hy_deriv : HasDerivAt (fun s => (γ₁₂ s).2) (1 - (γ₁₂ t).2 ^ 2) t := by
        refine hquot.congr_deriv ?_
        dsimp [γ₁₂]
        field_simp [hden_ne]
        ring
      have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (2 * (γ₁₂ t).1 * (γ₁₂ t).2) t := by
        simpa [γ₁₂] using hasDerivAt_const t (0 : ℝ)
      refine HasDerivAt.congr_deriv (HasDerivAt.prodMk h0 hy_deriv) ?_
      rw [hamField_baseCubic_eval]
      simp [γ₁₂]
    · intro heq
      have h2 := congrArg Prod.snd heq
      dsimp [γ₁₂] at h2
      have hpos1 : (0 : ℝ) < Real.exp 2 + 1 := by positivity
      have hpos0 : (0 : ℝ) < Real.exp 0 + 1 := by positivity
      rw [mul_zero] at h2
      field_simp [hpos1.ne', hpos0.ne'] at h2
      have hlt : Real.exp 0 < Real.exp 2 := Real.exp_strictMono (by norm_num)
      linarith
    · have h2t : Tendsto (fun t : ℝ => Real.exp (2 * t)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 2))
      have hy : Tendsto (fun t => (γ₁₂ t).2) atBot (𝓝 (-1)) := by
        have hlim := ((h2t.sub_const 1).div (h2t.add_const 1) (by norm_num))
        convert hlim using 1
        norm_num
      exact tendsto_const_nhds.prodMk_nhds hy
    · have h2t : Tendsto (fun t : ℝ => Real.exp (-(2 * t))) atTop (𝓝 0) := by
        have h_eq : (fun t : ℝ => Real.exp (-(2 * t))) = fun t => Real.exp ((-2) * t) := by
          funext t; congr 1; ring
        rw [h_eq]
        exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
      have hy_eq : (fun t => (γ₁₂ t).2) = fun t => (1 - Real.exp (-(2 * t))) / (1 + Real.exp (-(2 * t))) := by
        funext t
        dsimp [γ₁₂]
        have hexp : Real.exp (2 * t) ≠ 0 := (Real.exp_pos _).ne'
        rw [Real.exp_neg]
        field_simp [hexp]
      have hy : Tendsto (fun t => (γ₁₂ t).2) atTop (𝓝 1) := by
        rw [hy_eq]
        have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).sub h2t).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add h2t) (by norm_num))
        convert hlim using 1
        norm_num
      exact tendsto_const_nhds.prodMk_nhds hy
    · ext p
      constructor
      · rintro ⟨hx0, hy⟩
        refine ⟨(1 / 2 : ℝ) * Real.log ((1 + p.2) / (1 - p.2)), ?_⟩
        have h1p : 0 < 1 + p.2 := by linarith [hy.1]
        have h1m : 0 < 1 - p.2 := by linarith [hy.2]
        have hexp : Real.exp (2 * ((1 / 2 : ℝ) * Real.log ((1 + p.2) / (1 - p.2)))) = (1 + p.2) / (1 - p.2) := by
          rw [show 2 * ((1 / 2 : ℝ) * Real.log ((1 + p.2) / (1 - p.2))) = Real.log ((1 + p.2) / (1 - p.2)) by ring,
            Real.exp_log (div_pos h1p h1m)]
        ext
        · exact hx0.symm
        · dsimp [γ₁₂]
          rw [hexp]
          field_simp [h1m.ne']
          ring
      · rintro ⟨t, rfl⟩
        refine ⟨rfl, ?_⟩
        have hep : 0 < Real.exp (2 * t) := Real.exp_pos _
        have hden : 0 < Real.exp (2 * t) + 1 := by positivity
        constructor <;> [rw [lt_div_iff₀ hden]; rw [div_lt_iff₀ hden]] <;> linarith
  -- Heteroclinic C₂₁ on x > 0
  let S_ret : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ x₁ ∧ p.2 ^ 2 = baseF b₀ c₀ p.1 }
  obtain ⟨R, hR0, hR_bd⟩ := baseLoop_bounded_radius h
  have hS_bdd : S_ret ⊆ Metric.closedBall 0 R := fun p hp => hR_bd p hp.1.le hp.2.1 hp.2.2.le
  obtain ⟨ε₀, hε₀, hloc₀⟩ := exists_local_integralCurve_quadField X hR0
  obtain ⟨η, hη, hneg_η⟩ := baseF_neg_near_baseFirstRoot h
  have hinv_ret : ∃ ε > 0, ∀ p ∈ S_ret, ∃ γ : ℝ → ℝ × ℝ, γ 0 = p ∧
      (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt γ (X.eval (γ t)) t) ∧
      (∀ t ∈ Set.Icc (-(ε / 2)) (ε / 2), γ t ∈ S_ret) := by
    refine ⟨ε₀, hε₀, fun p hp => ?_⟩
    obtain ⟨γ, hγ0, hγ_ode⟩ := hloc₀ p (hS_bdd hp)
    refine ⟨γ, hγ0, hγ_ode, fun t ht => ?_⟩
    have hδ : 0 < ε₀ / 2 := half_pos hε₀
    have hIcc_sub : Set.Icc (-(ε₀ / 2)) (ε₀ / 2) ⊆ Set.Ioo (-ε₀) ε₀ := fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hconst_H : ∀ s ∈ Set.Icc (-(ε₀ / 2)) (ε₀ / 2), (baseCubic b₀ c₀).eval (γ s) = 0 := by
      have hderiv0 : ∀ s ∈ Set.Icc (-(ε₀ / 2)) (ε₀ / 2),
          HasDerivAt ((baseCubic b₀ c₀).eval ∘ γ) 0 s :=
        (baseCubic b₀ c₀).hamField_const_along_integralCurve fun s hs => hγ_ode s (hIcc_sub hs)
      have hcont_H : ContinuousOn ((baseCubic b₀ c₀).eval ∘ γ) (Set.Icc (-(ε₀ / 2)) (ε₀ / 2)) :=
        fun s hs => (hderiv0 s hs).continuousAt.continuousWithinAt
      have h0_val : (baseCubic b₀ c₀).eval (γ 0) = 0 := by
        rw [hγ0, baseCubic_eval, hp.2.2, sub_self, mul_zero]
      intro s hs
      by_cases hs0 : s = 0
      · rw [hs0, h0_val]
      · rcases lt_or_gt_of_ne hs0 with hlt | hgt
        · obtain ⟨c, _, hce⟩ := exists_hasDerivAt_eq_slope ((baseCubic b₀ c₀).eval ∘ γ) (fun _ => 0) hlt
            (hcont_H.mono (fun u hu => ⟨hs.1.trans hu.1, hu.2.trans hδ.le⟩))
            (fun u hu => hderiv0 u ⟨hs.1.trans hu.1.le, hu.2.le.trans hδ.le⟩)
          have hzero_eq : ((baseCubic b₀ c₀).eval (γ 0) - (baseCubic b₀ c₀).eval (γ s)) / (0 - s) = 0 := hce.symm
          rw [div_eq_zero_iff] at hzero_eq
          have hden : (0 - s) ≠ 0 := by linarith
          linarith [hzero_eq.resolve_right hden]
        · obtain ⟨c, _, hce⟩ := exists_hasDerivAt_eq_slope ((baseCubic b₀ c₀).eval ∘ γ) (fun _ => 0) hgt
            (hcont_H.mono (fun u hu => ⟨(neg_nonpos.2 hδ.le).trans hu.1, hu.2.trans hs.2⟩))
            (fun u hu => hderiv0 u ⟨(neg_nonpos.2 hδ.le).trans hu.1.le, hu.2.le.trans hs.2⟩)
          have hzero_eq : ((baseCubic b₀ c₀).eval (γ s) - (baseCubic b₀ c₀).eval (γ 0)) / (s - 0) = 0 := hce.symm
          rw [div_eq_zero_iff] at hzero_eq
          have hden : (s - 0) ≠ 0 := by linarith
          linarith [hzero_eq.resolve_right hden]
    have hne0 : ∀ s ∈ Set.Icc (-(ε₀ / 2)) (ε₀ / 2), (γ s).1 ≠ 0 := by
      intro s hs hxs
      have h0 := sq_zero_of_integralCurve_baseCubic (fun u hu => hγ_ode u (hIcc_sub hu))
        hs hxs 0 ⟨neg_nonpos.2 hδ.le, hδ.le⟩
      rw [hγ0] at h0
      exact hp.1.ne' h0
    have hcont_x : ContinuousOn (fun s => (γ s).1) (Set.Icc (-(ε₀ / 2)) (ε₀ / 2)) :=
      ContinuousOn.fst fun s hs => (hγ_ode s (hIcc_sub hs)).continuousAt.continuousWithinAt
    have hpos_x : (γ t).1 > 0 := by
      by_contra hle
      push Not at hle
      have hneg : (γ t).1 < 0 := lt_of_le_of_ne hle (hne0 t ht)
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-(ε₀ / 2)) (ε₀ / 2) := ⟨neg_nonpos.2 hδ.le, hδ.le⟩
      rcases le_total 0 t with ht0 | ht0
      · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' ht0
          (hcont_x.mono (fun s hs => ⟨h0_mem.1.trans hs.1, hs.2.trans ht.2⟩)) ⟨hneg.le, hγ0 ▸ hp.1.le⟩
        exact hne0 u ⟨h0_mem.1.trans hu.1, hu.2.trans ht.2⟩ hu0
      · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc ht0
          (hcont_x.mono (fun s hs => ⟨ht.1.trans hs.1, hs.2.trans h0_mem.2⟩)) ⟨hneg.le, hγ0 ▸ hp.1.le⟩
        exact hne0 u ⟨ht.1.trans hu.1, hu.2.trans h0_mem.2⟩ hu0
    have hpy : (γ t).2 ^ 2 = baseF b₀ c₀ (γ t).1 := by
      have h0 := hconst_H t ht
      rw [baseCubic_eval] at h0
      rcases mul_eq_zero.1 h0 with h1 | h2
      · exact absurd h1 hpos_x.ne'
      · linarith
    have hle_x1 : (γ t).1 ≤ x₁ := by
      by_contra hgt
      push Not at hgt
      set target := min (x₁ + η / 2) ((x₁ + (γ t).1) / 2)
      have htarget_mem : target ∈ Set.Ioc x₁ (x₁ + η) := ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans (by linarith)⟩
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-(ε₀ / 2)) (ε₀ / 2) := ⟨neg_nonpos.2 hδ.le, hδ.le⟩
      have hu_ex : ∃ u ∈ Set.Icc (-(ε₀ / 2)) (ε₀ / 2), (γ u).1 = target := by
        rcases le_total 0 t with ht0 | ht0
        · obtain ⟨u, hu, hueq⟩ := intermediate_value_Icc ht0
            (hcont_x.mono (fun s hs => ⟨h0_mem.1.trans hs.1, hs.2.trans ht.2⟩))
            ⟨hγ0 ▸ hp.2.1.trans htarget_mem.1.le, (min_le_right _ _).trans (by linarith)⟩
          exact ⟨u, ⟨h0_mem.1.trans hu.1, hu.2.trans ht.2⟩, hueq⟩
        · obtain ⟨u, hu, hueq⟩ := intermediate_value_Icc' ht0
            (hcont_x.mono (fun s hs => ⟨ht.1.trans hs.1, hs.2.trans h0_mem.2⟩))
            ⟨hγ0 ▸ hp.2.1.trans htarget_mem.1.le, (min_le_right _ _).trans (by linarith)⟩
          exact ⟨u, ⟨ht.1.trans hu.1, hu.2.trans h0_mem.2⟩, hueq⟩
      obtain ⟨u, hu, hueq⟩ := hu_ex
      have hu_H := hconst_H u hu
      rw [baseCubic_eval, hueq] at hu_H
      have hu_pos : 0 < target := hx₁_pos.trans htarget_mem.1
      have hsq_eq : (γ u).2 ^ 2 = baseF b₀ c₀ target := by
        rcases mul_eq_zero.1 hu_H with h1 | h2
        · linarith
        · linarith
      have hneg_val := hneg_η target htarget_mem
      linarith [sq_nonneg (γ u).2]
    exact ⟨hpos_x, hle_x1, hpy⟩
  obtain ⟨γ₂₁, hγ21_0, hγ21_ode, hγ21_S⟩ :=
    exists_global_integralCurve_of_invariant X hR0 hS_bdd hinv_ret (p₀ := (x₁, 0))
      ⟨hx₁_pos, le_rfl, by dsimp [x₁]; rw [zero_pow two_ne_zero, baseF_baseFirstRoot h]⟩
  -- Prove γ₂₁ is a heteroclinic orbit from (0, 1) to (0, -1) with range S_ret
  have hγ21_y_sign : (∀ t > 0, (γ₂₁ t).2 < 0) ∧ (∀ t < 0, 0 < (γ₂₁ t).2) := by
    let g_y : ℝ → ℝ := fun t => (γ₂₁ t).2
    have hg_diff : Differentiable ℝ g_y := fun t =>
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ21_ode t)).differentiableAt
    have hg_deriv : ∀ t, deriv g_y t = 1 + b₀ * (γ₂₁ t).1 + c₀ * (γ₂₁ t).1 ^ 2 - g_y t ^ 2 := fun t =>
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ21_ode t)).congr_deriv
        (by dsimp [g_y]; rw [hamField_baseCubic_eval])).deriv
    have hx₁_deriv_neg : 1 + b₀ * x₁ + c₀ * x₁ ^ 2 < 0 := by
      have hrel : baseF b₀ c₀ x₁ + x₁ * deriv (baseF b₀ c₀) x₁ = 1 + b₀ * x₁ + c₀ * x₁ ^ 2 := by
        rw [deriv_baseF]; dsimp [baseF]; ring
      rw [baseF_baseFirstRoot h, zero_add] at hrel
      rw [← hrel]
      exact mul_neg_of_pos_of_neg hx₁_pos (deriv_baseF_baseFirstRoot_neg h)
    refine neg_of_hasDerivAt_zero_neg hg_diff (by simp [hγ21_0])
      (by rw [hg_deriv 0]; dsimp [g_y]; rw [hγ21_0]; simp; exact hx₁_deriv_neg) fun t ht => ?_
    have hmem := hγ21_S t
    have hf0 : baseF b₀ c₀ (γ₂₁ t).1 = 0 := by
      have hsq := hmem.2.2
      rw [ht, zero_pow two_ne_zero] at hsq
      exact hsq.symm
    have hxeq : (γ₂₁ t).1 = x₁ := by
      rcases eq_or_lt_of_le hmem.2.1 with heq | hlt
      · exact heq
      · have := baseF_pos_of_mem_Ico h ⟨hmem.1.le, hlt⟩; linarith
    rw [hg_deriv t, hxeq]
    change 1 + b₀ * x₁ + c₀ * x₁ ^ 2 - (γ₂₁ t).2 ^ 2 < 0
    rw [ht, zero_pow two_ne_zero, sub_zero]
    exact hx₁_deriv_neg
  have hγ21_x_anti : AntitoneOn (fun t => (γ₂₁ t).1) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (Continuous.continuousOn (continuous_fst.comp (continuous_iff_continuousAt.2 fun t => (hγ21_ode t).continuousAt)))
      (fun t _ => ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ21_ode t)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun s => (γ₂₁ s).1) (2 * (γ₂₁ t).1 * (γ₂₁ t).2) t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ21_ode t)).congr_deriv
        (by dsimp; rw [hamField_baseCubic_eval])
    rw [hd.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (hγ21_S t).1.le)
      (hγ21_y_sign.1 t ht).le
  have hγ21_x_mono : MonotoneOn (fun t => (γ₂₁ t).1) (Set.Iic 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0)
      (Continuous.continuousOn (continuous_fst.comp (continuous_iff_continuousAt.2 fun t => (hγ21_ode t).continuousAt)))
      (fun t _ => ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ21_ode t)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [interior_Iic] at ht
    have hd : HasDerivAt (fun s => (γ₂₁ s).1) (2 * (γ₂₁ t).1 * (γ₂₁ t).2) t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ21_ode t)).congr_deriv
        (by dsimp; rw [hamField_baseCubic_eval])
    rw [hd.deriv]
    exact mul_nonneg (mul_nonneg (by positivity) (hγ21_S t).1.le) (hγ21_y_sign.2 t ht).le
  -- Limit atTop of γ₂₁ is (0, -1) and atBot is (0, 1)
  have hγ21_top : Tendsto γ₂₁ atTop (𝓝 (0, -1)) := by
    set L := sInf ((fun t => (γ₂₁ t).1) '' Set.Ici 0)
    have hbdd : BddBelow ((fun t => (γ₂₁ t).1) '' Set.Ici 0) := ⟨0, by rintro _ ⟨t, _, rfl⟩; exact (hγ21_S t).1.le⟩
    have hL_nonneg : 0 ≤ L := le_csInf ⟨(γ₂₁ 0).1, ⟨0, self_mem_Ici, rfl⟩⟩ (by rintro _ ⟨t, _, rfl⟩; exact (hγ21_S t).1.le)
    have hL_lt_x1 : L < x₁ := by
      have h1 : (γ₂₁ 1).1 < x₁ := by
        have hstrict : StrictAntiOn (fun t => (γ₂₁ t).1) (Set.Ici 0) := by
          refine strictAntiOn_of_deriv_neg (convex_Ici 0)
            (Continuous.continuousOn (continuous_fst.comp (continuous_iff_continuousAt.2 fun t => (hγ21_ode t).continuousAt)))
            fun t ht => ?_
          rw [interior_Ici] at ht
          have hd : HasDerivAt (fun s => (γ₂₁ s).1) (2 * (γ₂₁ t).1 * (γ₂₁ t).2) t :=
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ21_ode t)).congr_deriv
              (by dsimp; rw [hamField_baseCubic_eval])
          rw [hd.deriv]
          exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (hγ21_S t).1) (hγ21_y_sign.1 t ht)
        simpa [hγ21_0] using hstrict (self_mem_Ici) (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (by norm_num : (0 : ℝ) < 1)
      exact (csInf_le hbdd ⟨1, by norm_num, rfl⟩).trans_lt h1
    have hlim_x : Tendsto (fun t => (γ₂₁ t).1) atTop (𝓝 L) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hne : ((fun t => (γ₂₁ t).1) '' Set.Ici 0).Nonempty := ⟨(γ₂₁ 0).1, 0, self_mem_Ici, rfl⟩
      obtain ⟨y, ⟨T, hT, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
      refine ⟨T, fun t ht => ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (csInf_le hbdd ⟨t, hT.trans ht, rfl⟩))]
      linarith [hγ21_x_anti hT (hT.trans ht) ht]
    have hL_eq0 : L = 0 := by
      by_contra hne0
      have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne0)
      have hfL : 0 < baseF b₀ c₀ L := baseF_pos_of_mem_Ico h ⟨hL_pos.le, hL_lt_x1⟩
      have hlim_y : Tendsto (fun t => (γ₂₁ t).2) atTop (𝓝 (-Real.sqrt (baseF b₀ c₀ L))) := by
        have hsqrt_lim : Tendsto (fun t => -Real.sqrt (baseF b₀ c₀ (γ₂₁ t).1)) atTop
            (𝓝 (-Real.sqrt (baseF b₀ c₀ L))) :=
          ((continuous_baseF b₀ c₀).sqrt.neg.tendsto L).comp hlim_x
        refine hsqrt_lim.congr' (eventually_atTop.2 ⟨1, fun t ht => ?_⟩)
        have hsq := (hγ21_S t).2.2
        have hy_neg : (γ₂₁ t).2 < 0 := hγ21_y_sign.1 t (by linarith)
        rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_neg hy_neg, neg_neg]
      have hlim_dx : Tendsto (fun t => deriv (fun s => (γ₂₁ s).1) t) atTop
          (𝓝 (2 * L * (-Real.sqrt (baseF b₀ c₀ L)))) := by
        have hfn : (fun t => deriv (fun s => (γ₂₁ s).1) t) =
            fun t => 2 * (γ₂₁ t).1 * (γ₂₁ t).2 := funext fun t =>
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ21_ode t)).congr_deriv
            (by dsimp; rw [hamField_baseCubic_eval])).deriv
        rw [hfn]
        exact ((tendsto_const_nhds.mul hlim_x).mul hlim_y)
      have hv_neg : 2 * L * (-Real.sqrt (baseF b₀ c₀ L)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (by norm_num) hL_pos) (neg_lt_zero.2 (Real.sqrt_pos.2 hfL))
      obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim_dx.eventually (Iio_mem_nhds (by linarith : 2 * L * (-Real.sqrt (baseF b₀ c₀ L)) < (2 * L * (-Real.sqrt (baseF b₀ c₀ L))) / 2)))
      -- MVT on [T, T + n] gives (γ₂₁ (T + n)).1 - (γ₂₁ T).1 ≤ n * (v / 2) → -∞
      have hdiff_x : Differentiable ℝ (fun s => (γ₂₁ s).1) := fun s =>
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ21_ode s)).differentiableAt
      have hstep_n : ∀ n : ℕ, (γ₂₁ (T + n)).1 ≤ (γ₂₁ T).1 + n * (L * (-Real.sqrt (baseF b₀ c₀ L))) := by
        intro n
        induction n with
        | zero => simp
        | succ m hm =>
          have hlt_step : T + (m : ℝ) < T + ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
          obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun s => (γ₂₁ s).1)
            (fun s => deriv (fun u => (γ₂₁ u).1) s) hlt_step
            hdiff_x.continuous.continuousOn (fun s _ => (hdiff_x s).hasDerivAt)
          have hc_ge : T ≤ c := by linarith [hc.1]
          have hderiv_le := hT c hc_ge
          have hsub : (γ₂₁ (T + ((m + 1 : ℕ) : ℝ))).1 - (γ₂₁ (T + (m : ℝ))).1 ≤
              L * (-Real.sqrt (baseF b₀ c₀ L)) := by
            have hdiv : ((γ₂₁ (T + ((m + 1 : ℕ) : ℝ))).1 - (γ₂₁ (T + (m : ℝ))).1) /
                ((T + ((m + 1 : ℕ) : ℝ)) - (T + (m : ℝ))) = deriv (fun u => (γ₂₁ u).1) c := hce.symm
            have hden1 : (T + ((m + 1 : ℕ) : ℝ)) - (T + (m : ℝ)) = (1 : ℝ) := by push_cast; ring
            rw [hden1, div_one] at hdiv
            linarith
          push_cast at hsub ⊢
          linarith
      obtain ⟨N, hN⟩ := exists_nat_gt ((γ₂₁ T).1 / (-(L * (-Real.sqrt (baseF b₀ c₀ L)))))
      have hneg_v : 0 < -(L * (-Real.sqrt (baseF b₀ c₀ L))) := by linarith [hv_neg]
      have h1 := hstep_n N
      have h2 : (γ₂₁ T).1 + (N : ℝ) * (L * (-Real.sqrt (baseF b₀ c₀ L))) < 0 := by
        have := (div_lt_iff₀ hneg_v).1 hN
        linarith
      have h3 := (hγ21_S (T + N)).1
      linarith
    rw [hL_eq0] at hlim_x
    have hlim_y : Tendsto (fun t => (γ₂₁ t).2) atTop (𝓝 (-1)) := by
      have hsqrt_lim : Tendsto (fun t => -Real.sqrt (baseF b₀ c₀ (γ₂₁ t).1)) atTop
          (𝓝 (-Real.sqrt (baseF b₀ c₀ 0))) :=
        ((continuous_baseF b₀ c₀).sqrt.neg.tendsto 0).comp hlim_x
      have h0_eq : -Real.sqrt (baseF b₀ c₀ 0) = -1 := by simp [baseF]
      rw [h0_eq] at hsqrt_lim
      refine hsqrt_lim.congr' (eventually_atTop.2 ⟨1, fun t ht => ?_⟩)
      have hsq := (hγ21_S t).2.2
      have hy_neg : (γ₂₁ t).2 < 0 := hγ21_y_sign.1 t (by linarith)
      rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_neg hy_neg, neg_neg]
    exact hlim_x.prodMk_nhds hlim_y
  have hγ21_bot : Tendsto γ₂₁ atBot (𝓝 (0, 1)) := by
    -- By time-reversal symmetry: `γ_rev(t) = ((γ₂₁ (-t)).1, -(γ₂₁ (-t)).2)` satisfies the same ODE with `γ_rev 0 = (x₁, 0)`!
    let γ_rev : ℝ → ℝ × ℝ := fun t => ((γ₂₁ (-t)).1, -(γ₂₁ (-t)).2)
    have hrev_ode : ∀ t, HasDerivAt γ_rev (X.eval (γ_rev t)) t := by
      intro t
      have hx0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (-t) (hγ21_ode (-t))
      have hy0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (-t) (hγ21_ode (-t))
      have hm : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
      have hx : HasDerivAt (fun s => (γ_rev s).1) (-(X.eval (γ₂₁ (-t))).1) t :=
        (hx0.scomp t hm).congr_deriv (by simp)
      have hy : HasDerivAt (fun s => (γ_rev s).2) (X.eval (γ₂₁ (-t))).2 t :=
        ((hy0.scomp t hm).neg).congr_deriv (by simp)
      refine HasDerivAt.congr_deriv (HasDerivAt.prodMk hx hy) ?_
      rw [hamField_baseCubic_eval, hamField_baseCubic_eval]
      dsimp [γ_rev]
      ext <;> ring
    have hrev_eq : ∀ t, γ_rev t = γ₂₁ t :=
      quadField_ode_unique_univ hrev_ode hγ21_ode (by dsimp [γ_rev]; rw [neg_zero, hγ21_0]; simp)
    have hsymm : ∀ t, γ₂₁ (-t) = ((γ₂₁ t).1, -(γ₂₁ t).2) := fun t => by
      have h := hrev_eq t
      dsimp [γ_rev] at h
      have h1 : (γ₂₁ (-t)).1 = (γ₂₁ t).1 := by simpa using congrArg Prod.fst h
      have h2 : -(γ₂₁ (-t)).2 = (γ₂₁ t).2 := by simpa using congrArg Prod.snd h
      exact Prod.ext h1 (by linarith)
    have hbot_eq : γ₂₁ = fun t => ((γ₂₁ (-t)).1, -(γ₂₁ (-t)).2) := by
      funext t
      have h' := hsymm (-t)
      simp only [neg_neg] at h'
      exact h'
    have hlim_symm : Tendsto (fun t : ℝ => ((γ₂₁ (-t)).1, -(γ₂₁ (-t)).2)) atBot (𝓝 (0, 1)) := by
      have h1 : Tendsto (fun t : ℝ => γ₂₁ (-t)) atBot (𝓝 (0, -1)) :=
        hγ21_top.comp tendsto_neg_atBot_atTop
      have hcont : Continuous (fun p : ℝ × ℝ => (p.1, -p.2)) := continuous_fst.prodMk continuous_snd.neg
      have h2 := (hcont.tendsto (0, (-1 : ℝ))).comp h1
      simp only [neg_neg] at h2
      exact h2
    rwa [← hbot_eq] at hlim_symm
  have hC21 : IsHeteroclinicOrbit X (0, 1) (0, -1) S_ret := by
    refine ⟨γ₂₁, hγ21_ode, ⟨1, fun heq => ?_⟩, hγ21_bot, hγ21_top, ?_⟩
    · have h1 := congrArg Prod.snd heq
      rw [hγ21_0] at h1
      linarith [hγ21_y_sign.1 1 one_pos]
    · ext p
      constructor
      · intro hp
        rcases eq_or_lt_of_le hp.2.1 with hpx1 | hpx1_lt
        · have hy0 : p.2 = 0 := sq_eq_zero_iff.1 (by rw [hp.2.2, hpx1, baseF_baseFirstRoot h])
          exact ⟨0, by rw [hγ21_0]; exact Prod.ext hpx1.symm hy0.symm⟩
        · have hcont_x : Continuous (fun t => (γ₂₁ t).1) :=
            continuous_fst.comp (continuous_iff_continuousAt.2 fun t => (hγ21_ode t).continuousAt)
          have hlim_top_x : Tendsto (fun t => (γ₂₁ t).1) atTop (𝓝 0) :=
            (continuous_fst.tendsto (0, (-1 : ℝ))).comp hγ21_top
          have hlim_bot_x : Tendsto (fun t => (γ₂₁ t).1) atBot (𝓝 0) :=
            (continuous_fst.tendsto (0, (1 : ℝ))).comp hγ21_bot
          rcases le_total 0 p.2 with hp2 | hp2
          · obtain ⟨s, hs⟩ := eventually_atBot.1 (hlim_bot_x.eventually (Iio_mem_nhds hp.1))
            let a := min s (-1)
            obtain ⟨t, ht_mem, ht_x⟩ := intermediate_value_Icc (by linarith [min_le_right s (-1)] : a ≤ 0)
              hcont_x.continuousOn ⟨(hs a (min_le_left _ _)).le, hγ21_0 ▸ hpx1_lt.le⟩
            dsimp only at ht_x
            have ht_lt : t < 0 := lt_of_le_of_ne ht_mem.2 fun heq => by
              rw [heq, hγ21_0] at ht_x; linarith
            have hy_pos : 0 < (γ₂₁ t).2 := hγ21_y_sign.2 t ht_lt
            have hy_sq : (γ₂₁ t).2 ^ 2 = p.2 ^ 2 := by rw [(hγ21_S t).2.2, ht_x, hp.2.2]
            exact ⟨t, Prod.ext ht_x (by nlinarith only [hy_pos, hp2, hy_sq])⟩
          · obtain ⟨s, hs⟩ := eventually_atTop.1 (hlim_top_x.eventually (Iio_mem_nhds hp.1))
            let b := max s 1
            obtain ⟨t, ht_mem, ht_x⟩ := intermediate_value_Icc' (by linarith [le_max_right s 1] : 0 ≤ b)
              hcont_x.continuousOn ⟨(hs b (le_max_left _ _)).le, hγ21_0 ▸ hpx1_lt.le⟩
            dsimp only at ht_x
            have ht_gt : 0 < t := lt_of_le_of_ne ht_mem.1 fun heq => by
              rw [← heq, hγ21_0] at ht_x; linarith
            have hy_neg : (γ₂₁ t).2 < 0 := hγ21_y_sign.1 t ht_gt
            have hy_sq : (γ₂₁ t).2 ^ 2 = p.2 ^ 2 := by rw [(hγ21_S t).2.2, ht_x, hp.2.2]
            exact ⟨t, Prod.ext ht_x (by nlinarith only [hy_neg, hp2, hy_sq])⟩
      · rintro ⟨t, rfl⟩
        exact hγ21_S t
  refine ⟨(0, -1), (0, 1), {0} ×ˢ Set.Ioo (-1 : ℝ) 1, S_ret, hp_ne, hs1, hs2, hC12, hC21, ?_,
    nonempty_baseLoop_homeomorph_circle h⟩
  ext p
  simp only [baseLoop, S_ret, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_prod, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hx0, hy⟩ | ⟨hx0, hxx1, hpy⟩)
    · rcases eq_or_lt_of_le hy.1 with hy1 | hy1
      · left; left; left; exact Prod.ext hx0 hy1.symm
      · rcases eq_or_lt_of_le hy.2 with hy2 | hy2
        · left; left; right; exact Prod.ext hx0 hy2
        · left; right; exact ⟨hx0, hy1, hy2⟩
    · rcases eq_or_lt_of_le hx0 with hx_eq0 | hx_pos
      · have hsq : p.2 ^ 2 = 1 := by rw [hpy, ← hx_eq0]; simp [baseF]
        rcases sq_eq_one_iff.1 hsq with hp2 | hp2
        · left; left; right; exact Prod.ext hx_eq0.symm hp2
        · left; left; left; exact Prod.ext hx_eq0.symm hp2
      · right; exact ⟨hx_pos, hxx1, hpy⟩
  · rintro ((hp_end | ⟨hx0, hy⟩) | ⟨hx0, hxx1, hpy⟩)
    · rcases hp_end with hp_eq | hp_eq
      · rw [hp_eq]; left; exact ⟨rfl, by norm_num, by norm_num⟩
      · rw [hp_eq]; left; exact ⟨rfl, by norm_num, by norm_num⟩
    · left; exact ⟨hx0, hy.1.le, hy.2.le⟩
    · right; exact ⟨hx0.le, hxx1, hpy⟩

lemma interiorRegion_baseLoop {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) :
    interiorRegion (baseLoop b₀ c₀) = baseInterior b₀ c₀ := by
  set K := baseLoop b₀ c₀
  set I := baseInterior b₀ c₀
  set x₁ := baseFirstRoot b₀ c₀
  set xc := baseCenterX b₀ c₀
  have hx₁_pos := baseFirstRoot_pos h
  have hxc_pos := baseCenterX_pos h
  have hxc_lt := baseCenterX_lt_baseFirstRoot h
  let O : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 < 0 ∨ x₁ < p.1 ∨ baseF b₀ c₀ p.1 < p.2 ^ 2 }
  have hI_sub : I ⊆ Kᶜ := by
    intro p hp hmem
    rcases hmem with ⟨hx0, _⟩ | ⟨_, _, hpy⟩
    · have : p.1 = 0 := Set.mem_singleton_iff.1 hx0
      linarith [hp.1]
    · linarith [hp.2.2]
  have hO_sub : O ⊆ Kᶜ := by
    intro p hp hmem
    rcases hp with hlt0 | hgt1 | hgtf
    · rcases hmem with ⟨hx0, _⟩ | ⟨hx0, _, _⟩
      · have : p.1 = 0 := Set.mem_singleton_iff.1 hx0
        linarith
      · linarith
    · rcases hmem with ⟨hx0, _⟩ | ⟨_, hxx1, _⟩
      · have : p.1 = 0 := Set.mem_singleton_iff.1 hx0
        linarith
      · linarith
    · rcases hmem with ⟨hx0, hy⟩ | ⟨_, _, hpy⟩
      · have hx0' : p.1 = 0 := Set.mem_singleton_iff.1 hx0
        rw [hx0'] at hgtf
        simp only [baseF, mul_zero, zero_div, add_zero, zero_pow two_ne_zero] at hgtf
        nlinarith only [hy.1, hy.2, hgtf]
      · linarith
  have h_disj : Disjoint I O := by
    rw [Set.disjoint_left]
    intro p hp hpO
    rcases hpO with hlt0 | hgt1 | hgtf
    · linarith [hp.1]
    · linarith [hp.2.1]
    · linarith [hp.2.2]
  have h_union : Kᶜ = I ∪ O := by
    apply Set.Subset.antisymm
    · intro p hp
      by_cases hO : p ∈ O
      · exact Or.inr hO
      · left
        simp only [O, Set.mem_ofPred_eq, not_or, not_lt] at hO
        rcases hO with ⟨hx0, hxx1, hpy⟩
        have hx_pos : 0 < p.1 := by
          rcases eq_or_lt_of_le hx0 with h0 | hpos
          · exfalso; apply hp; left
            refine ⟨h0.symm, ?_⟩
            rw [← h0] at hpy
            simp only [baseF, mul_zero, zero_div, add_zero, zero_pow two_ne_zero] at hpy
            exact abs_le.1 ((sq_le_one_iff_abs_le_one p.2).1 hpy)
          · exact hpos
        have hx_lt : p.1 < x₁ := by
          rcases eq_or_lt_of_le hxx1 with h1 | hlt
          · exfalso; apply hp; right
            have hf0 : baseF b₀ c₀ p.1 = 0 := by rw [h1, baseF_baseFirstRoot h]
            have hpy_eq : p.2 ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg p.2)
            exact ⟨hx0, hxx1, by linarith⟩
          · exact hlt
        have hy_lt : p.2 ^ 2 < baseF b₀ c₀ p.1 := by
          rcases eq_or_lt_of_le hpy with heq | hlt
          · exfalso; apply hp; right; exact ⟨hx0, hxx1, heq⟩
          · exact hlt
        exact ⟨hx_pos, hx_lt, hy_lt⟩
    · exact Set.union_subset hI_sub hO_sub
  have hI_open : IsOpen I := by
    have hI_eq : I = { p : ℝ × ℝ | 0 < p.1 } ∩ { p : ℝ × ℝ | p.1 < x₁ } ∩
        { p : ℝ × ℝ | p.2 ^ 2 < baseF b₀ c₀ p.1 } := by
      ext p; simp [I, baseInterior, x₁, and_assoc]
    rw [hI_eq]
    exact ((isOpen_lt (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : ℝ))) continuous_fst).inter
      (isOpen_lt continuous_fst (continuous_const : Continuous (fun _ : ℝ × ℝ => x₁)))).inter
      (isOpen_lt (continuous_snd.pow 2) ((continuous_baseF b₀ c₀).comp continuous_fst))
  have hO_open : IsOpen O := by
    have hO_eq : O = { p : ℝ × ℝ | p.1 < 0 } ∪ ({ p : ℝ × ℝ | x₁ < p.1 } ∪
        { p : ℝ × ℝ | baseF b₀ c₀ p.1 < p.2 ^ 2 }) := by
      ext p; simp [O]
    rw [hO_eq]
    exact (isOpen_lt continuous_fst (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : ℝ)))).union
      ((isOpen_lt (continuous_const : Continuous (fun _ : ℝ × ℝ => x₁)) continuous_fst).union
        (isOpen_lt ((continuous_baseF b₀ c₀).comp continuous_fst) (continuous_snd.pow 2)))
  have hI_preconn : IsPreconnected I := by
    have hpath : IsPathConnected I := by
      refine ⟨(xc, 0), ⟨hxc_pos, hxc_lt, ?_⟩, fun p hp => ?_⟩
      · simpa using baseF_pos_of_mem_Ico h ⟨hxc_pos.le, hxc_lt⟩
      · have hseg1 : JoinedIn I p (p.1, 0) := by
          refine ⟨⟨⟨fun t => (p.1, (1 - (t : ℝ)) * p.2), by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
          have ht0 : 0 ≤ (1 - (t : ℝ)) := sub_nonneg.2 t.2.2
          have ht1 : (1 - (t : ℝ)) ≤ 1 := by linarith [t.2.1]
          have hsq_le : ((1 - (t : ℝ)) * p.2) ^ 2 ≤ p.2 ^ 2 := by
            have : ((1 - (t : ℝ)) * p.2) ^ 2 = (1 - (t : ℝ)) ^ 2 * p.2 ^ 2 := by ring
            rw [this]
            have h1 : (1 - (t : ℝ)) ^ 2 ≤ 1 := by nlinarith
            exact mul_le_of_le_one_left (sq_nonneg _) h1
          exact ⟨hp.1, hp.2.1, hsq_le.trans_lt hp.2.2⟩
        have hseg2 : JoinedIn I (p.1, 0) (xc, 0) := by
          refine ⟨⟨⟨fun t => ((1 - (t : ℝ)) * p.1 + (t : ℝ) * xc, 0), by fun_prop⟩,
            by simp, by simp⟩, fun t => ?_⟩
          have hpos_x : 0 < (1 - (t : ℝ)) * p.1 + (t : ℝ) * xc := by
            rcases eq_or_lt_of_le t.2.1 with h0 | hpos
            · rw [← h0]; simpa using hp.1
            · nlinarith [hp.1, hxc_pos, t.2.1, t.2.2]
          have hlt_x : (1 - (t : ℝ)) * p.1 + (t : ℝ) * xc < x₁ := by
            rcases eq_or_lt_of_le t.2.1 with h0 | hpos
            · rw [← h0]; simpa using hp.2.1
            · nlinarith [hp.2.1, hxc_lt, t.2.2]
          have hf_pos := baseF_pos_of_mem_Ico h ⟨hpos_x.le, hlt_x⟩
          exact ⟨hpos_x, hlt_x, by simpa using hf_pos⟩
        exact (hseg1.trans hseg2).symm
    exact hpath.isConnected.isPreconnected
  obtain ⟨R, _hR0, hR_bd⟩ := baseLoop_bounded_radius h
  have hO_preconn : IsPreconnected O := by
    have hcomp : IsCompact (baseF b₀ c₀ '' Set.Icc 0 x₁) :=
      isCompact_Icc.image (continuous_baseF b₀ c₀)
    obtain ⟨M0, hM0⟩ := hcomp.isBounded.subset_closedBall 0
    set Y : ℝ := max (max M0 0) 1 + 2
    have hY_pos : 0 < Y := by positivity
    have hY_gt : ∀ x ∈ Set.Icc 0 x₁, baseF b₀ c₀ x < Y ^ 2 := by
      intro x hx
      have hm := mem_closedBall_zero_iff.1 (hM0 ⟨x, hx, rfl⟩)
      rw [Real.norm_eq_abs] at hm
      have hf_le : baseF b₀ c₀ x ≤ max M0 0 := (le_abs_self _).trans (hm.trans (le_max_left _ _))
      have h1 : (max M0 0) + 1 ≤ Y := by dsimp [Y]; linarith [le_max_left (max M0 0) 1]
      have h2 : 1 ≤ Y := by dsimp [Y]; linarith [le_max_right (max M0 0) 1]
      nlinarith
    have hjoin_neg1 : ∀ s : ℝ, s = Y ∨ s = -Y → JoinedIn O (-1, s) (-1, 0) := by
      intro s _hs
      refine ⟨⟨⟨fun t => (-1, (1 - (t : ℝ)) * s), by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
      left; norm_num
    have hjoin_horiz : ∀ (x₀ s : ℝ), s = Y ∨ s = -Y → JoinedIn O (x₀, s) (-1, s) := by
      intro x₀ s hs
      refine ⟨⟨⟨fun t => ((1 - (t : ℝ)) * x₀ + (t : ℝ) * (-1), s), by fun_prop⟩,
        by simp, by simp⟩, fun t => ?_⟩
      set xt := (1 - (t : ℝ)) * x₀ + (t : ℝ) * (-1)
      by_cases hlt0 : xt < 0
      · exact Or.inl hlt0
      · by_cases hgt1 : x₁ < xt
        · exact Or.inr (Or.inl hgt1)
        · right; right
          have hmem : xt ∈ Set.Icc 0 x₁ := ⟨not_lt.1 hlt0, not_lt.1 hgt1⟩
          have hs2 : s ^ 2 = Y ^ 2 := by rcases hs with rfl | rfl <;> ring
          dsimp; rw [hs2]
          exact hY_gt xt hmem
    have hpath : IsPathConnected O := by
      refine ⟨(-1, 0), Or.inl (by norm_num), fun p hp => ?_⟩
      rcases hp with hlt0 | hgt1 | hgtf
      · refine (JoinedIn.symm ⟨⟨⟨fun t => ((1 - (t : ℝ)) * p.1 + (t : ℝ) * (-1), (1 - (t : ℝ)) * p.2),
            by fun_prop⟩, by ext <;> simp, by ext <;> simp⟩, fun t => ?_⟩)
        left; dsimp
        rcases eq_or_lt_of_le t.2.1 with h0 | hpos
        · rw [← h0]; simpa using hlt0
        · nlinarith [hlt0, t.2.2]
      · have hv : JoinedIn O p (p.1, Y) := by
          refine ⟨⟨⟨fun t => (p.1, (1 - (t : ℝ)) * p.2 + (t : ℝ) * Y), by fun_prop⟩,
            by ext <;> simp, by ext <;> simp⟩, fun t => Or.inr (Or.inl hgt1)⟩
        exact ((hv.trans (hjoin_horiz p.1 Y (Or.inl rfl))).trans (hjoin_neg1 Y (Or.inl rfl))).symm
      · by_cases hlt0 : p.1 < 0
        · refine (JoinedIn.symm ⟨⟨⟨fun t => ((1 - (t : ℝ)) * p.1 + (t : ℝ) * (-1), (1 - (t : ℝ)) * p.2),
              by fun_prop⟩, by ext <;> simp, by ext <;> simp⟩, fun t => ?_⟩)
          left; dsimp
          rcases eq_or_lt_of_le t.2.1 with h0 | hpos
          · rw [← h0]; simpa using hlt0
          · nlinarith [hlt0, t.2.2]
        · by_cases hgt1 : x₁ < p.1
          · have hv : JoinedIn O p (p.1, Y) :=
              ⟨⟨⟨fun t => (p.1, (1 - (t : ℝ)) * p.2 + (t : ℝ) * Y), by fun_prop⟩,
                by ext <;> simp, by ext <;> simp⟩, fun t => Or.inr (Or.inl hgt1)⟩
            exact ((hv.trans (hjoin_horiz p.1 Y (Or.inl rfl))).trans (hjoin_neg1 Y (Or.inl rfl))).symm
          · have hmem : p.1 ∈ Set.Icc 0 x₁ := ⟨not_lt.1 hlt0, not_lt.1 hgt1⟩
            have hf_nn : 0 ≤ baseF b₀ c₀ p.1 := by
              rcases eq_or_lt_of_le hmem.2 with heq | hlt
              · rw [heq, baseF_baseFirstRoot h]
              · exact (baseF_pos_of_mem_Ico h ⟨hmem.1, hlt⟩).le
            have hp2_ne : p.2 ≠ 0 := by
              intro h0
              rw [h0, zero_pow two_ne_zero] at hgtf
              linarith
            rcases lt_or_gt_of_ne hp2_ne with hp2_neg | hp2_pos
            · have hv1 : JoinedIn O p (p.1, -Y) := by
                rcases le_or_gt p.2 (-Y) with hle | hgt
                · refine ⟨⟨⟨fun t => (p.1, (1 - (t : ℝ)) * p.2 + (t : ℝ) * (-Y)), by fun_prop⟩,
                    by ext <;> simp, by ext <;> simp⟩, fun t => Or.inr (Or.inr ?_)⟩
                  have hleY : (1 - (t : ℝ)) * p.2 + (t : ℝ) * (-Y) ≤ -Y := by
                    rcases eq_or_lt_of_le t.2.1 with h0 | _
                    · rw [← h0]; simpa using hle
                    · nlinarith [hle, t.2.2]
                  have hsq : Y ^ 2 ≤ ((1 - (t : ℝ)) * p.2 + (t : ℝ) * (-Y)) ^ 2 := by nlinarith [hY_pos]
                  exact (hY_gt p.1 hmem).trans_le hsq
                · refine ⟨⟨⟨fun t => (p.1, (1 - (t : ℝ)) * p.2 + (t : ℝ) * (-Y)), by fun_prop⟩,
                    by ext <;> simp, by ext <;> simp⟩, fun t => Or.inr (Or.inr ?_)⟩
                  have hle_p : (1 - (t : ℝ)) * p.2 + (t : ℝ) * (-Y) ≤ p.2 := by
                    rcases eq_or_lt_of_le t.2.1 with h0 | _
                    · rw [← h0]; simp
                    · nlinarith [hgt, t.2.1, t.2.2]
                  have hsq : p.2 ^ 2 ≤ ((1 - (t : ℝ)) * p.2 + (t : ℝ) * (-Y)) ^ 2 := by nlinarith [hp2_neg]
                  exact hgtf.trans_le hsq
              exact ((hv1.trans (hjoin_horiz p.1 (-Y) (Or.inr rfl))).trans (hjoin_neg1 (-Y) (Or.inr rfl))).symm
            · have hv1 : JoinedIn O p (p.1, Y) := by
                rcases le_or_gt Y p.2 with hle | hlt
                · refine ⟨⟨⟨fun t => (p.1, (1 - (t : ℝ)) * p.2 + (t : ℝ) * Y), by fun_prop⟩,
                    by ext <;> simp, by ext <;> simp⟩, fun t => Or.inr (Or.inr ?_)⟩
                  have hgeY : Y ≤ (1 - (t : ℝ)) * p.2 + (t : ℝ) * Y := by
                    rcases eq_or_lt_of_le t.2.1 with h0 | _
                    · rw [← h0]; simpa using hle
                    · nlinarith [hle, t.2.2]
                  have hsq : Y ^ 2 ≤ ((1 - (t : ℝ)) * p.2 + (t : ℝ) * Y) ^ 2 := by nlinarith [hY_pos]
                  exact (hY_gt p.1 hmem).trans_le hsq
                · refine ⟨⟨⟨fun t => (p.1, (1 - (t : ℝ)) * p.2 + (t : ℝ) * Y), by fun_prop⟩,
                    by ext <;> simp, by ext <;> simp⟩, fun t => Or.inr (Or.inr ?_)⟩
                  have hge_p : p.2 ≤ (1 - (t : ℝ)) * p.2 + (t : ℝ) * Y := by
                    rcases eq_or_lt_of_le t.2.1 with h0 | _
                    · rw [← h0]; simp
                    · nlinarith [hlt, t.2.1, t.2.2]
                  have hsq : p.2 ^ 2 ≤ ((1 - (t : ℝ)) * p.2 + (t : ℝ) * Y) ^ 2 := by nlinarith [hp2_pos]
                  exact hgtf.trans_le hsq
              exact ((hv1.trans (hjoin_horiz p.1 Y (Or.inl rfl))).trans (hjoin_neg1 Y (Or.inl rfl))).symm
    exact hpath.isConnected.isPreconnected
  ext p
  simp only [interiorRegion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hpK, hp_bdd⟩
    rw [h_union] at hpK
    rcases hpK with hpI | hpO
    · exact hpI
    · exfalso
      have hO_sub_cc : O ⊆ connectedComponentIn Kᶜ p :=
        hO_preconn.subset_connectedComponentIn hpO (by rw [h_union]; exact Set.subset_union_right)
      have hO_bdd : Bornology.IsBounded O := hp_bdd.subset hO_sub_cc
      obtain ⟨B, hB⟩ := hO_bdd.subset_closedBall (0 : ℝ × ℝ)
      have hx : (- (max B 0 + 1), (0 : ℝ)) ∈ O := Or.inl (by linarith [le_max_right B 0])
      have hm := mem_closedBall_zero_iff.1 (hB hx)
      rw [Prod.norm_def] at hm
      have hm1 : |-(max B 0 + 1)| ≤ B := (le_max_left _ _).trans hm
      rw [abs_neg, abs_of_pos (by positivity)] at hm1
      linarith [le_max_left B 0]
  · intro hpI
    refine ⟨hI_sub hpI, ?_⟩
    have hcc_sub : connectedComponentIn Kᶜ p ⊆ I := by
      have hconn : IsPreconnected (connectedComponentIn Kᶜ p) := isPreconnected_connectedComponentIn
      have hsub_union : connectedComponentIn Kᶜ p ⊆ I ∪ O := by
        rw [← h_union]; exact connectedComponentIn_subset Kᶜ p
      exact hconn.subset_left_of_subset_union hI_open hO_open h_disj hsub_union
        ⟨p, mem_connectedComponentIn (hI_sub hpI), hpI⟩
    have hI_bdd : Bornology.IsBounded I :=
      Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨R, fun q hq => hR_bd q hq.1.le hq.2.1.le hq.2.2.le⟩
    exact hI_bdd.subset hcc_sub

lemma periodAnnulus_baseCubic {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) :
    periodAnnulus (baseCubic b₀ c₀).hamField (baseLoop b₀ c₀) =
      baseInterior b₀ c₀ \ {(baseCenterX b₀ c₀, 0)} := by
  set X := (baseCubic b₀ c₀).hamField
  set x₁ := baseFirstRoot b₀ c₀
  set xc := baseCenterX b₀ c₀
  set hc := baseCenterVal b₀ c₀
  have hx₁_pos := baseFirstRoot_pos h
  have hxc_pos := baseCenterX_pos h
  have hxc_lt := baseCenterX_lt_baseFirstRoot h
  have hhc_pos := baseCenterVal_pos h
  have hxc_eq := baseCenterX_eq h
  ext p₀
  constructor
  · intro hp
    simp only [periodAnnulus, Set.mem_iUnion] at hp
    obtain ⟨Γ, hΓ_per, hΓ_sub, hpΓ⟩ := hp
    have hp_int : p₀ ∈ baseInterior b₀ c₀ := by
      rw [← interiorRegion_baseLoop h]; exact hΓ_sub hpΓ
    refine ⟨hp_int, fun heq => ?_⟩
    rw [heq] at hpΓ
    have hne := periodicOrbit_eval_ne_zero hΓ_per (xc, 0) hpΓ
    apply hne
    rw [hamField_baseCubic_eval]
    ext
    · simp
    · simp only [zero_pow two_ne_zero, sub_zero]
      exact hxc_eq
  · rintro ⟨hp_int, hp_ne⟩
    set h₀ : ℝ := (baseCubic b₀ c₀).eval p₀
    have hh₀_neg : h₀ < 0 := by
      dsimp [h₀]; rw [baseCubic_eval]
      exact mul_neg_of_pos_of_neg hp_int.1 (sub_neg.2 hp_int.2.2)
    have hh₀_gt : -hc < h₀ := by
      dsimp [h₀]; rw [baseCubic_eval]
      have hmul : p₀.1 * baseF b₀ c₀ p₀.1 ≤ hc :=
        x_mul_baseF_le_baseCenterVal h ⟨hp_int.1.le, hp_int.2.1.le⟩
      have hge : -hc ≤ p₀.1 * (p₀.2 ^ 2 - baseF b₀ c₀ p₀.1) := by
        nlinarith [hp_int.1, sq_nonneg p₀.2]
      rcases lt_or_eq_of_le hge with hlt | heq
      · exact hlt
      · exfalso; apply hp_ne
        have hy0 : p₀.2 = 0 := by
          have h1 : p₀.1 * p₀.2 ^ 2 = 0 :=
            le_antisymm (by linarith) (mul_nonneg hp_int.1.le (sq_nonneg _))
          rcases mul_eq_zero.1 h1 with hx0 | hy2
          · linarith [hp_int.1]
          · exact sq_eq_zero_iff.1 hy2
        have hxf : p₀.1 * baseF b₀ c₀ p₀.1 = hc := by
          rw [hy0, zero_pow two_ne_zero, zero_sub] at heq; linarith
        have hx_eq : p₀.1 = xc := by
          rcases lt_trichotomy p₀.1 xc with hlt | h_eq | hgt
          · have hlt_v := (x_mul_baseF_strictMonoOn h) ⟨hp_int.1.le, hlt.le⟩
              ⟨hxc_pos.le, le_rfl⟩ hlt
            change p₀.1 * baseF b₀ c₀ p₀.1 < hc at hlt_v
            linarith
          · exact h_eq
          · have hlt_v := (x_mul_baseF_strictAntiOn h) ⟨le_rfl, hxc_lt.le⟩
              ⟨hgt.le, hp_int.2.1.le⟩ hgt
            change hc > p₀.1 * baseF b₀ c₀ p₀.1 at hlt_v
            linarith
        exact Prod.ext hx_eq hy0
    have hcont_xbf : Continuous (fun x : ℝ => x * baseF b₀ c₀ x) :=
      continuous_id.mul (continuous_baseF b₀ c₀)
    have hah_ex : ∃ ah ∈ Set.Ioo 0 xc, ah * baseF b₀ c₀ ah = -h₀ := by
      have h0_val : (fun x : ℝ => x * baseF b₀ c₀ x) 0 = 0 := by dsimp; ring
      have hxc_val : (fun x : ℝ => x * baseF b₀ c₀ x) xc = hc := rfl
      obtain ⟨ah, hah_mem, hah_eq⟩ := intermediate_value_Icc (a := 0) (b := xc) hxc_pos.le
        hcont_xbf.continuousOn ⟨by change (fun x : ℝ => x * baseF b₀ c₀ x) 0 ≤ -h₀; rw [h0_val]; linarith,
          by change -h₀ ≤ (fun x : ℝ => x * baseF b₀ c₀ x) xc; rw [hxc_val]; linarith⟩
      dsimp only at hah_eq
      refine ⟨ah, ⟨lt_of_le_of_ne hah_mem.1 ?_, lt_of_le_of_ne hah_mem.2 ?_⟩, hah_eq⟩
      · intro h0; rw [← h0, zero_mul] at hah_eq; linarith
      · intro heq; rw [heq, show xc * baseF b₀ c₀ xc = hc from rfl] at hah_eq; linarith
    have hbh_ex : ∃ bh ∈ Set.Ioo xc x₁, bh * baseF b₀ c₀ bh = -h₀ := by
      have hxc_val : (fun x : ℝ => x * baseF b₀ c₀ x) xc = hc := rfl
      have hx₁_val : (fun x : ℝ => x * baseF b₀ c₀ x) x₁ = 0 := by
        dsimp; rw [baseF_baseFirstRoot h, mul_zero]
      obtain ⟨bh, hbh_mem, hbh_eq⟩ := intermediate_value_Icc' (a := xc) (b := x₁) hxc_lt.le
        hcont_xbf.continuousOn ⟨by change (fun x : ℝ => x * baseF b₀ c₀ x) x₁ ≤ -h₀; rw [hx₁_val]; linarith,
          by change -h₀ ≤ (fun x : ℝ => x * baseF b₀ c₀ x) xc; rw [hxc_val]; linarith⟩
      dsimp only at hbh_eq
      refine ⟨bh, ⟨lt_of_le_of_ne hbh_mem.1 ?_, lt_of_le_of_ne hbh_mem.2 ?_⟩, hbh_eq⟩
      · intro heq; rw [← heq, show xc * baseF b₀ c₀ xc = hc from rfl] at hbh_eq; linarith
      · intro h1; rw [h1, baseF_baseFirstRoot h, mul_zero] at hbh_eq; linarith
    obtain ⟨ah, hah_mem, hah_eq⟩ := hah_ex
    obtain ⟨bh, hbh_mem, hbh_eq⟩ := hbh_ex
    let S : Set (ℝ × ℝ) := { p : ℝ × ℝ | p ∈ baseInterior b₀ c₀ ∧ (baseCubic b₀ c₀).eval p = h₀ }
    have hp0_S : p₀ ∈ S := ⟨hp_int, rfl⟩
    have hbh_S : (bh, 0) ∈ S := by
      refine ⟨⟨hxc_pos.trans hbh_mem.1, hbh_mem.2, ?_⟩, ?_⟩
      · have hf_pos := baseF_pos_of_mem_Ico h ⟨(hxc_pos.trans hbh_mem.1).le, hbh_mem.2⟩
        simpa using hf_pos
      · rw [baseCubic_eval]; dsimp; linarith
    obtain ⟨R, hR0, hR_bd⟩ := baseLoop_bounded_radius h
    have hS_bdd : S ⊆ Metric.closedBall 0 R := fun p hp =>
      hR_bd p hp.1.1.le hp.1.2.1.le hp.1.2.2.le
    obtain ⟨ε₀, hε₀, hloc₀⟩ := exists_local_integralCurve_quadField X hR0
    have hinv_S : ∃ ε > 0, ∀ p ∈ S, ∃ γ : ℝ → ℝ × ℝ, γ 0 = p ∧
        (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt γ (X.eval (γ t)) t) ∧
        (∀ t ∈ Set.Icc (-(ε / 2)) (ε / 2), γ t ∈ S) := by
      refine ⟨ε₀, hε₀, fun p hp => ?_⟩
      obtain ⟨γ, hγ0, hγ_ode⟩ := hloc₀ p (hS_bdd hp)
      refine ⟨γ, hγ0, hγ_ode, fun t ht => ?_⟩
      have hδ : 0 < ε₀ / 2 := half_pos hε₀
      have hIcc_sub : Set.Icc (-(ε₀ / 2)) (ε₀ / 2) ⊆ Set.Ioo (-ε₀) ε₀ := fun s hs =>
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hconst_H : ∀ s ∈ Set.Icc (-(ε₀ / 2)) (ε₀ / 2), (baseCubic b₀ c₀).eval (γ s) = h₀ := by
        have hderiv0 : ∀ s ∈ Set.Icc (-(ε₀ / 2)) (ε₀ / 2),
            HasDerivAt ((baseCubic b₀ c₀).eval ∘ γ) 0 s :=
          (baseCubic b₀ c₀).hamField_const_along_integralCurve fun s hs => hγ_ode s (hIcc_sub hs)
        have hcont_H : ContinuousOn ((baseCubic b₀ c₀).eval ∘ γ) (Set.Icc (-(ε₀ / 2)) (ε₀ / 2)) :=
          fun s hs => (hderiv0 s hs).continuousAt.continuousWithinAt
        have h0_val : (baseCubic b₀ c₀).eval (γ 0) = h₀ := by rw [hγ0]; exact hp.2
        intro s hs
        by_cases hs0 : s = 0
        · rw [hs0, h0_val]
        · rcases lt_or_gt_of_ne hs0 with hlt | hgt
          · obtain ⟨c, _, hce⟩ := exists_hasDerivAt_eq_slope ((baseCubic b₀ c₀).eval ∘ γ) (fun _ => 0) hlt
              (hcont_H.mono (fun u hu => ⟨hs.1.trans hu.1, hu.2.trans hδ.le⟩))
              (fun u hu => hderiv0 u ⟨hs.1.trans hu.1.le, hu.2.le.trans hδ.le⟩)
            have hz : ((baseCubic b₀ c₀).eval (γ 0) - (baseCubic b₀ c₀).eval (γ s)) / (0 - s) = 0 := hce.symm
            rw [div_eq_zero_iff] at hz
            linarith [hz.resolve_right (by linarith : (0 - s) ≠ 0)]
          · obtain ⟨c, _, hce⟩ := exists_hasDerivAt_eq_slope ((baseCubic b₀ c₀).eval ∘ γ) (fun _ => 0) hgt
              (hcont_H.mono (fun u hu => ⟨(neg_nonpos.2 hδ.le).trans hu.1, hu.2.trans hs.2⟩))
              (fun u hu => hderiv0 u ⟨(neg_nonpos.2 hδ.le).trans hu.1.le, hu.2.le.trans hs.2⟩)
            have hz : ((baseCubic b₀ c₀).eval (γ s) - (baseCubic b₀ c₀).eval (γ 0)) / (s - 0) = 0 := hce.symm
            rw [div_eq_zero_iff] at hz
            linarith [hz.resolve_right (by linarith : (s - 0) ≠ 0)]
      have hne0 : ∀ s ∈ Set.Icc (-(ε₀ / 2)) (ε₀ / 2), (γ s).1 ≠ 0 := by
        intro s hs hx0
        have hH := hconst_H s hs
        rw [baseCubic_eval, hx0, zero_mul] at hH
        linarith
      have hne_x1 : ∀ s ∈ Set.Icc (-(ε₀ / 2)) (ε₀ / 2), (γ s).1 ≠ x₁ := by
        intro s hs hx1
        have hH := hconst_H s hs
        rw [baseCubic_eval, hx1, baseF_baseFirstRoot h, sub_zero] at hH
        have hnn : 0 ≤ x₁ * (γ s).2 ^ 2 := mul_nonneg hx₁_pos.le (sq_nonneg _)
        linarith
      have hcont_x : ContinuousOn (fun s => (γ s).1) (Set.Icc (-(ε₀ / 2)) (ε₀ / 2)) :=
        ContinuousOn.fst fun s hs => (hγ_ode s (hIcc_sub hs)).continuousAt.continuousWithinAt
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-(ε₀ / 2)) (ε₀ / 2) := ⟨neg_nonpos.2 hδ.le, hδ.le⟩
      have hpos_x : 0 < (γ t).1 := by
        by_contra hle; push Not at hle
        have hneg : (γ t).1 < 0 := lt_of_le_of_ne hle (hne0 t ht)
        rcases le_total 0 t with ht0 | ht0
        · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' ht0
            (hcont_x.mono (fun s hs => ⟨h0_mem.1.trans hs.1, hs.2.trans ht.2⟩)) ⟨hneg.le, hγ0 ▸ hp.1.1.le⟩
          exact hne0 u ⟨h0_mem.1.trans hu.1, hu.2.trans ht.2⟩ hu0
        · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc ht0
            (hcont_x.mono (fun s hs => ⟨ht.1.trans hs.1, hs.2.trans h0_mem.2⟩)) ⟨hneg.le, hγ0 ▸ hp.1.1.le⟩
          exact hne0 u ⟨ht.1.trans hu.1, hu.2.trans h0_mem.2⟩ hu0
      have hlt_x1 : (γ t).1 < x₁ := by
        by_contra hge; push Not at hge
        have hgt : x₁ < (γ t).1 := lt_of_le_of_ne hge (Ne.symm (hne_x1 t ht))
        rcases le_total 0 t with ht0 | ht0
        · obtain ⟨u, hu, hu1⟩ := intermediate_value_Icc ht0
            (hcont_x.mono (fun s hs => ⟨h0_mem.1.trans hs.1, hs.2.trans ht.2⟩)) ⟨hγ0 ▸ hp.1.2.1.le, hgt.le⟩
          exact hne_x1 u ⟨h0_mem.1.trans hu.1, hu.2.trans ht.2⟩ hu1
        · obtain ⟨u, hu, hu1⟩ := intermediate_value_Icc' ht0
            (hcont_x.mono (fun s hs => ⟨ht.1.trans hs.1, hs.2.trans h0_mem.2⟩)) ⟨hγ0 ▸ hp.1.2.1.le, hgt.le⟩
          exact hne_x1 u ⟨ht.1.trans hu.1, hu.2.trans h0_mem.2⟩ hu1
      have hpy : (γ t).2 ^ 2 < baseF b₀ c₀ (γ t).1 := by
        have hH := hconst_H t ht
        rw [baseCubic_eval] at hH
        nlinarith [hpos_x, hh₀_neg]
      exact ⟨⟨hpos_x, hlt_x1, hpy⟩, hconst_H t ht⟩
    obtain ⟨γ, hγ0, hγ_ode, hγ_S⟩ :=
      exists_global_integralCurve_of_invariant X hR0 hS_bdd hinv_S (p₀ := (bh, 0)) hbh_S
    have hS_x_bounds : ∀ p ∈ S, ah ≤ p.1 ∧ p.1 ≤ bh := by
      intro p hp
      have hH := hp.2
      rw [baseCubic_eval] at hH
      have hmul : -h₀ ≤ p.1 * baseF b₀ c₀ p.1 := by nlinarith [hp.1.1, sq_nonneg p.2]
      constructor
      · by_contra hlt; push Not at hlt
        have hlt_v := (x_mul_baseF_strictMonoOn h) ⟨hp.1.1.le, hlt.le.trans hah_mem.2.le⟩
          ⟨hah_mem.1.le, hah_mem.2.le⟩ hlt
        linarith
      · by_contra hgt; push Not at hgt
        have hlt_v := (x_mul_baseF_strictAntiOn h) ⟨hbh_mem.1.le, hbh_mem.2.le⟩
          ⟨hbh_mem.1.le.trans hgt.le, hp.1.2.1.le⟩ hgt
        linarith
    have hS_y_eq_zero_x : ∀ p ∈ S, p.2 = 0 → p.1 = ah ∨ p.1 = bh := by
      intro p hp hy0
      have hH := hp.2
      rw [baseCubic_eval, hy0, zero_pow two_ne_zero, zero_sub] at hH
      have hmul : p.1 * baseF b₀ c₀ p.1 = -h₀ := by linarith
      rcases le_total p.1 xc with hle | hge
      · left
        rcases lt_trichotomy p.1 ah with hlt | heq | hgt
        · have := (x_mul_baseF_strictMonoOn h) ⟨hp.1.1.le, hle⟩ ⟨hah_mem.1.le, hah_mem.2.le⟩ hlt; linarith
        · exact heq
        · have := (x_mul_baseF_strictMonoOn h) ⟨hah_mem.1.le, hah_mem.2.le⟩ ⟨hp.1.1.le, hle⟩ hgt; linarith
      · right
        rcases lt_trichotomy p.1 bh with hlt | heq | hgt
        · have := (x_mul_baseF_strictAntiOn h) ⟨hge, hp.1.2.1.le⟩ ⟨hbh_mem.1.le, hbh_mem.2.le⟩ hlt; linarith
        · exact heq
        · have := (x_mul_baseF_strictAntiOn h) ⟨hbh_mem.1.le, hbh_mem.2.le⟩ ⟨hge, hp.1.2.1.le⟩ hgt; linarith
    have hγ_y0_deriv_neg : deriv (fun s => (γ s).2) 0 < 0 := by
      have hd : HasDerivAt (fun s => (γ s).2) (1 + b₀ * bh + c₀ * bh ^ 2) 0 := by
        have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hγ_ode 0))
        refine h1.congr_deriv ?_
        dsimp; rw [hamField_baseCubic_eval, hγ0]; simp
      rw [hd.deriv]
      exact (baseCenter_deriv_x_pos_neg h).2 bh ⟨hbh_mem.1, hbh_mem.2.le⟩
    have hnear_neg : ∃ δ₁ > 0, ∀ s ∈ Set.Ioo 0 δ₁, (γ s).2 < 0 := by
      have hdiff_y : Differentiable ℝ (fun s => (γ s).2) := fun s =>
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ_ode s)).differentiableAt
      have hlim : Tendsto (slope (fun s => (γ s).2) 0) (𝓝[>] 0)
          (𝓝 (deriv (fun s => (γ s).2) 0)) :=
        (hasDerivAt_iff_tendsto_slope.1 (hdiff_y 0).hasDerivAt).mono_left
          (nhdsWithin_mono 0 fun x (hx : x ∈ Set.Ioi 0) => ne_of_gt hx)
      have hev := (tendsto_order.1 hlim).2 0 hγ_y0_deriv_neg
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ₁, hδ₁, hp⟩ := hev
      refine ⟨δ₁, hδ₁, fun s hs => ?_⟩
      have hs' := hp (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2) hs.1
      have hg0 : (γ 0).2 = 0 := by rw [hγ0]
      rw [slope_def_field, hg0, sub_zero, sub_zero] at hs'
      rcases div_neg_iff.1 hs' with ⟨_, hden⟩ | ⟨hnum, _⟩
      · linarith [hs.1]
      · exact hnum
    obtain ⟨δ₁, hδ₁, hneg_δ₁⟩ := hnear_neg
    have hhit_y0 : ∃ t₂ > 0, 0 ≤ (γ t₂).2 := by
      by_contra hno; push Not at hno
      have hy_neg_all : ∀ t > 0, (γ t).2 < 0 := fun t ht => hno t ht
      have hx_strictAnti : StrictAntiOn (fun t => (γ t).1) (Set.Ici 0) := by
        refine strictAntiOn_of_deriv_neg (convex_Ici 0)
          (Continuous.continuousOn (continuous_fst.comp (continuous_iff_continuousAt.2 fun t => (hγ_ode t).continuousAt)))
          fun t ht => ?_
        rw [interior_Ici] at ht
        have hd : HasDerivAt (fun s => (γ s).1) (2 * (γ t).1 * (γ t).2) t :=
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_ode t)).congr_deriv
            (by dsimp; rw [hamField_baseCubic_eval])
        rw [hd.deriv]
        exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (hγ_S t).1.1) (hy_neg_all t ht)
      set L := sInf ((fun t => (γ t).1) '' Set.Ici 0)
      have hbdd : BddBelow ((fun t => (γ t).1) '' Set.Ici 0) :=
        ⟨ah, by rintro _ ⟨t, _, rfl⟩; exact (hS_x_bounds (γ t) (hγ_S t)).1⟩
      have hL_ge : ah ≤ L := le_csInf ⟨(γ 0).1, ⟨0, self_mem_Ici, rfl⟩⟩
        (by rintro _ ⟨t, _, rfl⟩; exact (hS_x_bounds (γ t) (hγ_S t)).1)
      have hL_lt_bh : L < bh := by
        have h1 := hx_strictAnti (self_mem_Ici) (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (by norm_num : (0 : ℝ) < 1)
        dsimp only at h1
        rw [hγ0] at h1
        exact (csInf_le hbdd ⟨1, by norm_num, rfl⟩).trans_lt h1
      have hlim_x : Tendsto (fun t => (γ t).1) atTop (𝓝 L) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hne : ((fun t => (γ t).1) '' Set.Ici 0).Nonempty := ⟨(γ 0).1, 0, self_mem_Ici, rfl⟩
        obtain ⟨y, ⟨T, hT, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
        refine ⟨T, fun t ht => ?_⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (csInf_le hbdd ⟨t, hT.trans ht, rfl⟩))]
        have hmono := hx_strictAnti.antitoneOn hT (hT.trans ht) ht
        linarith
      rcases eq_or_lt_of_le hL_ge with hL_eq | hL_gt
      · have hL_pos : 0 < L := hL_eq ▸ hah_mem.1
        have hlim_y : Tendsto (fun t => (γ t).2) atTop (𝓝 0) := by
          have harg0 : baseF b₀ c₀ L + h₀ / L = 0 := by
            rw [← hL_eq]; field_simp [hah_mem.1.ne']; linarith
          have hsqrt_lim : Tendsto (fun t => -Real.sqrt (baseF b₀ c₀ (γ t).1 + h₀ / (γ t).1)) atTop (𝓝 0) := by
            have hcont : ContinuousAt (fun x => -Real.sqrt (baseF b₀ c₀ x + h₀ / x)) L :=
              ((continuous_baseF b₀ c₀).continuousAt.add (continuousAt_const.div continuousAt_id hL_pos.ne')).sqrt.neg
            have h0_eq : -Real.sqrt (baseF b₀ c₀ L + h₀ / L) = 0 := by rw [harg0, Real.sqrt_zero, neg_zero]
            have hcomp := hcont.tendsto.comp hlim_x
            rw [h0_eq] at hcomp
            exact hcomp
          refine hsqrt_lim.congr' (eventually_atTop.2 ⟨1, fun t ht => ?_⟩)
          have hH := (hγ_S t).2
          rw [baseCubic_eval] at hH
          have hsq : (γ t).2 ^ 2 = baseF b₀ c₀ (γ t).1 + h₀ / (γ t).1 := by
            field_simp [(hγ_S t).1.1.ne']; linarith
          change -Real.sqrt (baseF b₀ c₀ (γ t).1 + h₀ / (γ t).1) = (γ t).2
          rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_neg (hy_neg_all t (by linarith)), neg_neg]
        have hlim_dy : Tendsto (fun t => deriv (fun s => (γ s).2) t) atTop
            (𝓝 (1 + b₀ * ah + c₀ * ah ^ 2)) := by
          have hfn : (fun t => deriv (fun s => (γ s).2) t) =
              fun t => 1 + b₀ * (γ t).1 + c₀ * (γ t).1 ^ 2 - (γ t).2 ^ 2 := funext fun t =>
            (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_ode t)).congr_deriv
              (by dsimp; rw [hamField_baseCubic_eval])).deriv
          rw [hfn]
          have hlim_x_ah : Tendsto (fun t => (γ t).1) atTop (𝓝 ah) := hL_eq.symm ▸ hlim_x
          have hlim_p : Tendsto (fun t => 1 + b₀ * (γ t).1 + c₀ * (γ t).1 ^ 2 - (γ t).2 ^ 2) atTop
              (𝓝 (1 + b₀ * ah + c₀ * ah ^ 2 - 0 ^ 2)) :=
            (((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.mul hlim_x_ah)).add
              (tendsto_const_nhds.mul (hlim_x_ah.pow 2))).sub (hlim_y.pow 2)
          simpa using hlim_p
        have hdv_pos : 0 < 1 + b₀ * ah + c₀ * ah ^ 2 :=
          (baseCenter_deriv_x_pos_neg h).1 ah ⟨hah_mem.1.le, hah_mem.2⟩
        obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim_dy.eventually (Ioi_mem_nhds
          (by linarith : (1 + b₀ * ah + c₀ * ah ^ 2) / 2 < 1 + b₀ * ah + c₀ * ah ^ 2)))
        have hdiff_y : Differentiable ℝ (fun s => (γ s).2) := fun s =>
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ_ode s)).differentiableAt
        have hstep_n : ∀ n : ℕ, (γ (max T 1 + n)).2 ≥
            (γ (max T 1)).2 + n * ((1 + b₀ * ah + c₀ * ah ^ 2) / 2) := by
          intro n
          induction n with
          | zero => simp
          | succ m hm =>
            have hlt_s : max T 1 + (m : ℝ) < max T 1 + ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
            obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun s => (γ s).2)
              (fun s => deriv (fun u => (γ u).2) s) hlt_s
              hdiff_y.continuous.continuousOn (fun s _ => (hdiff_y s).hasDerivAt)
            have hc_ge : T ≤ c := by linarith [hc.1, le_max_left T 1]
            have hdl := hT c hc_ge
            have hdiv : ((γ (max T 1 + ((m + 1 : ℕ) : ℝ))).2 - (γ (max T 1 + (m : ℝ))).2) / 1 =
                deriv (fun u => (γ u).2) c := by
              rw [show ((γ (max T 1 + ((m + 1 : ℕ) : ℝ))).2 - (γ (max T 1 + (m : ℝ))).2) / 1 =
                  ((γ (max T 1 + ((m + 1 : ℕ) : ℝ))).2 - (γ (max T 1 + (m : ℝ))).2) /
                    ((max T 1 + ((m + 1 : ℕ) : ℝ)) - (max T 1 + (m : ℝ))) by
                congr 1; push_cast; ring]
              exact hce.symm
            rw [div_one] at hdiv
            push_cast at hdiv ⊢
            linarith
        obtain ⟨N, hN⟩ := exists_nat_gt ((-(γ (max T 1)).2) / ((1 + b₀ * ah + c₀ * ah ^ 2) / 2))
        have hpos_v : 0 < (1 + b₀ * ah + c₀ * ah ^ 2) / 2 := half_pos hdv_pos
        have h1 := hstep_n N
        have h2 := (div_lt_iff₀ hpos_v).1 hN
        have h3 := hy_neg_all (max T 1 + N) (by positivity)
        linarith
      · have hL_pos : 0 < L := hah_mem.1.trans hL_gt
        have hL_lt_x1 : L < x₁ := hL_lt_bh.trans hbh_mem.2
        have hmul_gt : -h₀ < L * baseF b₀ c₀ L := by
          rcases le_total L xc with hle | hge
          · have h1 := (x_mul_baseF_strictMonoOn h) ⟨hah_mem.1.le, hah_mem.2.le⟩ ⟨hL_pos.le, hle⟩ hL_gt
            linarith
          · have h1 := (x_mul_baseF_strictAntiOn h) ⟨hge, hL_lt_x1.le⟩ ⟨hbh_mem.1.le, hbh_mem.2.le⟩ hL_lt_bh
            linarith
        have hval_pos : 0 < baseF b₀ c₀ L + h₀ / L := by
          have : 0 < (L * baseF b₀ c₀ L + h₀) / L := div_pos (by linarith) hL_pos
          have heq : (L * baseF b₀ c₀ L + h₀) / L = baseF b₀ c₀ L + h₀ / L := by field_simp [hL_pos.ne']
          linarith
        have hlim_y : Tendsto (fun t => (γ t).2) atTop (𝓝 (-Real.sqrt (baseF b₀ c₀ L + h₀ / L))) := by
          have hcont : ContinuousAt (fun x => -Real.sqrt (baseF b₀ c₀ x + h₀ / x)) L :=
            ((continuous_baseF b₀ c₀).continuousAt.add (continuousAt_const.div continuousAt_id hL_pos.ne')).sqrt.neg
          have hsqrt_lim := hcont.tendsto.comp hlim_x
          refine hsqrt_lim.congr' (eventually_atTop.2 ⟨1, fun t ht => ?_⟩)
          have hH := (hγ_S t).2
          rw [baseCubic_eval] at hH
          have hsq : (γ t).2 ^ 2 = baseF b₀ c₀ (γ t).1 + h₀ / (γ t).1 := by
            field_simp [(hγ_S t).1.1.ne']; linarith
          change -Real.sqrt (baseF b₀ c₀ (γ t).1 + h₀ / (γ t).1) = (γ t).2
          rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_neg (hy_neg_all t (by linarith)), neg_neg]
        have hlim_dx : Tendsto (fun t => deriv (fun s => (γ s).1) t) atTop
            (𝓝 (2 * L * (-Real.sqrt (baseF b₀ c₀ L + h₀ / L)))) := by
          have hfn : (fun t => deriv (fun s => (γ s).1) t) =
              fun t => 2 * (γ t).1 * (γ t).2 := funext fun t =>
            (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_ode t)).congr_deriv
              (by dsimp; rw [hamField_baseCubic_eval])).deriv
          rw [hfn]
          exact (tendsto_const_nhds.mul hlim_x).mul hlim_y
        have hv_neg : 2 * L * (-Real.sqrt (baseF b₀ c₀ L + h₀ / L)) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos (by norm_num) hL_pos) (neg_lt_zero.2 (Real.sqrt_pos.2 hval_pos))
        obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim_dx.eventually (Iio_mem_nhds
          (by linarith : 2 * L * (-Real.sqrt (baseF b₀ c₀ L + h₀ / L)) <
            L * (-Real.sqrt (baseF b₀ c₀ L + h₀ / L)))))
        have hdiff_x : Differentiable ℝ (fun s => (γ s).1) := fun s =>
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ_ode s)).differentiableAt
        have hstep_n : ∀ n : ℕ, (γ (T + n)).1 ≤ (γ T).1 + n * (L * (-Real.sqrt (baseF b₀ c₀ L + h₀ / L))) := by
          intro n
          induction n with
          | zero => simp
          | succ m hm =>
            have hlt_s : T + (m : ℝ) < T + ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
            obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun s => (γ s).1)
              (fun s => deriv (fun u => (γ u).1) s) hlt_s
              hdiff_x.continuous.continuousOn (fun s _ => (hdiff_x s).hasDerivAt)
            have hc_ge : T ≤ c := by linarith [hc.1]
            have hdl := hT c hc_ge
            have hdiv : ((γ (T + ((m + 1 : ℕ) : ℝ))).1 - (γ (T + (m : ℝ))).1) / 1 =
                deriv (fun u => (γ u).1) c := by
              rw [show (1 : ℝ) = (T + ((m + 1 : ℕ) : ℝ)) - (T + (m : ℝ)) by push_cast; ring]
              exact hce.symm
            rw [div_one] at hdiv
            push_cast at hdiv ⊢
            linarith
        obtain ⟨N, hN⟩ := exists_nat_gt ((γ T).1 / (-(L * (-Real.sqrt (baseF b₀ c₀ L + h₀ / L)))))
        have hneg_v : 0 < -(L * (-Real.sqrt (baseF b₀ c₀ L + h₀ / L))) := by linarith
        have h1 := hstep_n N
        have h2 := (div_lt_iff₀ hneg_v).1 hN
        have h3 := (hγ_S (T + N)).1.1
        linarith
    obtain ⟨t₂, ht₂_pos, ht₂_nn⟩ := hhit_y0
    set d := min (δ₁ / 2) t₂
    have hd_pos : 0 < d := lt_min (half_pos hδ₁) ht₂_pos
    let Z : Set ℝ := { t ∈ Set.Icc d t₂ | 0 ≤ (γ t).2 }
    have hZ_ne : Z.Nonempty := ⟨t₂, ⟨min_le_right _ _, le_rfl⟩, ht₂_nn⟩
    have hcont_y : Continuous (fun t => (γ t).2) :=
      continuous_snd.comp (continuous_iff_continuousAt.2 fun t => (hγ_ode t).continuousAt)
    have hZ_closed : IsClosed Z := isClosed_Icc.inter (isClosed_le continuous_const hcont_y)
    have hZ_compact : IsCompact Z := isCompact_Icc.of_isClosed_subset hZ_closed fun _ ht => ht.1
    set t₁ := sInf Z
    have ht₁_mem : t₁ ∈ Z := hZ_compact.sInf_mem hZ_ne
    have ht₁_pos : 0 < t₁ := hd_pos.trans_le ht₁_mem.1.1
    have hy_neg_Ioo : ∀ t ∈ Set.Ioo 0 t₁, (γ t).2 < 0 := by
      intro t ht
      by_contra hge; push Not at hge
      rcases le_or_gt t d with hle | hgt
      · have hlt_δ1 : t < δ₁ := hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
        exact (hneg_δ₁ t ⟨ht.1, hlt_δ1⟩).not_ge hge
      · have htZ : t ∈ Z := ⟨⟨hgt.le, ht.2.le.trans ht₁_mem.1.2⟩, hge⟩
        have := csInf_le hZ_compact.bddBelow htZ
        linarith [ht.2]
    have ht₁_y0 : (γ t₁).2 = 0 := by
      refine le_antisymm ?_ ht₁_mem.2
      have hlim : Tendsto (fun t => (γ t).2) (𝓝[<] t₁) (𝓝 (γ t₁).2) :=
        (hcont_y.tendsto t₁).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto hlim (eventually_nhdsWithin_iff.2 (Filter.eventually_of_mem (Ioi_mem_nhds (by positivity : (0 : ℝ) < t₁))
        fun t ht_pos ht_lt => (hy_neg_Ioo t ⟨ht_pos, ht_lt⟩).le))
    have ht₁_x_lt : (γ t₁).1 < bh := by
      have hstrict : StrictAntiOn (fun t => (γ t).1) (Set.Icc 0 t₁) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 t₁)
          (continuous_fst.comp (continuous_iff_continuousAt.2 fun t => (hγ_ode t).continuousAt)).continuousOn
          fun t ht => ?_
        rw [interior_Icc] at ht
        have hd : HasDerivAt (fun s => (γ s).1) (2 * (γ t).1 * (γ t).2) t :=
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_ode t)).congr_deriv
            (by dsimp; rw [hamField_baseCubic_eval])
        rw [hd.deriv]
        exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (hγ_S t).1.1) (hy_neg_Ioo t ht)
      simpa [hγ0] using hstrict ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos
    have ht₁_eq : γ t₁ = (ah, 0) := by
      rcases hS_y_eq_zero_x (γ t₁) (hγ_S t₁) ht₁_y0 with hx | hx
      · exact Prod.ext hx ht₁_y0
      · linarith
    have hsymm0 : ∀ t, γ (-t) = ((γ t).1, -(γ t).2) := by
      let γ_rev : ℝ → ℝ × ℝ := fun t => ((γ (-t)).1, -(γ (-t)).2)
      have hrev_ode : ∀ t, HasDerivAt γ_rev (X.eval (γ_rev t)) t := by
        intro t
        have hx0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (-t) (hγ_ode (-t))
        have hy0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (-t) (hγ_ode (-t))
        have hm : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
        have hx : HasDerivAt (fun s => (γ_rev s).1) (-(X.eval (γ (-t))).1) t :=
          (hx0.scomp t hm).congr_deriv (by simp)
        have hy : HasDerivAt (fun s => (γ_rev s).2) (X.eval (γ (-t))).2 t :=
          ((hy0.scomp t hm).neg).congr_deriv (by simp)
        refine HasDerivAt.congr_deriv (HasDerivAt.prodMk hx hy) ?_
        rw [hamField_baseCubic_eval, hamField_baseCubic_eval]
        dsimp [γ_rev]; ext <;> ring
      have hrev_eq : ∀ t, γ_rev t = γ t :=
        quadField_ode_unique_univ hrev_ode hγ_ode (by dsimp [γ_rev]; rw [neg_zero, hγ0]; simp)
      intro t
      have h := hrev_eq t
      dsimp [γ_rev] at h
      have h1 : (γ (-t)).1 = (γ t).1 := by simpa using congrArg Prod.fst h
      have h2 : -(γ (-t)).2 = (γ t).2 := by simpa using congrArg Prod.snd h
      exact Prod.ext h1 (by linarith)
    have hsymm1 : ∀ t, γ (2 * t₁ - t) = ((γ t).1, -(γ t).2) := by
      let γ_rev : ℝ → ℝ × ℝ := fun t => ((γ (2 * t₁ - t)).1, -(γ (2 * t₁ - t)).2)
      have hrev_ode : ∀ t, HasDerivAt γ_rev (X.eval (γ_rev t)) t := by
        intro t
        have hx0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (2 * t₁ - t) (hγ_ode (2 * t₁ - t))
        have hy0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (2 * t₁ - t) (hγ_ode (2 * t₁ - t))
        have hm : HasDerivAt (fun s : ℝ => 2 * t₁ - s) (-1) t :=
          ((hasDerivAt_id t).const_sub (2 * t₁)).congr_deriv (by ring)
        have hx : HasDerivAt (fun s => (γ_rev s).1) (-(X.eval (γ (2 * t₁ - t))).1) t :=
          (hx0.scomp t hm).congr_deriv (by simp)
        have hy : HasDerivAt (fun s => (γ_rev s).2) (X.eval (γ (2 * t₁ - t))).2 t :=
          ((hy0.scomp t hm).neg).congr_deriv (by simp)
        refine HasDerivAt.congr_deriv (HasDerivAt.prodMk hx hy) ?_
        rw [hamField_baseCubic_eval, hamField_baseCubic_eval]
        dsimp [γ_rev]; ext <;> ring
      have hrev_t1 : γ_rev t₁ = γ t₁ := by
        dsimp [γ_rev]
        rw [show 2 * t₁ - t₁ = t₁ by ring, ht₁_eq]
        simp
      have hrev_eq : ∀ t, γ_rev t = γ t := fun t =>
        quadField_ode_unique (convex_univ).isPreconnected (Set.mem_univ t₁)
          (fun s _ => (hrev_ode s).hasDerivWithinAt)
          (fun s _ => (hγ_ode s).hasDerivWithinAt) hrev_t1 t (Set.mem_univ t)
      intro t
      have h := hrev_eq t
      dsimp [γ_rev] at h
      have h1 : (γ (2 * t₁ - t)).1 = (γ t).1 := by simpa using congrArg Prod.fst h
      have h2 : -(γ (2 * t₁ - t)).2 = (γ t).2 := by simpa using congrArg Prod.snd h
      exact Prod.ext h1 (by linarith)
    have hper : ∀ t, γ (t + 2 * t₁) = γ t := fun t => by
      have h1 := hsymm1 (-t)
      rw [sub_neg_eq_add, add_comm (2 * t₁) t] at h1
      rw [h1, hsymm0 t]
      simp
    have hrange_eq : Set.range γ = S := by
      ext p
      constructor
      · rintro ⟨t, rfl⟩; exact hγ_S t
      · intro hp
        have hx_bd := hS_x_bounds p hp
        have hcont_x : Continuous (fun t => (γ t).1) :=
          continuous_fst.comp (continuous_iff_continuousAt.2 fun t => (hγ_ode t).continuousAt)
        have h_lo : (γ t₁).1 ≤ p.1 := by rw [ht₁_eq]; exact hx_bd.1
        have h_hi : p.1 ≤ (γ 0).1 := by rw [hγ0]; exact hx_bd.2
        obtain ⟨t, ht_mem, ht_x⟩ := intermediate_value_Icc' ht₁_pos.le hcont_x.continuousOn ⟨h_lo, h_hi⟩
        change (γ t).1 = p.1 at ht_x
        have hsq : (γ t).2 ^ 2 = p.2 ^ 2 := by
          have h1 := (hγ_S t).2
          have h2 := hp.2
          rw [baseCubic_eval] at h1 h2
          rw [ht_x] at h1
          nlinarith [(hγ_S t).1.1, hp.1.1]
        rcases le_total p.2 0 with hp2 | hp2
        · have hy_np : (γ t).2 ≤ 0 := by
            rcases eq_or_lt_of_le ht_mem.1 with h0 | hpos
            · rw [← h0, hγ0]
            · rcases eq_or_lt_of_le ht_mem.2 with h1 | hlt
              · rw [h1, ht₁_eq]
              · exact (hy_neg_Ioo t ⟨hpos, hlt⟩).le
          exact ⟨t, Prod.ext ht_x (by nlinarith only [hy_neg_Ioo, hy_np, hp2, hsq])⟩
        · have hy_nn : 0 ≤ (γ (-t)).2 := by
            rw [hsymm0 t]
            have hy_np : (γ t).2 ≤ 0 := by
              rcases eq_or_lt_of_le ht_mem.1 with h0 | hpos
              · rw [← h0, hγ0]
              · rcases eq_or_lt_of_le ht_mem.2 with h1 | hlt
                · rw [h1, ht₁_eq]
                · exact (hy_neg_Ioo t ⟨hpos, hlt⟩).le
            linarith
          have hx_neg : (γ (-t)).1 = p.1 := by rw [hsymm0 t]; exact ht_x
          have hsq_neg : (γ (-t)).2 ^ 2 = p.2 ^ 2 := by
            rw [hsymm0 t]; dsimp; rw [neg_sq]; exact hsq
          exact ⟨-t, Prod.ext hx_neg (by nlinarith only [hy_nn, hp2, hsq_neg])⟩
    have hΓ_per : IsPeriodicOrbit X S := by
      refine ⟨γ, 2 * t₁, by positivity, hγ_ode, hper, hrange_eq.symm, ?_⟩
      refine ⟨t₁, fun heq => ?_⟩
      rw [hγ0, ht₁_eq] at heq
      exact (hah_mem.2.trans hbh_mem.1).ne (congrArg Prod.fst heq)
    have hΓ_sub : S ⊆ interiorRegion (baseLoop b₀ c₀) := by
      rw [interiorRegion_baseLoop h]
      exact fun _ hp => hp.1
    simp only [periodAnnulus, Set.mem_iUnion]
    exact ⟨S, hΓ_per, hΓ_sub, hp0_S⟩

lemma closedPeriodAnnulus_baseCubic {b₀ c₀ : ℝ} (h : ValidBaseParams b₀ c₀) :
    closedPeriodAnnulus (baseCubic b₀ c₀).hamField (baseLoop b₀ c₀) =
      baseLoop b₀ c₀ ∪ baseInterior b₀ c₀ := by
  rw [closedPeriodAnnulus, periodAnnulus_baseCubic h]
  set x₁ := baseFirstRoot b₀ c₀
  set xc := baseCenterX b₀ c₀
  have hx₁_pos := baseFirstRoot_pos h
  have hxc_pos := baseCenterX_pos h
  have hxc_lt := baseCenterX_lt_baseFirstRoot h
  let C : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ x₁ ∧ p.2 ^ 2 ≤ baseF b₀ c₀ p.1 }
  have hC_eq : baseLoop b₀ c₀ ∪ baseInterior b₀ c₀ = C := by
    ext p
    simp only [baseLoop, baseInterior, C, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ((⟨hx0, hy⟩ | ⟨hx0, hxx1, hpy⟩) | ⟨hx0, hxx1, hpy⟩)
      · have hx0' : p.1 = 0 := hx0
        refine ⟨hx0'.symm.le, hx0' ▸ hx₁_pos.le, ?_⟩
        rw [hx0']; simp only [baseF, mul_zero, zero_div, add_zero, zero_pow two_ne_zero]
        nlinarith only [hy.1, hy.2]
      · exact ⟨hx0, hxx1, hpy.le⟩
      · exact ⟨hx0.le, hxx1.le, hpy.le⟩
    · rintro ⟨hx0, hxx1, hpy⟩
      rcases eq_or_lt_of_le hx0 with hx_eq0 | hx_pos
      · left; left; refine ⟨hx_eq0.symm, ?_⟩
        rw [← hx_eq0] at hpy
        simp only [baseF, mul_zero, zero_div, add_zero, zero_pow two_ne_zero] at hpy
        exact abs_le.1 ((sq_le_one_iff_abs_le_one p.2).1 hpy)
      · rcases eq_or_lt_of_le hxx1 with hx_eq1 | hx_lt
        · left; right; refine ⟨hx0, hxx1, ?_⟩
          have hf0 : baseF b₀ c₀ p.1 = 0 := by rw [hx_eq1, baseF_baseFirstRoot h]
          have hnn : 0 ≤ p.2 ^ 2 := sq_nonneg p.2
          linarith
        · rcases eq_or_lt_of_le hpy with hpy_eq | hpy_lt
          · left; right; exact ⟨hx0, hxx1, hpy_eq⟩
          · right; exact ⟨hx_pos, hx_lt, hpy_lt⟩
  have hC_closed : IsClosed C := by
    have hC_sub : C = { p : ℝ × ℝ | 0 ≤ p.1 } ∩ { p : ℝ × ℝ | p.1 ≤ x₁ } ∩
        { p : ℝ × ℝ | p.2 ^ 2 ≤ baseF b₀ c₀ p.1 } := by
      ext p; simp [C, and_assoc]
    rw [hC_sub]
    exact ((isClosed_le (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : ℝ))) continuous_fst).inter
      (isClosed_le continuous_fst (continuous_const : Continuous (fun _ : ℝ × ℝ => x₁)))).inter
      (isClosed_le (continuous_snd.pow 2) ((continuous_baseF b₀ c₀).comp continuous_fst))
  rw [hC_eq]
  apply Set.Subset.antisymm
  · refine closure_minimal (fun p hp => ?_) hC_closed
    exact ⟨hp.1.1.le, hp.1.2.1.le, hp.1.2.2.le⟩
  · intro p hp
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases eq_or_lt_of_le hp.1 with hx_eq0 | hx_pos
    · have hp2_sq : p.2 ^ 2 ≤ 1 := by
        have hp22 := hp.2.2
        rw [← hx_eq0] at hp22
        simpa [baseF] using hp22
      have hcont0 : ContinuousAt (baseF b₀ c₀) 0 := (continuous_baseF b₀ c₀).continuousAt
      have hlim_f : Tendsto (baseF b₀ c₀) (𝓝 0) (𝓝 1) := by simpa [baseF] using hcont0.tendsto
      obtain ⟨η₁, hη₁, hη₁_bd⟩ := Metric.tendsto_nhds_nhds.1 hlim_f (1 / 2) (by norm_num)
      obtain ⟨η₂, hη₂, hη₂_bd⟩ := Metric.tendsto_nhds_nhds.1 hlim_f (ε / 2) (by positivity)
      set δ := min (min (x₁ / 2) (ε / 2)) (min (η₁ / 2) (η₂ / 2))
      have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hx₁_pos) (half_pos hε)) (lt_min (half_pos hη₁) (half_pos hη₂))
      have hδ_lt_x1 : δ < baseFirstRoot b₀ c₀ :=
        lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hx₁_pos)
      have hδ_lt_eps2 : δ ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hfδ_pos : 1 / 2 < baseF b₀ c₀ δ := by
        have hd1 : dist δ 0 < η₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
          exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη₁)
        have hm := hη₁_bd hd1
        rw [Real.dist_eq, abs_lt] at hm
        linarith
      have hfδ_close : |baseF b₀ c₀ δ - 1| < ε / 2 := by
        have hd2 : dist δ 0 < η₂ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
          exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη₂)
        simpa [Real.dist_eq] using hη₂_bd hd2
      set r := min (Real.sqrt (baseF b₀ c₀ δ)) 1
      have hr_pos : 0 < r := lt_min (Real.sqrt_pos.2 (by linarith)) one_pos
      set y' := (1 - min (1 / 2) (ε / 4)) * (r * p.2)
      have h_int : (δ, y') ∈ baseInterior b₀ c₀ := by
        refine ⟨hδ_pos, hδ_lt_x1, ?_⟩
        have hc_lt : 1 - min (1 / 2 : ℝ) (ε / 4) < 1 := by linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < ε / 4)]
        have hc_pos : 0 < 1 - min (1 / 2 : ℝ) (ε / 4) := by linarith [min_le_left (1 / 2 : ℝ) (ε / 4)]
        have hc_sq : (1 - min (1 / 2 : ℝ) (ε / 4)) ^ 2 < 1 := by nlinarith
        have hr_sq : r ^ 2 ≤ baseF b₀ c₀ δ := by
          have := min_le_left (Real.sqrt (baseF b₀ c₀ δ)) 1
          have : r ^ 2 ≤ (Real.sqrt (baseF b₀ c₀ δ)) ^ 2 := by nlinarith
          rwa [Real.sq_sqrt (by linarith)] at this
        have hy'_sq : y' ^ 2 = (1 - min (1 / 2 : ℝ) (ε / 4)) ^ 2 * r ^ 2 * p.2 ^ 2 := by dsimp [y']; ring
        rw [hy'_sq]
        have : (1 - min (1 / 2 : ℝ) (ε / 4)) ^ 2 * r ^ 2 * p.2 ^ 2 ≤ (1 - min (1 / 2 : ℝ) (ε / 4)) ^ 2 * baseF b₀ c₀ δ := by
          calc (1 - min (1 / 2 : ℝ) (ε / 4)) ^ 2 * r ^ 2 * p.2 ^ 2
              ≤ (1 - min (1 / 2 : ℝ) (ε / 4)) ^ 2 * r ^ 2 * 1 := mul_le_mul_of_nonneg_left hp2_sq (by positivity)
            _ = (1 - min (1 / 2 : ℝ) (ε / 4)) ^ 2 * r ^ 2 := mul_one _
            _ ≤ (1 - min (1 / 2 : ℝ) (ε / 4)) ^ 2 * baseF b₀ c₀ δ := mul_le_mul_of_nonneg_left hr_sq (by positivity)
        nlinarith
      by_cases h_eq_c : (δ, y') = (xc, 0)
      · have hpy_eq : p.2 = 0 := by
          have hy0 : y' = 0 := congrArg Prod.snd h_eq_c
          have hc_pos : 0 < 1 - min (1 / 2 : ℝ) (ε / 4) := by linarith [min_le_left (1 / 2 : ℝ) (ε / 4)]
          have := mul_eq_zero.1 hy0
          rcases this with hc | hrp
          · linarith
          · exact (mul_eq_zero.1 hrp).resolve_left hr_pos.ne'
        set y'' := min (ε / 2) (1 / 2)
        have hy''_pos : 0 < y'' := lt_min (half_pos hε) (by norm_num)
        refine ⟨(δ, y''), ⟨⟨hδ_pos, hδ_lt_x1, ?_⟩,
          fun heq => hy''_pos.ne' (congrArg Prod.snd heq)⟩, ?_⟩
        · have : y'' ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [min_le_right (ε / 2) (1 / 2)]
          linarith
        · rw [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
          refine max_lt ?_ ?_
          · rw [← hx_eq0, Real.norm_eq_abs, zero_sub, abs_neg, abs_of_pos hδ_pos]
            exact hδ_lt_eps2.trans_lt (half_lt_self hε)
          · rw [hpy_eq, Real.norm_eq_abs, zero_sub, abs_neg, abs_of_pos hy''_pos]
            exact (min_le_left _ _).trans_lt (half_lt_self hε)
      · refine ⟨(δ, y'), ⟨h_int, h_eq_c⟩, ?_⟩
        rw [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
        refine max_lt ?_ ?_
        · rw [← hx_eq0, Real.norm_eq_abs, zero_sub, abs_neg, abs_of_pos hδ_pos]
          exact hδ_lt_eps2.trans_lt (half_lt_self hε)
        · rw [Real.norm_eq_abs, abs_sub_comm]
          have hp2_abs : |p.2| ≤ 1 := (sq_le_one_iff_abs_le_one p.2).1 hp2_sq
          have hr_diff : |r - 1| < ε / 2 := by
            rcases le_total (Real.sqrt (baseF b₀ c₀ δ)) 1 with hle | hge
            · have hr_eq : r = Real.sqrt (baseF b₀ c₀ δ) := min_eq_left hle
              rw [hr_eq]
              have hsq_diff : (Real.sqrt (baseF b₀ c₀ δ) - 1) * (Real.sqrt (baseF b₀ c₀ δ) + 1) =
                  baseF b₀ c₀ δ - 1 := by
                have := Real.sq_sqrt (by linarith : 0 ≤ baseF b₀ c₀ δ)
                linarith
              have hsum_gt : 1 < Real.sqrt (baseF b₀ c₀ δ) + 1 := by linarith [Real.sqrt_pos.2 (by linarith : 0 < baseF b₀ c₀ δ)]
              have hmul_abs : |Real.sqrt (baseF b₀ c₀ δ) - 1| * (Real.sqrt (baseF b₀ c₀ δ) + 1) =
                  |baseF b₀ c₀ δ - 1| := by
                rw [← abs_of_pos (by linarith : 0 < Real.sqrt (baseF b₀ c₀ δ) + 1), ← abs_mul, hsq_diff]
              nlinarith [abs_nonneg (Real.sqrt (baseF b₀ c₀ δ) - 1)]
            · dsimp [r]; rw [min_eq_right hge, sub_self, abs_zero]; positivity
          have hy'_diff : |y' - p.2| ≤ min (1 / 2) (ε / 4) * (r * |p.2|) + |r - 1| * |p.2| := by
            have heq : y' - p.2 = -(min (1 / 2 : ℝ) (ε / 4) * (r * p.2)) + (r - 1) * p.2 := by dsimp [y']; ring
            rw [heq]
            refine (abs_add_le _ _).trans ?_
            rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (le_min (by norm_num) (by positivity)),
              abs_of_pos hr_pos]
          have hr1 : r ≤ 1 := min_le_right _ _
          have h1 : min (1 / 2 : ℝ) (ε / 4) * (r * |p.2|) ≤ ε / 4 := by
            have : r * |p.2| ≤ 1 := by nlinarith [hr_pos, abs_nonneg p.2]
            calc min (1 / 2 : ℝ) (ε / 4) * (r * |p.2|) ≤ min (1 / 2 : ℝ) (ε / 4) * 1 :=
                  mul_le_mul_of_nonneg_left this (le_min (by norm_num) (by positivity))
              _ ≤ ε / 4 := (mul_one _).le.trans (min_le_right _ _)
          have h2 : |r - 1| * |p.2| ≤ |r - 1| := by
            calc |r - 1| * |p.2| ≤ |r - 1| * 1 := mul_le_mul_of_nonneg_left hp2_abs (abs_nonneg _)
              _ = |r - 1| := mul_one _
          linarith
    · rcases eq_or_lt_of_le hp.2.1 with hx_eq1 | hx_lt
      · have hp2_0 : p.2 = 0 := by
          have hf0 : baseF b₀ c₀ p.1 = 0 := by rw [hx_eq1, baseF_baseFirstRoot h]
          exact sq_eq_zero_iff.1 (le_antisymm (by linarith [hp.2.2]) (sq_nonneg p.2))
        set δ := min (x₁ - xc) (ε / 2)
        have hδ_pos : 0 < δ := lt_min (sub_pos.2 hxc_lt) (half_pos hε)
        have hx'_gt : xc < x₁ - δ / 2 := by linarith [min_le_left (x₁ - xc) (ε / 2)]
        have hx'_pos : 0 < x₁ - δ / 2 := hxc_pos.trans hx'_gt
        have hx'_lt : x₁ - δ / 2 < x₁ := by linarith
        have hf_pos := baseF_pos_of_mem_Ico h ⟨hx'_pos.le, hx'_lt⟩
        refine ⟨(x₁ - δ / 2, 0), ⟨⟨hx'_pos, hx'_lt, by simpa using hf_pos⟩,
          fun heq => hx'_gt.ne' (congrArg Prod.fst heq)⟩, ?_⟩
        rw [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
        refine max_lt ?_ ?_
        · rw [hx_eq1, Real.norm_eq_abs, show x₁ - (x₁ - δ / 2) = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
          linarith [min_le_right (x₁ - xc) (ε / 2)]
        · rw [hp2_0, sub_zero, norm_zero]; exact hε
      · have hf_pos := baseF_pos_of_mem_Ico h ⟨hx_pos.le, hx_lt⟩
        by_cases hp2_0 : p.2 = 0
        · set η := min (Real.sqrt (baseF b₀ c₀ p.1) / 2) (ε / 2)
          have hη_pos : 0 < η := lt_min (half_pos (Real.sqrt_pos.2 hf_pos)) (half_pos hε)
          refine ⟨(p.1, η), ⟨⟨hx_pos, hx_lt, ?_⟩, fun heq => hη_pos.ne' (congrArg Prod.snd heq)⟩, ?_⟩
          · have : η < Real.sqrt (baseF b₀ c₀ p.1) := (min_le_left _ _).trans_lt (half_lt_self (Real.sqrt_pos.2 hf_pos))
            have hsq : η ^ 2 < (Real.sqrt (baseF b₀ c₀ p.1)) ^ 2 := by nlinarith
            rwa [Real.sq_sqrt hf_pos.le] at hsq
          · rw [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
              max_eq_right (norm_nonneg _)]
            rw [hp2_0, Real.norm_eq_abs, zero_sub, abs_neg, abs_of_pos hη_pos]
            exact (min_le_right _ _).trans_lt (half_lt_self hε)
        · set c := 1 - min (1 / 2) (ε / (2 * (|p.2| + 1)))
          have hc_pos : 0 < c := by linarith [min_le_left (1 / 2 : ℝ) (ε / (2 * (|p.2| + 1)))]
          have hc_lt : c < 1 := by
            have : 0 < min (1 / 2 : ℝ) (ε / (2 * (|p.2| + 1))) := lt_min (by norm_num) (by positivity)
            linarith
          have hc_sq : c ^ 2 < 1 := by nlinarith
          have hy'_sq : (c * p.2) ^ 2 < baseF b₀ c₀ p.1 := by
            have hpos_p2 : 0 < p.2 ^ 2 := sq_pos_of_ne_zero hp2_0
            have : (c * p.2) ^ 2 < p.2 ^ 2 := by
              rw [mul_pow]; nlinarith
            exact this.trans_le hp.2.2
          have hy'_ne : c * p.2 ≠ 0 := mul_ne_zero hc_pos.ne' hp2_0
          refine ⟨(p.1, c * p.2), ⟨⟨hx_pos, hx_lt, hy'_sq⟩, fun heq => hy'_ne (congrArg Prod.snd heq)⟩, ?_⟩
          rw [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
            max_eq_right (norm_nonneg _)]
          rw [Real.norm_eq_abs, show p.2 - c * p.2 = min (1 / 2 : ℝ) (ε / (2 * (|p.2| + 1))) * p.2 by dsimp [c]; ring,
            abs_mul, abs_of_nonneg (le_min (by norm_num) (by positivity))]
          calc min (1 / 2 : ℝ) (ε / (2 * (|p.2| + 1))) * |p.2|
              ≤ (ε / (2 * (|p.2| + 1))) * |p.2| := mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
            _ < (ε / (2 * (|p.2| + 1))) * (|p.2| + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
            _ = ε / 2 := by field_simp [(by positivity : (0 : ℝ) < |p.2| + 1)]
            _ < ε := half_lt_self hε

/-! ## 4. Nearby `eq:form` normal form -/

/-- Parameters `(k, ρ, b, c, d, α, β)` of the nearby normal form `eq:form`. -/
@[ext]
structure NormalParams where
  k : ℝ
  ρ : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  α : ℝ
  β : ℝ

namespace NormalParams

instance : Zero NormalParams where
  zero := ⟨0, 0, 0, 0, 0, 0, 0⟩

instance : Add NormalParams where
  add x y := ⟨x.k + y.k, x.ρ + y.ρ, x.b + y.b, x.c + y.c, x.d + y.d, x.α + y.α, x.β + y.β⟩

instance : Neg NormalParams where
  neg x := ⟨-x.k, -x.ρ, -x.b, -x.c, -x.d, -x.α, -x.β⟩

instance : Sub NormalParams where
  sub x y := ⟨x.k - y.k, x.ρ - y.ρ, x.b - y.b, x.c - y.c, x.d - y.d, x.α - y.α, x.β - y.β⟩

instance : SMul ℝ NormalParams where
  smul c x := ⟨c * x.k, c * x.ρ, c * x.b, c * x.c, c * x.d, c * x.α, c * x.β⟩

instance : AddCommGroup NormalParams where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ NormalParams where
  one_smul a := by ext <;> exact one_mul _
  mul_smul r s a := by ext <;> exact mul_assoc _ _ _
  smul_zero r := by ext <;> exact mul_zero _
  smul_add r a b := by ext <;> exact mul_add _ _ _
  add_smul r s a := by ext <;> exact add_mul _ _ _
  zero_smul a := by ext <;> exact zero_mul _

/-- Linear equivalence between `NormalParams` and `Fin 7 → ℝ`. -/
def toFin : NormalParams ≃ₗ[ℝ] (Fin 7 → ℝ) where
  toFun p := ![p.k, p.ρ, p.b, p.c, p.d, p.α, p.β]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6⟩
  left_inv p := by cases p; rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl

instance : NormedAddCommGroup NormalParams :=
  NormedAddCommGroup.induced NormalParams (Fin 7 → ℝ) toFin.toAddMonoidHom toFin.injective

instance : NormedSpace ℝ NormalParams :=
  NormedSpace.induced ℝ NormalParams (Fin 7 → ℝ) toFin.toLinearMap

instance : FiniteDimensional ℝ NormalParams :=
  FiniteDimensional.of_injective toFin.toLinearMap toFin.injective

instance : CompleteSpace NormalParams :=
  FiniteDimensional.completeSpace ℝ NormalParams

/-- Continuous linear equivalence between `NormalParams` and `Fin 7 → ℝ`. -/
def toFinCLE : NormalParams ≃L[ℝ] (Fin 7 → ℝ) :=
  toFin.toContinuousLinearEquiv

lemma continuous_mk_of {α : Type*} [TopologicalSpace α]
    {k ρ b c d α' β : α → ℝ}
    (hk : Continuous k) (hρ : Continuous ρ) (hb : Continuous b) (hc : Continuous c)
    (hd : Continuous d) (hα : Continuous α') (hβ : Continuous β) :
    Continuous (fun a => (⟨k a, ρ a, b a, c a, d a, α' a, β a⟩ : NormalParams)) := by
  have hfin : Continuous (fun a => toFin ⟨k a, ρ a, b a, c a, d a, α' a, β a⟩) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simpa [toFin]
  have hcomp : (fun a => (⟨k a, ρ a, b a, c a, d a, α' a, β a⟩ : NormalParams)) =
      fun a => toFinCLE.symm (toFin ⟨k a, ρ a, b a, c a, d a, α' a, β a⟩) := by
    ext a <;> rfl
  rw [hcomp]
  exact toFinCLE.symm.continuous.comp hfin

end NormalParams

/-- The quadratic vector field in `eq:form` corresponding to parameters `p : NormalParams`:
`ẋ = p.k * (x * y + p.d)`, `ẏ = p.ρ + p.b * x + p.c * x^2 + (p.α + p.β * x) * y - y^2`. -/
def normalField (p : NormalParams) : QuadField where
  p00 := p.k * p.d
  p10 := 0
  p01 := 0
  p20 := 0
  p11 := p.k
  p02 := 0
  q00 := p.ρ
  q10 := p.b
  q01 := p.α
  q20 := p.c
  q11 := p.β
  q02 := -1

@[simp]
lemma normalField_eval (p : NormalParams) (q : ℝ × ℝ) :
    (normalField p).eval q =
      (p.k * (q.1 * q.2 + p.d),
       p.ρ + p.b * q.1 + p.c * q.1 ^ 2 + (p.α + p.β * q.1) * q.2 - q.2 ^ 2) := by
  ext <;> (simp [normalField, QuadField.eval]; ring)

lemma normalField_base (b₀ c₀ : ℝ) :
    normalField ⟨2, 1, b₀, c₀, 0, 0, 0⟩ = (baseCubic b₀ c₀).hamField := by
  refine QuadField.ext_of_eval_eq fun p => ?_
  rw [normalField_eval, hamField_baseCubic_eval]
  ext <;> dsimp <;> ring

private def shearX (lam : ℝ) : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ) where
  toFun p := (p.1 + lam * p.2, p.2)
  invFun p := (p.1 - lam * p.2, p.2)
  left_inv p := Prod.ext (by dsimp; ring) rfl
  right_inv p := Prod.ext (by dsimp; ring) rfl
  linear :=
    { toFun := fun v => (v.1 + lam * v.2, v.2)
      invFun := fun v => (v.1 - lam * v.2, v.2)
      left_inv := fun v => Prod.ext (by dsimp; ring) rfl
      right_inv := fun v => Prod.ext (by dsimp; ring) rfl
      map_add' := fun u v => Prod.ext (by dsimp; ring) rfl
      map_smul' := fun r v => Prod.ext (by dsimp; ring) rfl }
  map_vadd' p v := Prod.ext (by dsimp; ring) rfl

@[simp] private lemma shearX_apply (lam : ℝ) (p : ℝ × ℝ) :
    shearX lam p = (p.1 + lam * p.2, p.2) := rfl

@[simp] private lemma shearX_symm_apply (lam : ℝ) (p : ℝ × ℝ) :
    (shearX lam).symm p = (p.1 - lam * p.2, p.2) := rfl

@[simp] private lemma shearX_linear_apply (lam : ℝ) (v : ℝ × ℝ) :
    (shearX lam).linear v = (v.1 + lam * v.2, v.2) := rfl

@[simp] private lemma shearX_symm_linear_apply (lam : ℝ) (v : ℝ × ℝ) :
    (shearX lam).symm.linear v = (v.1 - lam * v.2, v.2) := rfl

@[simp] private lemma shearX_linear_symm_apply (lam : ℝ) (v : ℝ × ℝ) :
    (shearX lam).linear.symm v = (v.1 - lam * v.2, v.2) := rfl

private def transX (x₀ : ℝ) : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ) where
  toFun p := (p.1 + x₀, p.2)
  invFun p := (p.1 - x₀, p.2)
  left_inv p := Prod.ext (by dsimp; ring) rfl
  right_inv p := Prod.ext (by dsimp; ring) rfl
  linear := LinearEquiv.refl ℝ (ℝ × ℝ)
  map_vadd' p v := Prod.ext (by dsimp; ring) rfl

@[simp] private lemma transX_apply (x₀ : ℝ) (p : ℝ × ℝ) :
    transX x₀ p = (p.1 + x₀, p.2) := rfl

@[simp] private lemma transX_symm_apply (x₀ : ℝ) (p : ℝ × ℝ) :
    (transX x₀).symm p = (p.1 - x₀, p.2) := rfl

@[simp] private lemma transX_linear_apply (x₀ : ℝ) (v : ℝ × ℝ) :
    (transX x₀).linear v = v := rfl

@[simp] private lemma transX_symm_linear_apply (x₀ : ℝ) (v : ℝ × ℝ) :
    (transX x₀).symm.linear v = v := rfl

@[simp] private lemma transX_linear_symm_apply (x₀ : ℝ) (v : ℝ × ℝ) :
    (transX x₀).linear.symm v = v := rfl

private def shearYQuad (m₀ m₁ : ℝ) : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ) where
  toFun p := (p.1, p.2 + m₀ + m₁ * p.1)
  invFun p := (p.1, p.2 - m₀ - m₁ * p.1)
  left_inv p := Prod.ext rfl (by dsimp; ring)
  right_inv p := Prod.ext rfl (by dsimp; ring)
  linear :=
    { toFun := fun v => (v.1, v.2 + m₁ * v.1)
      invFun := fun v => (v.1, v.2 - m₁ * v.1)
      left_inv := fun v => Prod.ext rfl (by dsimp; ring)
      right_inv := fun v => Prod.ext rfl (by dsimp; ring)
      map_add' := fun u v => Prod.ext rfl (by dsimp; ring)
      map_smul' := fun r v => Prod.ext rfl (by dsimp; ring) }
  map_vadd' p v := Prod.ext rfl (by dsimp; ring)

@[simp] private lemma shearYQuad_apply (m₀ m₁ : ℝ) (p : ℝ × ℝ) :
    shearYQuad m₀ m₁ p = (p.1, p.2 + m₀ + m₁ * p.1) := rfl

@[simp] private lemma shearYQuad_symm_apply (m₀ m₁ : ℝ) (p : ℝ × ℝ) :
    (shearYQuad m₀ m₁).symm p = (p.1, p.2 - m₀ - m₁ * p.1) := rfl

@[simp] private lemma shearYQuad_linear_apply (m₀ m₁ : ℝ) (v : ℝ × ℝ) :
    (shearYQuad m₀ m₁).linear v = (v.1, v.2 + m₁ * v.1) := rfl

@[simp] private lemma shearYQuad_symm_linear_apply (m₀ m₁ : ℝ) (v : ℝ × ℝ) :
    (shearYQuad m₀ m₁).symm.linear v = (v.1, v.2 - m₁ * v.1) := rfl

@[simp] private lemma shearYQuad_linear_symm_apply (m₀ m₁ : ℝ) (v : ℝ × ℝ) :
    (shearYQuad m₀ m₁).linear.symm v = (v.1, v.2 - m₁ * v.1) := rfl

private lemma quadField_p00_eq_eval (Y : QuadField) : Y.p00 = (Y.eval (0, 0)).1 := by
  simp [QuadField.eval]

private lemma quadField_p10_eq_eval (Y : QuadField) :
    Y.p10 = ((Y.eval (1, 0)).1 - (Y.eval (-1, 0)).1) / 2 := by
  simp [QuadField.eval]

private lemma quadField_p01_eq_eval (Y : QuadField) :
    Y.p01 = ((Y.eval (0, 1)).1 - (Y.eval (0, -1)).1) / 2 := by
  simp [QuadField.eval]

private lemma quadField_p20_eq_eval (Y : QuadField) :
    Y.p20 = ((Y.eval (1, 0)).1 + (Y.eval (-1, 0)).1 - 2 * (Y.eval (0, 0)).1) / 2 := by
  simp [QuadField.eval]; ring

private lemma quadField_p02_eq_eval (Y : QuadField) :
    Y.p02 = ((Y.eval (0, 1)).1 + (Y.eval (0, -1)).1 - 2 * (Y.eval (0, 0)).1) / 2 := by
  simp [QuadField.eval]; ring

private lemma quadField_p11_eq_eval (Y : QuadField) :
    Y.p11 = (Y.eval (1, 1)).1 - (Y.eval (1, 0)).1 - (Y.eval (0, 1)).1 + (Y.eval (0, 0)).1 := by
  simp [QuadField.eval]; ring

private lemma quadField_q00_eq_eval (Y : QuadField) : Y.q00 = (Y.eval (0, 0)).2 := by
  simp [QuadField.eval]

private lemma quadField_q10_eq_eval (Y : QuadField) :
    Y.q10 = ((Y.eval (1, 0)).2 - (Y.eval (-1, 0)).2) / 2 := by
  simp [QuadField.eval]

private lemma quadField_q01_eq_eval (Y : QuadField) :
    Y.q01 = ((Y.eval (0, 1)).2 - (Y.eval (0, -1)).2) / 2 := by
  simp [QuadField.eval]

private lemma quadField_q20_eq_eval (Y : QuadField) :
    Y.q20 = ((Y.eval (1, 0)).2 + (Y.eval (-1, 0)).2 - 2 * (Y.eval (0, 0)).2) / 2 := by
  simp [QuadField.eval]; ring

private lemma quadField_q02_eq_eval (Y : QuadField) :
    Y.q02 = ((Y.eval (0, 1)).2 + (Y.eval (0, -1)).2 - 2 * (Y.eval (0, 0)).2) / 2 := by
  simp [QuadField.eval]; ring

private lemma quadField_q11_eq_eval (Y : QuadField) :
    Y.q11 = (Y.eval (1, 1)).2 - (Y.eval (1, 0)).2 - (Y.eval (0, 1)).2 + (Y.eval (0, 0)).2 := by
  simp [QuadField.eval]; ring

private lemma continuousOn_quadField_of_eval {α : Type*} [TopologicalSpace α]
    {f : α → QuadField} {s : Set α}
    (heval : ∀ p : ℝ × ℝ, ContinuousOn (fun a => (f a).eval p) s) :
    ContinuousOn f s := by
  have h1 : ∀ p : ℝ × ℝ, ContinuousOn (fun a => ((f a).eval p).1) s := fun p =>
    continuous_fst.comp_continuousOn (heval p)
  have h2 : ∀ p : ℝ × ℝ, ContinuousOn (fun a => ((f a).eval p).2) s := fun p =>
    continuous_snd.comp_continuousOn (heval p)
  have hc00 : ContinuousOn (fun a => (f a).p00) s := by
    rw [show (fun a => (f a).p00) = fun a => ((f a).eval (0, 0)).1 from funext fun a => quadField_p00_eq_eval (f a)]
    exact h1 (0, 0)
  have hc10 : ContinuousOn (fun a => (f a).p10) s := by
    rw [show (fun a => (f a).p10) = fun a => (((f a).eval (1, 0)).1 - ((f a).eval (-1, 0)).1) / 2 from
      funext fun a => quadField_p10_eq_eval (f a)]
    exact ((h1 (1, 0)).sub (h1 (-1, 0))).div_const 2
  have hc01 : ContinuousOn (fun a => (f a).p01) s := by
    rw [show (fun a => (f a).p01) = fun a => (((f a).eval (0, 1)).1 - ((f a).eval (0, -1)).1) / 2 from
      funext fun a => quadField_p01_eq_eval (f a)]
    exact ((h1 (0, 1)).sub (h1 (0, -1))).div_const 2
  have hc20 : ContinuousOn (fun a => (f a).p20) s := by
    rw [show (fun a => (f a).p20) = fun a => (((f a).eval (1, 0)).1 + ((f a).eval (-1, 0)).1 - 2 * ((f a).eval (0, 0)).1) / 2 from
      funext fun a => quadField_p20_eq_eval (f a)]
    exact (((h1 (1, 0)).add (h1 (-1, 0))).sub (continuousOn_const.mul (h1 (0, 0)))).div_const 2
  have hc11 : ContinuousOn (fun a => (f a).p11) s := by
    rw [show (fun a => (f a).p11) = fun a => ((f a).eval (1, 1)).1 - ((f a).eval (1, 0)).1 - ((f a).eval (0, 1)).1 + ((f a).eval (0, 0)).1 from
      funext fun a => quadField_p11_eq_eval (f a)]
    exact (((h1 (1, 1)).sub (h1 (1, 0))).sub (h1 (0, 1))).add (h1 (0, 0))
  have hc02 : ContinuousOn (fun a => (f a).p02) s := by
    rw [show (fun a => (f a).p02) = fun a => (((f a).eval (0, 1)).1 + ((f a).eval (0, -1)).1 - 2 * ((f a).eval (0, 0)).1) / 2 from
      funext fun a => quadField_p02_eq_eval (f a)]
    exact (((h1 (0, 1)).add (h1 (0, -1))).sub (continuousOn_const.mul (h1 (0, 0)))).div_const 2
  have hd00 : ContinuousOn (fun a => (f a).q00) s := by
    rw [show (fun a => (f a).q00) = fun a => ((f a).eval (0, 0)).2 from funext fun a => quadField_q00_eq_eval (f a)]
    exact h2 (0, 0)
  have hd10 : ContinuousOn (fun a => (f a).q10) s := by
    rw [show (fun a => (f a).q10) = fun a => (((f a).eval (1, 0)).2 - ((f a).eval (-1, 0)).2) / 2 from
      funext fun a => quadField_q10_eq_eval (f a)]
    exact ((h2 (1, 0)).sub (h2 (-1, 0))).div_const 2
  have hd01 : ContinuousOn (fun a => (f a).q01) s := by
    rw [show (fun a => (f a).q01) = fun a => (((f a).eval (0, 1)).2 - ((f a).eval (0, -1)).2) / 2 from
      funext fun a => quadField_q01_eq_eval (f a)]
    exact ((h2 (0, 1)).sub (h2 (0, -1))).div_const 2
  have hd20 : ContinuousOn (fun a => (f a).q20) s := by
    rw [show (fun a => (f a).q20) = fun a => (((f a).eval (1, 0)).2 + ((f a).eval (-1, 0)).2 - 2 * ((f a).eval (0, 0)).2) / 2 from
      funext fun a => quadField_q20_eq_eval (f a)]
    exact (((h2 (1, 0)).add (h2 (-1, 0))).sub (continuousOn_const.mul (h2 (0, 0)))).div_const 2
  have hd11 : ContinuousOn (fun a => (f a).q11) s := by
    rw [show (fun a => (f a).q11) = fun a => ((f a).eval (1, 1)).2 - ((f a).eval (1, 0)).2 - ((f a).eval (0, 1)).2 + ((f a).eval (0, 0)).2 from
      funext fun a => quadField_q11_eq_eval (f a)]
    exact (((h2 (1, 1)).sub (h2 (1, 0))).sub (h2 (0, 1))).add (h2 (0, 0))
  have hd02 : ContinuousOn (fun a => (f a).q02) s := by
    rw [show (fun a => (f a).q02) = fun a => (((f a).eval (0, 1)).2 + ((f a).eval (0, -1)).2 - 2 * ((f a).eval (0, 0)).2) / 2 from
      funext fun a => quadField_q02_eq_eval (f a)]
    exact (((h2 (0, 1)).add (h2 (0, -1))).sub (continuousOn_const.mul (h2 (0, 0)))).div_const 2
  have hfin : ContinuousOn (fun a => QuadField.toFin (f a)) s := by
    rw [continuousOn_pi]
    intro i
    fin_cases i <;> simpa [QuadField.toFin]
  have hcomp : f = fun a => QuadField.toFinCLE.symm (QuadField.toFin (f a)) := by
    ext a <;> rfl
  rw [hcomp]
  exact QuadField.toFinCLE.symm.continuous.comp_continuousOn hfin

private lemma continuous_quadField_of_eval {α : Type*} [TopologicalSpace α]
    {f : α → QuadField}
    (heval : ∀ p : ℝ × ℝ, Continuous (fun a => (f a).eval p)) :
    Continuous f := by
  rw [← continuousOn_univ]
  exact continuousOn_quadField_of_eval fun p => (heval p).continuousOn

private def shearXPoly (p : QuadField × ℝ) : ℝ :=
  p.1.p20 * p.2 ^ 2 - p.1.p11 * p.2 + p.1.p02 +
    p.2 * (p.1.q20 * p.2 ^ 2 - p.1.q11 * p.2 + p.1.q02)

private lemma pushforward_shearX_p02 (X : QuadField) (lam : ℝ) :
    (X.pushforward (shearX lam) 1).p02 = shearXPoly (X, lam) := by
  rw [quadField_p02_eq_eval, QuadField.pushforward_eval, QuadField.pushforward_eval,
    QuadField.pushforward_eval]
  simp only [shearXPoly, shearX_linear_apply, shearX_symm_apply, one_smul, QuadField.eval]
  ring

private lemma contDiff_shearXPoly : ContDiff ℝ ⊤ shearXPoly := by
  have hp : ∀ i : Fin 12, ContDiff ℝ ⊤ (fun p : QuadField × ℝ => QuadField.toFinCLE p.1 i) := fun i =>
    ((ContinuousLinearMap.proj i).comp (QuadField.toFinCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ QuadField ℝ))).contDiff
  have hlam : ContDiff ℝ ⊤ (fun p : QuadField × ℝ => p.2) :=
    (ContinuousLinearMap.snd ℝ QuadField ℝ).contDiff
  have h20 := hp 3; have h11 := hp 4; have h02 := hp 5
  have hq20 := hp 9; have hq11 := hp 10; have hq02 := hp 11
  change ContDiff ℝ ⊤ (fun p : QuadField × ℝ =>
    (QuadField.toFinCLE p.1 3 * p.2 ^ 2 - QuadField.toFinCLE p.1 4 * p.2 + QuadField.toFinCLE p.1 5) +
      p.2 * (QuadField.toFinCLE p.1 9 * p.2 ^ 2 - QuadField.toFinCLE p.1 10 * p.2 + QuadField.toFinCLE p.1 11))
  exact (((h20.mul (hlam.pow 2)).sub (h11.mul hlam)).add h02).add
    (hlam.mul (((hq20.mul (hlam.pow 2)).sub (hq11.mul hlam)).add hq02))

private lemma continuous_eval_comp {α : Type*} [TopologicalSpace α]
    {f : α → QuadField} (hf : Continuous f)
    {u v : α → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun a => (f a).eval (u a, v a)) := by
  have hc : ∀ i : Fin 12, Continuous (fun a => QuadField.toFinCLE (f a) i) := fun i =>
    (continuous_apply i).comp (QuadField.toFinCLE.continuous.comp hf)
  have h0 : Continuous (fun a => (f a).p00) := hc 0
  have h1 : Continuous (fun a => (f a).p10) := hc 1
  have h2 : Continuous (fun a => (f a).p01) := hc 2
  have h3 : Continuous (fun a => (f a).p20) := hc 3
  have h4 : Continuous (fun a => (f a).p11) := hc 4
  have h5 : Continuous (fun a => (f a).p02) := hc 5
  have h6 : Continuous (fun a => (f a).q00) := hc 6
  have h7 : Continuous (fun a => (f a).q10) := hc 7
  have h8 : Continuous (fun a => (f a).q01) := hc 8
  have h9 : Continuous (fun a => (f a).q20) := hc 9
  have h10 : Continuous (fun a => (f a).q11) := hc 10
  have h11 : Continuous (fun a => (f a).q02) := hc 11
  have hp1 : Continuous (fun a => ((f a).eval (u a, v a)).1) := by
    simp only [QuadField.eval]
    exact (((((h0.add (h1.mul hu)).add (h2.mul hv)).add
      (h3.mul (hu.pow 2))).add ((h4.mul hu).mul hv)).add (h5.mul (hv.pow 2)))
  have hp2 : Continuous (fun a => ((f a).eval (u a, v a)).2) := by
    simp only [QuadField.eval]
    exact (((((h6.add (h7.mul hu)).add (h8.mul hv)).add
      (h9.mul (hu.pow 2))).add ((h10.mul hu).mul hv)).add (h11.mul (hv.pow 2)))
  exact hp1.prodMk hp2

private lemma continuous_pushforward_shearX :
    Continuous (fun q : QuadField × ℝ => q.1.pushforward (shearX q.2) 1) := by
  refine continuous_quadField_of_eval fun p => ?_
  have heq : (fun q : QuadField × ℝ => (q.1.pushforward (shearX q.2) 1).eval p) =
      fun q =>
        ((q.1.eval (p.1 - q.2 * p.2, p.2)).1 + q.2 * (q.1.eval (p.1 - q.2 * p.2, p.2)).2,
         (q.1.eval (p.1 - q.2 * p.2, p.2)).2) := by
    funext q; simp [QuadField.pushforward_eval]
  rw [heq]
  have hu : Continuous (fun q : QuadField × ℝ => p.1 - q.2 * p.2) :=
    continuous_const.sub (continuous_snd.mul continuous_const)
  have hv : Continuous (fun _ : QuadField × ℝ => p.2) := continuous_const
  have harg : Continuous (fun q : QuadField × ℝ => q.1.eval (p.1 - q.2 * p.2, p.2)) :=
    continuous_eval_comp continuous_fst hu hv
  exact ((continuous_fst.comp harg).add (continuous_snd.mul (continuous_snd.comp harg))).prodMk
    (continuous_snd.comp harg)

private lemma continuous_pushforward_transX :
    Continuous (fun q : QuadField × ℝ => q.1.pushforward (transX q.2) 1) := by
  refine continuous_quadField_of_eval fun p => ?_
  have heq : (fun q : QuadField × ℝ => (q.1.pushforward (transX q.2) 1).eval p) =
      fun q => q.1.eval (p.1 - q.2, p.2) := by
    funext q; simp [QuadField.pushforward_eval]
  rw [heq]
  have hu : Continuous (fun q : QuadField × ℝ => p.1 - q.2) :=
    continuous_const.sub continuous_snd
  have hv : Continuous (fun _ : QuadField × ℝ => p.2) := continuous_const
  exact continuous_eval_comp continuous_fst hu hv

private lemma continuous_pushforward_shearYQuad :
    Continuous (fun q : QuadField × (ℝ × ℝ) => q.1.pushforward (shearYQuad q.2.1 q.2.2) 1) := by
  refine continuous_quadField_of_eval fun p => ?_
  have heq : (fun q : QuadField × (ℝ × ℝ) => (q.1.pushforward (shearYQuad q.2.1 q.2.2) 1).eval p) =
      fun q =>
        ((q.1.eval (p.1, p.2 - q.2.1 - q.2.2 * p.1)).1,
         (q.1.eval (p.1, p.2 - q.2.1 - q.2.2 * p.1)).2 +
           q.2.2 * (q.1.eval (p.1, p.2 - q.2.1 - q.2.2 * p.1)).1) := by
    funext q; simp [QuadField.pushforward_eval]
  rw [heq]
  have hu : Continuous (fun _ : QuadField × (ℝ × ℝ) => p.1) := continuous_const
  have hv : Continuous (fun q : QuadField × (ℝ × ℝ) => p.2 - q.2.1 - q.2.2 * p.1) :=
    (continuous_const.sub (continuous_fst.comp continuous_snd)).sub
      ((continuous_snd.comp continuous_snd).mul continuous_const)
  have harg : Continuous (fun q : QuadField × (ℝ × ℝ) =>
      q.1.eval (p.1, p.2 - q.2.1 - q.2.2 * p.1)) :=
    continuous_eval_comp continuous_fst hu hv
  exact (continuous_fst.comp harg).prodMk
    ((continuous_snd.comp harg).add ((continuous_snd.comp continuous_snd).mul (continuous_fst.comp harg)))

private lemma continuous_pushforward_shearX_comp {α : Type*} [TopologicalSpace α]
    {f : α → QuadField} (hf : Continuous f) {g : α → ℝ} (hg : Continuous g) :
    Continuous (fun a => (f a).pushforward (shearX (g a)) 1) :=
  Continuous.comp (g := fun q : QuadField × ℝ => q.1.pushforward (shearX q.2) 1)
    (f := fun a => (f a, g a)) continuous_pushforward_shearX (hf.prodMk hg)

private lemma continuous_pushforward_transX_comp {α : Type*} [TopologicalSpace α]
    {f : α → QuadField} (hf : Continuous f) {g : α → ℝ} (hg : Continuous g) :
    Continuous (fun a => (f a).pushforward (transX (g a)) 1) :=
  Continuous.comp (g := fun q : QuadField × ℝ => q.1.pushforward (transX q.2) 1)
    (f := fun a => (f a, g a)) continuous_pushforward_transX (hf.prodMk hg)

private lemma continuous_pushforward_shearYQuad_comp {α : Type*} [TopologicalSpace α]
    {f : α → QuadField} (hf : Continuous f)
    {g₁ g₂ : α → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    Continuous (fun a => (f a).pushforward (shearYQuad (g₁ a) (g₂ a)) 1) :=
  Continuous.comp (g := fun q : QuadField × (ℝ × ℝ) => q.1.pushforward (shearYQuad q.2.1 q.2.2) 1)
    (f := fun a => (f a, (g₁ a, g₂ a))) continuous_pushforward_shearYQuad
    (hf.prodMk (hg₁.prodMk hg₂))

private lemma continuousAt_pushforward_shearX_comp {α : Type*} [TopologicalSpace α] {a₀ : α}
    {f : α → QuadField} (hf : ContinuousAt f a₀) {g : α → ℝ} (hg : ContinuousAt g a₀) :
    ContinuousAt (fun a => (f a).pushforward (shearX (g a)) 1) a₀ :=
  ContinuousAt.comp (g := fun q : QuadField × ℝ => q.1.pushforward (shearX q.2) 1)
    (f := fun a => (f a, g a)) continuous_pushforward_shearX.continuousAt (hf.prodMk hg)

private lemma continuousAt_pushforward_transX_comp {α : Type*} [TopologicalSpace α] {a₀ : α}
    {f : α → QuadField} (hf : ContinuousAt f a₀) {g : α → ℝ} (hg : ContinuousAt g a₀) :
    ContinuousAt (fun a => (f a).pushforward (transX (g a)) 1) a₀ :=
  ContinuousAt.comp (g := fun q : QuadField × ℝ => q.1.pushforward (transX q.2) 1)
    (f := fun a => (f a, g a)) continuous_pushforward_transX.continuousAt (hf.prodMk hg)

private lemma continuousAt_pushforward_shearYQuad_comp {α : Type*} [TopologicalSpace α] {a₀ : α}
    {f : α → QuadField} (hf : ContinuousAt f a₀)
    {g₁ g₂ : α → ℝ} (hg₁ : ContinuousAt g₁ a₀) (hg₂ : ContinuousAt g₂ a₀) :
    ContinuousAt (fun a => (f a).pushforward (shearYQuad (g₁ a) (g₂ a)) 1) a₀ :=
  ContinuousAt.comp (g := fun q : QuadField × (ℝ × ℝ) => q.1.pushforward (shearYQuad q.2.1 q.2.2) 1)
    (f := fun a => (f a, (g₁ a, g₂ a))) continuous_pushforward_shearYQuad.continuousAt
    (hf.prodMk (hg₁.prodMk hg₂))

private noncomputable def nearbyRetract (X₀ : QuadField) (r : ℝ) (X : QuadField) : QuadField :=
  X₀ + (r / max r ‖X - X₀‖) • (X - X₀)

private lemma continuous_nearbyRetract (X₀ : QuadField) {r : ℝ} (hr : 0 < r) :
    Continuous (nearbyRetract X₀ r) := by
  have hmax_pos : ∀ X : QuadField, max r ‖X - X₀‖ ≠ 0 := fun X =>
    (hr.trans_le (le_max_left r _)).ne'
  change Continuous fun X : QuadField => X₀ + (r / max r ‖X - X₀‖) • (X - X₀)
  fun_prop (disch := assumption)

private lemma nearbyRetract_mem_closedBall (X₀ : QuadField) {r : ℝ} (hr : 0 < r) (X : QuadField) :
    nearbyRetract X₀ r X ∈ Metric.closedBall X₀ r := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  dsimp [nearbyRetract]
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hden_pos : 0 < max r ‖X - X₀‖ := hr.trans_le (le_max_left _ _)
  have hfrac_nn : 0 ≤ r / max r ‖X - X₀‖ := div_nonneg hr.le hden_pos.le
  rw [abs_of_nonneg hfrac_nn, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  exact mul_le_mul_of_nonneg_left (le_max_right r ‖X - X₀‖) hr.le

private lemma nearbyRetract_eq_of_mem_ball (X₀ : QuadField) {r : ℝ} (hr : 0 < r)
    {X : QuadField} (hX : X ∈ Metric.ball X₀ r) :
    nearbyRetract X₀ r X = X := by
  have hnorm : ‖X - X₀‖ ≤ r := (dist_eq_norm X X₀).symm.trans_le (Metric.mem_ball.1 hX).le
  have hmax : max r ‖X - X₀‖ = r := max_eq_left hnorm
  dsimp [nearbyRetract]
  rw [hmax, div_self hr.ne', one_smul, add_sub_cancel]

private lemma exists_nearbyRetract (X₀ : QuadField) {r : ℝ} (hr : 0 < r) :
    ∃ retract : QuadField → QuadField,
      Continuous retract ∧
      (∀ X, retract X ∈ Metric.closedBall X₀ r) ∧
      (∀ X ∈ Metric.ball X₀ r, retract X = X) :=
  ⟨nearbyRetract X₀ r, continuous_nearbyRetract X₀ hr,
    nearbyRetract_mem_closedBall X₀ hr, fun _ hX => nearbyRetract_eq_of_mem_ball X₀ hr hX⟩

private def nfStep2 (Y₁ : QuadField) : QuadField :=
  Y₁.pushforward (transX (Y₁.p01 / Y₁.p11)) 1

private def nfStep3 (Y₂ : QuadField) : QuadField :=
  Y₂.pushforward (shearYQuad (Y₂.p10 / Y₂.p11) (Y₂.p20 / Y₂.p11)) 1

private lemma pushforward_three_step_eq_normalField (X Y₁ Y₂ Y₃ : QuadField) (lam : ℝ)
    (hY₁ : Y₁ = X.pushforward (shearX lam) 1)
    (hY₂ : Y₂ = nfStep2 Y₁)
    (hY₃ : Y₃ = nfStep3 Y₂)
    (hp02 : Y₁.p02 = 0)
    (hp11 : Y₁.p11 ≠ 0)
    (hq02 : Y₃.q02 ≠ 0) :
    X.pushforward
      ((shearX lam).trans ((transX (Y₁.p01 / Y₁.p11)).trans
        (shearYQuad (Y₂.p10 / Y₂.p11) (Y₂.p20 / Y₂.p11))))
      (-1 / Y₃.q02) =
    normalField
      ⟨(-1 / Y₃.q02) * Y₃.p11, (-1 / Y₃.q02) * Y₃.q00, (-1 / Y₃.q02) * Y₃.q10,
       (-1 / Y₃.q02) * Y₃.q20, Y₃.p00 / Y₃.p11, (-1 / Y₃.q02) * Y₃.q01,
       (-1 / Y₃.q02) * Y₃.q11⟩ := by
  set x₀ := Y₁.p01 / Y₁.p11
  set m₀ := Y₂.p10 / Y₂.p11
  set m₁ := Y₂.p20 / Y₂.p11
  set c_t := -1 / Y₃.q02
  set A := (shearX lam).trans ((transX x₀).trans (shearYQuad m₀ m₁))
  set P : NormalParams :=
    ⟨c_t * Y₃.p11, c_t * Y₃.q00, c_t * Y₃.q10, c_t * Y₃.q20,
     Y₃.p00 / Y₃.p11, c_t * Y₃.q01, c_t * Y₃.q11⟩
  have hY₁_p02 : Y₁.p02 = 0 := hp02
  have hY₁_p11_ne0 : Y₁.p11 ≠ 0 := hp11
  have hY₂_p11 : Y₂.p11 = Y₁.p11 := by
    rw [quadField_p11_eq_eval, quadField_p11_eq_eval, hY₂, nfStep2]
    simp only [QuadField.pushforward_eval, transX_linear_apply, transX_symm_apply, one_smul]
    simp [QuadField.eval]; ring
  have hY₂_p11_ne0 : Y₂.p11 ≠ 0 := by rw [hY₂_p11]; exact hY₁_p11_ne0
  have hY₂_p02 : Y₂.p02 = 0 := by
    rw [quadField_p02_eq_eval, hY₂, nfStep2]
    simp only [QuadField.pushforward_eval, transX_linear_apply, transX_symm_apply, one_smul]
    simp [QuadField.eval, hY₁_p02]; ring
  have hY₃_p11 : Y₃.p11 = Y₂.p11 := by
    rw [quadField_p11_eq_eval, quadField_p11_eq_eval, hY₃, nfStep3]
    simp only [QuadField.pushforward_eval, shearYQuad_linear_apply, shearYQuad_symm_apply, one_smul]
    simp [QuadField.eval, hY₂_p02]; ring
  have hY₃_p11_ne0 : Y₃.p11 ≠ 0 := by rw [hY₃_p11]; exact hY₂_p11_ne0
  have hY₂_p01 : Y₂.p01 = 0 := by
    rw [quadField_p01_eq_eval, hY₂, nfStep2]
    simp only [QuadField.pushforward_eval, transX_linear_apply, transX_symm_apply, one_smul]
    have hcalc : (Y₁.eval (-x₀, 1)).1 - (Y₁.eval (-x₀, -1)).1 =
        2 * (Y₁.p01 - Y₁.p11 * x₀) := by
      simp [QuadField.eval]; ring
    rw [show (0 - x₀, (1 : ℝ)) = (-x₀, 1) by simp,
        show (0 - x₀, (-1 : ℝ)) = (-x₀, -1) by simp, hcalc]
    dsimp [x₀]
    rw [mul_div_cancel₀ _ hY₁_p11_ne0, sub_self]; ring
  have hY₃_p02 : Y₃.p02 = 0 := by
    rw [quadField_p02_eq_eval, hY₃, nfStep3]
    simp only [QuadField.pushforward_eval, shearYQuad_linear_apply, shearYQuad_symm_apply, one_smul]
    simp [QuadField.eval, hY₂_p02]; ring
  have hY₃_p01 : Y₃.p01 = 0 := by
    rw [quadField_p01_eq_eval, hY₃, nfStep3]
    simp only [QuadField.pushforward_eval, shearYQuad_linear_apply, shearYQuad_symm_apply, one_smul]
    simp [QuadField.eval, hY₂_p01, hY₂_p02]
  have hY₃_p10 : Y₃.p10 = 0 := by
    rw [quadField_p10_eq_eval, hY₃, nfStep3]
    simp only [QuadField.pushforward_eval, shearYQuad_linear_apply, shearYQuad_symm_apply, one_smul]
    have hcalc : (Y₂.eval (1, -m₀ - m₁ * 1)).1 - (Y₂.eval (-1, -m₀ - m₁ * -1)).1 =
        2 * (Y₂.p10 - Y₂.p11 * m₀) := by
      simp [QuadField.eval, hY₂_p01, hY₂_p02]; ring
    rw [show (0 - m₀ - m₁ * (1 : ℝ)) = -m₀ - m₁ * 1 by ring,
        show (0 - m₀ - m₁ * (-1 : ℝ)) = -m₀ - m₁ * -1 by ring, hcalc]
    dsimp [m₀]
    rw [mul_div_cancel₀ _ hY₂_p11_ne0, sub_self]; ring
  have hY₃_p20 : Y₃.p20 = 0 := by
    rw [quadField_p20_eq_eval, hY₃, nfStep3]
    simp only [QuadField.pushforward_eval, shearYQuad_linear_apply, shearYQuad_symm_apply, one_smul]
    have hcalc : (Y₂.eval (1, -m₀ - m₁ * 1)).1 + (Y₂.eval (-1, -m₀ - m₁ * -1)).1 -
        2 * (Y₂.eval (0, -m₀ - m₁ * 0)).1 =
        2 * (Y₂.p20 - Y₂.p11 * m₁) := by
      simp [QuadField.eval, hY₂_p01, hY₂_p02]; ring
    rw [show (0 - m₀ - m₁ * (1 : ℝ)) = -m₀ - m₁ * 1 by ring,
        show (0 - m₀ - m₁ * (-1 : ℝ)) = -m₀ - m₁ * -1 by ring,
        show (0 - m₀ - m₁ * (0 : ℝ)) = -m₀ - m₁ * 0 by ring, hcalc]
    dsimp [m₁]
    rw [mul_div_cancel₀ _ hY₂_p11_ne0, sub_self]; ring
  have hY₃_eq' : Y₃ = X.pushforward A 1 := by
    have h1a : Y₂ = (X.pushforward (shearX lam) 1).pushforward (transX x₀) 1 := by
      rw [hY₂, nfStep2, ← hY₁]
    have h1 : Y₂ = X.pushforward ((shearX lam).trans (transX x₀)) 1 := by
      rw [h1a, QuadField.pushforward_comp, one_mul]
    have h2a : Y₃ = (X.pushforward ((shearX lam).trans (transX x₀)) 1).pushforward
        (shearYQuad m₀ m₁) 1 := by
      rw [hY₃, nfStep3, ← h1]
    rw [h2a, QuadField.pushforward_comp, one_mul]
    exact congrArg (fun E => X.pushforward E 1) (AffineEquiv.ext fun _ => rfl)
  have hpush_eq : X.pushforward A c_t =
      Y₃.pushforward (AffineEquiv.refl ℝ (ℝ × ℝ)) c_t := by
    rw [hY₃_eq', QuadField.pushforward_comp, mul_one]
    exact congrArg (fun E => X.pushforward E c_t) (AffineEquiv.ext fun _ => rfl)
  rw [hpush_eq]
  refine QuadField.ext_of_eval_eq fun p => ?_
  rw [QuadField.pushforward_eval, normalField_eval]
  have hrefl_lin : ∀ v : ℝ × ℝ, (AffineEquiv.refl ℝ (ℝ × ℝ)).linear v = v := fun _ => rfl
  have hrefl_symm : (AffineEquiv.refl ℝ (ℝ × ℝ)).symm p = p := rfl
  rw [hrefl_lin, hrefl_symm]
  simp only [smul_eq_mul, Prod.smul_mk, QuadField.eval, hY₃_p10, hY₃_p01, hY₃_p20, hY₃_p02, P]
  ext
  · dsimp
    have hmul : (c_t * Y₃.p11) * (p.1 * p.2 + Y₃.p00 / Y₃.p11) =
        c_t * (Y₃.p00 + Y₃.p11 * p.1 * p.2) := by
      field_simp [hY₃_p11_ne0]; ring
    linarith [show c_t * (Y₃.p00 + 0 * p.1 + 0 * p.2 + 0 * p.1 ^ 2 + Y₃.p11 * p.1 * p.2 + 0 * p.2 ^ 2) =
      c_t * (Y₃.p00 + Y₃.p11 * p.1 * p.2) by ring]
  · dsimp
    have hY₃_q02_ne0 : Y₃.q02 ≠ 0 := hq02
    have hq02' : c_t * Y₃.q02 = -1 := by
      dsimp [c_t]; field_simp [hY₃_q02_ne0]
    calc c_t * (Y₃.q00 + Y₃.q10 * p.1 + Y₃.q01 * p.2 + Y₃.q20 * p.1 ^ 2 +
          Y₃.q11 * p.1 * p.2 + Y₃.q02 * p.2 ^ 2)
        = c_t * Y₃.q00 + c_t * Y₃.q10 * p.1 + c_t * Y₃.q20 * p.1 ^ 2 +
            (c_t * Y₃.q01 + c_t * Y₃.q11 * p.1) * p.2 +
            (c_t * Y₃.q02) * p.2 ^ 2 := by ring
      _ = c_t * Y₃.q00 + c_t * Y₃.q10 * p.1 + c_t * Y₃.q20 * p.1 ^ 2 +
            (c_t * Y₃.q01 + c_t * Y₃.q11 * p.1) * p.2 - p.2 ^ 2 := by
          rw [hq02']; ring

private lemma nearby_implicit_shear (b₀ c₀ : ℝ) :
    let X₀ := (baseCubic b₀ c₀).hamField
    ∃ u ∈ 𝓝 X₀, ∃ ψ : QuadField → ℝ,
      ContinuousOn ψ u ∧ ContinuousAt ψ X₀ ∧ ψ X₀ = 0 ∧
      ∀ᶠ X in 𝓝 X₀, shearXPoly (X, ψ X) = 0 := by
  set X₀ := (baseCubic b₀ c₀).hamField
  have hX₀_base : X₀ = normalField ⟨2, 1, b₀, c₀, 0, 0, 0⟩ := (normalField_base b₀ c₀).symm
  have hcdf : ContDiffAt ℝ 1 shearXPoly (X₀, 0) :=
    (contDiff_shearXPoly.of_le (by simp)).contDiffAt
  have hX₀_p20 : X₀.p20 = 0 := by rw [hX₀_base]; rfl
  have hX₀_p11 : X₀.p11 = 2 := by rw [hX₀_base]; rfl
  have hX₀_p02 : X₀.p02 = 0 := by rw [hX₀_base]; rfl
  have hX₀_q20 : X₀.q20 = c₀ := by rw [hX₀_base]; rfl
  have hX₀_q11 : X₀.q11 = 0 := by rw [hX₀_base]; rfl
  have hX₀_q02 : X₀.q02 = -1 := by rw [hX₀_base]; rfl
  have hF0 : shearXPoly (X₀, 0) = 0 := by
    simp [shearXPoly, hX₀_p02]
  have hderiv_lam : HasDerivAt (fun t : ℝ => shearXPoly (X₀, t)) (-3) 0 := by
    have hfun : (fun t : ℝ => shearXPoly (X₀, t)) = fun t => c₀ * t ^ 3 - 3 * t := by
      funext t
      simp [shearXPoly, hX₀_p20, hX₀_p11, hX₀_p02, hX₀_q20, hX₀_q11, hX₀_q02]
      ring
    rw [hfun]
    have hd := (((hasDerivAt_id (0 : ℝ)).pow 3).const_mul c₀).sub ((hasDerivAt_id (0 : ℝ)).const_mul 3)
    exact hd.congr_deriv (by norm_num)
  have hlin_inv : (fderiv ℝ shearXPoly (X₀, 0) ∘L .inr ℝ QuadField ℝ).IsInvertible := by
    have hstrict := hcdf.hasStrictFDerivAt_fderiv (by norm_num)
    have hfderiv : HasFDerivAt shearXPoly (fderiv ℝ shearXPoly (X₀, 0)) (X₀, 0) := hstrict.hasFDerivAt
    have hinr : HasDerivAt (fun t : ℝ => (X₀, t)) (0, 1) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) X₀) (hasDerivAt_id (0 : ℝ))
    have hcomp : HasDerivAt (fun t : ℝ => shearXPoly (X₀, t))
        (fderiv ℝ shearXPoly (X₀, 0) (0, 1)) 0 :=
      hfderiv.comp_hasDerivAt 0 hinr
    have hval1 : (fderiv ℝ shearXPoly (X₀, 0) ∘L .inr ℝ QuadField ℝ) 1 = -3 :=
      hcomp.unique hderiv_lam
    let e : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun t => -3 * t
        invFun := fun t => (-1 / 3) * t
        left_inv := fun t => by ring
        right_inv := fun t => by ring
        map_add' := fun a b => by ring
        map_smul' := fun r a => by dsimp; ring
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine ⟨e, ?_⟩
    apply ContinuousLinearMap.ext_ring
    rw [hval1]
    dsimp [e]
    ring
  let ψ : QuadField → ℝ := hcdf.implicitFunction (by norm_num) hlin_inv
  have hψ0 : ψ X₀ = 0 := hcdf.implicitFunction_apply_self (by norm_num) hlin_inv
  have hψ_ev : ∀ᶠ X in 𝓝 X₀, shearXPoly (X, ψ X) = 0 := by
    have h := hcdf.eventually_apply_implicitFunction (by norm_num) hlin_inv
    filter_upwards [h] with X hX
    exact hX.trans hF0
  have hψ_contDiff : ContDiffAt ℝ 1 ψ X₀ :=
    hcdf.contDiffAt_implicitFunction (by norm_num) hlin_inv
  have hψ_contAt : ContinuousAt ψ X₀ := hψ_contDiff.continuousAt
  obtain ⟨u, hu_nhds, hu_cd⟩ := hψ_contDiff.contDiffOn le_rfl (by simp)
  exact ⟨u, hu_nhds, ψ, hu_cd.continuousOn, hψ_contAt, hψ0, hψ_ev⟩

private lemma continuous_p00 : Continuous (fun X : QuadField => X.p00) :=
  (continuous_apply 0).comp QuadField.toFinCLE.continuous
private lemma continuous_p10 : Continuous (fun X : QuadField => X.p10) :=
  (continuous_apply 1).comp QuadField.toFinCLE.continuous
private lemma continuous_p01 : Continuous (fun X : QuadField => X.p01) :=
  (continuous_apply 2).comp QuadField.toFinCLE.continuous
private lemma continuous_p20 : Continuous (fun X : QuadField => X.p20) :=
  (continuous_apply 3).comp QuadField.toFinCLE.continuous
private lemma continuous_p11 : Continuous (fun X : QuadField => X.p11) :=
  (continuous_apply 4).comp QuadField.toFinCLE.continuous
private lemma continuous_q00 : Continuous (fun X : QuadField => X.q00) :=
  (continuous_apply 6).comp QuadField.toFinCLE.continuous
private lemma continuous_q10 : Continuous (fun X : QuadField => X.q10) :=
  (continuous_apply 7).comp QuadField.toFinCLE.continuous
private lemma continuous_q01 : Continuous (fun X : QuadField => X.q01) :=
  (continuous_apply 8).comp QuadField.toFinCLE.continuous
private lemma continuous_q20 : Continuous (fun X : QuadField => X.q20) :=
  (continuous_apply 9).comp QuadField.toFinCLE.continuous
private lemma continuous_q11 : Continuous (fun X : QuadField => X.q11) :=
  (continuous_apply 10).comp QuadField.toFinCLE.continuous
private lemma continuous_q02 : Continuous (fun X : QuadField => X.q02) :=
  (continuous_apply 11).comp QuadField.toFinCLE.continuous

private lemma continuous_p00_comp {α : Type*} [TopologicalSpace α] {f : α → QuadField} (hf : Continuous f) :
    Continuous (fun a => (f a).p00) :=
  Continuous.comp (g := fun X : QuadField => X.p00) (f := f) continuous_p00 hf
private lemma continuous_p10_comp {α : Type*} [TopologicalSpace α] {f : α → QuadField} (hf : Continuous f) :
    Continuous (fun a => (f a).p10) :=
  Continuous.comp (g := fun X : QuadField => X.p10) (f := f) continuous_p10 hf
private lemma continuous_p01_comp {α : Type*} [TopologicalSpace α] {f : α → QuadField} (hf : Continuous f) :
    Continuous (fun a => (f a).p01) :=
  Continuous.comp (g := fun X : QuadField => X.p01) (f := f) continuous_p01 hf
private lemma continuous_p20_comp {α : Type*} [TopologicalSpace α] {f : α → QuadField} (hf : Continuous f) :
    Continuous (fun a => (f a).p20) :=
  Continuous.comp (g := fun X : QuadField => X.p20) (f := f) continuous_p20 hf
private lemma continuous_p11_comp {α : Type*} [TopologicalSpace α] {f : α → QuadField} (hf : Continuous f) :
    Continuous (fun a => (f a).p11) :=
  Continuous.comp (g := fun X : QuadField => X.p11) (f := f) continuous_p11 hf
private lemma continuous_q00_comp {α : Type*} [TopologicalSpace α] {f : α → QuadField} (hf : Continuous f) :
    Continuous (fun a => (f a).q00) :=
  Continuous.comp (g := fun X : QuadField => X.q00) (f := f) continuous_q00 hf
private lemma continuous_q10_comp {α : Type*} [TopologicalSpace α] {f : α → QuadField} (hf : Continuous f) :
    Continuous (fun a => (f a).q10) :=
  Continuous.comp (g := fun X : QuadField => X.q10) (f := f) continuous_q10 hf
private lemma continuous_q01_comp {α : Type*} [TopologicalSpace α] {f : α → QuadField} (hf : Continuous f) :
    Continuous (fun a => (f a).q01) :=
  Continuous.comp (g := fun X : QuadField => X.q01) (f := f) continuous_q01 hf
private lemma continuous_q20_comp {α : Type*} [TopologicalSpace α] {f : α → QuadField} (hf : Continuous f) :
    Continuous (fun a => (f a).q20) :=
  Continuous.comp (g := fun X : QuadField => X.q20) (f := f) continuous_q20 hf
private lemma continuous_q11_comp {α : Type*} [TopologicalSpace α] {f : α → QuadField} (hf : Continuous f) :
    Continuous (fun a => (f a).q11) :=
  Continuous.comp (g := fun X : QuadField => X.q11) (f := f) continuous_q11 hf
private lemma continuous_q02_comp {α : Type*} [TopologicalSpace α] {f : α → QuadField} (hf : Continuous f) :
    Continuous (fun a => (f a).q02) :=
  Continuous.comp (g := fun X : QuadField => X.q02) (f := f) continuous_q02 hf

private lemma continuousAt_p10_comp {α : Type*} [TopologicalSpace α] {a₀ : α} {f : α → QuadField}
    (hf : ContinuousAt f a₀) : ContinuousAt (fun a => (f a).p10) a₀ :=
  ContinuousAt.comp (g := fun X : QuadField => X.p10) (f := f) continuous_p10.continuousAt hf
private lemma continuousAt_p01_comp {α : Type*} [TopologicalSpace α] {a₀ : α} {f : α → QuadField}
    (hf : ContinuousAt f a₀) : ContinuousAt (fun a => (f a).p01) a₀ :=
  ContinuousAt.comp (g := fun X : QuadField => X.p01) (f := f) continuous_p01.continuousAt hf
private lemma continuousAt_p20_comp {α : Type*} [TopologicalSpace α] {a₀ : α} {f : α → QuadField}
    (hf : ContinuousAt f a₀) : ContinuousAt (fun a => (f a).p20) a₀ :=
  ContinuousAt.comp (g := fun X : QuadField => X.p20) (f := f) continuous_p20.continuousAt hf
private lemma continuousAt_p11_comp {α : Type*} [TopologicalSpace α] {a₀ : α} {f : α → QuadField}
    (hf : ContinuousAt f a₀) : ContinuousAt (fun a => (f a).p11) a₀ :=
  ContinuousAt.comp (g := fun X : QuadField => X.p11) (f := f) continuous_p11.continuousAt hf
private lemma continuousAt_q02_comp {α : Type*} [TopologicalSpace α] {a₀ : α} {f : α → QuadField}
    (hf : ContinuousAt f a₀) : ContinuousAt (fun a => (f a).q02) a₀ :=
  ContinuousAt.comp (g := fun X : QuadField => X.q02) (f := f) continuous_q02.continuousAt hf

private noncomputable def rawY₁ (ψ : QuadField → ℝ) (X : QuadField) : QuadField :=
  X.pushforward (shearX (ψ X)) 1

private noncomputable def rawY₂ (ψ : QuadField → ℝ) (X : QuadField) : QuadField :=
  nfStep2 (rawY₁ ψ X)

private noncomputable def rawY₃ (ψ : QuadField → ℝ) (X : QuadField) : QuadField :=
  nfStep3 (rawY₂ ψ X)

private noncomputable def nfLam (retract : QuadField → QuadField) (ψ : QuadField → ℝ) (X : QuadField) : ℝ :=
  ψ (retract X)

private noncomputable def nfY₁ (retract : QuadField → QuadField) (ψ : QuadField → ℝ) (X : QuadField) : QuadField :=
  rawY₁ ψ (retract X)

private noncomputable def nfX₀ (retract : QuadField → QuadField) (ψ : QuadField → ℝ) (X : QuadField) : ℝ :=
  (nfY₁ retract ψ X).p01 / (nfY₁ retract ψ X).p11

private noncomputable def nfY₂ (retract : QuadField → QuadField) (ψ : QuadField → ℝ) (X : QuadField) : QuadField :=
  rawY₂ ψ (retract X)

private noncomputable def nfM₀ (retract : QuadField → QuadField) (ψ : QuadField → ℝ) (X : QuadField) : ℝ :=
  (nfY₂ retract ψ X).p10 / (nfY₂ retract ψ X).p11

private noncomputable def nfM₁ (retract : QuadField → QuadField) (ψ : QuadField → ℝ) (X : QuadField) : ℝ :=
  (nfY₂ retract ψ X).p20 / (nfY₂ retract ψ X).p11

private noncomputable def nfY₃ (retract : QuadField → QuadField) (ψ : QuadField → ℝ) (X : QuadField) : QuadField :=
  rawY₃ ψ (retract X)

private noncomputable def nfTime (retract : QuadField → QuadField) (ψ : QuadField → ℝ) (X : QuadField) : ℝ :=
  -1 / (nfY₃ retract ψ X).q02

private noncomputable def nfAffine (retract : QuadField → QuadField) (ψ : QuadField → ℝ) (X : QuadField) :
    ℝ × ℝ ≃ᵃ[ℝ] ℝ × ℝ :=
  (shearX (nfLam retract ψ X)).trans
    ((transX (nfX₀ retract ψ X)).trans (shearYQuad (nfM₀ retract ψ X) (nfM₁ retract ψ X)))

private noncomputable def nfNormalParams (retract : QuadField → QuadField) (ψ : QuadField → ℝ) (X : QuadField) :
    NormalParams :=
  ⟨nfTime retract ψ X * (nfY₃ retract ψ X).p11,
   nfTime retract ψ X * (nfY₃ retract ψ X).q00,
   nfTime retract ψ X * (nfY₃ retract ψ X).q10,
   nfTime retract ψ X * (nfY₃ retract ψ X).q20,
   (nfY₃ retract ψ X).p00 / (nfY₃ retract ψ X).p11,
   nfTime retract ψ X * (nfY₃ retract ψ X).q01,
   nfTime retract ψ X * (nfY₃ retract ψ X).q11⟩

private lemma nf_continuous (X₀ : QuadField) {r : ℝ}
    {retract : QuadField → QuadField}
    (hret_cont : Continuous retract)
    (hret_mem : ∀ X, retract X ∈ Metric.closedBall X₀ r)
    {u : Set QuadField} {ψ : QuadField → ℝ}
    (hu_contOn : ContinuousOn ψ u)
    (hsub_u : ∀ X ∈ Metric.closedBall X₀ r, X ∈ u)
    (hsub_p02 : ∀ X ∈ Metric.closedBall X₀ r, shearXPoly (X, ψ X) = 0)
    (hsub_p11 : ∀ X ∈ Metric.closedBall X₀ r, 1 < (rawY₁ ψ X).p11)
    (hsub_q02 : ∀ X ∈ Metric.closedBall X₀ r, (rawY₃ ψ X).q02 < -1 / 2) :
    Continuous (nfNormalParams retract ψ) ∧
    Continuous (nfTime retract ψ) ∧
    Continuous (fun q : QuadField × (ℝ × ℝ) => nfAffine retract ψ q.1 q.2) ∧
    Continuous (fun q : QuadField × (ℝ × ℝ) => (nfAffine retract ψ q.1).symm q.2) := by
  have hlam_cont : Continuous (nfLam retract ψ) :=
    hu_contOn.comp_continuous hret_cont fun X => hsub_u _ (hret_mem X)
  have hY₁_eq_pf : nfY₁ retract ψ = fun X => (retract X).pushforward (shearX (nfLam retract ψ X)) 1 :=
    rfl
  have hY₁_cont : Continuous (nfY₁ retract ψ) := by
    rw [hY₁_eq_pf]
    exact continuous_pushforward_shearX_comp hret_cont hlam_cont
  have hY₁_p11_ne0 : ∀ X, (nfY₁ retract ψ X).p11 ≠ 0 := fun X =>
    (zero_lt_one.trans (hsub_p11 _ (hret_mem X))).ne'
  have hx₀_cont : Continuous (nfX₀ retract ψ) :=
    (continuous_p01_comp hY₁_cont).div (continuous_p11_comp hY₁_cont) hY₁_p11_ne0
  have hY₂_eq_pf : nfY₂ retract ψ = fun X => (nfY₁ retract ψ X).pushforward (transX (nfX₀ retract ψ X)) 1 :=
    rfl
  have hY₂_cont : Continuous (nfY₂ retract ψ) := by
    rw [hY₂_eq_pf]
    exact continuous_pushforward_transX_comp hY₁_cont hx₀_cont
  have hY₂_p11_eq : ∀ X, (nfY₂ retract ψ X).p11 = (nfY₁ retract ψ X).p11 := fun X => by
    rw [nfY₂, rawY₂, nfStep2, ← nfY₁, quadField_p11_eq_eval, quadField_p11_eq_eval]
    simp only [QuadField.pushforward_eval, transX_linear_apply, transX_symm_apply, one_smul]
    simp [QuadField.eval]; ring
  have hY₂_p11_ne0 : ∀ X, (nfY₂ retract ψ X).p11 ≠ 0 := fun X => by
    rw [hY₂_p11_eq]; exact hY₁_p11_ne0 X
  have hm₀_cont : Continuous (nfM₀ retract ψ) :=
    (continuous_p10_comp hY₂_cont).div (continuous_p11_comp hY₂_cont) hY₂_p11_ne0
  have hm₁_cont : Continuous (nfM₁ retract ψ) :=
    (continuous_p20_comp hY₂_cont).div (continuous_p11_comp hY₂_cont) hY₂_p11_ne0
  have hY₃_eq_pf : nfY₃ retract ψ =
      fun X => (nfY₂ retract ψ X).pushforward (shearYQuad (nfM₀ retract ψ X) (nfM₁ retract ψ X)) 1 :=
    rfl
  have hY₃_cont : Continuous (nfY₃ retract ψ) := by
    rw [hY₃_eq_pf]
    exact continuous_pushforward_shearYQuad_comp hY₂_cont hm₀_cont hm₁_cont
  have hY₃_q02_lt : ∀ X, (nfY₃ retract ψ X).q02 < -1 / 2 := fun X => hsub_q02 _ (hret_mem X)
  have hY₃_q02_ne0 : ∀ X, (nfY₃ retract ψ X).q02 ≠ 0 := fun X => by linarith [hY₃_q02_lt X]
  have hc_cont : Continuous (nfTime retract ψ) :=
    continuous_const.div (continuous_q02_comp hY₃_cont) hY₃_q02_ne0
  have hA_cont : Continuous (fun q : QuadField × (ℝ × ℝ) => nfAffine retract ψ q.1 q.2) := by
    have heq : (fun q : QuadField × (ℝ × ℝ) => nfAffine retract ψ q.1 q.2) = fun q =>
        (q.2.1 + nfLam retract ψ q.1 * q.2.2 + nfX₀ retract ψ q.1,
         q.2.2 + nfM₀ retract ψ q.1 +
           nfM₁ retract ψ q.1 * (q.2.1 + nfLam retract ψ q.1 * q.2.2 + nfX₀ retract ψ q.1)) := by
      funext q
      simp only [nfAffine, AffineEquiv.trans_apply, shearX_apply, transX_apply, shearYQuad_apply]
    rw [heq]
    have h1 : Continuous (fun q : QuadField × (ℝ × ℝ) =>
        q.2.1 + nfLam retract ψ q.1 * q.2.2 + nfX₀ retract ψ q.1) :=
      ((continuous_fst.comp continuous_snd).add
        ((hlam_cont.comp continuous_fst).mul (continuous_snd.comp continuous_snd))).add
        (hx₀_cont.comp continuous_fst)
    have h2 : Continuous (fun q : QuadField × (ℝ × ℝ) =>
        q.2.2 + nfM₀ retract ψ q.1 +
          nfM₁ retract ψ q.1 * (q.2.1 + nfLam retract ψ q.1 * q.2.2 + nfX₀ retract ψ q.1)) :=
      ((continuous_snd.comp continuous_snd).add (hm₀_cont.comp continuous_fst)).add
        ((hm₁_cont.comp continuous_fst).mul h1)
    exact h1.prodMk h2
  have hA_symm_cont : Continuous (fun q : QuadField × (ℝ × ℝ) => (nfAffine retract ψ q.1).symm q.2) := by
    have heq : (fun q : QuadField × (ℝ × ℝ) => (nfAffine retract ψ q.1).symm q.2) = fun q =>
        ((q.2.1 - nfX₀ retract ψ q.1) -
            nfLam retract ψ q.1 * (q.2.2 - nfM₀ retract ψ q.1 - nfM₁ retract ψ q.1 * q.2.1),
         q.2.2 - nfM₀ retract ψ q.1 - nfM₁ retract ψ q.1 * q.2.1) := by
      funext q
      rw [AffineEquiv.symm_apply_eq]
      simp only [nfAffine, AffineEquiv.trans_apply, shearX_apply, transX_apply, shearYQuad_apply]
      ext <;> ring
    rw [heq]
    have h2 : Continuous (fun q : QuadField × (ℝ × ℝ) =>
        q.2.2 - nfM₀ retract ψ q.1 - nfM₁ retract ψ q.1 * q.2.1) :=
      ((continuous_snd.comp continuous_snd).sub (hm₀_cont.comp continuous_fst)).sub
        ((hm₁_cont.comp continuous_fst).mul (continuous_fst.comp continuous_snd))
    have h1 : Continuous (fun q : QuadField × (ℝ × ℝ) =>
        (q.2.1 - nfX₀ retract ψ q.1) -
          nfLam retract ψ q.1 * (q.2.2 - nfM₀ retract ψ q.1 - nfM₁ retract ψ q.1 * q.2.1)) :=
      ((continuous_fst.comp continuous_snd).sub (hx₀_cont.comp continuous_fst)).sub
        ((hlam_cont.comp continuous_fst).mul h2)
    exact h1.prodMk h2
  have hY₃_p11_eq : ∀ X, (nfY₃ retract ψ X).p11 = (nfY₂ retract ψ X).p11 := fun X => by
    have hp02_1 : (nfY₁ retract ψ X).p02 = 0 := by
      rw [nfY₁, rawY₁, pushforward_shearX_p02]
      exact hsub_p02 _ (hret_mem X)
    have hp02_2 : (nfY₂ retract ψ X).p02 = 0 := by
      have heq_p02 : ((nfY₁ retract ψ X).pushforward
          (transX ((nfY₁ retract ψ X).p01 / (nfY₁ retract ψ X).p11)) 1).p02 =
          (nfY₁ retract ψ X).p02 := by
        rw [quadField_p02_eq_eval, quadField_p02_eq_eval]
        simp only [QuadField.pushforward_eval, transX_linear_apply, transX_symm_apply, one_smul]
        simp [QuadField.eval]; ring
      rw [nfY₂, rawY₂, nfStep2, ← nfY₁, heq_p02, hp02_1]
    have heq_p11 : ((nfY₂ retract ψ X).pushforward
        (shearYQuad (nfM₀ retract ψ X) (nfM₁ retract ψ X)) 1).p11 =
        (nfY₂ retract ψ X).p11 - 2 * (nfM₁ retract ψ X) * (nfY₂ retract ψ X).p02 := by
      rw [quadField_p11_eq_eval, quadField_p11_eq_eval]
      simp only [QuadField.pushforward_eval, shearYQuad_linear_apply, shearYQuad_symm_apply, one_smul]
      simp [QuadField.eval]; ring
    rw [nfY₃, rawY₃, nfStep3, ← nfY₂, ← nfM₀, ← nfM₁, heq_p11, hp02_2]
    ring
  have hY₃_p11_ne0 : ∀ X, (nfY₃ retract ψ X).p11 ≠ 0 := fun X => by
    rw [hY₃_p11_eq]; exact hY₂_p11_ne0 X
  have hP_cont : Continuous (nfNormalParams retract ψ) :=
    NormalParams.continuous_mk_of
      (hc_cont.mul (continuous_p11_comp hY₃_cont))
      (hc_cont.mul (continuous_q00_comp hY₃_cont))
      (hc_cont.mul (continuous_q10_comp hY₃_cont))
      (hc_cont.mul (continuous_q20_comp hY₃_cont))
      ((continuous_p00_comp hY₃_cont).div (continuous_p11_comp hY₃_cont) hY₃_p11_ne0)
      (hc_cont.mul (continuous_q01_comp hY₃_cont))
      (hc_cont.mul (continuous_q11_comp hY₃_cont))
  exact ⟨hP_cont, hc_cont, hA_cont, hA_symm_cont⟩

private lemma nf_at_zero (X₀ : QuadField) {b₀ c₀ : ℝ}
    {retract : QuadField → QuadField} (hret_0 : retract X₀ = X₀) (ψ : QuadField → ℝ)
    (hX₀_base : X₀ = normalField ⟨2, 1, b₀, c₀, 0, 0, 0⟩) (hψ0 : ψ X₀ = 0) :
    nfNormalParams retract ψ X₀ = ⟨2, 1, b₀, c₀, 0, 0, 0⟩ ∧
    nfAffine retract ψ X₀ = AffineEquiv.refl ℝ (ℝ × ℝ) ∧
    nfTime retract ψ X₀ = 1 := by
  have hlam0 : nfLam retract ψ X₀ = 0 := by rw [nfLam, hret_0, hψ0]
  have hY₁_0 : nfY₁ retract ψ X₀ = X₀ := by
    rw [nfY₁, rawY₁, hret_0, hψ0]
    exact QuadField.ext_of_eval_eq fun p => by simp [QuadField.pushforward_eval]
  have hx₀_0 : nfX₀ retract ψ X₀ = 0 := by
    rw [nfX₀, hY₁_0]
    have : X₀.p01 = 0 := by rw [hX₀_base]; rfl
    rw [this, zero_div]
  have hY₂_0 : nfY₂ retract ψ X₀ = X₀ := by
    rw [nfY₂, rawY₂, nfStep2, ← nfY₁, hY₁_0]
    have : X₀.p01 = 0 := by rw [hX₀_base]; rfl
    rw [this, zero_div]
    exact QuadField.ext_of_eval_eq fun p => by simp [QuadField.pushforward_eval]
  have hm₀_0 : nfM₀ retract ψ X₀ = 0 := by
    rw [nfM₀, hY₂_0]
    have : X₀.p10 = 0 := by rw [hX₀_base]; rfl
    rw [this, zero_div]
  have hm₁_0 : nfM₁ retract ψ X₀ = 0 := by
    rw [nfM₁, hY₂_0]
    have : X₀.p20 = 0 := by rw [hX₀_base]; rfl
    rw [this, zero_div]
  have hY₃_0 : nfY₃ retract ψ X₀ = X₀ := by
    rw [nfY₃, rawY₃, nfStep3, ← nfY₂, hY₂_0]
    have hp10 : X₀.p10 = 0 := by rw [hX₀_base]; rfl
    have hp20 : X₀.p20 = 0 := by rw [hX₀_base]; rfl
    rw [hp10, hp20, zero_div]
    exact QuadField.ext_of_eval_eq fun p => by simp [QuadField.pushforward_eval]
  have hq02 : X₀.q02 = -1 := by rw [hX₀_base]; rfl
  have hc0 : nfTime retract ψ X₀ = 1 := by rw [nfTime, hY₃_0, hq02]; norm_num
  have hA0 : nfAffine retract ψ X₀ = AffineEquiv.refl ℝ (ℝ × ℝ) := by
    refine AffineEquiv.ext fun p => ?_
    rw [nfAffine, hlam0, hx₀_0, hm₀_0, hm₁_0]
    simp only [AffineEquiv.trans_apply, shearX_apply, transX_apply, shearYQuad_apply,
      AffineEquiv.refl_apply, zero_mul, add_zero]
  have hP0 : nfNormalParams retract ψ X₀ = ⟨2, 1, b₀, c₀, 0, 0, 0⟩ := by
    rw [nfNormalParams, hc0, hY₃_0, hX₀_base]
    ext <;> simp [normalField]
  exact ⟨hP0, hA0, hc0⟩

private lemma nf_on_ball (X₀ : QuadField) {r : ℝ}
    {retract : QuadField → QuadField}
    (hret_mem : ∀ X, retract X ∈ Metric.closedBall X₀ r)
    (hret_ball : ∀ X ∈ Metric.ball X₀ r, retract X = X)
    (ψ : QuadField → ℝ)
    (hsub_p02 : ∀ X ∈ Metric.closedBall X₀ r, shearXPoly (X, ψ X) = 0)
    (hsub_p11 : ∀ X ∈ Metric.closedBall X₀ r, 1 < (rawY₁ ψ X).p11)
    (hsub_q02 : ∀ X ∈ Metric.closedBall X₀ r, (rawY₃ ψ X).q02 < -1 / 2) :
    ∀ X ∈ Metric.ball X₀ r,
      0 < nfTime retract ψ X ∧
      X.pushforward (nfAffine retract ψ X) (nfTime retract ψ X) = normalField (nfNormalParams retract ψ X) := by
  intro X hX
  have hret_memX : retract X ∈ Metric.closedBall X₀ r := hret_mem X
  have hq02_lt : (nfY₃ retract ψ X).q02 < -1 / 2 := hsub_q02 _ hret_memX
  have hq02_ne0 : (nfY₃ retract ψ X).q02 ≠ 0 := by linarith
  refine ⟨div_pos_of_neg_of_neg (by norm_num) (by linarith), ?_⟩
  have hretX : retract X = X := hret_ball X hX
  have hY₁_atX : nfY₁ retract ψ X = X.pushforward (shearX (nfLam retract ψ X)) 1 := by
    rw [nfY₁, rawY₁, nfLam, hretX]
  have hp02_X : (nfY₁ retract ψ X).p02 = 0 := by
    rw [nfY₁, rawY₁, pushforward_shearX_p02]
    exact hsub_p02 _ hret_memX
  have hp11_X : (nfY₁ retract ψ X).p11 ≠ 0 :=
    (zero_lt_one.trans (hsub_p11 _ hret_memX)).ne'
  have hY₂_eq_step : nfY₂ retract ψ X = nfStep2 (nfY₁ retract ψ X) := by
    rw [nfY₂, rawY₂, ← nfY₁]
  have hY₃_eq_step : nfY₃ retract ψ X = nfStep3 (nfY₂ retract ψ X) := by
    rw [nfY₃, rawY₃, ← nfY₂]
  rw [nfAffine, nfTime, nfNormalParams, nfX₀, nfM₀, nfM₁]
  exact pushforward_three_step_eq_normalField X (nfY₁ retract ψ X) (nfY₂ retract ψ X)
    (nfY₃ retract ψ X) (nfLam retract ψ X) hY₁_atX hY₂_eq_step hY₃_eq_step hp02_X hp11_X hq02_ne0

private lemma nearby_good_ball (b₀ c₀ : ℝ) :
    ∃ r > 0, ∃ (u : Set QuadField) (ψ : QuadField → ℝ),
      ContinuousOn ψ u ∧
      ψ (baseCubic b₀ c₀).hamField = 0 ∧
      Metric.closedBall (baseCubic b₀ c₀).hamField r ⊆ u ∧
      (∀ X ∈ Metric.closedBall (baseCubic b₀ c₀).hamField r, shearXPoly (X, ψ X) = 0) ∧
      (∀ X ∈ Metric.closedBall (baseCubic b₀ c₀).hamField r, 1 < (rawY₁ ψ X).p11) ∧
      (∀ X ∈ Metric.closedBall (baseCubic b₀ c₀).hamField r, (rawY₃ ψ X).q02 < -1 / 2) := by
  obtain ⟨X₀, hX₀_def⟩ : ∃ X₀ : QuadField, X₀ = (baseCubic b₀ c₀).hamField := ⟨_, rfl⟩
  have hX₀_base : X₀ = normalField ⟨2, 1, b₀, c₀, 0, 0, 0⟩ := by
    rw [hX₀_def, normalField_base]
  have hX₀_p11 : X₀.p11 = 2 := by rw [hX₀_base]; rfl
  have hX₀_q02 : X₀.q02 = -1 := by rw [hX₀_base]; rfl
  obtain ⟨u, hu_nhds, ψ, hu_contOn, hψ_contAt, hψ0, hψ_ev⟩ := nearby_implicit_shear b₀ c₀
  rw [← hX₀_def] at hu_nhds hψ_contAt hψ0 hψ_ev
  have hY₁_contAt : ContinuousAt (rawY₁ ψ) X₀ :=
    continuousAt_pushforward_shearX_comp continuousAt_id hψ_contAt
  have hY₁_at0 : rawY₁ ψ X₀ = X₀ := by
    rw [rawY₁, hψ0]
    exact QuadField.ext_of_eval_eq fun p => by simp [QuadField.pushforward_eval]
  have hY₂_at0 : rawY₂ ψ X₀ = X₀ := by
    rw [rawY₂, nfStep2, hY₁_at0]
    have hp01 : X₀.p01 = 0 := by rw [hX₀_base]; rfl
    rw [hp01, zero_div]
    exact QuadField.ext_of_eval_eq fun p => by simp [QuadField.pushforward_eval]
  have hY₃_at0 : rawY₃ ψ X₀ = X₀ := by
    rw [rawY₃, nfStep3, hY₂_at0]
    have hp10 : X₀.p10 = 0 := by rw [hX₀_base]; rfl
    have hp20 : X₀.p20 = 0 := by rw [hX₀_base]; rfl
    rw [hp10, hp20, zero_div]
    exact QuadField.ext_of_eval_eq fun p => by simp [QuadField.pushforward_eval]
  have hY₁_p11_contAt : ContinuousAt (fun X => (rawY₁ ψ X).p11) X₀ :=
    continuousAt_p11_comp hY₁_contAt
  have hY₁_p11_nhds : ∀ᶠ X in 𝓝 X₀, 1 < (rawY₁ ψ X).p11 := by
    have hlt : 1 < (rawY₁ ψ X₀).p11 := by rw [hY₁_at0, hX₀_p11]; norm_num
    exact hY₁_p11_contAt.eventually (Ioi_mem_nhds hlt)
  have hY₂_contAt : ContinuousAt (rawY₂ ψ) X₀ := by
    have hp01_cont : ContinuousAt (fun X => (rawY₁ ψ X).p01) X₀ :=
      continuousAt_p01_comp hY₁_contAt
    have hx₀_cont : ContinuousAt (fun X => (rawY₁ ψ X).p01 / (rawY₁ ψ X).p11) X₀ :=
      hp01_cont.div hY₁_p11_contAt (by rw [hY₁_at0, hX₀_p11]; norm_num)
    exact continuousAt_pushforward_transX_comp hY₁_contAt hx₀_cont
  have hY₃_contAt : ContinuousAt (rawY₃ ψ) X₀ := by
    have hp10_cont : ContinuousAt (fun X => (rawY₂ ψ X).p10) X₀ :=
      continuousAt_p10_comp hY₂_contAt
    have hp20_cont : ContinuousAt (fun X => (rawY₂ ψ X).p20) X₀ :=
      continuousAt_p20_comp hY₂_contAt
    have hp11_cont : ContinuousAt (fun X => (rawY₂ ψ X).p11) X₀ :=
      continuousAt_p11_comp hY₂_contAt
    have hm₀_cont : ContinuousAt (fun X => (rawY₂ ψ X).p10 / (rawY₂ ψ X).p11) X₀ :=
      hp10_cont.div hp11_cont (by rw [hY₂_at0, hX₀_p11]; norm_num)
    have hm₁_cont : ContinuousAt (fun X => (rawY₂ ψ X).p20 / (rawY₂ ψ X).p11) X₀ :=
      hp20_cont.div hp11_cont (by rw [hY₂_at0, hX₀_p11]; norm_num)
    exact continuousAt_pushforward_shearYQuad_comp hY₂_contAt hm₀_cont hm₁_cont
  have hY₃_q02_nhds : ∀ᶠ X in 𝓝 X₀, (rawY₃ ψ X).q02 < -1 / 2 := by
    have hq02_cont : ContinuousAt (fun X => (rawY₃ ψ X).q02) X₀ :=
      continuousAt_q02_comp hY₃_contAt
    have hlt : (rawY₃ ψ X₀).q02 < -1 / 2 := by rw [hY₃_at0, hX₀_q02]; norm_num
    exact hq02_cont.eventually (Iio_mem_nhds hlt)
  have hgood_nhds : (u ∩ {X | shearXPoly (X, ψ X) = 0} ∩
      {X | 1 < (rawY₁ ψ X).p11} ∩ {X | (rawY₃ ψ X).q02 < -1 / 2}) ∈ 𝓝 X₀ :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hu_nhds hψ_ev) hY₁_p11_nhds) hY₃_q02_nhds
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.mem_nhds_iff.1 hgood_nhds
  have hr_pos : 0 < R₀ / 2 := half_pos hR₀_pos
  have hcb_sub : Metric.closedBall X₀ (R₀ / 2) ⊆ u ∩ {X | shearXPoly (X, ψ X) = 0} ∩
      {X | 1 < (rawY₁ ψ X).p11} ∩ {X | (rawY₃ ψ X).q02 < -1 / 2} :=
    (Metric.closedBall_subset_ball (half_lt_self hR₀_pos)).trans hR₀_sub
  rw [hX₀_def] at hψ0 hcb_sub
  exact ⟨R₀ / 2, hr_pos, u, ψ, hu_contOn, hψ0,
    fun X hX => (hcb_sub hX).1.1.1,
    fun X hX => (hcb_sub hX).1.1.2,
    fun X hX => (hcb_sub hX).1.2,
    fun X hX => (hcb_sub hX).2⟩

theorem nearby_normal_form (b₀ c₀ : ℝ) :
    ∃ U ∈ 𝓝 (baseCubic b₀ c₀).hamField,
      ∃ (A : QuadField → AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ))
        (c_time : QuadField → ℝ)
        (P : QuadField → NormalParams),
        Continuous P ∧
        Continuous c_time ∧
        Continuous (fun q : QuadField × (ℝ × ℝ) => A q.1 q.2) ∧
        Continuous (fun q : QuadField × (ℝ × ℝ) => (A q.1).symm q.2) ∧
        P (baseCubic b₀ c₀).hamField = ⟨2, 1, b₀, c₀, 0, 0, 0⟩ ∧
        A (baseCubic b₀ c₀).hamField = AffineEquiv.refl ℝ (ℝ × ℝ) ∧
        c_time (baseCubic b₀ c₀).hamField = 1 ∧
        ∀ X ∈ U, 0 < c_time X ∧ X.pushforward (A X) (c_time X) = normalField (P X) := by
  obtain ⟨r, hr_pos, u, ψ, hu_contOn, hψ0, hsub_u, hsub_p02, hsub_p11, hsub_q02⟩ :=
    nearby_good_ball b₀ c₀
  obtain ⟨X₀, hX₀_def⟩ : ∃ X₀ : QuadField, X₀ = (baseCubic b₀ c₀).hamField := ⟨_, rfl⟩
  have hX₀_base : X₀ = normalField ⟨2, 1, b₀, c₀, 0, 0, 0⟩ := by rw [hX₀_def, normalField_base]
  rw [← hX₀_def] at hψ0 hsub_u hsub_p02 hsub_p11 hsub_q02
  obtain ⟨retract, hret_cont, hret_mem, hret_ball⟩ := exists_nearbyRetract X₀ hr_pos
  have hcont := nf_continuous X₀ hret_cont hret_mem hu_contOn hsub_u hsub_p02 hsub_p11 hsub_q02
  have h0 := nf_at_zero X₀ (hret_ball X₀ (Metric.mem_ball_self hr_pos)) ψ hX₀_base hψ0
  have hball := nf_on_ball X₀ hret_mem hret_ball ψ hsub_p02 hsub_p11 hsub_q02
  have hU_nhds : Metric.ball X₀ r ∈ 𝓝 (baseCubic b₀ c₀).hamField := by
    rw [← hX₀_def]; exact Metric.ball_mem_nhds X₀ hr_pos
  rw [hX₀_def] at h0
  exact ⟨Metric.ball X₀ r, hU_nhds,
    nfAffine retract ψ, nfTime retract ψ, nfNormalParams retract ψ,
    hcont.1, hcont.2.1, hcont.2.2.1, hcont.2.2.2,
    h0.1, h0.2.1, h0.2.2, hball⟩

end TwoSaddlePairs
