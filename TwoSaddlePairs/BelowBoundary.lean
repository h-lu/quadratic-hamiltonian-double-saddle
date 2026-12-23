module

public import TwoSaddlePairs.Lienard
public import TwoSaddlePairs.Curvature

@[expose] public section

/-!
# Below-Boundary Melnikov and Return-Map Analysis (`sec:mom`)

This module implements Section 3 of *Pairs of limit cycles near quadratic Hamiltonian
two-saddle loops* (part A: Sections 1-3):

1. Scaling from `wellV0`/`wellPlim`/`wellZlim` to `Curvature.U0` (`-1/3 < lam ≤ 2/3`),
   analyticity and curvature (`well_prop_curvature`), and boundary limits (`eq:explicit`);
2. Root multiplicity, boundary sign, and secant construction for `mRatio`;
3. Hadamard division (`hadamard_div_param`, `hadamard_double_div`) at `C^∞` (`(⊤ : ℕ∞)`).
-/

namespace TwoSaddlePairs

open Set Filter Topology MeasureTheory

/-! ## Section 1: Well Scaling and Boundary Limits -/

section WellScaling

/-- Energy scaling factor `c_p > 0` mapping `wellV0 (p * x) - wellV0 p` to `c_p * U0 lam x`. -/
noncomputable def wellCp (b₀ c₀ s c : ℝ) : ℝ :=
  if s = -1 ∧ c₀ = 0 ∧ c < 0 then 4
  else
    let p := wellPlim b₀ c₀ s c
    p * (1 - c₀ * p ^ 2) / 2

/-- Shape parameter `lam ∈ (-1/3, 2/3]` for `Curvature.U0`. -/
noncomputable def wellLam (b₀ c₀ s c : ℝ) : ℝ :=
  if s = -1 ∧ c₀ = 0 ∧ c < 0 then 2 / 3
  else
    let p := wellPlim b₀ c₀ s c
    ((-2 : ℝ) * c₀ * p ^ 2) / (3 * (1 - c₀ * p ^ 2))

/-- Limiting center energy `h_ctr = V₀(p_lim) < 0`. -/
noncomputable def wellHctr (b₀ c₀ s c : ℝ) : ℝ :=
  wellV0 b₀ c₀ s c (wellPlim b₀ c₀ s c)

/-- Scaled first moment ratio `ξ(h)` analytic on `[h_ctr, 0)`. -/
noncomputable def wellXi (b₀ c₀ s c h : ℝ) : ℝ :=
  wellPlim b₀ c₀ s c *
    ξ_norm (wellLam b₀ c₀ s c) ((h - wellHctr b₀ c₀ s c) / wellCp b₀ c₀ s c)

/-- Scaled reciprocal moment ratio `η(h)` analytic on `[h_ctr, 0)`. -/
noncomputable def wellEta (b₀ c₀ s c h : ℝ) : ℝ :=
  (1 / wellPlim b₀ c₀ s c) *
    η_norm (wellLam b₀ c₀ s c) ((h - wellHctr b₀ c₀ s c) / wellCp b₀ c₀ s c)

private lemma not_dist_of_valid_well {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hnot : ¬ (s = -1 ∧ c₀ = 0 ∧ c < 0)) :
    ValidBaseParams (s * b₀) c₀ := by
  have hnot_pos : ¬ (s = -1 ∧ 0 < c₀) := fun h => havail ⟨h.1, Or.inl h.2⟩
  have hnot0 : ¬ (s = -1 ∧ c₀ = 0) := by
    rintro ⟨rfl, rfl⟩
    rcases lt_or_ge c 0 with hlt | hge
    · exact hnot ⟨rfl, rfl, hlt⟩
    · exact havail ⟨rfl, Or.inr ⟨rfl, hge⟩⟩
  exact validBaseParams_mul_side hval hs hnot_pos hnot0

private lemma fin_center_t_lt_third {B c₀ : ℝ} (hval : ValidBaseParams B c₀) :
    let p := baseCenterX B c₀
    c₀ * p ^ 2 < 1 / 3 := by
  intro p
  have hp_pos : 0 < p := baseCenterX_pos hval
  have heq : 1 + B * p + c₀ * p ^ 2 = 0 := baseCenterX_eq hval
  rcases lt_trichotomy c₀ 0 with hc_neg | rfl | hc_pos
  · nlinarith [sq_pos_of_pos hp_pos]
  · norm_num
  · obtain hc_pos' | ⟨hc0, _⟩ | ⟨_, hb_neg, hdisc⟩ := hval
    · linarith
    · linarith
    · have hD : 0 < B ^ 2 - 4 * c₀ := by nlinarith [hc_pos, hdisc]
      have hderiv_neg : B + 2 * c₀ * p < 0 := by
        have hsq : B + 2 * c₀ * p = -Real.sqrt (B ^ 2 - 4 * c₀) := by
          dsimp [p, baseCenterX]
          rw [if_neg hc_pos.ne']
          field_simp [hc_pos.ne']
          ring
        linarith [Real.sqrt_pos.mpr hD]
      have ht_lt_one : c₀ * p ^ 2 < 1 := by nlinarith [mul_neg_of_pos_of_neg hp_pos hderiv_neg]
      have hpoly : (3 * (c₀ * p ^ 2) - 1) * (c₀ * p ^ 2 - 3) = (3 * B ^ 2 - 16 * c₀) * p ^ 2 := by
        have hBp : B * p = -(1 + c₀ * p ^ 2) := by linarith
        calc (3 * (c₀ * p ^ 2) - 1) * (c₀ * p ^ 2 - 3)
            = 3 * (-(1 + c₀ * p ^ 2)) ^ 2 - 16 * c₀ * p ^ 2 := by ring
          _ = 3 * (B * p) ^ 2 - 16 * c₀ * p ^ 2 := by rw [hBp]
          _ = (3 * B ^ 2 - 16 * c₀) * p ^ 2 := by ring
      have hpos_rhs : 0 < (3 * B ^ 2 - 16 * c₀) * p ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_pos hp_pos)
      have hfac_neg : c₀ * p ^ 2 - 3 < 0 := by linarith
      nlinarith

private lemma fin_wellModel_scaling {B c₀ : ℝ} (hval : ValidBaseParams B c₀) :
    let V : ℝ → ℝ := fun q => -q * baseF B c₀ q
    let p : ℝ := baseCenterX B c₀
    let c_p : ℝ := p * (1 - c₀ * p ^ 2) / 2
    let lam : ℝ := -2 * c₀ * p ^ 2 / (3 * (1 - c₀ * p ^ 2))
    0 < p ∧ 0 < c_p ∧ -1 / 3 < lam ∧ lam < 2 / 3 ∧
      (∀ x, V (p * x) - V p = c_p * U0 lam x) ∧ V p + c_p * h_bnd lam = 0 := by
  intro V p c_p lam
  have hp_pos : 0 < p := baseCenterX_pos hval
  have ht_lt : c₀ * p ^ 2 < 1 / 3 := fin_center_t_lt_third hval
  have h1t_pos : 0 < 1 - c₀ * p ^ 2 := by linarith
  have hc_pos : 0 < c_p := by dsimp [c_p]; positivity
  have hlam1 : -1 / 3 < lam := by
    dsimp [lam]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hlam2 : lam < 2 / 3 := by
    dsimp [lam]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have heq : 1 + B * p + c₀ * p ^ 2 = 0 := baseCenterX_eq hval
  have hB_eq : B = -(1 + c₀ * p ^ 2) / p := by
    have hBp : B * p = -(1 + c₀ * p ^ 2) := by linarith
    exact eq_div_of_mul_eq hp_pos.ne' hBp
  have hV : ∀ x, V (p * x) - V p = c_p * U0 lam x := by
    intro x
    have hden : 1 - c₀ * p ^ 2 ≠ 0 := h1t_pos.ne'
    have hcancel : (1 - c₀ * p ^ 2) * (-2 * c₀ * p ^ 2 / (3 * (1 - c₀ * p ^ 2))) =
        -(2 / 3) * c₀ * p ^ 2 := by
      field_simp [hden]
    have hcU : c_p * U0 lam x =
        (p / 2) * (x - 1) ^ 2 * ((1 - c₀ * p ^ 2) - (2 / 3) * c₀ * p ^ 2 * (x - 1)) := by
      calc c_p * U0 lam x
          = (p / 2) * (x - 1) ^ 2 * ((1 - c₀ * p ^ 2) +
              ((1 - c₀ * p ^ 2) * lam) * (x - 1)) := by
            dsimp [c_p, U0]; ring
        _ = (p / 2) * (x - 1) ^ 2 * ((1 - c₀ * p ^ 2) - (2 / 3) * c₀ * p ^ 2 * (x - 1)) := by
            dsimp only [lam]; rw [hcancel]; ring
    rw [hcU]
    dsimp [V, baseF]
    rw [hB_eq]
    field_simp [hp_pos.ne']
    ring
  have h_bnd_eq : h_bnd lam = 1 - lam := h_bnd_eq_one_sub hlam1.le hlam2.le
  have h0 : V p + c_p * h_bnd lam = 0 := by
    rw [h_bnd_eq]
    have hden : 1 - c₀ * p ^ 2 ≠ 0 := h1t_pos.ne'
    have h3den : 3 * (1 - c₀ * p ^ 2) ≠ 0 := by positivity
    have hc1 : c_p * (1 - lam) = p * (3 - c₀ * p ^ 2) / 6 := by
      have h1lam : 1 - lam = (3 - c₀ * p ^ 2) / (3 * (1 - c₀ * p ^ 2)) := by
        dsimp [lam]; field_simp [hden]
        ring
      have hcancel2 : (1 - c₀ * p ^ 2) * ((3 - c₀ * p ^ 2) / (3 * (1 - c₀ * p ^ 2))) =
          (3 - c₀ * p ^ 2) / 3 := by
        field_simp [hden]
      dsimp [c_p]
      rw [h1lam]
      calc (p * (1 - c₀ * p ^ 2) / 2) * ((3 - c₀ * p ^ 2) / (3 * (1 - c₀ * p ^ 2)))
          = (p / 2) * ((1 - c₀ * p ^ 2) * ((3 - c₀ * p ^ 2) / (3 * (1 - c₀ * p ^ 2)))) := by ring
        _ = (p / 2) * ((3 - c₀ * p ^ 2) / 3) := by rw [hcancel2]
        _ = p * (3 - c₀ * p ^ 2) / 6 := by ring
    rw [hc1]
    dsimp [V, baseF]
    rw [hB_eq]
    field_simp [hp_pos.ne']
    ring
  exact ⟨hp_pos, hc_pos, hlam1, hlam2, hV, h0⟩

/-- Complete scaling bridge from `wellV0`/`wellPlim` to `Curvature.U0` in both finite and
distant wells. -/
theorem wellModel_scaling {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    0 < wellPlim b₀ c₀ s c ∧
    0 < wellCp b₀ c₀ s c ∧
    -1 / 3 < wellLam b₀ c₀ s c ∧
    wellLam b₀ c₀ s c ≤ 2 / 3 ∧
    (¬ (s = -1 ∧ c₀ = 0 ∧ c < 0) → wellLam b₀ c₀ s c < 2 / 3) ∧
    (∀ x, wellV0 b₀ c₀ s c (wellPlim b₀ c₀ s c * x) - wellHctr b₀ c₀ s c =
      wellCp b₀ c₀ s c * U0 (wellLam b₀ c₀ s c) x) ∧
    wellHctr b₀ c₀ s c + wellCp b₀ c₀ s c * h_bnd (wellLam b₀ c₀ s c) = 0 := by
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · have hp_eq : wellPlim b₀ c₀ s c = 2 := if_pos hdist
    have hc_eq : wellCp b₀ c₀ s c = 4 := if_pos hdist
    have hlam_eq : wellLam b₀ c₀ s c = 2 / 3 := if_pos hdist
    have hV_eq : wellV0 b₀ c₀ s c = fun q => -q ^ 2 + q ^ 3 / 3 := funext fun q => if_pos hdist
    have hctr_eq : wellHctr b₀ c₀ s c = -4 / 3 := by
      dsimp [wellHctr]; rw [hV_eq, hp_eq]; norm_num
    have hb_eq : h_bnd (2 / 3) = 1 / 3 := by
      rw [h_bnd_eq_one_sub (by norm_num) (by norm_num)]; norm_num
    refine ⟨by linarith, by linarith, by linarith, by linarith,
      fun h => absurd hdist h, fun x => ?_, ?_⟩
    · rw [hp_eq, hc_eq, hlam_eq, hV_eq, hctr_eq]; dsimp only [U0]; ring
    · rw [hctr_eq, hc_eq, hlam_eq, hb_eq]; norm_num
  · have hval_B := not_dist_of_valid_well hval hs havail hdist
    obtain ⟨hp, hc, h1, h2, hU, h0⟩ := fin_wellModel_scaling hval_B
    have hp_eq : wellPlim b₀ c₀ s c = baseCenterX (s * b₀) c₀ := if_neg hdist
    have hc_eq : wellCp b₀ c₀ s c = baseCenterX (s * b₀) c₀ *
        (1 - c₀ * (baseCenterX (s * b₀) c₀) ^ 2) / 2 := by
      unfold wellCp; rw [if_neg hdist, hp_eq]
    have hlam_eq : wellLam b₀ c₀ s c = ((-2 : ℝ) * c₀ * (baseCenterX (s * b₀) c₀) ^ 2) /
        (3 * (1 - c₀ * (baseCenterX (s * b₀) c₀) ^ 2)) := by
      unfold wellLam; rw [if_neg hdist, hp_eq]
    have hV_eq : wellV0 b₀ c₀ s c = fun q => -q * baseF (s * b₀) c₀ q :=
      funext fun q => if_neg hdist
    have hctr_eq : wellHctr b₀ c₀ s c = -baseCenterX (s * b₀) c₀ * baseF (s * b₀) c₀
        (baseCenterX (s * b₀) c₀) := by
      dsimp [wellHctr]; rw [hV_eq, hp_eq]
    rw [← hp_eq] at hp
    rw [← hc_eq] at hc hU h0
    rw [← hlam_eq] at h1 h2 hU h0
    refine ⟨hp, hc, h1, h2.le, fun _ => h2, fun x => ?_, ?_⟩
    · simpa [wellHctr, hV_eq, hp_eq] using hU x
    · simpa [wellHctr, hV_eq, hp_eq] using h0

lemma wellHctr_neg {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    wellHctr b₀ c₀ s c < 0 :=
  (well_limit_props hval hs havail).2.2.1

lemma wellXi_eq_ratio {b₀ c₀ s c h : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hh : h ∈ Ico (wellHctr b₀ c₀ s c) 0) :
    wellXi b₀ c₀ s c h = ξ_ratio (wellV0 b₀ c₀ s c) (wellPlim b₀ c₀ s c) h := by
  obtain ⟨hp, hc, _, _, _, hU, h0⟩ := wellModel_scaling hval hs havail
  have hh' : h ∈ Ico (wellHctr b₀ c₀ s c)
      (wellHctr b₀ c₀ s c + wellCp b₀ c₀ s c * h_bnd (wellLam b₀ c₀ s c)) := by
    rwa [h0]
  exact (ξ_ratio_scaling hp hc hU hh').symm

lemma wellEta_eq_ratio {b₀ c₀ s c h : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hh : h ∈ Ico (wellHctr b₀ c₀ s c) 0) :
    wellEta b₀ c₀ s c h = η_ratio (wellV0 b₀ c₀ s c) (wellPlim b₀ c₀ s c) h := by
  obtain ⟨hp, hc, _, _, _, hU, h0⟩ := wellModel_scaling hval hs havail
  have hh' : h ∈ Ico (wellHctr b₀ c₀ s c)
      (wellHctr b₀ c₀ s c + wellCp b₀ c₀ s c * h_bnd (wellLam b₀ c₀ s c)) := by
    rwa [h0]
  exact (η_ratio_scaling hp hc hU hh').symm

private lemma analyticAt_scale {f : ℝ → ℝ} {a b c h : ℝ} (hb : b ≠ 0)
    (hf : AnalyticAt ℝ f ((h - a) / b)) :
    AnalyticAt ℝ (fun t => c * f ((t - a) / b)) h := by
  have hlin : AnalyticAt ℝ (fun t : ℝ => (t - a) / b) h :=
    ((analyticAt_id.sub analyticAt_const).div analyticAt_const hb)
  exact analyticAt_const.mul (hf.comp_of_eq hlin rfl)

private lemma hasDerivAt_scale {f : ℝ → ℝ} {a b c h : ℝ} (hb : b ≠ 0)
    (hf : AnalyticAt ℝ f ((h - a) / b)) :
    deriv (fun t => c * f ((t - a) / b)) h = (c / b) * deriv f ((h - a) / b) := by
  have hlin : HasDerivAt (fun t : ℝ => (t - a) / b) (1 / b) h := by
    simpa [one_div] using ((hasDerivAt_id h).sub_const a).div_const b
  have hd := (hf.differentiableAt.hasDerivAt.comp h hlin).const_mul c
  simpa [mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hd.deriv

private lemma iteratedDeriv2_scale {f : ℝ → ℝ} {a b c h : ℝ} (hb : b ≠ 0)
    (hf : AnalyticAt ℝ f ((h - a) / b)) :
    iteratedDeriv 2 (fun t => c * f ((t - a) / b)) h =
      (c / b ^ 2) * iteratedDeriv 2 f ((h - a) / b) := by
  have hlin : AnalyticAt ℝ (fun t : ℝ => (t - a) / b) h :=
    ((analyticAt_id.sub analyticAt_const).div analyticAt_const hb)
  have hev : (fun t => deriv (fun s => c * f ((s - a) / b)) t) =ᶠ[𝓝 h]
      fun t => (c / b) * deriv f ((t - a) / b) := by
    have hnhds : ∀ᶠ y in 𝓝 ((h - a) / b), AnalyticAt ℝ f y := hf.eventually_analyticAt
    filter_upwards [hlin.continuousAt.eventually hnhds] with t ht
    exact hasDerivAt_scale hb ht
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  have hd1 := hasDerivAt_scale (f := deriv f) (c := c / b) hb hf.deriv
  rw [show deriv (deriv f) ((h - a) / b) = iteratedDeriv 2 f ((h - a) / b) by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]] at hd1
  rw [hd1]; ring

/-- Scaled version of `prop_curvature` on all of `Ico (wellHctr b₀ c₀ s c) 0` (including the
center energy `wellHctr`). -/
theorem well_prop_curvature {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    {h : ℝ} (hh : h ∈ Ico (wellHctr b₀ c₀ s c) 0) :
    AnalyticAt ℝ (wellXi b₀ c₀ s c) h ∧
    AnalyticAt ℝ (wellEta b₀ c₀ s c) h ∧
    0 < wellXi b₀ c₀ s c h ∧
    0 < wellEta b₀ c₀ s c h ∧
    deriv (wellXi b₀ c₀ s c) h < 0 ∧
    0 < deriv (wellEta b₀ c₀ s c) h ∧
    deriv (wellXi b₀ c₀ s c) h * iteratedDeriv 2 (wellEta b₀ c₀ s c) h -
      deriv (wellEta b₀ c₀ s c) h * iteratedDeriv 2 (wellXi b₀ c₀ s c) h < 0 := by
  obtain ⟨hp, hc, h1, _, _, _, h0⟩ := wellModel_scaling hval hs havail
  set p := wellPlim b₀ c₀ s c
  set c_p := wellCp b₀ c₀ s c
  set lam := wellLam b₀ c₀ s c
  set h_ctr := wellHctr b₀ c₀ s c
  set u := (h - h_ctr) / c_p
  have hu : u ∈ Ico 0 (h_bnd lam) := by
    refine ⟨div_nonneg (sub_nonneg.mpr hh.1) hc.le, (div_lt_iff₀ hc).mpr ?_⟩
    linarith [hh.2, h0]
  have ha_ξ : AnalyticAt ℝ (ξ_norm lam) u := analyticAt_ξ_norm hu
  have ha_η : AnalyticAt ℝ (η_norm lam) u := analyticAt_η_norm hu
  have hprop := prop_curvature h1.ne'
  have hdet_u := hprop.2.2.1 u hu
  obtain ⟨hdξ_u, hdη_u, hξ_pos_u⟩ := hprop.2.2.2.1 u hu h1
  have hη_pos_u : 0 < η_norm lam u := by
    rcases eq_or_lt_of_le hu.1 with hu0 | hu_pos
    · rw [← hu0, η_norm_zero]; norm_num
    · rw [η_norm_eq_div ⟨hu_pos, hu.2⟩]
      exact div_pos (J_norm_pos (-1) ⟨hu_pos, hu.2⟩) (J_norm_pos 0 ⟨hu_pos, hu.2⟩)
  refine ⟨analyticAt_scale hc.ne' ha_ξ, analyticAt_scale hc.ne' ha_η,
    mul_pos hp hξ_pos_u, mul_pos (one_div_pos.mpr hp) hη_pos_u, ?_, ?_, ?_⟩
  · change deriv (fun t => p * ξ_norm lam ((t - h_ctr) / c_p)) h < 0
    rw [hasDerivAt_scale hc.ne' ha_ξ]
    exact mul_neg_of_pos_of_neg (div_pos hp hc) hdξ_u
  · change 0 < deriv (fun t => (1 / p) * η_norm lam ((t - h_ctr) / c_p)) h
    rw [hasDerivAt_scale hc.ne' ha_η]
    exact mul_pos (div_pos (one_div_pos.mpr hp) hc) hdη_u
  · change deriv (fun t => p * ξ_norm lam ((t - h_ctr) / c_p)) h *
        iteratedDeriv 2 (fun t => (1 / p) * η_norm lam ((t - h_ctr) / c_p)) h -
        deriv (fun t => (1 / p) * η_norm lam ((t - h_ctr) / c_p)) h *
        iteratedDeriv 2 (fun t => p * ξ_norm lam ((t - h_ctr) / c_p)) h < 0
    rw [hasDerivAt_scale hc.ne' ha_ξ, hasDerivAt_scale hc.ne' ha_η,
      iteratedDeriv2_scale hc.ne' ha_ξ, iteratedDeriv2_scale hc.ne' ha_η]
    have hfac : (p / c_p) * deriv (ξ_norm lam) u * ((1 / p / c_p ^ 2) * iteratedDeriv 2 (η_norm lam) u) -
        (1 / p / c_p) * deriv (η_norm lam) u * ((p / c_p ^ 2) * iteratedDeriv 2 (ξ_norm lam) u) =
        (1 / c_p ^ 3) * (deriv (ξ_norm lam) u * iteratedDeriv 2 (η_norm lam) u -
          deriv (η_norm lam) u * iteratedDeriv 2 (ξ_norm lam) u) := by
      field_simp [hp.ne', hc.ne']
    rw [hfac]
    exact mul_neg_of_pos_of_neg (by positivity) hdet_u

lemma wellXi_strictAntiOn {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    StrictAntiOn (wellXi b₀ c₀ s c) (Ico (wellHctr b₀ c₀ s c) 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _)
    (fun h hh => (well_prop_curvature hval hs havail hh).1.continuousAt.continuousWithinAt) ?_
  intro h hh
  rw [interior_Ico] at hh
  exact (well_prop_curvature hval hs havail ⟨hh.1.le, hh.2⟩).2.2.2.2.1

lemma wellEta_strictMonoOn {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    StrictMonoOn (wellEta b₀ c₀ s c) (Ico (wellHctr b₀ c₀ s c) 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (fun h hh => (well_prop_curvature hval hs havail hh).2.1.continuousAt.continuousWithinAt) ?_
  intro h hh
  rw [interior_Ico] at hh
  exact (well_prop_curvature hval hs havail ⟨hh.1.le, hh.2⟩).2.2.2.2.2.1

lemma wellEta_tendsto_fin {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hnot : ¬ (s = -1 ∧ c₀ = 0 ∧ c < 0)) :
    Tendsto (wellEta b₀ c₀ s c) (𝓝[<] 0) atTop := by
  obtain ⟨hp, hc, h1, _, h2lt, hU, h0⟩ := wellModel_scaling hval hs havail
  have h2 := h2lt hnot
  have hb : h_bnd (wellLam b₀ c₀ s c) = 1 - wellLam b₀ c₀ s c :=
    h_bnd_eq_one_sub h1.le h2.le
  have hzero : wellHctr b₀ c₀ s c + wellCp b₀ c₀ s c * (1 - wellLam b₀ c₀ s c) = 0 := by
    simpa [hb] using h0
  have htend := η_ratio_tendsto_atTop hp hc hU h1 h2
  rw [show wellV0 b₀ c₀ s c (wellPlim b₀ c₀ s c) = wellHctr b₀ c₀ s c from rfl, hzero] at htend
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (wellHctr_neg hval hs havail)] with h hh
  exact (wellEta_eq_ratio hval hs havail ⟨hh.1.le, hh.2⟩).symm

/-- Boundary moment integral `J_i(0⁻) = ∫_0^ζ q^{i - 1/2} √(-V₀(q)) dq` for `i ≥ 0`. -/
noncomputable def wellJ_bnd (b₀ c₀ s c : ℝ) (i : ℤ) : ℝ :=
  ∫ q in (0 : ℝ)..(wellZlim b₀ c₀ s c), q ^ ((i : ℝ) - 1 / 2) * Real.sqrt (-wellV0 b₀ c₀ s c q)

/-- Limiting boundary ratio `ξ_bnd = J_1(0⁻) / J_0(0⁻)`. -/
noncomputable def wellXiBnd (b₀ c₀ s c : ℝ) : ℝ :=
  wellJ_bnd b₀ c₀ s c 1 / wellJ_bnd b₀ c₀ s c 0

private lemma wellV0_neg_on_Ioo {b₀ c₀ s c q : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hq : q ∈ Ioo 0 (wellZlim b₀ c₀ s c)) :
    wellV0 b₀ c₀ s c q < 0 := by
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · have hV : wellV0 b₀ c₀ s c q = -q ^ 2 + q ^ 3 / 3 := if_pos hdist
    have hZ : wellZlim b₀ c₀ s c = 3 := if_pos hdist
    rw [hZ] at hq
    rw [hV]
    nlinarith [hq.1, hq.2, sq_pos_of_pos hq.1]
  · have hval_B := not_dist_of_valid_well hval hs havail hdist
    have hV : wellV0 b₀ c₀ s c q = -q * baseF (s * b₀) c₀ q := if_neg hdist
    have hZ : wellZlim b₀ c₀ s c = baseFirstRoot (s * b₀) c₀ := if_neg hdist
    rw [hZ] at hq
    have hF := baseF_pos_of_mem_Ico hval_B ⟨hq.1.le, hq.2⟩
    rw [hV]
    nlinarith [hq.1, hF]

private lemma well_bnd_integrand_eq_cont {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c) (i : ℤ) (hi : 0 ≤ i) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 (wellZlim b₀ c₀ s c)) ∧
      (∀ q ∈ Ioc 0 (wellZlim b₀ c₀ s c),
        q ^ ((i : ℝ) - 1 / 2) * Real.sqrt (-wellV0 b₀ c₀ s c q) = g q) := by
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · refine ⟨fun q => q ^ ((i : ℝ) + 1 / 2) * Real.sqrt (1 - q / 3), ?_, ?_⟩
    · refine ContinuousOn.mul ?_ ((continuous_const.sub (continuous_id.div_const 3)).sqrt).continuousOn
      exact continuousOn_id.rpow_const fun q _ => Or.inr (by positivity)
    · intro q hq
      have hV : -wellV0 b₀ c₀ s c q = q ^ 2 * (1 - q / 3) := by
        rw [wellV0, if_pos hdist]; ring
      rw [hV, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.1.le]
      have hpow : q ^ ((i : ℝ) - 1 / 2) * q = q ^ ((i : ℝ) + 1 / 2) := by
        nth_rw 2 [← Real.rpow_one q]
        rw [← Real.rpow_add hq.1]
        ring_nf
      rw [← mul_assoc, hpow]
  · refine ⟨fun q => q ^ (i : ℝ) * Real.sqrt (baseF (s * b₀) c₀ q), ?_, ?_⟩
    · refine ContinuousOn.mul ?_ (continuous_baseF (s * b₀) c₀).sqrt.continuousOn
      exact continuousOn_id.rpow_const fun q _ => Or.inr (by positivity)
    · intro q hq
      have hV : -wellV0 b₀ c₀ s c q = q * baseF (s * b₀) c₀ q := by
        rw [wellV0, if_neg hdist]; ring
      rw [hV, Real.sqrt_mul hq.1.le, show Real.sqrt q = q ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow q]
      have hpow : q ^ ((i : ℝ) - 1 / 2) * q ^ (1 / 2 : ℝ) = q ^ (i : ℝ) := by
        rw [← Real.rpow_add hq.1]; ring_nf
      rw [← mul_assoc, hpow]

private lemma wellJ_bnd_pos {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c) {i : ℤ} (hi : 0 ≤ i) :
    0 < wellJ_bnd b₀ c₀ s c i := by
  have hZ_pos : 0 < wellZlim b₀ c₀ s c :=
    (well_limit_props hval hs havail).1.trans (well_limit_props hval hs havail).2.1
  obtain ⟨g, hg_cont, hg_eq⟩ := well_bnd_integrand_eq_cont hval hs havail i hi
  have hg_pos : 0 < ∫ q in (0 : ℝ)..(wellZlim b₀ c₀ s c), g q := by
    refine intervalIntegral.integral_pos hZ_pos hg_cont ?_ ?_
    · intro q hq
      rw [← hg_eq q hq]
      exact mul_nonneg (Real.rpow_nonneg hq.1.le _) (Real.sqrt_nonneg _)
    · refine ⟨wellZlim b₀ c₀ s c / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have hq : wellZlim b₀ c₀ s c / 2 ∈ Ioo 0 (wellZlim b₀ c₀ s c) :=
        ⟨half_pos hZ_pos, half_lt_self hZ_pos⟩
      rw [← hg_eq _ ⟨hq.1, hq.2.le⟩]
      exact mul_pos (Real.rpow_pos_of_pos hq.1 _)
        (Real.sqrt_pos.mpr (neg_pos.mpr (wellV0_neg_on_Ioo hval hs havail hq)))
  have hcongr : ∫ q in (0 : ℝ)..(wellZlim b₀ c₀ s c), g q = wellJ_bnd b₀ c₀ s c i :=
    intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun q hq => by
      rw [uIoc_of_le hZ_pos.le] at hq
      exact (hg_eq q hq).symm)
  linarith

private lemma u0_strictAntiOn_left' {lam a : ℝ} (ha_lt : a < 1)
    (hpos_a : 0 ≤ 2 + 3 * lam * (a - 1)) :
    StrictAntiOn (U0 lam) (Icc a 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a 1) (contDiff_U0 lam).continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [deriv_U0]
  have hx1 : x - 1 < 0 := sub_neg.mpr hx.2
  have ht_pos : 0 < (1 - x) / (1 - a) := div_pos (sub_pos.mpr hx.2) (sub_pos.mpr ha_lt)
  have h1t_pos : 0 < 1 - (1 - x) / (1 - a) := by
    rw [sub_pos, div_lt_one (sub_pos.mpr ha_lt)]
    linarith [hx.1]
  have hlin : 2 + 3 * lam * (x - 1) =
      (1 - (1 - x) / (1 - a)) * 2 + ((1 - x) / (1 - a)) * (2 + 3 * lam * (a - 1)) := by
    have ha1 : 1 - a ≠ 0 := sub_ne_zero.mpr ha_lt.ne'
    field_simp [ha1]; ring
  rw [hlin]
  have hterm1 : 0 < (1 - (1 - x) / (1 - a)) * 2 := by linarith
  have hterm2 : 0 ≤ ((1 - x) / (1 - a)) * (2 + 3 * lam * (a - 1)) := mul_nonneg ht_pos.le hpos_a
  exact mul_neg_of_neg_of_pos hx1 (by linarith)

private lemma u0_strictMonoOn_right' {lam b : ℝ} (hb_gt : 1 < b)
    (hpos_b : 0 < 2 + 3 * lam * (b - 1)) :
    StrictMonoOn (U0 lam) (Icc 1 b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 b) (contDiff_U0 lam).continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [deriv_U0]
  have hx1 : 0 < x - 1 := sub_pos.mpr hx.1
  have ht_pos : 0 < (x - 1) / (b - 1) := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hb_gt)
  have h1t_nn : 0 ≤ 1 - (x - 1) / (b - 1) := by
    rw [sub_nonneg, div_le_one (sub_pos.mpr hb_gt)]
    linarith [hx.2]
  have hlin : 2 + 3 * lam * (x - 1) =
      (1 - (x - 1) / (b - 1)) * 2 + ((x - 1) / (b - 1)) * (2 + 3 * lam * (b - 1)) := by
    have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb_gt.ne'
    field_simp [hb1]; ring
  rw [hlin]
  have hterm1 : 0 ≤ (1 - (x - 1) / (b - 1)) * 2 := by linarith
  have hterm2 : 0 < ((x - 1) / (b - 1)) * (2 + 3 * lam * (b - 1)) := mul_pos ht_pos hpos_b
  exact mul_pos hx1 (by linarith)

private lemma deriv_zeta_div_p_pos {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    0 < 2 + 3 * wellLam b₀ c₀ s c * (wellZlim b₀ c₀ s c / wellPlim b₀ c₀ s c - 1) := by
  obtain ⟨hp, hc, _, _, _, hU, _⟩ := wellModel_scaling hval hs havail
  set p := wellPlim b₀ c₀ s c
  set c_p := wellCp b₀ c₀ s c
  set lam := wellLam b₀ c₀ s c
  set ζ := wellZlim b₀ c₀ s c
  set V := wellV0 b₀ c₀ s c
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · have : lam = 2 / 3 := if_pos hdist
    have : ζ = 3 := if_pos hdist
    have : p = 2 := if_pos hdist
    rw [‹lam = 2 / 3›, ‹ζ = 3›, ‹p = 2›]; norm_num
  · have hval_B := not_dist_of_valid_well hval hs havail hdist
    have hV_eq : V = fun q => -q * baseF (s * b₀) c₀ q := funext fun q => if_neg hdist
    have hζ_eq : ζ = baseFirstRoot (s * b₀) c₀ := if_neg hdist
    have hd_neg : deriv (baseF (s * b₀) c₀) ζ < 0 := hζ_eq ▸ deriv_baseF_baseFirstRoot_neg hval_B
    have hF0 : baseF (s * b₀) c₀ ζ = 0 := hζ_eq ▸ baseF_baseFirstRoot hval_B
    have hζ_gt_p : p < ζ := (well_limit_props hval hs havail).2.1
    have hx_gt : 1 < ζ / p := (one_lt_div hp).mpr hζ_gt_p
    have hdV : HasDerivAt V (-ζ * deriv (baseF (s * b₀) c₀) ζ) ζ := by
      have hmul : HasDerivAt (fun q : ℝ => (-q) * baseF (s * b₀) c₀ q)
          ((-1) * baseF (s * b₀) c₀ ζ + (-ζ) * (s * b₀ / 2 + 2 * c₀ * ζ / 3)) ζ :=
        (hasDerivAt_id ζ).neg.mul (hasDerivAt_baseF (s * b₀) c₀ ζ)
      have hmul1 : HasDerivAt (fun q : ℝ => -q * baseF (s * b₀) c₀ q)
          ((-1) * baseF (s * b₀) c₀ ζ + (-ζ) * (s * b₀ / 2 + 2 * c₀ * ζ / 3)) ζ :=
        hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by ring)
      have hmul' : HasDerivAt (fun q : ℝ => -q * baseF (s * b₀) c₀ q)
          (-ζ * deriv (baseF (s * b₀) c₀) ζ) ζ :=
        hmul1.congr_deriv (by rw [deriv_baseF, hF0]; ring)
      rwa [hV_eq]
    have hdU1 : HasDerivAt (fun x => V (p * x) - wellHctr b₀ c₀ s c)
        (p * (-ζ * deriv (baseF (s * b₀) c₀) ζ)) (ζ / p) := by
      have hm : HasDerivAt (fun x : ℝ => p * x) p (ζ / p) := by
        simpa using (hasDerivAt_id (ζ / p)).const_mul p
      have hcomp := (hdV.comp_of_eq (ζ / p) hm (mul_div_cancel₀ ζ hp.ne').symm).sub_const
        (wellHctr b₀ c₀ s c)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hcomp
    have hdU2 : HasDerivAt (fun x => c_p * U0 lam x)
        (c_p * ((ζ / p - 1) * (2 + 3 * lam * (ζ / p - 1)))) (ζ / p) := by
      simpa [deriv_U0] using (hasDerivAt_U0 lam (ζ / p)).const_mul c_p
    have hdU1' : HasDerivAt (fun x => c_p * U0 lam x)
        (p * (-ζ * deriv (baseF (s * b₀) c₀) ζ)) (ζ / p) :=
      hdU1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (hU x).symm)
    have heq := hdU1'.unique hdU2
    have hlhs : 0 < p * (-ζ * deriv (baseF (s * b₀) c₀) ζ) :=
      mul_pos hp (mul_pos_of_neg_of_neg (neg_neg_of_pos (hp.trans hζ_gt_p)) hd_neg)
    exact pos_of_mul_pos_right (pos_of_mul_pos_right (by linarith) hc.le) (sub_pos.mpr hx_gt).le

private lemma well_turning_points_in_Ioo {b₀ c₀ s c h : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hh : h ∈ Ioo (wellHctr b₀ c₀ s c) 0) :
    0 < q_left (wellV0 b₀ c₀ s c) (wellPlim b₀ c₀ s c) h ∧
    q_left (wellV0 b₀ c₀ s c) (wellPlim b₀ c₀ s c) h <
      q_right (wellV0 b₀ c₀ s c) (wellPlim b₀ c₀ s c) h ∧
    q_right (wellV0 b₀ c₀ s c) (wellPlim b₀ c₀ s c) h < wellZlim b₀ c₀ s c := by
  obtain ⟨hp, hc, _, h2le, _, hU, h0⟩ := wellModel_scaling hval hs havail
  set p := wellPlim b₀ c₀ s c
  set c_p := wellCp b₀ c₀ s c
  set lam := wellLam b₀ c₀ s c
  set ζ := wellZlim b₀ c₀ s c
  set u := (h - wellHctr b₀ c₀ s c) / c_p
  have hu : u ∈ Ioo 0 (h_bnd lam) := by
    refine ⟨div_pos (sub_pos.mpr hh.1) hc, (div_lt_iff₀ hc).mpr ?_⟩
    linarith [hh.2, h0]
  rw [q_left_eq hp hc hU hu, q_right_eq hp hc hU hu]
  have hL_pos : 0 < L_turn lam u := L_turn_pos hu
  have hL_lt_R : L_turn lam u < R_turn lam u := L_turn_lt_R_turn hu
  have hR_lt : R_turn lam u < ζ / p := by
    have hζ_gt_p : p < ζ := (well_limit_props hval hs havail).2.1
    have hx_gt : 1 < ζ / p := (one_lt_div hp).mpr hζ_gt_p
    have hVζ : wellV0 b₀ c₀ s c ζ = 0 := (well_limit_props hval hs havail).2.2.2.1
    have hUx : U0 lam (ζ / p) = h_bnd lam := by
      have h1 := hU (ζ / p)
      rw [mul_div_cancel₀ _ hp.ne', hVζ, zero_sub] at h1
      have h2 : -wellHctr b₀ c₀ s c = c_p * h_bnd lam := by linarith
      nlinarith [hc.ne']
    by_contra! hge
    have hR_gt := one_lt_R_turn hu
    have hpos : 0 < 2 + 3 * lam * (R_turn lam u - 1) := by
      have := deriv_U0_R_turn_pos hu
      rw [deriv_U0] at this
      exact pos_of_mul_pos_right this (sub_pos.mpr hR_gt).le
    have hR_mono := u0_strictMonoOn_right' hR_gt hpos
    have hle := hR_mono.monotoneOn ⟨hx_gt.le, hge⟩ ⟨hR_gt.le, le_rfl⟩ hge
    rw [U0_R_turn hu] at hle
    rw [← hUx] at hu
    exact hu.2.not_ge hle
  refine ⟨mul_pos hp hL_pos, mul_lt_mul_of_pos_left hL_lt_R hp, ?_⟩
  have hmul := mul_lt_mul_of_pos_left hR_lt hp
  rwa [mul_div_cancel₀ _ hp.ne'] at hmul

private lemma well_turning_points_tendsto {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    Tendsto (fun h => q_left (wellV0 b₀ c₀ s c) (wellPlim b₀ c₀ s c) h) (𝓝[<] 0) (𝓝 0) ∧
    Tendsto (fun h => q_right (wellV0 b₀ c₀ s c) (wellPlim b₀ c₀ s c) h)
      (𝓝[<] 0) (𝓝 (wellZlim b₀ c₀ s c)) := by
  obtain ⟨hp, hc, h1, h2le, _, hU, h0⟩ := wellModel_scaling hval hs havail
  set p := wellPlim b₀ c₀ s c
  set c_p := wellCp b₀ c₀ s c
  set lam := wellLam b₀ c₀ s c
  set ζ := wellZlim b₀ c₀ s c
  set V := wellV0 b₀ c₀ s c
  have hu_tend : Tendsto (fun h : ℝ => (h - wellHctr b₀ c₀ s c) / c_p)
      (𝓝[<] 0) (𝓝[<] (h_bnd lam)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have heq : h_bnd lam = (0 - wellHctr b₀ c₀ s c) / c_p := by
        field_simp [hc.ne']; linarith
      rw [heq]
      exact (((continuous_id.sub continuous_const).div_const c_p).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      rw [mem_Iio] at hh ⊢
      rw [div_lt_iff₀ hc]
      linarith [h0]
  have hL_tend : Tendsto (L_turn lam) (𝓝[<] (h_bnd lam)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hU0_eq : U0 lam 0 = h_bnd lam := by
      rw [h_bnd_eq_one_sub h1.le h2le]; unfold U0; ring
    have hUδ_lt : U0 lam δ < h_bnd lam := by
      have hderiv0 : 0 ≤ 2 + 3 * lam * (0 - 1) := by linarith [h2le]
      have hmono := u0_strictAntiOn_left' (by norm_num : (0 : ℝ) < 1) hderiv0
      rw [← hU0_eq]
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨hδ_pos.le, hδ_lt1.le⟩ hδ_pos
    filter_upwards [Ioo_mem_nhdsLT (hUδ_lt.trans_le' (by
      have := h_bnd_eq_one_sub h1.le h2le; linarith))] with u hu
    by_cases hu_pos : 0 < u
    · have hu_oo : u ∈ Ioo 0 (h_bnd lam) := ⟨hu_pos, hu.2⟩
      have hL_lt : L_turn lam u < δ := by
        by_contra! hle
        have hderiv_δ : 0 ≤ 2 + 3 * lam * (δ - 1) := by
          rcases le_or_gt lam 0 with hlam_le | hlam_gt
          · nlinarith [hδ_lt1, hδ_pos, h1]
          · nlinarith [hδ_lt1, hδ_pos, h2le]
        have hanti := u0_strictAntiOn_left' hδ_lt1 hderiv_δ
        have hU_le := hanti.antitoneOn ⟨le_rfl, hδ_lt1.le⟩ ⟨hle, (L_turn_lt_one hu_oo).le⟩ hle
        rw [U0_L_turn hu_oo] at hU_le
        linarith [hu.1]
      rw [Real.dist_eq, sub_zero, abs_of_pos (L_turn_pos hu_oo)]
      exact hL_lt.trans_le ((min_le_left _ _).trans (half_lt_self hε).le)
    · have hUδ_pos : 0 < U0 lam δ := by
        unfold U0
        have : 0 < 1 + lam * (δ - 1) := by
          rcases le_or_gt lam 0 with hlam_le | hlam_gt
          · nlinarith [hδ_lt1, hδ_pos, h1]
          · nlinarith [hδ_lt1, hδ_pos, h2le]
        exact mul_pos (sq_pos_of_neg (sub_neg.mpr hδ_lt1)) this
      exact absurd (hUδ_pos.trans hu.1) hu_pos
  have hR_tend : Tendsto (R_turn lam) (𝓝[<] (h_bnd lam)) (𝓝 (ζ / p)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hζ_gt_p : p < ζ := (well_limit_props hval hs havail).2.1
    have hx_gt : 1 < ζ / p := (one_lt_div hp).mpr hζ_gt_p
    let δ : ℝ := min (ε / 2) ((ζ / p - 1) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith)
    have hδ_gt1 : 1 < ζ / p - δ := by linarith [min_le_right (ε / 2) ((ζ / p - 1) / 2)]
    have hU_ζ : U0 lam (ζ / p) = h_bnd lam := by
      have hVζ : V ζ = 0 := (well_limit_props hval hs havail).2.2.2.1
      have h1 := hU (ζ / p)
      rw [mul_div_cancel₀ _ hp.ne', hVζ] at h1
      nlinarith [hc.ne', h0]
    have hpos_d : 0 < 2 + 3 * lam * (ζ / p - 1) := deriv_zeta_div_p_pos hval hs havail
    have hUδ_lt : U0 lam (ζ / p - δ) < h_bnd lam := by
      rw [← hU_ζ]
      exact (u0_strictMonoOn_right' hx_gt hpos_d)
        ⟨hδ_gt1.le, by linarith⟩ ⟨hx_gt.le, le_rfl⟩ (by linarith)
    have hUδ_pos : 0 < U0 lam (ζ / p - δ) := by
      have hlam_pos : 0 < 1 + lam * (ζ / p - δ - 1) := by
        have : 0 < 2 + 3 * lam * (ζ / p - δ - 1) := by
          rcases le_or_gt lam 0 with hlam_le | hlam_gt
          · nlinarith [hδ_gt1, hpos_d, hδ_pos]
          · nlinarith [hδ_gt1, hδ_pos]
        nlinarith [hδ_gt1]
      exact mul_pos (sq_pos_of_pos (sub_pos.mpr hδ_gt1)) hlam_pos
    filter_upwards [Ioo_mem_nhdsLT hUδ_lt] with u hu
    have hu_oo : u ∈ Ioo 0 (h_bnd lam) := ⟨hUδ_pos.trans hu.1, hu.2⟩
    have hR_gt : ζ / p - δ < R_turn lam u := by
      by_contra! hle
      have hmono := u0_strictMonoOn_right' hx_gt hpos_d
      have hU_le := hmono.monotoneOn ⟨(one_lt_R_turn hu_oo).le, hle.trans (by linarith [hδ_pos])⟩
        ⟨hδ_gt1.le, by linarith [hδ_pos]⟩ hle
      rw [U0_R_turn hu_oo] at hU_le
      linarith [hu.1]
    have hR_lt_ζ : R_turn lam u < ζ / p := by
      by_contra! hle
      have hpos : 0 < 2 + 3 * lam * (R_turn lam u - 1) := by
        have := deriv_U0_R_turn_pos hu_oo
        rw [deriv_U0] at this
        exact pos_of_mul_pos_right this (sub_pos.mpr (one_lt_R_turn hu_oo)).le
      have hmono := u0_strictMonoOn_right' (one_lt_R_turn hu_oo) hpos
      have hU_le := hmono.monotoneOn ⟨hx_gt.le, hle⟩ ⟨(one_lt_R_turn hu_oo).le, le_rfl⟩ hle
      rw [U0_R_turn hu_oo, hU_ζ] at hU_le
      linarith [hu_oo.2]
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hR_lt_ζ)]
    linarith [min_le_left (ε / 2) ((ζ / p - 1) / 2)]
  constructor
  · have hcomp := (hL_tend.comp hu_tend).const_mul p
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (wellHctr_neg hval hs havail)] with h hh
    have hu : (h - wellHctr b₀ c₀ s c) / c_p ∈ Ioo 0 (h_bnd lam) :=
      ⟨div_pos (sub_pos.mpr hh.1) hc, (div_lt_iff₀ hc).mpr (by linarith [hh.2, h0])⟩
    exact (q_left_eq hp hc hU hu).symm
  · have hcomp := (hR_tend.comp hu_tend).const_mul p
    rw [mul_div_cancel₀ _ hp.ne'] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (wellHctr_neg hval hs havail)] with h hh
    have hu : (h - wellHctr b₀ c₀ s c) / c_p ∈ Ioo 0 (h_bnd lam) :=
      ⟨div_pos (sub_pos.mpr hh.1) hc, (div_lt_iff₀ hc).mpr (by linarith [hh.2, h0])⟩
    exact (q_right_eq hp hc hU hu).symm

private lemma wellV0_continuous (b₀ c₀ s c : ℝ) : Continuous (wellV0 b₀ c₀ s c) := by
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · have hV : wellV0 b₀ c₀ s c = fun q => -q ^ 2 + q ^ 3 / 3 := funext fun q => if_pos hdist
    rw [hV]; fun_prop
  · have hV : wellV0 b₀ c₀ s c = fun q => -q * baseF (s * b₀) c₀ q := funext fun q => if_neg hdist
    rw [hV]; exact continuous_id.neg.mul (continuous_baseF (s * b₀) c₀)

/-- Convergence `J_i(h) → J_i(0⁻)` (`i = 0, 1`) and `wellXi(h) → wellXiBnd > 0` as `h → 0⁻`. -/
theorem wellJ_bnd_tendsto {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    0 < wellJ_bnd b₀ c₀ s c 0 ∧
    0 < wellXiBnd b₀ c₀ s c ∧
    Tendsto (J_moment (wellV0 b₀ c₀ s c) (wellPlim b₀ c₀ s c) 0)
      (𝓝[<] 0) (𝓝 (wellJ_bnd b₀ c₀ s c 0)) ∧
    Tendsto (J_moment (wellV0 b₀ c₀ s c) (wellPlim b₀ c₀ s c) 1)
      (𝓝[<] 0) (𝓝 (wellJ_bnd b₀ c₀ s c 1)) ∧
    Tendsto (wellXi b₀ c₀ s c) (𝓝[<] 0) (𝓝 (wellXiBnd b₀ c₀ s c)) ∧
    (∀ h ∈ Ico (wellHctr b₀ c₀ s c) 0, wellXiBnd b₀ c₀ s c < wellXi b₀ c₀ s c h) := by
  have hJ0_pos := wellJ_bnd_pos hval hs havail (i := 0) le_rfl
  have hJ1_pos := wellJ_bnd_pos hval hs havail (i := 1) (by norm_num)
  have hxi_bnd_pos : 0 < wellXiBnd b₀ c₀ s c := div_pos hJ1_pos hJ0_pos
  have hZ_pos : 0 < wellZlim b₀ c₀ s c :=
    (well_limit_props hval hs havail).1.trans (well_limit_props hval hs havail).2.1
  obtain ⟨hL_tend, hR_tend⟩ := well_turning_points_tendsto hval hs havail
  have htend_i : ∀ (i : ℤ), 0 ≤ i →
      Tendsto (J_moment (wellV0 b₀ c₀ s c) (wellPlim b₀ c₀ s c) i)
        (𝓝[<] 0) (𝓝 (wellJ_bnd b₀ c₀ s c i)) := by
    intro i hi
    let V := wellV0 b₀ c₀ s c
    let p := wellPlim b₀ c₀ s c
    let ζ := wellZlim b₀ c₀ s c
    let bound : ℝ → ℝ := fun q => q ^ ((i : ℝ) - 1 / 2) * Real.sqrt (-V q)
    let F_lim : ℝ → ℝ → ℝ := fun h q =>
      if q ∈ Ioo (q_left V p h) (q_right V p h) then
        q ^ ((i : ℝ) - 1 / 2) * Real.sqrt (h - V q)
      else 0
    have h_meas : ∀ᶠ h in 𝓝[<] (0 : ℝ), AEStronglyMeasurable (F_lim h)
        (volume.restrict (uIoc 0 ζ)) := by
      filter_upwards [Ioo_mem_nhdsLT (wellHctr_neg hval hs havail)] with h hh
      obtain ⟨hqL_pos, hqLR, hqR_lt⟩ := well_turning_points_in_Ioo hval hs havail hh
      have hm_sub : ContinuousOn (fun q => q ^ ((i : ℝ) - 1 / 2) * Real.sqrt (h - V q))
          (Icc (q_left V p h) (q_right V p h)) := by
        refine ContinuousOn.mul ?_
          (ContinuousOn.sqrt (continuousOn_const.sub (wellV0_continuous b₀ c₀ s c).continuousOn))
        exact continuousOn_id.rpow_const fun q hq => Or.inl (hqL_pos.trans_le hq.1).ne'
      refine AEStronglyMeasurable.piecewise measurableSet_Ioo.nullMeasurableSet
        ((hm_sub.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) aestronglyMeasurable_zero
    have h_bound_int : IntervalIntegrable bound volume 0 ζ := by
      obtain ⟨g, hg_cont, hg_eq⟩ := well_bnd_integrand_eq_cont hval hs havail i hi
      have hgi : IntervalIntegrable g volume 0 ζ :=
        (hg_cont.mono (by rw [uIcc_of_le hZ_pos.le])).intervalIntegrable
      refine hgi.congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      refine MeasureTheory.ae_of_all _ fun q hq => ?_
      rw [uIoc_of_le hZ_pos.le] at hq
      exact (hg_eq q hq).symm
    have h_dom : ∀ᶠ h in 𝓝[<] (0 : ℝ), ∀ᵐ q ∂volume, q ∈ uIoc 0 ζ → ‖F_lim h q‖ ≤ bound q := by
      filter_upwards [Ioo_mem_nhdsLT (wellHctr_neg hval hs havail)] with h hh
      filter_upwards with q hq
      rw [uIoc_of_le hZ_pos.le] at hq
      dsimp [F_lim, bound]
      by_cases hmem : q ∈ Ioo (q_left V p h) (q_right V p h)
      · rw [if_pos hmem]
        rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hq.1.le _) (Real.sqrt_nonneg _))]
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hh.2]))
          (Real.rpow_nonneg hq.1.le _)
      · rw [if_neg hmem, abs_zero]
        exact mul_nonneg (Real.rpow_nonneg hq.1.le _) (Real.sqrt_nonneg _)
    have h_ae_lim : ∀ᵐ q ∂volume, q ∈ uIoc 0 ζ →
        Tendsto (fun h => F_lim h q) (𝓝[<] 0) (𝓝 (bound q)) := by
      have hq_not : ({ζ} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton ζ
      filter_upwards [hq_not] with q hq_ne hq_mem
      rw [uIoc_of_le hZ_pos.le] at hq_mem
      have hq_oo : q ∈ Ioo 0 ζ := ⟨hq_mem.1, lt_of_le_of_ne hq_mem.2 hq_ne⟩
      have h_ev_mem : ∀ᶠ h in 𝓝[<] (0 : ℝ), q ∈ Ioo (q_left V p h) (q_right V p h) :=
        (hL_tend.eventually (Iio_mem_nhds hq_oo.1)).and
          (hR_tend.eventually (Ioi_mem_nhds hq_oo.2))
      have h_eq : ∀ᶠ h in 𝓝[<] (0 : ℝ),
          q ^ ((i : ℝ) - 1 / 2) * Real.sqrt (h - V q) = F_lim h q :=
        h_ev_mem.mono fun h hh => (if_pos hh).symm
      refine Tendsto.congr' h_eq ?_
      have ht_cont : ContinuousAt (fun h : ℝ => q ^ ((i : ℝ) - 1 / 2) * Real.sqrt (h - V q)) 0 := by
        fun_prop
      have ht_lim := ht_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))
      simpa [bound, zero_sub] using ht_lim
    have ht_dc := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      bound h_meas h_dom h_bound_int h_ae_lim
    refine ht_dc.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (wellHctr_neg hval hs havail)] with h hh
    obtain ⟨hqL_pos, hqLR, hqR_lt⟩ := well_turning_points_in_Ioo hval hs havail hh
    have h1 := intervalIntegral.integral_of_le (f := F_lim h) (μ := volume) hZ_pos.le
    have h2 := intervalIntegral.integral_of_le
      (f := fun q => q ^ ((i : ℝ) - 1 / 2) * Real.sqrt (h - V q)) (μ := volume) hqLR.le
    dsimp [J_moment]
    rw [h1, h2]
    have hset : (Ioc 0 ζ ∩ Ioo (q_left V p h) (q_right V p h)) = Ioo (q_left V p h) (q_right V p h) :=
      inter_eq_right.mpr ((Ioo_subset_Ioo hqL_pos.le hqR_lt.le).trans Ioo_subset_Ioc_self)
    have hIoo_Ioc : ∫ q in Ioo (q_left V p h) (q_right V p h),
        q ^ ((i : ℝ) - 1 / 2) * Real.sqrt (h - V q) =
        ∫ q in Ioc (q_left V p h) (q_right V p h),
        q ^ ((i : ℝ) - 1 / 2) * Real.sqrt (h - V q) :=
      setIntegral_congr_set Ioo_ae_eq_Ioc
    rw [← hIoo_Ioc, ← hset, ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioc fun q hq => ?_
    dsimp [F_lim, Set.indicator]
    split_ifs <;> rfl
  have ht0 := htend_i 0 le_rfl
  have ht1 := htend_i 1 (by norm_num)
  have hxi_tend : Tendsto (wellXi b₀ c₀ s c) (𝓝[<] 0) (𝓝 (wellXiBnd b₀ c₀ s c)) := by
    have hdiv := ht1.div ht0 hJ0_pos.ne'
    refine hdiv.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (wellHctr_neg hval hs havail)] with h hh
    rw [wellXi_eq_ratio hval hs havail ⟨hh.1.le, hh.2⟩, ξ_ratio]
    exact (if_neg hh.1.ne').symm
  refine ⟨hJ0_pos, hxi_bnd_pos, ht0, ht1, hxi_tend, fun h hh => ?_⟩
  have hanti := wellXi_strictAntiOn hval hs havail
  have hlim_le : ∀ h' ∈ Ioo h 0, wellXiBnd b₀ c₀ s c ≤ wellXi b₀ c₀ s c h' := by
    intro h' hh'
    have h_ev : ∀ᶠ t in 𝓝[<] (0 : ℝ), wellXi b₀ c₀ s c t ≤ wellXi b₀ c₀ s c h' := by
      filter_upwards [Ioo_mem_nhdsLT hh'.2] with t ht
      exact (hanti ⟨hh.1.trans hh'.1.le, hh'.2⟩ ⟨hh.1.trans (hh'.1.trans ht.1).le, ht.2⟩ ht.1).le
    exact le_of_tendsto hxi_tend h_ev
  have hmid : (h + 0) / 2 ∈ Ioo h 0 := ⟨by linarith [hh.2], by linarith [hh.2]⟩
  exact (hlim_le _ hmid).trans_lt (hanti hh ⟨hh.1.trans hmid.1.le, hmid.2⟩ hmid.1)

/-- Explicit distant-well endpoint values (`wellJ_bnd 0`, `wellXiBnd`, `wellEta` limit). -/
theorem well_distant_limits {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hdist : s = -1 ∧ c₀ = 0 ∧ c < 0) :
    wellJ_bnd b₀ c₀ s c 0 = 3 * Real.sqrt 3 * Real.pi / 8 ∧
    wellXiBnd b₀ c₀ s c = 3 / 2 ∧
    Tendsto (wellEta b₀ c₀ s c) (𝓝[<] 0) (𝓝 (4 / 3)) := by
  have hV : wellV0 b₀ c₀ s c = fun q => -q ^ 2 + q ^ 3 / 3 := funext fun q => if_pos hdist
  have hp : wellPlim b₀ c₀ s c = 2 := if_pos hdist
  obtain ⟨_, _, ht0, _, hxi_tend, _⟩ := wellJ_bnd_tendsto hval hs havail
  obtain ⟨hJ0_d, hξ_d, hη_d⟩ := distant_well_explicit
  rw [hV, hp] at ht0
  have hJ0_eq : wellJ_bnd b₀ c₀ s c 0 = 3 * Real.sqrt 3 * Real.pi / 8 :=
    tendsto_nhds_unique ht0 hJ0_d
  have hξ_eq : wellXiBnd b₀ c₀ s c = 3 / 2 := by
    refine tendsto_nhds_unique hxi_tend (hξ_d.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (wellHctr_neg hval hs havail)] with h hh
    rw [wellXi_eq_ratio hval hs havail ⟨hh.1.le, hh.2⟩, hV, hp]
  have hη_tend : Tendsto (wellEta b₀ c₀ s c) (𝓝[<] 0) (𝓝 (4 / 3)) := by
    refine hη_d.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (wellHctr_neg hval hs havail)] with h hh
    rw [wellEta_eq_ratio hval hs havail ⟨hh.1.le, hh.2⟩, hV, hp]
  exact ⟨hJ0_eq, hξ_eq, hη_tend⟩

end WellScaling

/-! ## Section 2: `mRatio` Root Multiplicity, Boundary Sign, and Secant -/

section MRatio

/-- Normalized linear Melnikov ratio `M(h) = wA + wB * wellXi(h) + wC * wellEta(h)`. -/
noncomputable def mRatio (b₀ c₀ s c wA wB wC h : ℝ) : ℝ :=
  wA + wB * wellXi b₀ c₀ s c h + wC * wellEta b₀ c₀ s c h

lemma mRatio_analyticAt {b₀ c₀ s c wA wB wC h : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hh : h ∈ Ico (wellHctr b₀ c₀ s c) 0) :
    AnalyticAt ℝ (mRatio b₀ c₀ s c wA wB wC) h := by
  have hc := well_prop_curvature hval hs havail hh
  exact (analyticAt_const.add (analyticAt_const.mul hc.1)).add (analyticAt_const.mul hc.2.1)

lemma deriv_mRatio {b₀ c₀ s c wA wB wC h : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hh : h ∈ Ico (wellHctr b₀ c₀ s c) 0) :
    deriv (mRatio b₀ c₀ s c wA wB wC) h =
      wB * deriv (wellXi b₀ c₀ s c) h + wC * deriv (wellEta b₀ c₀ s c) h := by
  have hc := well_prop_curvature hval hs havail hh
  have hd : HasDerivAt (mRatio b₀ c₀ s c wA wB wC)
      (0 + wB * deriv (wellXi b₀ c₀ s c) h + wC * deriv (wellEta b₀ c₀ s c) h) h :=
    ((hasDerivAt_const h wA).add (hc.1.differentiableAt.hasDerivAt.const_mul wB)).add
      (hc.2.1.differentiableAt.hasDerivAt.const_mul wC)
  simpa using hd.deriv

/-- When `wB * wC ≤ 0` and `(wB, wC) ≠ (0, 0)`, `mRatio` is strictly monotone on `[h_ctr, 0)`. -/
lemma m_lin_strict_mono_of_BC_nonpos {b₀ c₀ s c wA wB wC : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hBC : wB * wC ≤ 0) (hne : wB ≠ 0 ∨ wC ≠ 0) :
    (∀ h ∈ Ico (wellHctr b₀ c₀ s c) 0,
      ((wB ≤ 0 ∧ 0 ≤ wC) → 0 < deriv (mRatio b₀ c₀ s c wA wB wC) h) ∧
      ((0 ≤ wB ∧ wC ≤ 0) → deriv (mRatio b₀ c₀ s c wA wB wC) h < 0)) ∧
    (StrictMonoOn (mRatio b₀ c₀ s c wA wB wC) (Ico (wellHctr b₀ c₀ s c) 0) ∨
      StrictAntiOn (mRatio b₀ c₀ s c wA wB wC) (Ico (wellHctr b₀ c₀ s c) 0)) := by
  have hd_sign : ∀ h ∈ Ico (wellHctr b₀ c₀ s c) 0,
      ((wB ≤ 0 ∧ 0 ≤ wC) → 0 < deriv (mRatio b₀ c₀ s c wA wB wC) h) ∧
      ((0 ≤ wB ∧ wC ≤ 0) → deriv (mRatio b₀ c₀ s c wA wB wC) h < 0) := by
    intro h hh
    have hc := well_prop_curvature hval hs havail hh
    have hdξ := hc.2.2.2.2.1
    have hdη := hc.2.2.2.2.2.1
    rw [deriv_mRatio hval hs havail hh]
    constructor
    · rintro ⟨hwB, hwC⟩
      rcases hne with hBn | hCn
      · have hwB_lt : wB < 0 := lt_of_le_of_ne hwB hBn
        nlinarith [mul_pos_of_neg_of_neg hwB_lt hdξ, mul_nonneg hwC hdη.le]
      · have hwC_pos : 0 < wC := lt_of_le_of_ne hwC (Ne.symm hCn)
        nlinarith [mul_nonneg_of_nonpos_of_nonpos hwB hdξ.le, mul_pos hwC_pos hdη]
    · rintro ⟨hwB, hwC⟩
      rcases hne with hBn | hCn
      · have hwB_pos : 0 < wB := lt_of_le_of_ne hwB (Ne.symm hBn)
        nlinarith [mul_neg_of_pos_of_neg hwB_pos hdξ, mul_nonpos_of_nonpos_of_nonneg hwC hdη.le]
      · have hwC_neg : wC < 0 := lt_of_le_of_ne hwC hCn
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hwB hdξ.le, mul_neg_of_neg_of_pos hwC_neg hdη]
  refine ⟨hd_sign, ?_⟩
  rcases lt_trichotomy wB 0 with hwB_lt | rfl | hwB_gt
  · have hwC_ge : 0 ≤ wC := nonneg_of_mul_nonpos_right hBC hwB_lt
    left
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (fun h hh => (mRatio_analyticAt hval hs havail hh).continuousAt.continuousWithinAt)
      fun h hh => (hd_sign h (by rw [interior_Ico] at hh; exact ⟨hh.1.le, hh.2⟩)).1
        ⟨hwB_lt.le, hwC_ge⟩
  · rcases le_or_gt 0 wC with hwC_ge | hwC_lt
    · left
      refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
        (fun h hh => (mRatio_analyticAt hval hs havail hh).continuousAt.continuousWithinAt)
        fun h hh => (hd_sign h (by rw [interior_Ico] at hh; exact ⟨hh.1.le, hh.2⟩)).1
          ⟨le_rfl, hwC_ge⟩
    · right
      refine strictAntiOn_of_deriv_neg (convex_Ico _ _)
        (fun h hh => (mRatio_analyticAt hval hs havail hh).continuousAt.continuousWithinAt)
        fun h hh => (hd_sign h (by rw [interior_Ico] at hh; exact ⟨hh.1.le, hh.2⟩)).2
          ⟨le_rfl, hwC_lt.le⟩
  · have hwC_le : wC ≤ 0 := nonpos_of_mul_nonpos_right hBC hwB_gt
    right
    refine strictAntiOn_of_deriv_neg (convex_Ico _ _)
      (fun h hh => (mRatio_analyticAt hval hs havail hh).continuousAt.continuousWithinAt)
      fun h hh => (hd_sign h (by rw [interior_Ico] at hh; exact ⟨hh.1.le, hh.2⟩)).2
        ⟨hwB_gt.le, hwC_le⟩

private lemma deriv_div_xi_neg {b₀ c₀ s c wA wB : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    let g : ℝ → ℝ := fun h => deriv (mRatio b₀ c₀ s c wA wB 1) h / deriv (wellXi b₀ c₀ s c) h
    (∀ h ∈ Ico (wellHctr b₀ c₀ s c) 0, AnalyticAt ℝ g h ∧ deriv g h < 0) ∧
    StrictAntiOn g (Ico (wellHctr b₀ c₀ s c) 0) := by
  intro g
  have hprop : ∀ h ∈ Ico (wellHctr b₀ c₀ s c) 0, AnalyticAt ℝ g h ∧ deriv g h < 0 := by
    intro h hh
    have hc := well_prop_curvature hval hs havail hh
    have hξ_an := hc.1
    have hη_an := hc.2.1
    have hdξ := hc.2.2.2.2.1
    have hdet := hc.2.2.2.2.2.2
    have hm_an : AnalyticAt ℝ (fun t => wB + deriv (wellEta b₀ c₀ s c) t / deriv (wellXi b₀ c₀ s c) t) h :=
      analyticAt_const.add (hη_an.deriv.div hξ_an.deriv hdξ.ne)
    have hev : g =ᶠ[𝓝 h] fun t => wB + deriv (wellEta b₀ c₀ s c) t / deriv (wellXi b₀ c₀ s c) t := by
      have hnhds : Ico (wellHctr b₀ c₀ s c) 0 ∈ 𝓝[Ico (wellHctr b₀ c₀ s c) 0] h := self_mem_nhdsWithin
      have h_ev_ana : ∀ᶠ t in 𝓝 h, AnalyticAt ℝ (wellXi b₀ c₀ s c) t ∧
          AnalyticAt ℝ (wellEta b₀ c₀ s c) t ∧ deriv (wellXi b₀ c₀ s c) t ≠ 0 := by
        filter_upwards [hξ_an.eventually_analyticAt, hη_an.eventually_analyticAt,
          hξ_an.deriv.continuousAt.eventually_ne hdξ.ne] with t ht1 ht2 ht3
        exact ⟨ht1, ht2, ht3⟩
      filter_upwards [h_ev_ana] with t ⟨ht1, ht2, ht3⟩
      have hdm : deriv (mRatio b₀ c₀ s c wA wB 1) t =
          wB * deriv (wellXi b₀ c₀ s c) t + 1 * deriv (wellEta b₀ c₀ s c) t := by
        have hd1 : HasDerivAt (fun τ => wA + wB * wellXi b₀ c₀ s c τ + 1 * wellEta b₀ c₀ s c τ)
            (0 + wB * deriv (wellXi b₀ c₀ s c) t + 1 * deriv (wellEta b₀ c₀ s c) t) t :=
          ((hasDerivAt_const t wA).add (ht1.differentiableAt.hasDerivAt.const_mul wB)).add
            (ht2.differentiableAt.hasDerivAt.const_mul 1)
        have hm_eq : mRatio b₀ c₀ s c wA wB 1 =
            fun τ => wA + wB * wellXi b₀ c₀ s c τ + 1 * wellEta b₀ c₀ s c τ := rfl
        rw [hm_eq, hd1.deriv, zero_add]
      dsimp only [g]
      rw [hdm, add_div, mul_div_cancel_right₀ _ ht3, one_mul]
    have hg_an := hm_an.congr hev.symm
    have hd_num : HasDerivAt (fun t => deriv (wellEta b₀ c₀ s c) t / deriv (wellXi b₀ c₀ s c) t)
        ((iteratedDeriv 2 (wellEta b₀ c₀ s c) h * deriv (wellXi b₀ c₀ s c) h -
          deriv (wellEta b₀ c₀ s c) h * iteratedDeriv 2 (wellXi b₀ c₀ s c) h) /
          (deriv (wellXi b₀ c₀ s c) h) ^ 2) h := by
      have h1 := hη_an.deriv.differentiableAt.hasDerivAt
      have h2 := hξ_an.deriv.differentiableAt.hasDerivAt
      have hdiv := h1.div h2 hdξ.ne
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
        iteratedDeriv_succ, iteratedDeriv_one]
      exact hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hdg : deriv g h < 0 := by
      rw [hev.deriv_eq, (hd_num.const_add wB).deriv]
      exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hdξ.ne)
    exact ⟨hg_an, hdg⟩
  refine ⟨hprop, strictAntiOn_of_deriv_neg (convex_Ico _ _)
    (fun h hh => (hprop h hh).1.continuousAt.continuousWithinAt) fun h hh => ?_⟩
  rw [interior_Ico] at hh
  exact (hprop h ⟨hh.1.le, hh.2⟩).2

private lemma m_lin_one_crit_of_wC_one {b₀ c₀ s c wA wB : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    ∀ h₁ h₂ : ℝ, h₁ ∈ Ico (wellHctr b₀ c₀ s c) 0 → h₂ ∈ Ico (wellHctr b₀ c₀ s c) 0 →
      deriv (mRatio b₀ c₀ s c wA wB 1) h₁ = 0 →
      deriv (mRatio b₀ c₀ s c wA wB 1) h₂ = 0 → h₁ = h₂ := by
  intro h₁ h₂ hh₁ hh₂ hd₁ hd₂
  obtain ⟨_, hanti⟩ := deriv_div_xi_neg (wA := wA) (wB := wB) hval hs havail
  have hg1 : deriv (mRatio b₀ c₀ s c wA wB 1) h₁ / deriv (wellXi b₀ c₀ s c) h₁ = 0 := by
    rw [hd₁, zero_div]
  have hg2 : deriv (mRatio b₀ c₀ s c wA wB 1) h₂ / deriv (wellXi b₀ c₀ s c) h₂ = 0 := by
    rw [hd₂, zero_div]
  rcases lt_trichotomy h₁ h₂ with hlt | rfl | hgt
  · have := hanti hh₁ hh₂ hlt; linarith
  · rfl
  · have := hanti hh₂ hh₁ hgt; linarith

private lemma m_lin_at_most_two_zeros_wC_one {b₀ c₀ s c wA wB : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (S : Finset ℝ) (w : ℝ → ℕ)
    (hS_mem : ∀ h ∈ S, h ∈ Ico (wellHctr b₀ c₀ s c) 0)
    (hw_pos : ∀ h ∈ S, 1 ≤ w h ∧ ∀ j < w h, iteratedDeriv j (mRatio b₀ c₀ s c wA wB 1) h = 0) :
    ∑ h ∈ S, min 3 (w h) ≤ 2 := by
  let f := mRatio b₀ c₀ s c wA wB 1
  have hf_ana : ∀ h ∈ Ico (wellHctr b₀ c₀ s c) 0, AnalyticAt ℝ f h :=
    fun h hh => mRatio_analyticAt hval hs havail hh
  have hS_crit : ∀ h ∈ S, 2 ≤ min 3 (w h) → deriv f h = 0 ∧ 0 < iteratedDeriv 2 f h := by
    intro h hh hw2
    have hw_ge2 : 2 ≤ w h := by omega
    have h0 : f h = 0 := by simpa using (hw_pos h hh).2 0 (by omega)
    have h1 : deriv f h = 0 := by simpa [iteratedDeriv_one] using (hw_pos h hh).2 1 (by omega)
    have h2 : 0 < iteratedDeriv 2 f h := by
      have hc := well_prop_curvature hval hs havail (hS_mem h hh)
      obtain ⟨h_gn, h_gdn⟩ := (deriv_div_xi_neg (wA := wA) (wB := wB) hval hs havail).1 h (hS_mem h hh)
      have hfm : deriv f =ᶠ[𝓝 h] fun t =>
          (deriv f t / deriv (wellXi b₀ c₀ s c) t) * deriv (wellXi b₀ c₀ s c) t := by
        filter_upwards [hc.1.deriv.continuousAt.eventually_ne hc.2.2.2.2.1.ne] with t ht
        rw [div_mul_cancel₀ _ ht]
      have hd_eq : iteratedDeriv 2 f h =
          deriv (fun t => deriv f t / deriv (wellXi b₀ c₀ s c) t) h * deriv (wellXi b₀ c₀ s c) h +
            (deriv f h / deriv (wellXi b₀ c₀ s c) h) * iteratedDeriv 2 (wellXi b₀ c₀ s c) h := by
        have hprod_at : HasDerivAt
            (fun t => (deriv f t / deriv (wellXi b₀ c₀ s c) t) * deriv (wellXi b₀ c₀ s c) t)
            (deriv (fun t => deriv f t / deriv (wellXi b₀ c₀ s c) t) h * deriv (wellXi b₀ c₀ s c) h +
              (deriv f h / deriv (wellXi b₀ c₀ s c) h) * iteratedDeriv 2 (wellXi b₀ c₀ s c) h) h := by
          have hd_prod := h_gn.differentiableAt.hasDerivAt.mul hc.1.deriv.differentiableAt.hasDerivAt
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
          exact hd_prod
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hfm.deriv_eq,
          hprod_at.deriv]
      rw [hd_eq, h1, zero_div, zero_mul, add_zero]
      exact mul_pos_of_neg_of_neg h_gdn hc.2.2.2.2.1
    exact ⟨h1, h2⟩
  have hw_le2 : ∀ h ∈ S, min 3 (w h) ≤ 2 := by
    intro h hh
    by_contra! hgt
    have hw3 : 3 ≤ w h := by omega
    have h2_0 : iteratedDeriv 2 f h = 0 := (hw_pos h hh).2 2 (by omega)
    linarith [(hS_crit h hh (by omega)).2]
  by_cases h_two : ∃ h ∈ S, 2 ≤ min 3 (w h)
  · obtain ⟨h₀, hh₀, hw₀⟩ := h_two
    have hS_sub : S ⊆ {h₀} := by
      intro h hh
      rw [Finset.mem_singleton]
      by_contra hne
      have hf_h : f h = 0 := (hw_pos h hh).2 0 (hw_pos h hh).1
      have hf_h0 : f h₀ = 0 := (hw_pos h₀ hh₀).2 0 (hw_pos h₀ hh₀).1
      have h_mem_Ico : ∀ t ∈ Icc (min h h₀) (max h h₀), t ∈ Ico (wellHctr b₀ c₀ s c) 0 := fun t ht =>
        ⟨(le_min (hS_mem h hh).1 (hS_mem h₀ hh₀).1).trans ht.1,
          ht.2.trans_lt (max_lt (hS_mem h hh).2 (hS_mem h₀ hh₀).2)⟩
      have h_diff : ∀ t ∈ Icc (min h h₀) (max h h₀), DifferentiableAt ℝ f t := fun t ht =>
        (hf_ana t (h_mem_Ico t ht)).differentiableAt
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨ξ, hξ_mem, hξ_d⟩ := exists_deriv_eq_zero hlt
          (fun t ht => (h_diff t ⟨(min_le_left h h₀).trans ht.1,
            ht.2.trans (le_max_right h h₀)⟩).continuousAt.continuousWithinAt)
          (by rw [hf_h, hf_h0])
        have hξ_Ico : ξ ∈ Ico (wellHctr b₀ c₀ s c) 0 :=
          h_mem_Ico ξ ⟨(min_le_left h h₀).trans hξ_mem.1.le,
            hξ_mem.2.le.trans (le_max_right h h₀)⟩
        have heq := m_lin_one_crit_of_wC_one hval hs havail ξ h₀ hξ_Ico (hS_mem h₀ hh₀)
          hξ_d (hS_crit h₀ hh₀ hw₀).1
        linarith [hξ_mem.2]
      · obtain ⟨ξ, hξ_mem, hξ_d⟩ := exists_deriv_eq_zero hgt
          (fun t ht => (h_diff t ⟨(min_le_right h h₀).trans ht.1,
            ht.2.trans (le_max_left h h₀)⟩).continuousAt.continuousWithinAt)
          (by rw [hf_h0, hf_h])
        have hξ_Ico : ξ ∈ Ico (wellHctr b₀ c₀ s c) 0 :=
          h_mem_Ico ξ ⟨(min_le_right h h₀).trans hξ_mem.1.le,
            hξ_mem.2.le.trans (le_max_left h h₀)⟩
        have heq := m_lin_one_crit_of_wC_one hval hs havail ξ h₀ hξ_Ico (hS_mem h₀ hh₀)
          hξ_d (hS_crit h₀ hh₀ hw₀).1
        linarith [hξ_mem.1]
    calc ∑ h ∈ S, min 3 (w h)
        ≤ ∑ h ∈ ({h₀} : Finset ℝ), min 3 (w h) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => Nat.zero_le _)
      _ = min 3 (w h₀) := Finset.sum_singleton _ _
      _ ≤ 2 := hw_le2 h₀ hh₀
  · push Not at h_two
    have hcard : S.card ≤ 2 := by
      by_contra! hgt
      let e := S.orderEmbOfFin rfl
      have h01 : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (by norm_num))
      have h12 : e ⟨1, by omega⟩ < e ⟨2, by omega⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (by norm_num))
      have he_mem : ∀ i : Fin S.card, e i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl i
      have hf0 : f (e ⟨0, by omega⟩) = 0 :=
        (hw_pos _ (he_mem ⟨0, by omega⟩)).2 0 (hw_pos _ (he_mem ⟨0, by omega⟩)).1
      have hf1 : f (e ⟨1, by omega⟩) = 0 :=
        (hw_pos _ (he_mem ⟨1, by omega⟩)).2 0 (hw_pos _ (he_mem ⟨1, by omega⟩)).1
      have hf2 : f (e ⟨2, by omega⟩) = 0 :=
        (hw_pos _ (he_mem ⟨2, by omega⟩)).2 0 (hw_pos _ (he_mem ⟨2, by omega⟩)).1
      have h_mem_Ico : ∀ a b, a ∈ Ico (wellHctr b₀ c₀ s c) 0 → b ∈ Ico (wellHctr b₀ c₀ s c) 0 →
          ∀ t ∈ Icc a b, t ∈ Ico (wellHctr b₀ c₀ s c) 0 :=
        fun a b ha hb t ht => ⟨ha.1.trans ht.1, ht.2.trans_lt hb.2⟩
      obtain ⟨ξ₁, hξ₁_mem, hξ₁_d⟩ := exists_deriv_eq_zero (f := f) h01
        (fun t ht => (hf_ana t (h_mem_Ico _ _ (hS_mem _ (he_mem ⟨0, by omega⟩))
          (hS_mem _ (he_mem ⟨1, by omega⟩)) t ht)).continuousAt.continuousWithinAt)
        (by rw [hf0, hf1])
      obtain ⟨ξ₂, hξ₂_mem, hξ₂_d⟩ := exists_deriv_eq_zero (f := f) h12
        (fun t ht => (hf_ana t (h_mem_Ico _ _ (hS_mem _ (he_mem ⟨1, by omega⟩))
          (hS_mem _ (he_mem ⟨2, by omega⟩)) t ht)).continuousAt.continuousWithinAt)
        (by rw [hf1, hf2])
      have hξ₁_Ico := h_mem_Ico _ _ (hS_mem _ (he_mem ⟨0, by omega⟩))
        (hS_mem _ (he_mem ⟨1, by omega⟩)) ξ₁ ⟨hξ₁_mem.1.le, hξ₁_mem.2.le⟩
      have hξ₂_Ico := h_mem_Ico _ _ (hS_mem _ (he_mem ⟨1, by omega⟩))
        (hS_mem _ (he_mem ⟨2, by omega⟩)) ξ₂ ⟨hξ₂_mem.1.le, hξ₂_mem.2.le⟩
      have heq := m_lin_one_crit_of_wC_one hval hs havail ξ₁ ξ₂ hξ₁_Ico hξ₂_Ico hξ₁_d hξ₂_d
      linarith [hξ₁_mem.2, hξ₂_mem.1]
    calc ∑ h ∈ S, min 3 (w h)
        ≤ ∑ _h ∈ S, (1 : ℕ) := Finset.sum_le_sum fun h hh => by have := h_two h hh; omega
      _ = S.card := by simp
      _ ≤ 2 := hcard

/-- Root multiplicity bound in `[wellHctr, 0)` for `mRatio`: total truncated weight is at most `2`. -/
theorem m_lin_at_most_two_zeros {b₀ c₀ s c wA wB wC : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hne : wA ≠ 0 ∨ wB ≠ 0 ∨ wC ≠ 0)
    (S : Finset ℝ) (w : ℝ → ℕ)
    (hS_mem : ∀ h ∈ S, h ∈ Ico (wellHctr b₀ c₀ s c) 0)
    (hw_pos : ∀ h ∈ S, 1 ≤ w h ∧ ∀ j < w h, iteratedDeriv j (mRatio b₀ c₀ s c wA wB wC) h = 0) :
    ∑ h ∈ S, min 3 (w h) ≤ 2 := by
  by_cases hwC0 : wC = 0
  · by_cases hwB0 : wB = 0
    · have hwA_ne : wA ≠ 0 := by rcases hne with h | h | h <;> tauto
      have hS_empty : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro h hh
        have h0 := (hw_pos h hh).2 0 (hw_pos h hh).1
        simp only [iteratedDeriv_zero, mRatio, hwB0, hwC0, zero_mul, add_zero] at h0
        exact hwA_ne h0
      simp [hS_empty]
    · have hmono := m_lin_strict_mono_of_BC_nonpos (wA := wA) (wB := wB) (wC := wC) hval hs havail
        (by rw [hwC0, mul_zero]) (Or.inl hwB0)
      have hcard : S.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro h₁ hh₁ h₂ hh₂
        have hz1 : mRatio b₀ c₀ s c wA wB wC h₁ = 0 :=
          (hw_pos h₁ hh₁).2 0 (hw_pos h₁ hh₁).1
        have hz2 : mRatio b₀ c₀ s c wA wB wC h₂ = 0 :=
          (hw_pos h₂ hh₂).2 0 (hw_pos h₂ hh₂).1
        rcases hmono.2 with hs_mono | hs_anti
        · exact hs_mono.injOn (hS_mem h₁ hh₁) (hS_mem h₂ hh₂) (hz1.trans hz2.symm)
        · exact hs_anti.injOn (hS_mem h₁ hh₁) (hS_mem h₂ hh₂) (hz1.trans hz2.symm)
      have hw1 : ∀ h ∈ S, min 3 (w h) = 1 := by
        intro h hh
        by_contra hne1
        have h2 : 2 ≤ w h := by have := (hw_pos h hh).1; omega
        have hd0 : deriv (mRatio b₀ c₀ s c wA wB wC) h = 0 := by
          simpa [iteratedDeriv_one] using (hw_pos h hh).2 1 (by omega)
        rcases lt_or_gt_of_ne hwB0 with hBn | hBp
        · linarith [(hmono.1 h (hS_mem h hh)).1 ⟨hBn.le, hwC0.ge⟩]
        · linarith [(hmono.1 h (hS_mem h hh)).2 ⟨hBp.le, hwC0.le⟩]
      calc ∑ h ∈ S, min 3 (w h) = ∑ _h ∈ S, (1 : ℕ) := Finset.sum_congr rfl hw1
        _ = S.card := by simp
        _ ≤ 2 := hcard.trans (by decide)
  · have hscaled : ∀ h ∈ S, 1 ≤ w h ∧
        ∀ j < w h, iteratedDeriv j (mRatio b₀ c₀ s c (wA / wC) (wB / wC) 1) h = 0 := by
      intro h hh
      refine ⟨(hw_pos h hh).1, fun j hj => ?_⟩
      have heq : mRatio b₀ c₀ s c (wA / wC) (wB / wC) 1 =
          fun t => wC⁻¹ * mRatio b₀ c₀ s c wA wB wC t := by
        ext t; dsimp [mRatio]; field_simp [hwC0]
      rw [heq, iteratedDeriv_const_mul_field]
      rw [(hw_pos h hh).2 j hj, mul_zero]
    exact m_lin_at_most_two_zeros_wC_one hval hs havail S w hS_mem hscaled

/-- If `mRatio` has total truncated multiplicity `≥ 2` in `[wellHctr, 0)`, then `wC ≠ 0`,
`mRatio / wC` becomes strictly positive (and increasing) near `0`, and in the distant well
`(wA + wB * (3/2) + wC * (4/3)) / wC > 0`. -/
theorem m_lin_pos_at_bnd_of_two_zeros {b₀ c₀ s c wA wB wC : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hne : wA ≠ 0 ∨ wB ≠ 0 ∨ wC ≠ 0)
    (S : Finset ℝ) (w : ℝ → ℕ)
    (hS_mem : ∀ h ∈ S, h ∈ Ico (wellHctr b₀ c₀ s c) 0)
    (hw_pos : ∀ h ∈ S, 1 ≤ w h ∧ ∀ j < w h, iteratedDeriv j (mRatio b₀ c₀ s c wA wB wC) h = 0)
    (hsum : 2 ≤ ∑ h ∈ S, min 3 (w h)) :
    wC ≠ 0 ∧
    (∃ h_last ∈ Ico (wellHctr b₀ c₀ s c) 0, ∀ h ∈ Ioo h_last 0,
      0 < mRatio b₀ c₀ s c (wA / wC) (wB / wC) 1 h ∧
      0 < deriv (mRatio b₀ c₀ s c (wA / wC) (wB / wC) 1) h) ∧
    (s = -1 ∧ c₀ = 0 ∧ c < 0 → 0 < (wA + wB * (3 / 2) + wC * (4 / 3)) / wC) := by
  have hwC0 : wC ≠ 0 := by
    intro h0
    have hcard : S.card ≤ 1 := by
      by_cases hwB0 : wB = 0
      · have hwA_ne : wA ≠ 0 := by rcases hne with h | h | h <;> tauto
        have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun h hh => by
          have := (hw_pos h hh).2 0 (hw_pos h hh).1
          simp only [iteratedDeriv_zero, mRatio, hwB0, h0, zero_mul, add_zero] at this
          exact hwA_ne this
        simp [hSe]
      · have hmono := (m_lin_strict_mono_of_BC_nonpos (wA := wA) (wB := wB) (wC := wC) hval hs havail
          (by rw [h0, mul_zero]) (Or.inl hwB0)).2
        rw [Finset.card_le_one]
        intro h₁ hh₁ h₂ hh₂
        have hz1 : mRatio b₀ c₀ s c wA wB wC h₁ = 0 :=
          (hw_pos h₁ hh₁).2 0 (hw_pos h₁ hh₁).1
        have hz2 : mRatio b₀ c₀ s c wA wB wC h₂ = 0 :=
          (hw_pos h₂ hh₂).2 0 (hw_pos h₂ hh₂).1
        rcases hmono with hm | ha
        · exact hm.injOn (hS_mem h₁ hh₁) (hS_mem h₂ hh₂) (hz1.trans hz2.symm)
        · exact ha.injOn (hS_mem h₁ hh₁) (hS_mem h₂ hh₂) (hz1.trans hz2.symm)
    have hw_le1 : ∀ h ∈ S, min 3 (w h) ≤ 1 := by
      intro h hh
      by_contra! h2
      by_cases hwB0 : wB = 0
      · have hwA_ne : wA ≠ 0 := by rcases hne with h' | h' | h' <;> tauto
        have hz := (hw_pos h hh).2 0 (hw_pos h hh).1
        simp only [iteratedDeriv_zero, mRatio, hwB0, h0, zero_mul, add_zero] at hz
        exact hwA_ne hz
      · have hmono := (m_lin_strict_mono_of_BC_nonpos (wA := wA) (wB := wB) (wC := wC) hval hs havail
          (by rw [h0, mul_zero]) (Or.inl hwB0)).1 h (hS_mem h hh)
        have hd0 : deriv (mRatio b₀ c₀ s c wA wB wC) h = 0 := by
          simpa [iteratedDeriv_one] using (hw_pos h hh).2 1 (by omega)
        rcases lt_or_gt_of_ne hwB0 with hBn | hBp
        · linarith [hmono.1 ⟨hBn.le, h0.ge⟩]
        · linarith [hmono.2 ⟨hBp.le, h0.le⟩]
    have hle : ∑ h ∈ S, min 3 (w h) ≤ 1 :=
      (Finset.sum_le_sum hw_le1).trans (by simpa using hcard)
    omega
  let f := mRatio b₀ c₀ s c (wA / wC) (wB / wC) 1
  have hf_eq : ∀ t, f t = wC⁻¹ * mRatio b₀ c₀ s c wA wB wC t := fun t => by
    dsimp [f, mRatio]; field_simp [hwC0]
  have hf_zero : ∀ h ∈ S, f h = 0 := fun h hh => by
    have := (hw_pos h hh).2 0 (hw_pos h hh).1
    rw [iteratedDeriv_zero] at this
    rw [hf_eq, this, mul_zero]
  have h_pos_near : ∃ h_last ∈ Ico (wellHctr b₀ c₀ s c) 0,
      ∀ h ∈ Ioo h_last 0, 0 < f h ∧ 0 < deriv f h := by
    have h_crit : ∃ h_star h_last : ℝ,
        h_star ∈ Ico (wellHctr b₀ c₀ s c) 0 ∧ h_last ∈ Ico (wellHctr b₀ c₀ s c) 0 ∧
        h_star ≤ h_last ∧ deriv f h_star = 0 ∧ f h_last = 0 := by
      by_cases h_two : ∃ h₀ ∈ S, 2 ≤ min 3 (w h₀)
      · obtain ⟨h₀, hh₀, hw₀⟩ := h_two
        have hd0 : deriv f h₀ = 0 := by
          have := (hw_pos h₀ hh₀).2 1 (by omega)
          rw [iteratedDeriv_one] at this
          rw [show f = fun t => wC⁻¹ * mRatio b₀ c₀ s c wA wB wC t from funext hf_eq,
            deriv_const_mul_field, this, mul_zero]
        exact ⟨h₀, h₀, hS_mem h₀ hh₀, hS_mem h₀ hh₀, le_rfl, hd0, hf_zero h₀ hh₀⟩
      · have hS_card2 : 2 ≤ S.card := by
          have h1 : ∑ h ∈ S, min 3 (w h) ≤ S.card := by
            calc ∑ h ∈ S, min 3 (w h)
                ≤ ∑ _h ∈ S, (1 : ℕ) := Finset.sum_le_sum fun h hh => by
                  by_contra! hgt; exact h_two ⟨h, hh, by omega⟩
              _ = S.card := by simp
          omega
        have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
        let h_last := S.max' hS_ne
        have hh_last : h_last ∈ S := Finset.max'_mem S hS_ne
        have h_exists_lt : ∃ h₁ ∈ S, h₁ < h_last := by
          by_contra! hall
          have hSub : S ⊆ {h_last} := fun x hx =>
            Finset.mem_singleton.mpr (le_antisymm (Finset.le_max' S x hx) (hall x hx))
          have hle1 : S.card ≤ 1 := (Finset.card_le_card hSub).trans (by simp)
          omega
        obtain ⟨h₁, hh₁, h1_lt⟩ := h_exists_lt
        have h_mem_Ico : ∀ t ∈ Icc h₁ h_last, t ∈ Ico (wellHctr b₀ c₀ s c) 0 := fun t ht =>
          ⟨(hS_mem h₁ hh₁).1.trans ht.1, ht.2.trans_lt (hS_mem h_last hh_last).2⟩
        obtain ⟨h_star, hstar_mem, hstar_d⟩ := exists_deriv_eq_zero (f := f) h1_lt
          (fun t ht => (mRatio_analyticAt hval hs havail (h_mem_Ico t ht)).continuousAt.continuousWithinAt)
          (by rw [hf_zero h₁ hh₁, hf_zero h_last hh_last])
        exact ⟨h_star, h_last, h_mem_Ico h_star ⟨hstar_mem.1.le, hstar_mem.2.le⟩,
          hS_mem h_last hh_last, hstar_mem.2.le, hstar_d, hf_zero h_last hh_last⟩
    obtain ⟨h_star, h_last, hstar_Ico, hlast_Ico, h_le, hd_star, hf_last⟩ := h_crit
    obtain ⟨_, hg_anti⟩ := deriv_div_xi_neg (wA := wA / wC) (wB := wB / wC) hval hs havail
    have hd_pos : ∀ h ∈ Ioo h_star 0, 0 < deriv f h := by
      intro h hh
      have hh_Ico : h ∈ Ico (wellHctr b₀ c₀ s c) 0 := ⟨hstar_Ico.1.trans hh.1.le, hh.2⟩
      have hg_lt := hg_anti hstar_Ico hh_Ico hh.1
      change deriv f h / deriv (wellXi b₀ c₀ s c) h <
        deriv f h_star / deriv (wellXi b₀ c₀ s c) h_star at hg_lt
      rw [hd_star, zero_div] at hg_lt
      have hdξ := (well_prop_curvature hval hs havail hh_Ico).2.2.2.2.1
      have heq_d : deriv f h =
          (deriv f h / deriv (wellXi b₀ c₀ s c) h) * deriv (wellXi b₀ c₀ s c) h :=
        (div_mul_cancel₀ _ hdξ.ne).symm
      rw [heq_d]
      exact mul_pos_of_neg_of_neg hg_lt hdξ
    have hmono : StrictMonoOn f (Ico h_last 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
        (fun h hh => (mRatio_analyticAt hval hs havail ⟨hlast_Ico.1.trans hh.1, hh.2⟩).continuousAt.continuousWithinAt)
        fun h hh => ?_
      rw [interior_Ico] at hh
      exact hd_pos h ⟨h_le.trans_lt hh.1, hh.2⟩
    refine ⟨h_last, hlast_Ico, fun h hh => ⟨?_, hd_pos h ⟨h_le.trans_lt hh.1, hh.2⟩⟩⟩
    simpa [hf_last] using hmono ⟨le_rfl, hlast_Ico.2⟩ ⟨hh.1.le, hh.2⟩ hh.1
  refine ⟨hwC0, h_pos_near, fun hdist => ?_⟩
  obtain ⟨h_last, hlast_Ico, hpos⟩ := h_pos_near
  have hmid : h_last / 2 ∈ Ioo h_last 0 := ⟨by linarith [hlast_Ico.2], by linarith [hlast_Ico.2]⟩
  have h_pos_mid : 0 < f (h_last / 2) := (hpos _ hmid).1
  obtain ⟨_, _, _, _, hxi_tend, _⟩ := wellJ_bnd_tendsto hval hs havail
  obtain ⟨_, hξ_d, hη_d⟩ := well_distant_limits hval hs havail hdist
  rw [hξ_d] at hxi_tend
  have hf_tend : Tendsto f (𝓝[<] 0) (𝓝 ((wA + wB * (3 / 2) + wC * (4 / 3)) / wC)) := by
    have heq_lim : (wA + wB * (3 / 2) + wC * (4 / 3)) / wC =
        wA / wC + (wB / wC) * (3 / 2) + 1 * (4 / 3) := by field_simp [hwC0]
    rw [heq_lim]
    exact (tendsto_const_nhds.add (hxi_tend.const_mul (wB / wC))).add (hη_d.const_mul 1)
  have h_ev : ∀ᶠ h in 𝓝[<] (0 : ℝ), f (h_last / 2) ≤ f h := by
    filter_upwards [Ioo_mem_nhdsLT hmid.2] with h hh
    have hf_mono : StrictMonoOn f (Ico (h_last / 2) 0) :=
      strictMonoOn_of_deriv_pos (convex_Ico _ _)
        (fun t ht => (mRatio_analyticAt hval hs havail
          ⟨hlast_Ico.1.trans (by linarith [hlast_Ico.2, ht.1]), ht.2⟩).continuousAt.continuousWithinAt)
        fun t ht => by
          rw [interior_Ico] at ht
          exact (hpos t ⟨hmid.1.trans ht.1, ht.2⟩).2
    exact (hf_mono ⟨le_rfl, hmid.2⟩ ⟨hh.1.le, hh.2⟩ hh.1).le
  exact h_pos_mid.trans_le (ge_of_tendsto hf_tend h_ev)

/-- Secant construction through any two energies `h₁ < h₂` in `(wellHctr, 0)`: yields `(wA, wB, 1)`
such that `mRatio` has two simple zeros `h₁, h₂` with `deriv < 0` at `h₁` and `0 < deriv` at `h₂`. -/
theorem m_lin_secant_two_simple_zeros {b₀ c₀ s c h₁ h₂ : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hh₁ : h₁ ∈ Ioo (wellHctr b₀ c₀ s c) 0)
    (hh₂ : h₂ ∈ Ioo (wellHctr b₀ c₀ s c) 0) (hlt : h₁ < h₂) :
    ∃ wA wB : ℝ,
      mRatio b₀ c₀ s c wA wB 1 h₁ = 0 ∧
      mRatio b₀ c₀ s c wA wB 1 h₂ = 0 ∧
      deriv (mRatio b₀ c₀ s c wA wB 1) h₁ < 0 ∧
      0 < deriv (mRatio b₀ c₀ s c wA wB 1) h₂ := by
  have hanti_ξ := wellXi_strictAntiOn hval hs havail
  have hξ_lt : wellXi b₀ c₀ s c h₂ < wellXi b₀ c₀ s c h₁ :=
    hanti_ξ ⟨hh₁.1.le, hh₁.2⟩ ⟨hh₂.1.le, hh₂.2⟩ hlt
  have hξ_diff : wellXi b₀ c₀ s c h₂ - wellXi b₀ c₀ s c h₁ ≠ 0 := by linarith
  let wB : ℝ := -(wellEta b₀ c₀ s c h₂ - wellEta b₀ c₀ s c h₁) /
    (wellXi b₀ c₀ s c h₂ - wellXi b₀ c₀ s c h₁)
  let wA : ℝ := -(wellEta b₀ c₀ s c h₁ + wB * wellXi b₀ c₀ s c h₁)
  let f := mRatio b₀ c₀ s c wA wB 1
  have hf1 : f h₁ = 0 := by dsimp [f, mRatio, wA]; ring
  have hf2 : f h₂ = 0 := by
    dsimp [f, mRatio, wA, wB]
    field_simp [hξ_diff]; ring
  have h_mem_Ico : ∀ t ∈ Icc h₁ h₂, t ∈ Ico (wellHctr b₀ c₀ s c) 0 := fun t ht =>
    ⟨hh₁.1.le.trans ht.1, ht.2.trans_lt hh₂.2⟩
  obtain ⟨h_star, hstar_mem, hstar_d⟩ := exists_deriv_eq_zero (f := f) hlt
    (fun t ht => (mRatio_analyticAt hval hs havail (h_mem_Ico t ht)).continuousAt.continuousWithinAt)
    (by rw [hf1, hf2])
  obtain ⟨_, hg_anti⟩ := deriv_div_xi_neg (wA := wA) (wB := wB) hval hs havail
  have hstar_Ico := h_mem_Ico h_star ⟨hstar_mem.1.le, hstar_mem.2.le⟩
  change deriv f h_star = 0 at hstar_d
  have hg1 : 0 < deriv f h₁ / deriv (wellXi b₀ c₀ s c) h₁ := by
    have := hg_anti ⟨hh₁.1.le, hh₁.2⟩ hstar_Ico hstar_mem.1
    dsimp only at this
    change deriv f h_star / deriv (wellXi b₀ c₀ s c) h_star <
      deriv f h₁ / deriv (wellXi b₀ c₀ s c) h₁ at this
    rwa [hstar_d, zero_div] at this
  have hg2 : deriv f h₂ / deriv (wellXi b₀ c₀ s c) h₂ < 0 := by
    have := hg_anti hstar_Ico ⟨hh₂.1.le, hh₂.2⟩ hstar_mem.2
    dsimp only at this
    change deriv f h₂ / deriv (wellXi b₀ c₀ s c) h₂ <
      deriv f h_star / deriv (wellXi b₀ c₀ s c) h_star at this
    rwa [hstar_d, zero_div] at this
  have hdξ1 := (well_prop_curvature hval hs havail ⟨hh₁.1.le, hh₁.2⟩).2.2.2.2.1
  have hdξ2 := (well_prop_curvature hval hs havail ⟨hh₂.1.le, hh₂.2⟩).2.2.2.2.1
  have hd1 : deriv f h₁ < 0 := by
    rw [← div_mul_cancel₀ (deriv f h₁) hdξ1.ne]
    exact mul_neg_of_pos_of_neg hg1 hdξ1
  have hd2 : 0 < deriv f h₂ := by
    rw [← div_mul_cancel₀ (deriv f h₂) hdξ2.ne]
    exact mul_pos_of_neg_of_neg hg2 hdξ2
  exact ⟨wA, wB, hf1, hf2, hd1, hd2⟩

end MRatio

/-! ## Section 3: Smooth Parametric Hadamard Division (`(⊤ : ℕ∞)`) -/

section Hadamard

/-- Parametric Hadamard division lemma: if `Φ : E × ℝ → ℝ` is `C^∞` on `U ×ˢ Metric.ball 0 r`
(`U` open, `r > 0`) and vanishes at `t = 0`, then `Ψ(x, t) = ∫_{s ∈ (0,1]} ∂_t Φ(x, s t) ds`
is `C^∞` on `U ×ˢ Metric.ball 0 r`, satisfies `Φ(x, t) = t * Ψ(x, t)`, and
`Ψ(x, 0) = deriv (fun u => Φ(x, u)) 0`. -/
theorem hadamard_div_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {r : ℝ} (hr : 0 < r) (Φ : E × ℝ → ℝ)
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ (U ×ˢ Metric.ball 0 r))
    (hzero : ∀ x ∈ U, Φ (x, 0) = 0) :
    ∃ Ψ : E × ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) Ψ (U ×ˢ Metric.ball 0 r) ∧
      (∀ x ∈ U, ∀ t ∈ Metric.ball 0 r, Φ (x, t) = t * Ψ (x, t)) ∧
      (∀ x ∈ U, Ψ (x, 0) = deriv (fun u => Φ (x, u)) 0) := by
  let dΦ : E × ℝ → ℝ := fun q => fderiv ℝ (fun t => Φ (q.1, t)) q.2 1
  let Ψ : E × ℝ → ℝ := fun q => ∫ s in Ioc (0 : ℝ) 1, dΦ (q.1, s * q.2)
  have hopen : IsOpen (U ×ˢ Metric.ball (0 : ℝ) r) := hU.prod Metric.isOpen_ball
  have hfderiv_clm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : E × ℝ => fderiv ℝ (fun t => Φ (q.1, t)) q.2) (U ×ˢ Metric.ball 0 r) :=
    ContDiffOn.fderiv_right (f := fun x t => Φ (x, t)) Metric.isOpen_ball
      (hΦ.congr fun ⟨_, _⟩ _ => rfl)
  have hfderiv : ContDiffOn ℝ (⊤ : ℕ∞) dΦ (U ×ˢ Metric.ball 0 r) :=
    hfderiv_clm.clm_apply contDiffOn_const
  have hkern : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry fun (q : E × ℝ) (s : ℝ) => dΦ (q.1, s * q.2))
      ((U ×ˢ Metric.ball 0 r) ×ˢ Icc (0 : ℝ) 1) := by
    refine hfderiv.comp (by fun_prop) ?_
    rintro ⟨⟨x, t⟩, s⟩ ⟨⟨hx, ht⟩, hs⟩
    refine ⟨hx, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht ⊢
    rw [abs_mul, abs_of_nonneg hs.1]
    calc s * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg t)
      _ = |t| := one_mul _
      _ < r := ht
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ (U ×ˢ Metric.ball 0 r) :=
    ContDiffOn.parametric_integral hopen isCompact_Icc Ioc_subset_Icc_self hkern
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have h_eq : ∀ x ∈ U, ∀ t ∈ Metric.ball 0 r, Φ (x, t) = t * Ψ (x, t) := by
    intro x hx t ht
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (x, s * t) ∈ U ×ˢ Metric.ball 0 r := by
      intro s hs
      refine ⟨hx, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht ⊢
      rw [abs_mul, abs_of_nonneg hs.1]
      calc s * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg t)
        _ = |t| := one_mul _
        _ < r := ht
    have hder : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun τ => Φ (x, τ * t)) (t * dΦ (x, s * t)) s := by
      intro s hs
      have hΦ_at : DifferentiableAt ℝ Φ (x, s * t) :=
        ((hΦ.contDiffAt (hopen.mem_nhds (hmem s hs))).differentiableAt (by simp))
      have hlin_u : HasDerivAt (fun u : ℝ => (x, u)) ((0 : E), (1 : ℝ)) (s * t) :=
        (hasDerivAt_const (s * t) x).prodMk (hasDerivAt_id (s * t))
      have hcomp_u := hΦ_at.hasFDerivAt.comp_hasDerivAt (s * t) hlin_u
      have hslice : HasDerivAt (fun u : ℝ => Φ (x, u)) (dΦ (x, s * t)) (s * t) := by
        have hd_u : DifferentiableAt ℝ (fun u : ℝ => Φ (x, u)) (s * t) := hcomp_u.differentiableAt
        have hd_eq : dΦ (x, s * t) = deriv (fun u : ℝ => Φ (x, u)) (s * t) := by
          dsimp [dΦ]
          change (fderiv ℝ (fun u : ℝ => Φ (x, u)) (s * t)) 1 = _
          rw [hd_u.hasDerivAt.hasFDerivAt.fderiv]
          simp
        rw [hd_eq]
        exact hd_u.hasDerivAt
      have hm : HasDerivAt (fun τ : ℝ => τ * t) t s := by
        simpa using (hasDerivAt_id s).mul_const t
      have hres := (hslice.comp s hm).congr_deriv (mul_comm _ _)
      exact hres.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hint : IntervalIntegrable (fun s => t * dΦ (x, s * t)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      intro s hs
      exact ((hfderiv.continuousOn.comp
        ((continuous_const.prodMk (continuous_id.mul continuous_const)).continuousOn)
        (fun τ hτ => hmem τ hτ) s hs).const_mul t)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hder s (by simpa [uIcc_of_le zero_le_one] using hs)) hint
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one] at hftc
    simp only [one_mul, zero_mul, hzero x hx, sub_zero] at hftc
    exact hftc.symm
  have hΨ_zero : ∀ x ∈ U, Ψ (x, 0) = deriv (fun u => Φ (x, u)) 0 := by
    intro x hx
    have hmem0 : (x, (0 : ℝ)) ∈ U ×ˢ Metric.ball 0 r := ⟨hx, Metric.mem_ball_self hr⟩
    have hΦ_at : DifferentiableAt ℝ Φ (x, (0 : ℝ)) :=
      (hΦ.contDiffAt (hopen.mem_nhds hmem0)).differentiableAt (by simp)
    have hlin0 : HasDerivAt (fun u : ℝ => (x, u)) ((0 : E), (1 : ℝ)) 0 :=
      (hasDerivAt_const 0 x).prodMk (hasDerivAt_id 0)
    have hd0 : DifferentiableAt ℝ (fun u : ℝ => Φ (x, u)) 0 :=
      (hΦ_at.hasFDerivAt.comp_hasDerivAt 0 hlin0).differentiableAt
    dsimp [Ψ, dΦ]
    simp only [mul_zero]
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_mul,
      hd0.hasDerivAt.hasFDerivAt.fderiv]
    simp
  exact ⟨Ψ, hΨ_cd, h_eq, hΨ_zero⟩

/-- Double Hadamard division in `(μ, u)`: factors out `μ * u` cleanly as a `C^∞` quotient. -/
theorem hadamard_double_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {r_μ r_u : ℝ} (hμ : 0 < r_μ) (hu : 0 < r_u)
    (Φ : E × ℝ × ℝ → ℝ)
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ (U ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball 0 r_u)))
    (hzero_μ : ∀ x ∈ U, ∀ u ∈ Metric.ball 0 r_u, Φ (x, 0, u) = 0)
    (hzero_u : ∀ x ∈ U, ∀ μ ∈ Metric.ball 0 r_μ, Φ (x, μ, 0) = 0) :
    ∃ Q : E × ℝ × ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) Q (U ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball 0 r_u)) ∧
      (∀ x ∈ U, ∀ μ ∈ Metric.ball 0 r_μ, ∀ u ∈ Metric.ball 0 r_u,
        Φ (x, μ, u) = μ * u * Q (x, μ, u)) ∧
      (∀ x ∈ U, ∀ u ∈ Metric.ball 0 r_u,
        u * Q (x, 0, u) = deriv (fun μ' => Φ (x, μ', u)) 0) := by
  let Φ₁ : (E × ℝ) × ℝ → ℝ := fun q => Φ (q.1.1, q.2, q.1.2)
  have hU₁ : IsOpen (U ×ˢ Metric.ball (0 : ℝ) r_u) := hU.prod Metric.isOpen_ball
  have hΦ₁ : ContDiffOn ℝ (⊤ : ℕ∞) Φ₁ ((U ×ˢ Metric.ball 0 r_u) ×ˢ Metric.ball 0 r_μ) :=
    hΦ.comp (by fun_prop) fun ⟨⟨x, u⟩, μ⟩ ⟨⟨hx, htu⟩, htμ⟩ => ⟨hx, htμ, htu⟩
  obtain ⟨Ψ₁, hΨ₁_cd, hΨ₁_eq, hΨ₁_zero⟩ := hadamard_div_param hU₁ hμ Φ₁ hΦ₁
    (fun ⟨x, u⟩ ⟨hx, htu⟩ => hzero_μ x hx u htu)
  let Φ₂ : (E × ℝ) × ℝ → ℝ := fun q => Ψ₁ ((q.1.1, q.2), q.1.2)
  have hU₂ : IsOpen (U ×ˢ Metric.ball (0 : ℝ) r_μ) := hU.prod Metric.isOpen_ball
  have hΦ₂ : ContDiffOn ℝ (⊤ : ℕ∞) Φ₂ ((U ×ˢ Metric.ball 0 r_μ) ×ˢ Metric.ball 0 r_u) :=
    hΨ₁_cd.comp (by fun_prop) fun ⟨⟨x, μ⟩, u⟩ ⟨⟨hx, htμ⟩, htu⟩ => ⟨⟨hx, htu⟩, htμ⟩
  have hzero₂ : ∀ q ∈ U ×ˢ Metric.ball (0 : ℝ) r_μ, Φ₂ (q, 0) = 0 := by
    rintro ⟨x, μ⟩ ⟨hx, htμ⟩
    dsimp [Φ₂]
    by_cases hμ0 : μ = 0
    · rw [hμ0, hΨ₁_zero (x, 0) ⟨hx, Metric.mem_ball_self hu⟩]
      have hev : (fun μ' : ℝ => Φ₁ ((x, 0), μ')) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hμ] with μ' hμ'
        exact hzero_u x hx μ' hμ'
      rw [hev.deriv_eq, deriv_const]
    · have := hΨ₁_eq (x, 0) ⟨hx, Metric.mem_ball_self hu⟩ μ htμ
      dsimp [Φ₁] at this
      rw [hzero_u x hx μ htμ] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hμ0
  obtain ⟨Q₀, hQ₀_cd, hQ₀_eq, _⟩ := hadamard_div_param hU₂ hu Φ₂ hΦ₂ hzero₂
  let Q : E × ℝ × ℝ → ℝ := fun q => Q₀ ((q.1, q.2.1), q.2.2)
  have hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Q (U ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball 0 r_u)) :=
    hQ₀_cd.comp (by fun_prop) fun ⟨x, μ, u⟩ ⟨hx, hμ', hu'⟩ => ⟨⟨hx, hμ'⟩, hu'⟩
  refine ⟨Q, hQ_cd, fun x hx μ htμ u htu => ?_, fun x hx u htu => ?_⟩
  · have h1 := hΨ₁_eq (x, u) ⟨hx, htu⟩ μ htμ
    have h2 := hQ₀_eq (x, μ) ⟨hx, htμ⟩ u htu
    dsimp [Φ₁] at h1
    dsimp [Φ₂] at h2
    dsimp [Q]
    rw [h1, h2]; ring
  · have h1 := hΨ₁_zero (x, u) ⟨hx, htu⟩
    have h2 := hQ₀_eq (x, 0) ⟨hx, Metric.mem_ball_self hμ⟩ u htu
    dsimp [Φ₂] at h2
    dsimp [Φ₁] at h1
    dsimp [Q]
    rw [← h2, h1]

end Hadamard

/-! ## Section 4a: Smooth Return Maps Below Boundary (`Q_reg`) -/

section SmoothReturn

/-- If `lp.A = 0`, `lp.B = 0`, and `lp.C = 0`, no periodic orbit on side `lp.s` is a limit cycle. -/
lemma not_isLimitCycle_of_ABC_zero (lp : LienardParams)
    (hA : lp.A = 0) (hB : lp.B = 0) (hC : lp.C = 0)
    {Γ : Set (ℝ × ℝ)} (hside : ∀ q ∈ Γ, 0 < lp.s * q.1) :
    ¬ IsLimitCycle (normalField lp.toNormalParams) Γ := by
  have hα : lp.α = 0 := by
    have h : lp.δ * lp.α = 0 := hA
    exact (mul_eq_zero.mp h).resolve_left lp.hδ_pos.ne'
  have hβ : lp.β = 0 := by
    have h : lp.s * lp.β / lp.δ = 0 := hB
    have h1 : lp.s * lp.β = 0 := by rwa [div_eq_zero_iff, or_iff_left lp.hδ_pos.ne'] at h
    have hs_ne : lp.s ≠ 0 := by rcases lp.hs with r | r <;> simp [r]
    exact (mul_eq_zero.mp h1).resolve_left hs_ne
  have hγ : lp.γ_coeff = 0 := by
    have h1 : (2 - lp.k) * (lp.s * lp.δ ^ 3 * lp.d) = 0 := hC
    have h2 : lp.s * lp.δ ^ 3 * ((2 - lp.k) * lp.d) = 0 := by linarith only [h1]
    have hne : lp.s * lp.δ ^ 3 ≠ 0 := by
      have hs_ne : lp.s ≠ 0 := by rcases lp.hs with r | r <;> simp [r]
      exact mul_ne_zero hs_ne (pow_ne_zero 3 lp.hδ_pos.ne')
    exact (mul_eq_zero.mp h2).resolve_left hne
  exact lp.not_isLimitCycle_of_G_zero hα hβ hγ hside

/-- Normalize `(A, B, C) ∈ ℝ³` to `(μ, w)` with `0 ≤ μ`, `‖w‖ = 1`, `(A, B, C) = μ • w`. -/
noncomputable def truncWeight (A B C : ℝ) : ℝ × (ℝ × ℝ × ℝ) :=
  let v : ℝ × ℝ × ℝ := (A, B, C)
  if v = 0 then (0, (1, 0, 0)) else (‖v‖, ‖v‖⁻¹ • v)

lemma truncWeight_spec (A B C : ℝ) :
    let (μ, w) := truncWeight A B C
    0 ≤ μ ∧ (μ = 0 ↔ A = 0 ∧ B = 0 ∧ C = 0) ∧
    w ∈ Metric.sphere (0 : ℝ × ℝ × ℝ) 1 ∧
    A = μ * w.1 ∧ B = μ * w.2.1 ∧ C = μ * w.2.2 ∧
    μ ≤ |A| + |B| + |C| := by
  dsimp [truncWeight]
  set v : ℝ × ℝ × ℝ := (A, B, C)
  by_cases hv : v = 0
  · simp only [hv, ↓reduceIte, mem_sphere_iff_norm, sub_zero]
    have hABC : A = 0 ∧ B = 0 ∧ C = 0 := by
      simpa [v, Prod.ext_iff] using hv
    refine ⟨le_rfl, ⟨fun _ => hABC, fun _ => by simp⟩, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [Prod.norm_def]
    · simp [hABC.1]
    · simp [hABC.2.1]
    · simp [hABC.2.2]
    · positivity
  · simp only [hv, ↓reduceIte, mem_sphere_iff_norm, sub_zero]
    have hnpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hw_norm : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), inv_mul_cancel₀ hnpos.ne']
    have hsm : ‖v‖ • (‖v‖⁻¹ • v) = v := by rw [smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul]
    have hA : A = ‖v‖ * (‖v‖⁻¹ • v).1 := by
      simpa [v] using congrArg Prod.fst hsm.symm
    have hB : B = ‖v‖ * (‖v‖⁻¹ • v).2.1 := by
      simpa [v] using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hsm.symm
    have hC : C = ‖v‖ * (‖v‖⁻¹ • v).2.2 := by
      simpa [v] using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hsm.symm
    have hle : ‖v‖ ≤ |A| + |B| + |C| := by
      rw [show ‖v‖ = max |A| (max |B| |C|) by simp [v, Prod.norm_def, Real.norm_eq_abs]]
      exact max_le (by linarith [abs_nonneg B, abs_nonneg C])
        (max_le (by linarith [abs_nonneg A, abs_nonneg C]) (by linarith [abs_nonneg A, abs_nonneg B]))
    exact ⟨hnpos.le, ⟨fun h => absurd h hnpos.ne', fun ⟨h1, h2, h3⟩ => by
        exact absurd (by simp [v, h1, h2, h3]) hv⟩,
      hw_norm, hA, hB, hC, hle⟩

/-- Parameter vector `![k, σR, b_s, c_s, D, AD]` of the Liénard potential `U`. -/
abbrev FParam := Fin 6 → ℝ

noncomputable def U_fam (fp : FParam) (q : ℝ) : ℝ :=
  fp 1 + fp 2 * q + fp 3 * q ^ 2 - fp 5 / q - fp 4 ^ 2 / q ^ 2

noncomputable def F_fam (fp : FParam) (z : ℝ) : ℝ :=
  z * U_fam fp (z ^ fp 0)

noncomputable def G_fam (k : ℝ) (w : ℝ × ℝ × ℝ) (μ z : ℝ) : ℝ :=
  μ * (w.1 + w.2.1 * z ^ k + w.2.2 / z ^ k)

noncomputable def lpToFParam (lp : LienardParams) : FParam :=
  ![lp.k, lp.σ * lp.R, lp.b_s, lp.c_s, lp.D, lp.A * lp.D]

noncomputable def baseFParam (b₀ c₀ s c : ℝ) : FParam :=
  if s = -1 ∧ c₀ = 0 ∧ c < 0 then ![2, 0, 2, -1, 0, 0] else ![2, 1, s * b₀, c₀, 0, 0]

lemma lpToFParam_eq (lp : LienardParams) (w : ℝ × ℝ × ℝ) (μ : ℝ)
    (hA : lp.A = μ * w.1) (hB : lp.B = μ * w.2.1) (hC : lp.C = μ * w.2.2) (z : ℝ) :
    U_fam (lpToFParam lp) z = lp.U z ∧
    F_fam (lpToFParam lp) z = lp.F z ∧
    G_fam (lpToFParam lp 0) w μ z = lp.G z := by
  have hU : U_fam (lpToFParam lp) z = lp.U z := by
    simp [U_fam, lpToFParam, LienardParams.U]
  have hF : F_fam (lpToFParam lp) z = lp.F z := by
    dsimp [F_fam, LienardParams.F]
    rw [show lpToFParam lp 0 = lp.k from rfl]
    exact congrArg (z * ·) (by simp [U_fam, lpToFParam, LienardParams.U])
  have hG : G_fam (lpToFParam lp 0) w μ z = lp.G z := by
    simp [G_fam, lpToFParam, LienardParams.G]
    rw [hA, hB, hC]; ring
  exact ⟨hU, hF, hG⟩

private lemma fparam_coord_contDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 6) : ContDiff ℝ (⊤ : ℕ∞) (fun p : FParam × E => p.1 i) :=
  (contDiff_apply ℝ (fun _ : Fin 6 => ℝ) i : ContDiff ℝ (⊤ : ℕ∞) (fun fp : FParam => fp i)).comp contDiff_fst

lemma U_fam_contDiffOn :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × ℝ => U_fam p.1 p.2) {p | p.2 ≠ 0} := by
  unfold U_fam
  have hc1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × ℝ => p.1 1) {p | p.2 ≠ 0} :=
    (fparam_coord_contDiff (E := ℝ) 1).contDiffOn
  have hc2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × ℝ => p.1 2) {p | p.2 ≠ 0} :=
    (fparam_coord_contDiff (E := ℝ) 2).contDiffOn
  have hc3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × ℝ => p.1 3) {p | p.2 ≠ 0} :=
    (fparam_coord_contDiff (E := ℝ) 3).contDiffOn
  have hc4 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × ℝ => p.1 4) {p | p.2 ≠ 0} :=
    (fparam_coord_contDiff (E := ℝ) 4).contDiffOn
  have hc5 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × ℝ => p.1 5) {p | p.2 ≠ 0} :=
    (fparam_coord_contDiff (E := ℝ) 5).contDiffOn
  exact (((hc1.add (hc2.mul contDiffOn_snd)).add (hc3.mul (contDiffOn_snd.pow 2))).sub
    (hc5.div contDiffOn_snd fun _ hp => hp)).sub
    ((hc4.pow 2).div (contDiffOn_snd.pow 2) fun _ hp => pow_ne_zero 2 hp)

lemma F_fam_contDiffOn :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × ℝ => F_fam p.1 p.2) {p | 0 < p.2} := by
  unfold F_fam
  have hpow : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × ℝ => p.2 ^ p.1 0) {p | 0 < p.2} := fun _ hp =>
    ((contDiffAt_snd).rpow ((fparam_coord_contDiff (E := ℝ) 0).contDiffAt) hp.ne').contDiffWithinAt
  have hU_comp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : FParam × ℝ => U_fam p.1 (p.2 ^ p.1 0)) {p | 0 < p.2} := by
    unfold U_fam
    have hc1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × ℝ => p.1 1) {p | 0 < p.2} :=
      (fparam_coord_contDiff (E := ℝ) 1).contDiffOn
    have hc2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × ℝ => p.1 2) {p | 0 < p.2} :=
      (fparam_coord_contDiff (E := ℝ) 2).contDiffOn
    have hc3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × ℝ => p.1 3) {p | 0 < p.2} :=
      (fparam_coord_contDiff (E := ℝ) 3).contDiffOn
    have hc4 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × ℝ => p.1 4) {p | 0 < p.2} :=
      (fparam_coord_contDiff (E := ℝ) 4).contDiffOn
    have hc5 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × ℝ => p.1 5) {p | 0 < p.2} :=
      (fparam_coord_contDiff (E := ℝ) 5).contDiffOn
    exact (((hc1.add (hc2.mul hpow)).add (hc3.mul (hpow.pow 2))).sub
      (hc5.div hpow fun _ hp => (Real.rpow_pos_of_pos hp _).ne')).sub
      ((hc4.pow 2).div (hpow.pow 2) fun _ hp => pow_ne_zero 2 (Real.rpow_pos_of_pos hp _).ne')
  exact contDiffOn_snd.mul hU_comp

lemma G_fam_contDiffOn :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : FParam × (ℝ × ℝ × ℝ) × ℝ × ℝ => G_fam (p.1 0) p.2.1 p.2.2.1 p.2.2.2)
      {p | 0 < p.2.2.2} := by
  unfold G_fam
  have hpow : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : FParam × (ℝ × ℝ × ℝ) × ℝ × ℝ => p.2.2.2 ^ (p.1 0)) {p | 0 < p.2.2.2} := fun x hx =>
    ((contDiffAt_snd.snd.snd).rpow
      ((fparam_coord_contDiff (E := (ℝ × ℝ × ℝ) × ℝ × ℝ) 0).contDiffAt (x := x)) hx.ne').contDiffWithinAt
  have hw1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × (ℝ × ℝ × ℝ) × ℝ × ℝ => p.2.1.1) {p | 0 < p.2.2.2} :=
    contDiff_snd.fst.fst.contDiffOn
  have hw2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × (ℝ × ℝ × ℝ) × ℝ × ℝ => p.2.1.2.1) {p | 0 < p.2.2.2} :=
    contDiff_snd.fst.snd.fst.contDiffOn
  have hw3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × (ℝ × ℝ × ℝ) × ℝ × ℝ => p.2.1.2.2) {p | 0 < p.2.2.2} :=
    contDiff_snd.fst.snd.snd.contDiffOn
  have hmu : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × (ℝ × ℝ × ℝ) × ℝ × ℝ => p.2.2.1) {p | 0 < p.2.2.2} :=
    contDiff_snd.snd.fst.contDiffOn
  exact hmu.mul ((hw1.add (hw2.mul hpow)).add
    (hw3.div hpow fun _ hp => (Real.rpow_pos_of_pos hp _).ne'))

private lemma np_comp_dist (p q : NormalParams) :
    |p.k - q.k| ≤ dist p q ∧ |p.ρ - q.ρ| ≤ dist p q ∧ |p.b - q.b| ≤ dist p q ∧
    |p.c - q.c| ≤ dist p q ∧ |p.d - q.d| ≤ dist p q ∧ |p.α - q.α| ≤ dist p q ∧
    |p.β - q.β| ≤ dist p q := by
  have h : ∀ i : Fin 7, |NormalParams.toFin p i - NormalParams.toFin q i| ≤ dist p q := fun i => by
    have heq : NormalParams.toFin p i - NormalParams.toFin q i = NormalParams.toFin (p - q) i := by
      rw [map_sub]; rfl
    rw [heq, dist_eq_norm]
    exact norm_le_pi_norm (NormalParams.toFin (p - q)) i
  exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩

private lemma lpToFParam_close_dist {b₀ c₀ s c : ℝ} (hc0_eq : c₀ = 0 → b₀ = -2)
    (hs : s = 1 ∨ s = -1) (hdist : s = -1 ∧ c₀ = 0 ∧ c < 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ (p : NormalParams) (hk : 0 < p.k),
      dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r → p.c < 0 →
      dist (lpToFParam (wellLienard c₀ s hs p hk)) (baseFParam b₀ c₀ s c) < ε := by
  let δ := min (ε / 8) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  let r := min (δ / 4) (δ ^ 2 / 16)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hb0 : b₀ = -2 := hc0_eq hdist.2.1
  refine ⟨r, hr, fun p hk hp hcp => ?_⟩
  let p₀ : NormalParams := ⟨2, 1, b₀, c₀, 0, 0, 0⟩
  have hcomp := np_comp_dist p p₀
  have hr_d : r ≤ δ / 4 := min_le_left _ _
  have hr_d2 : r ≤ δ ^ 2 / 16 := min_le_right _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδe : δ ≤ ε / 8 := min_le_left _ _
  have hr_lt_d : r < δ := lt_of_le_of_lt hr_d (by linarith only [hδ])
  have hk_lt : |p.k - 2| < δ := hcomp.1.trans_lt (hp.trans hr_lt_d)
  have hρ_lt : |p.ρ - 1| < δ := hcomp.2.1.trans_lt (hp.trans hr_lt_d)
  have hb_lt : |p.b - b₀| < δ := hcomp.2.2.1.trans_lt (hp.trans hr_lt_d)
  have hc_pc : |p.c| < r := by simpa [p₀, hdist.2.1] using hcomp.2.2.2.1.trans_lt hp
  have hd_lt : |p.d| < δ := by simpa [p₀] using hcomp.2.2.2.2.1.trans_lt (hp.trans hr_lt_d)
  have hα_lt : |p.α| < δ := by simpa [p₀] using hcomp.2.2.2.2.2.1.trans_lt (hp.trans hr_lt_d)
  have hβ_lt : |p.β| < δ := by simpa [p₀] using hcomp.2.2.2.2.2.2.trans_lt (hp.trans hr_lt_d)
  have hdist_p : s = -1 ∧ c₀ = 0 ∧ p.c < 0 := ⟨hdist.1, hdist.2.1, hcp⟩
  set lp := wellLienard c₀ s hs p hk
  have hσ_eq : lp.σ = -p.c := wellLienard_sigma_dist hdist_p
  have hδ_eq : lp.δ = Real.sqrt (-p.c) := by simp [lp, wellLienard, wellDelta, hdist_p]
  have hδ_le1 : lp.δ ≤ 1 := by
    rw [hδ_eq]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [abs_of_neg hcp] at hc_pc
    nlinarith only [hc_pc, hr_d2, hδ1, hδ]
  have hR_le3 : |lp.R| ≤ 3 := by
    have hρ2 : |p.ρ| ≤ 2 := by
      rw [abs_le]
      have h1 := abs_lt.mp hρ_lt
      exact ⟨by linarith only [h1.1, hδ1], by linarith only [h1.2, hδ1]⟩
    dsimp [LienardParams.R, lp, wellLienard]
    calc |p.ρ - p.β * p.d| ≤ |p.ρ| + |p.β * p.d| := abs_sub _ _
      _ = |p.ρ| + |p.β| * |p.d| := by rw [abs_mul]
      _ ≤ 2 + 1 * 1 := by nlinarith [abs_nonneg p.β, abs_nonneg p.d, hδ1, hβ_lt, hd_lt]
      _ = 3 := by norm_num
  have h1 : |lp.k - 2| < ε := hk_lt.trans_le (by linarith only [hδe, hε])
  have h2 : |lp.σ * lp.R| < ε := by
    have hσ_lt : lp.σ < δ := by
      rw [hσ_eq, show -p.c = |p.c| from (abs_of_neg hcp).symm]
      exact hc_pc.trans hr_lt_d
    rw [abs_mul, abs_of_pos lp.hσ_pos]
    calc lp.σ * |lp.R| < δ * 3 := mul_lt_mul_of_nonneg_of_pos hσ_lt hR_le3 lp.hσ_pos.le (by positivity)
      _ < ε := by linarith only [hδe, hε]
  have h3 : |lp.b_s - 2| < ε := by
    dsimp [LienardParams.b_s, lp, wellLienard]
    rw [hdist.1, show -1 * p.b - 2 = -(p.b - (-2)) by ring, abs_neg, ← hb0]
    exact hb_lt.trans_le (by linarith only [hδe, hε])
  have h4 : |lp.c_s - (-1)| < ε := by
    dsimp only [LienardParams.c_s]; rw [show lp.c = p.c from rfl, hσ_eq, div_neg, div_self hcp.ne, sub_self, abs_zero]; exact hε
  have h5 : |lp.D| < ε := by
    dsimp only [LienardParams.D]
    rw [abs_mul, abs_mul, show |lp.s| = 1 by rw [show lp.s = -1 from hdist.1]; norm_num,
      one_mul, abs_pow, abs_of_pos lp.hδ_pos]
    calc lp.δ ^ 3 * |p.d| ≤ 1 * |p.d| := by gcongr; exact pow_le_one₀ lp.hδ_pos.le hδ_le1
      _ < ε := by rw [one_mul]; linarith only [hd_lt, hδe, hε]
  have h6 : |lp.A * lp.D| < ε := by
    have hA_le : |lp.A| ≤ δ := by
      dsimp only [LienardParams.A]; rw [abs_mul, abs_of_pos lp.hδ_pos]
      exact (mul_le_of_le_one_left (abs_nonneg p.α) hδ_le1).trans hα_lt.le
    have hD_le : |lp.D| ≤ 1 := by
      dsimp only [LienardParams.D]
      rw [abs_mul, abs_mul, show |lp.s| = 1 by rw [show lp.s = -1 from hdist.1]; norm_num,
        one_mul, abs_pow, abs_of_pos lp.hδ_pos, show lp.d = p.d from rfl]
      calc lp.δ ^ 3 * |p.d| ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ (n := 3) lp.hδ_pos.le hδ_le1) (hd_lt.le.trans hδ1) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [abs_mul]
    calc |lp.A| * |lp.D| ≤ δ * 1 := mul_le_mul hA_le hD_le (abs_nonneg _) hδ.le
      _ < ε := by linarith only [hδe, hε]
  rw [dist_pi_lt_iff hε]; intro i; fin_cases i <;>
    all_goals first | simpa [lpToFParam, baseFParam, hdist, Real.dist_eq] using h1 |
      simpa [lpToFParam, baseFParam, hdist, Real.dist_eq] using h2 |
      simpa [lpToFParam, baseFParam, hdist, Real.dist_eq] using h3 |
      simpa [lpToFParam, baseFParam, hdist, Real.dist_eq] using h4 |
      simpa [lpToFParam, baseFParam, hdist, Real.dist_eq] using h5 |
      simpa [lpToFParam, baseFParam, hdist, Real.dist_eq] using h6

private lemma lpToFParam_close_fin {b₀ c₀ s c : ℝ} (hs : s = 1 ∨ s = -1)
    (hfin : ¬ (s = -1 ∧ c₀ = 0 ∧ c < 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ (p : NormalParams) (hk : 0 < p.k),
      dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r → ¬ (s = -1 ∧ c₀ = 0 ∧ p.c < 0) →
      dist (lpToFParam (wellLienard c₀ s hs p hk)) (baseFParam b₀ c₀ s c) < ε := by
  let δ := min (ε / 8) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  refine ⟨δ / 4, by positivity, fun p hk hp hnot => ?_⟩
  let p₀ : NormalParams := ⟨2, 1, b₀, c₀, 0, 0, 0⟩
  have hcomp := np_comp_dist p p₀
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδe : δ ≤ ε / 8 := min_le_left _ _
  have hk_lt : |p.k - 2| < δ := hcomp.1.trans_lt (hp.trans_le (by linarith only [hδ]))
  have hρ_lt : |p.ρ - 1| < δ := hcomp.2.1.trans_lt (hp.trans_le (by linarith only [hδ]))
  have hb_lt : |p.b - b₀| < δ := hcomp.2.2.1.trans_lt (hp.trans_le (by linarith only [hδ]))
  have hc_lt : |p.c - c₀| < δ := hcomp.2.2.2.1.trans_lt (hp.trans_le (by linarith only [hδ]))
  have hd_lt : |p.d| < δ := by simpa [p₀] using hcomp.2.2.2.2.1.trans_lt (hp.trans_le (by linarith only [hδ]))
  have hα_lt : |p.α| < δ := by simpa [p₀] using hcomp.2.2.2.2.2.1.trans_lt (hp.trans_le (by linarith only [hδ]))
  have hβ_lt : |p.β| < δ := by simpa [p₀] using hcomp.2.2.2.2.2.2.trans_lt (hp.trans_le (by linarith only [hδ]))
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  set lp := wellLienard c₀ s hs p hk
  have hσ_eq : lp.σ = 1 := wellLienard_sigma_fin hnot
  have hδ_eq : lp.δ = 1 := by simp [lp, wellLienard, wellDelta, hnot]
  have h1 : |lp.k - 2| < ε := hk_lt.trans_le (by linarith only [hδe, hε])
  have h2 : |lp.σ * lp.R - 1| < ε := by
    rw [hσ_eq, one_mul]; dsimp [LienardParams.R, lp, wellLienard]
    have hsub : |p.ρ - p.β * p.d - 1| ≤ |p.ρ - 1| + |p.β| * |p.d| := by
      calc |p.ρ - p.β * p.d - 1| = |(p.ρ - 1) - p.β * p.d| := by ring_nf
        _ ≤ |p.ρ - 1| + |p.β * p.d| := abs_sub _ _
        _ = |p.ρ - 1| + |p.β| * |p.d| := by rw [abs_mul]
    have hbd : |p.β| * |p.d| ≤ δ := by nlinarith [abs_nonneg p.β, abs_nonneg p.d, hδ1, hβ_lt, hd_lt]
    linarith only [hsub, hρ_lt, hbd, hδe, hε]
  have h3 : |lp.b_s - s * b₀| < ε := by
    dsimp [LienardParams.b_s, lp, wellLienard]
    rw [show s * p.b - s * b₀ = s * (p.b - b₀) by ring, abs_mul, hs_abs, one_mul]
    exact hb_lt.trans_le (by linarith only [hδe, hε])
  have h4 : |lp.c_s - c₀| < ε := by
    dsimp [LienardParams.c_s]; rw [hσ_eq, div_one]; exact hc_lt.trans_le (by linarith only [hδe, hε])
  have h5 : |lp.D| < ε := by
    dsimp only [LienardParams.D]
    rw [hδ_eq, one_pow, mul_one, abs_mul, show |lp.s| = 1 from hs_abs, one_mul]
    exact hd_lt.trans_le (by linarith only [hδe, hε])
  have h6 : |lp.A * lp.D| < ε := by
    dsimp only [LienardParams.A, LienardParams.D]
    rw [hδ_eq, one_mul, one_pow, mul_one, abs_mul, abs_mul, show |lp.s| = 1 from hs_abs, one_mul,
      show lp.α = p.α from rfl, show lp.d = p.d from rfl]
    nlinarith [abs_nonneg p.α, abs_nonneg p.d, hδ1, hδe, hε, hα_lt, hd_lt]
  rw [dist_pi_lt_iff hε]; intro i; fin_cases i <;>
    first | simpa [lpToFParam, baseFParam, hfin, Real.dist_eq] using h1 |
      simpa [lpToFParam, baseFParam, hfin, Real.dist_eq] using h2 |
      simpa [lpToFParam, baseFParam, hfin, Real.dist_eq] using h3 |
      simpa [lpToFParam, baseFParam, hfin, Real.dist_eq] using h4 |
      simpa [lpToFParam, baseFParam, hfin, Real.dist_eq] using h5 |
      simpa [lpToFParam, baseFParam, hfin, Real.dist_eq] using h6

lemma lpToFParam_close {b₀ c₀ s c : ℝ} (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ (p : NormalParams) (hk : 0 < p.k),
      dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
      ((s = -1 ∧ c₀ = 0 ∧ p.c < 0) ↔ (s = -1 ∧ c₀ = 0 ∧ c < 0)) →
      dist (lpToFParam (wellLienard c₀ s hs p hk)) (baseFParam b₀ c₀ s c) < ε := by
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · obtain ⟨r, hr, hmain⟩ := lpToFParam_close_dist hc0_eq hs hdist hε
    exact ⟨r, hr, fun p hk hp hcond => hmain p hk hp (hcond.mpr hdist).2.2⟩
  · obtain ⟨r, hr, hmain⟩ := lpToFParam_close_fin (b₀ := b₀) hs hdist hε
    exact ⟨r, hr, fun p hk hp hcond => hmain p hk hp fun h => hdist (hcond.mp h)⟩

private lemma differentiableAt_wellU0 (b₀ c₀ s c q : ℝ) :
    DifferentiableAt ℝ (wellU0 b₀ c₀ s c) q := by
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · have h : wellU0 b₀ c₀ s c = fun x => 2 * x - x ^ 2 := funext fun x => if_pos hdist
    rw [h]; fun_prop
  · have h : wellU0 b₀ c₀ s c = fun x => 1 + (s * b₀) * x + c₀ * x ^ 2 := funext fun x => if_neg hdist
    rw [h]; fun_prop

private lemma baseFParam_eq_wellU0 {b₀ c₀ s c : ℝ} {z : ℝ} :
    U_fam (baseFParam b₀ c₀ s c) (z ^ (2 : ℝ)) = wellU0 b₀ c₀ s c (z ^ 2) := by
  have hzp : z ^ (2 : ℝ) = z ^ (2 : ℕ) := by norm_cast
  rw [hzp]
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · simp [U_fam, baseFParam, wellU0, hdist]; ring
  · simp [U_fam, baseFParam, wellU0, hdist]

private lemma wellU0_plim_zero_and_deriv {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    wellU0 b₀ c₀ s c (wellPlim b₀ c₀ s c) = 0 ∧
    deriv (wellU0 b₀ c₀ s c) (wellPlim b₀ c₀ s c) =
      -(2 * wellCp b₀ c₀ s c / wellPlim b₀ c₀ s c ^ 2) := by
  obtain ⟨hp, hc, _, _, _, hU, _⟩ := wellModel_scaling hval hs havail
  set p := wellPlim b₀ c₀ s c
  set c_p := wellCp b₀ c₀ s c
  set lam := wellLam b₀ c₀ s c
  have h1 : ∀ x, HasDerivAt (fun t => wellV0 b₀ c₀ s c (p * t) - wellV0 b₀ c₀ s c p)
      (-(wellU0 b₀ c₀ s c (p * x)) * p) x := fun x => by
    have hV := (hasDerivAt_wellV0 b₀ c₀ s c (p * x)).comp x ((hasDerivAt_id x).const_mul p)
    simpa [mul_comm] using hV.sub_const (wellV0 b₀ c₀ s c p)
  have h2 : ∀ x, HasDerivAt (fun t => c_p * U0 lam t) (c_p * deriv (U0 lam) x) x := fun x =>
    ((hasDerivAt_U0 lam x).const_mul c_p).congr_deriv (by rw [(hasDerivAt_U0 lam x).deriv])
  have heq : (fun t => wellV0 b₀ c₀ s c (p * t) - wellV0 b₀ c₀ s c p) = fun t => c_p * U0 lam t :=
    funext hU
  have hder : ∀ x, -(wellU0 b₀ c₀ s c (p * x)) * p = c_p * deriv (U0 lam) x := fun x => by
    have ha := h1 x; rw [heq] at ha; exact ha.unique (h2 x)
  have hU0_p : wellU0 b₀ c₀ s c p = 0 := by
    have h0 := hder 1
    rw [mul_one, deriv_U0] at h0
    simp only [sub_self, zero_mul, add_zero, mul_zero] at h0
    nlinarith [hp.ne']
  have hd_U0 : HasDerivAt (fun x => -(wellU0 b₀ c₀ s c (p * x)) * p)
      (-p ^ 2 * deriv (wellU0 b₀ c₀ s c) p) 1 := by
    have hd1 := ((differentiableAt_wellU0 b₀ c₀ s c (p * 1)).hasDerivAt.comp 1
      (by simpa using (hasDerivAt_id (1 : ℝ)).const_mul p)).neg.mul_const p
    refine hd1.congr_deriv ?_; rw [mul_one]; ring
  have hd_rhs : HasDerivAt (fun x => c_p * deriv (U0 lam) x) (2 * c_p) 1 := by
    have hlin : (fun x => c_p * deriv (U0 lam) x) =
        fun x => c_p * ((x - 1) * (2 + 3 * lam * (x - 1))) := by ext x; rw [deriv_U0]
    rw [hlin]
    have hd := (((hasDerivAt_id (1 : ℝ)).sub_const 1).mul
      ((hasDerivAt_const (1 : ℝ) 2).add (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (3 * lam)))).const_mul c_p
    refine hd.congr_deriv ?_; simp [id]; ring
  have hder2 : -p ^ 2 * deriv (wellU0 b₀ c₀ s c) p = 2 * c_p := by
    have ha := hd_U0
    rw [show (fun x => -(wellU0 b₀ c₀ s c (p * x)) * p) = fun x => c_p * deriv (U0 lam) x from funext hder] at ha
    exact ha.unique hd_rhs
  refine ⟨hU0_p, ?_⟩
  rw [← neg_div, eq_div_iff (pow_ne_zero 2 hp.ne')]
  linarith only [hder2]

/-- Reusable smooth implicit-function extraction on an open set `U ∋ q₀` with ball uniqueness. -/
lemma exists_implicitFunction_contDiffOn {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [CompleteSpace Λ] {W : Set (Λ × ℝ)} (hW : IsOpen W)
    {Φ : Λ × ℝ → ℝ} (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ W) {q₀ : Λ} {y₀ : ℝ}
    (hq₀ : (q₀, y₀) ∈ W) (hΦ₀ : Φ (q₀, y₀) = 0)
    (hderiv₀ : deriv (fun y => Φ (q₀, y)) y₀ ≠ 0) :
    ∃ (U : Set Λ) (δ : ℝ) (g : Λ → ℝ),
      IsOpen U ∧ q₀ ∈ U ∧ 0 < δ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) g U ∧ g q₀ = y₀ ∧
      (∀ q ∈ U, (q, g q) ∈ W ∧ g q ∈ Metric.ball y₀ δ ∧ Φ (q, g q) = 0) ∧
      (∀ q ∈ U, ∀ y ∈ Metric.ball y₀ δ, Φ (q, y) = 0 → y = g q) := by
  have hΦ_cd₀ : ContDiffAt ℝ (⊤ : ℕ∞) Φ (q₀, y₀) := hΦ.contDiffAt (hW.mem_nhds hq₀)
  have hfd_eq₀ : (fderiv ℝ Φ (q₀, y₀) ∘L ContinuousLinearMap.inr ℝ Λ ℝ) 1 =
      deriv (fun y => Φ (q₀, y)) y₀ := by
    have hinr : HasFDerivAt (fun y => (q₀, y)) (ContinuousLinearMap.inr ℝ Λ ℝ) y₀ :=
      (hasFDerivAt_const q₀ y₀).prodMk (hasFDerivAt_id y₀)
    have hfd : HasDerivAt (fun y => Φ (q₀, y)) ((fderiv ℝ Φ (q₀, y₀) ∘L ContinuousLinearMap.inr ℝ Λ ℝ) 1) y₀ :=
      ((hΦ_cd₀.differentiableAt (by simp)).hasFDerivAt.comp y₀ hinr).hasDerivAt
    exact hfd.deriv.symm
  have hInv₀ : (fderiv ℝ Φ (q₀, y₀) ∘L ContinuousLinearMap.inr ℝ Λ ℝ).IsInvertible := by
    refine isInvertible_of_apply_one_ne_zero ?_
    rw [hfd_eq₀]; exact hderiv₀
  have hpn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let g := hΦ_cd₀.implicitFunction hpn hInv₀
  have hg₀ : g q₀ = y₀ := hΦ_cd₀.implicitFunction_apply_self hpn hInv₀
  have hg_cd₀ : ContDiffAt ℝ (⊤ : ℕ∞) g q₀ := hΦ_cd₀.contDiffAt_implicitFunction hpn hInv₀
  have hg_cont : ∀ᶠ q in 𝓝 q₀, ContinuousAt g q := by
    obtain ⟨Ug, hUg, hUg_cd⟩ :=
      (hg_cd₀.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn le_rfl (by simp)
    rcases mem_nhds_iff.1 hUg with ⟨Vg, hVg_sub, hVg_open, hVg_mem⟩
    refine Filter.eventually_of_mem (hVg_open.mem_nhds hVg_mem) fun q hq =>
      hUg_cd.continuousOn.continuousAt (mem_nhds_iff.2 ⟨Vg, hVg_sub, hVg_open, hq⟩)
  have hg_imp : ∀ᶠ q in 𝓝 q₀, Φ (q, g q) = 0 := by
    simpa [hΦ₀] using hΦ_cd₀.eventually_apply_implicitFunction hpn hInv₀
  have hfd_cont : ContinuousOn (fun p => fderiv ℝ Φ p (0, 1)) W :=
    (hΦ.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply continuousOn_const
  have h_uniq_ev := hΦ_cd₀.eventually_apply_eq_iff_implicitFunction hpn hInv₀
  rcases Metric.eventually_nhds_iff.1 h_uniq_ev with ⟨r₁, hr₁, hr₁_spec⟩
  have h_mem_W : ∀ᶠ q in 𝓝 q₀, (q, g q) ∈ W := by
    have hcont₀ : ContinuousAt (fun q => (q, g q)) q₀ := continuousAt_id.prodMk hg_cd₀.continuousAt
    exact hcont₀.preimage_mem_nhds (by rw [hg₀]; exact hW.mem_nhds hq₀)
  have h_dne : ∀ᶠ q in 𝓝 q₀, fderiv ℝ Φ (q, g q) (0, 1) ≠ 0 := by
    have hpair : Tendsto (fun q => (q, g q)) (𝓝 q₀) (𝓝 (q₀, y₀)) := by
      have ht := (continuousAt_id.prodMk hg_cd₀.continuousAt : ContinuousAt (fun q => (q, g q)) q₀).tendsto
      rwa [hg₀] at ht
    have hne₀ : fderiv ℝ Φ (q₀, y₀) (0, 1) ≠ 0 := by
      change (fderiv ℝ Φ (q₀, y₀) ∘L ContinuousLinearMap.inr ℝ Λ ℝ) 1 ≠ 0
      rw [hfd_eq₀]; exact hderiv₀
    have hcont_at : ContinuousAt (fun p => fderiv ℝ Φ p (0, 1)) (q₀, y₀) :=
      hfd_cont.continuousAt (hW.mem_nhds hq₀)
    exact (hcont_at.tendsto.comp hpair).eventually_ne hne₀
  rcases Metric.nhds_basis_ball.mem_iff.1 (hg_cont.and (hg_imp.and (h_mem_W.and h_dne))) with
    ⟨r₂, hr₂, hr₂_spec⟩
  let δ := min (r₁ / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  have hg_in_ball : ∀ᶠ q in 𝓝 q₀, g q ∈ Metric.ball y₀ δ := by
    have hcont_g : ContinuousAt g q₀ := hg_cd₀.continuousAt
    have hball : Metric.ball y₀ δ ∈ 𝓝 (g q₀) := by rw [hg₀]; exact Metric.ball_mem_nhds y₀ hδ
    exact hcont_g.preimage_mem_nhds hball
  rcases Metric.nhds_basis_ball.mem_iff.1 hg_in_ball with ⟨r₃, hr₃, hr₃_spec⟩
  let rU := min (min r₂ r₃) (r₁ / 2)
  have hrU : 0 < rU := lt_min (lt_min hr₂ hr₃) (by positivity)
  refine ⟨Metric.ball q₀ rU, δ, g, Metric.isOpen_ball, Metric.mem_ball_self hrU, hδ, ?_, hg₀, ?_, ?_⟩
  · rw [Metric.isOpen_ball.contDiffOn_iff]
    intro q hq
    have hq₂ : q ∈ Metric.ball q₀ r₂ := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hq
    obtain ⟨hcont_q, _, hW_q, hne_q⟩ := hr₂_spec hq₂
    have hΦ_q : ContDiffAt ℝ (⊤ : ℕ∞) Φ (q, g q) := hΦ.contDiffAt (hW.mem_nhds hW_q)
    have hInv_q : (fderiv ℝ Φ (q, g q) ∘L ContinuousLinearMap.inr ℝ Λ ℝ).IsInvertible :=
      isInvertible_of_apply_one_ne_zero (by simpa using hne_q)
    let g₁ := hΦ_q.implicitFunction hpn hInv_q
    have hev_eq : g =ᶠ[𝓝 q] g₁ := by
      have hpair : Tendsto (fun u => (u, g u)) (𝓝 q) (𝓝 (q, g q)) := continuousAt_id.prodMk hcont_q
      have hiff := hpair.eventually (hΦ_q.eventually_apply_eq_iff_implicitFunction hpn hInv_q)
      filter_upwards [Metric.isOpen_ball.mem_nhds hq, hiff] with u hu₁ hu₂
      have hu₂' : u ∈ Metric.ball q₀ r₂ := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hu₁
      have hΦ_u : Φ (u, g u) = 0 := (hr₂_spec hu₂').2.1
      have hΦ_q0 : Φ (q, g q) = 0 := (hr₂_spec hq₂).2.1
      exact (hu₂.1 (by rw [hΦ_u, hΦ_q0])).symm
    exact (hΦ_q.contDiffAt_implicitFunction hpn hInv_q).congr_of_eventuallyEq hev_eq
  · intro q hq
    have hq₂ : q ∈ Metric.ball q₀ r₂ := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hq
    have hq₃ : q ∈ Metric.ball q₀ r₃ := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hq
    exact ⟨(hr₂_spec hq₂).2.2.1, hr₃_spec hq₃, (hr₂_spec hq₂).2.1⟩
  · intro q hq y hy hΦ_y
    have hq₁ : dist q q₀ < r₁ := by
      have := Metric.mem_ball.mp hq
      linarith [min_le_right (min r₂ r₃) (r₁ / 2)]
    have hy₁ : dist y y₀ < r₁ := by
      have := Metric.mem_ball.mp hy
      linarith [min_le_left (r₁ / 2) 1]
    have hpair_dist : dist (q, y) (q₀, y₀) < r₁ := by
      rw [Prod.dist_eq]; exact max_lt hq₁ hy₁
    exact ((hr₁_spec hpair_dist).1 (by rw [hΦ_y, hΦ₀])).symm

/-- Local implicit center `e_ctr fp` near `√(wellPlim b₀ c₀ s c)` solving `U_fam fp (e ^ fp 0) = 0`. -/
lemma exists_e_ctr {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    ∃ (U_fp : Set FParam) (δ_e : ℝ) (e_ctr : FParam → ℝ),
      IsOpen U_fp ∧ baseFParam b₀ c₀ s c ∈ U_fp ∧ 0 < δ_e ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e_ctr U_fp ∧
      e_ctr (baseFParam b₀ c₀ s c) = Real.sqrt (wellPlim b₀ c₀ s c) ∧
      (∀ fp ∈ U_fp, 0 < fp 0 ∧ 0 < e_ctr fp ∧
        e_ctr fp ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e ∧
        U_fam fp (e_ctr fp ^ fp 0) = 0 ∧
        deriv (F_fam fp) (e_ctr fp) < 0) ∧
      (∀ fp ∈ U_fp, ∀ e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e,
        U_fam fp (e ^ fp 0) = 0 → e = e_ctr fp) := by
  obtain ⟨hp, hc, _, _, _, _, _⟩ := wellModel_scaling hval hs havail
  set fp₀ := baseFParam b₀ c₀ s c
  set p := wellPlim b₀ c₀ s c
  set e₀ := Real.sqrt p
  have he₀_pos : 0 < e₀ := Real.sqrt_pos.mpr hp
  have he₀_sq : e₀ ^ 2 = p := Real.sq_sqrt hp.le
  let W : Set (FParam × ℝ) := {x | 0 < x.2}
  have hW : IsOpen W := isOpen_lt continuous_const continuous_snd
  let Φ : FParam × ℝ → ℝ := fun x => U_fam x.1 (x.2 ^ x.1 0)
  have hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ W := by
    have hpow : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : FParam × ℝ => x.2 ^ x.1 0) W := fun _ hx =>
      ((contDiffAt_snd).rpow ((fparam_coord_contDiff (E := ℝ) 0).contDiffAt) hx.ne').contDiffWithinAt
    unfold Φ U_fam
    have hc1 := (fparam_coord_contDiff (E := ℝ) 1).contDiffOn (s := W)
    have hc2 := (fparam_coord_contDiff (E := ℝ) 2).contDiffOn (s := W)
    have hc3 := (fparam_coord_contDiff (E := ℝ) 3).contDiffOn (s := W)
    have hc4 := (fparam_coord_contDiff (E := ℝ) 4).contDiffOn (s := W)
    have hc5 := (fparam_coord_contDiff (E := ℝ) 5).contDiffOn (s := W)
    exact (((hc1.add (hc2.mul hpow)).add (hc3.mul (hpow.pow 2))).sub
      (hc5.div hpow fun _ hx => (Real.rpow_pos_of_pos hx _).ne')).sub
      ((hc4.pow 2).div (hpow.pow 2) fun _ hx => pow_ne_zero 2 (Real.rpow_pos_of_pos hx _).ne')
  obtain ⟨hUp, hdUp⟩ := wellU0_plim_zero_and_deriv hval hs havail
  have hfp0_0 : fp₀ 0 = 2 := by
    by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0 <;> simp [fp₀, baseFParam, hdist]
  have hΦ₀ : Φ (fp₀, e₀) = 0 := by
    dsimp [Φ]; rw [hfp0_0, baseFParam_eq_wellU0, he₀_sq, hUp]
  have hΦ_deriv₀ : deriv (fun e => Φ (fp₀, e)) e₀ ≠ 0 := by
    have hfn : (fun e => Φ (fp₀, e)) = fun e => wellU0 b₀ c₀ s c (e ^ 2) := funext fun e => by
      dsimp [Φ]; rw [hfp0_0, baseFParam_eq_wellU0]
    have hsq : HasDerivAt (fun e : ℝ => e ^ 2) (2 * e₀) e₀ := by simpa using hasDerivAt_pow 2 e₀
    have h2 := (differentiableAt_wellU0 b₀ c₀ s c p).hasDerivAt
    have hd_comp : HasDerivAt (fun e => wellU0 b₀ c₀ s c (e ^ 2))
        (deriv (wellU0 b₀ c₀ s c) p * (2 * e₀)) e₀ := by
      rw [← he₀_sq] at h2; exact (HasDerivAt.comp e₀ (h := fun e : ℝ => e ^ 2) h2 hsq).congr_deriv (by rw [he₀_sq])
    rw [hfn, hd_comp.deriv, hdUp]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero two_pos.ne' hc.ne')
      (pow_ne_zero 2 hp.ne'))) (mul_ne_zero two_pos.ne' he₀_pos.ne')
  obtain ⟨U₁, δ₁, e_ctr, hU₁_open, hU₁_mem, hδ₁_pos, he_cd, he₀_eq, hU₁_spec, hU₁_uniq⟩ :=
    exists_implicitFunction_contDiffOn hW hΦ he₀_pos hΦ₀ hΦ_deriv₀
  have hd_F₀ : deriv (F_fam fp₀) (e_ctr fp₀) < 0 := by
    rw [he₀_eq]
    have hfn : F_fam fp₀ = fun z => z * wellU0 b₀ c₀ s c (z ^ 2) := funext fun z => by
      dsimp [F_fam]; rw [hfp0_0, baseFParam_eq_wellU0]
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * e₀) e₀ := by simpa using hasDerivAt_pow 2 e₀
    have h2 := (differentiableAt_wellU0 b₀ c₀ s c p).hasDerivAt
    have hw : HasDerivAt (fun z => wellU0 b₀ c₀ s c (z ^ 2))
        (deriv (wellU0 b₀ c₀ s c) p * (2 * e₀)) e₀ := by
      rw [← he₀_sq] at h2; exact (HasDerivAt.comp e₀ (h := fun e : ℝ => e ^ 2) h2 hsq).congr_deriv (by rw [he₀_sq])
    have hd_zu : HasDerivAt (fun z => z * wellU0 b₀ c₀ s c (z ^ 2))
        (wellU0 b₀ c₀ s c p + e₀ * (deriv (wellU0 b₀ c₀ s c) p * (2 * e₀))) e₀ := by
      have hm := (hasDerivAt_id e₀).mul hw
      rwa [one_mul, he₀_sq] at hm
    rw [hfn, hd_zu.deriv, hUp, hdUp]
    have he₀_sq' : e₀ * e₀ = p := by simpa [sq] using he₀_sq
    nlinarith [div_mul_cancel₀ (2 * wellCp b₀ c₀ s c) (pow_ne_zero 2 hp.ne'), hc, hp, he₀_sq']
  have hF_deriv_cont : ContinuousAt (fun fp : FParam => deriv (F_fam fp) (e_ctr fp)) fp₀ := by
    have h_fderiv : ContinuousOn (fun x : FParam × ℝ => fderiv ℝ (fun y : FParam × ℝ => F_fam y.1 y.2) x (0, 1)) W :=
      (F_fam_contDiffOn.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply continuousOn_const
    have hpair : ContinuousAt (fun fp : FParam => (fp, e_ctr fp)) fp₀ :=
      continuousAt_id.prodMk (he_cd.continuousOn.continuousAt (hU₁_open.mem_nhds hU₁_mem))
    have h_fderiv_at : ContinuousAt
        (fun x : FParam × ℝ => fderiv ℝ (fun y : FParam × ℝ => F_fam y.1 y.2) x (0, 1))
        (fp₀, e_ctr fp₀) :=
      h_fderiv.continuousAt (hW.mem_nhds (show (fp₀, e_ctr fp₀) ∈ W by rw [he₀_eq]; exact he₀_pos))
    have hcomp : ContinuousAt (fun fp : FParam => fderiv ℝ (fun y : FParam × ℝ => F_fam y.1 y.2) (fp, e_ctr fp) (0, 1)) fp₀ :=
      (h_fderiv_at.tendsto.comp hpair.tendsto : Tendsto _ _ _)
    refine hcomp.congr ?_
    filter_upwards [hU₁_open.mem_nhds hU₁_mem] with fp hfp
    have he_pos : 0 < e_ctr fp := (hU₁_spec fp hfp).1
    have hcd_x : DifferentiableAt ℝ (fun y : FParam × ℝ => F_fam y.1 y.2) (fp, e_ctr fp) :=
      (F_fam_contDiffOn.contDiffAt (hW.mem_nhds he_pos)).differentiableAt (by simp)
    have hinr : HasFDerivAt (fun z : ℝ => (fp, z)) (ContinuousLinearMap.inr ℝ FParam ℝ) (e_ctr fp) :=
      (hasFDerivAt_const fp (e_ctr fp)).prodMk (hasFDerivAt_id (e_ctr fp))
    have hd : HasDerivAt (F_fam fp) ((fderiv ℝ (fun y : FParam × ℝ => F_fam y.1 y.2) (fp, e_ctr fp)) (0, 1)) (e_ctr fp) :=
      (hcd_x.hasFDerivAt.comp (e_ctr fp) hinr).hasDerivAt
    exact hd.deriv.symm
  have hk_ev : ∀ᶠ fp : FParam in 𝓝 fp₀, 0 < fp 0 := by
    have hc0 : ContinuousAt (fun fp : FParam => fp 0) fp₀ := (continuous_apply 0).continuousAt
    exact continuousAt_const.eventually_lt hc0 (by rw [hfp0_0]; norm_num)
  have hneg_ev : ∀ᶠ fp : FParam in 𝓝 fp₀, deriv (F_fam fp) (e_ctr fp) < 0 :=
    hF_deriv_cont.eventually_lt continuousAt_const hd_F₀
  rcases mem_nhds_iff.1 (Filter.inter_mem (hU₁_open.mem_nhds hU₁_mem) (hk_ev.and hneg_ev)) with
    ⟨U_fp, hU_sub, hU_open, hU_mem⟩
  refine ⟨U_fp, δ₁, e_ctr, hU_open, hU_mem, hδ₁_pos, he_cd.mono (fun fp hfp => (hU_sub hfp).1),
    he₀_eq, ?_, ?_⟩
  · intro fp hfp
    obtain ⟨hfp1, hk_pos, hd_neg⟩ := hU_sub hfp
    obtain ⟨he_pos, he_ball, hU_zero⟩ := hU₁_spec fp hfp1
    exact ⟨hk_pos, he_pos, he_ball, hU_zero, hd_neg⟩
  · intro fp hfp e he hU_zero
    exact hU₁_uniq fp (hU_sub hfp).1 e he hU_zero

/-- `lp.fromLienard` is affine along every vertical line `{z = z₀}`. -/
lemma lienard_fromLienard_affine (lp : LienardParams) (z₀ u₀ s : ℝ) :
    lp.fromLienard (z₀, u₀ + s) = lp.fromLienard (z₀, u₀) + s • (0, 1 / (z₀ * lp.δ)) := by
  ext <;> dsimp [LienardParams.fromLienard] <;> ring

lemma lienard_fromLienard_det_ne_zero (lp : LienardParams) {z₀ u₀ : ℝ}
    (hz₀ : 0 < z₀) (hu₀ : u₀ ≠ 0) :
    det2 ((normalField lp.toNormalParams).eval (lp.fromLienard (z₀, u₀)))
      (0, 1 / (z₀ * lp.δ)) ≠ 0 := by
  have hs_ne : lp.s ≠ 0 := by rcases lp.hs with h | h <;> simp [h]
  have hs_sq : lp.s ^ 2 = 1 := lp.hs_sq
  have hσ_pos : 0 < lp.σ := lp.hσ_pos
  have hq_ne : z₀ ^ lp.k ≠ 0 := (Real.rpow_pos_of_pos hz₀ _).ne'
  have hfst : ((normalField lp.toNormalParams).eval (lp.fromLienard (z₀, u₀))).1 =
      lp.k * lp.s * z₀ ^ (lp.k - 1) * u₀ / (lp.σ * lp.δ) := by
    rw [normalField_eval]
    dsimp [LienardParams.fromLienard, LienardParams.toNormalParams]
    have hD : lp.D = lp.s * lp.σ * lp.δ * lp.d := by
      dsimp [LienardParams.D, LienardParams.σ]; ring
    have hzk : z₀ ^ lp.k / z₀ = z₀ ^ (lp.k - 1) := by
      rw [Real.rpow_sub hz₀, Real.rpow_one]
    have h1 : (lp.s * z₀ ^ lp.k / lp.σ) * ((u₀ / z₀ - lp.D / z₀ ^ lp.k) / lp.δ) + lp.d =
        lp.s * (z₀ ^ lp.k / z₀) * u₀ / (lp.σ * lp.δ) := by
      rw [hD]
      field_simp [hσ_pos.ne', lp.hδ_pos.ne', hz₀.ne', hq_ne]
      rw [show lp.s * (z₀ ^ lp.k * u₀ - lp.s * lp.σ * z₀ * lp.δ * lp.d) =
          lp.s * z₀ ^ lp.k * u₀ - lp.s ^ 2 * (lp.σ * z₀ * lp.δ * lp.d) by ring, hs_sq, one_mul]
      ring
    rw [h1, hzk]; ring
  have hdet : det2 ((normalField lp.toNormalParams).eval (lp.fromLienard (z₀, u₀)))
      (0, 1 / (z₀ * lp.δ)) =
      (lp.k * lp.s * z₀ ^ (lp.k - 1) * u₀ / (lp.σ * lp.δ)) * (1 / (z₀ * lp.δ)) := by
    dsimp [det2]; rw [hfst]; ring
  rw [hdet]
  refine mul_ne_zero (div_ne_zero ?_ (mul_ne_zero hσ_pos.ne' lp.hδ_pos.ne'))
    (one_div_ne_zero (mul_ne_zero hz₀.ne' lp.hδ_pos.ne'))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero lp.hk_pos.ne' hs_ne)
    (Real.rpow_pos_of_pos hz₀ _).ne') hu₀

private lemma singleOval_time_of_z {lp : LienardParams} {wr : WellRootData lp}
    {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ) {z₀ u₀ : ℝ}
    (hz₀ : z₀ ∈ Set.Ioo so.m so.n) (hu₀ : u₀ = so.v_pos z₀ ∨ u₀ = -so.v_neg z₀) :
    ∃ r₀ ∈ Set.Ico 0 so.T_L, so.w r₀ = (z₀, u₀) ∧
      ∀ r ∈ Set.Ioo 0 so.T_L, so.w (r + r₀) ≠ (z₀, u₀) := by
  have hcont : ContinuousOn (fun τ => (so.w τ).1) (Set.Icc 0 so.T_L) := fun τ _ =>
    (so.hw_ode τ).continuousAt.continuousWithinAt.fst
  have hm_eq : (so.w 0).1 = so.m := by rw [so.hw0]
  have hn_eq : (so.w so.t_max).1 = so.n := by rw [so.hwtmax]
  have hTm_eq : (so.w so.T_L).1 = so.m := by
    have := so.hw_per 0; simp only [zero_add, so.hw0] at this; exact congrArg Prod.fst this
  have h_pos_ex : ∃ r₁ ∈ Set.Ioo 0 so.t_max, so.w r₁ = (z₀, so.v_pos z₀) := by
    have hiv := intermediate_value_Ioo so.ht_max_Ioo.1.le
      (hcont.mono (Set.Icc_subset_Icc le_rfl so.ht_max_Ioo.2.le))
    obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := hiv ⟨by rw [hm_eq]; exact hz₀.1, by rw [hn_eq]; exact hz₀.2⟩
    refine ⟨r₁, hr₁_mem, ?_⟩
    have hgr := so.hw_graph_top r₁ ⟨hr₁_mem.1.le, hr₁_mem.2.le⟩
    dsimp only at hr₁_eq; rw [hr₁_eq] at hgr; exact hgr
  have h_neg_ex : ∃ r₂ ∈ Set.Ioo so.t_max so.T_L, so.w r₂ = (z₀, -so.v_neg z₀) := by
    have hiv := intermediate_value_Ioo' so.ht_max_Ioo.2.le
      (hcont.mono (Set.Icc_subset_Icc so.ht_max_Ioo.1.le le_rfl))
    obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := hiv ⟨by rw [hTm_eq]; exact hz₀.1, by rw [hn_eq]; exact hz₀.2⟩
    refine ⟨r₂, hr₂_mem, ?_⟩
    have hgr := so.hw_graph_bot r₂ ⟨hr₂_mem.1.le, hr₂_mem.2.le⟩
    dsimp only at hr₂_eq; rw [hr₂_eq] at hgr; exact hgr
  rcases hu₀ with rfl | rfl
  · obtain ⟨r₁, hr₁_Ioo, hw₁⟩ := h_pos_ex
    refine ⟨r₁, ⟨hr₁_Ioo.1.le, hr₁_Ioo.2.trans so.ht_max_Ioo.2⟩, hw₁, fun r hr hweq => ?_⟩
    have hv_pos : 0 < so.v_pos z₀ := (so.hv_Ioo_pos z₀ hz₀).1
    have hneg_w : ∀ τ ∈ Set.Icc so.t_max so.T_L, (so.w τ).2 ≤ 0 := fun τ hτ => by
      rcases eq_or_lt_of_le hτ.1 with rfl | h1
      · rw [so.hwtmax]
      · rcases eq_or_lt_of_le hτ.2 with rfl | h2
        · have := so.hw_per 0; simp only [zero_add] at this; rw [this, so.hw0]
        · exact (so.hv_neg_bot τ ⟨h1, h2⟩).le
    have h0_lt : 0 < r + r₁ := by linarith [hr.1, hr₁_Ioo.1]
    by_cases hlt : r + r₁ < so.T_L
    · have hr_case : r + r₁ ∈ Set.Icc 0 so.t_max ∨ r + r₁ ∈ Set.Icc so.t_max so.T_L := by
        rcases le_or_gt (r + r₁) so.t_max with h | h
        · exact Or.inl ⟨h0_lt.le, h⟩
        · exact Or.inr ⟨h.le, hlt.le⟩
      rcases hr_case with htop | hbot
      · have heq_z : (so.w (r + r₁)).1 = (so.w r₁).1 := by rw [hweq, hw₁]
        have hrr := so.hz_mono.injOn htop ⟨hr₁_Ioo.1.le, hr₁_Ioo.2.le⟩ heq_z
        linarith [hr.1]
      · have hle0 := hneg_w (r + r₁) hbot
        rw [hweq] at hle0; exact hv_pos.not_ge hle0
    · push Not at hlt
      let τ' := r + r₁ - so.T_L
      have hτ'_Ico : τ' ∈ Set.Ico 0 r₁ := ⟨by linarith only [hlt], by linarith only [hr.2]⟩
      have hper : so.w τ' = so.w (r + r₁) := by
        simpa [τ', sub_add_cancel] using (so.hw_per τ').symm
      rw [hweq] at hper
      have heq_z : (so.w τ').1 = (so.w r₁).1 := by rw [hper, hw₁]
      have hrr := so.hz_mono.injOn ⟨hτ'_Ico.1, hτ'_Ico.2.le.trans hr₁_Ioo.2.le⟩
        ⟨hr₁_Ioo.1.le, hr₁_Ioo.2.le⟩ heq_z
      linarith only [hτ'_Ico.2, hrr]
  · obtain ⟨r₂, hr₂_Ioo, hw₂⟩ := h_neg_ex
    refine ⟨r₂, ⟨so.ht_max_Ioo.1.le.trans hr₂_Ioo.1.le, hr₂_Ioo.2⟩, hw₂, fun r hr hweq => ?_⟩
    have hv_pos : 0 < so.v_neg z₀ := (so.hv_Ioo_pos z₀ hz₀).2
    have hpos_w : ∀ τ ∈ Set.Icc 0 so.t_max, 0 ≤ (so.w τ).2 := fun τ hτ => by
      rcases eq_or_lt_of_le hτ.1 with rfl | h1
      · rw [so.hw0]
      · rcases eq_or_lt_of_le hτ.2 with rfl | h2
        · rw [so.hwtmax]
        · exact (so.hv_pos_top τ ⟨h1, h2⟩).le
    by_cases hlt : r + r₂ < so.T_L
    · have hbot : r + r₂ ∈ Set.Icc so.t_max so.T_L :=
        ⟨by linarith only [hr₂_Ioo.1, hr.1], hlt.le⟩
      have heq_z : (so.w (r + r₂)).1 = (so.w r₂).1 := by rw [hweq, hw₂]
      have hrr := so.hz_anti.injOn hbot ⟨hr₂_Ioo.1.le, hr₂_Ioo.2.le⟩ heq_z
      linarith [hr.1]
    · push Not at hlt
      let τ' := r + r₂ - so.T_L
      have hτ'_Ioo : τ' ∈ Set.Ico 0 r₂ := ⟨by linarith, by linarith [hr.2]⟩
      have hper : so.w τ' = so.w (r + r₂) := by
        simpa [τ', sub_add_cancel] using (so.hw_per τ').symm
      rw [hweq] at hper
      rcases le_or_gt τ' so.t_max with htop | hbot
      · have h0le := hpos_w τ' ⟨hτ'_Ioo.1, htop⟩
        rw [hper] at h0le; linarith
      · have heq_z : (so.w τ').1 = (so.w r₂).1 := by rw [hper, hw₂]
        have hrr := so.hz_anti.injOn ⟨hbot.le, hτ'_Ioo.2.le.trans hr₂_Ioo.2.le⟩
          ⟨hr₂_Ioo.1.le, hr₂_Ioo.2.le⟩ heq_z
        linarith [hτ'_Ioo.2]

private lemma strict_mono_or_anti_ne_endpoint {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, deriv f x ≠ 0)
    (hdiff : ∀ x ∈ Set.Icc a b, HasDerivAt f (deriv f x) x)
    (hx₀ : x₀ = a ∨ x₀ = b) {x : ℝ} (hx : x ∈ Set.Icc a b) (hne : x ≠ x₀) :
    f x ≠ f x₀ := by
  have hcont : ContinuousOn f (Set.Icc a b) := fun y hy => (hdiff y hy).continuousAt.continuousWithinAt
  have hconn : IsPreconnected (Set.Ioo a b) := isPreconnected_Ioo
  have hnz : ∀ y ∈ Set.Ioo a b, deriv f y ≠ 0 := fun y hy => hf y ⟨hy.1.le, hy.2.le⟩
  intro heq
  rcases hx₀ with rfl | rfl
  · have hlt : x₀ < x := lt_of_le_of_ne hx.1 hne.symm
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt (hcont.mono (Set.Icc_subset_Icc_right hx.2)) heq.symm
    exact hf c ⟨hc.1.le, hc.2.le.trans hx.2⟩ hc0
  · have hlt : x < x₀ := lt_of_le_of_ne hx.2 hne
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt (hcont.mono (Set.Icc_subset_Icc_left hx.1)) heq
    exact hf c ⟨hx.1.trans hc.1.le, hc.2.le⟩ hc0

private lemma lienard_section_mid_avoid {lp : LienardParams} {wr : WellRootData lp}
    {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ) {X : QuadField} {γ₀ : ℝ → ℝ × ℝ}
    (z₀ u₀ r₀ η : ℝ) (qf : QuadFlow (-1) (lp.δ * so.T_L + 1) X (lp.fromLienard (z₀, u₀)) γ₀)
    (hη : 0 < η) (hη_T : η < lp.δ * so.T_L)
    (hγ₀_def : ∀ t, γ₀ t = so.γ (t + lp.δ * r₀))
    (hγ₀_0 : γ₀ 0 = lp.fromLienard (z₀, u₀))
    (hw_r₀ : so.w r₀ = (z₀, u₀))
    (hw_nohit : ∀ r ∈ Set.Ioo 0 so.T_L, so.w (r + r₀) ≠ (z₀, u₀)) :
    ∃ r₅ : ℝ, 0 < r₅ ∧ ∀ s ∈ Set.Ioo (-r₅) r₅, ∀ t ∈ Set.Icc η (lp.δ * so.T_L - η / 2),
      qf.flow (X, lp.fromLienard (z₀, u₀) + s • (0, 1 / (z₀ * lp.δ))) t ∉
        (fun u => lp.fromLienard (z₀, u₀) + u • (0, 1 / (z₀ * lp.δ))) '' Set.Ioo (-r₅) r₅ := by
  let p₀ := lp.fromLienard (z₀, u₀)
  let n : ℝ × ℝ := (0, 1 / (z₀ * lp.δ))
  let T₀ := lp.δ * so.T_L
  by_contra hno
  push Not at hno
  have hex : ∀ m : ℕ, ∃ (s u t : ℝ), s ∈ Set.Ioo (-(1 / ((m : ℝ) + 1))) (1 / ((m : ℝ) + 1)) ∧
      u ∈ Set.Ioo (-(1 / ((m : ℝ) + 1))) (1 / ((m : ℝ) + 1)) ∧
      t ∈ Set.Icc η (T₀ - η / 2) ∧ qf.flow (X, p₀ + s • n) t = p₀ + u • n := fun m => by
    obtain ⟨s, hs, t, ht, u, hu, hEq⟩ := hno ((1 : ℝ) / ((m : ℝ) + 1)) (by positivity)
    exact ⟨s, u, t, hs, hu, ht, hEq.symm⟩
  choose s u t hs_m hu_m ht_m hEq_m using hex
  obtain ⟨t_star, ht_star_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq ht_m
  have hs_lim : Tendsto (fun m => s (φ m)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun m hm => ?_⟩
    have hlt := abs_lt.mpr (hs_m (φ m))
    have hphi : (N : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast hm.trans (hφ_mono.id_le m)
    have hpos : 0 < (φ m : ℝ) + 1 := by positivity
    rw [Real.dist_eq, sub_zero]
    refine hlt.trans ?_
    rw [div_lt_iff₀ hpos]
    have : 1 < ε * ((N : ℝ) + 1) := by
      have := (div_lt_iff₀ hε).mp hN
      nlinarith [hε]
    nlinarith [hε]
  have hu_lim : Tendsto (fun m => u (φ m)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun m hm => ?_⟩
    have hlt := abs_lt.mpr (hu_m (φ m))
    have hphi : (N : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast hm.trans (hφ_mono.id_le m)
    have hpos : 0 < (φ m : ℝ) + 1 := by positivity
    rw [Real.dist_eq, sub_zero]
    refine hlt.trans ?_
    rw [div_lt_iff₀ hpos]
    have : 1 < ε * ((N : ℝ) + 1) := by
      have := (div_lt_iff₀ hε).mp hN
      nlinarith [hε]
    nlinarith [hε]
  have hflow_at : ContinuousAt (fun q : ℝ × QuadField × (ℝ × ℝ) => qf.flow q.2 q.1) (t_star, X, p₀) :=
    (qf.flow_joint_contDiffAt t_star ⟨by linarith [ht_star_mem.1], by linarith [ht_star_mem.2]⟩).continuousAt
  have harg_lim : Tendsto (fun m => (t (φ m), X, p₀ + s (φ m) • n)) atTop (𝓝 (t_star, X, p₀)) := by
    have hsmul : Tendsto (fun m => s (φ m) • n) atTop (𝓝 ((0 : ℝ) • n)) := hs_lim.smul_const n
    rw [zero_smul] at hsmul
    have hp : Tendsto (fun m => p₀ + s (φ m) • n) atTop (𝓝 p₀) := by
      simpa [add_zero] using (tendsto_const_nhds (x := p₀)).add hsmul
    exact hφ_lim.prodMk_nhds ((tendsto_const_nhds (x := X)).prodMk_nhds hp)
  have hlhs : Tendsto (fun m => qf.flow (X, p₀ + s (φ m) • n) (t (φ m))) atTop (𝓝 (qf.flow (X, p₀) t_star)) :=
    hflow_at.tendsto.comp harg_lim
  have hrhs : Tendsto (fun m => p₀ + u (φ m) • n) atTop (𝓝 p₀) := by
    have hsmul : Tendsto (fun m => u (φ m) • n) atTop (𝓝 ((0 : ℝ) • n)) := hu_lim.smul_const n
    rw [zero_smul] at hsmul
    simpa [add_zero] using (tendsto_const_nhds (x := p₀)).add hsmul
  have hfl_eq : qf.flow (X, p₀) t_star = p₀ :=
    tendsto_nhds_unique (hlhs.congr (fun m => hEq_m (φ m))) hrhs
  have hγ_eq : γ₀ t_star = p₀ := by
    rwa [qf.flow_self t_star ⟨by linarith [ht_star_mem.1], by linarith [ht_star_mem.2]⟩] at hfl_eq
  have heq_γ : so.γ (t_star + lp.δ * r₀) = so.γ (lp.δ * r₀) := by
    simpa [hγ₀_def] using hγ_eq.trans hγ₀_0.symm
  have htr : so.w (t_star / lp.δ + r₀) = so.w r₀ := by
    simp only [so.hw_def, mul_add, mul_div_cancel₀ _ lp.hδ_pos.ne']
    exact congrArg lp.toLienard heq_γ
  have hz_eq : t_star / lp.δ ∈ Set.Ioo 0 so.T_L := by
    refine ⟨div_pos (lt_of_lt_of_le hη ht_star_mem.1) lp.hδ_pos, ?_⟩
    rw [div_lt_iff₀ lp.hδ_pos, mul_comm]; linarith [ht_star_mem.2, hη]
  exact hw_nohit (t_star / lp.δ) hz_eq (htr.trans hw_r₀)

private lemma lienard_section_left_avoid {a b : ℝ} {X : QuadField} {x₀ : ℝ × ℝ} {γ₀ : ℝ → ℝ × ℝ}
    (qf : QuadFlow a b X x₀ γ₀) {p₀ n : ℝ × ℝ} {s r₁ η τ_s : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ τ_s) (hτ_ub : τ_s < b) (ha_neg : a < 0)
    (hη_r1 : η ≤ r₁ / 2) (hs_r1 : |s| < r₁ / 2) (hr₁ : 0 < r₁)
    (hr₁_spec : Metric.ball (0, 0) r₁ ⊆ {x : ℝ × ℝ | (X.eval (qf.flow (X, p₀ + x.1 • n) x.2)).1 ≠ 0})
    (hflow_ode_s : ∀ t ∈ Set.Ioo a b, HasDerivAt (qf.flow (X, p₀ + s • n)) (X.eval (qf.flow (X, p₀ + s • n) t)) t)
    (hflow_0_s : qf.flow (X, p₀ + s • n) 0 = p₀ + s • n) (hn1 : n.1 = 0) :
    ∀ t ∈ Set.Ioo 0 η, ∀ u : ℝ, qf.flow (X, p₀ + s • n) t ≠ p₀ + u • n := by
  intro t ht u heq
  have h_fst_deriv : ∀ r ∈ Set.Ioo a b,
      HasDerivAt (fun x => (qf.flow (X, p₀ + s • n) x).1) (X.eval (qf.flow (X, p₀ + s • n) r)).1 r := fun r hr => by
    convert (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt r (hflow_ode_s r hr) <;> rfl
  have hderiv_nz : ∀ r ∈ Set.Icc 0 η, deriv (fun r => (qf.flow (X, p₀ + s • n) r).1) r ≠ 0 := by
    intro r hr
    have hsub : r ∈ Set.Ioo a b := ⟨by linarith only [hr.1, ha_neg], by linarith only [hr.2, hη_le, hτ_ub]⟩
    rw [(h_fst_deriv r hsub).deriv]
    have hball : (s, r) ∈ Metric.ball (0, 0) r₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, sup_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      have hr_abs : |r| < r₁ := by rw [abs_of_nonneg hr.1]; linarith only [hr.2, hη_r1, hr₁]
      exact ⟨by linarith only [hs_r1, hr₁], hr_abs⟩
    have hmem := hr₁_spec hball
    rw [Set.mem_setOf_eq] at hmem
    exact hmem
  have hdiff_r : ∀ r ∈ Set.Icc 0 η,
      HasDerivAt (fun r => (qf.flow (X, p₀ + s • n) r).1)
        (deriv (fun r => (qf.flow (X, p₀ + s • n) r).1) r) r := fun r hr =>
    (h_fst_deriv r ⟨by linarith only [hr.1, ha_neg], by linarith only [hr.2, hη_le, hτ_ub]⟩).differentiableAt.hasDerivAt
  have hne := strict_mono_or_anti_ne_endpoint hderiv_nz hdiff_r (Or.inl rfl) ⟨ht.1.le, ht.2.le⟩ ht.1.ne'
  apply hne
  have hfst_u : (p₀ + u • n).1 = p₀.1 := by simp [hn1]
  have hfst_0 : (p₀ + s • n).1 = p₀.1 := by simp [hn1]
  calc (qf.flow (X, p₀ + s • n) t).1 = (p₀ + u • n).1 := congrArg Prod.fst heq
    _ = p₀.1 := hfst_u
    _ = (p₀ + s • n).1 := hfst_0.symm
    _ = (qf.flow (X, p₀ + s • n) 0).1 := congrArg Prod.fst hflow_0_s.symm

private lemma lienard_section_right_avoid {a b : ℝ} {X : QuadField} {x₀ : ℝ × ℝ} {γ₀ : ℝ → ℝ × ℝ}
    (qf : QuadFlow a b X x₀ γ₀) {p₀ n : ℝ × ℝ} {s r₂ η τ_s T₀ P_s : ℝ}
    (hη_pos : 0 < η) (hη_T4 : η ≤ T₀ / 4) (hT₀_pos : 0 < T₀) (ha_neg : a < 0) (hτ_ub : τ_s < b)
    (hη_r2 : η ≤ r₂ / 2) (hs_r2 : |s| < r₂ / 2) (hr₂ : 0 < r₂) (hτ_ball : |τ_s - T₀| < η / 2)
    (hr₂_spec : Metric.ball (0, T₀) r₂ ⊆ {x : ℝ × ℝ | (X.eval (qf.flow (X, p₀ + x.1 • n) x.2)).1 ≠ 0})
    (hflow_ode_s : ∀ t ∈ Set.Ioo a b, HasDerivAt (qf.flow (X, p₀ + s • n)) (X.eval (qf.flow (X, p₀ + s • n) t)) t)
    (hflow_T_s : qf.flow (X, p₀ + s • n) τ_s = p₀ + P_s • n) (hn1 : n.1 = 0) :
    ∀ t ∈ Set.Ioo (T₀ - η / 2) τ_s, ∀ u : ℝ, qf.flow (X, p₀ + s • n) t ≠ p₀ + u • n := by
  intro t ht u heq
  have h_fst_deriv : ∀ r ∈ Set.Ioo a b,
      HasDerivAt (fun x => (qf.flow (X, p₀ + s • n) x).1) (X.eval (qf.flow (X, p₀ + s • n) r)).1 r := fun r hr => by
    convert (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt r (hflow_ode_s r hr) <;> rfl
  have hderiv_nz : ∀ r ∈ Set.Icc (T₀ - η / 2) τ_s, deriv (fun r => (qf.flow (X, p₀ + s • n) r).1) r ≠ 0 := by
    intro r hr
    have hsub : r ∈ Set.Ioo a b :=
      ⟨by linarith only [hr.1, hη_T4, hT₀_pos, ha_neg], by linarith only [hr.2, hτ_ub]⟩
    rw [(h_fst_deriv r hsub).deriv]
    have hball : (s, r) ∈ Metric.ball (0, T₀) r₂ := by
      rw [Metric.mem_ball, Prod.dist_eq, sup_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
      have h3 := abs_lt.mp hτ_ball
      have h4 : |r - T₀| ≤ η / 2 := abs_le.mpr ⟨by linarith only [hr.1], by linarith only [hr.2, h3.2]⟩
      exact ⟨by linarith only [hs_r2, hr₂], lt_of_le_of_lt h4 (by linarith only [hη_r2, hr₂])⟩
    have hmem := hr₂_spec hball
    rw [Set.mem_setOf_eq] at hmem
    exact hmem
  have hdiff_r : ∀ r ∈ Set.Icc (T₀ - η / 2) τ_s,
      HasDerivAt (fun r => (qf.flow (X, p₀ + s • n) r).1)
        (deriv (fun r => (qf.flow (X, p₀ + s • n) r).1) r) r := fun r hr =>
    (h_fst_deriv r ⟨by linarith only [hr.1, hη_T4, hT₀_pos, ha_neg], by linarith only [hr.2, hτ_ub]⟩).differentiableAt.hasDerivAt
  have hne := strict_mono_or_anti_ne_endpoint hderiv_nz hdiff_r (Or.inr rfl) ⟨ht.1.le, ht.2.le⟩ ht.2.ne
  apply hne
  have hfst_u : (p₀ + u • n).1 = p₀.1 := by simp [hn1]
  have hfst_P : (p₀ + P_s • n).1 = p₀.1 := by simp [hn1]
  calc (qf.flow (X, p₀ + s • n) t).1 = (p₀ + u • n).1 := congrArg Prod.fst heq
    _ = p₀.1 := hfst_u
    _ = (p₀ + P_s • n).1 := hfst_P.symm
    _ = (qf.flow (X, p₀ + s • n) τ_s).1 := congrArg Prod.fst hflow_T_s.symm

/-- Any smooth Liénard return map `(P_L, T_L)` on `{z = z₀}` near `u₀ ∈ {v_pos z₀, -v_neg z₀}`
yields `IsFirstReturnMap` in the original `(x, y)` coordinates with affine section `{z = z₀}`. -/
lemma lienard_section_isFirstReturnMap (lp : LienardParams) (wr : WellRootData lp)
    {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ) {z₀ u₀ : ℝ}
    (hz₀ : z₀ ∈ Set.Ioo so.m so.n) (hu₀ : u₀ = so.v_pos z₀ ∨ u₀ = -so.v_neg z₀)
    {P_L T_L : ℝ → ℝ} {δ' : ℝ} (hδ' : 0 < δ')
    (hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) P_L (Set.Ioo (u₀ - δ') (u₀ + δ')))
    (hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_L (Set.Ioo (u₀ - δ') (u₀ + δ')))
    (hP₀ : P_L u₀ = u₀) (hT₀ : T_L u₀ = so.T_L)
    (hsol : ∀ u ∈ Set.Ioo (u₀ - δ') (u₀ + δ'), ∃ w_sol : ℝ → ℝ × ℝ,
      (∀ r ∈ Set.Icc 0 (T_L u),
        HasDerivAt w_sol ((w_sol r).2, lp.F (w_sol r).1 + lp.G (w_sol r).1 * (w_sol r).2) r ∧
        0 < (w_sol r).1) ∧
      w_sol 0 = (z₀, u) ∧ w_sol (T_L u) = (z₀, P_L u) ∧ 0 < T_L u) :
    ∃ δ'' ∈ Set.Ioc 0 δ',
      IsFirstReturnMap (normalField lp.toNormalParams) Γ
        (lp.fromLienard (z₀, u₀)) (0, 1 / (z₀ * lp.δ)) (lp.δ * so.T_L)
        (fun s => P_L (u₀ + s) - u₀) (fun s => lp.δ * T_L (u₀ + s)) δ'' := by
  have hz₀_pos : 0 < z₀ := so.hm_pos.trans hz₀.1
  have hu₀_ne : u₀ ≠ 0 := by
    rcases hu₀ with rfl | rfl
    · exact (so.hv_Ioo_pos z₀ hz₀).1.ne'
    · exact neg_ne_zero.mpr (so.hv_Ioo_pos z₀ hz₀).2.ne'
  obtain ⟨r₀, _, hw_r₀, hw_nohit⟩ := singleOval_time_of_z so hz₀ hu₀
  set X := normalField lp.toNormalParams
  set p₀ := lp.fromLienard (z₀, u₀)
  set n : ℝ × ℝ := (0, 1 / (z₀ * lp.δ))
  set T₀ := lp.δ * so.T_L
  have hT₀_pos : 0 < T₀ := mul_pos lp.hδ_pos (so.ht_max_Ioo.1.trans so.ht_max_Ioo.2)
  let γ₀ : ℝ → ℝ × ℝ := fun t => so.γ (t + lp.δ * r₀)
  have hγ₀_0 : γ₀ 0 = p₀ := by
    have hs_pos := so.hγ_side (lp.δ * r₀)
    have hfl := lp.fromLienard_toLienard hs_pos
    have hhw : lp.toLienard (so.γ (lp.δ * r₀)) = so.w r₀ := (so.hw_def r₀).symm
    dsimp [γ₀, p₀]
    rw [zero_add, ← hfl, hhw, hw_r₀]
  have hγ₀_min : IsMinimalPeriodParam X Γ γ₀ T₀ := by
    refine ⟨hT₀_pos, fun t => ?_, fun t => ?_, ?_, ?_, fun T hT_pos hT_per => ?_⟩
    · dsimp only [γ₀]
      have hlin : HasDerivAt (fun τ => τ + lp.δ * r₀) 1 t := by
        simpa using (hasDerivAt_id t).add_const (lp.δ * r₀)
      simpa only [Function.comp_def, one_smul] using (so.hγ_ode (t + lp.δ * r₀)).scomp t hlin
    · dsimp only [γ₀]
      rw [show t + T₀ + lp.δ * r₀ = (t + lp.δ * r₀) + lp.δ * so.T_L by simp [T₀]; ring]
      exact so.hγ_per (t + lp.δ * r₀)
    · rw [so.hγ_range]; ext q; constructor
      · rintro ⟨t, rfl⟩; exact ⟨t - lp.δ * r₀, by simp [γ₀]⟩
      · rintro ⟨t, rfl⟩; exact ⟨t + lp.δ * r₀, by simp [γ₀]⟩
    · have ht_ne : so.w (so.t_max + r₀) ≠ so.w r₀ := by
        intro heq
        exact hw_nohit so.t_max so.ht_max_Ioo (by rw [heq, hw_r₀])
      refine ⟨lp.δ * so.t_max, fun heq => ?_⟩
      apply ht_ne
      simp only [so.hw_def, mul_add]
      exact congrArg lp.toLienard (by simpa [γ₀] using heq)
    · have hper_w : ∀ r, so.w (r + T / lp.δ) = so.w r := fun r => by
        simp only [so.hw_def, mul_add, mul_div_cancel₀ _ lp.hδ_pos.ne']
        have := hT_per (lp.δ * r - lp.δ * r₀)
        simpa [γ₀, sub_add_cancel, add_assoc] using congrArg lp.toLienard this
      have hle := so.hw_minper (T / lp.δ) (div_pos hT_pos lp.hδ_pos) hper_w
      rw [le_div_iff₀ lp.hδ_pos, mul_comm] at hle
      exact hle
  have hp₀_mem : p₀ ∈ Γ := by
    dsimp only [γ₀] at hγ₀_0
    rw [so.hγ_range, ← hγ₀_0, zero_add]; exact ⟨lp.δ * r₀, rfl⟩
  have hdet : det2 (X.eval p₀) n ≠ 0 := lienard_fromLienard_det_ne_zero lp hz₀_pos hu₀_ne
  obtain ⟨qf⟩ := exists_quadFlow (X₀ := X) (a := -1) (b := T₀ + 1)
    (by norm_num) (by linarith) hγ₀_0 (fun t _ => hγ₀_min.2.1 t)
  have hX_p₀_fst : (X.eval p₀).1 ≠ 0 := by
    intro h0; apply hdet; simp [det2, h0, n]
  have hflow_cont : ContinuousAt (fun q : ℝ × QuadField × (ℝ × ℝ) => qf.flow q.2 q.1) (0, X, p₀) :=
    (qf.flow_joint_contDiffAt 0 ⟨by norm_num, by linarith [hT₀_pos]⟩).continuousAt
  have hflow_cont_T : ContinuousAt (fun q : ℝ × QuadField × (ℝ × ℝ) => qf.flow q.2 q.1) (T₀, X, p₀) :=
    (qf.flow_joint_contDiffAt T₀ ⟨by linarith, by linarith⟩).continuousAt
  have hzero_0 : qf.flow (X, p₀) 0 = p₀ := by rw [qf.flow_self 0 ⟨by norm_num, by linarith⟩, hγ₀_0]
  have hzero_T : qf.flow (X, p₀) T₀ = p₀ := by
    rw [qf.flow_self T₀ ⟨by linarith, by linarith⟩]; simpa [hγ₀_0] using hγ₀_min.2.2.1 0
  have hfst_eval_cont : Continuous (fun q : ℝ × ℝ => (X.eval q).1) :=
    continuous_fst.comp (QuadField.continuous_eval X)
  have hX_near0 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), (X.eval (qf.flow (X, p₀ + q.1 • n) q.2)).1 ≠ 0 := by
    have hmap : ContinuousAt (fun q : ℝ × ℝ => (q.2, X, p₀ + q.1 • n)) (0, 0) :=
      continuousAt_snd.prodMk (continuousAt_const.prodMk
        (continuousAt_const.add (continuousAt_fst.smul continuousAt_const)))
    have ht_map : Tendsto (fun q : ℝ × ℝ => (q.2, X, p₀ + q.1 • n)) (𝓝 (0, 0)) (𝓝 (0, X, p₀)) := by
      simpa [zero_smul, add_zero] using hmap.tendsto
    have hcomp : Tendsto (fun q : ℝ × ℝ => (X.eval (qf.flow (X, p₀ + q.1 • n) q.2)).1)
        (𝓝 (0, 0)) (𝓝 (X.eval (qf.flow (X, p₀) 0)).1) :=
      hfst_eval_cont.continuousAt.tendsto.comp (hflow_cont.tendsto.comp ht_map)
    exact hcomp.eventually_ne (by simpa [hzero_0] using hX_p₀_fst)
  have hX_nearT : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, T₀), (X.eval (qf.flow (X, p₀ + q.1 • n) q.2)).1 ≠ 0 := by
    have hmap : ContinuousAt (fun q : ℝ × ℝ => (q.2, X, p₀ + q.1 • n)) (0, T₀) :=
      continuousAt_snd.prodMk (continuousAt_const.prodMk
        (continuousAt_const.add (continuousAt_fst.smul continuousAt_const)))
    have ht_map : Tendsto (fun q : ℝ × ℝ => (q.2, X, p₀ + q.1 • n)) (𝓝 (0, T₀)) (𝓝 (T₀, X, p₀)) := by
      simpa [zero_smul, add_zero] using hmap.tendsto
    have hcomp : Tendsto (fun q : ℝ × ℝ => (X.eval (qf.flow (X, p₀ + q.1 • n) q.2)).1)
        (𝓝 (0, T₀)) (𝓝 (X.eval (qf.flow (X, p₀) T₀)).1) :=
      hfst_eval_cont.continuousAt.tendsto.comp (hflow_cont_T.tendsto.comp ht_map)
    exact hcomp.eventually_ne (by simpa [hzero_T] using hX_p₀_fst)
  have h_ode_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
      (∀ t ∈ Set.Ioo (-1 : ℝ) (T₀ + 1), HasDerivAt (qf.flow (X, p₀ + s • n))
        (X.eval (qf.flow (X, p₀ + s • n) t)) t) ∧
      qf.flow (X, p₀ + s • n) 0 = p₀ + s • n := by
    have hmap : ContinuousAt (fun s : ℝ => (X, p₀ + s • n)) 0 :=
      continuousAt_const.prodMk (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
    have ht_map : Tendsto (fun s : ℝ => (X, p₀ + s • n)) (𝓝 (0 : ℝ)) (𝓝 (X, p₀)) := by
      simpa [zero_smul, add_zero] using hmap.tendsto
    exact ht_map.eventually (qf.flow_hasDerivAt.and qf.flow_zero)
  rcases Metric.nhds_basis_ball.mem_iff.1 hX_near0 with ⟨r₁, hr₁, hr₁_spec⟩
  rcases Metric.nhds_basis_ball.mem_iff.1 hX_nearT with ⟨r₂, hr₂, hr₂_spec⟩
  rcases Metric.nhds_basis_ball.mem_iff.1 h_ode_ev with ⟨r₃, hr₃, hr₃_spec⟩
  let η := min (min (r₁ / 2) (r₂ / 2)) (T₀ / 4)
  have hη : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hτ_cont : ContinuousAt (fun s => lp.δ * T_L (u₀ + s)) 0 := by
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => lp.δ * T_L (u₀ + s)) 0 := by
      refine contDiffAt_const.mul ((hT_cd.contDiffAt (isOpen_Ioo.mem_nhds ?_)).comp 0
        (contDiffAt_const.add contDiffAt_id))
      exact ⟨by linarith, by linarith⟩
    exact hcd.continuousAt
  have hτ_near : ∀ᶠ s in 𝓝 (0 : ℝ),
      |lp.δ * T_L (u₀ + s) - T₀| < η / 2 ∧ lp.δ * T_L (u₀ + s) ∈ Set.Ioo 0 (T₀ + 1) := by
    have h0 : lp.δ * T_L (u₀ + 0) = T₀ := by simp [hT₀, T₀]
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), lp.δ * T_L (u₀ + s) ∈ Metric.ball T₀ (η / 2) :=
      hτ_cont.preimage_mem_nhds (by rw [h0]; exact Metric.ball_mem_nhds T₀ (by positivity))
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), lp.δ * T_L (u₀ + s) ∈ Set.Ioo 0 (T₀ + 1) :=
      hτ_cont.preimage_mem_nhds (by rw [h0]; exact isOpen_Ioo.mem_nhds ⟨hT₀_pos, by linarith⟩)
    filter_upwards [h1, h2] with s hs1 hs2
    exact ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hs1, hs2⟩
  rcases Metric.nhds_basis_ball.mem_iff.1 hτ_near with ⟨r₄, hr₄, hr₄_spec⟩
  obtain ⟨r₅, hr₅, h_mid⟩ := lienard_section_mid_avoid so z₀ u₀ r₀ η qf hη
    (by linarith [min_le_right (min (r₁ / 2) (r₂ / 2)) (T₀ / 4)])
    (fun t => rfl) hγ₀_0 hw_r₀ hw_nohit
  let δ'' := min δ' (min (min (r₁ / 2) (r₂ / 2)) (min r₃ (min r₄ r₅)))
  have hδ'' : 0 < δ'' := lt_min hδ' (lt_min (lt_min (by positivity) (by positivity)) (lt_min hr₃ (lt_min hr₄ hr₅)))
  have hδ''_le_δ' : δ'' ≤ δ' := min_le_left _ _
  have hδ''_le_min : δ'' ≤ min (min (r₁ / 2) (r₂ / 2)) (min r₃ (min r₄ r₅)) := min_le_right _ _
  have hδ''_le_r12 : δ'' ≤ min (r₁ / 2) (r₂ / 2) := hδ''_le_min.trans (min_le_left _ _)
  have hδ''_le_r345 : δ'' ≤ min r₃ (min r₄ r₅) := hδ''_le_min.trans (min_le_right _ _)
  have hδ''_le_r1 : δ'' ≤ r₁ / 2 := hδ''_le_r12.trans (min_le_left _ _)
  have hδ''_le_r2 : δ'' ≤ r₂ / 2 := hδ''_le_r12.trans (min_le_right _ _)
  have hδ''_le_r3 : δ'' ≤ r₃ := hδ''_le_r345.trans (min_le_left _ _)
  have hδ''_le_r45 : δ'' ≤ min r₄ r₅ := hδ''_le_r345.trans (min_le_right _ _)
  have hδ''_le_r4 : δ'' ≤ r₄ := hδ''_le_r45.trans (min_le_left _ _)
  have hδ''_le_r5 : δ'' ≤ r₅ := hδ''_le_r45.trans (min_le_right _ _)
  have hδ''_sub : ∀ s ∈ Set.Ioo (-δ'') δ'', u₀ + s ∈ Set.Ioo (u₀ - δ') (u₀ + δ') := fun s hs =>
    ⟨by linarith only [hs.1, hδ''_le_δ'], by linarith only [hs.2, hδ''_le_δ']⟩
  refine ⟨δ'', ⟨hδ'', hδ''_le_δ'⟩, hp₀_mem, ⟨γ₀, hγ₀_0, hγ₀_min⟩, hdet, hδ'', ?_, ?_, ?_, ?_, ?_⟩
  · exact (hP_cd.comp (contDiffOn_const.add contDiffOn_id) hδ''_sub).sub contDiffOn_const
  · exact contDiffOn_const.mul (hT_cd.comp (contDiffOn_const.add contDiffOn_id) hδ''_sub)
  · simp [hP₀]
  · simp [hT₀, T₀]
  · intro s hs
    have hs_r1 : |s| < r₁ / 2 := (abs_lt.mpr hs).trans_le hδ''_le_r1
    have hs_r2 : |s| < r₂ / 2 := (abs_lt.mpr hs).trans_le hδ''_le_r2
    have hs_r3 : s ∈ Metric.ball (0 : ℝ) r₃ := by
      simpa [Metric.mem_ball, Real.dist_eq] using (abs_lt.mpr hs).trans_le hδ''_le_r3
    have hs_r4 : s ∈ Metric.ball (0 : ℝ) r₄ := by
      simpa [Metric.mem_ball, Real.dist_eq] using (abs_lt.mpr hs).trans_le hδ''_le_r4
    have hs_r5 : s ∈ Set.Ioo (-r₅) r₅ := abs_lt.mp ((abs_lt.mpr hs).trans_le hδ''_le_r5)
    obtain ⟨w_sol, hw_ode, hw0, hwT, hTu_pos⟩ := hsol (u₀ + s) (hδ''_sub s hs)
    let τ_s := lp.δ * T_L (u₀ + s)
    let γ_s : ℝ → ℝ × ℝ := fun t => lp.fromLienard (w_sol (t / lp.δ))
    have hτ_s_pos : 0 < τ_s := mul_pos lp.hδ_pos hTu_pos
    have hγ_ode : ∀ t ∈ Set.Icc 0 τ_s, HasDerivAt γ_s (X.eval (γ_s t)) t := fun t ht => by
      have hr : t / lp.δ ∈ Set.Icc 0 (T_L (u₀ + s)) :=
        ⟨div_nonneg ht.1 lp.hδ_pos.le, (div_le_iff₀ lp.hδ_pos).mpr (by linarith [ht.2])⟩
      obtain ⟨hwd, hwpos⟩ := hw_ode (t / lp.δ) hr
      exact lp.hasDerivAt_fromLienard_of_ode hwpos hwd
    have hγ_0 : γ_s 0 = p₀ + s • n := by
      dsimp [γ_s, p₀, n]; rw [zero_div, hw0]; exact lienard_fromLienard_affine lp z₀ u₀ s
    have hγ_T : γ_s τ_s = p₀ + (P_L (u₀ + s) - u₀) • n := by
      dsimp [γ_s, τ_s, p₀, n]; rw [mul_div_cancel_left₀ _ lp.hδ_pos.ne', hwT]
      simpa [add_sub_cancel] using lienard_fromLienard_affine lp z₀ u₀ (P_L (u₀ + s) - u₀)
    obtain ⟨hτ_ball, hτ_Ioo⟩ := hr₄_spec hs_r4
    obtain ⟨hflow_ode_s, hflow_0_s⟩ := hr₃_spec hs_r3
    have huniq_s : ∀ t ∈ Set.Icc 0 τ_s, γ_s t = qf.flow (X, p₀ + s • n) t := fun t ht => by
      have hsub : Set.Icc 0 τ_s ⊆ Set.Ioo (-1 : ℝ) (T₀ + 1) := fun r hr =>
        ⟨by linarith [hr.1], by linarith [hr.2, hτ_Ioo.2]⟩
      exact quadField_ode_unique (X := X) isPreconnected_Icc (left_mem_Icc.mpr hτ_s_pos.le)
        (fun r hr => (hγ_ode r hr).hasDerivWithinAt)
        (fun r hr => (hflow_ode_s r (hsub hr)).hasDerivWithinAt)
        (by rw [hγ_0, hflow_0_s]) t ht
    refine ⟨γ_s, hγ_ode, hγ_0, hγ_T, hτ_s_pos, fun t ht hmem => ?_⟩
    rcases hmem with ⟨u, hu, hγ_eq_u⟩
    rw [huniq_s t ⟨ht.1.le, ht.2.le⟩] at hγ_eq_u
    have hfst_u : (p₀ + u • n).1 = p₀.1 := by simp [n]
    have hη_r1 : η ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hη_r2 : η ≤ r₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hη_T4 : η ≤ T₀ / 4 := min_le_right _ _
    rcases lt_or_ge t η with ht1 | h_ge
    · have hη_le_τ : η ≤ τ_s := by linarith only [abs_lt.mp hτ_ball, hη_T4, hη]
      exact lienard_section_left_avoid qf hη hη_le_τ hτ_Ioo.2 (by norm_num)
        hη_r1 hs_r1 hr₁ hr₁_spec hflow_ode_s hflow_0_s rfl t ⟨ht.1, ht1⟩ u hγ_eq_u.symm
    · rcases le_or_gt t (T₀ - η / 2) with ht2 | ht3
      · have hu_r5 : u ∈ Set.Ioo (-r₅) r₅ := abs_lt.mp ((abs_lt.mpr hu).trans_le hδ''_le_r5)
        exact h_mid s hs_r5 t ⟨h_ge, ht2⟩ ⟨u, hu_r5, hγ_eq_u⟩
      · have hflow_T_s : qf.flow (X, p₀ + s • n) τ_s = p₀ + (P_L (u₀ + s) - u₀) • n := by
          rw [← huniq_s τ_s ⟨hτ_s_pos.le, le_rfl⟩, hγ_T]
        exact lienard_section_right_avoid qf hη hη_T4 hT₀_pos (by norm_num) hτ_Ioo.2
          hη_r2 hs_r2 hr₂ hτ_ball hr₂_spec hflow_ode_s hflow_T_s rfl t ⟨ht3, ht.2⟩ u hγ_eq_u.symm

end SmoothReturn

end TwoSaddlePairs

