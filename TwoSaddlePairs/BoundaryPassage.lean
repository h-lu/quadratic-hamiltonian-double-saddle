module

public import TwoSaddlePairs.Matching

@[expose] public section

/-!
# Boundary passage and slope property (`prop:slope`, `lem:local`, `sec:count`)

This module proves:
1. Moving-upper-endpoint parametric differentiation and the derivative bound for `R_1`.
2. Case 1 (`a / m → ℓ₀ < 1`) rescaled inner integral and derivative asymptotics.
3. Case 2 (`a / m → 1`) saddle passage lemma (`lem:local`) and asymptotics.
4. `prop_slope`: at every sequence `a < m → 0` with `L_crit op lp m = 0` and `wA ≠ 0`,
   eventually `lp.A * deriv (L_crit op lp) m > 0`.
5. `no_three_boundary_cycles`: no three boundary limit cycles (counted with multiplicity)
   can coexist on one side near the base field.
-/

namespace TwoSaddlePairs

open Filter Topology Set MeasureTheory

section BoundaryPassageHelpers

/-- Chain rule along a pair of differentiable curves into a `C^∞` function on `ℝ × ℝ`. -/
lemma hasDerivAt_comp_of_contDiffAt_prod {f : ℝ × ℝ → ℝ} {z₀ m₀ : ℝ}
    (hcd : ContDiffAt ℝ (⊤ : ℕ∞) f (z₀, m₀))
    {γ₁ γ₂ : ℝ → ℝ} {γ₁' γ₂' : ℝ}
    (hγ₁_eq : γ₁ m₀ = z₀) (hγ₂_eq : γ₂ m₀ = m₀)
    (hγ₁ : HasDerivAt γ₁ γ₁' m₀) (hγ₂ : HasDerivAt γ₂ γ₂' m₀) :
    HasDerivAt (fun x => f (γ₁ x, γ₂ x))
      (γ₁' * deriv (fun z => f (z, m₀)) z₀ + γ₂' * deriv (fun x => f (z₀, x)) m₀) m₀ := by
  have hf : HasFDerivAt f (fderiv ℝ f (z₀, m₀)) (z₀, m₀) :=
    (hcd.differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun z => f (z, m₀)) (fderiv ℝ f (z₀, m₀) (1, 0)) z₀ := by
    have hp : HasDerivAt (fun z => (z, m₀)) (1, 0) z₀ :=
      (hasDerivAt_id z₀).prodMk (hasDerivAt_const z₀ m₀)
    exact hf.comp_hasDerivAt z₀ hp
  have h2 : HasDerivAt (fun x => f (z₀, x)) (fderiv ℝ f (z₀, m₀) (0, 1)) m₀ := by
    have hp : HasDerivAt (fun x => (z₀, x)) (0, 1) m₀ :=
      (hasDerivAt_const m₀ z₀).prodMk (hasDerivAt_id m₀)
    exact hf.comp_hasDerivAt m₀ hp
  have hf' : HasFDerivAt f (fderiv ℝ f (z₀, m₀)) (γ₁ m₀, γ₂ m₀) := by
    rw [hγ₁_eq, hγ₂_eq]; exact hf
  have hp : HasDerivAt (fun x => (γ₁ x, γ₂ x)) (γ₁', γ₂') m₀ := hγ₁.prodMk hγ₂
  have hc := hf'.comp_hasDerivAt m₀ hp
  have hvec : (γ₁', γ₂') = γ₁' • ((1 : ℝ), (0 : ℝ)) + γ₂' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  refine hc.congr_deriv ?_
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← h1.deriv, ← h2.deriv]

private lemma upper_moving_tail_hasDerivAt {m₀ r_mid R_hi r₁' : ℝ}
    {r₁ : ℝ → ℝ} (hr₁ : HasDerivAt r₁ r₁' m₀)
    (hr_mid : r_mid < r₁ m₀) (hr1_hi : r₁ m₀ < R_hi)
    {s : Set ℝ} (hs : s ∈ 𝓝 m₀) (hr₁_mem : ∀ x ∈ s, r₁ x ∈ Set.Icc r_mid R_hi)
    {g : ℝ → ℝ → ℝ} (hg_cont : ContinuousOn (Function.uncurry g) (s ×ˢ Set.Icc r_mid R_hi)) :
    HasDerivAt (fun x => ∫ t in r₁ m₀..r₁ x, g x t) (r₁' * g m₀ (r₁ m₀)) m₀ := by
  let c := g m₀ (r₁ m₀)
  have hlin : HasDerivAt (fun x => (r₁ x - r₁ m₀) * c) (r₁' * c) m₀ :=
    (hr₁.sub_const (r₁ m₀)).mul_const c
  have hprod_nhds : s ×ˢ Set.Icc r_mid R_hi ∈ 𝓝 (m₀, r₁ m₀) := by
    rw [nhds_prod_eq]; exact Filter.prod_mem_prod hs (Icc_mem_nhds hr_mid hr1_hi)
  have hg_ca : ContinuousAt (Function.uncurry g) (m₀, r₁ m₀) :=
    hg_cont.continuousAt hprod_nhds
  have hlitt : (fun x => (∫ t in r₁ m₀..r₁ x, g x t) - (r₁ x - r₁ m₀) * c) =o[𝓝 m₀]
      fun x => x - m₀ := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let K : ℝ := |r₁'| + 1
    have hK_pos : 0 < K := by positivity
    let δ_g : ℝ := ε / K
    have hδg_pos : 0 < δ_g := div_pos hε hK_pos
    obtain ⟨η, hη_pos, hη_bd⟩ := Metric.continuousAt_iff.1 hg_ca δ_g hδg_pos
    have hr₁_lip : ∀ᶠ x in 𝓝 m₀, |r₁ x - r₁ m₀| ≤ K * |x - m₀| := by
      filter_upwards [((hasDerivAt_iff_isLittleO).1 hr₁).bound (by norm_num : (0 : ℝ) < 1)] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, one_mul] at hx
      calc |r₁ x - r₁ m₀| = |(r₁ x - r₁ m₀ - (x - m₀) * r₁') + r₁' * (x - m₀)| := by ring_nf
        _ ≤ |r₁ x - r₁ m₀ - (x - m₀) * r₁'| + |r₁' * (x - m₀)| := abs_add_le _ _
        _ ≤ |x - m₀| + |r₁'| * |x - m₀| := by rw [abs_mul]; linarith [hx]
        _ = K * |x - m₀| := by dsimp [K]; ring
    have hx_ball : ∀ᶠ x in 𝓝 m₀, dist x m₀ < η := Metric.ball_mem_nhds m₀ hη_pos
    have hr_ball : ∀ᶠ x in 𝓝 m₀, dist (r₁ x) (r₁ m₀) < η :=
      hr₁.continuousAt.eventually (Metric.ball_mem_nhds (r₁ m₀) hη_pos)
    filter_upwards [hs, hr₁_lip, hx_ball, hr_ball] with x hxs hlip hxb hrb
    have hm₀_mem : m₀ ∈ s := mem_of_mem_nhds hs
    have hr₀_mem : r₁ m₀ ∈ Set.Icc r_mid R_hi := hr₁_mem m₀ hm₀_mem
    have hrx_mem : r₁ x ∈ Set.Icc r_mid R_hi := hr₁_mem x hxs
    have hsub_icc : Set.uIcc (r₁ m₀) (r₁ x) ⊆ Set.Icc r_mid R_hi :=
      Set.uIcc_subset_Icc hr₀_mem hrx_mem
    have hg_int : IntervalIntegrable (g x) volume (r₁ m₀) (r₁ x) := by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      exact (hg_cont (x, t) ⟨hxs, hsub_icc ht⟩).comp
        (continuousAt_const.prodMk continuousAt_id).continuousWithinAt
        (fun y hy => ⟨hxs, hsub_icc hy⟩)
    have hsub_int : (∫ t in r₁ m₀..r₁ x, g x t) - (r₁ x - r₁ m₀) * c =
        ∫ t in r₁ m₀..r₁ x, (g x t - c) := by
      have hconst : ∫ t in r₁ m₀..r₁ x, c = (r₁ x - r₁ m₀) * c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hconst, ← intervalIntegral.integral_sub hg_int intervalIntegrable_const]
    have hpt : ∀ t ∈ Set.uIoc (r₁ m₀) (r₁ x), ‖g x t - c‖ ≤ δ_g := fun t ht => by
      have ht_dist : dist t (r₁ m₀) < η := by
        have h1 : |t - r₁ m₀| ≤ |r₁ x - r₁ m₀| := by
          rcases Set.mem_uIoc.1 ht with h | h
          · rw [abs_of_pos (sub_pos.2 h.1), abs_of_pos (sub_pos.2 (h.1.trans_le h.2))]; linarith [h.2]
          · rw [abs_of_nonpos (sub_nonpos.2 h.2), abs_of_neg (sub_neg.2 (lt_of_lt_of_le h.1 h.2))]; linarith [h.1]
        exact h1.trans_lt (by simpa [Real.dist_eq] using hrb)
      have hq_dist : dist (x, t) (m₀, r₁ m₀) < η := max_lt hxb ht_dist
      exact (hη_bd hq_dist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := δ_g) hpt
    rw [← hsub_int] at hnorm
    calc ‖(∫ t in r₁ m₀..r₁ x, g x t) - (r₁ x - r₁ m₀) * c‖
        ≤ δ_g * |r₁ x - r₁ m₀| := hnorm
      _ ≤ δ_g * (K * |x - m₀|) := mul_le_mul_of_nonneg_left hlip hδg_pos.le
      _ = ε * ‖x - m₀‖ := by
          rw [Real.norm_eq_abs]; dsimp [δ_g]; field_simp [hK_pos.ne']
  rw [hasDerivAt_iff_isLittleO] at hlin ⊢
  have hsplit : (fun x => ((∫ t in r₁ m₀..r₁ x, g x t) - ∫ t in r₁ m₀..r₁ m₀, g m₀ t) -
      (x - m₀) • (r₁' * c)) =
      fun x => ((∫ t in r₁ m₀..r₁ x, g x t) - (r₁ x - r₁ m₀) * c) +
        ((r₁ x - r₁ m₀) * c - (r₁ m₀ - r₁ m₀) * c - (x - m₀) • (r₁' * c)) := by
    ext x; rw [intervalIntegral.integral_same]; simp only [smul_eq_mul]; ring
  refine (hlitt.add hlin).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun x => (congrFun hsplit x).symm

/-- Parametric differentiation of `x ↦ ∫ t in a..r₁ x, g x t` when `g` is dominated
on `(a, r₁ m₀]` and jointly continuous around `(m₀, r₁ m₀)`. -/
lemma hasDerivAt_integral_upper_moving {a m₀ r_mid R_hi r₁' : ℝ}
    {r₁ : ℝ → ℝ} (hr₁ : HasDerivAt r₁ r₁' m₀)
    (hr_mid : r_mid < r₁ m₀) (hr1_hi : r₁ m₀ < R_hi)
    {s : Set ℝ} (hs : s ∈ 𝓝 m₀) (hr₁_mem : ∀ x ∈ s, r₁ x ∈ Set.Icc r_mid R_hi)
    {g g' : ℝ → ℝ → ℝ} {bound : ℝ → ℝ}
    (hg_int_ev : ∀ᶠ x in 𝓝 m₀, IntervalIntegrable (g x) volume a (r₁ m₀))
    (hg'_meas : AEStronglyMeasurable (g' m₀) (volume.restrict (Set.uIoc a (r₁ m₀))))
    (hbound_int : IntervalIntegrable bound volume a (r₁ m₀))
    (hbound : ∀ᵐ t ∂volume, t ∈ Set.uIoc a (r₁ m₀) → ∀ x ∈ s, ‖g' x t‖ ≤ bound t)
    (hdiff : ∀ᵐ t ∂volume, t ∈ Set.uIoc a (r₁ m₀) → ∀ x ∈ s, HasDerivAt (fun y => g y t) (g' x t) x)
    (hg_cont : ContinuousOn (Function.uncurry g) (s ×ˢ Set.Icc r_mid R_hi)) :
    IntervalIntegrable (g' m₀) volume a (r₁ m₀) ∧
      HasDerivAt (fun x => ∫ t in a..r₁ x, g x t)
        ((∫ t in a..r₁ m₀, g' m₀ t) + r₁' * g m₀ (r₁ m₀)) m₀ := by
  have hg_meas : ∀ᶠ x in 𝓝 m₀, AEStronglyMeasurable (g x) (volume.restrict (Set.uIoc a (r₁ m₀))) :=
    hg_int_ev.mono fun _ h => h.def'.1
  have hg_int0 : IntervalIntegrable (g m₀) volume a (r₁ m₀) := hg_int_ev.self_of_nhds
  have hleft := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hg_meas hg_int0 hg'_meas hbound hbound_int hdiff
  have hright := upper_moving_tail_hasDerivAt hr₁ hr_mid hr1_hi hs hr₁_mem hg_cont
  refine ⟨hleft.1, ?_⟩
  have hev_add : (fun x => ∫ t in a..r₁ x, g x t) =ᶠ[𝓝 m₀]
      fun x => (∫ t in a..r₁ m₀, g x t) + (∫ t in r₁ m₀..r₁ x, g x t) := by
    filter_upwards [hs, hg_int_ev] with x hxs hg_int_l
    have hr₀_mem := hr₁_mem m₀ (mem_of_mem_nhds hs)
    have hrx_mem := hr₁_mem x hxs
    have hsub_icc : Set.uIcc (r₁ m₀) (r₁ x) ⊆ Set.Icc r_mid R_hi :=
      Set.uIcc_subset_Icc hr₀_mem hrx_mem
    have hg_tail : IntervalIntegrable (g x) volume (r₁ m₀) (r₁ x) := by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      exact (hg_cont (x, t) ⟨hxs, hsub_icc ht⟩).comp
        (continuousAt_const.prodMk continuousAt_id).continuousWithinAt
        (fun y hy => ⟨hxs, hsub_icc hy⟩)
    exact (intervalIntegral.integral_add_adjacent_intervals hg_int_l hg_tail).symm
  exact (hleft.2.add hright).congr_of_eventuallyEq hev_add

/-- Derivative of `R_1 op lp` with respect to `m` at `m` and its bound by `op.C_P * ‖(lp.A, lp.B, lp.C)‖`. -/
lemma hasDerivAt_R_1_bound {b₀ c₀ s c z₀ : ℝ} (op : OuterPassageData b₀ c₀ s c z₀)
    {lp : LienardParams} {a m : ℝ} (ib : InnerBounds lp a z₀)
    (ham : a < m) (hmz : m < z₀) (hdom : OuterDomMem op lp m) :
    ∃ r₁' : ℝ,
      HasDerivAt (R_1 op lp) r₁' m ∧
      |r₁'| ≤ op.C_P * ‖(lp.A, lp.B, lp.C)‖ * |deriv (fun x => thetaPos lp z₀ x) m| := by
  let L_out : (FParam × (ℝ × ℝ × ℝ)) × ℝ → ℝ := fun q => Real.log (fderiv ℝ op.P_out q ((0, 0), 1))
  let p_m := ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ m)
  have hP_cd : ContDiffAt ℝ (⊤ : ℕ∞) op.P_out p_m :=
    op.hP_cd.contDiffAt ((outerDomOpen op).mem_nhds hdom)
  have hfderiv_cd : ContDiffAt ℝ (1 : ℕ∞) (fun q => fderiv ℝ op.P_out q ((0, 0), 1)) p_m := by
    have hf := ContDiffAt.fderiv (f := fun _ q => op.P_out q) (g := id) (m := (1 : ℕ∞))
      (hP_cd.comp (p_m, p_m) contDiffAt_snd) contDiffAt_id (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ (((0 : FParam), (0 : ℝ × ℝ × ℝ)), (1 : ℝ))).contDiff.contDiffAt).comp
      p_m hf
  have hP_pos : fderiv ℝ op.P_out p_m ((0, 0), 1) ≠ 0 := by
    linarith [op.hP_deriv_lo p_m hdom]
  have hL_fderiv : HasFDerivAt L_out (fderiv ℝ L_out p_m) p_m := by
    have h1 := ((Real.hasDerivAt_log hP_pos).hasFDerivAt.comp p_m
      (hfderiv_cd.differentiableAt (by simp)).hasFDerivAt)
    exact h1.fderiv ▸ h1
  have hθ_pos := deriv_thetaPos ib ham hmz le_rfl
  have hline : HasDerivAt (fun x => ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ x))
      (deriv (fun x => thetaPos lp z₀ x) m • (((0 : FParam), (0 : ℝ × ℝ × ℝ)), (1 : ℝ))) m := by
    have hd := (hasDerivAt_const m (lpToFParam lp, (lp.A, lp.B, lp.C))).prodMk hθ_pos
    refine hd.congr_deriv ?_
    ext <;> simp [smul_zero, smul_eq_mul, mul_one, hθ_pos.deriv]
  have hc := hL_fderiv.comp_hasDerivAt m hline
  refine ⟨fderiv ℝ L_out p_m ((0, 0), 1) * deriv (fun x => thetaPos lp z₀ x) m, ?_, ?_⟩
  · refine hc.congr_deriv ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]
  · have hbd := (op.eq_Pouter p_m hdom).2
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

/-- Universal bound on `∫ x in m..z, |lp.G x| / vBranch lp σ_s x m` valid for all `a < m < z ≤ z₀`. -/
lemma integral_G_div_v_bound {lp : LienardParams} {σ_s a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    IntervalIntegrable (fun x => |lp.G x| / vBranch lp σ_s x m) volume m z ∧
    ∫ x in m..z, |lp.G x| / vBranch lp σ_s x m ≤
      (ib.e / Real.sqrt (ib.c_F / 512)) *
        (2 + Real.sqrt 2 * max 0 (Real.log ((z - a) / (m - a)))) := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hz_pos : 0 < z := hm_pos.trans hmz
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hc_pos : 0 < Real.sqrt (ib.c_F / 512) := Real.sqrt_pos.2 (div_pos ib.hcF_pos (by norm_num))
  have hv_cont := vBranch_continuousOn_z ib hσs ham hzz₀
  have hG_cont : ContinuousOn (fun x => |lp.G x|) (Set.Ioc m z) :=
    continuous_abs.comp_continuousOn (lp.contDiffOn_F_G.2.continuousOn.mono fun x hx =>
      hm_pos.trans hx.1)
  have hmeas : AEStronglyMeasurable (fun x => |lp.G x| / vBranch lp σ_s x m)
      (volume.restrict (Set.uIoc m z)) := by
    rw [Set.uIoc_of_le hmz.le]
    exact (hG_cont.div hv_cont fun x hx =>
      (vBranch_pos ib hσs ham hx.1 (hx.2.trans hzz₀)).ne').aestronglyMeasurable measurableSet_Ioc
  have hint_z : IntervalIntegrable (fun x => |lp.G x| / vBranch lp σ_s x m) volume m z := by
    have hbase := (innerTime_eq_integral ib hσs ham hmz hzz₀).1
    have hω_z_pos : 0 < omega lp z :=
      Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg lp.hσ_pos (Real.rpow_nonneg hz_pos.le _))
    have hM_nn : 0 ≤ ib.e * omega lp z := mul_nonneg ib.he_nn hω_z_pos.le
    refine (hbase.const_mul (ib.e * omega lp z)).mono_fun' hmeas ?_
    rw [Set.uIoc_of_le hmz.le]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
    have hv_pos := vBranch_pos ib hσs ham hx.1 (hx.2.trans hzz₀)
    have hG_le : |lp.G x| ≤ ib.e * omega lp x :=
      (le_add_of_nonneg_right (mul_nonneg (hm_pos.trans hx.1).le (abs_nonneg _))).trans
        (ib.hG_bd x ⟨ham.trans hx.1, hx.2.trans hzz₀⟩)
    have hω_le : omega lp x ≤ omega lp z :=
      Real.sqrt_le_sqrt (add_le_add le_rfl (Real.rpow_le_rpow (hm_pos.trans hx.1).le hx.2 lp.hk_pos.le))
    dsimp only
    rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos hv_pos]
    calc |lp.G x| / vBranch lp σ_s x m
        ≤ (ib.e * omega lp x) / vBranch lp σ_s x m :=
          div_le_div_of_nonneg_right hG_le hv_pos.le
      _ ≤ (ib.e * omega lp z) / vBranch lp σ_s x m :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hω_le ib.he_nn) hv_pos.le
      _ = (ib.e * omega lp z) * (1 / vBranch lp σ_s x m) := by ring
  refine ⟨hint_z, ?_⟩
  let z_s : ℝ := min z (2 * m - a)
  have hm_zs : m < z_s := lt_min hmz (by linarith)
  have hzs_z : z_s ≤ z := min_le_left z (2 * m - a)
  have hpt_le : ∀ x ∈ Set.Ioc m z,
      |lp.G x| / vBranch lp σ_s x m ≤
        (ib.e / Real.sqrt (ib.c_F / 512)) / Real.sqrt ((x - m) * (x - a)) := fun x hx => by
    have hv_lo := (vBranch_asymptotic ib hσs ham hx.1 (hx.2.trans hzz₀)).1
    have hω_pos : 0 < omega lp x :=
      Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg lp.hσ_pos (Real.rpow_nonneg (hm_pos.trans hx.1).le _))
    have hG_le : |lp.G x| ≤ ib.e * omega lp x :=
      (le_add_of_nonneg_right (mul_nonneg (hm_pos.trans hx.1).le (abs_nonneg _))).trans
        (ib.hG_bd x ⟨ham.trans hx.1, hx.2.trans hzz₀⟩)
    have hden_pos : 0 < Real.sqrt (ib.c_F / 512) * Real.sqrt ((x - m) * (x - a)) * omega lp x :=
      mul_pos (mul_pos hc_pos (Real.sqrt_pos.2 (mul_pos (sub_pos.2 hx.1) (sub_pos.2 (ham.trans hx.1))))) hω_pos
    calc |lp.G x| / vBranch lp σ_s x m
        ≤ (ib.e * omega lp x) / vBranch lp σ_s x m :=
          div_le_div_of_nonneg_right hG_le (vBranch_pos ib hσs ham hx.1 (hx.2.trans hzz₀)).le
      _ ≤ (ib.e * omega lp x) /
            (Real.sqrt (ib.c_F / 512) * Real.sqrt ((x - m) * (x - a)) * omega lp x) :=
          div_le_div_of_nonneg_left (mul_nonneg ib.he_nn hω_pos.le) hden_pos hv_lo
      _ = (ib.e / Real.sqrt (ib.c_F / 512)) / Real.sqrt ((x - m) * (x - a)) := by
          field_simp [hc_pos.ne', hω_pos.ne']
  have hleft_le : ∫ x in m..z_s, |lp.G x| / vBranch lp σ_s x m ≤
      2 * (ib.e / Real.sqrt (ib.c_F / 512)) := by
    let C1 : ℝ := (ib.e / Real.sqrt (ib.c_F / 512)) / Real.sqrt (m - a)
    have hC1_nn : 0 ≤ C1 := div_nonneg (div_nonneg ib.he_nn hc_pos.le) (Real.sqrt_nonneg _)
    have hpow_int : IntervalIntegrable (fun x : ℝ => C1 * (x - m) ^ (-1 / 2 : ℝ)) volume m z_s := by
      have hi : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume (m - m) (z_s - m) := by
        rw [sub_self]
        exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h1 := hi.comp_sub_right m
      simpa [C1] using h1.const_mul C1
    have hi_L := hint_z.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.2 (Or.inl ⟨hm_zs.le, hzs_z⟩)))
    have hmono : ∫ x in m..z_s, |lp.G x| / vBranch lp σ_s x m ≤
        ∫ x in m..z_s, C1 * (x - m) ^ (-1 / 2 : ℝ) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hm_zs.le hi_L hpow_int fun x hx => ?_
      have hx_lo := hpt_le x ⟨hx.1, hx.2.le.trans hzs_z⟩
      have hxm_pos : 0 < x - m := sub_pos.2 hx.1
      have hma_le : m - a ≤ x - a := by linarith [hx.1]
      have hrt_lo : Real.sqrt (x - m) * Real.sqrt (m - a) ≤ Real.sqrt ((x - m) * (x - a)) := by
        rw [← Real.sqrt_mul hxm_pos.le]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hma_le hxm_pos.le)
      calc |lp.G x| / vBranch lp σ_s x m
          ≤ (ib.e / Real.sqrt (ib.c_F / 512)) / Real.sqrt ((x - m) * (x - a)) := hx_lo
        _ ≤ (ib.e / Real.sqrt (ib.c_F / 512)) / (Real.sqrt (x - m) * Real.sqrt (m - a)) :=
            div_le_div_of_nonneg_left (div_nonneg ib.he_nn hc_pos.le)
              (mul_pos (Real.sqrt_pos.2 hxm_pos) (Real.sqrt_pos.2 hma_pos)) hrt_lo
        _ = C1 * (x - m) ^ (-1 / 2 : ℝ) := by
            dsimp [C1]; rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hxm_pos.le,
              ← Real.sqrt_eq_rpow]; field_simp [(Real.sqrt_pos.2 hxm_pos).ne', (Real.sqrt_pos.2 hma_pos).ne']
    have hval_int : ∫ x in m..z_s, (x - m) ^ (-1 / 2 : ℝ) = 2 * Real.sqrt (z_s - m) := by
      have h1 : ∫ x in m..z_s, (x - m) ^ (-1 / 2 : ℝ) =
          ∫ t in (0 : ℝ)..(z_s - m), t ^ (-1 / 2 : ℝ) := by
        rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ (-1 / 2 : ℝ)) m, sub_self]
      rw [h1, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
      rw [Real.zero_rpow (by norm_num), sub_zero, Real.sqrt_eq_rpow]
      norm_num; ring
    have hzs_sub : z_s - m ≤ m - a := by linarith [min_le_right z (2 * m - a)]
    have hrt_le : Real.sqrt (z_s - m) ≤ Real.sqrt (m - a) := Real.sqrt_le_sqrt hzs_sub
    rw [intervalIntegral.integral_const_mul, hval_int] at hmono
    calc ∫ x in m..z_s, |lp.G x| / vBranch lp σ_s x m
        ≤ C1 * (2 * Real.sqrt (z_s - m)) := hmono
      _ ≤ C1 * (2 * Real.sqrt (m - a)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrt_le (by norm_num)) hC1_nn
      _ = 2 * (ib.e / Real.sqrt (ib.c_F / 512)) := by
          dsimp [C1]; field_simp [(Real.sqrt_pos.2 hma_pos).ne']
  have hright_le : ∫ x in z_s..z, |lp.G x| / vBranch lp σ_s x m ≤
      (ib.e / Real.sqrt (ib.c_F / 512)) * Real.sqrt 2 * max 0 (Real.log ((z - a) / (m - a))) := by
    by_cases hz_le : z ≤ 2 * m - a
    · have heq : z_s = z := min_eq_left hz_le
      rw [heq, intervalIntegral.integral_same]
      exact mul_nonneg (mul_nonneg (div_nonneg ib.he_nn hc_pos.le) (Real.sqrt_nonneg 2)) (le_max_left _ _)
    · have hz_lt : 2 * m - a < z := lt_of_not_ge hz_le
      have heq : z_s = 2 * m - a := min_eq_right hz_lt.le
      rw [heq]
      let C2 : ℝ := (ib.e / Real.sqrt (ib.c_F / 512)) * Real.sqrt 2
      have hC2_nn : 0 ≤ C2 := mul_nonneg (div_nonneg ib.he_nn hc_pos.le) (Real.sqrt_nonneg 2)
      have hint_inv : IntervalIntegrable (fun x : ℝ => C2 * (x - a)⁻¹) volume (2 * m - a) z := by
        have hcont : ContinuousOn (fun x : ℝ => C2 * (x - a)⁻¹) (Set.uIcc (2 * m - a) z) := by
          rw [Set.uIcc_of_le hz_lt.le]
          exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun x hx => by
            dsimp; linarith [hx.1, hma_pos])
        exact hcont.intervalIntegrable
      have hi_R := hint_z.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.2 (Or.inl ⟨hm_zs.le, hzs_z⟩)) Set.right_mem_uIcc)
      rw [heq] at hi_R
      have hmono : ∫ x in (2 * m - a)..z, |lp.G x| / vBranch lp σ_s x m ≤
          ∫ x in (2 * m - a)..z, C2 * (x - a)⁻¹ := by
        refine intervalIntegral.integral_mono_on hz_lt.le hi_R hint_inv fun x hx => ?_
        have hxm_pos : m < x := by linarith [hx.1, hma_pos]
        have hx_lo := hpt_le x ⟨hxm_pos, hx.2⟩
        have hxa_pos : 0 < x - a := by linarith [hx.1, hma_pos]
        have hxm_half : (x - a) / 2 ≤ x - m := by linarith [hx.1]
        have hprod_lo : (x - a) ^ 2 / 2 ≤ (x - m) * (x - a) := by
          have h1 := mul_le_mul_of_nonneg_right hxm_half hxa_pos.le
          linarith [show (x - a) / 2 * (x - a) = (x - a) ^ 2 / 2 by ring]
        have hrt_lo : (x - a) / Real.sqrt 2 ≤ Real.sqrt ((x - m) * (x - a)) := by
          have h1 : ((x - a) / Real.sqrt 2) ^ 2 = (x - a) ^ 2 / 2 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]
          rw [← Real.sqrt_sq (div_nonneg hxa_pos.le (Real.sqrt_nonneg 2)), h1]
          exact Real.sqrt_le_sqrt hprod_lo
        calc |lp.G x| / vBranch lp σ_s x m
            ≤ (ib.e / Real.sqrt (ib.c_F / 512)) / Real.sqrt ((x - m) * (x - a)) := hx_lo
          _ ≤ (ib.e / Real.sqrt (ib.c_F / 512)) / ((x - a) / Real.sqrt 2) :=
              div_le_div_of_nonneg_left (div_nonneg ib.he_nn hc_pos.le)
                (div_pos hxa_pos (Real.sqrt_pos.2 two_pos)) hrt_lo
          _ = C2 * (x - a)⁻¹ := by
              dsimp [C2]; field_simp [(Real.sqrt_pos.2 two_pos).ne']
      have hval_inv : ∫ x in (2 * m - a)..z, (x - a)⁻¹ = Real.log ((z - a) / (2 * (m - a))) := by
        have h1 : ∫ x in (2 * m - a)..z, (x - a)⁻¹ = ∫ t in (2 * (m - a))..(z - a), t⁻¹ := by
          rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t⁻¹) a]
          congr 1; ring
        rw [h1, integral_inv_of_pos (by linarith) (by linarith)]
      have hlog_le : Real.log ((z - a) / (2 * (m - a))) ≤ max 0 (Real.log ((z - a) / (m - a))) := by
        have h1 : (z - a) / (2 * (m - a)) ≤ (z - a) / (m - a) :=
          div_le_div_of_nonneg_left (by linarith [hmz, hma_pos]) hma_pos (by linarith)
        have h2 : Real.log ((z - a) / (2 * (m - a))) ≤ Real.log ((z - a) / (m - a)) :=
          Real.log_le_log (div_pos (by linarith [hmz, hma_pos]) (by linarith)) h1
        exact h2.trans (le_max_right _ _)
      rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (hval_inv ▸ hlog_le) hC2_nn)
  have hi_L := hint_z.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
    (Set.mem_uIcc.2 (Or.inl ⟨hm_zs.le, hzs_z⟩)))
  have hi_R := hint_z.mono_set (Set.uIcc_subset_uIcc
    (Set.mem_uIcc.2 (Or.inl ⟨hm_zs.le, hzs_z⟩)) Set.right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_L hi_R]
  linarith

/-- Exponential bound on `|∫ G / v|`: when `ib.e ≤ Real.sqrt (ib.c_F / 512) / 8`,
`Real.exp (σ_s * ∫ G / v) ≤ Real.exp (1 / 4) * ((z - a) / (m - a)) ^ (1 / 4)`. -/
lemma exp_abs_integral_G_div_v_bound {lp : LienardParams} {σ_s a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    Real.exp |∫ x in m..z, lp.G x / vBranch lp σ_s x m| ≤
      Real.exp (1 / 4 : ℝ) * ((z - a) / (m - a)) ^ (1 / 4 : ℝ) := by
  obtain ⟨hint_abs, hbd⟩ := integral_G_div_v_bound ib hσs ham hmz hzz₀
  have hc_pos : 0 < Real.sqrt (ib.c_F / 512) := Real.sqrt_pos.2 (div_pos ib.hcF_pos (by norm_num))
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hratio_gt1 : 1 < (z - a) / (m - a) := (one_lt_div hma_pos).2 (by linarith)
  have hlog_pos : 0 < Real.log ((z - a) / (m - a)) := Real.log_pos hratio_gt1
  have hmax_eq : max 0 (Real.log ((z - a) / (m - a))) = Real.log ((z - a) / (m - a)) :=
    max_eq_right hlog_pos.le
  rw [hmax_eq] at hbd
  have he_c_le : ib.e / Real.sqrt (ib.c_F / 512) ≤ 1 / 8 :=
    (div_le_div_of_nonneg_right he_bd hc_pos.le).trans_eq (by field_simp [hc_pos.ne'])
  have hrt2_le : Real.sqrt 2 * (1 / 8 : ℝ) ≤ 1 / 4 := by
    have h1 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have habs_int : |∫ x in m..z, lp.G x / vBranch lp σ_s x m| ≤
      ∫ x in m..z, |lp.G x| / vBranch lp σ_s x m := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := m) (b := z)
      (f := fun x => lp.G x / vBranch lp σ_s x m) hmz.le
    rw [Real.norm_eq_abs] at h1
    refine h1.trans_eq ?_
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hmz.le]
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (vBranch_pos ib hσs ham hx.1 (hx.2.trans hzz₀))]
  have hexp_le : |∫ x in m..z, lp.G x / vBranch lp σ_s x m| ≤
      1 / 4 + (1 / 4 : ℝ) * Real.log ((z - a) / (m - a)) := by
    have hbd1 := habs_int.trans hbd
    have h2 : (ib.e / Real.sqrt (ib.c_F / 512)) * 2 ≤ 1 / 4 := by linarith
    have h3 : (ib.e / Real.sqrt (ib.c_F / 512)) * Real.sqrt 2 * Real.log ((z - a) / (m - a)) ≤
        (1 / 4 : ℝ) * Real.log ((z - a) / (m - a)) := by
      refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
      calc (ib.e / Real.sqrt (ib.c_F / 512)) * Real.sqrt 2
          ≤ (1 / 8 : ℝ) * Real.sqrt 2 := mul_le_mul_of_nonneg_right he_c_le (Real.sqrt_nonneg 2)
        _ ≤ 1 / 4 := by linarith
    linarith
  calc Real.exp |∫ x in m..z, lp.G x / vBranch lp σ_s x m|
      ≤ Real.exp (1 / 4 + (1 / 4 : ℝ) * Real.log ((z - a) / (m - a))) := Real.exp_le_exp.2 hexp_le
    _ = Real.exp (1 / 4 : ℝ) * Real.exp ((1 / 4 : ℝ) * Real.log ((z - a) / (m - a))) := Real.exp_add _ _
    _ = Real.exp (1 / 4 : ℝ) * ((z - a) / (m - a)) ^ (1 / 4 : ℝ) := by
        rw [mul_comm (1 / 4 : ℝ), Real.rpow_def_of_pos (zero_lt_one.trans hratio_gt1)]

/-- Exponential bound on the integrating factor along `vBranch`:
`Real.exp (σ_s * ∫ G / v) ≤ Real.exp (1 / 4) * ((z - a) / (m - a)) ^ (1 / 4)`. -/
lemma exp_integral_G_div_v_bound {lp : LienardParams} {σ_s a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    Real.exp (σ_s * ∫ x in m..z, lp.G x / vBranch lp σ_s x m) ≤
      Real.exp (1 / 4 : ℝ) * ((z - a) / (m - a)) ^ (1 / 4 : ℝ) := by
  have hs1 : |σ_s| = 1 := by rcases hσs with rfl | rfl <;> simp
  have hle : σ_s * ∫ x in m..z, lp.G x / vBranch lp σ_s x m ≤
      |∫ x in m..z, lp.G x / vBranch lp σ_s x m| := by
    calc σ_s * ∫ x in m..z, lp.G x / vBranch lp σ_s x m
        ≤ |σ_s * ∫ x in m..z, lp.G x / vBranch lp σ_s x m| := le_abs_self _
      _ = |∫ x in m..z, lp.G x / vBranch lp σ_s x m| := by rw [abs_mul, hs1, one_mul]
  exact (Real.exp_le_exp.2 hle).trans (exp_abs_integral_G_div_v_bound ib hσs he_bd ham hmz hzz₀)

lemma exp_neg_integral_G_div_v_bound {lp : LienardParams} {σ_s a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    Real.exp (-σ_s * ∫ x in m..z, lp.G x / vBranch lp σ_s x m) ≤
      Real.exp (1 / 4 : ℝ) * ((z - a) / (m - a)) ^ (1 / 4 : ℝ) := by
  have hs1 : |σ_s| = 1 := by rcases hσs with rfl | rfl <;> simp
  have hle : -σ_s * ∫ x in m..z, lp.G x / vBranch lp σ_s x m ≤
      |∫ x in m..z, lp.G x / vBranch lp σ_s x m| := by
    calc -σ_s * ∫ x in m..z, lp.G x / vBranch lp σ_s x m
        ≤ |-σ_s * ∫ x in m..z, lp.G x / vBranch lp σ_s x m| := le_abs_self _
      _ = |∫ x in m..z, lp.G x / vBranch lp σ_s x m| := by rw [abs_mul, abs_neg, hs1, one_mul]
  exact (Real.exp_le_exp.2 hle).trans (exp_abs_integral_G_div_v_bound ib hσs he_bd ham hmz hzz₀)

/-- Formula and upper bound for `deriv (fun x => thetaBranch lp σ_s z x) m`. -/
lemma deriv_thetaBranch_z_wrt_m_eq_and_bound {lp : LienardParams} {σ_s a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    deriv (fun x => thetaBranch lp σ_s z x) m =
      -lp.F m * Real.exp (σ_s * ∫ x in m..z, lp.G x / vBranch lp σ_s x m) ∧
    |deriv (fun x => thetaBranch lp σ_s z x) m| ≤
      Real.exp (1 / 4 : ℝ) * lp.F m * ((z - a) / (m - a)) ^ (1 / 4 : ℝ) := by
  have heq := (eq_var_thetaBranch ib hσs ham hmz hzz₀).deriv
  refine ⟨heq, ?_⟩
  rw [heq, abs_mul, abs_neg, abs_of_pos (ib.hF_pos ⟨ham, (hmz.trans_le hzz₀).le⟩),
    abs_of_pos (Real.exp_pos _)]
  have h1 := exp_integral_G_div_v_bound ib hσs he_bd ham hmz hzz₀
  calc lp.F m * Real.exp (σ_s * ∫ x in m..z, lp.G x / vBranch lp σ_s x m)
      ≤ lp.F m * (Real.exp (1 / 4 : ℝ) * ((z - a) / (m - a)) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (ib.hF_pos ⟨ham, (hmz.trans_le hzz₀).le⟩).le
    _ = Real.exp (1 / 4 : ℝ) * lp.F m * ((z - a) / (m - a)) ^ (1 / 4 : ℝ) := by ring

end BoundaryPassageHelpers

section CaseOne

/-- Rescaled positive/negative branch speed `w(r, m) = v_±(m r, m) / m`. -/
noncomputable def wBranch (lp : LienardParams) (σ_s r m : ℝ) : ℝ :=
  vBranch lp σ_s (m * r) m / m

/-- Logarithmic `m`-derivative of `w^2/2`: `U(r, m) = m ∂_m (w^2 / 2)`. -/
noncomputable def UBranch (lp : LienardParams) (σ_s r m : ℝ) : ℝ :=
  (r * (lp.F (m * r) + σ_s * lp.G (m * r) * vBranch lp σ_s (m * r) m) +
    deriv (fun x => thetaBranch lp σ_s (m * r) x) m) / m - wBranch lp σ_s r m ^ 2

/-- Rescaled operator `m ∂_m (F(m r) / m) = r F'(m r) - F(m r) / m`. -/
noncomputable def DF_rescaled (lp : LienardParams) (r m : ℝ) : ℝ :=
  r * deriv lp.F (m * r) - lp.F (m * r) / m

/-- Rescaled operator `m ∂_m (G(m r)) = m r G'(m r)`. -/
noncomputable def DG_rescaled (lp : LienardParams) (r m : ℝ) : ℝ :=
  m * r * deriv lp.G (m * r)

lemma wBranch_pos {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hmrz : m * r ≤ z₀) :
    0 < wBranch lp σ_s r m := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmz : m < m * r := lt_mul_of_one_lt_right hm_pos hr1
  exact div_pos (vBranch_pos ib hσs ham hmz hmrz) hm_pos

lemma wBranch_asymptotic {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hmrz : m * r ≤ z₀) :
    Real.sqrt (ib.c_F / 512) * Real.sqrt ((r - 1) * (r - a / m)) * omega lp (m * r) ≤
      wBranch lp σ_s r m ∧
    wBranch lp σ_s r m ≤
      Real.sqrt (3 * ib.C_F) * Real.sqrt ((r - 1) * (r - a / m)) * omega lp (m * r) := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmz : m < m * r := lt_mul_of_one_lt_right hm_pos hr1
  have hvas := vBranch_asymptotic ib hσs ham hmz hmrz
  have hrt_eq : Real.sqrt ((m * r - m) * (m * r - a)) / m =
      Real.sqrt ((r - 1) * (r - a / m)) := by
    have hm2 : (m * r - m) * (m * r - a) = m ^ 2 * ((r - 1) * (r - a / m)) := by
      field_simp [hm_pos.ne']
    rw [hm2, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm_pos.le]
    field_simp [hm_pos.ne']
  refine ⟨?_, ?_⟩
  · have h1 := div_le_div_of_nonneg_right hvas.1 hm_pos.le
    calc Real.sqrt (ib.c_F / 512) * Real.sqrt ((r - 1) * (r - a / m)) * omega lp (m * r)
        = (Real.sqrt (ib.c_F / 512) * Real.sqrt ((m * r - m) * (m * r - a)) * omega lp (m * r)) / m := by
            rw [← hrt_eq]; ring
      _ ≤ wBranch lp σ_s r m := h1
  · have h2 := div_le_div_of_nonneg_right hvas.2 hm_pos.le
    calc wBranch lp σ_s r m
        ≤ (Real.sqrt (3 * ib.C_F) * Real.sqrt ((m * r - m) * (m * r - a)) * omega lp (m * r)) / m := h2
      _ = Real.sqrt (3 * ib.C_F) * Real.sqrt ((r - 1) * (r - a / m)) * omega lp (m * r) := by
            rw [← hrt_eq]; ring

/-- `m ∂_m (w(r, m)^2 / 2) = UBranch(r, m)` at fixed `r > 1`. -/
lemma hasDerivAt_wBranch_sq_m {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hmrz : m * r < z₀) :
    HasDerivAt (fun x => wBranch lp σ_s r x ^ 2 / 2) (UBranch lp σ_s r m / m) m := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmz : m < m * r := lt_mul_of_one_lt_right hm_pos hr1
  have hcd := (innerBranch_joint_contDiffAt ib hσs ham hmz hmrz.le).2.2
  have hmr_der : HasDerivAt (fun x : ℝ => x * r) r m := by simpa using (hasDerivAt_id m).mul_const r
  have hcomp := hasDerivAt_comp_of_contDiffAt_prod hcd (z₀ := m * r) (m₀ := m) rfl rfl
    hmr_der (hasDerivAt_id m)
  have hdz : deriv (fun z => thetaBranch lp σ_s z m) (m * r) =
      lp.F (m * r) + σ_s * lp.G (m * r) * vBranch lp σ_s (m * r) m :=
    (hasDerivAt_vBranch_and_thetaBranch_z ib hσs ham hmz hmrz.le).2.2.deriv
  rw [hdz] at hcomp
  have hdiv := hcomp.div (hasDerivAt_pow 2 m) (pow_ne_zero 2 hm_pos.ne')
  have hev : (fun x => wBranch lp σ_s r x ^ 2 / 2) =ᶠ[𝓝 m]
      fun x => thetaBranch lp σ_s (x * r) x / x ^ 2 := by
    filter_upwards [Ioi_mem_nhds hm_pos] with x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx
    dsimp [wBranch, thetaBranch]; field_simp [hx_ne]
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  have hth_eq : thetaBranch lp σ_s (m * r) m = (m * wBranch lp σ_s r m) ^ 2 / 2 := by
    dsimp [wBranch, thetaBranch]; field_simp [hm_pos.ne']
  dsimp [UBranch]
  rw [hth_eq]
  field_simp [hm_pos.ne']

/-- `m ∂_m (1 / w(r, m)) = -UBranch(r, m) / w(r, m)^3` at fixed `r > 1`. -/
lemma hasDerivAt_inv_wBranch_m {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hmrz : m * r < z₀) :
    HasDerivAt (fun x => 1 / wBranch lp σ_s r x)
      (-UBranch lp σ_s r m / (m * wBranch lp σ_s r m ^ 3)) m := by
  have hw_pos := wBranch_pos ib hσs ham hr1 hmrz.le
  have hsq := hasDerivAt_wBranch_sq_m ib hσs ham hr1 hmrz
  have h_ca : ContinuousAt (fun x => wBranch lp σ_s r x) m := by
    have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
    have hmz : m < m * r := lt_mul_of_one_lt_right hm_pos hr1
    have hcd := (innerBranch_joint_contDiffAt ib hσs ham hmz hmrz.le).2.1.continuousAt
    have h1 : ContinuousAt (fun x : ℝ => vBranch lp σ_s (x * r) x) m :=
      hcd.comp (f := fun x : ℝ => (x * r, x)) ((continuousAt_id.mul continuousAt_const).prodMk continuousAt_id)
    exact h1.div continuousAt_id hm_pos.ne'
  have hpos_ev : ∀ᶠ x in 𝓝 m, 0 < wBranch lp σ_s r x := h_ca.eventually (Ioi_mem_nhds hw_pos)
  have hev_w : (fun x => wBranch lp σ_s r x) =ᶠ[𝓝 m]
      fun x => Real.sqrt (2 * (wBranch lp σ_s r x ^ 2 / 2)) := by
    filter_upwards [hpos_ev] with x hx
    rw [show 2 * (wBranch lp σ_s r x ^ 2 / 2) = wBranch lp σ_s r x ^ 2 by ring,
      Real.sqrt_sq hx.le]
  have hw_der : HasDerivAt (fun x => wBranch lp σ_s r x)
      (UBranch lp σ_s r m / (m * wBranch lp σ_s r m)) m := by
    have h2 : 2 * (wBranch lp σ_s r m ^ 2 / 2) ≠ 0 := by positivity
    have hrt := (hsq.const_mul 2).sqrt h2
    refine (hrt.congr_of_eventuallyEq hev_w).congr_deriv ?_
    rw [show 2 * (wBranch lp σ_s r m ^ 2 / 2) = wBranch lp σ_s r m ^ 2 by ring,
      Real.sqrt_sq hw_pos.le]
    have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
    field_simp [hm_pos.ne', hw_pos.ne']
  have hinv := (hasDerivAt_const m (1 : ℝ)).div hw_der hw_pos.ne'
  refine hinv.congr_deriv ?_
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  field_simp [hm_pos.ne', hw_pos.ne']; ring

private lemma G_div_v_intervalIntegrable {lp : LienardParams} {σ_s a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    IntervalIntegrable (fun x => lp.G x / vBranch lp σ_s x m) volume m z := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have h_abs := (integral_G_div_v_bound ib hσs ham hmz hzz₀).1
  have hG_c : ContinuousOn lp.G (Set.Ioc m z) :=
    lp.contDiffOn_F_G.2.continuousOn.mono fun x hx => hm_pos.trans hx.1
  have hv_c := vBranch_continuousOn_z ib hσs ham hzz₀
  have hmeas : AEStronglyMeasurable (fun x => lp.G x / vBranch lp σ_s x m)
      (volume.restrict (Set.uIoc m z)) := by
    rw [Set.uIoc_of_le hmz.le]
    exact (hG_c.div hv_c fun x hx =>
      (vBranch_pos ib hσs ham hx.1 (hx.2.trans hzz₀)).ne').aestronglyMeasurable measurableSet_Ioc
  refine h_abs.mono_fun' hmeas ?_
  rw [Set.uIoc_of_le hmz.le]
  refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
  dsimp only
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (vBranch_pos ib hσs ham hx.1 (hx.2.trans hzz₀))]

private lemma deriv_G_div_v_wrt_r {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hmrz : m * r < z₀) :
    HasDerivAt (fun u => ∫ x in m..(m * u), lp.G x / vBranch lp σ_s x m)
      (lp.G (m * r) / wBranch lp σ_s r m) r := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmz : m < m * r := lt_mul_of_one_lt_right hm_pos hr1
  let f : ℝ → ℝ := fun x => lp.G x / vBranch lp σ_s x m
  have hf_cont : ContinuousOn f (Set.Ioo m z₀) := by
    have hG_c : ContinuousOn lp.G (Set.Ioo m z₀) :=
      lp.contDiffOn_F_G.2.continuousOn.mono fun x hx => hm_pos.trans hx.1
    have hv_c := (vBranch_continuousOn_z ib hσs ham le_rfl).mono Set.Ioo_subset_Ioc_self
    exact hG_c.div hv_c fun x hx => (vBranch_pos ib hσs ham hx.1 hx.2.le).ne'
  have hcont_at : ContinuousAt f (m * r) := hf_cont.continuousAt (Ioo_mem_nhds hmz hmrz)
  have hmeas_at : StronglyMeasurableAtFilter f (𝓝 (m * r)) volume :=
    hf_cont.stronglyMeasurableAtFilter isOpen_Ioo (m * r) ⟨hmz, hmrz⟩
  have hint_mr : IntervalIntegrable f volume m (m * r) :=
    G_div_v_intervalIntegrable ib hσs ham hmz hmrz.le
  have hFTC := intervalIntegral.integral_hasDerivAt_right hint_mr hmeas_at hcont_at
  have hmu_der : HasDerivAt (fun u : ℝ => m * u) m r := by simpa using (hasDerivAt_id r).const_mul m
  have hcomp := hFTC.comp r hmu_der
  refine hcomp.congr_deriv ?_
  dsimp [f, wBranch]; field_simp [hm_pos.ne']

/-- Exact `r`-derivative of the integrating factor times `UBranch`:
`∂_r (E(r) * UBranch(r, m)) = E(r) * (DF_rescaled(r, m) + σ_s * DG_rescaled(r, m) * wBranch(r, m))`. -/
lemma hasDerivAt_E_mul_UBranch_r {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hmrz : m * r < z₀) :
    let E : ℝ → ℝ := fun u => Real.exp (-σ_s * ∫ x in m..(m * u), lp.G x / vBranch lp σ_s x m)
    HasDerivAt (fun u => E u * UBranch lp σ_s u m)
      (E r * (DF_rescaled lp r m + σ_s * DG_rescaled lp r m * wBranch lp σ_s r m)) r := by
  dsimp only
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmz : m < m * r := lt_mul_of_one_lt_right hm_pos hr1
  have hmr_pos : 0 < m * r := hm_pos.trans hmz
  let I : ℝ → ℝ := fun u => ∫ x in m..(m * u), lp.G x / vBranch lp σ_s x m
  let E : ℝ → ℝ := fun u => Real.exp (-σ_s * I u)
  have hI_der : HasDerivAt I (lp.G (m * r) / wBranch lp σ_s r m) r :=
    deriv_G_div_v_wrt_r ib hσs ham hr1 hmrz
  have hE_der : HasDerivAt E (E r * (-σ_s * (lp.G (m * r) / wBranch lp σ_s r m))) r :=
    ((hI_der.const_mul (-σ_s)).exp).congr_deriv (by ring)
  have hmu_der : HasDerivAt (fun u : ℝ => m * u) m r := by simpa using (hasDerivAt_id r).const_mul m
  have hF_der : HasDerivAt (fun u => lp.F (m * u)) (m * deriv lp.F (m * r)) r := by
    have h1 : DifferentiableAt ℝ lp.F (m * r) :=
      (lp.contDiffOn_F_G.1.contDiffAt (Ioi_mem_nhds hmr_pos)).differentiableAt (by simp)
    exact (h1.hasDerivAt.comp r hmu_der).congr_deriv (by ring)
  have hG_der : HasDerivAt (fun u => lp.G (m * u)) (m * deriv lp.G (m * r)) r := by
    have h1 : DifferentiableAt ℝ lp.G (m * r) :=
      (lp.contDiffOn_F_G.2.contDiffAt (Ioi_mem_nhds hmr_pos)).differentiableAt (by simp)
    exact (h1.hasDerivAt.comp r hmu_der).congr_deriv (by ring)
  have hw_pos := wBranch_pos ib hσs ham hr1 hmrz.le
  have hw_der : HasDerivAt (fun u => wBranch lp σ_s u m)
      ((lp.F (m * r) / m + σ_s * lp.G (m * r) * wBranch lp σ_s r m) / wBranch lp σ_s r m) r := by
    have hz := (hasDerivAt_vBranch_and_thetaBranch_z ib hσs ham hmz hmrz.le).2.1
    have hcomp := hz.comp r hmu_der
    refine ((hcomp.div_const m).congr_deriv ?_)
    dsimp [wBranch]; field_simp [hm_pos.ne']
  have hth_eq_ev : (fun u => deriv (fun x => thetaBranch lp σ_s (m * u) x) m / m) =ᶠ[𝓝 r]
      fun u => -(lp.F m / m) * Real.exp (σ_s * I u) := by
    filter_upwards [Ioo_mem_nhds hr1 ((lt_div_iff₀ hm_pos).2 (by simpa [mul_comm] using hmrz))] with u hu
    have hmu : m < m * u := lt_mul_of_one_lt_right hm_pos hu.1
    have hmuz : m * u < z₀ := by rw [mul_comm]; exact (lt_div_iff₀ hm_pos).1 hu.2
    rw [(eq_var_thetaBranch ib hσs ham hmu hmuz.le).deriv]
    dsimp [I]; ring
  have hth_der : HasDerivAt (fun u => deriv (fun x => thetaBranch lp σ_s (m * u) x) m / m)
      ((σ_s * (lp.G (m * r) / wBranch lp σ_s r m)) *
        (deriv (fun x => thetaBranch lp σ_s (m * r) x) m / m)) r := by
    have h1 := ((hI_der.const_mul σ_s).exp.const_mul (-(lp.F m / m)))
    refine (h1.congr_of_eventuallyEq hth_eq_ev).congr_deriv ?_
    rw [(eq_var_thetaBranch ib hσs ham hmz hmrz.le).deriv]
    dsimp [I]; ring
  have hU_eq : (fun u => UBranch lp σ_s u m) =
      fun u => (u * lp.F (m * u) / m + σ_s * u * lp.G (m * u) * wBranch lp σ_s u m) +
        deriv (fun x => thetaBranch lp σ_s (m * u) x) m / m - wBranch lp σ_s u m ^ 2 := by
    ext u; dsimp [UBranch, wBranch]; ring
  have ht1 : HasDerivAt (fun u => u * lp.F (m * u) / m)
      (lp.F (m * r) / m + r * deriv lp.F (m * r)) r := by
    have h1 := ((hasDerivAt_id r).mul hF_der).div_const m
    refine h1.congr_deriv ?_
    simp only [id_eq, one_mul]
    field_simp [hm_pos.ne']
  have ht2 : HasDerivAt (fun u => σ_s * u * lp.G (m * u) * wBranch lp σ_s u m)
      (σ_s * (lp.G (m * r) + DG_rescaled lp r m) * wBranch lp σ_s r m +
        σ_s * r * lp.G (m * r) * ((lp.F (m * r) / m + σ_s * lp.G (m * r) * wBranch lp σ_s r m) /
          wBranch lp σ_s r m)) r := by
    have hG1 := ((hasDerivAt_id r).const_mul σ_s).mul hG_der
    have htot := hG1.mul hw_der
    refine htot.congr_deriv ?_
    dsimp [DG_rescaled]
    simp only [mul_one]
    field_simp [hm_pos.ne', hw_pos.ne']
  have ht4 : HasDerivAt (fun u => wBranch lp σ_s u m ^ 2)
      (2 * (lp.F (m * r) / m + σ_s * lp.G (m * r) * wBranch lp σ_s r m)) r := by
    have h1 := hw_der.pow 2
    refine h1.congr_deriv ?_; field_simp [hw_pos.ne']; ring
  have hU_der : HasDerivAt (fun u => UBranch lp σ_s u m)
      (DF_rescaled lp r m + σ_s * DG_rescaled lp r m * wBranch lp σ_s r m +
        σ_s * (lp.G (m * r) / wBranch lp σ_s r m) * UBranch lp σ_s r m) r := by
    have hv_pos := vBranch_pos ib hσs ham hmz hmrz.le
    rw [hU_eq]
    refine (((ht1.add ht2).add hth_der).sub ht4).congr_deriv ?_
    dsimp [DF_rescaled, UBranch, wBranch]
    field_simp [hm_pos.ne', hw_pos.ne', hv_pos.ne']; ring
  have hprod := hE_der.mul hU_der
  refine hprod.congr_deriv ?_; ring

lemma wBranch_tendsto_zero_at_one {lp : LienardParams} {σ_s a z₀ m : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hmz : m < z₀) :
    Tendsto (fun r => wBranch lp σ_s r m) (𝓝[>] 1) (𝓝 0) := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hhi : ∀ᶠ r in 𝓝[>] 1,
      0 ≤ wBranch lp σ_s r m ∧
      wBranch lp σ_s r m ≤ Real.sqrt (3 * ib.C_F) * Real.sqrt ((r - 1) * (r - a / m)) * omega lp z₀ := by
    filter_upwards [Ioo_mem_nhdsGT (one_lt_div hm_pos |>.2 hmz)] with r hr
    have hmr_le : m * r ≤ z₀ := by rw [mul_comm]; exact ((lt_div_iff₀ hm_pos).1 hr.2).le
    have hpos := wBranch_pos ib hσs ham hr.1 hmr_le
    have hbd := (wBranch_asymptotic ib hσs ham hr.1 hmr_le).2
    have hω_le : omega lp (m * r) ≤ omega lp z₀ :=
      Real.sqrt_le_sqrt (add_le_add le_rfl (Real.rpow_le_rpow (mul_pos hm_pos (by linarith [hr.1])).le
        hmr_le lp.hk_pos.le))
    exact ⟨hpos.le, hbd.trans (mul_le_mul_of_nonneg_left hω_le
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))⟩
  have h0 : Tendsto (fun r => Real.sqrt (3 * ib.C_F) * Real.sqrt ((r - 1) * (r - a / m)) * omega lp z₀)
      (𝓝[>] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ =>
        Real.sqrt (3 * ib.C_F) * Real.sqrt ((r - 1) * (r - a / m)) * omega lp z₀) 1 := by fun_prop
    have hval : Real.sqrt (3 * ib.C_F) * Real.sqrt (((1 : ℝ) - 1) * (1 - a / m)) * omega lp z₀ = 0 := by simp
    rw [← hval]
    exact hc.continuousWithinAt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (hhi.mono fun _ h => h.1) (hhi.mono fun _ h => h.2)

lemma wBranch_continuousOn_r {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hmrz : m * r ≤ z₀) :
    ContinuousOn (fun u => wBranch lp σ_s u m) (Set.Icc 1 r) := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmz : m < z₀ := (lt_mul_of_one_lt_right hm_pos hr1).trans_le hmrz
  have hw1 : wBranch lp σ_s 1 m = 0 := by
    dsimp [wBranch]; rw [mul_one, vBranch_self_eq_zero, zero_div]
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hu1
  · have hlim := wBranch_tendsto_zero_at_one ib hσs ham hmz
    rw [← hw1] at hlim
    have hlim_ioc : Tendsto (fun u => wBranch lp σ_s u m) (𝓝[Set.Ioc 1 r] 1) (𝓝 (wBranch lp σ_s 1 m)) :=
      hlim.mono_left (by rw [← nhdsWithin_Ioc_eq_nhdsGT hr1])
    have h_eq_ins : Set.Icc (1 : ℝ) r = insert 1 (Set.Ioc 1 r) := by
      ext x; simp [Set.mem_Icc, Set.mem_Ioc]; constructor <;> intro h
      · exact (eq_or_lt_of_le h.1).imp (fun heq => heq.symm) (fun hlt => ⟨hlt, h.2⟩)
      · rcases h with rfl | h; exact ⟨le_rfl, hr1.le⟩; exact ⟨h.1.le, h.2⟩
    rw [h_eq_ins]
    exact continuousWithinAt_insert_self.2 hlim_ioc
  · have hmu : m < m * u := lt_mul_of_one_lt_right hm_pos hu1
    have hmuz : m * u ≤ z₀ := (mul_le_mul_of_nonneg_left hu.2 hm_pos.le).trans hmrz
    have hcd := (innerBranch_joint_contDiffAt ib hσs ham hmu hmuz).2.1.continuousAt
    have hc : ContinuousAt (fun u => wBranch lp σ_s u m) u :=
      (hcd.comp (f := fun x : ℝ => (m * x, m))
        ((continuousAt_const.mul continuousAt_id).prodMk continuousAt_const)).div_const m
    exact hc.continuousWithinAt

lemma UBranch_tendsto_zero_at_one {lp : LienardParams} {σ_s a z₀ m : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hmz : m < z₀) :
    Tendsto (fun r => Real.exp (-σ_s * ∫ x in m..(m * r), lp.G x / vBranch lp σ_s x m) *
      UBranch lp σ_s r m) (𝓝[>] 1) (𝓝 0) := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hw_lim := wBranch_tendsto_zero_at_one ib hσs ham hmz
  have hI_lim : Tendsto (fun r => ∫ x in m..(m * r), lp.G x / vBranch lp σ_s x m) (𝓝[>] 1) (𝓝 0) := by
    have hint_gv := G_div_v_intervalIntegrable ib hσs ham hmz le_rfl
    have hcont : ContinuousOn (fun z => ∫ x in m..z, lp.G x / vBranch lp σ_s x m) (Set.Icc m z₀) :=
      (intervalIntegral.continuousOn_primitive_interval' hint_gv Set.left_mem_uIcc).mono
        (by rw [Set.uIcc_of_le hmz.le])
    have h0 : ∫ x in m..m, lp.G x / vBranch lp σ_s x m = 0 := intervalIntegral.integral_same
    have hca : Tendsto (fun z => ∫ x in m..z, lp.G x / vBranch lp σ_s x m) (𝓝[>] m) (𝓝 0) := by
      have h1 : Tendsto (fun z => ∫ x in m..z, lp.G x / vBranch lp σ_s x m) (𝓝[Set.Icc m z₀] m) (𝓝 0) := by
        rw [← h0]; exact hcont m ⟨le_rfl, hmz.le⟩
      exact h1.mono_left (by rw [← nhdsWithin_Ioo_eq_nhdsGT hmz]; exact nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
    have hmul : Tendsto (fun r => m * r) (𝓝[>] 1) (𝓝[>] m) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun r : ℝ => m * r) (𝓝 1) (𝓝 (m * 1)) :=
          (continuousAt_const.mul continuousAt_id).tendsto
        rw [mul_one] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact lt_mul_of_one_lt_right hm_pos hr
    exact hca.comp hmul
  have hE_lim : Tendsto (fun r => Real.exp (-σ_s * ∫ x in m..(m * r), lp.G x / vBranch lp σ_s x m))
      (𝓝[>] 1) (𝓝 1) := by
    have h1 := Real.continuous_exp.continuousAt.tendsto.comp (hI_lim.const_mul (-σ_s))
    rw [mul_zero, Real.exp_zero] at h1
    exact h1
  have hm1 : Tendsto (fun r : ℝ => m * r) (𝓝[>] 1) (𝓝 m) := by
    have h1 : Tendsto (fun r : ℝ => m * r) (𝓝 1) (𝓝 (m * 1)) :=
      (continuousAt_const.mul continuousAt_id).tendsto
    rw [mul_one] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hF_lim : Tendsto (fun r => lp.F (m * r)) (𝓝[>] 1) (𝓝 (lp.F m)) :=
    ((lp.contDiffOn_F_G.1.contDiffAt (Ioi_mem_nhds hm_pos)).continuousAt.tendsto).comp hm1
  have hG_lim : Tendsto (fun r => lp.G (m * r)) (𝓝[>] 1) (𝓝 (lp.G m)) :=
    ((lp.contDiffOn_F_G.2.contDiffAt (Ioi_mem_nhds hm_pos)).continuousAt.tendsto).comp hm1
  have hth_eq : ∀ᶠ r in 𝓝[>] 1,
      deriv (fun x => thetaBranch lp σ_s (m * r) x) m =
        -lp.F m * Real.exp (σ_s * ∫ x in m..(m * r), lp.G x / vBranch lp σ_s x m) := by
    filter_upwards [Ioo_mem_nhdsGT (one_lt_div hm_pos |>.2 hmz)] with r hr
    have hmu : m < m * r := lt_mul_of_one_lt_right hm_pos hr.1
    have hmuz : m * r ≤ z₀ := by rw [mul_comm]; exact ((lt_div_iff₀ hm_pos).1 hr.2).le
    exact (eq_var_thetaBranch ib hσs ham hmu hmuz).deriv
  have hth_lim : Tendsto (fun r => deriv (fun x => thetaBranch lp σ_s (m * r) x) m)
      (𝓝[>] 1) (𝓝 (-lp.F m)) := by
    have h1 : Tendsto (fun r => -lp.F m * Real.exp (σ_s * ∫ x in m..(m * r), lp.G x / vBranch lp σ_s x m))
        (𝓝[>] 1) (𝓝 (-lp.F m)) := by
      simpa using (Real.continuous_exp.continuousAt.tendsto.comp (hI_lim.const_mul σ_s)).const_mul (-lp.F m)
    exact h1.congr' (hth_eq.mono fun _ h => h.symm)
  have hU_lim : Tendsto (fun r => UBranch lp σ_s r m) (𝓝[>] 1) (𝓝 0) := by
    have hv_lim : Tendsto (fun r => vBranch lp σ_s (m * r) m) (𝓝[>] 1) (𝓝 0) := by
      have heq : (fun r => vBranch lp σ_s (m * r) m) = fun r => m * wBranch lp σ_s r m := by
        ext r; dsimp [wBranch]; field_simp [hm_pos.ne']
      rw [heq]; simpa using hw_lim.const_mul m
    have hnum := ((tendsto_id.mono_left nhdsWithin_le_nhds).mul
      (hF_lim.add ((hG_lim.const_mul σ_s).mul hv_lim))).add hth_lim
    have hsub := (hnum.div_const m).sub (hw_lim.pow 2)
    have h0 : (1 * (lp.F m + σ_s * lp.G m * 0) + -lp.F m) / m - 0 ^ 2 = 0 := by ring
    simpa [UBranch, h0] using hsub
  simpa using hE_lim.mul hU_lim

private lemma UBranch_rhs_continuousOn {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hmrz : m * r ≤ z₀) :
    let E : ℝ → ℝ := fun u => Real.exp (-σ_s * ∫ x in m..(m * u), lp.G x / vBranch lp σ_s x m)
    ContinuousOn (fun u => E u * (DF_rescaled lp u m + σ_s * DG_rescaled lp u m * wBranch lp σ_s u m))
      (Set.Icc 1 r) := by
  dsimp only
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmz_hi : m < m * r := lt_mul_of_one_lt_right hm_pos hr1
  have hE_cont : ContinuousOn (fun u => Real.exp (-σ_s * ∫ x in m..(m * u), lp.G x / vBranch lp σ_s x m))
      (Set.Icc 1 r) := by
    have hint := G_div_v_intervalIntegrable ib hσs ham hmz_hi hmrz
    have hc : ContinuousOn (fun z => ∫ x in m..z, lp.G x / vBranch lp σ_s x m) (Set.Icc m (m * r)) :=
      (intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc).mono
        (by rw [Set.uIcc_of_le hmz_hi.le])
    have hmap : Set.MapsTo (fun u => m * u) (Set.Icc 1 r) (Set.Icc m (m * r)) := fun u hu =>
      ⟨le_mul_of_one_le_right hm_pos.le hu.1, mul_le_mul_of_nonneg_left hu.2 hm_pos.le⟩
    exact Real.continuous_exp.comp_continuousOn
      ((hc.comp (continuousOn_const.mul continuousOn_id) hmap).const_mul (-σ_s))
  have hm_pos_icc : ∀ u ∈ Set.Icc (1 : ℝ) r, 0 < m * u := fun u hu => mul_pos hm_pos (by linarith [hu.1])
  have hF_c : ContinuousOn (fun u => lp.F (m * u)) (Set.Icc 1 r) :=
    lp.contDiffOn_F_G.1.continuousOn.comp (continuousOn_const.mul continuousOn_id) hm_pos_icc
  have hdF_c : ContinuousOn (fun u => deriv lp.F (m * u)) (Set.Icc 1 r) :=
    ((lp.contDiffOn_F_G.1.deriv_of_isOpen isOpen_Ioi (m := (0 : WithTop ℕ∞)) (by simp)).continuousOn).comp
      (continuousOn_const.mul continuousOn_id) hm_pos_icc
  have hdG_c : ContinuousOn (fun u => deriv lp.G (m * u)) (Set.Icc 1 r) :=
    ((lp.contDiffOn_F_G.2.deriv_of_isOpen isOpen_Ioi (m := (0 : WithTop ℕ∞)) (by simp)).continuousOn).comp
      (continuousOn_const.mul continuousOn_id) hm_pos_icc
  have hDF_c : ContinuousOn (fun u => DF_rescaled lp u m) (Set.Icc 1 r) :=
    (continuousOn_id.mul hdF_c).sub (hF_c.div_const m)
  have hDG_c : ContinuousOn (fun u => DG_rescaled lp u m) (Set.Icc 1 r) :=
    (continuousOn_const.mul continuousOn_id).mul hdG_c
  have hw_c := wBranch_continuousOn_r ib hσs ham hr1 hmrz
  exact hE_cont.mul (hDF_c.add ((continuousOn_const.mul hDG_c).mul hw_c))

/-- Exact integral representation for `UBranch(r, m)` on `(1, z₀ / m)`:
`E(r) * UBranch(r, m) = ∫ u in 1..r, E(u) * (DF_rescaled(u, m) + σ_s * DG_rescaled(u, m) * wBranch(u, m))`. -/
lemma UBranch_integral_rep {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hmrz : m * r < z₀) :
    let E : ℝ → ℝ := fun u => Real.exp (-σ_s * ∫ x in m..(m * u), lp.G x / vBranch lp σ_s x m)
    let rhs : ℝ → ℝ := fun u => E u * (DF_rescaled lp u m + σ_s * DG_rescaled lp u m * wBranch lp σ_s u m)
    IntervalIntegrable rhs volume 1 r ∧
      E r * UBranch lp σ_s r m = ∫ u in (1 : ℝ)..r, rhs u := by
  dsimp only
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmz : m < z₀ := (lt_mul_of_one_lt_right hm_pos hr1).trans hmrz
  let E : ℝ → ℝ := fun u => Real.exp (-σ_s * ∫ x in m..(m * u), lp.G x / vBranch lp σ_s x m)
  let rhs : ℝ → ℝ := fun u => E u * (DF_rescaled lp u m + σ_s * DG_rescaled lp u m * wBranch lp σ_s u m)
  have hrhs_cont : ContinuousOn rhs (Set.Icc 1 r) :=
    UBranch_rhs_continuousOn ib hσs ham hr1 hmrz.le
  have hint_rhs : IntervalIntegrable rhs volume 1 r := by
    rw [← Set.uIcc_of_le hr1.le] at hrhs_cont
    exact hrhs_cont.intervalIntegrable
  refine ⟨hint_rhs, ?_⟩
  let Φ : ℝ → ℝ := fun u => E u * UBranch lp σ_s u m
  have hΦ_eq_ev : ∀ δ ∈ Set.Ioo (1 : ℝ) r, Φ r - Φ δ = ∫ u in δ..r, rhs u := fun δ hδ => by
    have hder : ∀ u ∈ Set.uIcc δ r, HasDerivAt Φ (rhs u) u := fun u hu => by
      rw [Set.uIcc_of_le hδ.2.le] at hu
      exact hasDerivAt_E_mul_UBranch_r ib hσs ham (hδ.1.trans_le hu.1)
        ((mul_le_mul_of_nonneg_left hu.2 hm_pos.le).trans_lt hmrz)
    have hint_δ : IntervalIntegrable rhs volume δ r :=
      hint_rhs.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hδ.1.le, hδ.2.le⟩))
        Set.right_mem_uIcc)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_δ).symm
  have hLHS_lim : Tendsto (fun δ => Φ r - Φ δ) (𝓝[>] 1) (𝓝 (Φ r)) := by
    have h0 := UBranch_tendsto_zero_at_one ib hσs ham hmz
    have h1 := (tendsto_const_nhds (x := Φ r)).sub h0
    rwa [sub_zero] at h1
  have hRHS_lim : Tendsto (fun δ => ∫ u in δ..r, rhs u) (𝓝[>] 1) (𝓝 (∫ u in (1 : ℝ)..r, rhs u)) := by
    have hprim : ContinuousOn (fun δ => ∫ u in (1 : ℝ)..δ, rhs u) (Set.Icc 1 r) :=
      (intervalIntegral.continuousOn_primitive_interval' hint_rhs Set.left_mem_uIcc).mono
        (by rw [Set.uIcc_of_le hr1.le])
    have h0 : ∫ u in (1 : ℝ)..(1 : ℝ), rhs u = 0 := intervalIntegral.integral_same
    have h_split : ∀ δ ∈ Set.Ioo (1 : ℝ) r,
        ∫ u in δ..r, rhs u = (∫ u in (1 : ℝ)..r, rhs u) - ∫ u in (1 : ℝ)..δ, rhs u := fun δ hδ => by
      have hi1 := hint_rhs.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.2 (Or.inl ⟨hδ.1.le, hδ.2.le⟩)))
      have hi2 := hint_rhs.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.2 (Or.inl ⟨hδ.1.le, hδ.2.le⟩)) Set.right_mem_uIcc)
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hδ0 : Tendsto (fun δ => ∫ u in (1 : ℝ)..δ, rhs u) (𝓝[>] 1) (𝓝 0) := by
      have h1 : Tendsto (fun δ => ∫ u in (1 : ℝ)..δ, rhs u) (𝓝[Set.Icc 1 r] 1) (𝓝 0) := by
        rw [← h0]; exact hprim 1 ⟨le_rfl, hr1.le⟩
      exact h1.mono_left (by rw [← nhdsWithin_Ioo_eq_nhdsGT hr1]; exact nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
    have h_ev : Tendsto (fun δ => (∫ u in (1 : ℝ)..r, rhs u) - ∫ u in (1 : ℝ)..δ, rhs u)
        (𝓝[>] 1) (𝓝 (∫ u in (1 : ℝ)..r, rhs u)) := by
      have h1 := (tendsto_const_nhds (x := ∫ u in (1 : ℝ)..r, rhs u)).sub hδ0
      rwa [sub_zero] at h1
    exact h_ev.congr' (eventually_of_mem (Ioo_mem_nhdsGT hr1) fun δ hδ => (h_split δ hδ).symm)
  have hRHS_lim' : Tendsto (fun δ => Φ r - Φ δ) (𝓝[>] 1) (𝓝 (∫ u in (1 : ℝ)..r, rhs u)) :=
    hRHS_lim.congr' (eventually_of_mem (Ioo_mem_nhdsGT hr1) fun δ hδ => (hΦ_eq_ev δ hδ).symm)
  exact tendsto_nhds_unique hLHS_lim hRHS_lim'

lemma hasDerivAt_integral_lower_moving {a m₀ r_mid R_hi r₁' : ℝ}
    {r₁ : ℝ → ℝ} (hr₁ : HasDerivAt r₁ r₁' m₀)
    (hr_mid : r_mid < r₁ m₀) (hr1_hi : r₁ m₀ < R_hi)
    {s : Set ℝ} (hs : s ∈ 𝓝 m₀) (hr₁_mem : ∀ x ∈ s, r₁ x ∈ Set.Icc r_mid R_hi)
    {g g' : ℝ → ℝ → ℝ} {bound : ℝ → ℝ}
    (hg_int_ev : ∀ᶠ x in 𝓝 m₀, IntervalIntegrable (g x) volume (r₁ m₀) a)
    (hg'_meas : AEStronglyMeasurable (g' m₀) (volume.restrict (Set.uIoc (r₁ m₀) a)))
    (hbound_int : IntervalIntegrable bound volume (r₁ m₀) a)
    (hbound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (r₁ m₀) a → ∀ x ∈ s, ‖g' x t‖ ≤ bound t)
    (hdiff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (r₁ m₀) a → ∀ x ∈ s, HasDerivAt (fun y => g y t) (g' x t) x)
    (hg_cont : ContinuousOn (Function.uncurry g) (s ×ˢ Set.Icc r_mid R_hi)) :
    IntervalIntegrable (g' m₀) volume (r₁ m₀) a ∧
      HasDerivAt (fun x => ∫ t in r₁ x..a, g x t)
        ((∫ t in r₁ m₀..a, g' m₀ t) - r₁' * g m₀ (r₁ m₀)) m₀ := by
  have hg_int_ev' : ∀ᶠ x in 𝓝 m₀, IntervalIntegrable (g x) volume a (r₁ m₀) :=
    hg_int_ev.mono fun _ h => h.symm
  have hg'_meas' : AEStronglyMeasurable (g' m₀) (volume.restrict (Set.uIoc a (r₁ m₀))) := by
    rwa [Set.uIoc_comm]
  have hbound' : ∀ᵐ t ∂volume, t ∈ Set.uIoc a (r₁ m₀) → ∀ x ∈ s, ‖g' x t‖ ≤ bound t := by
    simpa [Set.uIoc_comm] using hbound
  have hdiff' : ∀ᵐ t ∂volume, t ∈ Set.uIoc a (r₁ m₀) → ∀ x ∈ s, HasDerivAt (fun y => g y t) (g' x t) x := by
    simpa [Set.uIoc_comm] using hdiff
  obtain ⟨hint, hder⟩ := hasDerivAt_integral_upper_moving hr₁ hr_mid hr1_hi hs hr₁_mem
    hg_int_ev' hg'_meas' hbound_int.symm hbound' hdiff' hg_cont
  refine ⟨hint.symm, ?_⟩
  have hneg := hder.neg
  have heq : (fun x => -∫ t in a..r₁ x, g x t) = fun x => ∫ t in r₁ x..a, g x t := by
    ext x; exact (intervalIntegral.integral_symm a (r₁ x)).symm
  have hneg' : HasDerivAt (fun x => -∫ t in a..r₁ x, g x t)
      (-((∫ t in a..r₁ m₀, g' m₀ t) + r₁' * g m₀ (r₁ m₀))) m₀ := hneg
  rw [heq] at hneg'
  refine hneg'.congr_deriv ?_
  rw [intervalIntegral.integral_symm a (r₁ m₀)]
  ring

private lemma omega_mul_le {lp : LienardParams} {m r N : ℝ}
    (hm_pos : 0 < m) (hr1 : 1 ≤ r) (hrN : r ≤ N) (hk_hi : lp.k ≤ 9 / 4) :
    omega lp m ≤ omega lp (m * r) ∧ omega lp (m * r) ≤ N ^ (9 / 8 : ℝ) * omega lp m := by
  have hN1 : 1 ≤ N := hr1.trans hrN
  have hmr : m ≤ m * r := le_mul_of_one_le_right hm_pos.le hr1
  have hlo : omega lp m ≤ omega lp (m * r) :=
    Real.sqrt_le_sqrt (add_le_add le_rfl (Real.rpow_le_rpow hm_pos.le hmr lp.hk_pos.le))
  refine ⟨hlo, ?_⟩
  have hrk : r ^ lp.k ≤ N ^ (9 / 4 : ℝ) := by
    calc r ^ lp.k ≤ N ^ lp.k := Real.rpow_le_rpow (by linarith) hrN lp.hk_pos.le
      _ ≤ N ^ (9 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hk_hi
  have hN94 : 1 ≤ N ^ (9 / 4 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hsq_le : lp.σ + (m * r) ^ lp.k ≤ N ^ (9 / 4 : ℝ) * (lp.σ + m ^ lp.k) := by
    rw [Real.mul_rpow hm_pos.le (by linarith)]
    nlinarith [lp.hσ_pos, Real.rpow_nonneg hm_pos.le lp.k]
  have hsqrt : Real.sqrt (N ^ (9 / 4 : ℝ)) = N ^ (9 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    norm_num
  calc omega lp (m * r) = Real.sqrt (lp.σ + (m * r) ^ lp.k) := rfl
    _ ≤ Real.sqrt (N ^ (9 / 4 : ℝ) * (lp.σ + m ^ lp.k)) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (N ^ (9 / 4 : ℝ)) * Real.sqrt (lp.σ + m ^ lp.k) :=
        Real.sqrt_mul (by positivity) _
    _ = N ^ (9 / 8 : ℝ) * omega lp m := by rw [hsqrt]; rfl

private lemma DF_rescaled_bound {lp : LienardParams} {a z₀ m u : ℝ}
    (ib : InnerBounds lp a z₀) (ham : a < m) (hu1 : 1 ≤ u) (hmuz : m * u ≤ z₀) :
    |DF_rescaled lp u m| ≤ 2 * u * ib.C_F * omega lp (m * u) ^ 2 := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmu_gt_a : a < m * u := ham.trans_le (le_mul_of_one_le_right hm_pos.le hu1)
  have hdf := ib.hF_deriv (m * u) ⟨hmu_gt_a, hmuz⟩
  have hf := ib.hF_bd (m * u) ⟨hmu_gt_a, hmuz⟩
  have hω2_nn : 0 ≤ omega lp (m * u) ^ 2 := sq_nonneg _
  have hdf_abs : |deriv lp.F (m * u)| ≤ ib.C_F * omega lp (m * u) ^ 2 := by
    have h1 := mul_nonneg ib.hcF_pos.le hω2_nn
    have h2 := mul_nonneg ib.hCF_pos.le hω2_nn
    exact abs_le.2 ⟨by linarith [hdf.1], hdf.2⟩
  have hF_nn : 0 ≤ lp.F (m * u) :=
    (mul_nonneg (mul_nonneg (by linarith [ib.hcF_pos]) (sub_pos.2 hmu_gt_a).le) hω2_nn).trans hf.1
  have hF_div : |lp.F (m * u) / m| ≤ u * ib.C_F * omega lp (m * u) ^ 2 := by
    rw [abs_of_nonneg (div_nonneg hF_nn hm_pos.le), div_le_iff₀ hm_pos]
    calc lp.F (m * u) ≤ ib.C_F * (m * u - a) * omega lp (m * u) ^ 2 := hf.2
      _ ≤ ib.C_F * (m * u) * omega lp (m * u) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [ib.ha_nn]) ib.hCF_pos.le) hω2_nn
      _ = u * ib.C_F * omega lp (m * u) ^ 2 * m := by ring
  dsimp [DF_rescaled]
  calc |u * deriv lp.F (m * u) - lp.F (m * u) / m|
      ≤ |u * deriv lp.F (m * u)| + |lp.F (m * u) / m| := abs_sub _ _
    _ = u * |deriv lp.F (m * u)| + |lp.F (m * u) / m| := by rw [abs_mul, abs_of_nonneg (by linarith)]
    _ ≤ u * (ib.C_F * omega lp (m * u) ^ 2) + u * ib.C_F * omega lp (m * u) ^ 2 := by gcongr
    _ = 2 * u * ib.C_F * omega lp (m * u) ^ 2 := by ring

private lemma DG_rescaled_bound {lp : LienardParams} {a z₀ m u : ℝ}
    (ib : InnerBounds lp a z₀) (ham : a < m) (hu1 : 1 ≤ u) (hmuz : m * u ≤ z₀) :
    |DG_rescaled lp u m| ≤ ib.e * omega lp (m * u) := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmu_gt_a : a < m * u := ham.trans_le (le_mul_of_one_le_right hm_pos.le hu1)
  have hG := ib.hG_bd (m * u) ⟨hmu_gt_a, hmuz⟩
  have hmu_pos : 0 < m * u := hm_pos.trans_le (le_mul_of_one_le_right hm_pos.le hu1)
  dsimp [DG_rescaled]
  rw [abs_mul, abs_of_pos hmu_pos]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans hG

private lemma UBranch_rhs_pt_bound {lp : LienardParams} {σ_s a z₀ m r u : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ham : a < m) (hr1 : 1 < r) (hmrz : m * r < z₀) (hu : u ∈ Set.Ioc 1 r) :
    ‖Real.exp (-σ_s * ∫ x in m..(m * u), lp.G x / vBranch lp σ_s x m) *
        (DF_rescaled lp u m + σ_s * DG_rescaled lp u m * wBranch lp σ_s u m)‖ ≤
      Real.exp (1 / 4 : ℝ) * ((m * r - a) / (m - a)) ^ (1 / 4 : ℝ) *
        (2 * r * ib.C_F + ib.e * Real.sqrt (3 * ib.C_F) * r) * omega lp (m * r) ^ 2 := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hu1 : 1 ≤ u := hu.1.le
  have hmuz : m * u ≤ z₀ := (mul_le_mul_of_nonneg_left hu.2 hm_pos.le).trans hmrz.le
  have hmr_pos : 0 < m * r := mul_pos hm_pos (by linarith)
  have hω_r_nn : 0 ≤ omega lp (m * r) := Real.sqrt_nonneg _
  have hEu : Real.exp (-σ_s * ∫ x in m..(m * u), lp.G x / vBranch lp σ_s x m) ≤
      Real.exp (1 / 4 : ℝ) * ((m * r - a) / (m - a)) ^ (1 / 4 : ℝ) := by
    have h1 := exp_neg_integral_G_div_v_bound ib hσs he_bd ham (lt_mul_of_one_lt_right hm_pos hu.1) hmuz
    have hnum_le : m * u - a ≤ m * r - a := sub_le_sub_right (mul_le_mul_of_nonneg_left hu.2 hm_pos.le) a
    have hnum_nn : 0 ≤ (m * u - a) / (m - a) := div_nonneg (by nlinarith [ham, hu.1]) hma_pos.le
    have hmono : ((m * u - a) / (m - a)) ^ (1 / 4 : ℝ) ≤ ((m * r - a) / (m - a)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hnum_nn (div_le_div_of_nonneg_right hnum_le hma_pos.le) (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le)
  have hω_u : omega lp (m * u) ≤ omega lp (m * r) :=
    Real.sqrt_le_sqrt (add_le_add le_rfl (Real.rpow_le_rpow (mul_pos hm_pos (zero_lt_one.trans hu.1)).le
      (mul_le_mul_of_nonneg_left hu.2 hm_pos.le) lp.hk_pos.le))
  have hω_u_nn : 0 ≤ omega lp (m * u) := Real.sqrt_nonneg _
  have hω2 : omega lp (m * u) ^ 2 ≤ omega lp (m * r) ^ 2 := pow_le_pow_left₀ hω_u_nn hω_u 2
  have hDF : |DF_rescaled lp u m| ≤ 2 * r * ib.C_F * omega lp (m * r) ^ 2 := by
    have h0 := DF_rescaled_bound ib ham hu1 hmuz
    have h1 : 2 * u * ib.C_F ≤ 2 * r * ib.C_F :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 two_pos.le) ib.hCF_pos.le
    exact h0.trans (mul_le_mul h1 hω2 (sq_nonneg _) (mul_nonneg (by linarith) ib.hCF_pos.le))
  have hDG : |DG_rescaled lp u m| ≤ ib.e * omega lp (m * r) :=
    (DG_rescaled_bound ib ham hu1 hmuz).trans (mul_le_mul_of_nonneg_left hω_u ib.he_nn)
  have hw : wBranch lp σ_s u m ≤ Real.sqrt (3 * ib.C_F) * r * omega lp (m * r) := by
    have h1 := (wBranch_asymptotic ib hσs ham hu.1 hmuz).2
    have hle1 : (u - 1) * (u - a / m) ≤ r ^ 2 := by
      have : 0 ≤ a / m := div_nonneg ib.ha_nn hm_pos.le
      nlinarith [hu.1, hu.2]
    have hrt : Real.sqrt ((u - 1) * (u - a / m)) ≤ r :=
      (Real.sqrt_le_sqrt hle1).trans_eq (Real.sqrt_sq (by linarith))
    have hmul1 : Real.sqrt (3 * ib.C_F) * Real.sqrt ((u - 1) * (u - a / m)) ≤ Real.sqrt (3 * ib.C_F) * r :=
      mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)
    exact h1.trans (mul_le_mul hmul1 hω_u hω_u_nn (mul_nonneg (Real.sqrt_nonneg _) (by linarith)))
  have hs1 : |σ_s| = 1 := by rcases hσs with rfl | rfl <;> simp
  have hw_nn : 0 ≤ wBranch lp σ_s u m := (wBranch_pos ib hσs ham hu.1 hmuz).le
  have h_rhs : |DF_rescaled lp u m + σ_s * DG_rescaled lp u m * wBranch lp σ_s u m| ≤
      (2 * r * ib.C_F + ib.e * Real.sqrt (3 * ib.C_F) * r) * omega lp (m * r) ^ 2 := by
    have hmul : |DG_rescaled lp u m| * wBranch lp σ_s u m ≤
        (ib.e * omega lp (m * r)) * (Real.sqrt (3 * ib.C_F) * r * omega lp (m * r)) :=
      mul_le_mul hDG hw hw_nn (mul_nonneg ib.he_nn hω_r_nn)
    calc |DF_rescaled lp u m + σ_s * DG_rescaled lp u m * wBranch lp σ_s u m|
        ≤ |DF_rescaled lp u m| + |σ_s * DG_rescaled lp u m * wBranch lp σ_s u m| := abs_add_le _ _
      _ = |DF_rescaled lp u m| + |DG_rescaled lp u m| * wBranch lp σ_s u m := by
          rw [abs_mul, abs_mul, hs1, one_mul, abs_of_nonneg hw_nn]
      _ ≤ 2 * r * ib.C_F * omega lp (m * r) ^ 2 +
            (ib.e * omega lp (m * r)) * (Real.sqrt (3 * ib.C_F) * r * omega lp (m * r)) := add_le_add hDF hmul
      _ = (2 * r * ib.C_F + ib.e * Real.sqrt (3 * ib.C_F) * r) * omega lp (m * r) ^ 2 := by ring
  have hE_bd_nn : 0 ≤ Real.exp (1 / 4 : ℝ) * ((m * r - a) / (m - a)) ^ (1 / 4 : ℝ) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (div_nonneg (by nlinarith [hm_pos, hr1, ham]) hma_pos.le) _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-σ_s * ∫ x in m..(m * u), lp.G x / vBranch lp σ_s x m) *
        |DF_rescaled lp u m + σ_s * DG_rescaled lp u m * wBranch lp σ_s u m|
      ≤ (Real.exp (1 / 4 : ℝ) * ((m * r - a) / (m - a)) ^ (1 / 4 : ℝ)) *
          ((2 * r * ib.C_F + ib.e * Real.sqrt (3 * ib.C_F) * r) * omega lp (m * r) ^ 2) :=
          mul_le_mul hEu h_rhs (abs_nonneg _) hE_bd_nn
    _ = _ := by ring

lemma UBranch_bound {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ham : a < m) (hr1 : 1 < r) (hmrz : m * r < z₀) :
    |UBranch lp σ_s r m| ≤
      Real.exp (1 / 2 : ℝ) * Real.sqrt ((m * r - a) / (m - a)) * (r - 1) *
        (2 * r * ib.C_F + ib.e * Real.sqrt (3 * ib.C_F) * r) * omega lp (m * r) ^ 2 := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hmz : m < m * r := lt_mul_of_one_lt_right hm_pos hr1
  have hrep := UBranch_integral_rep ib hσs ham hr1 hmrz
  let E : ℝ → ℝ := fun u => Real.exp (-σ_s * ∫ x in m..(m * u), lp.G x / vBranch lp σ_s x m)
  have hEr_pos : 0 < E r := Real.exp_pos _
  have hinv_Er : (E r)⁻¹ ≤ Real.exp (1 / 4 : ℝ) * ((m * r - a) / (m - a)) ^ (1 / 4 : ℝ) := by
    have h1 := exp_integral_G_div_v_bound ib hσs he_bd ham hmz hmrz.le
    dsimp [E]; rwa [← Real.exp_neg, neg_mul, neg_neg]
  have h_eq : |UBranch lp σ_s r m| = (E r)⁻¹ * |∫ u in (1 : ℝ)..r,
      E u * (DF_rescaled lp u m + σ_s * DG_rescaled lp u m * wBranch lp σ_s u m)| := by
    calc |UBranch lp σ_s r m| = |(E r)⁻¹ * (E r * UBranch lp σ_s r m)| := by
          rw [← mul_assoc, inv_mul_cancel₀ hEr_pos.ne', one_mul]
      _ = (E r)⁻¹ * |E r * UBranch lp σ_s r m| := by
          rw [abs_mul, abs_of_pos (inv_pos.2 hEr_pos)]
      _ = (E r)⁻¹ * |∫ u in (1 : ℝ)..r,
            E u * (DF_rescaled lp u m + σ_s * DG_rescaled lp u m * wBranch lp σ_s u m)| := by
          rw [hrep.2]
  have hpow_sum : ((m * r - a) / (m - a)) ^ (1 / 4 : ℝ) * ((m * r - a) / (m - a)) ^ (1 / 4 : ℝ) =
      Real.sqrt ((m * r - a) / (m - a)) := by
    rw [← Real.rpow_add (div_pos (by nlinarith) hma_pos), Real.sqrt_eq_rpow,
      show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
  let B_u : ℝ := Real.exp (1 / 4 : ℝ) * ((m * r - a) / (m - a)) ^ (1 / 4 : ℝ) *
    (2 * r * ib.C_F + ib.e * Real.sqrt (3 * ib.C_F) * r) * omega lp (m * r) ^ 2
  have hB_u_nn : 0 ≤ B_u :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (div_nonneg (by nlinarith) hma_pos.le) _))
      (add_nonneg (mul_nonneg (mul_nonneg two_pos.le (by linarith)) ib.hCF_pos.le)
        (mul_nonneg (mul_nonneg ib.he_nn (Real.sqrt_nonneg _)) (by linarith))))
      (sq_nonneg _)
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := B_u) (fun u hu =>
    UBranch_rhs_pt_bound ib hσs he_bd ham hr1 hmrz (by rwa [Set.uIoc_of_le hr1.le] at hu))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hr1.le)] at hint_le
  have hexp : Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) = Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  have hE_bd_nn : 0 ≤ Real.exp (1 / 4 : ℝ) * ((m * r - a) / (m - a)) ^ (1 / 4 : ℝ) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (div_nonneg (by nlinarith [hm_pos, hr1, ham]) hma_pos.le) _)
  calc |UBranch lp σ_s r m| = (E r)⁻¹ * |∫ u in (1 : ℝ)..r,
        E u * (DF_rescaled lp u m + σ_s * DG_rescaled lp u m * wBranch lp σ_s u m)| := h_eq
    _ ≤ (Real.exp (1 / 4 : ℝ) * ((m * r - a) / (m - a)) ^ (1 / 4 : ℝ)) * (B_u * (r - 1)) :=
        mul_le_mul hinv_Er hint_le (abs_nonneg _) hE_bd_nn
    _ = Real.exp (1 / 2 : ℝ) * Real.sqrt ((m * r - a) / (m - a)) * (r - 1) *
          (2 * r * ib.C_F + ib.e * Real.sqrt (3 * ib.C_F) * r) * omega lp (m * r) ^ 2 := by
        dsimp [B_u]
        calc (Real.exp (1 / 4 : ℝ) * ((m * r - a) / (m - a)) ^ (1 / 4 : ℝ)) *
              (Real.exp (1 / 4 : ℝ) * ((m * r - a) / (m - a)) ^ (1 / 4 : ℝ) *
                (2 * r * ib.C_F + ib.e * Real.sqrt (3 * ib.C_F) * r) * omega lp (m * r) ^ 2 * (r - 1))
            = (Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ)) *
                (((m * r - a) / (m - a)) ^ (1 / 4 : ℝ) * ((m * r - a) / (m - a)) ^ (1 / 4 : ℝ)) *
                (r - 1) * (2 * r * ib.C_F + ib.e * Real.sqrt (3 * ib.C_F) * r) * omega lp (m * r) ^ 2 := by ring
          _ = _ := by rw [hexp, hpow_sum]

private lemma rpow_sub_one_half_integrable (c N : ℝ) :
    IntervalIntegrable (fun r : ℝ => c * (r - 1) ^ (-1 / 2 : ℝ)) volume 1 N := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume ((1 : ℝ) - 1) (N - 1) := by
    rw [sub_self]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  simpa using (hi.comp_sub_right 1).const_mul c

lemma inv_wBranch_intervalIntegrable {lp : LienardParams} {σ_s a z₀ m N : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hN1 : 1 < N) (hmNz : m * N ≤ z₀) (i : ℤ) :
    IntervalIntegrable (fun r => (m * r) ^ (lp.k * (i : ℝ)) / wBranch lp σ_s r m) volume 1 N := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmz : m < m * N := lt_mul_of_one_lt_right hm_pos hN1
  have h_eq : (fun r => (m * r) ^ (lp.k * (i : ℝ)) / wBranch lp σ_s r m) =
      fun r => m * ((m * r) ^ (lp.k * (i : ℝ)) / vBranch lp σ_s (m * r) m) := by
    ext r; dsimp [wBranch]; field_simp [hm_pos.ne']
  rw [h_eq]
  have h0 : IntervalIntegrable (fun z => z ^ (lp.k * (i : ℝ)) / vBranch lp σ_s z m) volume m (m * N) :=
    T_int_weight_integrable ib hσs ham hmz hmNz i
  have h1 := h0.comp_mul_left (c := m)
  rw [div_self hm_pos.ne', mul_div_cancel_left₀ N hm_pos.ne'] at h1
  exact h1.const_mul m

private lemma g'_case1_inner_bound {lp : LienardParams} {σ_s a z₀ m_lo N : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ham_lo : a < m_lo) (hN1 : 1 < N) (i : ℤ) :
    ∃ C_dom ≥ (0 : ℝ), ∀ m r : ℝ, m_lo ≤ m → m * N < z₀ → 1 < r → r ≤ N →
      ‖((m * r) ^ (lp.k * (i : ℝ)) / (m * wBranch lp σ_s r m)) *
        (lp.k * (i : ℝ) - UBranch lp σ_s r m / wBranch lp σ_s r m ^ 2)‖ ≤
          C_dom * (r - 1) ^ (-1 / 2 : ℝ) := by
  have hm_lo_pos : 0 < m_lo := ib.ha_nn.trans_lt ham_lo
  have hma_lo_pos : 0 < m_lo - a := sub_pos.2 ham_lo
  have h1a_pos : 0 < 1 - a / m_lo := by rw [sub_pos, div_lt_one hm_lo_pos]; exact ham_lo
  have hσ_pos : 0 < Real.sqrt lp.σ := Real.sqrt_pos.2 lp.hσ_pos
  have hcF_pos : 0 < ib.c_F / 512 := div_pos ib.hcF_pos (by norm_num)
  let C_pow : ℝ := max (m_lo ^ (lp.k * (i : ℝ))) (z₀ ^ (lp.k * (i : ℝ)))
  let C_w : ℝ := 1 / (m_lo * Real.sqrt (ib.c_F / 512) * Real.sqrt (1 - a / m_lo) * Real.sqrt lp.σ)
  let C_U : ℝ := (Real.exp (1 / 2 : ℝ) * Real.sqrt (z₀ / (m_lo - a)) *
    (2 * N * ib.C_F + ib.e * Real.sqrt (3 * ib.C_F) * N)) / ((ib.c_F / 512) * (1 - a / m_lo))
  let C_dom : ℝ := C_pow * C_w * (|lp.k * (i : ℝ)| + C_U)
  have hz₀_pos : 0 < z₀ := ib.ha_nn.trans_lt ib.ha_lt
  have hC_pow_nn : 0 ≤ C_pow := le_trans (Real.rpow_nonneg hm_lo_pos.le _) (le_max_left _ _)
  have hC_w_nn : 0 ≤ C_w :=
    div_nonneg one_pos.le (mul_nonneg (mul_nonneg (mul_nonneg hm_lo_pos.le (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) hσ_pos.le)
  have hC_U_nn : 0 ≤ C_U :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
      (add_nonneg (mul_nonneg (mul_nonneg two_pos.le (by linarith)) ib.hCF_pos.le)
        (mul_nonneg (mul_nonneg ib.he_nn (Real.sqrt_nonneg _)) (by linarith))))
      (mul_pos hcF_pos h1a_pos).le
  have hC_dom_nn : 0 ≤ C_dom :=
    mul_nonneg (mul_nonneg hC_pow_nn hC_w_nn) (add_nonneg (abs_nonneg _) hC_U_nn)
  refine ⟨C_dom, hC_dom_nn, fun m r hm_lo hmNz hr1 hrN => ?_⟩
  have ham : a < m := ham_lo.trans_le hm_lo
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmr_lt : m * r < z₀ := (mul_le_mul_of_nonneg_left hrN hm_pos.le).trans_lt hmNz
  have hmr_ge : m_lo ≤ m * r := le_trans hm_lo (le_mul_of_one_le_right hm_pos.le hr1.le)
  have hz₀_pos : 0 < z₀ := hm_lo_pos.trans_le (hmr_ge.trans hmr_lt.le)
  have hpow_le : (m * r) ^ (lp.k * (i : ℝ)) ≤ C_pow := by
    rcases le_or_gt 0 (lp.k * (i : ℝ)) with hnn | hneg
    · exact (Real.rpow_le_rpow (hm_lo_pos.trans_le hmr_ge).le hmr_lt.le hnn).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hm_lo_pos hmr_ge hneg.le).trans (le_max_left _ _)
  have hw_lo := (wBranch_asymptotic ib hσs ham hr1 hmr_lt.le).1
  have hw_pos := wBranch_pos ib hσs ham hr1 hmr_lt.le
  have hω_ge : Real.sqrt lp.σ ≤ omega lp (m * r) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (Real.rpow_nonneg (mul_pos hm_pos (zero_lt_one.trans hr1)).le _))
  have h1am : 1 - a / m_lo ≤ r - a / m := by
    have : a / m ≤ a / m_lo := by
      rcases eq_or_lt_of_le ib.ha_nn with rfl | ha_pos
      · simp
      · exact div_le_div_of_nonneg_left ha_pos.le hm_lo_pos hm_lo
    linarith
  have hrt_lo : Real.sqrt (r - 1) * Real.sqrt (1 - a / m_lo) ≤ Real.sqrt ((r - 1) * (r - a / m)) := by
    rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1am (by linarith))
  have hinv_mw : 1 / (m * wBranch lp σ_s r m) ≤ C_w * (r - 1) ^ (-1 / 2 : ℝ) := by
    have hden_pos : 0 < m_lo * (Real.sqrt (ib.c_F / 512) *
        (Real.sqrt (r - 1) * Real.sqrt (1 - a / m_lo)) * Real.sqrt lp.σ) := by positivity
    have hlo_mw : m_lo * (Real.sqrt (ib.c_F / 512) *
        (Real.sqrt (r - 1) * Real.sqrt (1 - a / m_lo)) * Real.sqrt lp.σ) ≤ m * wBranch lp σ_s r m := by
      calc m_lo * (Real.sqrt (ib.c_F / 512) *
              (Real.sqrt (r - 1) * Real.sqrt (1 - a / m_lo)) * Real.sqrt lp.σ)
          ≤ m * (Real.sqrt (ib.c_F / 512) * Real.sqrt ((r - 1) * (r - a / m)) * omega lp (m * r)) := by
              gcongr
        _ ≤ m * wBranch lp σ_s r m := mul_le_mul_of_nonneg_left hw_lo hm_pos.le
    calc 1 / (m * wBranch lp σ_s r m)
        ≤ 1 / (m_lo * (Real.sqrt (ib.c_F / 512) *
            (Real.sqrt (r - 1) * Real.sqrt (1 - a / m_lo)) * Real.sqrt lp.σ)) :=
            one_div_le_one_div_of_le hden_pos hlo_mw
      _ = C_w * (Real.sqrt (r - 1))⁻¹ := by dsimp [C_w]; ring
      _ = C_w * (r - 1) ^ (-1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith)]; norm_num
  have hU_bd := UBranch_bound ib hσs he_bd ham hr1 hmr_lt
  have hw2_lo : (ib.c_F / 512) * ((r - 1) * (1 - a / m_lo)) * omega lp (m * r) ^ 2 ≤
      wBranch lp σ_s r m ^ 2 := by
    have hsq : (Real.sqrt (ib.c_F / 512) * Real.sqrt ((r - 1) * (r - a / m)) * omega lp (m * r)) ^ 2 ≤
        wBranch lp σ_s r m ^ 2 := by
      have h0 : 0 ≤ Real.sqrt (ib.c_F / 512) * Real.sqrt ((r - 1) * (r - a / m)) * omega lp (m * r) :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      exact pow_le_pow_left₀ h0 hw_lo 2
    have heq_sq : (Real.sqrt (ib.c_F / 512) * Real.sqrt ((r - 1) * (r - a / m)) * omega lp (m * r)) ^ 2 =
        (ib.c_F / 512) * ((r - 1) * (r - a / m)) * omega lp (m * r) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hcF_pos.le, Real.sq_sqrt (by nlinarith)]
    have hle_mid : (ib.c_F / 512) * ((r - 1) * (1 - a / m_lo)) * omega lp (m * r) ^ 2 ≤
        (ib.c_F / 512) * ((r - 1) * (r - a / m)) * omega lp (m * r) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h1am (by linarith)) hcF_pos.le) (sq_nonneg _)
    linarith
  have hU_div_bd : |UBranch lp σ_s r m / wBranch lp σ_s r m ^ 2| ≤ C_U := by
    have hω_pos : 0 < omega lp (m * r) :=
      Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg lp.hσ_pos
        (Real.rpow_nonneg (mul_pos hm_pos (zero_lt_one.trans hr1)).le _))
    have hnum_le : |UBranch lp σ_s r m| ≤ Real.exp (1 / 2 : ℝ) * Real.sqrt (z₀ / (m_lo - a)) *
        (r - 1) * (2 * N * ib.C_F + ib.e * Real.sqrt (3 * ib.C_F) * N) * omega lp (m * r) ^ 2 := by
      have hratio : (m * r - a) / (m - a) ≤ z₀ / (m_lo - a) :=
        div_le_div₀ (by positivity) (by linarith [ib.ha_nn]) hma_lo_pos (by linarith)
      have hrt_le : Real.sqrt ((m * r - a) / (m - a)) ≤ Real.sqrt (z₀ / (m_lo - a)) := Real.sqrt_le_sqrt hratio
      have h_lin : 2 * r * ib.C_F + ib.e * Real.sqrt (3 * ib.C_F) * r ≤
          2 * N * ib.C_F + ib.e * Real.sqrt (3 * ib.C_F) * N := by
        have := ib.he_nn; have := ib.hCF_pos; gcongr
      have h1 : Real.exp (1 / 2 : ℝ) * Real.sqrt ((m * r - a) / (m - a)) * (r - 1) *
            (2 * r * ib.C_F + ib.e * Real.sqrt (3 * ib.C_F) * r) * omega lp (m * r) ^ 2 ≤
          Real.exp (1 / 2 : ℝ) * Real.sqrt (z₀ / (m_lo - a)) * (r - 1) *
            (2 * N * ib.C_F + ib.e * Real.sqrt (3 * ib.C_F) * N) * omega lp (m * r) ^ 2 := by
        have := ib.he_nn; have := ib.hCF_pos; gcongr
      exact hU_bd.trans h1
    have hden_pos : 0 < (ib.c_F / 512) * ((r - 1) * (1 - a / m_lo)) * omega lp (m * r) ^ 2 := by positivity
    rw [abs_div, abs_of_pos (sq_pos_of_pos hw_pos)]
    have hnum_nn' : 0 ≤ Real.exp (1 / 2 : ℝ) * Real.sqrt (z₀ / (m_lo - a)) *
        (r - 1) * (2 * N * ib.C_F + ib.e * Real.sqrt (3 * ib.C_F) * N) * omega lp (m * r) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
        (by linarith)) (add_nonneg (mul_nonneg (mul_nonneg two_pos.le (by linarith)) ib.hCF_pos.le)
          (mul_nonneg (mul_nonneg ib.he_nn (Real.sqrt_nonneg _)) (by linarith)))) (sq_nonneg _)
    calc |UBranch lp σ_s r m| / wBranch lp σ_s r m ^ 2
        ≤ (Real.exp (1 / 2 : ℝ) * Real.sqrt (z₀ / (m_lo - a)) * (r - 1) *
            (2 * N * ib.C_F + ib.e * Real.sqrt (3 * ib.C_F) * N) * omega lp (m * r) ^ 2) /
            ((ib.c_F / 512) * ((r - 1) * (1 - a / m_lo)) * omega lp (m * r) ^ 2) :=
            div_le_div₀ hnum_nn' hnum_le hden_pos hw2_lo
      _ = C_U := by
            dsimp [C_U]
            have hω_pos' : omega lp (r * m) ≠ 0 := by simpa [mul_comm] using hω_pos.ne'
            field_simp [h1a_pos.ne', ib.hcF_pos.ne', (by linarith : r - 1 ≠ 0), hω_pos']
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos (mul_pos hm_pos (by linarith)) _),
    abs_of_pos (mul_pos hm_pos hw_pos)]
  have h1_le : (m * r) ^ (lp.k * (i : ℝ)) / (m * wBranch lp σ_s r m) ≤ C_pow * (C_w * (r - 1) ^ (-1 / 2 : ℝ)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hpow_le hinv_mw (by positivity) (by positivity)
  have h2_le : |lp.k * (i : ℝ) - UBranch lp σ_s r m / wBranch lp σ_s r m ^ 2| ≤ |lp.k * (i : ℝ)| + C_U :=
    (abs_sub _ _).trans (add_le_add le_rfl hU_div_bd)
  calc ((m * r) ^ (lp.k * (i : ℝ)) / (m * wBranch lp σ_s r m)) *
        |lp.k * (i : ℝ) - UBranch lp σ_s r m / wBranch lp σ_s r m ^ 2|
      ≤ (C_pow * (C_w * (r - 1) ^ (-1 / 2 : ℝ))) * (|lp.k * (i : ℝ)| + C_U) :=
        mul_le_mul h1_le h2_le (abs_nonneg _) (by positivity)
    _ = C_dom * (r - 1) ^ (-1 / 2 : ℝ) := by dsimp [C_dom]; ring

private lemma hasDerivAt_T_int_case1_inner {lp : LienardParams} {σ_s a z₀ m₀ N : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ham : a < m₀) (hN1 : 1 < N) (hmNz : m₀ * N < z₀) (i : ℤ) :
    let g' : ℝ → ℝ := fun r =>
      ((m₀ * r) ^ (lp.k * (i : ℝ)) / (m₀ * wBranch lp σ_s r m₀)) *
        (lp.k * (i : ℝ) - UBranch lp σ_s r m₀ / wBranch lp σ_s r m₀ ^ 2)
    IntervalIntegrable g' volume 1 N ∧
      HasDerivAt (fun m => ∫ r in (1 : ℝ)..N, (m * r) ^ (lp.k * (i : ℝ)) / wBranch lp σ_s r m)
        (∫ r in (1 : ℝ)..N, g' r) m₀ := by
  dsimp only
  have hm₀_pos : 0 < m₀ := ib.ha_nn.trans_lt ham
  let δ : ℝ := min ((m₀ - a) / 2) ((z₀ / N - m₀) / 2)
  have hδ_pos : 0 < δ :=
    lt_min (by linarith) (div_pos (sub_pos.2 ((lt_div_iff₀ (by linarith)).2 hmNz)) two_pos)
  let s : Set ℝ := Set.Ioo (m₀ - δ) (m₀ + δ)
  have hs : s ∈ 𝓝 m₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hs_bnd : ∀ m ∈ s, a < m ∧ (m₀ - δ) ≤ m ∧ m * N < z₀ := fun m hm => by
    have hδ2 : δ ≤ (z₀ / N - m₀) / 2 := min_le_right _ _
    have hlt_z0 : m < z₀ / N := by linarith [hm.2]
    exact ⟨by have : δ ≤ (m₀ - a) / 2 := min_le_left _ _; linarith [hm.1], hm.1.le, (lt_div_iff₀ (by linarith)).1 hlt_z0⟩
  let m_lo : ℝ := m₀ - δ
  have ham_lo : a < m_lo := by have : δ ≤ (m₀ - a) / 2 := min_le_left _ _; dsimp [m_lo]; linarith
  let g : ℝ → ℝ → ℝ := fun m r => (m * r) ^ (lp.k * (i : ℝ)) / wBranch lp σ_s r m
  let g' : ℝ → ℝ → ℝ := fun m r =>
    ((m * r) ^ (lp.k * (i : ℝ)) / (m * wBranch lp σ_s r m)) *
      (lp.k * (i : ℝ) - UBranch lp σ_s r m / wBranch lp σ_s r m ^ 2)
  have hmeas_ev : ∀ᶠ m in 𝓝 m₀, AEStronglyMeasurable (g m) (volume.restrict (Set.uIoc 1 N)) := by
    filter_upwards [hs] with m hm
    exact (inv_wBranch_intervalIntegrable ib hσs (hs_bnd m hm).1 hN1 (hs_bnd m hm).2.2.le i).def'.1
  have hint_0 : IntervalIntegrable (g m₀) volume 1 N :=
    inv_wBranch_intervalIntegrable ib hσs ham hN1 hmNz.le i
  have hdiff_pt : ∀ r ∈ Set.uIoc (1 : ℝ) N, ∀ m ∈ s, HasDerivAt (fun y => g y r) (g' m r) m := by
    intro r hr m hm
    rw [Set.uIoc_of_le hN1.le] at hr
    obtain ⟨ham_m, _, hmNz_m⟩ := hs_bnd m hm
    have hm_pos : 0 < m := ib.ha_nn.trans_lt ham_m
    have hmr_lt : m * r < z₀ := (mul_le_mul_of_nonneg_left hr.2 hm_pos.le).trans_lt hmNz_m
    have hw_pos := wBranch_pos ib hσs ham_m hr.1 hmr_lt.le
    have hinv := hasDerivAt_inv_wBranch_m ib hσs ham_m hr.1 hmr_lt
    have hmr_pos : 0 < m * r := mul_pos hm_pos (by linarith [hr.1])
    have hpow : HasDerivAt (fun y : ℝ => (y * r) ^ (lp.k * (i : ℝ)))
        ((lp.k * (i : ℝ)) * r * (m * r) ^ (lp.k * (i : ℝ) - 1)) m := by
      have hlin : HasDerivAt (fun y : ℝ => y * r) r m := by simpa using (hasDerivAt_id m).mul_const r
      have hp := (Real.hasDerivAt_rpow_const (p := lp.k * (i : ℝ)) (Or.inl hmr_pos.ne')).comp m hlin
      refine hp.congr_deriv ?_
      rw [sub_eq_add_neg, add_comm]; ring
    have heq : (fun y => g y r) = fun y => (y * r) ^ (lp.k * (i : ℝ)) * (1 / wBranch lp σ_s r y) := by
      ext y; dsimp [g]; ring
    rw [heq]
    refine (hpow.mul hinv).congr_deriv ?_
    have hrpow : (m * r) ^ (lp.k * (i : ℝ) - 1) * (m * r) = (m * r) ^ (lp.k * (i : ℝ)) := by
      calc (m * r) ^ (lp.k * (i : ℝ) - 1) * (m * r)
          = (m * r) ^ (lp.k * (i : ℝ) - 1) * (m * r) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (m * r) ^ ((lp.k * (i : ℝ) - 1) + 1) := by rw [← Real.rpow_add hmr_pos]
        _ = (m * r) ^ (lp.k * (i : ℝ)) := by ring_nf
    dsimp [g']
    calc (lp.k * (i : ℝ)) * r * (m * r) ^ (lp.k * (i : ℝ) - 1) * (1 / wBranch lp σ_s r m) +
          (m * r) ^ (lp.k * (i : ℝ)) * (-UBranch lp σ_s r m / (m * wBranch lp σ_s r m ^ 3))
        = (lp.k * (i : ℝ)) * ((m * r) ^ (lp.k * (i : ℝ) - 1) * (m * r)) / (m * wBranch lp σ_s r m) -
            (m * r) ^ (lp.k * (i : ℝ)) * UBranch lp σ_s r m / (m * wBranch lp σ_s r m ^ 3) := by
            field_simp [hm_pos.ne', hw_pos.ne']; ring
      _ = _ := by rw [hrpow]; field_simp [hm_pos.ne', hw_pos.ne']
  have hmeas_g' : AEStronglyMeasurable (g' m₀) (volume.restrict (Set.uIoc 1 N)) := by
    let s_seq : ℕ → ℝ := fun n => m₀ + δ / ((n : ℝ) + 2)
    have hF_meas : ∀ n, AEStronglyMeasurable (fun r => slope (fun y => g y r) m₀ (s_seq n))
        (volume.restrict (Set.uIoc 1 N)) := fun n => by
      have hm_n : s_seq n ∈ s := ⟨by linarith [div_pos hδ_pos (by positivity : (0 : ℝ) < n + 2)],
        by have : δ / ((n : ℝ) + 2) < δ := div_lt_self hδ_pos (by linarith); dsimp [s_seq]; linarith⟩
      have h1 := (inv_wBranch_intervalIntegrable ib hσs (hs_bnd _ hm_n).1 hN1 (hs_bnd _ hm_n).2.2.le i).1
      have h2 := hint_0.1
      rw [Set.uIoc_of_le hN1.le]
      exact ((h1.sub h2).div_const (s_seq n - m₀)).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun r => by simp [g, slope_def_field])
    refine aestronglyMeasurable_of_tendsto_ae atTop hF_meas ?_
    refine (ae_restrict_mem measurableSet_uIoc).mono fun r hr => ?_
    have hs_lim : Tendsto s_seq atTop (𝓝[≠] m₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [s_seq] using (tendsto_const_nhds (x := m₀)).add h0
      · exact ne_of_gt (by dsimp [s_seq]; linarith [div_pos hδ_pos (by positivity : (0 : ℝ) < n + 2)])
    exact (hasDerivAt_iff_tendsto_slope.1 (hdiff_pt r hr m₀ ⟨by linarith, by linarith⟩)).comp hs_lim
  obtain ⟨C_dom, _, hC_dom⟩ := g'_case1_inner_bound ib hσs he_bd ham_lo hN1 i
  have hbound : ∀ᵐ r ∂volume, r ∈ Set.uIoc (1 : ℝ) N → ∀ m ∈ s,
      ‖g' m r‖ ≤ C_dom * (r - 1) ^ (-1 / 2 : ℝ) := by
    refine Filter.Eventually.of_forall fun r hr m hm => ?_
    rw [Set.uIoc_of_le hN1.le] at hr
    exact hC_dom m r (hs_bnd m hm).2.1 (hs_bnd m hm).2.2 hr.1 hr.2
  have hbound_int : IntervalIntegrable (fun r => C_dom * (r - 1) ^ (-1 / 2 : ℝ)) volume 1 N :=
    rpow_sub_one_half_integrable C_dom N
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas_ev hint_0 hmeas_g'
    hbound hbound_int (Filter.Eventually.of_forall hdiff_pt)

private lemma hasDerivAt_T_int_case1_tail_bound {lp : LienardParams} {σ_s a z₀ m₀ N : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ham : a < m₀) (hN1 : 1 < N) (hmNz : m₀ * N < z₀) (i : ℤ) :
    ∃ δ > (0 : ℝ), a < m₀ - δ ∧ N * (m₀ + δ) < z₀ ∧ m₀ + δ < N * (m₀ - δ) ∧
      ∃ C_tail ≥ (0 : ℝ), ∀ m ∈ Set.Ioo (m₀ - δ) (m₀ + δ), ∀ z ∈ Set.Icc (N * m₀) z₀,
        ‖-(z ^ (lp.k * (i : ℝ)) * deriv (fun x => thetaBranch lp σ_s z x) m /
          vBranch lp σ_s z m ^ 3)‖ ≤ C_tail := by
  have hm₀_pos : 0 < m₀ := ib.ha_nn.trans_lt ham
  have hmNz' : N * m₀ < z₀ := by linarith [mul_comm m₀ N]
  let δ : ℝ := min ((m₀ - a) / 2) (min ((N - 1) * m₀ / (2 * (N + 1))) ((z₀ - N * m₀) / (2 * N)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hm_lo_gt_a : a < m₀ - δ := by
    have h1 : δ ≤ (m₀ - a) / 2 := min_le_left _ _
    linarith
  have hR_lt : N * (m₀ + δ) < z₀ := by
    have : δ ≤ (z₀ - N * m₀) / (2 * N) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : N * δ ≤ (z₀ - N * m₀) / 2 := by
      calc N * δ ≤ N * ((z₀ - N * m₀) / (2 * N)) := mul_le_mul_of_nonneg_left this (by linarith)
        _ = (z₀ - N * m₀) / 2 := by field_simp [(by linarith : N ≠ 0)]
    linarith
  have hm_lt_mid : m₀ + δ < N * (m₀ - δ) := by
    have : δ ≤ (N - 1) * m₀ / (2 * (N + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : (N + 1) * δ ≤ (N - 1) * m₀ / 2 := by
      calc (N + 1) * δ ≤ (N + 1) * ((N - 1) * m₀ / (2 * (N + 1))) :=
            mul_le_mul_of_nonneg_left this (by linarith)
        _ = (N - 1) * m₀ / 2 := by field_simp [(by linarith : N + 1 ≠ 0)]
    linarith [mul_pos (by linarith : 0 < N - 1) hm₀_pos]
  let m_lo : ℝ := m₀ - δ
  let m_hi : ℝ := m₀ + δ
  have hm_lo_pos : 0 < m_lo := ib.ha_nn.trans_lt hm_lo_gt_a
  have hm₀_lt : m₀ < z₀ := (lt_mul_of_one_lt_left hm₀_pos hN1).trans hmNz'
  let F_max : ℝ := ib.C_F * z₀ * omega lp z₀ ^ 2
  have hF_max_nn : 0 ≤ F_max :=
    mul_nonneg (mul_nonneg ib.hCF_pos.le (hm₀_pos.trans hm₀_lt).le) (sq_nonneg _)
  let r_min : ℝ := N * m₀
  have hr_min_pos : 0 < r_min := mul_pos (by linarith) hm₀_pos
  have hrm_diff : 0 < r_min - m_hi := by
    have : N * m_lo < r_min := by dsimp [r_min, m_lo]; nlinarith
    linarith
  let v_min : ℝ := Real.sqrt (ib.c_F / 512) * Real.sqrt ((r_min - m_hi) * (r_min - a)) * Real.sqrt lp.σ
  have hv_min_pos : 0 < v_min := by
    have hcF_pos : 0 < ib.c_F / 512 := div_pos ib.hcF_pos (by norm_num)
    have hr_a : 0 < r_min - a := by linarith
    have hσ_pos : 0 < lp.σ := lp.hσ_pos
    positivity
  let C_pow : ℝ := max (r_min ^ (lp.k * (i : ℝ))) (z₀ ^ (lp.k * (i : ℝ)))
  let C_th : ℝ := Real.exp (1 / 4 : ℝ) * F_max * (z₀ / (m_lo - a)) ^ (1 / 4 : ℝ)
  let C_tail : ℝ := C_pow * C_th / v_min ^ 3
  have hC_pow_nn : 0 ≤ C_pow := le_trans (Real.rpow_nonneg hr_min_pos.le _) (le_max_left _ _)
  have hC_th_nn : 0 ≤ C_th :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le hF_max_nn)
      (Real.rpow_nonneg (div_nonneg (hm₀_pos.trans hm₀_lt).le (sub_pos.2 hm_lo_gt_a).le) _)
  have hC_tail_nn : 0 ≤ C_tail := div_nonneg (mul_nonneg hC_pow_nn hC_th_nn) (pow_nonneg hv_min_pos.le 3)
  refine ⟨δ, hδ_pos, hm_lo_gt_a, hR_lt, hm_lt_mid, C_tail, hC_tail_nn, fun m hm z hz => ?_⟩
  have ham_m : a < m := hm_lo_gt_a.trans hm.1
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham_m
  have hmz : m < z := by
    have h1 : N * m_lo < r_min := by dsimp [r_min, m_lo]; nlinarith
    exact hm.2.trans (hm_lt_mid.trans (h1.trans_le hz.1))
  have hzz₀ : z ≤ z₀ := hz.2
  have hpow : z ^ (lp.k * (i : ℝ)) ≤ C_pow := by
    rcases le_or_gt 0 (lp.k * (i : ℝ)) with hnn | hneg
    · exact (Real.rpow_le_rpow (hr_min_pos.trans_le hz.1).le hzz₀ hnn).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hr_min_pos hz.1 hneg.le).trans (le_max_left _ _)
  have hth := (deriv_thetaBranch_z_wrt_m_eq_and_bound ib hσs he_bd ham_m hmz hzz₀).2
  have hFm : lp.F m ≤ F_max := by
    have hm_le_z0 : m ≤ z₀ := hmz.le.trans hzz₀
    have h1 := (ib.hF_bd m ⟨ham_m, hm_le_z0⟩).2
    have hω_le : omega lp m ≤ omega lp z₀ :=
      Real.sqrt_le_sqrt (add_le_add le_rfl (Real.rpow_le_rpow hm_pos.le hm_le_z0 lp.hk_pos.le))
    have hω2 : omega lp m ^ 2 ≤ omega lp z₀ ^ 2 := by
      have : 0 ≤ omega lp m := Real.sqrt_nonneg _; gcongr
    calc lp.F m ≤ ib.C_F * (m - a) * omega lp m ^ 2 := h1
      _ ≤ ib.C_F * z₀ * omega lp z₀ ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [ib.ha_nn]) ib.hCF_pos.le)
            hω2 (sq_nonneg _) (mul_nonneg ib.hCF_pos.le (hm₀_pos.trans hm₀_lt).le)
  have hratio_nn : 0 ≤ z₀ / (m_lo - a) := div_nonneg (hm₀_pos.trans hm₀_lt).le (sub_pos.2 hm_lo_gt_a).le
  have hratio_le : (z - a) / (m - a) ≤ z₀ / (m_lo - a) :=
    div_le_div₀ (hm₀_pos.trans hm₀_lt).le (by linarith [ib.ha_nn]) (by linarith [hm_lo_gt_a]) (by linarith [hm.1])
  have hth_bd : |deriv (fun x => thetaBranch lp σ_s z x) m| ≤ C_th := by
    have hza_nn : 0 ≤ (z - a) / (m - a) := div_nonneg (by linarith) (sub_pos.2 ham_m).le
    have hpow_le : ((z - a) / (m - a)) ^ (1 / 4 : ℝ) ≤ (z₀ / (m_lo - a)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hza_nn hratio_le (by norm_num)
    have hexp_nn : 0 ≤ Real.exp (1 / 4 : ℝ) := (Real.exp_pos _).le
    calc |deriv (fun x => thetaBranch lp σ_s z x) m|
        ≤ Real.exp (1 / 4 : ℝ) * lp.F m * ((z - a) / (m - a)) ^ (1 / 4 : ℝ) := hth
      _ ≤ Real.exp (1 / 4 : ℝ) * F_max * (z₀ / (m_lo - a)) ^ (1 / 4 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hFm hexp_nn) hpow_le (Real.rpow_nonneg hza_nn _)
            (mul_nonneg hexp_nn hF_max_nn)
  have hv_ge : v_min ≤ vBranch lp σ_s z m := by
    have hv_lo := (vBranch_asymptotic ib hσs ham_m hmz hzz₀).1
    have hrt : Real.sqrt ((r_min - m_hi) * (r_min - a)) ≤ Real.sqrt ((z - m) * (z - a)) :=
      Real.sqrt_le_sqrt (mul_le_mul (by linarith [hm.2, hz.1]) (by linarith [hz.1]) (by linarith) (by linarith))
    have hω : Real.sqrt lp.σ ≤ omega lp z :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (Real.rpow_nonneg (hm_pos.trans hmz).le _))
    calc v_min = Real.sqrt (ib.c_F / 512) * Real.sqrt ((r_min - m_hi) * (r_min - a)) * Real.sqrt lp.σ := rfl
      _ ≤ Real.sqrt (ib.c_F / 512) * Real.sqrt ((z - m) * (z - a)) * omega lp z := by gcongr
      _ ≤ vBranch lp σ_s z m := hv_lo
  have hv_pos := vBranch_pos ib hσs ham_m hmz hzz₀
  rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (hm_pos.trans hmz) _), abs_of_pos (pow_pos hv_pos 3)]
  have hv3 : v_min ^ 3 ≤ vBranch lp σ_s z m ^ 3 := pow_le_pow_left₀ hv_min_pos.le hv_ge 3
  have hznn : 0 ≤ z ^ (lp.k * (i : ℝ)) := Real.rpow_nonneg (hm_pos.trans hmz).le _
  exact div_le_div₀ (mul_nonneg hC_pow_nn hC_th_nn) (mul_le_mul hpow hth_bd (abs_nonneg _) hC_pow_nn)
    (pow_pos hv_min_pos 3) hv3

private lemma hasDerivAt_T_int_case1_tail {lp : LienardParams} {σ_s a z₀ m₀ N : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ham : a < m₀) (hN1 : 1 < N) (hmNz : m₀ * N < z₀) (i : ℤ) :
    let g' : ℝ → ℝ := fun z =>
      -(z ^ (lp.k * (i : ℝ)) * deriv (fun x => thetaBranch lp σ_s z x) m₀ / vBranch lp σ_s z m₀ ^ 3)
    IntervalIntegrable g' volume (N * m₀) z₀ ∧
      HasDerivAt (fun m => ∫ z in (N * m)..z₀, z ^ (lp.k * (i : ℝ)) / vBranch lp σ_s z m)
        ((∫ z in (N * m₀)..z₀, g' z) - N * ((N * m₀) ^ (lp.k * (i : ℝ)) / vBranch lp σ_s (N * m₀) m₀)) m₀ := by
  dsimp only
  have hm₀_pos : 0 < m₀ := ib.ha_nn.trans_lt ham
  obtain ⟨δ, hδ_pos, hm_lo_gt_a, hR_lt, hm_lt_mid, C_tail, _, hC_tail⟩ :=
    hasDerivAt_T_int_case1_tail_bound ib hσs he_bd ham hN1 hmNz i
  let s : Set ℝ := Set.Ioo (m₀ - δ) (m₀ + δ)
  have hs : s ∈ 𝓝 m₀ := Ioo_mem_nhds (by linarith) (by linarith)
  let r_mid : ℝ := N * (m₀ - δ)
  let R_hi : ℝ := N * (m₀ + δ)
  let g : ℝ → ℝ → ℝ := fun m z => z ^ (lp.k * (i : ℝ)) / vBranch lp σ_s z m
  let g' : ℝ → ℝ → ℝ := fun m z =>
    -(z ^ (lp.k * (i : ℝ)) * deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m ^ 3)
  have hmz_all : ∀ m ∈ s, ∀ z ∈ Set.Icc r_mid z₀, a < m ∧ m < z ∧ z ≤ z₀ := fun m hm z hz =>
    ⟨hm_lo_gt_a.trans hm.1, (hm.2.trans hm_lt_mid).trans_le hz.1, hz.2⟩
  have hr₁_mem : ∀ m ∈ s, N * m ∈ Set.Icc r_mid R_hi := fun m hm =>
    ⟨mul_le_mul_of_nonneg_left hm.1.le (by linarith), mul_le_mul_of_nonneg_left hm.2.le (by linarith)⟩
  have hmNz' : N * m₀ < z₀ := by linarith [mul_comm m₀ N]
  have hg_int_ev : ∀ᶠ m in 𝓝 m₀, IntervalIntegrable (g m) volume (N * m₀) z₀ := by
    filter_upwards [hs] with m hm
    have hm_gt : a < m := hm_lo_gt_a.trans hm.1
    have hlt_m : m < N * m₀ :=
      (hm.2.trans hm_lt_mid).trans_le (mul_le_mul_of_nonneg_left (by linarith [hm.1]) (by linarith))
    have hbase := T_int_weight_integrable ib hσs hm_gt (hlt_m.trans hmNz') le_rfl i
    exact hbase.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hlt_m.le, hmNz'.le⟩))
      Set.right_mem_uIcc)
  have hg_cont : ContinuousOn (Function.uncurry g) (s ×ˢ Set.Icc r_mid R_hi) := by
    intro ⟨m, z⟩ ⟨hm, hz⟩
    obtain ⟨ham_m, hmz, _⟩ := hmz_all m hm z ⟨hz.1, hz.2.trans hR_lt.le⟩
    have hzz₀ : z < z₀ := hz.2.trans_lt hR_lt
    have hv_cd : ContinuousAt (fun q : ℝ × ℝ => vBranch lp σ_s q.1 q.2) (z, m) :=
      (innerBranch_joint_contDiffAt ib hσs ham_m hmz hzz₀.le).2.1.continuousAt
    have hv_pos := vBranch_pos ib hσs ham_m hmz hzz₀.le
    have hz_pos : 0 < z := (ib.ha_nn.trans_lt ham_m).trans hmz
    have hp_ca : ContinuousAt (fun q : ℝ × ℝ => q.2 ^ (lp.k * (i : ℝ))) (m, z) :=
      (continuousAt_snd.rpow_const (Or.inl hz_pos.ne'))
    have hv_ca : ContinuousAt (fun q : ℝ × ℝ => vBranch lp σ_s q.2 q.1) (m, z) :=
      hv_cd.comp_of_eq (continuousAt_snd.prodMk continuousAt_fst :
        ContinuousAt (fun q : ℝ × ℝ => (q.2, q.1)) (m, z)) rfl
    exact (hp_ca.div hv_ca hv_pos.ne').continuousWithinAt
  have hdiff_pt : ∀ z ∈ Set.uIoc (N * m₀) z₀, ∀ m ∈ s, HasDerivAt (fun y => g y z) (g' m z) m := by
    intro z hz m hm
    rw [Set.uIoc_of_le hmNz'.le] at hz
    have hz_Icc : z ∈ Set.Icc (N * m₀) z₀ := ⟨hz.1.le, hz.2⟩
    have hz_Icc' : z ∈ Set.Icc r_mid z₀ := ⟨(by dsimp [r_mid]; nlinarith [hδ_pos] : r_mid ≤ N * m₀).trans hz_Icc.1, hz_Icc.2⟩
    obtain ⟨ham_m, hmz, hzz₀⟩ := hmz_all m hm z hz_Icc'
    have hcd := (innerBranch_joint_contDiffAt ib hσs ham_m hmz hzz₀).2.2
    have hth_eq : ∀ᶠ y in 𝓝 m, vBranch lp σ_s z y = Real.sqrt (2 * thetaBranch lp σ_s z y) := by
      filter_upwards [Ioo_mem_nhds ham_m hmz] with y hy
      have hy_gt : a < y := hy.1
      have hy_lt : y < z := hy.2
      have hv_nn := (vBranch_pos ib hσs hy_gt hy_lt hzz₀).le
      dsimp [thetaBranch]
      rw [show 2 * (vBranch lp σ_s z y ^ 2 / 2) = vBranch lp σ_s z y ^ 2 by ring, Real.sqrt_sq hv_nn]
    have hth_der : HasDerivAt (fun y => thetaBranch lp σ_s z y) (deriv (fun x => thetaBranch lp σ_s z x) m) m :=
      (hcd.comp m (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp) |>.hasDerivAt
    have hv_pos := vBranch_pos ib hσs ham_m hmz hzz₀
    have h2th_ne : 2 * thetaBranch lp σ_s z m ≠ 0 := by
      dsimp [thetaBranch]; linarith [sq_pos_of_pos hv_pos]
    have hv_der : HasDerivAt (fun y => vBranch lp σ_s z y)
        (deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m) m := by
      have hsq := (hth_der.const_mul 2).sqrt h2th_ne
      refine (hsq.congr_of_eventuallyEq (hth_eq.mono fun _ h => h)).congr_deriv ?_
      have hsqrt_eq : Real.sqrt (2 * thetaBranch lp σ_s z m) = vBranch lp σ_s z m := by
        dsimp [thetaBranch]
        rw [show 2 * (vBranch lp σ_s z m ^ 2 / 2) = vBranch lp σ_s z m ^ 2 by ring, Real.sqrt_sq hv_pos.le]
      rw [hsqrt_eq]; field_simp [hv_pos.ne']
    have hinv := ((hasDerivAt_const m (z ^ (lp.k * (i : ℝ)))).div hv_der hv_pos.ne')
    refine hinv.congr_deriv ?_
    dsimp [g']; field_simp [hv_pos.ne']; ring
  have hmeas_g' : AEStronglyMeasurable (g' m₀) (volume.restrict (Set.uIoc (N * m₀) z₀)) := by
    let s_seq : ℕ → ℝ := fun n => m₀ + δ / ((n : ℝ) + 2)
    have hF_meas : ∀ n, AEStronglyMeasurable (fun z => slope (fun y => g y z) m₀ (s_seq n))
        (volume.restrict (Set.uIoc (N * m₀) z₀)) := fun n => by
      have hm_n : s_seq n ∈ s := ⟨by linarith [div_pos hδ_pos (by positivity : (0 : ℝ) < n + 2)],
        by have : δ / ((n : ℝ) + 2) < δ := div_lt_self hδ_pos (by linarith); dsimp [s_seq]; linarith⟩
      have hm_gt : a < s_seq n := hm_lo_gt_a.trans hm_n.1
      have hlt_m : s_seq n < N * m₀ :=
        (hm_n.2.trans hm_lt_mid).trans_le (mul_le_mul_of_nonneg_left (by linarith [hm_n.1]) (by linarith))
      have h1 : IntervalIntegrable (g (s_seq n)) volume (N * m₀) z₀ :=
        (T_int_weight_integrable ib hσs hm_gt (hlt_m.trans hmNz') le_rfl i).mono_set
          (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hlt_m.le, hmNz'.le⟩)) Set.right_mem_uIcc)
      have h2 := hg_int_ev.self_of_nhds
      rw [Set.uIoc_of_le hmNz'.le]
      exact ((h1.1.sub h2.1).div_const (s_seq n - m₀)).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun z => by simp [slope_def_field])
    refine aestronglyMeasurable_of_tendsto_ae atTop hF_meas ?_
    refine (ae_restrict_mem measurableSet_uIoc).mono fun z hz => ?_
    have hs_lim : Tendsto s_seq atTop (𝓝[≠] m₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [s_seq] using (tendsto_const_nhds (x := m₀)).add h0
      · exact ne_of_gt (by dsimp [s_seq]; linarith [div_pos hδ_pos (by positivity : (0 : ℝ) < n + 2)])
    exact (hasDerivAt_iff_tendsto_slope.1 (hdiff_pt z hz m₀ ⟨by linarith, by linarith⟩)).comp hs_lim
  have hbound : ∀ᵐ z ∂volume, z ∈ Set.uIoc (N * m₀) z₀ → ∀ m ∈ s, ‖g' m z‖ ≤ C_tail := by
    refine Filter.Eventually.of_forall fun z hz m hm => ?_
    rw [Set.uIoc_of_le (by linarith [hmNz])] at hz
    exact hC_tail m hm z ⟨hz.1.le, hz.2⟩
  have hr₁_der : HasDerivAt (fun m => N * m) N m₀ := by simpa using (hasDerivAt_id m₀).const_mul N
  have hr_mid : r_mid < N * m₀ := by dsimp [r_mid]; nlinarith [hδ_pos]
  have hr1_hi : N * m₀ < R_hi := by dsimp [R_hi]; nlinarith [hδ_pos]
  exact hasDerivAt_integral_lower_moving hr₁_der hr_mid hr1_hi hs hr₁_mem
    hg_int_ev hmeas_g' intervalIntegrable_const hbound (Filter.Eventually.of_forall hdiff_pt) hg_cont

lemma hasDerivAt_T_int_case1 {lp : LienardParams} {a z₀ m₀ N : ℝ}
    (ib : InnerBounds lp a z₀) (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ham : a < m₀) (hN1 : 1 < N) (hmNz : m₀ * N < z₀) (i : ℤ) :
    let d_in : ℝ → ℝ := fun σ_s => ∫ r in (1 : ℝ)..N,
      ((m₀ * r) ^ (lp.k * (i : ℝ)) / (m₀ * wBranch lp σ_s r m₀)) *
        (lp.k * (i : ℝ) - UBranch lp σ_s r m₀ / wBranch lp σ_s r m₀ ^ 2)
    let d_tail : ℝ → ℝ := fun σ_s =>
      (∫ z in (N * m₀)..z₀, -(z ^ (lp.k * (i : ℝ)) *
        deriv (fun x => thetaBranch lp σ_s z x) m₀ / vBranch lp σ_s z m₀ ^ 3)) -
      N * ((N * m₀) ^ (lp.k * (i : ℝ)) / vBranch lp σ_s (N * m₀) m₀)
    IntervalIntegrable (fun r => ((m₀ * r) ^ (lp.k * (i : ℝ)) / (m₀ * wBranch lp 1 r m₀)) *
        (lp.k * (i : ℝ) - UBranch lp 1 r m₀ / wBranch lp 1 r m₀ ^ 2)) volume 1 N ∧
    IntervalIntegrable (fun r => ((m₀ * r) ^ (lp.k * (i : ℝ)) / (m₀ * wBranch lp (-1) r m₀)) *
        (lp.k * (i : ℝ) - UBranch lp (-1) r m₀ / wBranch lp (-1) r m₀ ^ 2)) volume 1 N ∧
    IntervalIntegrable (fun z => -(z ^ (lp.k * (i : ℝ)) *
        deriv (fun x => thetaBranch lp 1 z x) m₀ / vBranch lp 1 z m₀ ^ 3)) volume (N * m₀) z₀ ∧
    IntervalIntegrable (fun z => -(z ^ (lp.k * (i : ℝ)) *
        deriv (fun x => thetaBranch lp (-1) z x) m₀ / vBranch lp (-1) z m₀ ^ 3)) volume (N * m₀) z₀ ∧
    HasDerivAt (fun m => T_int lp z₀ m i) (d_in 1 + d_tail 1 + (d_in (-1) + d_tail (-1))) m₀ := by
  dsimp only
  have hm₀_pos : 0 < m₀ := ib.ha_nn.trans_lt ham
  have h1_in := hasDerivAt_T_int_case1_inner ib (Or.inl rfl) he_bd ham hN1 hmNz i
  have hm1_in := hasDerivAt_T_int_case1_inner ib (Or.inr rfl) he_bd ham hN1 hmNz i
  have h1_tl := hasDerivAt_T_int_case1_tail ib (Or.inl rfl) he_bd ham hN1 hmNz i
  have hm1_tl := hasDerivAt_T_int_case1_tail ib (Or.inr rfl) he_bd ham hN1 hmNz i
  refine ⟨h1_in.1, hm1_in.1, h1_tl.1, hm1_tl.1, ?_⟩
  have hm₀_div : m₀ < z₀ / N := (lt_div_iff₀ (by linarith)).2 hmNz
  let s_ev : Set ℝ := Set.Ioo ((a + m₀) / 2) ((m₀ + z₀ / N) / 2)
  have hs_ev : s_ev ∈ 𝓝 m₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hbranch : ∀ σ_s : ℝ, σ_s = 1 ∨ σ_s = -1 →
      (fun m => ∫ z in m..z₀, z ^ (lp.k * (i : ℝ)) / vBranch lp σ_s z m) =ᶠ[𝓝 m₀]
        fun m => (∫ r in (1 : ℝ)..N, (m * r) ^ (lp.k * (i : ℝ)) / wBranch lp σ_s r m) +
          (∫ z in (N * m)..z₀, z ^ (lp.k * (i : ℝ)) / vBranch lp σ_s z m) := by
    intro σ_s hσs
    filter_upwards [hs_ev] with m hm
    have ham_m : a < m := by linarith [hm.1]
    have hm_pos : 0 < m := ib.ha_nn.trans_lt ham_m
    have hmN_lt : m * N < z₀ := (lt_div_iff₀ (by linarith : 0 < N)).1 (by linarith [hm.2])
    have hm_lt_Nm : m < N * m := lt_mul_of_one_lt_left hm_pos hN1
    have hNm_lt_z0 : N * m < z₀ := by linarith [mul_comm m N]
    have hmz_lt : m < z₀ := hm_lt_Nm.trans hNm_lt_z0
    have h_all := T_int_weight_integrable ib hσs ham_m hmz_lt le_rfl i
    have h1 := h_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.2 (Or.inl ⟨hm_lt_Nm.le, hNm_lt_z0.le⟩)))
    have h2 := h_all.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.2 (Or.inl ⟨hm_lt_Nm.le, hNm_lt_z0.le⟩)) Set.right_mem_uIcc)
    have hsplit : ∫ z in m..z₀, z ^ (lp.k * (i : ℝ)) / vBranch lp σ_s z m =
        (∫ z in m..(N * m), z ^ (lp.k * (i : ℝ)) / vBranch lp σ_s z m) +
        (∫ z in (N * m)..z₀, z ^ (lp.k * (i : ℝ)) / vBranch lp σ_s z m) :=
      (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    have hsub : ∫ r in (1 : ℝ)..N, (m * r) ^ (lp.k * (i : ℝ)) / wBranch lp σ_s r m =
        ∫ z in m..(N * m), z ^ (lp.k * (i : ℝ)) / vBranch lp σ_s z m := by
      have h_eq : (fun r => (m * r) ^ (lp.k * (i : ℝ)) / wBranch lp σ_s r m) =
          fun r => m * ((m * r) ^ (lp.k * (i : ℝ)) / vBranch lp σ_s (m * r) m) := by
        ext r; dsimp [wBranch]; field_simp [hm_pos.ne']
      rw [h_eq, intervalIntegral.integral_const_mul, ← smul_eq_mul]
      exact (intervalIntegral.smul_integral_comp_mul_left
        (f := fun z => z ^ (lp.k * (i : ℝ)) / vBranch lp σ_s z m) m (a := (1 : ℝ)) (b := N)).trans
        (by rw [mul_one, mul_comm m N])
    rw [hsplit, hsub]
  have hT_ev : (fun m => T_int lp z₀ m i) =ᶠ[𝓝 m₀]
      fun m => (∫ z in m..z₀, z ^ (lp.k * (i : ℝ)) / vBranch lp 1 z m) +
        (∫ z in m..z₀, z ^ (lp.k * (i : ℝ)) / vBranch lp (-1) z m) := by
    filter_upwards [hs_ev] with m hm
    have ham_m : a < m := by linarith [hm.1]
    have hm_pos : 0 < m := ib.ha_nn.trans_lt ham_m
    have hmz : m < z₀ := by
      have : m * N < z₀ := (lt_div_iff₀ (by linarith : 0 < N)).1 (by linarith [hm.2])
      nlinarith [hN1]
    exact T_int_eq_add ib ham_m hmz i
  let d_in : ℝ → ℝ := fun σ_s => ∫ r in (1 : ℝ)..N,
    ((m₀ * r) ^ (lp.k * (i : ℝ)) / (m₀ * wBranch lp σ_s r m₀)) *
      (lp.k * (i : ℝ) - UBranch lp σ_s r m₀ / wBranch lp σ_s r m₀ ^ 2)
  let d_tail : ℝ → ℝ := fun σ_s =>
    (∫ z in (N * m₀)..z₀, -(z ^ (lp.k * (i : ℝ)) *
      deriv (fun x => thetaBranch lp σ_s z x) m₀ / vBranch lp σ_s z m₀ ^ 3)) -
    N * ((N * m₀) ^ (lp.k * (i : ℝ)) / vBranch lp σ_s (N * m₀) m₀)
  have h1_sum : HasDerivAt (fun m =>
      (∫ r in (1 : ℝ)..N, (m * r) ^ (lp.k * (i : ℝ)) / wBranch lp 1 r m) +
      (∫ z in (N * m)..z₀, z ^ (lp.k * (i : ℝ)) / vBranch lp 1 z m)) (d_in 1 + d_tail 1) m₀ :=
    h1_in.2.add h1_tl.2
  have hm1_sum : HasDerivAt (fun m =>
      (∫ r in (1 : ℝ)..N, (m * r) ^ (lp.k * (i : ℝ)) / wBranch lp (-1) r m) +
      (∫ z in (N * m)..z₀, z ^ (lp.k * (i : ℝ)) / vBranch lp (-1) z m)) (d_in (-1) + d_tail (-1)) m₀ :=
    hm1_in.2.add hm1_tl.2
  have hd1 := h1_sum.congr_of_eventuallyEq (hbranch 1 (Or.inl rfl))
  have hdm1 := hm1_sum.congr_of_eventuallyEq (hbranch (-1) (Or.inr rfl))
  exact (hd1.add hdm1).congr_of_eventuallyEq hT_ev

structure Case1Seq where
  b₀ : ℝ
  c₀ : ℝ
  s : ℝ
  hval : ValidBaseParams b₀ c₀
  hc0_eq : c₀ = 0 → b₀ = -2
  hs : s = 1 ∨ s = -1
  hnot_pos : ¬ (s = -1 ∧ 0 < c₀)
  p : ℕ → NormalParams
  hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩)
  havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c
  hk : ∀ n, 0 < (p n).k
  wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))
  m : ℕ → ℝ
  hm_gt : ∀ n, (if (wellLienard c₀ s hs (p n) (hk n)).d = 0 then 0
    else (wr n).L ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k)) < m n
  hm0 : Tendsto m atTop (𝓝 0)
  hB0 : Tendsto (fun n => (wellLienard c₀ s hs (p n) (hk n)).B) atTop (𝓝 0)
  ell0 : ℝ
  hell0_nn : 0 ≤ ell0
  hell0_lt : ell0 < 1
  hell0 : Tendsto (fun n => (if (wellLienard c₀ s hs (p n) (hk n)).d = 0 then 0
    else (wr n).L ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k)) / m n) atTop (𝓝 ell0)
  lam0 : ℝ
  hlam0_nn : 0 ≤ lam0
  hlam0_le : lam0 ≤ 1
  hlam0 : Tendsto (fun n => (wellLienard c₀ s hs (p n) (hk n)).σ /
    omega (wellLienard c₀ s hs (p n) (hk n)) (m n) ^ 2) atTop (𝓝 lam0)

namespace Case1Seq

noncomputable def lp (cs : Case1Seq) (n : ℕ) : LienardParams :=
  wellLienard cs.c₀ cs.s cs.hs (cs.p n) (cs.hk n)

noncomputable def a (cs : Case1Seq) (n : ℕ) : ℝ :=
  if (cs.lp n).d = 0 then 0 else (cs.wr n).L ^ (1 / (cs.lp n).k)

noncomputable def ωm (cs : Case1Seq) (n : ℕ) : ℝ :=
  omega (cs.lp n) (cs.m n)

noncomputable def Q (cs : Case1Seq) (n : ℕ) : ℝ :=
  cs.m n ^ (cs.lp n).k

lemma a_nn (cs : Case1Seq) (n : ℕ) : 0 ≤ cs.a n := by
  dsimp [Case1Seq.a]; split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (cs.wr n).hL_nonneg _

lemma m_pos (cs : Case1Seq) (n : ℕ) : 0 < cs.m n :=
  (cs.a_nn n).trans_lt (cs.hm_gt n)

lemma ωm_pos (cs : Case1Seq) (n : ℕ) : 0 < cs.ωm n :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (cs.lp n).hσ_pos (Real.rpow_nonneg (cs.m_pos n).le _))

lemma ωm_sq (cs : Case1Seq) (n : ℕ) : cs.ωm n ^ 2 = (cs.lp n).σ + cs.Q n := by
  dsimp [Case1Seq.ωm, Case1Seq.Q, omega]
  exact Real.sq_sqrt (add_nonneg (cs.lp n).hσ_pos.le (Real.rpow_nonneg (cs.m_pos n).le _))

private lemma bp_norm_components_le (p : NormalParams) :
    |p.k| ≤ ‖p‖ ∧ |p.ρ| ≤ ‖p‖ ∧ |p.b| ≤ ‖p‖ ∧ |p.c| ≤ ‖p‖ ∧
    |p.d| ≤ ‖p‖ ∧ |p.α| ≤ ‖p‖ ∧ |p.β| ≤ ‖p‖ := by
  have h : ∀ i : Fin 7, |NormalParams.toFin p i| ≤ ‖p‖ := fun i =>
    norm_le_pi_norm (NormalParams.toFin p) i
  exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩

private lemma tendsto_np_proj {p : ℕ → NormalParams} {p₀ : NormalParams}
    (hp : Tendsto p atTop (𝓝 p₀)) (f : NormalParams → ℝ)
    (hbd : ∀ q : NormalParams, |f q| ≤ ‖q‖)
    (hsub : ∀ n, f (p n) - f p₀ = f (p n - p₀)) :
    Tendsto (fun n => f (p n)) atTop (𝓝 (f p₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hp ε hε] with n hn
  rw [Real.dist_eq, hsub n]
  rw [dist_eq_norm] at hn
  exact (hbd (p n - p₀)).trans_lt hn

lemma p_comps_tendsto (cs : Case1Seq) :
    Tendsto (fun n => (cs.p n).k) atTop (𝓝 2) ∧
    Tendsto (fun n => (cs.p n).ρ) atTop (𝓝 1) ∧
    Tendsto (fun n => (cs.p n).b) atTop (𝓝 cs.b₀) ∧
    Tendsto (fun n => (cs.p n).c) atTop (𝓝 cs.c₀) ∧
    Tendsto (fun n => (cs.p n).d) atTop (𝓝 0) ∧
    Tendsto (fun n => (cs.p n).α) atTop (𝓝 0) ∧
    Tendsto (fun n => (cs.p n).β) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_np_proj cs.hp NormalParams.k (fun q => (bp_norm_components_le q).1) (fun _ => rfl)
  · exact tendsto_np_proj cs.hp NormalParams.ρ (fun q => (bp_norm_components_le q).2.1) (fun _ => rfl)
  · exact tendsto_np_proj cs.hp NormalParams.b (fun q => (bp_norm_components_le q).2.2.1) (fun _ => rfl)
  · exact tendsto_np_proj cs.hp NormalParams.c (fun q => (bp_norm_components_le q).2.2.2.1) (fun _ => rfl)
  · simpa using tendsto_np_proj cs.hp NormalParams.d (fun q => (bp_norm_components_le q).2.2.2.2.1) (fun _ => by simp)
  · simpa using tendsto_np_proj cs.hp NormalParams.α (fun q => (bp_norm_components_le q).2.2.2.2.2.1) (fun _ => by simp)
  · simpa using tendsto_np_proj cs.hp NormalParams.β (fun q => (bp_norm_components_le q).2.2.2.2.2.2) (fun _ => by simp)

lemma ell_pos_imp_lambda_one (cs : Case1Seq) (hpos : 0 < cs.ell0) : cs.lam0 = 1 := by
  have hd_ne : ∀ᶠ n in atTop, (cs.lp n).d ≠ 0 := by
    filter_upwards [cs.hell0 (Ioi_mem_nhds (half_lt_self hpos))] with n hn hd0
    have ha0 : cs.a n = 0 := by simp [Case1Seq.a, hd0]
    change cs.ell0 / 2 < cs.a n / cs.m n at hn
    rw [ha0, zero_div] at hn
    linarith [hn]
  have hratio : Tendsto (fun n => cs.Q n / (cs.lp n).σ) atTop (𝓝 0) := by
    have hk_t := cs.p_comps_tendsto.1
    have hd_t := cs.p_comps_tendsto.2.2.2.2.1
    have hL_div : ∀ᶠ n in atTop, cs.a n / cs.m n > cs.ell0 / 2 ∧
        (cs.lp n).d ≠ 0 ∧ 7 / 4 ≤ (cs.lp n).k ∧ (cs.lp n).k ≤ 9 / 4 := by
      filter_upwards [cs.hell0 (Ioi_mem_nhds (half_lt_self hpos)), hd_ne,
        hk_t (Ioo_mem_nhds (by norm_num : (7 / 4 : ℝ) < 2) (by norm_num : (2 : ℝ) < 9 / 4))] with n h1 h2 h3
      exact ⟨h1, h2, h3.1.le, h3.2.le⟩
    have hbd : ∀ᶠ n in atTop, 0 ≤ cs.Q n / (cs.lp n).σ ∧
        cs.Q n / (cs.lp n).σ ≤ 2 * |(cs.p n).d| / (cs.ell0 / 2) ^ (9 / 4 : ℝ) := by
      filter_upwards [hL_div] with n ⟨hrat, hd0, hk1, hk2⟩
      have hQ_pos : 0 < cs.Q n := Real.rpow_pos_of_pos (cs.m_pos n) _
      refine ⟨div_nonneg hQ_pos.le (cs.lp n).hσ_pos.le, ?_⟩
      have ha_pow : (cs.a n) ^ (cs.lp n).k = (cs.wr n).L := by
        dsimp [Case1Seq.a]; rw [if_neg hd0, ← Real.rpow_mul (cs.wr n).hL_nonneg,
          one_div_mul_cancel (cs.lp n).hk_pos.ne', Real.rpow_one]
      have hrat_le1 : cs.a n / cs.m n < 1 := (div_lt_one (cs.m_pos n)).2 (cs.hm_gt n)
      have hpow_ge : (cs.ell0 / 2) ^ (9 / 4 : ℝ) ≤ (cs.a n / cs.m n) ^ (cs.lp n).k := by
        calc (cs.ell0 / 2) ^ (9 / 4 : ℝ) ≤ (cs.ell0 / 2) ^ (cs.lp n).k :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hk2
          _ ≤ (cs.a n / cs.m n) ^ (cs.lp n).k :=
              Real.rpow_le_rpow (by positivity) hrat.le (cs.lp n).hk_pos.le
      have hdiv_pow : (cs.a n / cs.m n) ^ (cs.lp n).k = (cs.wr n).L / cs.Q n := by
        rw [Real.div_rpow (cs.a_nn n) (cs.m_pos n).le, ha_pow]; rfl
      have hL_hi := (cs.wr n).hL_hi hd0
      change (cs.wr n).L < 2 * (cs.lp n).σ * |(cs.p n).d| at hL_hi
      have hσ_pos := (cs.lp n).hσ_pos
      have hQ_le : cs.Q n * (cs.ell0 / 2) ^ (9 / 4 : ℝ) ≤ 2 * (cs.lp n).σ * |(cs.p n).d| := by
        calc cs.Q n * (cs.ell0 / 2) ^ (9 / 4 : ℝ)
            ≤ cs.Q n * ((cs.wr n).L / cs.Q n) := by
              rw [← hdiv_pow]; exact mul_le_mul_of_nonneg_left hpow_ge hQ_pos.le
          _ = (cs.wr n).L := mul_div_cancel₀ _ hQ_pos.ne'
          _ ≤ 2 * (cs.lp n).σ * |(cs.p n).d| := hL_hi.le
      rw [div_le_div_iff₀ hσ_pos (by positivity)]
      calc cs.Q n * (cs.ell0 / 2) ^ (9 / 4 : ℝ) ≤ 2 * (cs.lp n).σ * |(cs.p n).d| := hQ_le
        _ = 2 * |(cs.p n).d| * (cs.lp n).σ := by ring
    have h0 : Tendsto (fun n => 2 * |(cs.p n).d| / (cs.ell0 / 2) ^ (9 / 4 : ℝ)) atTop (𝓝 0) := by
      have h1 := ((hd_t.abs.const_mul 2).div_const ((cs.ell0 / 2) ^ (9 / 4 : ℝ)))
      simpa using h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)
  have h1 : Tendsto (fun n => (cs.lp n).σ / cs.ωm n ^ 2) atTop (𝓝 1) := by
    have heq : (fun n => (cs.lp n).σ / cs.ωm n ^ 2) = fun n => 1 / (1 + cs.Q n / (cs.lp n).σ) := by
      ext n; rw [cs.ωm_sq n]; field_simp [(cs.lp n).hσ_pos.ne']
    rw [heq]
    convert (tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x := (1 : ℝ))).add hratio)
      (by norm_num) using 1
    norm_num
  exact tendsto_nhds_unique cs.hlam0 h1

lemma lambda_lt_one_imp (cs : Case1Seq) (hlt : cs.lam0 < 1) :
    cs.ell0 = 0 ∧ (cs.s = -1 ∧ cs.c₀ = 0) ∧
      Tendsto (fun n => (cs.lp n).b_s) atTop (𝓝 2) := by
  have hℓ0 : cs.ell0 = 0 := by
    rcases eq_or_lt_of_le cs.hell0_nn with h | h
    · exact h.symm
    · exact absurd (cs.ell_pos_imp_lambda_one h) hlt.ne
  have hdist : cs.s = -1 ∧ cs.c₀ = 0 := by
    by_contra hnot
    have hσ1 : ∀ n, (cs.lp n).σ = 1 := fun n =>
      wellLienard_sigma_fin (fun h => hnot ⟨h.1, h.2.1⟩)
    have hk_t := cs.p_comps_tendsto.1
    have hQ0 : Tendsto cs.Q atTop (𝓝 0) := by
      have hbd : ∀ᶠ n in atTop, 0 ≤ cs.Q n ∧ cs.Q n ≤ cs.m n := by
        filter_upwards [hk_t (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)),
          cs.hm0 (Iio_mem_nhds one_pos)] with n hk1 hm1
        exact ⟨Real.rpow_nonneg (cs.m_pos n).le _,
          Real.rpow_le_self_of_le_one (cs.m_pos n).le hm1.le hk1.le⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cs.hm0
        (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)
    have h1 : Tendsto (fun n => (cs.lp n).σ / cs.ωm n ^ 2) atTop (𝓝 1) := by
      have heq : (fun n => (cs.lp n).σ / cs.ωm n ^ 2) = fun n => 1 / (1 + cs.Q n) := by
        ext n; rw [cs.ωm_sq n, hσ1 n]
      rw [heq]
      convert (tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x := (1 : ℝ))).add hQ0)
        (by norm_num) using 1
      norm_num
    exact hlt.ne (tendsto_nhds_unique cs.hlam0 h1)
  refine ⟨hℓ0, hdist, ?_⟩
  have hb0 : cs.b₀ = -2 := cs.hc0_eq hdist.2
  have heq : (fun n => (cs.lp n).b_s) = fun n => -(cs.p n).b := by
    ext n; dsimp [Case1Seq.lp, LienardParams.b_s, wellLienard]; rw [hdist.1]; ring
  rw [heq]
  have hb_t := cs.p_comps_tendsto.2.2.1
  rw [hb0] at hb_t
  simpa using hb_t.neg

lemma Q_tendsto_zero (cs : Case1Seq) : Tendsto cs.Q atTop (𝓝 0) := by
  have hk_t := cs.p_comps_tendsto.1
  have hbd : ∀ᶠ n in atTop, 0 ≤ cs.Q n ∧ cs.Q n ≤ cs.m n := by
    filter_upwards [hk_t (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      cs.hm0 (Iio_mem_nhds one_pos)] with n hk1 hm1
    exact ⟨Real.rpow_nonneg (cs.m_pos n).le _,
      Real.rpow_le_self_of_le_one (cs.m_pos n).le hm1.le hk1.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cs.hm0
    (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)

lemma R_tendsto_one (cs : Case1Seq) : Tendsto (fun n => (cs.lp n).R) atTop (𝓝 1) := by
  have hcomp := cs.p_comps_tendsto
  have h1 := hcomp.2.1.sub (hcomp.2.2.2.2.2.2.mul hcomp.2.2.2.2.1)
  simpa [Case1Seq.lp, LienardParams.R, wellLienard] using h1

lemma ratio_pow_tendsto (cs : Case1Seq) :
    Tendsto (fun n => (cs.a n / cs.m n) ^ (2 * (cs.lp n).k)) atTop (𝓝 (cs.ell0 ^ 4)) := by
  have hcomp := cs.p_comps_tendsto
  rcases eq_or_lt_of_le cs.hell0_nn with hℓ0 | hℓpos
  · rw [← hℓ0, zero_pow (by norm_num)]
    have hbd : ∀ᶠ n in atTop, 0 ≤ (cs.a n / cs.m n) ^ (2 * (cs.lp n).k) ∧
        (cs.a n / cs.m n) ^ (2 * (cs.lp n).k) ≤ cs.a n / cs.m n := by
      filter_upwards [hcomp.1 (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hk1
      change (1 : ℝ) < (cs.lp n).k at hk1
      have hnn : 0 ≤ cs.a n / cs.m n := div_nonneg (cs.a_nn n) (cs.m_pos n).le
      have hle1 : cs.a n / cs.m n ≤ 1 := (div_le_one (cs.m_pos n)).2 (cs.hm_gt n).le
      exact ⟨Real.rpow_nonneg hnn _, Real.rpow_le_self_of_le_one hnn hle1 (by linarith)⟩
    have hℓ' : Tendsto (fun n => cs.a n / cs.m n) atTop (𝓝 0) := by
      rw [hℓ0]; exact cs.hell0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hℓ'
      (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)
  · have h2k : Tendsto (fun n => (2 : ℝ) * (cs.lp n).k) atTop (𝓝 (4 : ℝ)) := by
      change Tendsto (fun n => (2 : ℝ) * (cs.p n).k) atTop (𝓝 (4 : ℝ))
      simpa [show (2 : ℝ) * 2 = 4 by norm_num] using hcomp.1.const_mul (2 : ℝ)
    have h1 := Tendsto.rpow cs.hell0 h2k (Or.inl hℓpos.ne')
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    exact h1

private lemma D2_ratio_ell0 (cs : Case1Seq) (hℓ0 : cs.ell0 = 0) :
    Tendsto (fun n => (cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2)) atTop (𝓝 0) := by
  have h_bd : ∀ᶠ n in atTop,
      0 ≤ (cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2) ∧
      (cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2) ≤ 4 * (cs.a n / cs.m n) ^ (2 * (cs.lp n).k) := by
    refine Eventually.of_forall fun n => ?_
    have hQ_pos : 0 < cs.Q n := Real.rpow_pos_of_pos (cs.m_pos n) _
    refine ⟨div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)), ?_⟩
    by_cases hd0 : (cs.lp n).d = 0
    · have hD0 : (cs.lp n).D = 0 := by
        change (cs.lp n).s * (cs.lp n).δ ^ 3 * (cs.lp n).d = 0
        rw [hd0, mul_zero]
      rw [hD0, zero_pow two_ne_zero, zero_div]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg (cs.a_nn n) (cs.m_pos n).le) _)
    · have hL_pos : 0 < (cs.wr n).L :=
        lt_of_le_of_ne (cs.wr n).hL_nonneg (Ne.symm (mt (cs.wr n).hL_eq0_iff.2 hd0))
      have hD_L : |(cs.lp n).D| / (cs.wr n).L ≤ 2 * (cs.lp n).δ :=
        ((cs.lp n).smallAC_bounds (fun hd => ((cs.wr n).hL_lo hd).le) le_rfl hL_pos).1
      have hD2_L : (cs.lp n).D ^ 2 / (cs.wr n).L ^ 2 ≤ 4 * (cs.lp n).σ := by
        have hsq := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hL_pos.le) hD_L 2
        rw [div_pow, sq_abs] at hsq
        exact hsq.trans_eq (by dsimp [LienardParams.σ]; ring)
      have ha_pow : (cs.a n / cs.m n) ^ (2 * (cs.lp n).k) = (cs.wr n).L ^ 2 / cs.Q n ^ 2 := by
        have ha_p : cs.a n ^ (cs.lp n).k = (cs.wr n).L := by
          dsimp [Case1Seq.a]; rw [if_neg hd0, ← Real.rpow_mul (cs.wr n).hL_nonneg,
            one_div_mul_cancel (cs.lp n).hk_pos.ne', Real.rpow_one]
        rw [Real.div_rpow (cs.a_nn n) (cs.m_pos n).le, mul_comm (2 : ℝ) (cs.lp n).k,
          Real.rpow_mul (cs.a_nn n), Real.rpow_mul (cs.m_pos n).le, ha_p,
          Real.rpow_two, Real.rpow_two]
        rfl
      have hσ_le : (cs.lp n).σ ≤ cs.ωm n ^ 2 := by rw [cs.ωm_sq n]; linarith [hQ_pos]
      rw [ha_pow]
      calc (cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2)
          = ((cs.lp n).D ^ 2 / (cs.wr n).L ^ 2) / cs.ωm n ^ 2 * ((cs.wr n).L ^ 2 / cs.Q n ^ 2) := by
            field_simp [hL_pos.ne', (cs.ωm_pos n).ne', hQ_pos.ne']
        _ ≤ (4 * (cs.lp n).σ) / cs.ωm n ^ 2 * ((cs.wr n).L ^ 2 / cs.Q n ^ 2) := by gcongr
        _ ≤ 4 * ((cs.wr n).L ^ 2 / cs.Q n ^ 2) := by
            have : (4 * (cs.lp n).σ) / cs.ωm n ^ 2 ≤ 4 := by
              rw [div_le_iff₀ (sq_pos_of_pos (cs.ωm_pos n))]; linarith
            gcongr
  have h0 : Tendsto (fun n => 4 * (cs.a n / cs.m n) ^ (2 * (cs.lp n).k)) atTop (𝓝 0) := by
    have h1 := cs.ratio_pow_tendsto.const_mul 4
    rwa [hℓ0, zero_pow (by norm_num), mul_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (h_bd.mono fun _ h => h.1) (h_bd.mono fun _ h => h.2)

private lemma bp_tendsto_of_abs_tendsto_zero {α : Type*} {l : Filter α} {f : α → ℝ}
    (h : Tendsto (fun x => |f x|) l (𝓝 0)) : Tendsto f l (𝓝 0) :=
  Metric.tendsto_nhds.2 fun ε hε => by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.1 h ε hε

private lemma D2_ratio_ell_pos (cs : Case1Seq) (hℓpos : 0 < cs.ell0) :
    Tendsto (fun n => (cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2)) atTop (𝓝 (cs.lam0 * cs.ell0 ^ 4)) := by
  have hcomp := cs.p_comps_tendsto
  have hlam1 := cs.ell_pos_imp_lambda_one hℓpos
  have hd_ne : ∀ᶠ n in atTop, (cs.lp n).d ≠ 0 := by
    filter_upwards [cs.hell0 (Ioi_mem_nhds (half_lt_self hℓpos))] with n hn hd0
    have ha0 : cs.a n = 0 := by simp [Case1Seq.a, hd0]
    change cs.ell0 / 2 < cs.a n / cs.m n at hn
    rw [ha0, zero_div] at hn; linarith
  have hL_div_ω : Tendsto (fun n => (cs.wr n).L / cs.ωm n ^ 2) atTop (𝓝 0) := by
    have hbd : ∀ᶠ n in atTop, 0 ≤ (cs.wr n).L / cs.ωm n ^ 2 ∧
        (cs.wr n).L / cs.ωm n ^ 2 ≤ 2 * |(cs.p n).d| := by
      filter_upwards [hd_ne] with n hd0
      refine ⟨div_nonneg (cs.wr n).hL_nonneg (sq_nonneg _), ?_⟩
      have hQ_nn : 0 ≤ cs.Q n := Real.rpow_nonneg (cs.m_pos n).le _
      have hσ_le : (cs.lp n).σ ≤ cs.ωm n ^ 2 := by rw [cs.ωm_sq n]; linarith [hQ_nn]
      calc (cs.wr n).L / cs.ωm n ^ 2 ≤ (cs.wr n).L / (cs.lp n).σ :=
            div_le_div_of_nonneg_left (cs.wr n).hL_nonneg (cs.lp n).hσ_pos hσ_le
        _ ≤ 2 * |(cs.p n).d| := by
            rw [div_le_iff₀ (cs.lp n).hσ_pos]
            have hL_hi := ((cs.wr n).hL_hi hd0).le
            have hd_eq : |(cs.lp n).d| = |(cs.p n).d| := rfl
            calc (cs.wr n).L ≤ 2 * (cs.lp n).σ * |(cs.lp n).d| := hL_hi
              _ = 2 * |(cs.p n).d| * (cs.lp n).σ := by rw [hd_eq]; ring
    have h0 : Tendsto (fun n => 2 * |(cs.p n).d|) atTop (𝓝 0) := by
      simpa using hcomp.2.2.2.2.1.abs.const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)
  have hD2_L_lim : Tendsto (fun n => (cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * (cs.wr n).L ^ 2)) atTop (𝓝 1) := by
    have hUL_ev : ∀ᶠ n in atTop,
        (cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * (cs.wr n).L ^ 2) =
          ((cs.lp n).σ / cs.ωm n ^ 2) * (cs.lp n).R +
          (cs.lp n).b_s * ((cs.wr n).L / cs.ωm n ^ 2) +
          ((cs.lp n).c_s * (cs.wr n).L) * ((cs.wr n).L / cs.ωm n ^ 2) -
          (cs.lp n).A * (cs.lp n).D / (cs.ωm n ^ 2 * (cs.wr n).L) := by
      filter_upwards [hd_ne] with n hd0
      have hL_pos : 0 < (cs.wr n).L :=
        lt_of_le_of_ne (cs.wr n).hL_nonneg (Ne.symm (mt (cs.wr n).hL_eq0_iff.2 hd0))
      have hU0 : (cs.lp n).σ * (cs.lp n).R + (cs.lp n).b_s * (cs.wr n).L +
          (cs.lp n).c_s * (cs.wr n).L ^ 2 - (cs.lp n).A * (cs.lp n).D / (cs.wr n).L -
          (cs.lp n).D ^ 2 / (cs.wr n).L ^ 2 = 0 := (cs.wr n).hUL hd0
      have hD2_eq : (cs.lp n).D ^ 2 / (cs.wr n).L ^ 2 =
          (cs.lp n).σ * (cs.lp n).R + (cs.lp n).b_s * (cs.wr n).L +
          (cs.lp n).c_s * (cs.wr n).L ^ 2 - (cs.lp n).A * (cs.lp n).D / (cs.wr n).L := by linarith
      calc (cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * (cs.wr n).L ^ 2)
          = ((cs.lp n).D ^ 2 / (cs.wr n).L ^ 2) / cs.ωm n ^ 2 := by ring
        _ = _ := by rw [hD2_eq]; field_simp [(cs.ωm_pos n).ne', hL_pos.ne']
    have hbs_bd : ∀ᶠ n in atTop, |(cs.lp n).b_s| ≤ |cs.b₀| + 1 := by
      filter_upwards [hcomp.2.2.1 (Metric.ball_mem_nhds cs.b₀ one_pos)] with n hn
      have hs1 : |(cs.lp n).s| = 1 := by rcases (cs.lp n).hs with h | h <;> simp [h]
      rw [LienardParams.b_s, abs_mul, hs1, one_mul]
      change |(cs.p n).b - cs.b₀| < 1 at hn
      change |(cs.p n).b| ≤ |cs.b₀| + 1
      linarith [abs_sub_abs_le_abs_sub (cs.p n).b cs.b₀]
    have hb_term0 : Tendsto (fun n => (cs.lp n).b_s * ((cs.wr n).L / cs.ωm n ^ 2)) atTop (𝓝 0) := by
      have hbd : ∀ᶠ n in atTop, |(cs.lp n).b_s * ((cs.wr n).L / cs.ωm n ^ 2)| ≤
          (|cs.b₀| + 1) * ((cs.wr n).L / cs.ωm n ^ 2) := by
        filter_upwards [hbs_bd] with n hb
        rw [abs_mul, abs_of_nonneg (div_nonneg (cs.wr n).hL_nonneg (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right hb (div_nonneg (cs.wr n).hL_nonneg (sq_nonneg _))
      have h0 := hL_div_ω.const_mul (|cs.b₀| + 1); rw [mul_zero] at h0
      exact bp_tendsto_of_abs_tendsto_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds h0 (Eventually.of_forall fun _ => abs_nonneg _) hbd)
    have hc_term0 : Tendsto (fun n => ((cs.lp n).c_s * (cs.wr n).L) * ((cs.wr n).L / cs.ωm n ^ 2)) atTop (𝓝 0) := by
      have hbd : ∀ᶠ n in atTop, |((cs.lp n).c_s * (cs.wr n).L) * ((cs.wr n).L / cs.ωm n ^ 2)| ≤
          ((|cs.c₀| + 1) * 1 + 1) * ((cs.wr n).L / cs.ωm n ^ 2) := by
        filter_upwards [hd_ne, hcomp.2.2.2.1 (Metric.ball_mem_nhds cs.c₀ one_pos),
          hcomp.2.2.2.2.1 (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))] with n hd0 hc hd
        have hc_bd : |(cs.p n).c| ≤ |cs.c₀| + 1 := by
          change |(cs.p n).c - cs.c₀| < 1 at hc; linarith [abs_sub_abs_le_abs_sub (cs.p n).c cs.c₀]
        have hd_bd : |(cs.p n).d| < 1 / 4 := by
          change |(cs.p n).d - 0| < 1 / 4 at hd; rwa [sub_zero] at hd
        have hL_hi := (cs.wr n).hL_hi hd0
        have hcs_L : |(cs.lp n).c_s * (cs.wr n).L| ≤ (|cs.c₀| + 1) * 1 + 1 := by
          have h1 : (cs.lp n).c_s = (cs.p n).c / (cs.lp n).σ := rfl
          rw [h1, abs_mul, abs_div, abs_of_pos (cs.lp n).hσ_pos, abs_of_nonneg (cs.wr n).hL_nonneg,
            div_mul_eq_mul_div, div_le_iff₀ (cs.lp n).hσ_pos]
          calc |(cs.p n).c| * (cs.wr n).L ≤ (|cs.c₀| + 1) * (2 * (cs.lp n).σ * |(cs.lp n).d|) :=
                mul_le_mul hc_bd hL_hi.le (cs.wr n).hL_nonneg (by positivity)
            _ ≤ (|cs.c₀| + 1) * (2 * (cs.lp n).σ * (1 / 4)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul_of_nonneg_left hd_bd.le (mul_nonneg two_pos.le (cs.lp n).hσ_pos.le)
            _ ≤ ((|cs.c₀| + 1) * 1 + 1) * (cs.lp n).σ := by nlinarith [(cs.lp n).hσ_pos, abs_nonneg cs.c₀]
        rw [abs_mul, abs_of_nonneg (div_nonneg (cs.wr n).hL_nonneg (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right hcs_L (div_nonneg (cs.wr n).hL_nonneg (sq_nonneg _))
      have h0 := hL_div_ω.const_mul ((|cs.c₀| + 1) * 1 + 1); rw [mul_zero] at h0
      exact bp_tendsto_of_abs_tendsto_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds h0 (Eventually.of_forall fun _ => abs_nonneg _) hbd)
    have hAD0 : Tendsto (fun n => (cs.lp n).A * (cs.lp n).D / (cs.ωm n ^ 2 * (cs.wr n).L)) atTop (𝓝 0) := by
      have hbd : ∀ᶠ n in atTop, |(cs.lp n).A * (cs.lp n).D / (cs.ωm n ^ 2 * (cs.wr n).L)| ≤
          2 * |(cs.p n).α| := by
        filter_upwards [hd_ne] with n hd0
        have hL_pos : 0 < (cs.wr n).L :=
          lt_of_le_of_ne (cs.wr n).hL_nonneg (Ne.symm (mt (cs.wr n).hL_eq0_iff.2 hd0))
        have hD_L := ((cs.lp n).smallAC_bounds (fun hd => ((cs.wr n).hL_lo hd).le) le_rfl hL_pos).1
        have hA : |(cs.lp n).A| = (cs.lp n).δ * |(cs.p n).α| := by
          change |(cs.lp n).δ * (cs.lp n).α| = (cs.lp n).δ * |(cs.p n).α|
          rw [abs_mul, abs_of_pos (cs.lp n).hδ_pos]; rfl
        have hQ_nn : 0 ≤ cs.Q n := Real.rpow_nonneg (cs.m_pos n).le _
        have hσ_le : (cs.lp n).σ ≤ cs.ωm n ^ 2 := by rw [cs.ωm_sq n]; linarith [hQ_nn]
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos (cs.ωm_pos n)), abs_of_pos hL_pos]
        calc |(cs.lp n).A| * |(cs.lp n).D| / (cs.ωm n ^ 2 * (cs.wr n).L)
            = (|(cs.lp n).A| * (|(cs.lp n).D| / (cs.wr n).L)) / cs.ωm n ^ 2 := by ring
          _ ≤ ((cs.lp n).δ * |(cs.p n).α| * (2 * (cs.lp n).δ)) / (cs.lp n).σ := by
              refine div_le_div₀ (mul_nonneg (mul_nonneg (cs.lp n).hδ_pos.le (abs_nonneg _))
                (mul_nonneg two_pos.le (cs.lp n).hδ_pos.le)) ?_ (cs.lp n).hσ_pos hσ_le
              rw [hA]; exact mul_le_mul_of_nonneg_left hD_L (mul_nonneg (cs.lp n).hδ_pos.le (abs_nonneg _))
          _ = 2 * |(cs.p n).α| := by
              have hsq : (cs.lp n).δ ^ 2 = (cs.lp n).σ := rfl
              field_simp [(cs.lp n).hσ_pos.ne']; rw [hsq]; ring
      have h0 : Tendsto (fun n => 2 * |(cs.p n).α|) atTop (𝓝 0) := by
        simpa using hcomp.2.2.2.2.2.1.abs.const_mul 2
      exact bp_tendsto_of_abs_tendsto_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds h0 (Eventually.of_forall fun _ => abs_nonneg _) hbd)
    have htot := (((cs.hlam0.mul cs.R_tendsto_one).add hb_term0).add hc_term0).sub hAD0
    rw [hlam1, one_mul, add_zero, add_zero, sub_zero] at htot
    exact htot.congr' (hUL_ev.mono fun _ h => h.symm)
  have hprod_ev : ∀ᶠ n in atTop,
      (cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2) =
        ((cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * (cs.wr n).L ^ 2)) * (cs.a n / cs.m n) ^ (2 * (cs.lp n).k) := by
    filter_upwards [hd_ne] with n hd0
    have hL_pos : 0 < (cs.wr n).L :=
      lt_of_le_of_ne (cs.wr n).hL_nonneg (Ne.symm (mt (cs.wr n).hL_eq0_iff.2 hd0))
    have hQ_pos : 0 < cs.Q n := Real.rpow_pos_of_pos (cs.m_pos n) _
    have ha_p : cs.a n ^ (cs.lp n).k = (cs.wr n).L := by
      dsimp [Case1Seq.a]; rw [if_neg hd0, ← Real.rpow_mul (cs.wr n).hL_nonneg,
        one_div_mul_cancel (cs.lp n).hk_pos.ne', Real.rpow_one]
    have ha_pow : (cs.a n / cs.m n) ^ (2 * (cs.lp n).k) = (cs.wr n).L ^ 2 / cs.Q n ^ 2 := by
      rw [Real.div_rpow (cs.a_nn n) (cs.m_pos n).le, mul_comm (2 : ℝ) (cs.lp n).k,
        Real.rpow_mul (cs.a_nn n), Real.rpow_mul (cs.m_pos n).le, ha_p,
        Real.rpow_two, Real.rpow_two]
      rfl
    rw [ha_pow]; field_simp [hL_pos.ne', hQ_pos.ne', (cs.ωm_pos n).ne']
  have hlim := hD2_L_lim.mul cs.ratio_pow_tendsto
  rw [one_mul] at hlim
  rw [hlam1, one_mul]
  exact hlim.congr' (hprod_ev.mono fun _ h => h.symm)

lemma D2_ratio_tendsto (cs : Case1Seq) :
    Tendsto (fun n => (cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2)) atTop (𝓝 (cs.lam0 * cs.ell0 ^ 4)) := by
  rcases eq_or_lt_of_le cs.hell0_nn with hℓ0 | hℓpos
  · have h := cs.D2_ratio_ell0 hℓ0.symm
    rwa [← hℓ0, zero_pow (by norm_num), mul_zero]
  · exact cs.D2_ratio_ell_pos hℓpos

lemma coeff_limits (cs : Case1Seq) :
    Tendsto (fun n => (cs.lp n).σ * (cs.lp n).R / cs.ωm n ^ 2) atTop (𝓝 cs.lam0) ∧
    Tendsto (fun n => (cs.lp n).b_s * cs.Q n / cs.ωm n ^ 2) atTop (𝓝 (2 * (1 - cs.lam0))) ∧
    Tendsto (fun n => (cs.lp n).c_s * cs.Q n ^ 2 / cs.ωm n ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => (cs.lp n).A * (cs.lp n).D / (cs.ωm n ^ 2 * cs.Q n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2)) atTop (𝓝 (cs.lam0 * cs.ell0 ^ 4)) := by
  have hcomp := cs.p_comps_tendsto
  have hσR : Tendsto (fun n => (cs.lp n).σ * (cs.lp n).R / cs.ωm n ^ 2) atTop (𝓝 cs.lam0) := by
    have heq : (fun n => (cs.lp n).σ * (cs.lp n).R / cs.ωm n ^ 2) =
        fun n => ((cs.lp n).σ / cs.ωm n ^ 2) * (cs.lp n).R := by ext n; ring
    have hlam' : Tendsto (fun n => (cs.lp n).σ / cs.ωm n ^ 2) atTop (𝓝 cs.lam0) := cs.hlam0
    rw [heq]; simpa using hlam'.mul cs.R_tendsto_one
  have hQ_div : Tendsto (fun n => cs.Q n / cs.ωm n ^ 2) atTop (𝓝 (1 - cs.lam0)) := by
    have heq : (fun n => cs.Q n / cs.ωm n ^ 2) = fun n => 1 - (cs.lp n).σ / cs.ωm n ^ 2 := by
      ext n
      have hden : (cs.lp n).σ + cs.Q n ≠ 0 := by
        rw [← cs.ωm_sq n]; exact pow_ne_zero 2 (cs.ωm_pos n).ne'
      rw [cs.ωm_sq n]; field_simp [hden]; ring
    rw [heq]; exact tendsto_const_nhds.sub cs.hlam0
  have hbsQ : Tendsto (fun n => (cs.lp n).b_s * cs.Q n / cs.ωm n ^ 2) atTop (𝓝 (2 * (1 - cs.lam0))) := by
    have heq : (fun n => (cs.lp n).b_s * cs.Q n / cs.ωm n ^ 2) =
        fun n => (cs.lp n).b_s * (cs.Q n / cs.ωm n ^ 2) := by ext n; ring
    rw [heq]
    rcases eq_or_lt_of_le cs.hlam0_le with hlam1 | hlam_lt
    · rw [hlam1, sub_self, mul_zero]
      have hbs_bd : ∀ᶠ n in atTop, |(cs.lp n).b_s| ≤ |cs.b₀| + 1 := by
        filter_upwards [hcomp.2.2.1 (Metric.ball_mem_nhds cs.b₀ one_pos)] with n hn
        have hs1 : |(cs.lp n).s| = 1 := by rcases (cs.lp n).hs with h | h <;> simp [h]
        rw [LienardParams.b_s, abs_mul, hs1, one_mul]
        change |(cs.p n).b - cs.b₀| < 1 at hn
        change |(cs.p n).b| ≤ |cs.b₀| + 1
        linarith [abs_sub_abs_le_abs_sub (cs.p n).b cs.b₀]
      have hbd : ∀ᶠ n in atTop, |(cs.lp n).b_s * (cs.Q n / cs.ωm n ^ 2)| ≤
          (|cs.b₀| + 1) * (cs.Q n / cs.ωm n ^ 2) := by
        filter_upwards [hbs_bd] with n hb
        have hQ_nn : 0 ≤ cs.Q n := Real.rpow_nonneg (cs.m_pos n).le _
        rw [abs_mul, abs_of_nonneg (div_nonneg hQ_nn (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right hb (div_nonneg hQ_nn (sq_nonneg _))
      have hQ0' : Tendsto (fun n => (|cs.b₀| + 1) * (cs.Q n / cs.ωm n ^ 2)) atTop (𝓝 0) := by
        rw [hlam1, sub_self] at hQ_div; simpa using hQ_div.const_mul (|cs.b₀| + 1)
      exact bp_tendsto_of_abs_tendsto_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hQ0' (Eventually.of_forall fun _ => abs_nonneg _) hbd)
    · exact (cs.lambda_lt_one_imp hlam_lt).2.2.mul hQ_div
  have hcsQ2 : Tendsto (fun n => (cs.lp n).c_s * cs.Q n ^ 2 / cs.ωm n ^ 2) atTop (𝓝 0) := by
    have hbd : ∀ᶠ n in atTop, |(cs.lp n).c_s * cs.Q n ^ 2 / cs.ωm n ^ 2| ≤
        (|cs.c₀| + 1) * cs.Q n := by
      filter_upwards [hcomp.2.2.2.1 (Metric.ball_mem_nhds cs.c₀ one_pos)] with n hc
      have hc_bd : |(cs.p n).c| ≤ |cs.c₀| + 1 := by
        change |(cs.p n).c - cs.c₀| < 1 at hc; linarith [abs_sub_abs_le_abs_sub (cs.p n).c cs.c₀]
      have hQ_nn : 0 ≤ cs.Q n := Real.rpow_nonneg (cs.m_pos n).le _
      have hσ_le : (cs.lp n).σ ≤ cs.ωm n ^ 2 := by rw [cs.ωm_sq n]; linarith
      have hQ_le : cs.Q n ≤ cs.ωm n ^ 2 := by rw [cs.ωm_sq n]; linarith [(cs.lp n).hσ_pos]
      by_cases hdt : cs.s = -1 ∧ cs.c₀ = 0 ∧ (cs.p n).c < 0
      · have hσ_eq : (cs.lp n).σ = -(cs.p n).c := wellLienard_sigma_dist hdt
        have hcs_eq : (cs.lp n).c_s = -1 := by
          change (cs.lp n).c / (cs.lp n).σ = -1
          rw [hσ_eq]; field_simp [hdt.2.2.ne]; rfl
        rw [hcs_eq, neg_one_mul, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (sq_pos_of_pos (cs.ωm_pos n))]
        calc cs.Q n ^ 2 / cs.ωm n ^ 2 = cs.Q n * (cs.Q n / cs.ωm n ^ 2) := by ring
          _ ≤ cs.Q n * 1 := mul_le_mul_of_nonneg_left ((div_le_one (sq_pos_of_pos (cs.ωm_pos n))).2 hQ_le) hQ_nn
          _ ≤ (|cs.c₀| + 1) * cs.Q n := by nlinarith [abs_nonneg cs.c₀]
      · have hσ_eq : (cs.lp n).σ = 1 := wellLienard_sigma_fin hdt
        have hcs_eq : (cs.lp n).c_s = (cs.p n).c := by
          change (cs.lp n).c / (cs.lp n).σ = (cs.p n).c
          rw [hσ_eq, div_one]; rfl
        rw [hcs_eq, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (cs.Q n)), abs_of_pos (sq_pos_of_pos (cs.ωm_pos n))]
        calc |(cs.p n).c| * cs.Q n ^ 2 / cs.ωm n ^ 2
            = |(cs.p n).c| * cs.Q n * (cs.Q n / cs.ωm n ^ 2) := by ring
          _ ≤ (|cs.c₀| + 1) * cs.Q n * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc_bd hQ_nn)
                ((div_le_one (sq_pos_of_pos (cs.ωm_pos n))).2 hQ_le) (div_nonneg hQ_nn (sq_nonneg _))
                (mul_nonneg (by positivity) hQ_nn)
          _ = (|cs.c₀| + 1) * cs.Q n := mul_one _
    have h0 := cs.Q_tendsto_zero.const_mul (|cs.c₀| + 1); rw [mul_zero] at h0
    exact bp_tendsto_of_abs_tendsto_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h0 (Eventually.of_forall fun _ => abs_nonneg _) hbd)
  have hAD_Q : Tendsto (fun n => (cs.lp n).A * (cs.lp n).D / (cs.ωm n ^ 2 * cs.Q n)) atTop (𝓝 0) := by
    have hbd : ∀ᶠ n in atTop, |(cs.lp n).A * (cs.lp n).D / (cs.ωm n ^ 2 * cs.Q n)| ≤
        2 * |(cs.p n).α| := by
      refine Eventually.of_forall fun n => ?_
      have hQ_pos : 0 < cs.Q n := Real.rpow_pos_of_pos (cs.m_pos n) _
      have hL_le_Q : (cs.wr n).L ≤ cs.Q n := by
        by_cases hd0 : (cs.lp n).d = 0
        · rw [(cs.wr n).hL_eq0_iff.1 hd0]; exact hQ_pos.le
        · have ha_p : cs.a n ^ (cs.lp n).k = (cs.wr n).L := by
            dsimp [Case1Seq.a]; rw [if_neg hd0, ← Real.rpow_mul (cs.wr n).hL_nonneg,
              one_div_mul_cancel (cs.lp n).hk_pos.ne', Real.rpow_one]
          rw [← ha_p]; exact Real.rpow_le_rpow (cs.a_nn n) (cs.hm_gt n).le (cs.lp n).hk_pos.le
      have hD_Q := ((cs.lp n).smallAC_bounds (fun hd => ((cs.wr n).hL_lo hd).le) hL_le_Q hQ_pos).1
      have hA : |(cs.lp n).A| = (cs.lp n).δ * |(cs.p n).α| := by
        change |(cs.lp n).δ * (cs.lp n).α| = (cs.lp n).δ * |(cs.p n).α|
        rw [abs_mul, abs_of_pos (cs.lp n).hδ_pos]; rfl
      have hσ_le : (cs.lp n).σ ≤ cs.ωm n ^ 2 := by rw [cs.ωm_sq n]; linarith
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos (cs.ωm_pos n)), abs_of_pos hQ_pos]
      calc |(cs.lp n).A| * |(cs.lp n).D| / (cs.ωm n ^ 2 * cs.Q n)
          = (|(cs.lp n).A| * (|(cs.lp n).D| / cs.Q n)) / cs.ωm n ^ 2 := by ring
        _ ≤ ((cs.lp n).δ * |(cs.p n).α| * (2 * (cs.lp n).δ)) / (cs.lp n).σ := by
            refine div_le_div₀ (mul_nonneg (mul_nonneg (cs.lp n).hδ_pos.le (abs_nonneg _))
              (mul_nonneg two_pos.le (cs.lp n).hδ_pos.le)) ?_ (cs.lp n).hσ_pos hσ_le
            rw [hA]; exact mul_le_mul_of_nonneg_left hD_Q (mul_nonneg (cs.lp n).hδ_pos.le (abs_nonneg _))
        _ = 2 * |(cs.p n).α| := by
            have hsq : (cs.lp n).δ ^ 2 = (cs.lp n).σ := rfl
            field_simp [(cs.lp n).hσ_pos.ne']; rw [hsq]; ring
    have h0 : Tendsto (fun n => 2 * |(cs.p n).α|) atTop (𝓝 0) := by
      simpa using hcomp.2.2.2.2.2.1.abs.const_mul 2
    exact bp_tendsto_of_abs_tendsto_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h0 (Eventually.of_forall fun _ => abs_nonneg _) hbd)
  exact ⟨hσR, hbsQ, hcsQ2, hAD_Q, cs.D2_ratio_tendsto⟩

end Case1Seq

noncomputable def f0_case1 (lam0 ell0 r : ℝ) : ℝ :=
  lam0 * (r - ell0 ^ 4 / r ^ 3) + 2 * (1 - lam0) * r ^ 3

noncomputable def f1_case1 (lam0 ell0 r : ℝ) : ℝ :=
  4 * lam0 * ell0 ^ 4 / r ^ 3 + 4 * (1 - lam0) * r ^ 3

noncomputable def W_case1 (lam0 ell0 r : ℝ) : ℝ :=
  Real.sqrt (lam0 * (r ^ 2 - 1) * (1 - ell0 ^ 4 / r ^ 2) + (1 - lam0) * (r ^ 4 - 1))

noncomputable def Y_case1 (lam0 ell0 r : ℝ) : ℝ :=
  2 * lam0 * ell0 ^ 4 * (1 - 1 / r ^ 2) + (1 - lam0) * (r ^ 4 - 1)

noncomputable def ell_case1 (lam0 ell0 r : ℝ) : ℝ :=
  Y_case1 lam0 ell0 r / W_case1 lam0 ell0 r ^ 2

lemma W_case1_sq_pos {lam0 ell0 r : ℝ} (hlam0 : 0 ≤ lam0) (hlam1 : lam0 ≤ 1)
    (hell0 : 0 ≤ ell0) (hell1 : ell0 < 1) (hr1 : 1 < r) :
    0 < lam0 * (r ^ 2 - 1) * (1 - ell0 ^ 4 / r ^ 2) + (1 - lam0) * (r ^ 4 - 1) := by
  have hr2 : 1 < r ^ 2 := by nlinarith
  have hr4 : 1 < r ^ 4 := by nlinarith
  have h1 : 0 < r ^ 2 - 1 := sub_pos.2 hr2
  have hell4 : ell0 ^ 4 < 1 := pow_lt_one₀ hell0 hell1 (by norm_num)
  have h2 : 0 < 1 - ell0 ^ 4 / r ^ 2 := by
    rw [sub_pos, div_lt_one (zero_lt_one.trans hr2)]; linarith
  have hterm1 : 0 ≤ lam0 * (r ^ 2 - 1) * (1 - ell0 ^ 4 / r ^ 2) :=
    mul_nonneg (mul_nonneg hlam0 h1.le) h2.le
  have hterm2 : 0 ≤ (1 - lam0) * (r ^ 4 - 1) :=
    mul_nonneg (sub_nonneg.2 hlam1) (sub_pos.2 hr4).le
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · simp only [zero_mul, zero_add, sub_zero, one_mul]; exact sub_pos.2 hr4
  · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hlam_pos h1) h2) hterm2

lemma W_case1_pos {lam0 ell0 r : ℝ} (hlam0 : 0 ≤ lam0) (hlam1 : lam0 ≤ 1)
    (hell0 : 0 ≤ ell0) (hell1 : ell0 < 1) (hr1 : 1 < r) :
    0 < W_case1 lam0 ell0 r :=
  Real.sqrt_pos.2 (W_case1_sq_pos hlam0 hlam1 hell0 hell1 hr1)

lemma W_case1_sq_eq {lam0 ell0 r : ℝ} (hlam0 : 0 ≤ lam0) (hlam1 : lam0 ≤ 1)
    (hell0 : 0 ≤ ell0) (hell1 : ell0 < 1) (hr1 : 1 ≤ r) :
    W_case1 lam0 ell0 r ^ 2 =
      lam0 * (r ^ 2 - 1) * (1 - ell0 ^ 4 / r ^ 2) + (1 - lam0) * (r ^ 4 - 1) := by
  rcases eq_or_lt_of_le hr1 with rfl | hr
  · simp [W_case1]
  · exact Real.sq_sqrt (W_case1_sq_pos hlam0 hlam1 hell0 hell1 hr).le

lemma f0_case1_integral {lam0 ell0 r : ℝ} (hlam0 : 0 ≤ lam0) (hlam1 : lam0 ≤ 1)
    (hell0 : 0 ≤ ell0) (hell1 : ell0 < 1) (hr1 : 1 ≤ r) :
    ∫ u in (1 : ℝ)..r, f0_case1 lam0 ell0 u = W_case1 lam0 ell0 r ^ 2 / 2 := by
  let Φ : ℝ → ℝ := fun u =>
    (lam0 * (u ^ 2 - 1) * (1 - ell0 ^ 4 / u ^ 2) + (1 - lam0) * (u ^ 4 - 1)) / 2
  have hΦ1 : Φ 1 = 0 := by simp [Φ]
  have hΦ_der : ∀ u ∈ Set.uIcc (1 : ℝ) r, HasDerivAt Φ (f0_case1 lam0 ell0 u) u := by
    intro u hu
    rw [Set.uIcc_of_le hr1] at hu
    have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have h_eq : Φ =ᶠ[𝓝 u] fun x =>
        (lam0 * (x ^ 2 - 1 - ell0 ^ 4 + ell0 ^ 4 * (x ^ 2)⁻¹) + (1 - lam0) * (x ^ 4 - 1)) / 2 := by
      filter_upwards [Ioi_mem_nhds hu_pos] with x hx
      have hx_ne : x ≠ 0 := (Set.mem_Ioi.1 hx).ne'
      dsimp only [Φ]; field_simp [hx_ne]; ring
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have hinv := hsq.inv (pow_ne_zero 2 hu_ne)
    have h4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * u ^ 3) u := by simpa using hasDerivAt_pow 4 u
    have hd := ((((hsq.sub_const 1).sub_const (ell0 ^ 4)).add (hinv.const_mul (ell0 ^ 4))).const_mul lam0).add
      ((h4.sub_const 1).const_mul (1 - lam0)) |>.div_const 2
    refine (hd.congr_of_eventuallyEq h_eq).congr_deriv ?_
    dsimp [f0_case1]; field_simp [hu_ne]; ring
  have hint : IntervalIntegrable (f0_case1 lam0 ell0) volume 1 r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hr1]
    have h1 : ContinuousOn (fun u : ℝ => lam0 * (u - ell0 ^ 4 / u ^ 3) + 2 * (1 - lam0) * u ^ 3) (Set.Icc 1 r) := by
      refine (continuousOn_const.mul (continuousOn_id.sub (continuousOn_const.div (continuousOn_id.pow 3)
        fun u (hu : u ∈ Set.Icc (1 : ℝ) r) => pow_ne_zero 3 (zero_lt_one.trans_le hu.1).ne'))).add
        (continuousOn_const.mul (continuousOn_id.pow 3))
    exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_der hint, hΦ1, sub_zero,
    W_case1_sq_eq hlam0 hlam1 hell0 hell1 hr1]

lemma f1_case1_integral {lam0 ell0 r : ℝ} (hr1 : 1 ≤ r) :
    ∫ u in (1 : ℝ)..r, f1_case1 lam0 ell0 u = Y_case1 lam0 ell0 r := by
  have h1 : Y_case1 lam0 ell0 1 = 0 := by simp [Y_case1]
  have h_der : ∀ u ∈ Set.uIcc (1 : ℝ) r, HasDerivAt (Y_case1 lam0 ell0) (f1_case1 lam0 ell0 u) u := by
    intro u hu
    rw [Set.uIcc_of_le hr1] at hu
    have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have hinv := hsq.inv (pow_ne_zero 2 hu_ne)
    have h4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * u ^ 3) u := by simpa using hasDerivAt_pow 4 u
    have hd := (((hasDerivAt_const u (1 : ℝ)).sub hinv).const_mul (2 * lam0 * ell0 ^ 4)).add
      ((h4.sub_const 1).const_mul (1 - lam0))
    have heq : Y_case1 lam0 ell0 = fun x => 2 * lam0 * ell0 ^ 4 * (1 - (x ^ 2)⁻¹) + (1 - lam0) * (x ^ 4 - 1) := by
      ext x; simp [Y_case1, div_eq_mul_inv]
    rw [heq]
    refine hd.congr_deriv ?_
    dsimp [f1_case1]; field_simp [hu_ne]; ring
  have hint : IntervalIntegrable (f1_case1 lam0 ell0) volume 1 r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hr1]
    exact (continuousOn_const.div (continuousOn_id.pow 3)
      fun u (hu : u ∈ Set.Icc (1 : ℝ) r) => pow_ne_zero 3 (zero_lt_one.trans_le hu.1).ne').add
      (continuousOn_const.mul (continuousOn_id.pow 3))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_der hint, h1, sub_zero]

lemma ell_case1_props {lam0 ell0 r : ℝ} (hlam0 : 0 ≤ lam0) (hlam1 : lam0 ≤ 1)
    (hell0 : 0 ≤ ell0) (hell1 : ell0 < 1) (hr1 : 1 < r) :
    0 ≤ ell_case1 lam0 ell0 r ∧
    (lam0 < 1 → ell0 = 0 → ell_case1 lam0 ell0 r ≤ 1) ∧
    (lam0 = 1 → W_case1 lam0 ell0 r ≤ r) := by
  have hr2 : 1 ≤ r ^ 2 := by nlinarith [hr1]
  have hr4 : 1 ≤ r ^ 4 := by nlinarith [hr1]
  have h1r2 : 0 ≤ 1 - 1 / r ^ 2 := sub_nonneg.2 ((div_le_one (zero_lt_one.trans_le hr2)).2 hr2)
  have hY_nn : 0 ≤ Y_case1 lam0 ell0 r := by
    dsimp [Y_case1]
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hlam0) (pow_nonneg hell0 4)) h1r2)
      (mul_nonneg (sub_nonneg.2 hlam1) (sub_nonneg.2 hr4))
  have hW_pos := W_case1_pos hlam0 hlam1 hell0 hell1 hr1
  refine ⟨div_nonneg hY_nn (sq_nonneg _), ?_, ?_⟩
  · intro _ hℓ0
    dsimp [ell_case1]
    rw [div_le_one (sq_pos_of_pos hW_pos), W_case1_sq_eq hlam0 hlam1 hell0 hell1 hr1.le]
    dsimp [Y_case1]
    rw [hℓ0, zero_pow (by norm_num), mul_zero, zero_mul, zero_add, zero_div, sub_zero, mul_one]
    linarith [mul_nonneg hlam0 (sub_nonneg.2 hr2)]
  · intro hl1
    rw [hl1]
    dsimp [W_case1]
    rw [sub_self, zero_mul, add_zero, one_mul]
    have hle : (r ^ 2 - 1) * (1 - ell0 ^ 4 / r ^ 2) ≤ r ^ 2 := by
      have h1 : 1 - ell0 ^ 4 / r ^ 2 ≤ 1 := sub_le_self _ (div_nonneg (pow_nonneg hell0 4) (sq_nonneg _))
      nlinarith [sub_nonneg.2 hr2]
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (zero_le_one.trans hr1.le))

lemma W_case1_continuousOn {lam0 ell0 N : ℝ} (hN : 1 ≤ N) :
    ContinuousOn (W_case1 lam0 ell0) (Set.Icc 1 N) := by
  have h1 : ContinuousOn (fun x : ℝ => lam0 * (x ^ 2 - 1) * (1 - ell0 ^ 4 / x ^ 2) + (1 - lam0) * (x ^ 4 - 1))
      (Set.Icc 1 N) :=
    ((continuousOn_const.mul ((continuousOn_id.pow 2).sub continuousOn_const)).mul
      (continuousOn_const.sub (continuousOn_const.div (continuousOn_id.pow 2)
        fun u (hu : u ∈ Set.Icc (1 : ℝ) N) => pow_ne_zero 2 (zero_lt_one.trans_le hu.1).ne'))).add
      (continuousOn_const.mul ((continuousOn_id.pow 4).sub continuousOn_const))
  exact h1.sqrt

lemma inv_W_case1_integrable_and_lower {lam0 ell0 N : ℝ} (hlam0 : 0 ≤ lam0) (hlam1 : lam0 ≤ 1)
    (hell0 : 0 ≤ ell0) (hell1 : ell0 < 1) (hN : 1 < N) :
    IntervalIntegrable (fun r => 1 / W_case1 lam0 ell0 r) volume 1 N ∧
    (lam0 = 1 → Real.log N ≤ ∫ r in (1 : ℝ)..N, 1 / W_case1 lam0 ell0 r) := by
  have hc_val : 0 < lam0 * (1 - ell0 ^ 4) + 2 * (1 - lam0) := by
    have hell4 : ell0 ^ 4 < 1 := pow_lt_one₀ hell0 hell1 (by norm_num)
    rcases eq_or_lt_of_le hlam0 with rfl | hp
    · norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos hp (sub_pos.2 hell4)) (by linarith)
  have hW_lo : ∀ r ∈ Set.Ioc (1 : ℝ) N,
      Real.sqrt (lam0 * (1 - ell0 ^ 4) + 2 * (1 - lam0)) * Real.sqrt (r - 1) ≤ W_case1 lam0 ell0 r := by
    intro r hr
    have hr1 : 1 < r := hr.1
    have hr2 : 1 < r ^ 2 := by nlinarith
    have hr_sum : 2 ≤ r + 1 := by linarith
    have hell4 : ell0 ^ 4 < 1 := pow_lt_one₀ hell0 hell1 (by norm_num)
    have h1 : (r - 1) * (1 - ell0 ^ 4) ≤ (r ^ 2 - 1) * (1 - ell0 ^ 4 / r ^ 2) := by
      have hell4_nn : 0 ≤ ell0 ^ 4 := pow_nonneg hell0 4
      have hsub : 1 - ell0 ^ 4 ≤ 1 - ell0 ^ 4 / r ^ 2 := by
        linarith [div_le_self hell4_nn hr2.le]
      have hsq : r - 1 ≤ r ^ 2 - 1 := by nlinarith
      exact mul_le_mul hsq hsub (by linarith) (by linarith)
    have h2 : 2 * (r - 1) ≤ r ^ 4 - 1 := by
      have : r ^ 4 - 1 = (r - 1) * (r ^ 3 + r ^ 2 + r + 1) := by ring
      rw [this]; nlinarith [hr1]
    have hsq_le : (lam0 * (1 - ell0 ^ 4) + 2 * (1 - lam0)) * (r - 1) ≤
        lam0 * (r ^ 2 - 1) * (1 - ell0 ^ 4 / r ^ 2) + (1 - lam0) * (r ^ 4 - 1) := by
      nlinarith [hlam0, sub_nonneg.2 hlam1]
    rw [← Real.sqrt_mul hc_val.le]
    exact Real.sqrt_le_sqrt hsq_le
  have hmeas : AEStronglyMeasurable (fun r => 1 / W_case1 lam0 ell0 r) (volume.restrict (Set.uIoc 1 N)) := by
    rw [Set.uIoc_of_le hN.le]
    have hcont : ContinuousOn (fun r => 1 / W_case1 lam0 ell0 r) (Set.Ioc 1 N) :=
      continuousOn_const.div ((W_case1_continuousOn hN.le).mono Set.Ioc_subset_Icc_self) fun r hr =>
        (W_case1_pos hlam0 hlam1 hell0 hell1 hr.1).ne'
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hbd_int := rpow_sub_one_half_integrable (1 / Real.sqrt (lam0 * (1 - ell0 ^ 4) + 2 * (1 - lam0))) N
  have hint : IntervalIntegrable (fun r => 1 / W_case1 lam0 ell0 r) volume 1 N := by
    refine hbd_int.mono_fun' hmeas ?_
    rw [Set.uIoc_of_le hN.le]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
    have hpos := W_case1_pos hlam0 hlam1 hell0 hell1 hr.1
    dsimp only
    rw [Real.norm_eq_abs, abs_div, abs_one, abs_of_pos hpos]
    have hden_pos : 0 < Real.sqrt (lam0 * (1 - ell0 ^ 4) + 2 * (1 - lam0)) * Real.sqrt (r - 1) :=
      mul_pos (Real.sqrt_pos.2 hc_val) (Real.sqrt_pos.2 (sub_pos.2 hr.1))
    calc 1 / W_case1 lam0 ell0 r
        ≤ 1 / (Real.sqrt (lam0 * (1 - ell0 ^ 4) + 2 * (1 - lam0)) * Real.sqrt (r - 1)) :=
          div_le_div_of_nonneg_left zero_le_one hden_pos (hW_lo r hr)
      _ = (1 / Real.sqrt (lam0 * (1 - ell0 ^ 4) + 2 * (1 - lam0))) * (r - 1) ^ (-1 / 2 : ℝ) := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (sub_pos.2 hr.1).le,
            Real.sqrt_eq_rpow (r - 1)]
          ring
  refine ⟨hint, fun hl1 => ?_⟩
  have hinv_int : IntervalIntegrable (fun r : ℝ => r⁻¹) volume 1 N :=
    intervalIntegral.intervalIntegrable_inv (fun x hx => by
      rw [Set.uIcc_of_le hN.le] at hx; exact (zero_lt_one.trans_le hx.1).ne')
      continuousOn_id
  have hmono : ∫ r in (1 : ℝ)..N, r⁻¹ ≤ ∫ r in (1 : ℝ)..N, 1 / W_case1 lam0 ell0 r := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hN.le hinv_int hint fun r hr => ?_
    have hW_pos := W_case1_pos hlam0 hlam1 hell0 hell1 hr.1
    have hW_le := (ell_case1_props hlam0 hlam1 hell0 hell1 hr.1).2.2 hl1
    rw [one_div]; exact inv_anti₀ hW_pos hW_le
  rwa [integral_inv_of_pos zero_lt_one (zero_lt_one.trans hN), div_one] at hmono

structure Case1Ctx where
  seq : Case1Seq
  c_lim : ℝ
  z₀ : ℝ
  c_F : ℝ
  C_F : ℝ
  op : OuterPassageData seq.b₀ seq.c₀ seq.s c_lim z₀
  hz0_pos : 0 < z₀
  hz0_le1 : z₀ ≤ 1
  hcF_pos : 0 < c_F
  hCF_pos : 0 < C_F
  ib : ∀ n, InnerBounds (seq.lp n) (seq.a n) z₀
  hcF_eq : ∀ n, (ib n).c_F = c_F
  hCF_eq : ∀ n, (ib n).C_F = C_F
  he0 : Tendsto (fun n => (ib n).e) atTop (𝓝 0)
  hm_z0 : ∀ n, seq.m n < z₀
  hdom : ∀ n, OuterDomMem op (seq.lp n) (seq.m n)
  hL0 : ∀ n, L_crit op (seq.lp n) (seq.m n) = 0

namespace Case1Ctx

private lemma bp_hasDerivAt_F_pos (lp : LienardParams) {z : ℝ} (hz : 0 < z) :
    let q := z ^ lp.k
    HasDerivAt lp.F
      (lp.σ * lp.R + (lp.k + 1) * lp.b_s * q + (2 * lp.k + 1) * lp.c_s * q ^ 2 +
        (lp.k - 1) * lp.A * lp.D / q + (2 * lp.k - 1) * lp.D ^ 2 / q ^ 2) z := by
  dsimp only
  have hq : HasDerivAt (fun x : ℝ => x ^ lp.k) (lp.k * z ^ (lp.k - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have hq_pos : 0 < z ^ lp.k := Real.rpow_pos_of_pos hz _
  have hz_mul : z * (lp.k * z ^ (lp.k - 1)) = lp.k * z ^ lp.k := by
    calc z * (lp.k * z ^ (lp.k - 1)) = lp.k * (z ^ (1 : ℝ) * z ^ (lp.k - 1)) := by
          rw [Real.rpow_one]; ring
      _ = lp.k * z ^ (1 + (lp.k - 1)) := by rw [← Real.rpow_add hz]
      _ = lp.k * z ^ lp.k := by ring_nf
  have hq2 : HasDerivAt (fun x : ℝ => (x ^ lp.k) ^ 2)
      (2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1))) z := by
    convert (hq.pow 2) using 1; ring
  have hinv1 : HasDerivAt (fun x : ℝ => (x ^ lp.k)⁻¹)
      (-(lp.k * z ^ (lp.k - 1)) / (z ^ lp.k) ^ 2) z := hq.inv hq_pos.ne'
  have hinv2 : HasDerivAt (fun x : ℝ => ((x ^ lp.k) ^ 2)⁻¹)
      (-(2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1))) / ((z ^ lp.k) ^ 2) ^ 2) z :=
    hq2.inv (pow_ne_zero 2 hq_pos.ne')
  have hU_der : HasDerivAt (fun x : ℝ => lp.U (x ^ lp.k))
      (lp.b_s * (lp.k * z ^ (lp.k - 1)) +
        lp.c_s * (2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1))) -
        lp.A * lp.D * (-(lp.k * z ^ (lp.k - 1)) / (z ^ lp.k) ^ 2) -
        lp.D ^ 2 * (-(2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1))) / ((z ^ lp.k) ^ 2) ^ 2)) z := by
    have heqU : (fun x : ℝ => lp.U (x ^ lp.k)) = fun x =>
        lp.σ * lp.R + lp.b_s * x ^ lp.k + lp.c_s * (x ^ lp.k) ^ 2 -
          lp.A * lp.D * (x ^ lp.k)⁻¹ - lp.D ^ 2 * ((x ^ lp.k) ^ 2)⁻¹ := by
      ext x; simp [LienardParams.U, div_eq_mul_inv]
    rw [heqU]
    convert (((((hasDerivAt_const z (lp.σ * lp.R)).add (hq.const_mul lp.b_s)).add
      (hq2.const_mul lp.c_s)).sub (hinv1.const_mul (lp.A * lp.D))).sub
      (hinv2.const_mul (lp.D ^ 2))) using 1
    ring
  have heqF : lp.F = id * fun x : ℝ => lp.U (x ^ lp.k) := by ext x; simp [LienardParams.F]
  rw [heqF]
  refine ((hasDerivAt_id z).mul hU_der).congr_deriv ?_
  dsimp [LienardParams.U]
  have hmul1 : z * (lp.b_s * (lp.k * z ^ (lp.k - 1))) = lp.k * lp.b_s * z ^ lp.k := by
    calc z * (lp.b_s * (lp.k * z ^ (lp.k - 1))) = lp.b_s * (z * (lp.k * z ^ (lp.k - 1))) := by ring
      _ = lp.b_s * (lp.k * z ^ lp.k) := by rw [hz_mul]
      _ = lp.k * lp.b_s * z ^ lp.k := by ring
  have hmul2 : z * (lp.c_s * (2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1)))) = 2 * lp.k * lp.c_s * (z ^ lp.k) ^ 2 := by
    calc z * (lp.c_s * (2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1)))) = 2 * lp.c_s * z ^ lp.k * (z * (lp.k * z ^ (lp.k - 1))) := by ring
      _ = 2 * lp.c_s * z ^ lp.k * (lp.k * z ^ lp.k) := by rw [hz_mul]
      _ = 2 * lp.k * lp.c_s * (z ^ lp.k) ^ 2 := by ring
  have hmul3 : z * (lp.A * lp.D * (-(lp.k * z ^ (lp.k - 1)) / (z ^ lp.k) ^ 2)) = -(lp.k * lp.A * lp.D / z ^ lp.k) := by
    calc z * (lp.A * lp.D * (-(lp.k * z ^ (lp.k - 1)) / (z ^ lp.k) ^ 2)) = -(lp.A * lp.D * (z * (lp.k * z ^ (lp.k - 1))) / (z ^ lp.k) ^ 2) := by ring
      _ = -(lp.A * lp.D * (lp.k * z ^ lp.k) / (z ^ lp.k) ^ 2) := by rw [hz_mul]
      _ = -(lp.k * lp.A * lp.D / z ^ lp.k) := by field_simp [hq_pos.ne']
  have hmul4 : z * (lp.D ^ 2 * (-(2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1))) / ((z ^ lp.k) ^ 2) ^ 2)) = -(2 * lp.k * lp.D ^ 2 / (z ^ lp.k) ^ 2) := by
    calc z * (lp.D ^ 2 * (-(2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1))) / ((z ^ lp.k) ^ 2) ^ 2)) = -(lp.D ^ 2 * 2 * z ^ lp.k * (z * (lp.k * z ^ (lp.k - 1))) / ((z ^ lp.k) ^ 2) ^ 2) := by ring
      _ = -(lp.D ^ 2 * 2 * z ^ lp.k * (lp.k * z ^ lp.k) / ((z ^ lp.k) ^ 2) ^ 2) := by rw [hz_mul]
      _ = -(2 * lp.k * lp.D ^ 2 / (z ^ lp.k) ^ 2) := by field_simp [hq_pos.ne']
  have htot : z * (lp.b_s * (lp.k * z ^ (lp.k - 1)) + lp.c_s * (2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1))) -
        lp.A * lp.D * (-(lp.k * z ^ (lp.k - 1)) / (z ^ lp.k) ^ 2) -
        lp.D ^ 2 * (-(2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1))) / ((z ^ lp.k) ^ 2) ^ 2)) =
      lp.k * lp.b_s * z ^ lp.k + 2 * lp.k * lp.c_s * (z ^ lp.k) ^ 2 - -(lp.k * lp.A * lp.D / z ^ lp.k) -
        -(2 * lp.k * lp.D ^ 2 / (z ^ lp.k) ^ 2) := by
    rw [mul_sub, mul_sub, mul_add, hmul1, hmul2, hmul3, hmul4]
  rw [htot]; ring

private lemma F_div_ωm_sq_eq (cs : Case1Seq) (n : ℕ) {r : ℝ} (hr_pos : 0 < r) :
    (cs.lp n).F (cs.m n * r) / (cs.m n * cs.ωm n ^ 2) =
      ((cs.lp n).σ * (cs.lp n).R / cs.ωm n ^ 2) * r +
      ((cs.lp n).b_s * cs.Q n / cs.ωm n ^ 2) * r ^ ((cs.lp n).k + 1) +
      ((cs.lp n).c_s * cs.Q n ^ 2 / cs.ωm n ^ 2) * r ^ (2 * (cs.lp n).k + 1) -
      ((cs.lp n).A * (cs.lp n).D / (cs.ωm n ^ 2 * cs.Q n)) * r ^ (1 - (cs.lp n).k) -
      ((cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2)) * r ^ (1 - 2 * (cs.lp n).k) := by
  have hm_pos := cs.m_pos n
  have hQ_pos := Real.rpow_pos_of_pos hm_pos (cs.lp n).k
  have hrk_pos : 0 < r ^ (cs.lp n).k := Real.rpow_pos_of_pos hr_pos _
  have hmrk : (cs.m n * r) ^ (cs.lp n).k = cs.Q n * r ^ (cs.lp n).k :=
    Real.mul_rpow hm_pos.le hr_pos.le
  have hr1_eq : r * r ^ (cs.lp n).k = r ^ ((cs.lp n).k + 1) := by
    rw [Real.rpow_add hr_pos, Real.rpow_one, mul_comm]
  have hr2_eq : r * (r ^ (cs.lp n).k) ^ 2 = r ^ (2 * (cs.lp n).k + 1) := by
    rw [← Real.rpow_two (r ^ (cs.lp n).k), ← Real.rpow_mul hr_pos.le, mul_comm (cs.lp n).k 2,
      Real.rpow_add hr_pos, Real.rpow_one, mul_comm]
  have hr3_eq : r / r ^ (cs.lp n).k = r ^ (1 - (cs.lp n).k) := by
    rw [Real.rpow_sub hr_pos, Real.rpow_one]
  have hr4_eq : r / (r ^ (cs.lp n).k) ^ 2 = r ^ (1 - 2 * (cs.lp n).k) := by
    rw [← Real.rpow_two (r ^ (cs.lp n).k), ← Real.rpow_mul hr_pos.le, mul_comm (cs.lp n).k 2,
      Real.rpow_sub hr_pos, Real.rpow_one]
  dsimp [LienardParams.F, LienardParams.U]
  rw [hmrk, ← hr1_eq, ← hr2_eq, ← hr3_eq, ← hr4_eq]
  field_simp [hm_pos.ne', (cs.ωm_pos n).ne', hQ_pos.ne', hrk_pos.ne']

private lemma DF_div_ωm_sq_eq (cs : Case1Seq) (n : ℕ) {r : ℝ} (hr_pos : 0 < r) :
    DF_rescaled (cs.lp n) r (cs.m n) / cs.ωm n ^ 2 =
      (cs.lp n).k * ((cs.lp n).b_s * cs.Q n / cs.ωm n ^ 2) * r ^ ((cs.lp n).k + 1) +
      2 * (cs.lp n).k * ((cs.lp n).c_s * cs.Q n ^ 2 / cs.ωm n ^ 2) * r ^ (2 * (cs.lp n).k + 1) +
      (cs.lp n).k * ((cs.lp n).A * (cs.lp n).D / (cs.ωm n ^ 2 * cs.Q n)) * r ^ (1 - (cs.lp n).k) +
      2 * (cs.lp n).k * ((cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2)) * r ^ (1 - 2 * (cs.lp n).k) := by
  have hm_pos := cs.m_pos n
  have hmr_pos := mul_pos hm_pos hr_pos
  have hQ_pos := Real.rpow_pos_of_pos hm_pos (cs.lp n).k
  have hrk_pos : 0 < r ^ (cs.lp n).k := Real.rpow_pos_of_pos hr_pos _
  have hmrk : (cs.m n * r) ^ (cs.lp n).k = cs.Q n * r ^ (cs.lp n).k :=
    Real.mul_rpow hm_pos.le hr_pos.le
  have hr1_eq : r * r ^ (cs.lp n).k = r ^ ((cs.lp n).k + 1) := by
    rw [Real.rpow_add hr_pos, Real.rpow_one, mul_comm]
  have hr2_eq : r * (r ^ (cs.lp n).k) ^ 2 = r ^ (2 * (cs.lp n).k + 1) := by
    rw [← Real.rpow_two (r ^ (cs.lp n).k), ← Real.rpow_mul hr_pos.le, mul_comm (cs.lp n).k 2,
      Real.rpow_add hr_pos, Real.rpow_one, mul_comm]
  have hr3_eq : r / r ^ (cs.lp n).k = r ^ (1 - (cs.lp n).k) := by
    rw [Real.rpow_sub hr_pos, Real.rpow_one]
  have hr4_eq : r / (r ^ (cs.lp n).k) ^ 2 = r ^ (1 - 2 * (cs.lp n).k) := by
    rw [← Real.rpow_two (r ^ (cs.lp n).k), ← Real.rpow_mul hr_pos.le, mul_comm (cs.lp n).k 2,
      Real.rpow_sub hr_pos, Real.rpow_one]
  have hQ_ne : cs.Q n ≠ 0 := hQ_pos.ne'
  have hQ2_ne : cs.Q n ^ 2 ≠ 0 := pow_ne_zero 2 hQ_ne
  dsimp [DF_rescaled]
  rw [(bp_hasDerivAt_F_pos (cs.lp n) hmr_pos).deriv]
  dsimp [LienardParams.F, LienardParams.U]
  rw [hmrk, ← hr1_eq, ← hr2_eq, ← hr3_eq, ← hr4_eq]
  field_simp [hm_pos.ne', (cs.ωm_pos n).ne', hQ_ne, hQ2_ne, hrk_pos.ne']
  ring

private lemma F_DF_bounds_and_limits (ctx : Case1Ctx) (N : ℝ) (hN1 : 1 ≤ N) :
    ∃ M_F > (0 : ℝ),
      (∀ᶠ n in atTop, ∀ r ∈ Set.Icc (1 : ℝ) N,
        |(ctx.seq.lp n).F (ctx.seq.m n * r) / (ctx.seq.m n * ctx.seq.ωm n ^ 2)| ≤ M_F ∧
        |DF_rescaled (ctx.seq.lp n) r (ctx.seq.m n) / ctx.seq.ωm n ^ 2| ≤ M_F) ∧
      (∀ r ∈ Set.Ioc (1 : ℝ) N,
        Tendsto (fun n => (ctx.seq.lp n).F (ctx.seq.m n * r) / (ctx.seq.m n * ctx.seq.ωm n ^ 2))
          atTop (𝓝 (f0_case1 ctx.seq.lam0 ctx.seq.ell0 r)) ∧
        Tendsto (fun n => DF_rescaled (ctx.seq.lp n) r (ctx.seq.m n) / ctx.seq.ωm n ^ 2)
          atTop (𝓝 (f1_case1 ctx.seq.lam0 ctx.seq.ell0 r))) := by
  let cs := ctx.seq
  have hcomp := cs.p_comps_tendsto
  obtain ⟨hσR, hbsQ, hcsQ2, hAD_Q, hD2⟩ := cs.coeff_limits
  have hbd_coeffs : ∀ᶠ n in atTop,
      |(cs.lp n).σ * (cs.lp n).R / cs.ωm n ^ 2| ≤ 2 ∧
      |(cs.lp n).b_s * cs.Q n / cs.ωm n ^ 2| ≤ 3 ∧
      |(cs.lp n).c_s * cs.Q n ^ 2 / cs.ωm n ^ 2| ≤ 1 ∧
      |(cs.lp n).A * (cs.lp n).D / (cs.ωm n ^ 2 * cs.Q n)| ≤ 1 ∧
      |(cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2)| ≤ 2 := by
    have h1 := hσR.eventually (Metric.ball_mem_nhds cs.lam0 (by norm_num : (0 : ℝ) < 1))
    have h2 := hbsQ.eventually (Metric.ball_mem_nhds (2 * (1 - cs.lam0)) (by norm_num : (0 : ℝ) < 1))
    have h3 := hcsQ2.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1))
    have h4 := hAD_Q.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1))
    have h5 := hD2.eventually (Metric.ball_mem_nhds (cs.lam0 * cs.ell0 ^ 4) (by norm_num : (0 : ℝ) < 1))
    filter_upwards [h1, h2, h3, h4, h5] with n hn1 hn2 hn3 hn4 hn5
    change |(cs.lp n).σ * (cs.lp n).R / cs.ωm n ^ 2 - cs.lam0| < 1 at hn1
    change |(cs.lp n).b_s * cs.Q n / cs.ωm n ^ 2 - 2 * (1 - cs.lam0)| < 1 at hn2
    change |(cs.lp n).c_s * cs.Q n ^ 2 / cs.ωm n ^ 2 - 0| < 1 at hn3
    change |(cs.lp n).A * (cs.lp n).D / (cs.ωm n ^ 2 * cs.Q n) - 0| < 1 at hn4
    change |(cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2) - cs.lam0 * cs.ell0 ^ 4| < 1 at hn5
    have hlam_abs : |cs.lam0| ≤ 1 := abs_le.2 ⟨by linarith [cs.hlam0_nn], cs.hlam0_le⟩
    have hell_abs : |cs.ell0 ^ 4| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg cs.hell0_nn 4)]; exact pow_le_one₀ cs.hell0_nn cs.hell0_lt.le
    refine ⟨?_, ?_, by simpa using hn3.le, by simpa using hn4.le, ?_⟩
    · linarith [abs_sub_abs_le_abs_sub ((cs.lp n).σ * (cs.lp n).R / cs.ωm n ^ 2) cs.lam0]
    · have : |2 * (1 - cs.lam0)| ≤ 2 := by
        rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg (sub_nonneg.2 cs.hlam0_le)]
        linarith [cs.hlam0_nn]
      linarith [abs_sub_abs_le_abs_sub ((cs.lp n).b_s * cs.Q n / cs.ωm n ^ 2) (2 * (1 - cs.lam0))]
    · have : |cs.lam0 * cs.ell0 ^ 4| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ hlam_abs (abs_nonneg _) hell_abs
      linarith [abs_sub_abs_le_abs_sub ((cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2)) (cs.lam0 * cs.ell0 ^ 4)]
  let M_F : ℝ := 5 * (2 * N + 3 * N ^ (13 / 4 : ℝ) + N ^ (11 / 2 : ℝ) + 1 + 2) + 1
  have hMF_pos : 0 < M_F := by positivity
  refine ⟨M_F, hMF_pos, ?_, ?_⟩
  · filter_upwards [hbd_coeffs] with n ⟨hc1, hc2, hc3, hc4, hc5⟩ r hr
    have hk_lo : (7 / 4 : ℝ) ≤ (cs.lp n).k := (ctx.ib n).hk_lo
    have hk_hi : (cs.lp n).k ≤ 9 / 4 := (ctx.ib n).hk_hi
    have hr_pos : 0 < r := zero_lt_one.trans_le hr.1
    have hr1 : r ^ ((cs.lp n).k + 1) ≤ N ^ (13 / 4 : ℝ) :=
      (Real.rpow_le_rpow hr_pos.le hr.2 (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    have hr2 : r ^ (2 * (cs.lp n).k + 1) ≤ N ^ (11 / 2 : ℝ) :=
      (Real.rpow_le_rpow hr_pos.le hr.2 (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    have hr3 : r ^ (1 - (cs.lp n).k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr.1 (by linarith)
    have hr4 : r ^ (1 - 2 * (cs.lp n).k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr.1 (by linarith)
    have h5 : ∀ a b c d e : ℝ, |a + b + c - d - e| ≤ |a| + |b| + |c| + |d| + |e| := fun a b c d e => by
      have h1 := abs_sub (a + b + c - d) e
      have h2 := abs_sub (a + b + c) d
      have h3 := abs_add_le (a + b) c
      have h4 := abs_add_le a b
      linarith
    have h4 : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
      have h1 := abs_add_le (a + b + c) d
      have h2 := abs_add_le (a + b) c
      have h3 := abs_add_le a b
      linarith
    have hk_3 : (cs.lp n).k ≤ 3 := by linarith
    have h2k_5 : 2 * (cs.lp n).k ≤ 5 := by linarith
    have hN13 : 0 ≤ N ^ (13 / 4 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hN1) _
    have hN11 : 0 ≤ N ^ (11 / 2 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hN1) _
    refine ⟨?_, ?_⟩
    · rw [F_div_ωm_sq_eq cs n hr_pos]
      have t1 : |((cs.lp n).σ * (cs.lp n).R / cs.ωm n ^ 2) * r| ≤ 2 * N := by
        rw [abs_mul, abs_of_pos hr_pos]; exact mul_le_mul hc1 hr.2 hr_pos.le zero_le_two
      have t2 : |((cs.lp n).b_s * cs.Q n / cs.ωm n ^ 2) * r ^ ((cs.lp n).k + 1)| ≤ 3 * N ^ (13 / 4 : ℝ) := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
        exact mul_le_mul hc2 hr1 (Real.rpow_nonneg hr_pos.le _) (by norm_num : (0 : ℝ) ≤ 3)
      have t3 : |((cs.lp n).c_s * cs.Q n ^ 2 / cs.ωm n ^ 2) * r ^ (2 * (cs.lp n).k + 1)| ≤ 1 * N ^ (11 / 2 : ℝ) := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
        exact mul_le_mul hc3 hr2 (Real.rpow_nonneg hr_pos.le _) zero_le_one
      have t4 : |((cs.lp n).A * (cs.lp n).D / (cs.ωm n ^ 2 * cs.Q n)) * r ^ (1 - (cs.lp n).k)| ≤ 1 := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
        exact (mul_le_mul hc4 hr3 (Real.rpow_nonneg hr_pos.le _) zero_le_one).trans_eq (mul_one _)
      have t5 : |((cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2)) * r ^ (1 - 2 * (cs.lp n).k)| ≤ 2 := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
        exact (mul_le_mul hc5 hr4 (Real.rpow_nonneg hr_pos.le _) zero_le_two).trans_eq (mul_one _)
      have hsum := h5 (((cs.lp n).σ * (cs.lp n).R / cs.ωm n ^ 2) * r)
        (((cs.lp n).b_s * cs.Q n / cs.ωm n ^ 2) * r ^ ((cs.lp n).k + 1))
        (((cs.lp n).c_s * cs.Q n ^ 2 / cs.ωm n ^ 2) * r ^ (2 * (cs.lp n).k + 1))
        (((cs.lp n).A * (cs.lp n).D / (cs.ωm n ^ 2 * cs.Q n)) * r ^ (1 - (cs.lp n).k))
        (((cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2)) * r ^ (1 - 2 * (cs.lp n).k))
      exact hsum.trans (by dsimp [M_F]; linarith [hN1, hN13, hN11])
    · rw [DF_div_ωm_sq_eq cs n hr_pos]
      have t2 : |(cs.lp n).k * ((cs.lp n).b_s * cs.Q n / cs.ωm n ^ 2) * r ^ ((cs.lp n).k + 1)| ≤
          9 * N ^ (13 / 4 : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos (cs.lp n).hk_pos, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
        have hkb : (cs.lp n).k * |(cs.lp n).b_s * cs.Q n / cs.ωm n ^ 2| ≤ 9 :=
          (mul_le_mul hk_3 hc2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by norm_num)
        exact mul_le_mul hkb hr1 (Real.rpow_nonneg hr_pos.le _) (by norm_num : (0 : ℝ) ≤ 9)
      have t3 : |2 * (cs.lp n).k * ((cs.lp n).c_s * cs.Q n ^ 2 / cs.ωm n ^ 2) * r ^ (2 * (cs.lp n).k + 1)| ≤
          5 * N ^ (11 / 2 : ℝ) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (cs.lp n).hk_pos,
          abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
        have hkc : 2 * (cs.lp n).k * |(cs.lp n).c_s * cs.Q n ^ 2 / cs.ωm n ^ 2| ≤ 5 :=
          (mul_le_mul h2k_5 hc3 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5)).trans_eq (by norm_num)
        exact mul_le_mul hkc hr2 (Real.rpow_nonneg hr_pos.le _) (by norm_num : (0 : ℝ) ≤ 5)
      have t4 : |(cs.lp n).k * ((cs.lp n).A * (cs.lp n).D / (cs.ωm n ^ 2 * cs.Q n)) * r ^ (1 - (cs.lp n).k)| ≤ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (cs.lp n).hk_pos, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
        have hka : (cs.lp n).k * |(cs.lp n).A * (cs.lp n).D / (cs.ωm n ^ 2 * cs.Q n)| ≤ 3 :=
          (mul_le_mul hk_3 hc4 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by norm_num)
        exact (mul_le_mul hka hr3 (Real.rpow_nonneg hr_pos.le _) (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by norm_num)
      have t5 : |2 * (cs.lp n).k * ((cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2)) * r ^ (1 - 2 * (cs.lp n).k)| ≤ 10 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (cs.lp n).hk_pos,
          abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
        have hkd : 2 * (cs.lp n).k * |(cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2)| ≤ 10 :=
          (mul_le_mul h2k_5 hc5 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5)).trans_eq (by norm_num)
        exact (mul_le_mul hkd hr4 (Real.rpow_nonneg hr_pos.le _) (by norm_num : (0 : ℝ) ≤ 10)).trans_eq (by norm_num)
      have hsum := h4 ((cs.lp n).k * ((cs.lp n).b_s * cs.Q n / cs.ωm n ^ 2) * r ^ ((cs.lp n).k + 1))
        (2 * (cs.lp n).k * ((cs.lp n).c_s * cs.Q n ^ 2 / cs.ωm n ^ 2) * r ^ (2 * (cs.lp n).k + 1))
        ((cs.lp n).k * ((cs.lp n).A * (cs.lp n).D / (cs.ωm n ^ 2 * cs.Q n)) * r ^ (1 - (cs.lp n).k))
        (2 * (cs.lp n).k * ((cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2)) * r ^ (1 - 2 * (cs.lp n).k))
      exact hsum.trans (by dsimp [M_F]; linarith [hN1, hN13, hN11])
  · intro r hr
    have hr_pos : 0 < r := zero_lt_one.trans hr.1
    have hk_t : Tendsto (fun n => (cs.lp n).k) atTop (𝓝 2) := hcomp.1
    have hrk_t : Tendsto (fun n => r ^ ((cs.lp n).k + 1)) atTop (𝓝 (r ^ (3 : ℝ))) :=
      Tendsto.rpow tendsto_const_nhds (by simpa [show (2 : ℝ) + 1 = 3 by norm_num] using hk_t.add_const 1)
        (Or.inl hr_pos.ne')
    have hr2k_t : Tendsto (fun n => r ^ (2 * (cs.lp n).k + 1)) atTop (𝓝 (r ^ (5 : ℝ))) :=
      Tendsto.rpow tendsto_const_nhds
        (by simpa [show (2 : ℝ) * 2 + 1 = 5 by norm_num] using (hk_t.const_mul 2).add_const 1)
        (Or.inl hr_pos.ne')
    have hr1k_t : Tendsto (fun n => r ^ (1 - (cs.lp n).k)) atTop (𝓝 (r ^ (-1 : ℝ))) :=
      Tendsto.rpow tendsto_const_nhds
        (by simpa [show (1 : ℝ) - 2 = -1 by norm_num] using (tendsto_const_nhds (x := (1 : ℝ))).sub hk_t)
        (Or.inl hr_pos.ne')
    have hr12k_t : Tendsto (fun n => r ^ (1 - 2 * (cs.lp n).k)) atTop (𝓝 (r ^ (-3 : ℝ))) :=
      Tendsto.rpow tendsto_const_nhds
        (by simpa [show (1 : ℝ) - 2 * 2 = -3 by norm_num] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hk_t.const_mul 2))
        (Or.inl hr_pos.ne')
    have hF_ev : (fun n => (ctx.seq.lp n).F (ctx.seq.m n * r) / (ctx.seq.m n * ctx.seq.ωm n ^ 2)) =ᶠ[atTop]
        fun n => ((cs.lp n).σ * (cs.lp n).R / cs.ωm n ^ 2) * r +
          ((cs.lp n).b_s * cs.Q n / cs.ωm n ^ 2) * r ^ ((cs.lp n).k + 1) +
          ((cs.lp n).c_s * cs.Q n ^ 2 / cs.ωm n ^ 2) * r ^ (2 * (cs.lp n).k + 1) -
          ((cs.lp n).A * (cs.lp n).D / (cs.ωm n ^ 2 * cs.Q n)) * r ^ (1 - (cs.lp n).k) -
          ((cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2)) * r ^ (1 - 2 * (cs.lp n).k) :=
      Eventually.of_forall fun n => F_div_ωm_sq_eq cs n hr_pos
    have hDF_ev : (fun n => DF_rescaled (ctx.seq.lp n) r (ctx.seq.m n) / ctx.seq.ωm n ^ 2) =ᶠ[atTop]
        fun n => (cs.lp n).k * ((cs.lp n).b_s * cs.Q n / cs.ωm n ^ 2) * r ^ ((cs.lp n).k + 1) +
          2 * (cs.lp n).k * ((cs.lp n).c_s * cs.Q n ^ 2 / cs.ωm n ^ 2) * r ^ (2 * (cs.lp n).k + 1) +
          (cs.lp n).k * ((cs.lp n).A * (cs.lp n).D / (cs.ωm n ^ 2 * cs.Q n)) * r ^ (1 - (cs.lp n).k) +
          2 * (cs.lp n).k * ((cs.lp n).D ^ 2 / (cs.ωm n ^ 2 * cs.Q n ^ 2)) * r ^ (1 - 2 * (cs.lp n).k) :=
      Eventually.of_forall fun n => DF_div_ωm_sq_eq cs n hr_pos
    have hF_lim := (((((hσR.mul tendsto_const_nhds).add (hbsQ.mul hrk_t)).add (hcsQ2.mul hr2k_t)).sub
        (hAD_Q.mul hr1k_t)).sub (hD2.mul hr12k_t)).congr' hF_ev.symm
    have hDF_lim := (((((hk_t.mul hbsQ).mul hrk_t).add (((hk_t.const_mul 2).mul hcsQ2).mul hr2k_t)).add
        ((hk_t.mul hAD_Q).mul hr1k_t)).add (((hk_t.const_mul 2).mul hD2).mul hr12k_t)).congr' hDF_ev.symm
    refine ⟨?_, ?_⟩
    · convert hF_lim using 2
      rw [show r ^ (3 : ℝ) = r ^ (3 : ℕ) by norm_cast,
        show r ^ (-3 : ℝ) = (r ^ (3 : ℕ))⁻¹ by rw [Real.rpow_neg hr_pos.le]; norm_cast]
      dsimp [f0_case1]; ring
    · convert hDF_lim using 2
      rw [show r ^ (3 : ℝ) = r ^ (3 : ℕ) by norm_cast,
        show r ^ (-3 : ℝ) = (r ^ (3 : ℕ))⁻¹ by rw [Real.rpow_neg hr_pos.le]; norm_cast]
      dsimp [f1_case1]; ring

lemma bp_tendsto_abs_zero {α : Type*} {l : Filter α} {f : α → ℝ}
    (h : Tendsto (fun x => |f x|) l (𝓝 0)) : Tendsto f l (𝓝 0) :=
  Metric.tendsto_nhds.2 fun ε hε => by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.1 h ε hε

lemma bp_omega_pos {lp : LienardParams} {z : ℝ} (hz : 0 < z) : 0 < omega lp z :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg lp.hσ_pos (Real.rpow_nonneg hz.le lp.k))

private lemma abs_integral_G_div_v_le_CE (ctx : Case1Ctx) {N : ℝ} (hN1 : 1 ≤ N)
    {n : ℕ} (hmN : ctx.seq.m n * N < ctx.z₀)
    (hca : (1 - ctx.seq.ell0) / 2 ≤ 1 - ctx.seq.a n / ctx.seq.m n)
    {σ_s r : ℝ} (hσs : σ_s = 1 ∨ σ_s = -1) (hr : r ∈ Set.Ioc (1 : ℝ) N) :
    |∫ x in (ctx.seq.m n)..(ctx.seq.m n * r),
      (ctx.seq.lp n).G x / vBranch (ctx.seq.lp n) σ_s x (ctx.seq.m n)| ≤
      (ctx.ib n).e * ((2 + Real.sqrt 2 * max 0 (Real.log (N / ((1 - ctx.seq.ell0) / 2)))) /
        Real.sqrt (ctx.c_F / 512)) := by
  let cs := ctx.seq
  have hm_pos := cs.m_pos n
  have hmr_gt_m : cs.m n < cs.m n * r := lt_mul_of_one_lt_right hm_pos hr.1
  have hmr_le_z0 : cs.m n * r ≤ ctx.z₀ := (mul_le_mul_of_nonneg_left hr.2 hm_pos.le).trans hmN.le
  have hint := (integral_G_div_v_bound (ctx.ib n) hσs (cs.hm_gt n) hmr_gt_m hmr_le_z0).2
  rw [ctx.hcF_eq n] at hint
  have hc_a_pos : 0 < (1 - cs.ell0) / 2 := half_pos (sub_pos.2 cs.hell0_lt)
  have hma_pos : 0 < cs.m n - cs.a n := sub_pos.2 (cs.hm_gt n)
  have hratio_le : (cs.m n * r - cs.a n) / (cs.m n - cs.a n) ≤ N / ((1 - cs.ell0) / 2) := by
    have heq : (cs.m n * r - cs.a n) / (cs.m n - cs.a n) =
        (r - cs.a n / cs.m n) / (1 - cs.a n / cs.m n) := by field_simp [hm_pos.ne']
    have ha_le1 : cs.a n / cs.m n ≤ 1 := (div_le_one hm_pos).2 (cs.hm_gt n).le
    have ha_nn : 0 ≤ cs.a n / cs.m n := div_nonneg (cs.a_nn n) hm_pos.le
    rw [heq]
    exact div_le_div₀ (by linarith [hr.1]) (by linarith [hr.2]) hc_a_pos hca
  have hratio_pos : 0 < (cs.m n * r - cs.a n) / (cs.m n - cs.a n) :=
    div_pos (by nlinarith [hm_pos, hr.1, cs.hm_gt n]) hma_pos
  have hlog_le : Real.log ((cs.m n * r - cs.a n) / (cs.m n - cs.a n)) ≤
      Real.log (N / ((1 - cs.ell0) / 2)) := Real.log_le_log hratio_pos hratio_le
  have habs_int : |∫ x in (cs.m n)..(cs.m n * r),
      (cs.lp n).G x / vBranch (cs.lp n) σ_s x (cs.m n)| ≤
      ∫ x in (cs.m n)..(cs.m n * r),
        |(cs.lp n).G x| / vBranch (cs.lp n) σ_s x (cs.m n) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun x => (cs.lp n).G x / vBranch (cs.lp n) σ_s x (cs.m n)) hmr_gt_m.le
    rw [Real.norm_eq_abs] at h1
    refine h1.trans_eq (intervalIntegral.integral_congr_ae ?_)
    rw [Set.uIoc_of_le hmr_gt_m.le]
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos
      (vBranch_pos (ctx.ib n) hσs (cs.hm_gt n) hx.1 (hx.2.trans hmr_le_z0))]
  have hcF_pos : 0 < Real.sqrt (ctx.c_F / 512) := Real.sqrt_pos.2 (div_pos ctx.hcF_pos (by norm_num))
  have hmx : max 0 (Real.log ((cs.m n * r - cs.a n) / (cs.m n - cs.a n))) ≤
      max 0 (Real.log (N / ((1 - cs.ell0) / 2))) := max_le_max le_rfl hlog_le
  calc |∫ x in (cs.m n)..(cs.m n * r),
        (cs.lp n).G x / vBranch (cs.lp n) σ_s x (cs.m n)|
      ≤ ∫ x in (cs.m n)..(cs.m n * r),
          |(cs.lp n).G x| / vBranch (cs.lp n) σ_s x (cs.m n) := habs_int
    _ ≤ ((ctx.ib n).e / Real.sqrt (ctx.c_F / 512)) *
          (2 + Real.sqrt 2 * max 0 (Real.log ((cs.m n * r - cs.a n) / (cs.m n - cs.a n)))) := hint
    _ ≤ ((ctx.ib n).e / Real.sqrt (ctx.c_F / 512)) *
          (2 + Real.sqrt 2 * max 0 (Real.log (N / ((1 - cs.ell0) / 2)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (ctx.ib n).he_nn hcF_pos.le)
          linarith [mul_le_mul_of_nonneg_left hmx (Real.sqrt_nonneg 2)]
    _ = _ := by ring

private lemma G_DG_and_E_limits (ctx : Case1Ctx) (N : ℝ) (hN1 : 1 ≤ N) :
    (∀ᶠ n in atTop, ctx.seq.m n * N < ctx.z₀ ∧ (ctx.ib n).e ≤ Real.sqrt (ctx.c_F / 512) / 8 ∧
      (1 - ctx.seq.ell0) / 2 ≤ 1 - ctx.seq.a n / ctx.seq.m n ∧
      (∀ r ∈ Set.Icc (1 : ℝ) N,
        (|(ctx.seq.lp n).G (ctx.seq.m n * r)| + |DG_rescaled (ctx.seq.lp n) r (ctx.seq.m n)|) /
          ctx.seq.ωm n ≤ (ctx.ib n).e * N ^ (9 / 8 : ℝ)) ∧
      (∀ σ_s : ℝ, σ_s = 1 ∨ σ_s = -1 → ∀ r ∈ Set.Ioc (1 : ℝ) N,
        Real.exp (-σ_s * ∫ x in (ctx.seq.m n)..(ctx.seq.m n * r),
          (ctx.seq.lp n).G x / vBranch (ctx.seq.lp n) σ_s x (ctx.seq.m n)) ≤ Real.exp 1 ∧
        Real.exp (σ_s * ∫ x in (ctx.seq.m n)..(ctx.seq.m n * r),
          (ctx.seq.lp n).G x / vBranch (ctx.seq.lp n) σ_s x (ctx.seq.m n)) ≤ Real.exp 1)) ∧
    (∀ r ∈ Set.Ioc (1 : ℝ) N, ∀ σ_s : ℝ, σ_s = 1 ∨ σ_s = -1 →
      Tendsto (fun n => Real.exp (-σ_s * ∫ x in (ctx.seq.m n)..(ctx.seq.m n * r),
        (ctx.seq.lp n).G x / vBranch (ctx.seq.lp n) σ_s x (ctx.seq.m n))) atTop (𝓝 1)) := by
  let cs := ctx.seq
  have hmN_ev : ∀ᶠ n in atTop, cs.m n * N < ctx.z₀ := by
    have h0 : Tendsto (fun n => cs.m n * N) atTop (𝓝 0) := by simpa using cs.hm0.mul_const N
    exact h0.eventually (Iio_mem_nhds ctx.hz0_pos)
  have hcF_rt_pos : 0 < Real.sqrt (ctx.c_F / 512) := Real.sqrt_pos.2 (div_pos ctx.hcF_pos (by norm_num))
  have he_ev : ∀ᶠ n in atTop, (ctx.ib n).e ≤ Real.sqrt (ctx.c_F / 512) / 8 :=
    (ctx.he0.eventually (Iio_mem_nhds (div_pos hcF_rt_pos (by norm_num)))).mono fun _ h => h.le
  have hell_ev : ∀ᶠ n in atTop, (1 - cs.ell0) / 2 ≤ 1 - cs.a n / cs.m n := by
    filter_upwards [cs.hell0 (Iio_mem_nhds (show cs.ell0 < (1 + cs.ell0) / 2 by linarith [cs.hell0_lt]))]
      with n hn
    change cs.a n / cs.m n < (1 + cs.ell0) / 2 at hn; linarith
  let C_E : ℝ := (2 + Real.sqrt 2 * max 0 (Real.log (N / ((1 - cs.ell0) / 2)))) / Real.sqrt (ctx.c_F / 512)
  have heCE_ev : ∀ᶠ n in atTop, (ctx.ib n).e * C_E ≤ 1 :=
    (by simpa using ctx.he0.mul_const C_E :
      Tendsto (fun n => (ctx.ib n).e * C_E) atTop (𝓝 0)).eventually (Iic_mem_nhds one_pos)
  have hmain : ∀ᶠ n in atTop, cs.m n * N < ctx.z₀ ∧ (ctx.ib n).e ≤ Real.sqrt (ctx.c_F / 512) / 8 ∧
      (1 - cs.ell0) / 2 ≤ 1 - cs.a n / cs.m n ∧
      (∀ r ∈ Set.Icc (1 : ℝ) N,
        (|(cs.lp n).G (cs.m n * r)| + |DG_rescaled (cs.lp n) r (cs.m n)|) /
          cs.ωm n ≤ (ctx.ib n).e * N ^ (9 / 8 : ℝ)) ∧
      (∀ σ_s : ℝ, σ_s = 1 ∨ σ_s = -1 → ∀ r ∈ Set.Ioc (1 : ℝ) N,
        Real.exp (-σ_s * ∫ x in (cs.m n)..(cs.m n * r),
          (cs.lp n).G x / vBranch (cs.lp n) σ_s x (cs.m n)) ≤ Real.exp 1 ∧
        Real.exp (σ_s * ∫ x in (cs.m n)..(cs.m n * r),
          (cs.lp n).G x / vBranch (cs.lp n) σ_s x (cs.m n)) ≤ Real.exp 1) := by
    filter_upwards [hmN_ev, he_ev, hell_ev, heCE_ev] with n hmN he1 hca heCE
    refine ⟨hmN, he1, hca, fun r hr => ?_, fun σ_s hσs r hr => ?_⟩
    · have hm_pos := cs.m_pos n
      have hmr_gt_a : cs.a n < cs.m n * r :=
        (cs.hm_gt n).trans_le (le_mul_of_one_le_right hm_pos.le hr.1)
      have hmr_le_z0 : cs.m n * r ≤ ctx.z₀ := (mul_le_mul_of_nonneg_left hr.2 hm_pos.le).trans hmN.le
      have hG := (ctx.ib n).hG_bd (cs.m n * r) ⟨hmr_gt_a, hmr_le_z0⟩
      have hω := (omega_mul_le hm_pos hr.1 hr.2 (ctx.ib n).hk_hi).2
      have hG_sum : |(cs.lp n).G (cs.m n * r)| + |DG_rescaled (cs.lp n) r (cs.m n)| ≤
          (ctx.ib n).e * omega (cs.lp n) (cs.m n * r) := by
        dsimp [DG_rescaled]; rwa [abs_mul, abs_of_pos (mul_pos hm_pos (zero_lt_one.trans_le hr.1))]
      have h_mul : |(cs.lp n).G (cs.m n * r)| + |DG_rescaled (cs.lp n) r (cs.m n)| ≤
          (ctx.ib n).e * N ^ (9 / 8 : ℝ) * cs.ωm n :=
        (hG_sum.trans (mul_le_mul_of_nonneg_left hω (ctx.ib n).he_nn)).trans_eq (by
          change (ctx.ib n).e * (N ^ (9 / 8 : ℝ) * cs.ωm n) = _; ring)
      rwa [div_le_iff₀ (cs.ωm_pos n)]
    · have habs := (abs_integral_G_div_v_le_CE ctx hN1 hmN hca hσs hr).trans heCE
      have hs1 : |σ_s| = 1 := by rcases hσs with rfl | rfl <;> simp
      have habs1 : |σ_s * ∫ x in (cs.m n)..(cs.m n * r),
          (cs.lp n).G x / vBranch (cs.lp n) σ_s x (cs.m n)| ≤ 1 := by
        rwa [abs_mul, hs1, one_mul]
      have hneg_eq : -σ_s * ∫ x in (cs.m n)..(cs.m n * r),
          (cs.lp n).G x / vBranch (cs.lp n) σ_s x (cs.m n) =
          -(σ_s * ∫ x in (cs.m n)..(cs.m n * r),
            (cs.lp n).G x / vBranch (cs.lp n) σ_s x (cs.m n)) := by ring
      rw [hneg_eq]
      exact ⟨Real.exp_le_exp.2 (neg_le.2 (abs_le.1 habs1).1), Real.exp_le_exp.2 (abs_le.1 habs1).2⟩
  refine ⟨hmain, fun r hr σ_s hσs => ?_⟩
  have hI0 : Tendsto (fun n => ∫ x in (cs.m n)..(cs.m n * r),
      (cs.lp n).G x / vBranch (cs.lp n) σ_s x (cs.m n)) atTop (𝓝 0) := by
    have hbd : ∀ᶠ n in atTop, |∫ x in (cs.m n)..(cs.m n * r),
        (cs.lp n).G x / vBranch (cs.lp n) σ_s x (cs.m n)| ≤ (ctx.ib n).e * C_E := by
      filter_upwards [hmN_ev, hell_ev] with n hmN hca
      exact abs_integral_G_div_v_le_CE ctx hN1 hmN hca hσs hr
    have h0 : Tendsto (fun n => (ctx.ib n).e * C_E) atTop (𝓝 0) := by
      simpa using ctx.he0.mul_const C_E
    exact bp_tendsto_abs_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h0 (Eventually.of_forall fun _ => abs_nonneg _) hbd)
  have h1 := Real.continuous_exp.continuousAt.tendsto.comp (hI0.const_mul (-σ_s))
  rwa [mul_zero, Real.exp_zero] at h1

private lemma wBranch_div_ωm_bd (ctx : Case1Ctx) (N : ℝ) (hN1 : 1 < N) :
    ∀ᶠ n in atTop, ∀ σ_s : ℝ, σ_s = 1 ∨ σ_s = -1 → ∀ r ∈ Set.Icc (1 : ℝ) N,
      0 ≤ wBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n) / ctx.seq.ωm n ∧
      wBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n) / ctx.seq.ωm n ≤
        Real.sqrt (3 * ctx.C_F) * N * N ^ (9 / 8 : ℝ) := by
  let cs := ctx.seq
  obtain ⟨hGE_ev, _⟩ := G_DG_and_E_limits ctx N hN1.le
  let M_w : ℝ := Real.sqrt (3 * ctx.C_F) * N * N ^ (9 / 8 : ℝ)
  have hMw_nn : 0 ≤ M_w := by positivity
  filter_upwards [hGE_ev] with n ⟨hmN, _, _, _, _⟩ σ_s hσs r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr1
  · have hw0 : wBranch (cs.lp n) σ_s 1 (cs.m n) = 0 := by
      dsimp [wBranch]; rw [mul_one, vBranch_self_eq_zero, zero_div]
    rw [hw0, zero_div]; exact ⟨le_rfl, hMw_nn⟩
  · have hm_pos := cs.m_pos n
    have hmr_le : cs.m n * r ≤ ctx.z₀ := (mul_le_mul_of_nonneg_left hr.2 hm_pos.le).trans hmN.le
    have hw_pos := wBranch_pos (ctx.ib n) hσs (cs.hm_gt n) hr1 hmr_le
    have hw_hi := (wBranch_asymptotic (ctx.ib n) hσs (cs.hm_gt n) hr1 hmr_le).2
    rw [ctx.hCF_eq n] at hw_hi
    have hω := (omega_mul_le hm_pos hr.1 hr.2 (ctx.ib n).hk_hi).2
    have hrt : Real.sqrt ((r - 1) * (r - cs.a n / cs.m n)) ≤ N := by
      have h1 : (r - 1) * (r - cs.a n / cs.m n) ≤ N ^ 2 := by
        have : 0 ≤ cs.a n / cs.m n := div_nonneg (cs.a_nn n) hm_pos.le
        nlinarith [hr.1, hr.2]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (zero_le_one.trans hN1.le))
    refine ⟨div_nonneg hw_pos.le (cs.ωm_pos n).le, ?_⟩
    rw [div_le_iff₀ (cs.ωm_pos n)]
    calc wBranch (cs.lp n) σ_s r (cs.m n)
        ≤ Real.sqrt (3 * ctx.C_F) * Real.sqrt ((r - 1) * (r - cs.a n / cs.m n)) *
            omega (cs.lp n) (cs.m n * r) := hw_hi
      _ ≤ (Real.sqrt (3 * ctx.C_F) * N) * (N ^ (9 / 8 : ℝ) * cs.ωm n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)) hω
            (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hN1.le))
      _ = M_w * cs.ωm n := by dsimp [M_w]; ring

private lemma wBranch_div_ωm_rep {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hmrz : m * r ≤ z₀) :
    let ωm := omega lp m
    let rhs := fun u => lp.F (m * u) / (m * ωm ^ 2) +
      σ_s * (lp.G (m * u) / ωm) * (wBranch lp σ_s u m / ωm)
    IntervalIntegrable rhs volume 1 r ∧
    wBranch lp σ_s r m ^ 2 / (2 * ωm ^ 2) = ∫ u in (1 : ℝ)..r, rhs u := by
  dsimp only
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hωm_pos : 0 < omega lp m := bp_omega_pos hm_pos
  have hcont_w := wBranch_continuousOn_r ib hσs ham hr1 hmrz
  let rhs : ℝ → ℝ := fun u => lp.F (m * u) / (m * omega lp m ^ 2) +
    σ_s * (lp.G (m * u) / omega lp m) * (wBranch lp σ_s u m / omega lp m)
  have hcont_FG : ContinuousOn rhs (Set.Icc 1 r) := by
    have hm_cont : ContinuousOn (fun u => m * u) (Set.Icc 1 r) := continuousOn_const.mul continuousOn_id
    have hmaps : Set.MapsTo (fun u => m * u) (Set.Icc 1 r) (Set.Ioi 0) := fun u hu =>
      mul_pos hm_pos (zero_lt_one.trans_le hu.1)
    have hF_c := (lp.contDiffOn_F_G.1.continuousOn.comp hm_cont hmaps).div_const (m * omega lp m ^ 2)
    have hG_c := (lp.contDiffOn_F_G.2.continuousOn.comp hm_cont hmaps).div_const (omega lp m)
    exact hF_c.add ((continuousOn_const.mul hG_c).mul (hcont_w.div_const (omega lp m)))
  have hint_r : IntervalIntegrable rhs volume 1 r := hcont_FG.intervalIntegrable_of_Icc hr1.le
  refine ⟨hint_r, ?_⟩
  have hder : ∀ u ∈ Set.Ioo (1 : ℝ) r,
      HasDerivAt (fun x => wBranch lp σ_s x m ^ 2 / (2 * omega lp m ^ 2)) (rhs u) u := by
    intro u hu
    have hmu_gt : m < m * u := lt_mul_of_one_lt_right hm_pos hu.1
    have hmu_le : m * u ≤ z₀ := (mul_le_mul_of_nonneg_left hu.2.le hm_pos.le).trans hmrz
    have hth := (hasDerivAt_vBranch_and_thetaBranch_z ib hσs ham hmu_gt hmu_le).2.2
    have hmu_der : HasDerivAt (fun x : ℝ => m * x) m u := by
      simpa using (hasDerivAt_id u).const_mul m
    have hcomp_deriv := (hth.comp u hmu_der).div_const (m ^ 2 * omega lp m ^ 2)
    have heq_f : (fun x => wBranch lp σ_s x m ^ 2 / (2 * omega lp m ^ 2)) =
        fun x => thetaBranch lp σ_s (m * x) m / (m ^ 2 * omega lp m ^ 2) := by
      ext x; dsimp [wBranch, thetaBranch]; field_simp [hm_pos.ne']
    rw [heq_f]
    refine hcomp_deriv.congr_deriv ?_
    dsimp [rhs, wBranch]; field_simp [hm_pos.ne', hωm_pos.ne']
  have hcont_w2 : ContinuousOn (fun x => wBranch lp σ_s x m ^ 2 / (2 * omega lp m ^ 2))
      (Set.Icc 1 r) := (hcont_w.pow 2).div_const _
  have hw1 : wBranch lp σ_s 1 m ^ 2 / (2 * omega lp m ^ 2) = 0 := by
    have : wBranch lp σ_s 1 m = 0 := by
      dsimp [wBranch]; rw [mul_one, vBranch_self_eq_zero, zero_div]
    rw [this]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr1.le hcont_w2 hder hint_r
  rw [hw1, sub_zero] at hftc
  exact hftc.symm

private lemma wBranch_div_ωm_tendsto (ctx : Case1Ctx) (N : ℝ) (hN1 : 1 < N) :
    ∀ σ_s : ℝ, σ_s = 1 ∨ σ_s = -1 → ∀ r ∈ Set.Ioc (1 : ℝ) N,
      Tendsto (fun n => wBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n) / ctx.seq.ωm n) atTop
        (𝓝 (W_case1 ctx.seq.lam0 ctx.seq.ell0 r)) := by
  let cs := ctx.seq
  obtain ⟨M_F, hMF_pos, hMF_ev, hF_lim⟩ := F_DF_bounds_and_limits ctx N hN1.le
  obtain ⟨hGE_ev, _⟩ := G_DG_and_E_limits ctx N hN1.le
  have hw_bd_ev := wBranch_div_ωm_bd ctx N hN1
  let M_w : ℝ := Real.sqrt (3 * ctx.C_F) * N * N ^ (9 / 8 : ℝ)
  have hMw_nn : 0 ≤ M_w := by positivity
  intro σ_s hσs r hr
  have hr1 := hr.1
  have hrN := hr.2
  have hs1 : |σ_s| = 1 := by rcases hσs with rfl | rfl <;> simp
  let rhs_n : ℕ → ℝ → ℝ := fun n u =>
    (cs.lp n).F (cs.m n * u) / (cs.m n * cs.ωm n ^ 2) +
    σ_s * ((cs.lp n).G (cs.m n * u) / cs.ωm n) * (wBranch (cs.lp n) σ_s u (cs.m n) / cs.ωm n)
  have heG1_ev : ∀ᶠ n in atTop, (ctx.ib n).e * N ^ (9 / 8 : ℝ) ≤ 1 :=
    (by simpa using ctx.he0.mul_const (N ^ (9 / 8 : ℝ)) :
      Tendsto (fun n => (ctx.ib n).e * N ^ (9 / 8 : ℝ)) atTop (𝓝 0)).eventually (Iic_mem_nhds one_pos)
  have h_rep_ev : ∀ᶠ n in atTop,
      wBranch (cs.lp n) σ_s r (cs.m n) ^ 2 / (2 * cs.ωm n ^ 2) = ∫ u in (1 : ℝ)..r, rhs_n n u := by
    filter_upwards [hGE_ev] with n ⟨hmN, _, _, _, _⟩
    exact (wBranch_div_ωm_rep (ctx.ib n) hσs (cs.hm_gt n) hr1
      ((mul_le_mul_of_nonneg_left hrN (cs.m_pos n).le).trans hmN.le)).2
  have h_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (rhs_n n) (volume.restrict (Set.uIoc 1 r)) := by
    filter_upwards [hGE_ev] with n ⟨hmN, _, _, _, _⟩
    have hi := (wBranch_div_ωm_rep (ctx.ib n) hσs (cs.hm_gt n) hr1
      ((mul_le_mul_of_nonneg_left hrN (cs.m_pos n).le).trans hmN.le)).1
    rw [Set.uIoc_of_le hr1.le]
    exact hi.1.aestronglyMeasurable
  have h_bound : ∀ᶠ n in atTop, ∀ᵐ u ∂volume, u ∈ Set.uIoc 1 r → ‖rhs_n n u‖ ≤ M_F + M_w := by
    filter_upwards [hMF_ev, hGE_ev, hw_bd_ev, heG1_ev] with n hMF ⟨_, _, _, hG, _⟩ hw_bd heG1
    refine Eventually.of_forall fun u hu => ?_
    rw [Set.uIoc_of_le hr1.le] at hu
    have hu_icc : u ∈ Set.Icc 1 N := ⟨hu.1.le, hu.2.trans hrN⟩
    have hF := (hMF u hu_icc).1
    have hG_le : |(cs.lp n).G (cs.m n * u) / cs.ωm n| ≤ 1 := by
      have h1 := hG u hu_icc
      rw [abs_div, abs_of_pos (cs.ωm_pos n)]
      exact ((div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _))
        (cs.ωm_pos n).le).trans h1).trans heG1
    have hw := hw_bd σ_s hσs u hu_icc
    have h2 : |σ_s * ((cs.lp n).G (cs.m n * u) / cs.ωm n) * (wBranch (cs.lp n) σ_s u (cs.m n) / cs.ωm n)| ≤ M_w := by
      rw [abs_mul, abs_mul, hs1, one_mul, abs_of_nonneg hw.1]
      exact (mul_le_mul hG_le hw.2 hw.1 zero_le_one).trans_eq (one_mul _)
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add hF h2)
  have h_lim : ∀ᵐ u ∂volume, u ∈ Set.uIoc 1 r →
      Tendsto (fun n => rhs_n n u) atTop (𝓝 (f0_case1 cs.lam0 cs.ell0 u)) := by
    refine Eventually.of_forall fun u hu => ?_
    rw [Set.uIoc_of_le hr1.le] at hu
    have hu_ioc : u ∈ Set.Ioc 1 N := ⟨hu.1, hu.2.trans hrN⟩
    have hu_icc : u ∈ Set.Icc 1 N := Set.Ioc_subset_Icc_self hu_ioc
    have hFl := (hF_lim u hu_ioc).1
    have hG0 : Tendsto (fun n => (cs.lp n).G (cs.m n * u) / cs.ωm n) atTop (𝓝 0) := by
      have hbd : ∀ᶠ n in atTop, |(cs.lp n).G (cs.m n * u) / cs.ωm n| ≤ (ctx.ib n).e * N ^ (9 / 8 : ℝ) := by
        filter_upwards [hGE_ev] with n ⟨_, _, _, hG, _⟩
        rw [abs_div, abs_of_pos (cs.ωm_pos n)]
        exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _))
          (cs.ωm_pos n).le).trans (hG u hu_icc)
      have h0 : Tendsto (fun n => (ctx.ib n).e * N ^ (9 / 8 : ℝ)) atTop (𝓝 0) := by
        simpa using ctx.he0.mul_const (N ^ (9 / 8 : ℝ))
      exact bp_tendsto_abs_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds h0 (Eventually.of_forall fun _ => abs_nonneg _) hbd)
    have hprod0 : Tendsto (fun n => σ_s * ((cs.lp n).G (cs.m n * u) / cs.ωm n) *
        (wBranch (cs.lp n) σ_s u (cs.m n) / cs.ωm n)) atTop (𝓝 0) := by
      have hbd : ∀ᶠ n in atTop, |σ_s * ((cs.lp n).G (cs.m n * u) / cs.ωm n) *
          (wBranch (cs.lp n) σ_s u (cs.m n) / cs.ωm n)| ≤
          |(cs.lp n).G (cs.m n * u) / cs.ωm n| * M_w := by
        filter_upwards [hw_bd_ev] with n hbd
        have hw := hbd σ_s hσs u hu_icc
        rw [abs_mul, abs_mul, hs1, one_mul, abs_of_nonneg hw.1]
        exact mul_le_mul_of_nonneg_left hw.2 (abs_nonneg _)
      have h0 : Tendsto (fun n => |(cs.lp n).G (cs.m n * u) / cs.ωm n| * M_w) atTop (𝓝 0) := by
        simpa using hG0.abs.mul_const M_w
      exact bp_tendsto_abs_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds h0 (Eventually.of_forall fun _ => abs_nonneg _) hbd)
    simpa using hFl.add hprod0
  have hdct := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => M_F + M_w)
    h_meas h_bound intervalIntegrable_const h_lim
  rw [f0_case1_integral cs.hlam0_nn cs.hlam0_le cs.hell0_nn cs.hell0_lt hr1.le] at hdct
  have hsq_t : Tendsto (fun n => (wBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n) ^ 2) atTop
      (𝓝 (W_case1 cs.lam0 cs.ell0 r ^ 2)) := by
    have h2 := (hdct.congr' (h_rep_ev.mono fun _ hn => hn.symm)).const_mul 2
    have hmul : (fun n => 2 * (wBranch (cs.lp n) σ_s r (cs.m n) ^ 2 / (2 * cs.ωm n ^ 2))) =
        fun n => (wBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n) ^ 2 := by
      ext n; field_simp [(cs.ωm_pos n).ne']
    rw [hmul, show 2 * (W_case1 cs.lam0 cs.ell0 r ^ 2 / 2) = W_case1 cs.lam0 cs.ell0 r ^ 2 by ring] at h2
    exact h2
  have hrt : Tendsto (fun n => wBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n) atTop
      (𝓝 (Real.sqrt (W_case1 cs.lam0 cs.ell0 r ^ 2))) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_t).congr'
      (hw_bd_ev.mono fun n h => by
        dsimp only [Function.comp_apply]
        exact Real.sqrt_sq (h σ_s hσs r ⟨hr1.le, hrN⟩).1)
  rwa [Real.sqrt_sq (W_case1_pos cs.hlam0_nn cs.hlam0_le cs.hell0_nn cs.hell0_lt hr1).le] at hrt

private lemma UBranch_div_ωm_sq_tendsto (ctx : Case1Ctx) (N : ℝ) (hN1 : 1 < N) :
    ∀ σ_s : ℝ, σ_s = 1 ∨ σ_s = -1 → ∀ r ∈ Set.Ioc (1 : ℝ) N,
      Tendsto (fun n => UBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n) / ctx.seq.ωm n ^ 2) atTop
        (𝓝 (Y_case1 ctx.seq.lam0 ctx.seq.ell0 r)) := by
  let cs := ctx.seq
  obtain ⟨M_F, _, hMF_ev, hDF_lim⟩ := F_DF_bounds_and_limits ctx N hN1.le
  obtain ⟨hGE_ev, hE_lim⟩ := G_DG_and_E_limits ctx N hN1.le
  have hw_bd_ev := wBranch_div_ωm_bd ctx N hN1
  have hw_lim := wBranch_div_ωm_tendsto ctx N hN1
  let M_w : ℝ := Real.sqrt (3 * ctx.C_F) * N * N ^ (9 / 8 : ℝ)
  have hMw_nn : 0 ≤ M_w := by positivity
  intro σ_s hσs r hr
  have hr1 := hr.1
  have hrN := hr.2
  have hs1 : |σ_s| = 1 := by rcases hσs with rfl | rfl <;> simp
  let E_n : ℕ → ℝ → ℝ := fun n u =>
    Real.exp (-σ_s * ∫ x in (cs.m n)..(cs.m n * u), (cs.lp n).G x / vBranch (cs.lp n) σ_s x (cs.m n))
  let urhs_n : ℕ → ℝ → ℝ := fun n u => E_n n u *
    (DF_rescaled (cs.lp n) u (cs.m n) / cs.ωm n ^ 2 +
      σ_s * (DG_rescaled (cs.lp n) u (cs.m n) / cs.ωm n) * (wBranch (cs.lp n) σ_s u (cs.m n) / cs.ωm n))
  have heG1_ev : ∀ᶠ n in atTop, (ctx.ib n).e * N ^ (9 / 8 : ℝ) ≤ 1 :=
    (by simpa using ctx.he0.mul_const (N ^ (9 / 8 : ℝ)) :
      Tendsto (fun n => (ctx.ib n).e * N ^ (9 / 8 : ℝ)) atTop (𝓝 0)).eventually (Iic_mem_nhds one_pos)
  have h_rep_ev : ∀ᶠ n in atTop,
      E_n n r * (UBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n ^ 2) = ∫ u in (1 : ℝ)..r, urhs_n n u := by
    filter_upwards [hGE_ev] with n ⟨hmN, _, _, _, _⟩
    have hm_pos := cs.m_pos n
    have hmr_lt : cs.m n * r < ctx.z₀ := (mul_le_mul_of_nonneg_left hrN hm_pos.le).trans_lt hmN
    have hrep := (UBranch_integral_rep (ctx.ib n) hσs (cs.hm_gt n) hr1 hmr_lt).2
    have h_eq : (fun u => E_n n u * (DF_rescaled (cs.lp n) u (cs.m n) +
        σ_s * DG_rescaled (cs.lp n) u (cs.m n) * wBranch (cs.lp n) σ_s u (cs.m n)) / cs.ωm n ^ 2) =
        urhs_n n := by
      ext u; dsimp [urhs_n, E_n]; field_simp [(cs.ωm_pos n).ne']
    rw [mul_div_assoc', hrep, ← intervalIntegral.integral_div, h_eq]
  have h_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (urhs_n n) (volume.restrict (Set.uIoc 1 r)) := by
    filter_upwards [hGE_ev] with n ⟨hmN, _, _, _, _⟩
    have hm_pos := cs.m_pos n
    have hmr_lt : cs.m n * r < ctx.z₀ := (mul_le_mul_of_nonneg_left hrN hm_pos.le).trans_lt hmN
    have hi := ((UBranch_integral_rep (ctx.ib n) hσs (cs.hm_gt n) hr1 hmr_lt).1).div_const (cs.ωm n ^ 2)
    have h_eq : (fun u => E_n n u * (DF_rescaled (cs.lp n) u (cs.m n) +
        σ_s * DG_rescaled (cs.lp n) u (cs.m n) * wBranch (cs.lp n) σ_s u (cs.m n)) / cs.ωm n ^ 2) =
        urhs_n n := by
      ext u; dsimp [urhs_n, E_n]; field_simp [(cs.ωm_pos n).ne']
    rw [← h_eq, Set.uIoc_of_le hr1.le]; exact hi.1.aestronglyMeasurable
  have h_bound : ∀ᶠ n in atTop, ∀ᵐ u ∂volume, u ∈ Set.uIoc 1 r →
      ‖urhs_n n u‖ ≤ Real.exp 1 * (M_F + M_w) := by
    filter_upwards [hMF_ev, hGE_ev, hw_bd_ev, heG1_ev] with n hMF ⟨_, _, _, hDG, hE⟩ hw_bd heG1
    refine Eventually.of_forall fun u hu => ?_
    rw [Set.uIoc_of_le hr1.le] at hu
    have hu_ioc : u ∈ Set.Ioc 1 N := ⟨hu.1, hu.2.trans hrN⟩
    have hu_icc : u ∈ Set.Icc 1 N := Set.Ioc_subset_Icc_self hu_ioc
    have hDF := (hMF u hu_icc).2
    have hDG_le : |DG_rescaled (cs.lp n) u (cs.m n) / cs.ωm n| ≤ 1 := by
      have h1 := hDG u hu_icc
      rw [abs_div, abs_of_pos (cs.ωm_pos n)]
      exact ((div_le_div_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _))
        (cs.ωm_pos n).le).trans h1).trans heG1
    have hw := hw_bd σ_s hσs u hu_icc
    have h2 : |σ_s * (DG_rescaled (cs.lp n) u (cs.m n) / cs.ωm n) *
        (wBranch (cs.lp n) σ_s u (cs.m n) / cs.ωm n)| ≤ M_w := by
      rw [abs_mul, abs_mul, hs1, one_mul, abs_of_nonneg hw.1]
      exact (mul_le_mul hDG_le hw.2 hw.1 zero_le_one).trans_eq (one_mul _)
    have hE_le : |E_n n u| ≤ Real.exp 1 := by
      rw [abs_of_pos (Real.exp_pos _)]; exact (hE σ_s hσs u hu_ioc).1
    rw [Real.norm_eq_abs]
    dsimp [urhs_n]
    rw [abs_mul]
    exact mul_le_mul hE_le ((abs_add_le _ _).trans (add_le_add hDF h2)) (abs_nonneg _) (Real.exp_pos 1).le
  have h_lim : ∀ᵐ u ∂volume, u ∈ Set.uIoc 1 r →
      Tendsto (fun n => urhs_n n u) atTop (𝓝 (f1_case1 cs.lam0 cs.ell0 u)) := by
    refine Eventually.of_forall fun u hu => ?_
    rw [Set.uIoc_of_le hr1.le] at hu
    have hu_ioc : u ∈ Set.Ioc 1 N := ⟨hu.1, hu.2.trans hrN⟩
    have hu_icc : u ∈ Set.Icc 1 N := Set.Ioc_subset_Icc_self hu_ioc
    have hEl := hE_lim u hu_ioc σ_s hσs
    have hDFl := (hDF_lim u hu_ioc).2
    have hDG0 : Tendsto (fun n => DG_rescaled (cs.lp n) u (cs.m n) / cs.ωm n) atTop (𝓝 0) := by
      have hbd : ∀ᶠ n in atTop, |DG_rescaled (cs.lp n) u (cs.m n) / cs.ωm n| ≤ (ctx.ib n).e * N ^ (9 / 8 : ℝ) := by
        filter_upwards [hGE_ev] with n ⟨_, _, _, hG, _⟩
        rw [abs_div, abs_of_pos (cs.ωm_pos n)]
        exact (div_le_div_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _))
          (cs.ωm_pos n).le).trans (hG u hu_icc)
      have h0 : Tendsto (fun n => (ctx.ib n).e * N ^ (9 / 8 : ℝ)) atTop (𝓝 0) := by
        simpa using ctx.he0.mul_const (N ^ (9 / 8 : ℝ))
      exact bp_tendsto_abs_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds h0 (Eventually.of_forall fun _ => abs_nonneg _) hbd)
    have hprod0 : Tendsto (fun n => σ_s * (DG_rescaled (cs.lp n) u (cs.m n) / cs.ωm n) *
        (wBranch (cs.lp n) σ_s u (cs.m n) / cs.ωm n)) atTop (𝓝 0) := by
      simpa using (hDG0.const_mul σ_s).mul (hw_lim σ_s hσs u hu_ioc)
    simpa [urhs_n, E_n] using hEl.mul (hDFl.add hprod0)
  have hdct := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ => Real.exp 1 * (M_F + M_w)) h_meas h_bound intervalIntegrable_const h_lim
  rw [f1_case1_integral hr1.le] at hdct
  have hEU := hdct.congr' (h_rep_ev.mono fun _ hn => hn.symm)
  have hEr := hE_lim r hr σ_s hσs
  have hdiv : Tendsto (fun n => (E_n n r * (UBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n ^ 2)) / E_n n r)
      atTop (𝓝 (Y_case1 cs.lam0 cs.ell0 r / 1)) := hEU.div hEr one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr fun n => mul_div_cancel_left₀ _ (Real.exp_pos _).ne'

private lemma case1_trunc_unif_bounds (ctx : Case1Ctx) (N : ℝ) (hN1 : 1 < N) :
    let c_w := Real.sqrt (ctx.c_F / 512) * Real.sqrt ((1 - ctx.seq.ell0) / 2)
    let C_U := (Real.exp (1 / 2 : ℝ) * Real.sqrt (N / ((1 - ctx.seq.ell0) / 2)) *
      (N * (2 * ctx.C_F + Real.sqrt (ctx.c_F / 512) / 8 * Real.sqrt (3 * ctx.C_F)))) /
      ((ctx.c_F / 512) * ((1 - ctx.seq.ell0) / 2))
    0 < c_w ∧ 0 ≤ C_U ∧
    ∀ᶠ n in atTop,
      (∀ σ_s : ℝ, σ_s = 1 ∨ σ_s = -1 → ∀ r ∈ Set.Ioc (1 : ℝ) N,
        c_w * Real.sqrt (r - 1) ≤ wBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n) / ctx.seq.ωm n ∧
        |UBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n) / wBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n) ^ 2| ≤ C_U) := by
  dsimp only
  let cs := ctx.seq
  have hcell_pos : 0 < (1 - cs.ell0) / 2 := half_pos (sub_pos.2 cs.hell0_lt)
  have hc_w : 0 < Real.sqrt (ctx.c_F / 512) * Real.sqrt ((1 - cs.ell0) / 2) :=
    mul_pos (Real.sqrt_pos.2 (div_pos ctx.hcF_pos (by norm_num))) (Real.sqrt_pos.2 hcell_pos)
  have hCU : 0 ≤ (Real.exp (1 / 2 : ℝ) * Real.sqrt (N / ((1 - cs.ell0) / 2)) *
      (N * (2 * ctx.C_F + Real.sqrt (ctx.c_F / 512) / 8 * Real.sqrt (3 * ctx.C_F)))) /
      ((ctx.c_F / 512) * ((1 - cs.ell0) / 2)) :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
      (mul_nonneg (zero_le_one.trans hN1.le) (add_nonneg (mul_nonneg zero_le_two ctx.hCF_pos.le)
        (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) (Real.sqrt_nonneg _)))))
      (mul_nonneg (div_nonneg ctx.hcF_pos.le (by norm_num)) hcell_pos.le)
  refine ⟨hc_w, hCU, ?_⟩
  obtain ⟨hGE_ev, _⟩ := G_DG_and_E_limits ctx N hN1.le
  filter_upwards [hGE_ev] with n ⟨hmN, he_bd, hca, _, _⟩ σ_s hσs r hr
  have hr1 : 1 < r := hr.1
  have hrN : r ≤ N := hr.2
  have hm_pos := cs.m_pos n
  have hmr_lt : cs.m n * r < ctx.z₀ := (mul_le_mul_of_nonneg_left hrN hm_pos.le).trans_lt hmN
  have hω_le : cs.ωm n ≤ omega (cs.lp n) (cs.m n * r) :=
    (omega_mul_le hm_pos hr1.le hrN (ctx.ib n).hk_hi).1
  have hω_pos : 0 < omega (cs.lp n) (cs.m n * r) := bp_omega_pos (mul_pos hm_pos (zero_lt_one.trans hr1))
  have hw_lo := (wBranch_asymptotic (ctx.ib n) hσs (cs.hm_gt n) hr1 hmr_lt.le).1
  rw [ctx.hcF_eq n] at hw_lo
  have hrma_ge : (1 - cs.ell0) / 2 ≤ r - cs.a n / cs.m n := by linarith
  have hw_lo' : Real.sqrt (ctx.c_F / 512) * Real.sqrt ((1 - cs.ell0) / 2) * Real.sqrt (r - 1) * cs.ωm n ≤
      wBranch (cs.lp n) σ_s r (cs.m n) := by
    have hrt : Real.sqrt ((1 - cs.ell0) / 2) * Real.sqrt (r - 1) ≤ Real.sqrt ((r - 1) * (r - cs.a n / cs.m n)) := by
      rw [← Real.sqrt_mul hcell_pos.le, mul_comm ((1 - cs.ell0) / 2)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hrma_ge (sub_nonneg.2 hr1.le))
    calc Real.sqrt (ctx.c_F / 512) * Real.sqrt ((1 - cs.ell0) / 2) * Real.sqrt (r - 1) * cs.ωm n
        = Real.sqrt (ctx.c_F / 512) * (Real.sqrt ((1 - cs.ell0) / 2) * Real.sqrt (r - 1)) * cs.ωm n := by ring
      _ ≤ Real.sqrt (ctx.c_F / 512) * Real.sqrt ((r - 1) * (r - cs.a n / cs.m n)) * omega (cs.lp n) (cs.m n * r) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)) hω_le
            (cs.ωm_pos n).le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ ≤ wBranch (cs.lp n) σ_s r (cs.m n) := hw_lo
  have h1 : Real.sqrt (ctx.c_F / 512) * Real.sqrt ((1 - cs.ell0) / 2) * Real.sqrt (r - 1) ≤
      wBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n :=
    (le_div_iff₀ (cs.ωm_pos n)).2 hw_lo'
  refine ⟨h1, ?_⟩
  have hU_hi := UBranch_bound (ctx.ib n) hσs (by rw [ctx.hcF_eq n]; exact he_bd) (cs.hm_gt n) hr1 hmr_lt
  rw [ctx.hCF_eq n] at hU_hi
  have hbase_nn : 0 ≤ Real.sqrt (ctx.c_F / 512) * Real.sqrt ((1 - cs.ell0) / 2) * Real.sqrt (r - 1) *
      omega (cs.lp n) (cs.m n * r) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hω_pos.le
  have hw_den_lo : (ctx.c_F / 512) * ((1 - cs.ell0) / 2) * (r - 1) * omega (cs.lp n) (cs.m n * r) ^ 2 ≤
      wBranch (cs.lp n) σ_s r (cs.m n) ^ 2 := by
    have hbase : Real.sqrt (ctx.c_F / 512) * Real.sqrt ((1 - cs.ell0) / 2) * Real.sqrt (r - 1) *
        omega (cs.lp n) (cs.m n * r) ≤ wBranch (cs.lp n) σ_s r (cs.m n) := by
      have hrt : Real.sqrt ((1 - cs.ell0) / 2) * Real.sqrt (r - 1) ≤ Real.sqrt ((r - 1) * (r - cs.a n / cs.m n)) := by
        rw [← Real.sqrt_mul hcell_pos.le, mul_comm ((1 - cs.ell0) / 2)]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hrma_ge (sub_nonneg.2 hr1.le))
      calc Real.sqrt (ctx.c_F / 512) * Real.sqrt ((1 - cs.ell0) / 2) * Real.sqrt (r - 1) * omega (cs.lp n) (cs.m n * r)
          = Real.sqrt (ctx.c_F / 512) * (Real.sqrt ((1 - cs.ell0) / 2) * Real.sqrt (r - 1)) * omega (cs.lp n) (cs.m n * r) := by ring
        _ ≤ Real.sqrt (ctx.c_F / 512) * Real.sqrt ((r - 1) * (r - cs.a n / cs.m n)) * omega (cs.lp n) (cs.m n * r) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)) hω_pos.le
        _ ≤ wBranch (cs.lp n) σ_s r (cs.m n) := hw_lo
    have hsq := pow_le_pow_left₀ hbase_nn hbase 2
    have hsq_eq : (Real.sqrt (ctx.c_F / 512) * Real.sqrt ((1 - cs.ell0) / 2) * Real.sqrt (r - 1) *
        omega (cs.lp n) (cs.m n * r)) ^ 2 =
        (ctx.c_F / 512) * ((1 - cs.ell0) / 2) * (r - 1) * omega (cs.lp n) (cs.m n * r) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg ctx.hcF_pos.le (by norm_num)),
        Real.sq_sqrt hcell_pos.le, Real.sq_sqrt (sub_nonneg.2 hr1.le)]
    exact hsq_eq.symm.trans_le hsq
  have hden_pos : 0 < (ctx.c_F / 512) * ((1 - cs.ell0) / 2) * (r - 1) * omega (cs.lp n) (cs.m n * r) ^ 2 :=
    mul_pos (mul_pos (mul_pos (div_pos ctx.hcF_pos (by norm_num)) hcell_pos) (sub_pos.2 hr1)) (pow_pos hω_pos 2)
  have hratio_le : (cs.m n * r - cs.a n) / (cs.m n - cs.a n) ≤ N / ((1 - cs.ell0) / 2) := by
    have heq : (cs.m n * r - cs.a n) / (cs.m n - cs.a n) =
        (r - cs.a n / cs.m n) / (1 - cs.a n / cs.m n) := by field_simp [hm_pos.ne']
    rw [heq]
    exact div_le_div₀ (by linarith [hr1]) (by linarith [cs.a_nn n, div_nonneg (cs.a_nn n) hm_pos.le]) hcell_pos hca
  have hlin_le : 2 * r * ctx.C_F + (ctx.ib n).e * Real.sqrt (3 * ctx.C_F) * r ≤
      N * (2 * ctx.C_F + Real.sqrt (ctx.c_F / 512) / 8 * Real.sqrt (3 * ctx.C_F)) := by
    have hlin1 : 2 * r * ctx.C_F + (ctx.ib n).e * Real.sqrt (3 * ctx.C_F) * r =
        r * (2 * ctx.C_F + (ctx.ib n).e * Real.sqrt (3 * ctx.C_F)) := by ring
    rw [hlin1]
    exact mul_le_mul hrN (by gcongr)
      (add_nonneg (mul_nonneg zero_le_two ctx.hCF_pos.le) (mul_nonneg (ctx.ib n).he_nn (Real.sqrt_nonneg _)))
      (zero_le_one.trans hN1.le)
  have hw2_pos : 0 < wBranch (cs.lp n) σ_s r (cs.m n) ^ 2 :=
    pow_pos (wBranch_pos (ctx.ib n) hσs (cs.hm_gt n) hr1 hmr_lt.le) 2
  rw [abs_div, abs_of_pos hw2_pos]
  have hnum_nn : 0 ≤ Real.exp (1 / 2 : ℝ) * Real.sqrt (N / ((1 - cs.ell0) / 2)) * (r - 1) *
      (N * (2 * ctx.C_F + Real.sqrt (ctx.c_F / 512) / 8 * Real.sqrt (3 * ctx.C_F))) *
      omega (cs.lp n) (cs.m n * r) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (sub_nonneg.2 hr1.le))
      (mul_nonneg (zero_le_one.trans hN1.le) (add_nonneg (mul_nonneg zero_le_two ctx.hCF_pos.le)
        (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) (Real.sqrt_nonneg _))))) (sq_nonneg _)
  have hnum_le : |UBranch (cs.lp n) σ_s r (cs.m n)| ≤
      Real.exp (1 / 2 : ℝ) * Real.sqrt (N / ((1 - cs.ell0) / 2)) * (r - 1) *
        (N * (2 * ctx.C_F + Real.sqrt (ctx.c_F / 512) / 8 * Real.sqrt (3 * ctx.C_F))) *
        omega (cs.lp n) (cs.m n * r) ^ 2 := by
    have hrt_le := Real.sqrt_le_sqrt hratio_le
    have ha : Real.exp (1 / 2 : ℝ) * Real.sqrt ((cs.m n * r - cs.a n) / (cs.m n - cs.a n)) * (r - 1) ≤
        Real.exp (1 / 2 : ℝ) * Real.sqrt (N / ((1 - cs.ell0) / 2)) * (r - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt_le (Real.exp_pos _).le) (sub_nonneg.2 hr1.le)
    have hlin_nn : 0 ≤ 2 * r * ctx.C_F + (ctx.ib n).e * Real.sqrt (3 * ctx.C_F) * r :=
      add_nonneg (mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans hr1.le)) ctx.hCF_pos.le)
        (mul_nonneg (mul_nonneg (ctx.ib n).he_nn (Real.sqrt_nonneg _)) (zero_le_one.trans hr1.le))
    have hha_nn : 0 ≤ Real.exp (1 / 2 : ℝ) * Real.sqrt (N / ((1 - cs.ell0) / 2)) * (r - 1) :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (sub_nonneg.2 hr1.le)
    exact hU_hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul ha hlin_le hlin_nn hha_nn) (sq_nonneg _))
  calc |UBranch (cs.lp n) σ_s r (cs.m n)| / wBranch (cs.lp n) σ_s r (cs.m n) ^ 2
      ≤ (Real.exp (1 / 2 : ℝ) * Real.sqrt (N / ((1 - cs.ell0) / 2)) * (r - 1) *
          (N * (2 * ctx.C_F + Real.sqrt (ctx.c_F / 512) / 8 * Real.sqrt (3 * ctx.C_F))) *
          omega (cs.lp n) (cs.m n * r) ^ 2) /
          ((ctx.c_F / 512) * ((1 - cs.ell0) / 2) * (r - 1) * omega (cs.lp n) (cs.m n * r) ^ 2) :=
        div_le_div₀ hnum_nn hnum_le hden_pos hw_den_lo
    _ = _ := by
        dsimp [cs]
        set u := r - 1
        set v := omega (ctx.seq.lp n) (ctx.seq.m n * r) ^ 2
        have hu : u ≠ 0 := (sub_pos.2 hr1).ne'
        have hv : v ≠ 0 := (pow_pos hω_pos 2).ne'
        field_simp [hu, hv]

private lemma case1_trunc_T_pt_eq (ctx : Case1Ctx) (n : ℕ) (i : ℤ) (σ_s r : ℝ) (hr0 : 0 < r) :
    let cs := ctx.seq
    cs.ωm n * cs.Q n ^ (-(i : ℝ)) *
      ((cs.m n * r) ^ ((cs.lp n).k * (i : ℝ)) / wBranch (cs.lp n) σ_s r (cs.m n)) =
    r ^ ((cs.lp n).k * (i : ℝ)) / (wBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n) := by
  dsimp only
  have hm_pos := ctx.seq.m_pos n
  have hQ_eq : ctx.seq.Q n ^ (-(i : ℝ)) = (ctx.seq.m n ^ (ctx.seq.lp n).k) ^ (-(i : ℝ)) := rfl
  have hmr_split : (ctx.seq.m n * r) ^ ((ctx.seq.lp n).k * (i : ℝ)) =
      ctx.seq.m n ^ ((ctx.seq.lp n).k * (i : ℝ)) * r ^ ((ctx.seq.lp n).k * (i : ℝ)) :=
    Real.mul_rpow hm_pos.le hr0.le
  have hm_pow : ctx.seq.m n ^ (-(ctx.seq.lp n).k * (i : ℝ)) * ctx.seq.m n ^ ((ctx.seq.lp n).k * (i : ℝ)) = 1 := by
    rw [← Real.rpow_add hm_pos]; simp
  rw [hQ_eq, ← Real.rpow_mul hm_pos.le, show (ctx.seq.lp n).k * -(i : ℝ) = -(ctx.seq.lp n).k * (i : ℝ) by ring,
    hmr_split]
  calc ctx.seq.ωm n * ctx.seq.m n ^ (-(ctx.seq.lp n).k * (i : ℝ)) *
        (ctx.seq.m n ^ ((ctx.seq.lp n).k * (i : ℝ)) * r ^ ((ctx.seq.lp n).k * (i : ℝ)) /
          wBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n))
      = ctx.seq.ωm n * ((ctx.seq.m n ^ (-(ctx.seq.lp n).k * (i : ℝ)) * ctx.seq.m n ^ ((ctx.seq.lp n).k * (i : ℝ))) *
          r ^ ((ctx.seq.lp n).k * (i : ℝ)) / wBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n)) := by ring
    _ = ctx.seq.ωm n * r ^ ((ctx.seq.lp n).k * (i : ℝ)) / wBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n) := by
        rw [hm_pow, one_mul]; ring
    _ = r ^ ((ctx.seq.lp n).k * (i : ℝ)) / (wBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n) / ctx.seq.ωm n) := by
        rw [div_div_eq_mul_div, mul_comm]

private lemma case1_trunc_dT_pt_eq (ctx : Case1Ctx) (n : ℕ) (i : ℤ) (σ_s r : ℝ) (hr0 : 0 < r) :
    let cs := ctx.seq
    cs.ωm n * cs.Q n ^ (-(i : ℝ)) * cs.m n *
      (((cs.m n * r) ^ ((cs.lp n).k * (i : ℝ)) / (cs.m n * wBranch (cs.lp n) σ_s r (cs.m n))) *
        ((cs.lp n).k * (i : ℝ) - UBranch (cs.lp n) σ_s r (cs.m n) / wBranch (cs.lp n) σ_s r (cs.m n) ^ 2)) =
    (r ^ ((cs.lp n).k * (i : ℝ)) / (wBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n)) *
      ((cs.lp n).k * (i : ℝ) - UBranch (cs.lp n) σ_s r (cs.m n) / wBranch (cs.lp n) σ_s r (cs.m n) ^ 2) := by
  dsimp only
  have hm_pos := ctx.seq.m_pos n
  have h1 := case1_trunc_T_pt_eq ctx n i σ_s r hr0
  have hm_ne : ctx.seq.m n ≠ 0 := hm_pos.ne'
  calc ctx.seq.ωm n * ctx.seq.Q n ^ (-(i : ℝ)) * ctx.seq.m n *
        (((ctx.seq.m n * r) ^ ((ctx.seq.lp n).k * (i : ℝ)) / (ctx.seq.m n * wBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n))) *
          ((ctx.seq.lp n).k * (i : ℝ) - UBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n) / wBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n) ^ 2))
      = (ctx.seq.m n / ctx.seq.m n) * (ctx.seq.ωm n * ctx.seq.Q n ^ (-(i : ℝ)) *
          ((ctx.seq.m n * r) ^ ((ctx.seq.lp n).k * (i : ℝ)) / wBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n))) *
          ((ctx.seq.lp n).k * (i : ℝ) - UBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n) / wBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n) ^ 2) := by
        ring
    _ = _ := by rw [div_self hm_ne, one_mul, h1]

private lemma case1_rpow_ki_bound {k : ℝ} {i : ℤ} {r N : ℝ}
    (hk0 : 0 ≤ k) (hk9 : k ≤ 9 / 4) (hi : i = -1 ∨ i = 0 ∨ i = 1)
    (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    |r ^ (k * (i : ℝ))| ≤ N ^ (9 / 4 : ℝ) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hN1 : 1 ≤ N := hr1.trans hrN
  rw [abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
  rcases hi with rfl | rfl | rfl
  · simp only [Int.cast_neg, Int.cast_one, mul_neg_one]
    have h1 : r ^ (-k) ≤ 1 := by
      rw [Real.rpow_neg hr0.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hr1 hk0)
    exact h1.trans (Real.one_le_rpow hN1 (by norm_num))
  · simp only [Int.cast_zero, mul_zero, Real.rpow_zero]
    exact Real.one_le_rpow hN1 (by norm_num)
  · simp only [Int.cast_one, mul_one]
    exact (Real.rpow_le_rpow hr0.le hrN hk0).trans (Real.rpow_le_rpow_of_exponent_le hN1 hk9)

private lemma trunc_limits_branch (ctx : Case1Ctx) (N : ℝ) (hN1 : 1 < N)
    (i : ℤ) (hi : i = -1 ∨ i = 0 ∨ i = 1) (σ_s : ℝ) (hσs : σ_s = 1 ∨ σ_s = -1) :
    Tendsto (fun n => ctx.seq.ωm n * ctx.seq.Q n ^ (-(i : ℝ)) *
      ∫ r in (1 : ℝ)..N, (ctx.seq.m n * r) ^ ((ctx.seq.lp n).k * (i : ℝ)) /
        wBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n)) atTop
      (𝓝 (∫ r in (1 : ℝ)..N, r ^ (2 * (i : ℝ)) / W_case1 ctx.seq.lam0 ctx.seq.ell0 r)) := by
  let cs := ctx.seq
  obtain ⟨hc_w, _, hbw_ev⟩ := case1_trunc_unif_bounds ctx N hN1
  let c_w := Real.sqrt (ctx.c_F / 512) * Real.sqrt ((1 - ctx.seq.ell0) / 2)
  obtain ⟨hGE_ev, _⟩ := G_DG_and_E_limits ctx N hN1.le
  have hw_lim := wBranch_div_ωm_tendsto ctx N hN1 σ_s hσs
  let F_n : ℕ → ℝ → ℝ := fun n r =>
    r ^ ((cs.lp n).k * (i : ℝ)) / (wBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n)
  let F_lim : ℝ → ℝ := fun r => r ^ (2 * (i : ℝ)) / W_case1 cs.lam0 cs.ell0 r
  have h_eq_ev : ∀ᶠ n in atTop, ctx.seq.ωm n * ctx.seq.Q n ^ (-(i : ℝ)) *
      (∫ r in (1 : ℝ)..N, (cs.m n * r) ^ ((cs.lp n).k * (i : ℝ)) /
        wBranch (cs.lp n) σ_s r (cs.m n)) = ∫ r in (1 : ℝ)..N, F_n n r := by
    filter_upwards [hGE_ev] with n _
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hN1.le]
    exact Eventually.of_forall fun r hr => case1_trunc_T_pt_eq ctx n i σ_s r (zero_lt_one.trans hr.1)
  have h_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (F_n n) (volume.restrict (Set.uIoc 1 N)) := by
    filter_upwards [hGE_ev] with n ⟨hmN, _, _, _, _⟩
    have hint0 := (inv_wBranch_intervalIntegrable (ctx.ib n) hσs (cs.hm_gt n) hN1 hmN.le i).const_mul
      (cs.ωm n * cs.Q n ^ (-(i : ℝ)))
    have h_ae : (fun r => cs.ωm n * cs.Q n ^ (-(i : ℝ)) *
        ((cs.m n * r) ^ ((cs.lp n).k * (i : ℝ)) / wBranch (cs.lp n) σ_s r (cs.m n))) =ᵐ[volume.restrict (Set.uIoc 1 N)]
        F_n n := by
      rw [Set.uIoc_of_le hN1.le]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
        case1_trunc_T_pt_eq ctx n i σ_s r (zero_lt_one.trans hr.1)
    rw [Set.uIoc_of_le hN1.le] at h_ae ⊢
    exact hint0.1.aestronglyMeasurable.congr h_ae
  have h_bound : ∀ᶠ n in atTop, ∀ᵐ r ∂volume, r ∈ Set.uIoc 1 N →
      ‖F_n n r‖ ≤ (N ^ (9 / 4 : ℝ) / c_w) * (r - 1) ^ (-1 / 2 : ℝ) := by
    filter_upwards [hbw_ev] with n hbw
    refine Eventually.of_forall fun r hr => ?_
    rw [Set.uIoc_of_le hN1.le] at hr
    have hr1 : 1 < r := hr.1
    have hw_lo := (hbw σ_s hσs r hr).1
    have hden_pos : 0 < c_w * Real.sqrt (r - 1) := mul_pos hc_w (Real.sqrt_pos.2 (sub_pos.2 hr1))
    have hw_pos : 0 < wBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n := hden_pos.trans_le hw_lo
    have hrk_bd := case1_rpow_ki_bound (cs.lp n).hk_pos.le (ctx.ib n).hk_hi hi hr1.le hr.2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hw_pos]
    calc |r ^ ((cs.lp n).k * (i : ℝ))| / (wBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n)
        ≤ N ^ (9 / 4 : ℝ) / (c_w * Real.sqrt (r - 1)) :=
          div_le_div₀ (by positivity) hrk_bd hden_pos hw_lo
      _ = (N ^ (9 / 4 : ℝ) / c_w) * (r - 1) ^ (-1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
            Real.rpow_neg (sub_pos.2 hr1).le]; ring
  have h_lim : ∀ᵐ r ∂volume, r ∈ Set.uIoc 1 N → Tendsto (fun n => F_n n r) atTop (𝓝 (F_lim r)) := by
    refine Eventually.of_forall fun r hr => ?_
    rw [Set.uIoc_of_le hN1.le] at hr
    have hr0 : 0 < r := zero_lt_one.trans hr.1
    have hk_t : Tendsto (fun n => (cs.lp n).k * (i : ℝ)) atTop (𝓝 (2 * (i : ℝ))) := by
      simpa [Case1Seq.lp, wellLienard] using cs.p_comps_tendsto.1.mul_const (i : ℝ)
    have hrpow_t : Tendsto (fun n => r ^ ((cs.lp n).k * (i : ℝ))) atTop (𝓝 (r ^ (2 * (i : ℝ)))) :=
      tendsto_const_nhds.rpow hk_t (Or.inl hr0.ne')
    have hW_pos := W_case1_pos cs.hlam0_nn cs.hlam0_le cs.hell0_nn cs.hell0_lt hr.1
    exact hrpow_t.div (hw_lim r hr) hW_pos.ne'
  have hdct := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun r => (N ^ (9 / 4 : ℝ) / c_w) * (r - 1) ^ (-1 / 2 : ℝ))
    h_meas h_bound (rpow_sub_one_half_integrable _ N) h_lim
  exact hdct.congr' (h_eq_ev.mono fun _ hn => hn.symm)

private lemma trunc_limits_dbranch (ctx : Case1Ctx) (N : ℝ) (hN1 : 1 < N)
    (i : ℤ) (hi : i = -1 ∨ i = 0 ∨ i = 1) (σ_s : ℝ) (hσs : σ_s = 1 ∨ σ_s = -1) :
    Tendsto (fun n => ctx.seq.ωm n * ctx.seq.Q n ^ (-(i : ℝ)) *
      (ctx.seq.m n * ∫ r in (1 : ℝ)..N,
        ((ctx.seq.m n * r) ^ ((ctx.seq.lp n).k * (i : ℝ)) / (ctx.seq.m n * wBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n))) *
        ((ctx.seq.lp n).k * (i : ℝ) - UBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n) /
          wBranch (ctx.seq.lp n) σ_s r (ctx.seq.m n) ^ 2))) atTop
      (𝓝 (∫ r in (1 : ℝ)..N,
        (r ^ (2 * (i : ℝ)) / W_case1 ctx.seq.lam0 ctx.seq.ell0 r) *
          (2 * (i : ℝ) - ell_case1 ctx.seq.lam0 ctx.seq.ell0 r))) := by
  let cs := ctx.seq
  obtain ⟨hc_w, hCU, hbw_ev⟩ := case1_trunc_unif_bounds ctx N hN1
  let c_w := Real.sqrt (ctx.c_F / 512) * Real.sqrt ((1 - ctx.seq.ell0) / 2)
  let C_U := (Real.exp (1 / 2 : ℝ) * Real.sqrt (N / ((1 - ctx.seq.ell0) / 2)) *
    (N * (2 * ctx.C_F + Real.sqrt (ctx.c_F / 512) / 8 * Real.sqrt (3 * ctx.C_F)))) /
    ((ctx.c_F / 512) * ((1 - ctx.seq.ell0) / 2))
  obtain ⟨hGE_ev, _⟩ := G_DG_and_E_limits ctx N hN1.le
  have hw_lim := wBranch_div_ωm_tendsto ctx N hN1 σ_s hσs
  have hU_lim := UBranch_div_ωm_sq_tendsto ctx N hN1 σ_s hσs
  let G_n : ℕ → ℝ → ℝ := fun n r =>
    (r ^ ((cs.lp n).k * (i : ℝ)) / (wBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n)) *
      ((cs.lp n).k * (i : ℝ) - UBranch (cs.lp n) σ_s r (cs.m n) / wBranch (cs.lp n) σ_s r (cs.m n) ^ 2)
  let G_lim : ℝ → ℝ := fun r =>
    (r ^ (2 * (i : ℝ)) / W_case1 cs.lam0 cs.ell0 r) * (2 * (i : ℝ) - ell_case1 cs.lam0 cs.ell0 r)
  have h_eq_ev : ∀ᶠ n in atTop, cs.ωm n * cs.Q n ^ (-(i : ℝ)) *
      (cs.m n * ∫ r in (1 : ℝ)..N,
        ((cs.m n * r) ^ ((cs.lp n).k * (i : ℝ)) / (cs.m n * wBranch (cs.lp n) σ_s r (cs.m n))) *
        ((cs.lp n).k * (i : ℝ) - UBranch (cs.lp n) σ_s r (cs.m n) / wBranch (cs.lp n) σ_s r (cs.m n) ^ 2)) =
      ∫ r in (1 : ℝ)..N, G_n n r := by
    filter_upwards [hGE_ev] with n _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hN1.le]
    exact Eventually.of_forall fun r hr => by
      rw [← mul_assoc]
      exact case1_trunc_dT_pt_eq ctx n i σ_s r (zero_lt_one.trans hr.1)
  have h_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (G_n n) (volume.restrict (Set.uIoc 1 N)) := by
    filter_upwards [hGE_ev] with n ⟨hmN, he_bd, _, _, _⟩
    have he_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by rw [ctx.hcF_eq n]; exact he_bd
    have hti := hasDerivAt_T_int_case1 (ctx.ib n) he_bd' (cs.hm_gt n) hN1 hmN i
    have hint_sigma : IntervalIntegrable (fun r =>
        ((cs.m n * r) ^ ((cs.lp n).k * (i : ℝ)) / (cs.m n * wBranch (cs.lp n) σ_s r (cs.m n))) *
          ((cs.lp n).k * (i : ℝ) - UBranch (cs.lp n) σ_s r (cs.m n) / wBranch (cs.lp n) σ_s r (cs.m n) ^ 2))
        volume 1 N := by
      rcases hσs with rfl | rfl; exact hti.1; exact hti.2.1
    have hint_raw := hint_sigma.const_mul (cs.ωm n * cs.Q n ^ (-(i : ℝ)) * cs.m n)
    have h_ae : (fun r => cs.ωm n * cs.Q n ^ (-(i : ℝ)) * cs.m n *
        (((cs.m n * r) ^ ((cs.lp n).k * (i : ℝ)) / (cs.m n * wBranch (cs.lp n) σ_s r (cs.m n))) *
          ((cs.lp n).k * (i : ℝ) - UBranch (cs.lp n) σ_s r (cs.m n) / wBranch (cs.lp n) σ_s r (cs.m n) ^ 2)))
        =ᵐ[volume.restrict (Set.uIoc 1 N)] G_n n := by
      rw [Set.uIoc_of_le hN1.le]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
        case1_trunc_dT_pt_eq ctx n i σ_s r (zero_lt_one.trans hr.1)
    rw [Set.uIoc_of_le hN1.le] at h_ae ⊢
    exact hint_raw.1.aestronglyMeasurable.congr h_ae
  have h_bound : ∀ᶠ n in atTop, ∀ᵐ r ∂volume, r ∈ Set.uIoc 1 N →
      ‖G_n n r‖ ≤ ((N ^ (9 / 4 : ℝ) / c_w) * (9 / 4 + C_U)) * (r - 1) ^ (-1 / 2 : ℝ) := by
    filter_upwards [hbw_ev] with n hbw
    refine Eventually.of_forall fun r hr => ?_
    rw [Set.uIoc_of_le hN1.le] at hr
    have hr1 : 1 < r := hr.1
    obtain ⟨hw_lo, hU_hi⟩ := hbw σ_s hσs r hr
    have hden_pos : 0 < c_w * Real.sqrt (r - 1) := mul_pos hc_w (Real.sqrt_pos.2 (sub_pos.2 hr1))
    have hw_pos : 0 < wBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n := hden_pos.trans_le hw_lo
    have hrk_bd := case1_rpow_ki_bound (cs.lp n).hk_pos.le (ctx.ib n).hk_hi hi hr1.le hr.2
    have hfac1 : |r ^ ((cs.lp n).k * (i : ℝ)) / (wBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n)| ≤
        (N ^ (9 / 4 : ℝ) / c_w) * (r - 1) ^ (-1 / 2 : ℝ) := by
      rw [abs_div, abs_of_pos hw_pos]
      calc |r ^ ((cs.lp n).k * (i : ℝ))| / (wBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n)
          ≤ N ^ (9 / 4 : ℝ) / (c_w * Real.sqrt (r - 1)) := div_le_div₀ (by positivity) hrk_bd hden_pos hw_lo
        _ = (N ^ (9 / 4 : ℝ) / c_w) * (r - 1) ^ (-1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (sub_pos.2 hr1).le]; ring
    have hki_bd : |(cs.lp n).k * (i : ℝ)| ≤ 9 / 4 := by
      have hi1 : |(i : ℝ)| ≤ 1 := by rcases hi with rfl | rfl | rfl <;> norm_num
      rw [abs_mul, abs_of_pos (cs.lp n).hk_pos]
      exact (mul_le_mul (ctx.ib n).hk_hi hi1 (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
    have hfac2 : |(cs.lp n).k * (i : ℝ) - UBranch (cs.lp n) σ_s r (cs.m n) / wBranch (cs.lp n) σ_s r (cs.m n) ^ 2| ≤
        9 / 4 + C_U :=
      (abs_sub _ _).trans (add_le_add hki_bd hU_hi)
    rw [Real.norm_eq_abs]; dsimp [G_n]; rw [abs_mul]
    calc |r ^ ((cs.lp n).k * (i : ℝ)) / (wBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n)| *
          |(cs.lp n).k * (i : ℝ) - UBranch (cs.lp n) σ_s r (cs.m n) / wBranch (cs.lp n) σ_s r (cs.m n) ^ 2|
        ≤ ((N ^ (9 / 4 : ℝ) / c_w) * (r - 1) ^ (-1 / 2 : ℝ)) * (9 / 4 + C_U) :=
          mul_le_mul hfac1 hfac2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h_lim : ∀ᵐ r ∂volume, r ∈ Set.uIoc 1 N → Tendsto (fun n => G_n n r) atTop (𝓝 (G_lim r)) := by
    refine Eventually.of_forall fun r hr => ?_
    rw [Set.uIoc_of_le hN1.le] at hr
    have hr0 : 0 < r := zero_lt_one.trans hr.1
    have hk_t : Tendsto (fun n => (cs.lp n).k * (i : ℝ)) atTop (𝓝 (2 * (i : ℝ))) := by
      simpa [Case1Seq.lp, wellLienard] using cs.p_comps_tendsto.1.mul_const (i : ℝ)
    have hrpow_t : Tendsto (fun n => r ^ ((cs.lp n).k * (i : ℝ))) atTop (𝓝 (r ^ (2 * (i : ℝ)))) :=
      tendsto_const_nhds.rpow hk_t (Or.inl hr0.ne')
    have hW_pos := W_case1_pos cs.hlam0_nn cs.hlam0_le cs.hell0_nn cs.hell0_lt hr.1
    have hell_eq : (fun n => UBranch (cs.lp n) σ_s r (cs.m n) / wBranch (cs.lp n) σ_s r (cs.m n) ^ 2) =
        fun n => (UBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n ^ 2) /
          (wBranch (cs.lp n) σ_s r (cs.m n) / cs.ωm n) ^ 2 := by
      ext n; field_simp [(cs.ωm_pos n).ne']
    have hell_t : Tendsto (fun n => UBranch (cs.lp n) σ_s r (cs.m n) / wBranch (cs.lp n) σ_s r (cs.m n) ^ 2)
        atTop (𝓝 (ell_case1 cs.lam0 cs.ell0 r)) := by
      rw [hell_eq]
      exact (hU_lim r hr).div ((hw_lim r hr).pow 2) (pow_ne_zero 2 hW_pos.ne')
    exact (hrpow_t.div (hw_lim r hr) hW_pos.ne').mul (hk_t.sub hell_t)
  have hdct := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun r => ((N ^ (9 / 4 : ℝ) / c_w) * (9 / 4 + C_U)) * (r - 1) ^ (-1 / 2 : ℝ))
    h_meas h_bound (rpow_sub_one_half_integrable _ N) h_lim
  exact hdct.congr' (h_eq_ev.mono fun _ hn => hn.symm)

private lemma trunc_limits (ctx : Case1Ctx) (N : ℝ) (hN1 : 1 < N)
    (i : ℤ) (hi : i = -1 ∨ i = 0 ∨ i = 1) :
    let cs := ctx.seq
    let T_N : ℕ → ℝ := fun n =>
      (∫ r in (1 : ℝ)..N, (cs.m n * r) ^ ((cs.lp n).k * (i : ℝ)) / wBranch (cs.lp n) 1 r (cs.m n)) +
      (∫ r in (1 : ℝ)..N, (cs.m n * r) ^ ((cs.lp n).k * (i : ℝ)) / wBranch (cs.lp n) (-1) r (cs.m n))
    let d_in : ℕ → ℝ → ℝ := fun n σ_s => ∫ r in (1 : ℝ)..N,
      ((cs.m n * r) ^ ((cs.lp n).k * (i : ℝ)) / (cs.m n * wBranch (cs.lp n) σ_s r (cs.m n))) *
        ((cs.lp n).k * (i : ℝ) - UBranch (cs.lp n) σ_s r (cs.m n) /
          wBranch (cs.lp n) σ_s r (cs.m n) ^ 2)
    Tendsto (fun n => cs.ωm n * cs.Q n ^ (-(i : ℝ)) * T_N n) atTop
      (𝓝 (2 * ∫ r in (1 : ℝ)..N, r ^ (2 * (i : ℝ)) / W_case1 cs.lam0 cs.ell0 r)) ∧
    Tendsto (fun n => cs.ωm n * cs.Q n ^ (-(i : ℝ)) * (cs.m n * (d_in n 1 + d_in n (-1)))) atTop
      (𝓝 (2 * ∫ r in (1 : ℝ)..N,
        (r ^ (2 * (i : ℝ)) / W_case1 cs.lam0 cs.ell0 r) *
          (2 * (i : ℝ) - ell_case1 cs.lam0 cs.ell0 r))) := by
  dsimp only
  have hT1 := trunc_limits_branch ctx N hN1 i hi 1 (Or.inl rfl)
  have hTm1 := trunc_limits_branch ctx N hN1 i hi (-1) (Or.inr rfl)
  have hd1 := trunc_limits_dbranch ctx N hN1 i hi 1 (Or.inl rfl)
  have hdm1 := trunc_limits_dbranch ctx N hN1 i hi (-1) (Or.inr rfl)
  constructor
  · have heq : (fun n => ctx.seq.ωm n * ctx.seq.Q n ^ (-(i : ℝ)) *
        ((∫ r in (1 : ℝ)..N, (ctx.seq.m n * r) ^ ((ctx.seq.lp n).k * (i : ℝ)) /
            wBranch (ctx.seq.lp n) 1 r (ctx.seq.m n)) +
         (∫ r in (1 : ℝ)..N, (ctx.seq.m n * r) ^ ((ctx.seq.lp n).k * (i : ℝ)) /
            wBranch (ctx.seq.lp n) (-1) r (ctx.seq.m n)))) =
        fun n => (ctx.seq.ωm n * ctx.seq.Q n ^ (-(i : ℝ)) *
          ∫ r in (1 : ℝ)..N, (ctx.seq.m n * r) ^ ((ctx.seq.lp n).k * (i : ℝ)) /
            wBranch (ctx.seq.lp n) 1 r (ctx.seq.m n)) +
          (ctx.seq.ωm n * ctx.seq.Q n ^ (-(i : ℝ)) *
          ∫ r in (1 : ℝ)..N, (ctx.seq.m n * r) ^ ((ctx.seq.lp n).k * (i : ℝ)) /
            wBranch (ctx.seq.lp n) (-1) r (ctx.seq.m n)) := by
      ext n; ring
    rw [heq, two_mul]
    exact hT1.add hTm1
  · have heq : (fun n => ctx.seq.ωm n * ctx.seq.Q n ^ (-(i : ℝ)) * (ctx.seq.m n *
        ((∫ r in (1 : ℝ)..N, ((ctx.seq.m n * r) ^ ((ctx.seq.lp n).k * (i : ℝ)) /
              (ctx.seq.m n * wBranch (ctx.seq.lp n) 1 r (ctx.seq.m n))) *
            ((ctx.seq.lp n).k * (i : ℝ) - UBranch (ctx.seq.lp n) 1 r (ctx.seq.m n) /
              wBranch (ctx.seq.lp n) 1 r (ctx.seq.m n) ^ 2)) +
         (∫ r in (1 : ℝ)..N, ((ctx.seq.m n * r) ^ ((ctx.seq.lp n).k * (i : ℝ)) /
              (ctx.seq.m n * wBranch (ctx.seq.lp n) (-1) r (ctx.seq.m n))) *
            ((ctx.seq.lp n).k * (i : ℝ) - UBranch (ctx.seq.lp n) (-1) r (ctx.seq.m n) /
              wBranch (ctx.seq.lp n) (-1) r (ctx.seq.m n) ^ 2))))) =
        fun n => (ctx.seq.ωm n * ctx.seq.Q n ^ (-(i : ℝ)) * (ctx.seq.m n *
          ∫ r in (1 : ℝ)..N, ((ctx.seq.m n * r) ^ ((ctx.seq.lp n).k * (i : ℝ)) /
              (ctx.seq.m n * wBranch (ctx.seq.lp n) 1 r (ctx.seq.m n))) *
            ((ctx.seq.lp n).k * (i : ℝ) - UBranch (ctx.seq.lp n) 1 r (ctx.seq.m n) /
              wBranch (ctx.seq.lp n) 1 r (ctx.seq.m n) ^ 2))) +
          (ctx.seq.ωm n * ctx.seq.Q n ^ (-(i : ℝ)) * (ctx.seq.m n *
          ∫ r in (1 : ℝ)..N, ((ctx.seq.m n * r) ^ ((ctx.seq.lp n).k * (i : ℝ)) /
              (ctx.seq.m n * wBranch (ctx.seq.lp n) (-1) r (ctx.seq.m n))) *
            ((ctx.seq.lp n).k * (i : ℝ) - UBranch (ctx.seq.lp n) (-1) r (ctx.seq.m n) /
              wBranch (ctx.seq.lp n) (-1) r (ctx.seq.m n) ^ 2))) := by
      ext n; ring
    rw [heq, two_mul]
    exact hd1.add hdm1

private lemma case1_trunc_A_integrable {lam0 ell0 N : ℝ}
    (hlam0 : 0 ≤ lam0) (hlam1 : lam0 ≤ 1) (hell0 : 0 ≤ ell0) (hell1 : ell0 < 1)
    (hN1 : 1 < N) (i : ℤ) :
    IntervalIntegrable (fun r => r ^ (2 * (i : ℝ)) / W_case1 lam0 ell0 r) volume 1 N := by
  have hint_W := (inv_W_case1_integrable_and_lower hlam0 hlam1 hell0 hell1 hN1).1
  have hcont_pow : ContinuousOn (fun r : ℝ => r ^ (2 * (i : ℝ))) (Set.uIcc 1 N) := by
    rw [Set.uIcc_of_le hN1.le]
    exact fun r hr => (Real.continuousAt_rpow_const r (2 * (i : ℝ))
      (Or.inl (zero_lt_one.trans_le hr.1).ne')).continuousWithinAt
  have h1 := hint_W.mul_continuousOn hcont_pow
  exact h1.congr_ae (Eventually.of_forall fun r => by ring)

private lemma case1_trunc_lim_pos {lam0 ell0 N : ℝ}
    (hlam0 : 0 ≤ lam0) (hlam1 : lam0 ≤ 1) (hell0 : 0 ≤ ell0) (hell1 : ell0 < 1)
    (hN1 : 1 < N) (i : ℤ) (hi : i = -1 ∨ i = 0 ∨ i = 1) :
    0 < ∫ r in (1 : ℝ)..N, r ^ (2 * (i : ℝ)) / W_case1 lam0 ell0 r := by
  have hint := case1_trunc_A_integrable hlam0 hlam1 hell0 hell1 hN1 i
  let a' : ℝ := (1 + N) / 2
  have ha'1 : 1 < a' := by dsimp [a']; linarith
  have ha'N : a' < N := by dsimp [a']; linarith
  have hmem : a' ∈ Set.uIcc 1 N := Set.mem_uIcc.2 (Or.inl ⟨ha'1.le, ha'N.le⟩)
  have hsp := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem))
    (hint.mono_set (Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc))
  have hnn1 : 0 ≤ ∫ r in (1 : ℝ)..a', r ^ (2 * (i : ℝ)) / W_case1 lam0 ell0 r :=
    intervalIntegral.integral_nonneg ha'1.le fun r hr => by
      rcases eq_or_lt_of_le hr.1 with rfl | hr1
      · simp [W_case1]
      · exact div_nonneg (Real.rpow_nonneg (zero_le_one.trans hr.1) _)
          (W_case1_pos hlam0 hlam1 hell0 hell1 hr1).le
  let c0 : ℝ := N ^ (-2 : ℝ) / Real.sqrt (N ^ 2 + N ^ 4)
  have hc0_pos : 0 < c0 := div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hN1) _)
    (Real.sqrt_pos.2 (add_pos (pow_pos (zero_lt_one.trans hN1) 2) (pow_pos (zero_lt_one.trans hN1) 4)))
  have hhi_int : (N - a') * c0 ≤ ∫ r in a'..N, r ^ (2 * (i : ℝ)) / W_case1 lam0 ell0 r := by
    have hpt : ∀ r ∈ Set.Icc a' N, c0 ≤ r ^ (2 * (i : ℝ)) / W_case1 lam0 ell0 r := by
      intro r hr
      have hr1 : 1 < r := ha'1.trans_le hr.1
      have hW_pos := W_case1_pos hlam0 hlam1 hell0 hell1 hr1
      have hnum : N ^ (-2 : ℝ) ≤ r ^ (2 * (i : ℝ)) := by
        have hi_ge : (-2 : ℝ) ≤ 2 * (i : ℝ) := by rcases hi with rfl | rfl | rfl <;> norm_num
        calc N ^ (-2 : ℝ) ≤ r ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hr1) hr.2 (by norm_num)
          _ ≤ r ^ (2 * (i : ℝ)) := Real.rpow_le_rpow_of_exponent_le hr1.le hi_ge
      have hW_le : W_case1 lam0 ell0 r ≤ Real.sqrt (N ^ 2 + N ^ 4) := by
        have h1 : lam0 * (r ^ 2 - 1) * (1 - ell0 ^ 4 / r ^ 2) ≤ N ^ 2 := by
          have hr2 : r ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hr1.le) hr.2 2
          have hfac : 1 - ell0 ^ 4 / r ^ 2 ≤ 1 := sub_le_self _ (div_nonneg (pow_nonneg hell0 4) (sq_nonneg _))
          have hlam_r : lam0 * (r ^ 2 - 1) ≤ N ^ 2 :=
            (mul_le_of_le_one_left (by nlinarith [hr1]) hlam1).trans (by nlinarith [hr1])
          nlinarith [mul_nonneg hlam0 (by nlinarith [hr1] : 0 ≤ r ^ 2 - 1)]
        have h2 : (1 - lam0) * (r ^ 4 - 1) ≤ N ^ 4 := by
          have hr4 : r ^ 4 ≤ N ^ 4 := pow_le_pow_left₀ (zero_le_one.trans hr1.le) hr.2 4
          have h3 : 0 ≤ r ^ 4 - 1 := sub_nonneg.2 (one_le_pow₀ hr1.le)
          exact (mul_le_of_le_one_left h3 (by linarith)).trans (by linarith)
        exact Real.sqrt_le_sqrt (add_le_add h1 h2)
      exact div_le_div₀ (Real.rpow_nonneg (zero_lt_one.trans hr1).le _) hnum hW_pos hW_le
    have hmon := intervalIntegral.integral_mono_on ha'N.le intervalIntegrable_const
      (hint.mono_set (Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc)) hpt
    simpa [smul_eq_mul] using hmon
  have hpos2 : 0 < (N - a') * c0 := mul_pos (sub_pos.2 ha'N) hc0_pos
  linarith [hsp, hnn1, hhi_int]

lemma rpow_neg_11_4_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun z : ℝ => z ^ (-11 / 4 : ℝ)) volume a b := by
  have hcont : ContinuousOn (fun z : ℝ => z ^ (-11 / 4 : ℝ)) (Set.Icc a b) := fun z hz =>
    (Real.continuousAt_rpow_const z (-11 / 4 : ℝ) (Or.inl (ha.trans_le hz.1).ne')).continuousWithinAt
  exact hcont.intervalIntegrable_of_Icc hab

lemma integral_rpow_neg_11_4_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ z in a..b, z ^ (-11 / 4 : ℝ) ≤ (4 / 7 : ℝ) * a ^ (-7 / 4 : ℝ) := by
  have hint := rpow_neg_11_4_integrable ha hab
  have hder : ∀ z ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -(4 / 7 : ℝ) * x ^ (-7 / 4 : ℝ)) (z ^ (-11 / 4 : ℝ)) z := by
    intro z hz
    rw [Set.uIcc_of_le hab] at hz
    have hz_ne : z ≠ 0 := (ha.trans_le hz.1).ne'
    have h1 := (Real.hasDerivAt_rpow_const (p := (-7 / 4 : ℝ)) (Or.inl hz_ne)).const_mul (-(4 / 7 : ℝ))
    convert h1 using 1
    rw [show (-7 / 4 : ℝ) - 1 = -11 / 4 by norm_num]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  have hb_nn : 0 ≤ b ^ (-7 / 4 : ℝ) := (Real.rpow_pos_of_pos (ha.trans_le hab) _).le
  linarith [hftc, mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 7) hb_nn]

lemma case1_tail_pt_bound {lp : LienardParams} {σ_s a z₀ m N M_F c_ell : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ham : a < m) (hN2 : 2 ≤ N) (hmNz : m * N < z₀)
    (hc_ell : 0 < c_ell) (hca : c_ell ≤ 1 - a / m) (hMF_nn : 0 ≤ M_F)
    (hFm : lp.F m ≤ M_F * m * omega lp m ^ 2) :
    let C_end := 1 / Real.sqrt (ib.c_F / 2048)
    let C_tail := Real.exp (1 / 4 : ℝ) * M_F * c_ell ^ (-1 / 4 : ℝ) / (ib.c_F / 2048) ^ (3 / 2 : ℝ)
    (∀ z ∈ Set.Icc (N * m) z₀,
      Real.sqrt (ib.c_F / 2048) * z * omega lp z ≤ vBranch lp σ_s z m ∧
      omega lp m ≤ omega lp z ∧
      omega lp m / vBranch lp σ_s z m ≤ C_end / z ∧
      omega lp m * m * |deriv (fun x => thetaBranch lp σ_s z x) m| / vBranch lp σ_s z m ^ 3 ≤
        C_tail * (omega lp m / omega lp z) * m ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ)) ∧
    omega lp m * (N * m) / vBranch lp σ_s (N * m) m ≤ C_end * (omega lp m / omega lp (N * m)) := by
  dsimp only
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hωm_pos : 0 < omega lp m := bp_omega_pos hm_pos
  have hcF2048 : 0 < Real.sqrt (ib.c_F / 2048) := Real.sqrt_pos.2 (div_pos ib.hcF_pos (by norm_num))
  have hc3_pos : 0 < (ib.c_F / 2048) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (div_pos ib.hcF_pos (by norm_num)) _
  have hpt : ∀ z ∈ Set.Icc (N * m) z₀,
      Real.sqrt (ib.c_F / 2048) * z * omega lp z ≤ vBranch lp σ_s z m ∧
      omega lp m ≤ omega lp z ∧
      omega lp m / vBranch lp σ_s z m ≤ (1 / Real.sqrt (ib.c_F / 2048)) / z ∧
      omega lp m * m * |deriv (fun x => thetaBranch lp σ_s z x) m| / vBranch lp σ_s z m ^ 3 ≤
        (Real.exp (1 / 4 : ℝ) * M_F * c_ell ^ (-1 / 4 : ℝ) / (ib.c_F / 2048) ^ (3 / 2 : ℝ)) *
          (omega lp m / omega lp z) * m ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ) := by
    intro z hz
    have h2mz : 2 * m ≤ z := (by nlinarith [hm_pos, hN2] : 2 * m ≤ N * m).trans hz.1
    have hmz : m < z := by linarith
    have hz_pos : 0 < z := hm_pos.trans hmz
    have hzm : z / 2 ≤ z - m := by linarith
    have hza : z / 2 ≤ z - a := by linarith [ham]
    have hω_le : omega lp m ≤ omega lp z :=
      Real.sqrt_le_sqrt (add_le_add_right (Real.rpow_le_rpow hm_pos.le hmz.le lp.hk_pos.le) lp.σ)
    have hωz_pos : 0 < omega lp z := hωm_pos.trans_le hω_le
    have hv_lo : Real.sqrt (ib.c_F / 2048) * z * omega lp z ≤ vBranch lp σ_s z m := by
      have hvas := (vBranch_asymptotic ib hσs ham hmz hz.2).1
      have hrt : z / 2 ≤ Real.sqrt ((z - m) * (z - a)) := by
        rw [← Real.sqrt_sq (half_pos hz_pos).le, sq]
        exact Real.sqrt_le_sqrt (mul_le_mul hzm hza (half_pos hz_pos).le (by linarith))
      have hc_eq : Real.sqrt (ib.c_F / 512) * (z / 2) = Real.sqrt (ib.c_F / 2048) * z := by
        have : ib.c_F / 512 = 4 * (ib.c_F / 2048) := by ring
        rw [this, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; ring
      calc Real.sqrt (ib.c_F / 2048) * z * omega lp z
          = Real.sqrt (ib.c_F / 512) * (z / 2) * omega lp z := by rw [hc_eq]
        _ ≤ Real.sqrt (ib.c_F / 512) * Real.sqrt ((z - m) * (z - a)) * omega lp z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)) hωz_pos.le
        _ ≤ vBranch lp σ_s z m := hvas
    have hv_pos : 0 < vBranch lp σ_s z m :=
      (mul_pos (mul_pos hcF2048 hz_pos) hωz_pos).trans_le hv_lo
    have h_inv : omega lp m / vBranch lp σ_s z m ≤ (1 / Real.sqrt (ib.c_F / 2048)) / z := by
      have hden : Real.sqrt (ib.c_F / 2048) * z * omega lp m ≤ vBranch lp σ_s z m :=
        (mul_le_mul_of_nonneg_left hω_le (mul_pos hcF2048 hz_pos).le).trans hv_lo
      rw [div_le_div_iff₀ hv_pos hz_pos]
      calc omega lp m * z = (1 / Real.sqrt (ib.c_F / 2048)) * (Real.sqrt (ib.c_F / 2048) * z * omega lp m) := by
            field_simp [hcF2048.ne', hz_pos.ne', hωm_pos.ne']
        _ ≤ (1 / Real.sqrt (ib.c_F / 2048)) * vBranch lp σ_s z m :=
            mul_le_mul_of_nonneg_left hden (one_div_nonneg.2 hcF2048.le)
    have h_der : omega lp m * m * |deriv (fun x => thetaBranch lp σ_s z x) m| / vBranch lp σ_s z m ^ 3 ≤
        (Real.exp (1 / 4 : ℝ) * M_F * c_ell ^ (-1 / 4 : ℝ) / (ib.c_F / 2048) ^ (3 / 2 : ℝ)) *
          (omega lp m / omega lp z) * m ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ) := by
      have hd := (deriv_thetaBranch_z_wrt_m_eq_and_bound ib hσs he_bd ham hmz hz.2).2
      have hma_ge : c_ell * m ≤ m - a := by
        have h1 := mul_le_mul_of_nonneg_right hca hm_pos.le
        have h2 : (1 - a / m) * m = m - a := by field_simp [hm_pos.ne']
        linarith [h1, h2]
      have hrat_le : (z - a) / (m - a) ≤ (z / m) * c_ell⁻¹ := by
        have hcm_pos : 0 < c_ell * m := mul_pos hc_ell hm_pos
        calc (z - a) / (m - a) ≤ z / (c_ell * m) := div_le_div₀ hz_pos.le (by linarith [ib.ha_nn]) hcm_pos hma_ge
          _ = (z / m) * c_ell⁻¹ := by field_simp [hm_pos.ne', hc_ell.ne']
      have hrt14 : ((z - a) / (m - a)) ^ (1 / 4 : ℝ) ≤ z ^ (1 / 4 : ℝ) * m ^ (-1 / 4 : ℝ) * c_ell ^ (-1 / 4 : ℝ) := by
        calc ((z - a) / (m - a)) ^ (1 / 4 : ℝ)
            ≤ ((z / m) * c_ell⁻¹) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (div_nonneg (by linarith [ham, hmz]) (sub_pos.2 ham).le) hrat_le (by norm_num)
          _ = (z / m) ^ (1 / 4 : ℝ) * (c_ell⁻¹) ^ (1 / 4 : ℝ) := Real.mul_rpow (div_nonneg hz_pos.le hm_pos.le) (inv_nonneg.2 hc_ell.le)
          _ = z ^ (1 / 4 : ℝ) * m ^ (-1 / 4 : ℝ) * c_ell ^ (-1 / 4 : ℝ) := by
              rw [Real.div_rpow hz_pos.le hm_pos.le, div_eq_mul_inv, ← Real.rpow_neg hm_pos.le,
                Real.inv_rpow hc_ell.le, ← Real.rpow_neg hc_ell.le,
                show -(1 / 4 : ℝ) = -1 / 4 by norm_num]
      have hnum_le : omega lp m * m * |deriv (fun x => thetaBranch lp σ_s z x) m| ≤
          (Real.exp (1 / 4 : ℝ) * M_F * c_ell ^ (-1 / 4 : ℝ)) * omega lp m ^ 3 *
            m ^ (7 / 4 : ℝ) * z ^ (1 / 4 : ℝ) := by
        have hm_pow : m * m * m ^ (-1 / 4 : ℝ) = m ^ (7 / 4 : ℝ) := by
          calc m * m * m ^ (-1 / 4 : ℝ) = m ^ (1 : ℝ) * m ^ (1 : ℝ) * m ^ (-1 / 4 : ℝ) := by simp
            _ = m ^ ((1 : ℝ) + 1 + (-1 / 4)) := by rw [Real.rpow_add hm_pos, Real.rpow_add hm_pos]
            _ = m ^ (7 / 4 : ℝ) := by norm_num
        calc omega lp m * m * |deriv (fun x => thetaBranch lp σ_s z x) m|
            ≤ omega lp m * m * (Real.exp (1 / 4 : ℝ) * lp.F m * ((z - a) / (m - a)) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hd (mul_pos hωm_pos hm_pos).le
          _ ≤ omega lp m * m * (Real.exp (1 / 4 : ℝ) * (M_F * m * omega lp m ^ 2) *
                (z ^ (1 / 4 : ℝ) * m ^ (-1 / 4 : ℝ) * c_ell ^ (-1 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hFm (Real.exp_pos _).le) hrt14
                (Real.rpow_nonneg (div_nonneg (by linarith [ham, hmz]) (sub_pos.2 ham).le) _)
                (mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg hMF_nn hm_pos.le) (sq_nonneg _))))
                (mul_pos hωm_pos hm_pos).le
          _ = (Real.exp (1 / 4 : ℝ) * M_F * c_ell ^ (-1 / 4 : ℝ)) * omega lp m ^ 3 *
                (m * m * m ^ (-1 / 4 : ℝ)) * z ^ (1 / 4 : ℝ) := by ring
          _ = _ := by rw [hm_pow]
      have hv3_lo : (ib.c_F / 2048) ^ (3 / 2 : ℝ) * z ^ 3 * (omega lp z * omega lp m ^ 2) ≤
          vBranch lp σ_s z m ^ 3 := by
        have h1 : (Real.sqrt (ib.c_F / 2048) * z * omega lp z) ^ 3 ≤ vBranch lp σ_s z m ^ 3 :=
          pow_le_pow_left₀ (mul_pos (mul_pos hcF2048 hz_pos) hωz_pos).le hv_lo 3
        have hc3 : Real.sqrt (ib.c_F / 2048) ^ 3 = (ib.c_F / 2048) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg ib.hcF_pos.le (by norm_num))]
          norm_num
        have h2 : (Real.sqrt (ib.c_F / 2048) * z * omega lp z) ^ 3 =
            (ib.c_F / 2048) ^ (3 / 2 : ℝ) * z ^ 3 * (omega lp z * omega lp z ^ 2) := by
          rw [mul_pow, mul_pow, hc3]; ring
        have hω2_le : omega lp m ^ 2 ≤ omega lp z ^ 2 := pow_le_pow_left₀ hωm_pos.le hω_le 2
        have h3 : (ib.c_F / 2048) ^ (3 / 2 : ℝ) * z ^ 3 * (omega lp z * omega lp m ^ 2) ≤
            (ib.c_F / 2048) ^ (3 / 2 : ℝ) * z ^ 3 * (omega lp z * omega lp z ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hω2_le hωz_pos.le)
            (mul_nonneg hc3_pos.le (pow_nonneg hz_pos.le 3))
        exact h3.trans (h2 ▸ h1)
      have hv3_den_pos : 0 < (ib.c_F / 2048) ^ (3 / 2 : ℝ) * z ^ 3 * (omega lp z * omega lp m ^ 2) :=
        mul_pos (mul_pos hc3_pos (pow_pos hz_pos 3)) (mul_pos hωz_pos (pow_pos hωm_pos 2))
      calc omega lp m * m * |deriv (fun x => thetaBranch lp σ_s z x) m| / vBranch lp σ_s z m ^ 3
          ≤ ((Real.exp (1 / 4 : ℝ) * M_F * c_ell ^ (-1 / 4 : ℝ)) * omega lp m ^ 3 *
                m ^ (7 / 4 : ℝ) * z ^ (1 / 4 : ℝ)) /
              ((ib.c_F / 2048) ^ (3 / 2 : ℝ) * z ^ 3 * (omega lp z * omega lp m ^ 2)) :=
            div_le_div₀ (by positivity) hnum_le hv3_den_pos hv3_lo
        _ = (Real.exp (1 / 4 : ℝ) * M_F * c_ell ^ (-1 / 4 : ℝ) / (ib.c_F / 2048) ^ (3 / 2 : ℝ)) *
              (omega lp m / omega lp z) * m ^ (7 / 4 : ℝ) * (z ^ (1 / 4 : ℝ) * z ^ (-3 : ℝ)) := by
            rw [Real.rpow_neg hz_pos.le, Real.rpow_ofNat]; field_simp [hz_pos.ne', hωm_pos.ne', hωz_pos.ne']
        _ = _ := by
            rw [← Real.rpow_add hz_pos, show (1 / 4 : ℝ) + (-3) = -11 / 4 by norm_num]
    exact ⟨hv_lo, hω_le, h_inv, h_der⟩
  refine ⟨hpt, ?_⟩
  have hNm_mem : N * m ∈ Set.Icc (N * m) z₀ := ⟨le_rfl, mul_comm N m ▸ hmNz.le⟩
  have hv_Nm := (hpt (N * m) hNm_mem).1
  have hNm_pos : 0 < N * m := mul_pos (by linarith) hm_pos
  have hωNm_pos : 0 < omega lp (N * m) := bp_omega_pos hNm_pos
  have hv_Nm_pos : 0 < vBranch lp σ_s (N * m) m :=
    (mul_pos (mul_pos hcF2048 hNm_pos) hωNm_pos).trans_le hv_Nm
  rw [div_le_iff₀ hv_Nm_pos]
  calc omega lp m * (N * m)
      = (1 / Real.sqrt (ib.c_F / 2048)) * (omega lp m / omega lp (N * m)) *
          (Real.sqrt (ib.c_F / 2048) * (N * m) * omega lp (N * m)) := by
        field_simp [hcF2048.ne', hωNm_pos.ne']
    _ ≤ (1 / Real.sqrt (ib.c_F / 2048)) * (omega lp m / omega lp (N * m)) * vBranch lp σ_s (N * m) m :=
        mul_le_mul_of_nonneg_left hv_Nm
          (mul_nonneg (one_div_nonneg.2 hcF2048.le) (div_nonneg hωm_pos.le hωNm_pos.le))

private lemma case1_trunc_B_integrable {lam0 ell0 N : ℝ}
    (hlam0 : 0 ≤ lam0) (hlam1 : lam0 ≤ 1) (hell0 : 0 ≤ ell0) (hell1 : ell0 < 1)
    (hN1 : 1 < N) (i : ℤ) (hi : i = -1 ∨ i = 0 ∨ i = 1) :
    IntervalIntegrable (fun r => (r ^ (2 * (i : ℝ)) / W_case1 lam0 ell0 r) *
      (2 * (i : ℝ) - ell_case1 lam0 ell0 r)) volume 1 N := by
  have hintA := case1_trunc_A_integrable hlam0 hlam1 hell0 hell1 hN1 i
  have hc_val : 0 < lam0 * (1 - ell0 ^ 4) + 2 * (1 - lam0) := by
    have hell4 : ell0 ^ 4 < 1 := pow_lt_one₀ hell0 hell1 (by norm_num)
    rcases eq_or_lt_of_le hlam0 with rfl | hp
    · norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos hp (sub_pos.2 hell4)) (by linarith)
  have hcont_ell : ContinuousOn (fun r => 2 * (i : ℝ) - ell_case1 lam0 ell0 r) (Set.Ioc 1 N) := by
    have hcW := (W_case1_continuousOn (lam0 := lam0) (ell0 := ell0) hN1.le).mono Set.Ioc_subset_Icc_self
    have hcY : ContinuousOn (Y_case1 lam0 ell0) (Set.Ioc 1 N) := by
      change ContinuousOn (fun r : ℝ =>
        2 * lam0 * ell0 ^ 4 * (1 - 1 / r ^ 2) + (1 - lam0) * (r ^ 4 - 1)) (Set.Ioc 1 N)
      exact (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.div (continuousOn_id.pow 2)
        fun r (hr : r ∈ Set.Ioc (1 : ℝ) N) => pow_ne_zero 2 (zero_lt_one.trans hr.1).ne'))).add
        (continuousOn_const.mul ((continuousOn_id.pow 4).sub continuousOn_const))
    have hc_el : ContinuousOn (ell_case1 lam0 ell0) (Set.Ioc 1 N) :=
      hcY.div (hcW.pow 2) fun r hr => pow_ne_zero 2 (W_case1_pos hlam0 hlam1 hell0 hell1 hr.1).ne'
    exact continuousOn_const.sub hc_el
  have hmeas : AEStronglyMeasurable (fun r => (r ^ (2 * (i : ℝ)) / W_case1 lam0 ell0 r) *
      (2 * (i : ℝ) - ell_case1 lam0 ell0 r)) (volume.restrict (Set.uIoc 1 N)) := by
    rw [Set.uIoc_of_le hN1.le]
    exact hintA.1.aestronglyMeasurable.mul (hcont_ell.aestronglyMeasurable measurableSet_Ioc)
  let M_el : ℝ := 2 + (4 + 4 * N ^ 3) / (lam0 * (1 - ell0 ^ 4) + 2 * (1 - lam0))
  have hbd_int := hintA.const_mul M_el
  refine hbd_int.mono_fun' hmeas ?_
  rw [Set.uIoc_of_le hN1.le]
  refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
  have hr1 : 1 < r := hr.1
  have hrN : r ≤ N := hr.2
  have hW_pos := W_case1_pos hlam0 hlam1 hell0 hell1 hr1
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hW2_lo : (lam0 * (1 - ell0 ^ 4) + 2 * (1 - lam0)) * (r - 1) ≤ W_case1 lam0 ell0 r ^ 2 := by
    have hr2 : 1 < r ^ 2 := by nlinarith
    have hell4_nn : 0 ≤ ell0 ^ 4 := pow_nonneg hell0 4
    have h1 : (r - 1) * (1 - ell0 ^ 4) ≤ (r ^ 2 - 1) * (1 - ell0 ^ 4 / r ^ 2) :=
      mul_le_mul (by nlinarith [hr1]) (by linarith [div_le_self hell4_nn hr2.le])
        (by linarith [pow_lt_one₀ hell0 hell1 (by norm_num : 4 ≠ 0)]) (by nlinarith [hr1])
    have h2 : 2 * (r - 1) ≤ r ^ 4 - 1 := by
      have : r ^ 4 - 1 = (r - 1) * (r ^ 3 + r ^ 2 + r + 1) := by ring
      rw [this]; nlinarith [hr1]
    have hsq_le : (lam0 * (1 - ell0 ^ 4) + 2 * (1 - lam0)) * (r - 1) ≤
        lam0 * (r ^ 2 - 1) * (1 - ell0 ^ 4 / r ^ 2) + (1 - lam0) * (r ^ 4 - 1) := by
      nlinarith [hlam0, sub_nonneg.2 hlam1]
    rw [W_case1_sq_eq hlam0 hlam1 hell0 hell1 hr1.le]; exact hsq_le
  have hY_hi : Y_case1 lam0 ell0 r ≤ (4 + 4 * N ^ 3) * (r - 1) := by
    have h1r : 1 - 1 / r ^ 2 = (r - 1) * ((r + 1) / r ^ 2) := by field_simp [hr_pos.ne']; ring
    have hr4 : r ^ 4 - 1 = (r - 1) * (r ^ 3 + r ^ 2 + r + 1) := by ring
    have h_a : (r + 1) / r ^ 2 ≤ 2 := by rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]; nlinarith [hr1]
    have h_b : r ^ 3 + r ^ 2 + r + 1 ≤ 4 * N ^ 3 := by
      have hrN3 : r ≤ N := hrN
      have hr_pow2 : r ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hr_pos.le hrN3 2
      have hr_pow3 : r ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ hr_pos.le hrN3 3
      have hN1_le : 1 ≤ N := hN1.le
      have h1 : N ≤ N ^ 3 := le_self_pow₀ hN1_le (by norm_num)
      have h2 : N ^ 2 ≤ N ^ 3 := pow_le_pow_right₀ hN1_le (by norm_num)
      nlinarith [hr1]
    have hel1 : lam0 * ell0 ^ 4 ≤ 1 :=
      mul_le_one₀ hlam1 (pow_nonneg hell0 4) (pow_lt_one₀ hell0 hell1 (by norm_num)).le
    have hY_eq : Y_case1 lam0 ell0 r =
        (2 * (lam0 * ell0 ^ 4) * ((r + 1) / r ^ 2) + (1 - lam0) * (r ^ 3 + r ^ 2 + r + 1)) * (r - 1) := by
      dsimp [Y_case1]; rw [h1r, hr4]; ring
    rw [hY_eq]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hr1.le)
    have ht1 : 2 * (lam0 * ell0 ^ 4) * ((r + 1) / r ^ 2) ≤ 4 := by
      have h_le : (lam0 * ell0 ^ 4) * ((r + 1) / r ^ 2) ≤ 1 * 2 :=
        mul_le_mul hel1 h_a (div_nonneg (by linarith) (sq_nonneg _)) zero_le_one
      linarith
    have ht2 : (1 - lam0) * (r ^ 3 + r ^ 2 + r + 1) ≤ 4 * N ^ 3 := by
      have h_le : (1 - lam0) * (r ^ 3 + r ^ 2 + r + 1) ≤ 1 * (4 * N ^ 3) :=
        mul_le_mul (by linarith) h_b (by positivity) zero_le_one
      linarith
    linarith
  have hel_nn := (ell_case1_props hlam0 hlam1 hell0 hell1 hr1).1
  have hel_hi : ell_case1 lam0 ell0 r ≤ (4 + 4 * N ^ 3) / (lam0 * (1 - ell0 ^ 4) + 2 * (1 - lam0)) := by
    dsimp [ell_case1]
    have hden : 0 < (lam0 * (1 - ell0 ^ 4) + 2 * (1 - lam0)) * (r - 1) := mul_pos hc_val (sub_pos.2 hr1)
    calc Y_case1 lam0 ell0 r / W_case1 lam0 ell0 r ^ 2
        ≤ ((4 + 4 * N ^ 3) * (r - 1)) / ((lam0 * (1 - ell0 ^ 4) + 2 * (1 - lam0)) * (r - 1)) :=
          div_le_div₀ (mul_nonneg (by positivity) (sub_nonneg.2 hr1.le)) hY_hi hden hW2_lo
      _ = _ := by field_simp [(sub_pos.2 hr1).ne']
  have hki : |2 * (i : ℝ)| ≤ 2 := by rcases hi with rfl | rfl | rfl <;> norm_num
  have hfac : |2 * (i : ℝ) - ell_case1 lam0 ell0 r| ≤ M_el := by
    dsimp [M_el]
    exact (abs_sub _ _).trans (add_le_add hki (by rwa [abs_of_nonneg hel_nn]))
  have hA_nn : 0 ≤ r ^ (2 * (i : ℝ)) / W_case1 lam0 ell0 r :=
    div_nonneg (Real.rpow_nonneg hr_pos.le _) hW_pos.le
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hA_nn, mul_comm M_el]
  exact mul_le_mul_of_nonneg_left hfac hA_nn

private lemma case1_T_and_deriv_split {lp : LienardParams} {a z₀ m₀ N : ℝ}
    (ib : InnerBounds lp a z₀) (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ham : a < m₀) (hN1 : 1 < N) (hmNz : m₀ * N < z₀) (i : ℤ) :
    let T_in : ℝ → ℝ := fun σ_s => ∫ r in (1 : ℝ)..N, (m₀ * r) ^ (lp.k * (i : ℝ)) / wBranch lp σ_s r m₀
    let T_tl : ℝ → ℝ := fun σ_s => ∫ z in (N * m₀)..z₀, z ^ (lp.k * (i : ℝ)) / vBranch lp σ_s z m₀
    let d_in : ℝ → ℝ := fun σ_s => ∫ r in (1 : ℝ)..N,
      ((m₀ * r) ^ (lp.k * (i : ℝ)) / (m₀ * wBranch lp σ_s r m₀)) *
        (lp.k * (i : ℝ) - UBranch lp σ_s r m₀ / wBranch lp σ_s r m₀ ^ 2)
    let d_tail : ℝ → ℝ := fun σ_s =>
      (∫ z in (N * m₀)..z₀, -(z ^ (lp.k * (i : ℝ)) *
        deriv (fun x => thetaBranch lp σ_s z x) m₀ / vBranch lp σ_s z m₀ ^ 3)) -
      N * ((N * m₀) ^ (lp.k * (i : ℝ)) / vBranch lp σ_s (N * m₀) m₀)
    T_int lp z₀ m₀ i = (T_in 1 + T_in (-1)) + (T_tl 1 + T_tl (-1)) ∧
    0 ≤ T_tl 1 ∧ 0 ≤ T_tl (-1) ∧
    deriv (fun m => T_int lp z₀ m i) m₀ = d_in 1 + d_in (-1) + d_tail 1 + d_tail (-1) := by
  dsimp only
  have hm₀_pos : 0 < m₀ := ib.ha_nn.trans_lt ham
  have hm_lt_Nm : m₀ < N * m₀ := lt_mul_of_one_lt_left hm₀_pos hN1
  have hNm_lt_z0 : N * m₀ < z₀ := by linarith [mul_comm m₀ N]
  have hmz₀ : m₀ < z₀ := hm_lt_Nm.trans hNm_lt_z0
  have hsplit : ∀ σ_s : ℝ, σ_s = 1 ∨ σ_s = -1 →
      (∫ z in m₀..z₀, z ^ (lp.k * (i : ℝ)) / vBranch lp σ_s z m₀) =
        (∫ r in (1 : ℝ)..N, (m₀ * r) ^ (lp.k * (i : ℝ)) / wBranch lp σ_s r m₀) +
        (∫ z in (N * m₀)..z₀, z ^ (lp.k * (i : ℝ)) / vBranch lp σ_s z m₀) := by
    intro σ_s hσs
    have h_all := T_int_weight_integrable ib hσs ham hmz₀ le_rfl i
    have hmem : N * m₀ ∈ Set.uIcc m₀ z₀ := Set.mem_uIcc.2 (Or.inl ⟨hm_lt_Nm.le, hNm_lt_z0.le⟩)
    have h1 := h_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem)
    have h2 := h_all.mono_set (Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc)
    have hadd := (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    have hsub : ∫ r in (1 : ℝ)..N, (m₀ * r) ^ (lp.k * (i : ℝ)) / wBranch lp σ_s r m₀ =
        ∫ z in m₀..(N * m₀), z ^ (lp.k * (i : ℝ)) / vBranch lp σ_s z m₀ := by
      have h_eq : (fun r => (m₀ * r) ^ (lp.k * (i : ℝ)) / wBranch lp σ_s r m₀) =
          fun r => m₀ * ((m₀ * r) ^ (lp.k * (i : ℝ)) / vBranch lp σ_s (m₀ * r) m₀) := by
        ext r; dsimp [wBranch]; field_simp [hm₀_pos.ne']
      rw [h_eq, intervalIntegral.integral_const_mul, ← smul_eq_mul]
      exact (intervalIntegral.smul_integral_comp_mul_left
        (f := fun z => z ^ (lp.k * (i : ℝ)) / vBranch lp σ_s z m₀) m₀ (a := (1 : ℝ)) (b := N)).trans
        (by rw [mul_one, mul_comm m₀ N])
    rw [hadd, hsub]
  have hnn : ∀ σ_s : ℝ, σ_s = 1 ∨ σ_s = -1 →
      0 ≤ ∫ z in (N * m₀)..z₀, z ^ (lp.k * (i : ℝ)) / vBranch lp σ_s z m₀ := by
    intro σ_s hσs
    refine intervalIntegral.integral_nonneg hNm_lt_z0.le fun z hz => ?_
    have hzm : m₀ < z := hm_lt_Nm.trans_le hz.1
    exact div_nonneg (Real.rpow_nonneg (hm₀_pos.trans hzm).le _) (vBranch_pos ib hσs ham hzm hz.2).le
  have hT_eq : T_int lp z₀ m₀ i =
      ((∫ r in (1 : ℝ)..N, (m₀ * r) ^ (lp.k * (i : ℝ)) / wBranch lp 1 r m₀) +
       (∫ r in (1 : ℝ)..N, (m₀ * r) ^ (lp.k * (i : ℝ)) / wBranch lp (-1) r m₀)) +
      ((∫ z in (N * m₀)..z₀, z ^ (lp.k * (i : ℝ)) / vBranch lp 1 z m₀) +
       (∫ z in (N * m₀)..z₀, z ^ (lp.k * (i : ℝ)) / vBranch lp (-1) z m₀)) := by
    rw [T_int_eq_add ib ham hmz₀ i]
    change (∫ z in m₀..z₀, z ^ (lp.k * (i : ℝ)) / vBranch lp 1 z m₀) +
        (∫ z in m₀..z₀, z ^ (lp.k * (i : ℝ)) / vBranch lp (-1) z m₀) = _
    rw [hsplit 1 (Or.inl rfl), hsplit (-1) (Or.inr rfl)]
    ring
  have hder := (hasDerivAt_T_int_case1 ib he_bd ham hN1 hmNz i).2.2.2.2.deriv
  refine ⟨hT_eq, hnn 1 (Or.inl rfl), hnn (-1) (Or.inr rfl), ?_⟩
  rw [hder]; ring

private lemma case1_neg1_Qzk_le {N m z k : ℝ} (hm_pos : 0 < m) (hN2 : 2 ≤ N)
    (hk_lo : 7 / 4 ≤ k) (hz : N * m ≤ z) :
    m ^ k * z ^ (k * ((-1 : ℤ) : ℝ)) ≤ m ^ (7 / 4 : ℝ) * z ^ (-7 / 4 : ℝ) := by
  have hz_pos : 0 < z := (mul_pos (by linarith) hm_pos).trans_le hz
  have hmz_le1 : m / z ≤ 1 := (div_le_one hz_pos).2 (by nlinarith [hm_pos, hN2, hz])
  calc m ^ k * z ^ (k * ((-1 : ℤ) : ℝ))
      = m ^ k / z ^ k := by rw [Int.cast_neg, Int.cast_one, mul_neg_one, Real.rpow_neg hz_pos.le, ← div_eq_mul_inv]
    _ = (m / z) ^ k := (Real.div_rpow hm_pos.le hz_pos.le _).symm
    _ ≤ (m / z) ^ (7 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (div_pos hm_pos hz_pos) hmz_le1 hk_lo
    _ = m ^ (7 / 4 : ℝ) * z ^ (-7 / 4 : ℝ) := by
        rw [Real.div_rpow hm_pos.le hz_pos.le, div_eq_mul_inv, ← Real.rpow_neg hz_pos.le,
          show -(7 / 4 : ℝ) = -7 / 4 by norm_num]

private lemma case1_neg1_tail_branch_d (ctx : Case1Ctx) (M_F : ℝ) (hMF_nn : 0 ≤ M_F)
    (N : ℝ) (hN2 : 2 ≤ N) {n : ℕ}
    (hmN : ctx.seq.m n * N < ctx.z₀) (he_bd : (ctx.ib n).e ≤ Real.sqrt (ctx.c_F / 512) / 8)
    (hca : (1 - ctx.seq.ell0) / 2 ≤ 1 - ctx.seq.a n / ctx.seq.m n)
    (hFm : (ctx.seq.lp n).F (ctx.seq.m n) ≤ M_F * ctx.seq.m n * ctx.seq.ωm n ^ 2)
    {σ_s : ℝ} (hσs : σ_s = 1 ∨ σ_s = -1) :
    let cs := ctx.seq
    let d_tail := (∫ z in (N * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) *
        deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)) -
      N * ((N * cs.m n) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s (N * cs.m n) (cs.m n))
    let C_t := Real.exp (1 / 4 : ℝ) * M_F * ((1 - cs.ell0) / 2) ^ (-1 / 4 : ℝ) / (ctx.c_F / 2048) ^ (3 / 2 : ℝ)
    cs.ωm n * cs.Q n * (cs.m n * |d_tail|) ≤
      ((4 / 7 : ℝ) * C_t + 1 / Real.sqrt (ctx.c_F / 2048)) * N ^ (-7 / 4 : ℝ) := by
  dsimp only
  let cs := ctx.seq
  have hN1 : 1 < N := by linarith
  have hcell_pos : 0 < (1 - cs.ell0) / 2 := half_pos (sub_pos.2 cs.hell0_lt)
  have hm_pos := cs.m_pos n
  have hωm_pos := cs.ωm_pos n
  have hQ_pos : 0 < cs.Q n := Real.rpow_pos_of_pos hm_pos _
  have hNm_pos : 0 < N * cs.m n := mul_pos (by linarith) hm_pos
  have hNm_z0 : N * cs.m n < ctx.z₀ := by linarith [mul_comm N (cs.m n)]
  have hcF2048_pos : 0 < Real.sqrt (ctx.c_F / 2048) := Real.sqrt_pos.2 (div_pos ctx.hcF_pos (by norm_num))
  have hcF_32_nn : 0 ≤ (ctx.c_F / 2048) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (div_nonneg ctx.hcF_pos.le (by norm_num)) _
  let C_t := Real.exp (1 / 4 : ℝ) * M_F * ((1 - cs.ell0) / 2) ^ (-1 / 4 : ℝ) / (ctx.c_F / 2048) ^ (3 / 2 : ℝ)
  have hCt_nn : 0 ≤ C_t := div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hMF_nn)
    (Real.rpow_nonneg hcell_pos.le _)) hcF_32_nn
  have he_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by rw [ctx.hcF_eq n]; exact he_bd
  have hti := hasDerivAt_T_int_case1 (ctx.ib n) he_bd' (cs.hm_gt n) hN1 hmN (-1)
  have hpt := case1_tail_pt_bound (ctx.ib n) hσs he_bd' (cs.hm_gt n) hN2 hmN hcell_pos hca hMF_nn hFm
  rw [ctx.hcF_eq n] at hpt
  have hNm_pow : (N * cs.m n) ^ (-7 / 4 : ℝ) = N ^ (-7 / 4 : ℝ) * (cs.m n) ^ (-7 / 4 : ℝ) :=
    Real.mul_rpow (by linarith) hm_pos.le
  have hm_cancel : (cs.m n) ^ (7 / 4 : ℝ) * (cs.m n) ^ (-7 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hm_pos, show (7 / 4 : ℝ) + (-7 / 4) = 0 by norm_num, Real.rpow_zero]
  have hint_tl : IntervalIntegrable (fun z => -(z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) *
      deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) /
      vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)) volume (N * cs.m n) ctx.z₀ := by
    rcases hσs with rfl | rfl; exact hti.2.2.1; exact hti.2.2.2.1
  have hnorm_int := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hNm_z0.le
    (f := fun z => -(z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) *
      deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3))
  have hint_rhs : IntervalIntegrable (fun z => C_t * (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ))
      volume (N * cs.m n) ctx.z₀ :=
    ((rpow_neg_11_4_integrable hNm_pos hNm_z0.le).const_mul (C_t * (cs.m n) ^ (7 / 4 : ℝ))).congr_ae
      (Eventually.of_forall fun _ => by ring)
  have h_le_pt : ∀ z ∈ Set.Icc (N * cs.m n) ctx.z₀,
      cs.ωm n * cs.Q n * cs.m n * ‖-(z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) *
        deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) /
        vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)‖ ≤ C_t * (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ) := fun z hz => by
    have h_z := hpt.1 z hz
    have hω_div1 : cs.ωm n / omega (cs.lp n) z ≤ 1 := (div_le_one (hωm_pos.trans_le h_z.2.1)).2 h_z.2.1
    have hQ_1 : cs.Q n * z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) ≤ 1 := by
      have hz_ge_m : cs.m n ≤ z := by nlinarith [hm_pos, hN2, hz.1]
      have h1 : cs.Q n * z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) ≤ (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-7 / 4 : ℝ) :=
        case1_neg1_Qzk_le hm_pos hN2 (ctx.ib n).hk_lo hz.1
      have h2 : (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-7 / 4 : ℝ) ≤ 1 := by
        rw [show (-7 / 4 : ℝ) = -(7 / 4) by norm_num, Real.rpow_neg (hNm_pos.trans_le hz.1).le, ← div_eq_mul_inv,
          ← Real.div_rpow hm_pos.le (hNm_pos.trans_le hz.1).le]
        exact Real.rpow_le_one (div_nonneg hm_pos.le (hNm_pos.trans_le hz.1).le)
          ((div_le_one (hNm_pos.trans_le hz.1)).2 hz_ge_m) (by norm_num)
      exact h1.trans h2
    have hv_pos : 0 < vBranch (cs.lp n) σ_s z (cs.m n) :=
      (mul_pos (mul_pos hcF2048_pos (hNm_pos.trans_le hz.1)) (hωm_pos.trans_le h_z.2.1)).trans_le h_z.1
    have hz_pos : 0 < z := hNm_pos.trans_le hz.1
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hz_pos _),
      abs_of_pos (pow_pos hv_pos 3)]
    have h_rw : cs.ωm n * cs.Q n * cs.m n * (z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) *
        |deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n)| / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3) =
        (cs.Q n * z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ))) *
          (cs.ωm n * cs.m n * |deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n)| /
            vBranch (cs.lp n) σ_s z (cs.m n) ^ 3) := by ring
    rw [h_rw]
    calc (cs.Q n * z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ))) *
          (cs.ωm n * cs.m n * |deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n)| /
            vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)
        ≤ 1 * (C_t * (cs.ωm n / omega (cs.lp n) z) * (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ)) :=
          mul_le_mul hQ_1 h_z.2.2.2 (div_nonneg (mul_nonneg (mul_pos hωm_pos hm_pos).le (abs_nonneg _))
            (pow_nonneg hv_pos.le 3)) zero_le_one
      _ = C_t * (cs.ωm n / omega (cs.lp n) z) * (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ) := one_mul _
      _ ≤ C_t * 1 * (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hω_div1 hCt_nn)
            (Real.rpow_nonneg hm_pos.le _)) (Real.rpow_nonneg hz_pos.le _)
      _ = _ := by ring
  have h_mon := intervalIntegral.integral_mono_on hNm_z0.le
    ((hint_tl.norm).const_mul (cs.ωm n * cs.Q n * cs.m n)) hint_rhs h_le_pt
  rw [intervalIntegral.integral_const_mul] at h_mon
  have h_int_bd : cs.ωm n * cs.Q n * (cs.m n * |∫ z in (N * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) *
      deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) /
      vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)|) ≤ (4 / 7 : ℝ) * C_t * N ^ (-7 / 4 : ℝ) := by
    calc cs.ωm n * cs.Q n * (cs.m n * |∫ z in (N * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) *
          deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)|)
        = (cs.ωm n * cs.Q n * cs.m n) * ‖∫ z in (N * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) *
            deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)‖ := by
          rw [Real.norm_eq_abs]; ring
      _ ≤ (cs.ωm n * cs.Q n * cs.m n) * ∫ z in (N * cs.m n)..ctx.z₀,
            ‖-(z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) * deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) /
              vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)‖ :=
          mul_le_mul_of_nonneg_left hnorm_int (mul_nonneg (mul_pos hωm_pos hQ_pos).le hm_pos.le)
      _ ≤ ∫ z in (N * cs.m n)..ctx.z₀, C_t * (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ) := h_mon
      _ = C_t * (cs.m n) ^ (7 / 4 : ℝ) * ∫ z in (N * cs.m n)..ctx.z₀, z ^ (-11 / 4 : ℝ) := by
          simp only [mul_assoc, intervalIntegral.integral_const_mul]
      _ ≤ C_t * (cs.m n) ^ (7 / 4 : ℝ) * ((4 / 7 : ℝ) * (N * cs.m n) ^ (-7 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_rpow_neg_11_4_le hNm_pos hNm_z0.le) (mul_nonneg hCt_nn (Real.rpow_nonneg hm_pos.le _))
      _ = (4 / 7 : ℝ) * C_t * ((cs.m n) ^ (7 / 4 : ℝ) * (cs.m n) ^ (-7 / 4 : ℝ)) * N ^ (-7 / 4 : ℝ) := by rw [hNm_pow]; ring
      _ = (4 / 7 : ℝ) * C_t * N ^ (-7 / 4 : ℝ) := by rw [hm_cancel, mul_one]
  have hv_Nm_pos : 0 < vBranch (cs.lp n) σ_s (N * cs.m n) (cs.m n) :=
    (mul_pos (mul_pos hcF2048_pos hNm_pos) (hωm_pos.trans_le (hpt.1 (N * cs.m n) ⟨le_rfl, hNm_z0.le⟩).2.1)).trans_le
      (hpt.1 (N * cs.m n) ⟨le_rfl, hNm_z0.le⟩).1
  have hω_div1 : cs.ωm n / omega (cs.lp n) (N * cs.m n) ≤ 1 :=
    (div_le_one (hωm_pos.trans_le (hpt.1 (N * cs.m n) ⟨le_rfl, hNm_z0.le⟩).2.1)).2
      (hpt.1 (N * cs.m n) ⟨le_rfl, hNm_z0.le⟩).2.1
  have hQ_Nm : cs.Q n * (N * cs.m n) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) ≤ N ^ (-7 / 4 : ℝ) := by
    calc cs.Q n * (N * cs.m n) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ))
        ≤ (cs.m n) ^ (7 / 4 : ℝ) * (N * cs.m n) ^ (-7 / 4 : ℝ) :=
          case1_neg1_Qzk_le hm_pos hN2 (ctx.ib n).hk_lo le_rfl
      _ = ((cs.m n) ^ (7 / 4 : ℝ) * (cs.m n) ^ (-7 / 4 : ℝ)) * N ^ (-7 / 4 : ℝ) := by rw [hNm_pow]; ring
      _ = N ^ (-7 / 4 : ℝ) := by rw [hm_cancel, one_mul]
  have h_end_bd : cs.ωm n * cs.Q n * (cs.m n * |N * ((N * cs.m n) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) /
      vBranch (cs.lp n) σ_s (N * cs.m n) (cs.m n))|) ≤ (1 / Real.sqrt (ctx.c_F / 2048)) * N ^ (-7 / 4 : ℝ) := by
    rw [abs_mul, abs_of_pos (by linarith), abs_div, abs_of_pos (Real.rpow_pos_of_pos hNm_pos _), abs_of_pos hv_Nm_pos]
    calc cs.ωm n * cs.Q n * (cs.m n * (N * ((N * cs.m n) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) /
          vBranch (cs.lp n) σ_s (N * cs.m n) (cs.m n))))
        = (cs.Q n * (N * cs.m n) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ))) *
            (cs.ωm n * (N * cs.m n) / vBranch (cs.lp n) σ_s (N * cs.m n) (cs.m n)) := by ring
      _ ≤ N ^ (-7 / 4 : ℝ) * ((1 / Real.sqrt (ctx.c_F / 2048)) * (cs.ωm n / omega (cs.lp n) (N * cs.m n))) :=
          mul_le_mul hQ_Nm hpt.2 (div_nonneg (mul_pos hωm_pos hNm_pos).le hv_Nm_pos.le) (Real.rpow_nonneg (by linarith) _)
      _ ≤ N ^ (-7 / 4 : ℝ) * ((1 / Real.sqrt (ctx.c_F / 2048)) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hω_div1 (one_div_nonneg.2 hcF2048_pos.le))
            (Real.rpow_nonneg (by linarith) _)
      _ = (1 / Real.sqrt (ctx.c_F / 2048)) * N ^ (-7 / 4 : ℝ) := by ring
  have htr :
      |((∫ z in (N * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) *
          deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)) -
        N * ((N * cs.m n) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s (N * cs.m n) (cs.m n)))| ≤
      |∫ z in (N * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) *
        deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)| +
      |N * ((N * cs.m n) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s (N * cs.m n) (cs.m n))| :=
    abs_sub _ _
  calc cs.ωm n * cs.Q n * (cs.m n *
        |((∫ z in (N * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) *
            deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)) -
          N * ((N * cs.m n) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s (N * cs.m n) (cs.m n)))|)
      ≤ cs.ωm n * cs.Q n * (cs.m n * (
          |∫ z in (N * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) *
            deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)| +
          |N * ((N * cs.m n) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s (N * cs.m n) (cs.m n))|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr hm_pos.le) (mul_pos hωm_pos hQ_pos).le
    _ = cs.ωm n * cs.Q n * (cs.m n * |∫ z in (N * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) *
          deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)|) +
        cs.ωm n * cs.Q n * (cs.m n * |N * ((N * cs.m n) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) /
          vBranch (cs.lp n) σ_s (N * cs.m n) (cs.m n))|) := by ring
    _ ≤ (4 / 7 : ℝ) * C_t * N ^ (-7 / 4 : ℝ) + (1 / Real.sqrt (ctx.c_F / 2048)) * N ^ (-7 / 4 : ℝ) :=
        add_le_add h_int_bd h_end_bd
    _ = ((4 / 7 : ℝ) * C_t + 1 / Real.sqrt (ctx.c_F / 2048)) * N ^ (-7 / 4 : ℝ) := by ring

private lemma case1_neg1_tail_branch_T (ctx : Case1Ctx) (M_F : ℝ) (hMF_nn : 0 ≤ M_F)
    (N : ℝ) (hN2 : 2 ≤ N) {n : ℕ}
    (hmN : ctx.seq.m n * N < ctx.z₀) (he_bd : (ctx.ib n).e ≤ Real.sqrt (ctx.c_F / 512) / 8)
    (hca : (1 - ctx.seq.ell0) / 2 ≤ 1 - ctx.seq.a n / ctx.seq.m n)
    (hFm : (ctx.seq.lp n).F (ctx.seq.m n) ≤ M_F * ctx.seq.m n * ctx.seq.ωm n ^ 2)
    {σ_s : ℝ} (hσs : σ_s = 1 ∨ σ_s = -1) :
    let cs := ctx.seq
    let T_tl := ∫ z in (N * cs.m n)..ctx.z₀,
      z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s z (cs.m n)
    let C_t := Real.exp (1 / 4 : ℝ) * M_F * ((1 - cs.ell0) / 2) ^ (-1 / 4 : ℝ) / (ctx.c_F / 2048) ^ (3 / 2 : ℝ)
    cs.ωm n * cs.Q n * T_tl ≤ ((4 / 7 : ℝ) * C_t + 1 / Real.sqrt (ctx.c_F / 2048)) * N ^ (-7 / 4 : ℝ) := by
  dsimp only
  let cs := ctx.seq
  have hN1 : 1 < N := by linarith
  have hcell_pos : 0 < (1 - cs.ell0) / 2 := half_pos (sub_pos.2 cs.hell0_lt)
  have hm_pos := cs.m_pos n
  have hωm_pos := cs.ωm_pos n
  have hNm_pos : 0 < N * cs.m n := mul_pos (by linarith) hm_pos
  have hNm_z0 : N * cs.m n < ctx.z₀ := by linarith [mul_comm N (cs.m n)]
  have hcF2048_pos : 0 < Real.sqrt (ctx.c_F / 2048) := Real.sqrt_pos.2 (div_pos ctx.hcF_pos (by norm_num))
  have hcF_32_nn : 0 ≤ (ctx.c_F / 2048) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (div_nonneg ctx.hcF_pos.le (by norm_num)) _
  let C_t := Real.exp (1 / 4 : ℝ) * M_F * ((1 - cs.ell0) / 2) ^ (-1 / 4 : ℝ) / (ctx.c_F / 2048) ^ (3 / 2 : ℝ)
  have hCt_nn : 0 ≤ C_t := div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hMF_nn)
    (Real.rpow_nonneg hcell_pos.le _)) hcF_32_nn
  have he_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by rw [ctx.hcF_eq n]; exact he_bd
  have hpt := case1_tail_pt_bound (ctx.ib n) hσs he_bd' (cs.hm_gt n) hN2 hmN hcell_pos hca hMF_nn hFm
  rw [ctx.hcF_eq n] at hpt
  have h_all_T := T_int_weight_integrable (ctx.ib n) hσs (cs.hm_gt n) (ctx.hm_z0 n) le_rfl (-1)
  have hmem : N * cs.m n ∈ Set.uIcc (cs.m n) ctx.z₀ := Set.mem_uIcc.2 (Or.inl ⟨by nlinarith [hm_pos, hN1], hNm_z0.le⟩)
  have hint_T := (h_all_T.mono_set (Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc)).const_mul (cs.ωm n * cs.Q n)
  have hint_rhs : IntervalIntegrable (fun z => (1 / Real.sqrt (ctx.c_F / 2048)) *
      (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ)) volume (N * cs.m n) ctx.z₀ :=
    ((rpow_neg_11_4_integrable hNm_pos hNm_z0.le).const_mul
      ((1 / Real.sqrt (ctx.c_F / 2048)) * (cs.m n) ^ (7 / 4 : ℝ))).congr_ae
      (Eventually.of_forall fun _ => by ring)
  have hpt_T : ∀ z ∈ Set.Icc (N * cs.m n) ctx.z₀,
      cs.ωm n * cs.Q n * (z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s z (cs.m n)) ≤
        (1 / Real.sqrt (ctx.c_F / 2048)) * (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ) := fun z hz => by
    have h_z := hpt.1 z hz
    have hz_pos : 0 < z := hNm_pos.trans_le hz.1
    have hv_pos : 0 < vBranch (cs.lp n) σ_s z (cs.m n) :=
      (mul_pos (mul_pos hcF2048_pos hz_pos) (hωm_pos.trans_le h_z.2.1)).trans_le h_z.1
    calc cs.ωm n * cs.Q n * (z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s z (cs.m n))
        = (cs.Q n * z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ))) * (cs.ωm n / vBranch (cs.lp n) σ_s z (cs.m n)) := by ring
      _ ≤ ((cs.m n) ^ (7 / 4 : ℝ) * z ^ (-7 / 4 : ℝ)) * ((1 / Real.sqrt (ctx.c_F / 2048)) / z) :=
          mul_le_mul (case1_neg1_Qzk_le hm_pos hN2 (ctx.ib n).hk_lo hz.1) h_z.2.2.1
            (div_nonneg hωm_pos.le hv_pos.le) (mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hz_pos.le _))
      _ = (1 / Real.sqrt (ctx.c_F / 2048)) * (cs.m n) ^ (7 / 4 : ℝ) * (z ^ (-7 / 4 : ℝ) * z ^ (-1 : ℝ)) := by
          rw [div_eq_mul_inv, Real.rpow_neg_one]; ring
      _ = _ := by rw [← Real.rpow_add hz_pos, show (-7 / 4 : ℝ) + (-1) = -11 / 4 by norm_num]
  have h_mon := intervalIntegral.integral_mono_on hNm_z0.le hint_T hint_rhs hpt_T
  rw [intervalIntegral.integral_const_mul] at h_mon
  have hNm_pow : (N * cs.m n) ^ (-7 / 4 : ℝ) = N ^ (-7 / 4 : ℝ) * (cs.m n) ^ (-7 / 4 : ℝ) :=
    Real.mul_rpow (by linarith) hm_pos.le
  have hm_cancel : (cs.m n) ^ (7 / 4 : ℝ) * (cs.m n) ^ (-7 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hm_pos, show (7 / 4 : ℝ) + (-7 / 4) = 0 by norm_num, Real.rpow_zero]
  have hT_le : cs.ωm n * cs.Q n * (∫ z in (N * cs.m n)..ctx.z₀,
      z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s z (cs.m n)) ≤
      (4 / 7 : ℝ) * (1 / Real.sqrt (ctx.c_F / 2048)) * N ^ (-7 / 4 : ℝ) := by
    calc cs.ωm n * cs.Q n * (∫ z in (N * cs.m n)..ctx.z₀,
          z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s z (cs.m n))
        ≤ ∫ z in (N * cs.m n)..ctx.z₀, (1 / Real.sqrt (ctx.c_F / 2048)) * (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ) := h_mon
      _ = (1 / Real.sqrt (ctx.c_F / 2048)) * (cs.m n) ^ (7 / 4 : ℝ) * ∫ z in (N * cs.m n)..ctx.z₀, z ^ (-11 / 4 : ℝ) := by
          simp only [mul_assoc, intervalIntegral.integral_const_mul]
      _ ≤ (1 / Real.sqrt (ctx.c_F / 2048)) * (cs.m n) ^ (7 / 4 : ℝ) * ((4 / 7 : ℝ) * (N * cs.m n) ^ (-7 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_rpow_neg_11_4_le hNm_pos hNm_z0.le)
            (mul_nonneg (one_div_nonneg.2 hcF2048_pos.le) (Real.rpow_nonneg hm_pos.le _))
      _ = (4 / 7 : ℝ) * (1 / Real.sqrt (ctx.c_F / 2048)) * ((cs.m n) ^ (7 / 4 : ℝ) * (cs.m n) ^ (-7 / 4 : ℝ)) *
            N ^ (-7 / 4 : ℝ) := by rw [hNm_pow]; ring
      _ = _ := by rw [hm_cancel, mul_one]
  have h47 : (4 / 7 : ℝ) * (1 / Real.sqrt (ctx.c_F / 2048)) * N ^ (-7 / 4 : ℝ) ≤
      (1 / Real.sqrt (ctx.c_F / 2048)) * N ^ (-7 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (one_div_nonneg.2 hcF2048_pos.le) (by norm_num))
      (Real.rpow_nonneg (by linarith) _)
  rw [add_mul]
  exact hT_le.trans (h47.trans (le_add_of_nonneg_left (by positivity)))

private lemma case1_neg1_tail_est (ctx : Case1Ctx) (M_F : ℝ) (hMF_nn : 0 ≤ M_F)
    (hFm_ev : ∀ᶠ n in atTop, (ctx.seq.lp n).F (ctx.seq.m n) ≤ M_F * ctx.seq.m n * ctx.seq.ωm n ^ 2)
    (N : ℝ) (hN2 : 2 ≤ N) :
    let cs := ctx.seq
    let C_tl := 2 * ((4 / 7 : ℝ) * (Real.exp (1 / 4 : ℝ) * M_F * ((1 - cs.ell0) / 2) ^ (-1 / 4 : ℝ) /
      (ctx.c_F / 2048) ^ (3 / 2 : ℝ)) + 1 / Real.sqrt (ctx.c_F / 2048))
    ∀ᶠ n in atTop,
      let d_tail := fun σ_s : ℝ =>
        (∫ z in (N * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) *
          deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)) -
        N * ((N * cs.m n) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s (N * cs.m n) (cs.m n))
      let T_tl := fun σ_s : ℝ =>
        ∫ z in (N * cs.m n)..ctx.z₀, z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s z (cs.m n)
      cs.ωm n * cs.Q n * (cs.m n * |d_tail 1 + d_tail (-1)|) ≤ C_tl * N ^ (-7 / 4 : ℝ) ∧
      cs.ωm n * cs.Q n * (T_tl 1 + T_tl (-1)) ≤ C_tl * N ^ (-7 / 4 : ℝ) := by
  dsimp only
  obtain ⟨hGE_ev, _⟩ := G_DG_and_E_limits ctx N (by linarith)
  filter_upwards [hGE_ev, hFm_ev] with n ⟨hmN, he_bd, hca, _, _⟩ hFm
  have hd1 := case1_neg1_tail_branch_d ctx M_F hMF_nn N hN2 hmN he_bd hca hFm (Or.inl rfl)
  have hdm1 := case1_neg1_tail_branch_d ctx M_F hMF_nn N hN2 hmN he_bd hca hFm (Or.inr rfl)
  have hT1 := case1_neg1_tail_branch_T ctx M_F hMF_nn N hN2 hmN he_bd hca hFm (Or.inl rfl)
  have hTm1 := case1_neg1_tail_branch_T ctx M_F hMF_nn N hN2 hmN he_bd hca hFm (Or.inr rfl)
  have hm_pos := ctx.seq.m_pos n
  have hωm_pos := ctx.seq.ωm_pos n
  have hQ_pos : 0 < ctx.seq.Q n := Real.rpow_pos_of_pos hm_pos _
  let d_tail := fun σ_s : ℝ =>
    (∫ z in (N * ctx.seq.m n)..ctx.z₀, -(z ^ ((ctx.seq.lp n).k * ((-1 : ℤ) : ℝ)) *
      deriv (fun x => thetaBranch (ctx.seq.lp n) σ_s z x) (ctx.seq.m n) /
      vBranch (ctx.seq.lp n) σ_s z (ctx.seq.m n) ^ 3)) -
    N * ((N * ctx.seq.m n) ^ ((ctx.seq.lp n).k * ((-1 : ℤ) : ℝ)) /
      vBranch (ctx.seq.lp n) σ_s (N * ctx.seq.m n) (ctx.seq.m n))
  have htr := abs_add_le (d_tail 1) (d_tail (-1))
  constructor
  · have hmul : ctx.seq.ωm n * ctx.seq.Q n * (ctx.seq.m n * |d_tail 1 + d_tail (-1)|) ≤
        ctx.seq.ωm n * ctx.seq.Q n * (ctx.seq.m n * |d_tail 1|) +
        ctx.seq.ωm n * ctx.seq.Q n * (ctx.seq.m n * |d_tail (-1)|) := by
      nlinarith [htr, mul_pos (mul_pos hωm_pos hQ_pos) hm_pos]
    change ctx.seq.ωm n * ctx.seq.Q n * (ctx.seq.m n * |d_tail 1 + d_tail (-1)|) ≤ _
    change ctx.seq.ωm n * ctx.seq.Q n * (ctx.seq.m n * |d_tail 1|) ≤ _ at hd1
    change ctx.seq.ωm n * ctx.seq.Q n * (ctx.seq.m n * |d_tail (-1)|) ≤ _ at hdm1
    linarith [hmul, hd1, hdm1]
  · linarith [hT1, hTm1]

private lemma case1_Fm_bound_ev (ctx : Case1Ctx) :
    ∃ M_F : ℝ, 0 < M_F ∧
      ∀ᶠ n in atTop, (ctx.seq.lp n).F (ctx.seq.m n) ≤ M_F * ctx.seq.m n * ctx.seq.ωm n ^ 2 := by
  obtain ⟨M_F, hMF_pos, hMF_ev, _⟩ := F_DF_bounds_and_limits ctx 2 (by norm_num)
  refine ⟨M_F, hMF_pos, ?_⟩
  filter_upwards [hMF_ev] with n hMF
  have h1 := (hMF 1 ⟨le_rfl, by norm_num⟩).1
  have hmω_pos : 0 < ctx.seq.m n * ctx.seq.ωm n ^ 2 := mul_pos (ctx.seq.m_pos n) (pow_pos (ctx.seq.ωm_pos n) 2)
  rw [mul_one, abs_div, abs_of_pos hmω_pos] at h1
  linarith [(div_le_iff₀ hmω_pos).1 h1, le_abs_self ((ctx.seq.lp n).F (ctx.seq.m n))]

private lemma case1_T0_omega_pos_lower (ctx : Case1Ctx) :
    let A_02 := 2 * ∫ r in (1 : ℝ)..2, r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 ctx.seq.lam0 ctx.seq.ell0 r
    0 < A_02 ∧ ∀ᶠ n in atTop, A_02 / 2 ≤ ctx.seq.ωm n * T_int (ctx.seq.lp n) ctx.z₀ (ctx.seq.m n) 0 := by
  dsimp only
  let cs := ctx.seq
  let A_02 := 2 * ∫ r in (1 : ℝ)..2, r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r
  have hA02_pos : 0 < A_02 :=
    mul_pos two_pos (case1_trunc_lim_pos cs.hlam0_nn cs.hlam0_le cs.hell0_nn cs.hell0_lt (by norm_num) 0 (Or.inr (Or.inl rfl)))
  obtain ⟨hT02_t, _⟩ := trunc_limits ctx 2 (by norm_num) 0 (Or.inr (Or.inl rfl))
  obtain ⟨hGE_2, _⟩ := G_DG_and_E_limits ctx 2 (by norm_num)
  refine ⟨hA02_pos, ?_⟩
  filter_upwards [hGE_2, hT02_t (Ioi_mem_nhds (half_lt_self hA02_pos))] with n ⟨hmN, he_bd, _, _, _⟩ hT2
  have he_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by rw [ctx.hcF_eq n]; exact he_bd
  have hsp := case1_T_and_deriv_split (ctx.ib n) he_bd' (cs.hm_gt n) (by norm_num : (1 : ℝ) < 2) hmN 0
  simp only [Int.cast_zero, neg_zero, Real.rpow_zero, mul_one] at hT2
  have hge : cs.ωm n * ((∫ r in (1 : ℝ)..2, (cs.m n * r) ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) /
      wBranch (cs.lp n) 1 r (cs.m n)) +
      (∫ r in (1 : ℝ)..2, (cs.m n * r) ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) / wBranch (cs.lp n) (-1) r (cs.m n))) ≤
      cs.ωm n * T_int (cs.lp n) ctx.z₀ (cs.m n) 0 := by
    rw [hsp.1]; exact mul_le_mul_of_nonneg_left (by linarith [hsp.2.1, hsp.2.2.1]) (cs.ωm_pos n).le
  simpa only [A_02, Int.cast_zero] using hT2.le.trans (by simpa only [Int.cast_zero] using hge)

private lemma case1_neg1_slope (ctx : Case1Ctx) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      ctx.seq.m n * deriv (fun m => T_int (ctx.seq.lp n) ctx.z₀ m (-1)) (ctx.seq.m n) /
        T_int (ctx.seq.lp n) ctx.z₀ (ctx.seq.m n) (-1) ≤ -2 + ε := by
  let cs := ctx.seq
  obtain ⟨M_F, hMF_pos, hFm_ev⟩ := case1_Fm_bound_ev ctx
  have hcell_pos : 0 < (1 - cs.ell0) / 2 := half_pos (sub_pos.2 cs.hell0_lt)
  let C_tl := 2 * ((4 / 7 : ℝ) * (Real.exp (1 / 4 : ℝ) * M_F * ((1 - cs.ell0) / 2) ^ (-1 / 4 : ℝ) /
    (ctx.c_F / 2048) ^ (3 / 2 : ℝ)) + 1 / Real.sqrt (ctx.c_F / 2048))
  have hCtl_pos : 0 < C_tl := by
    have hcF := ctx.hcF_pos
    positivity
  let A_2 : ℝ := 2 * ∫ r in (1 : ℝ)..2, r ^ (2 * ((-1 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r
  have hA2_pos : 0 < A_2 :=
    mul_pos two_pos (case1_trunc_lim_pos cs.hlam0_nn cs.hlam0_le cs.hell0_nn cs.hell0_lt (by norm_num) (-1) (Or.inl rfl))
  obtain ⟨hT2_t, _⟩ := trunc_limits ctx 2 (by norm_num) (-1) (Or.inl rfl)
  obtain ⟨hGE_2, _⟩ := G_DG_and_E_limits ctx 2 (by norm_num)
  have hT_lo_ev : ∀ᶠ n in atTop, A_2 / 2 ≤ cs.ωm n * cs.Q n * T_int (cs.lp n) ctx.z₀ (cs.m n) (-1) := by
    filter_upwards [hGE_2, hT2_t (Ioi_mem_nhds (half_lt_self hA2_pos))] with n ⟨hmN, he_bd, _, _, _⟩ hT2
    have hhe_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by rw [ctx.hcF_eq n]; exact he_bd
    have hsp := case1_T_and_deriv_split (ctx.ib n) hhe_bd' (cs.hm_gt n) (by norm_num : (1 : ℝ) < 2) hmN (-1)
    simp only [Int.cast_neg, Int.cast_one, neg_neg, Real.rpow_one] at hT2
    have hωQ_nn : 0 ≤ cs.ωm n * cs.Q n := mul_nonneg (cs.ωm_pos n).le (Real.rpow_pos_of_pos (cs.m_pos n) _).le
    have hge : cs.ωm n * cs.Q n * ((∫ r in (1 : ℝ)..2, (cs.m n * r) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) /
        wBranch (cs.lp n) 1 r (cs.m n)) +
        (∫ r in (1 : ℝ)..2, (cs.m n * r) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / wBranch (cs.lp n) (-1) r (cs.m n))) ≤
        cs.ωm n * cs.Q n * T_int (cs.lp n) ctx.z₀ (cs.m n) (-1) := by
      rw [hsp.1]; exact mul_le_mul_of_nonneg_left (by linarith [hsp.2.1, hsp.2.2.1]) hωQ_nn
    simpa only [A_2, Int.cast_neg, Int.cast_one] using hT2.le.trans (by simpa only [Int.cast_neg, Int.cast_one] using hge)
  intro ε hε
  obtain ⟨N_nat, hN_gt⟩ := exists_nat_gt (max 2 (12 * C_tl / (ε * A_2)) ^ (4 / 7 : ℝ))
  let N : ℝ := max 2 (N_nat : ℝ)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN1 : 1 < N := by linarith
  have hN_pow : 3 * (C_tl * N ^ (-7 / 4 : ℝ)) ≤ ε * A_2 / 4 := by
    have hgt1 : max 2 (12 * C_tl / (ε * A_2)) ^ (4 / 7 : ℝ) < N := hN_gt.trans_le (le_max_right _ _)
    have hpow_hi : 12 * C_tl / (ε * A_2) ≤ N ^ (7 / 4 : ℝ) := by
      have hnon : 0 ≤ max 2 (12 * C_tl / (ε * A_2)) := le_max_of_le_left (by norm_num)
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hnon _) hgt1.le (by norm_num : (0 : ℝ) ≤ 7 / 4)
      rw [← Real.rpow_mul hnon, show (4 / 7 : ℝ) * (7 / 4) = 1 by norm_num, Real.rpow_one] at h1
      exact (le_max_right _ _).trans h1
    have hN74_pos : 0 < N ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    rw [show (-7 / 4 : ℝ) = -(7 / 4) by norm_num, Real.rpow_neg (by linarith),
      show 3 * (C_tl * (N ^ (7 / 4 : ℝ))⁻¹) = (3 * C_tl) / N ^ (7 / 4 : ℝ) by ring, div_le_iff₀ hN74_pos]
    have h2 : 12 * C_tl ≤ ε * A_2 * N ^ (7 / 4 : ℝ) := by
      have h' := (div_le_iff₀ (mul_pos hε hA2_pos)).1 hpow_hi
      linarith
    linarith
  obtain ⟨hGE_N, _⟩ := G_DG_and_E_limits ctx N hN1.le
  obtain ⟨hTN_t, hdTN_t⟩ := trunc_limits ctx N hN1 (-1) (Or.inl rfl)
  let A_N := 2 * ∫ r in (1 : ℝ)..N, r ^ (2 * ((-1 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r
  let B_N := 2 * ∫ r in (1 : ℝ)..N,
    (r ^ (2 * ((-1 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r) * (2 * ((-1 : ℤ) : ℝ) - ell_case1 cs.lam0 cs.ell0 r)
  have hBN_le : B_N + 2 * A_N ≤ 0 := by
    have hintA := case1_trunc_A_integrable cs.hlam0_nn cs.hlam0_le cs.hell0_nn cs.hell0_lt hN1 (-1)
    have hintB := case1_trunc_B_integrable cs.hlam0_nn cs.hlam0_le cs.hell0_nn cs.hell0_lt hN1 (-1) (Or.inl rfl)
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hN1.le hintB (hintA.const_mul (-2)) fun r hr => by
      have hr0 : 0 < r := zero_lt_one.trans hr.1
      have hW_pos := W_case1_pos cs.hlam0_nn cs.hlam0_le cs.hell0_nn cs.hell0_lt hr.1
      have hel_nn := (ell_case1_props cs.hlam0_nn cs.hlam0_le cs.hell0_nn cs.hell0_lt hr.1).1
      have hrp_nn : 0 ≤ r ^ (2 * ((-1 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r :=
        div_nonneg (Real.rpow_nonneg hr0.le _) hW_pos.le
      have hel : 2 * ((-1 : ℤ) : ℝ) - ell_case1 cs.lam0 cs.ell0 r ≤ -2 := by
        have h21 : (2 * ((-1 : ℤ) : ℝ) : ℝ) = -2 := by norm_num
        linarith [hel_nn, h21]
      calc (r ^ (2 * ((-1 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r) * (2 * ((-1 : ℤ) : ℝ) - ell_case1 cs.lam0 cs.ell0 r)
          ≤ (r ^ (2 * ((-1 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r) * (-2) :=
            mul_le_mul_of_nonneg_left hel hrp_nn
        _ = (-2) * (r ^ (2 * ((-1 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r) := by ring
    rw [intervalIntegral.integral_const_mul] at hmono
    dsimp [A_N, B_N]; linarith
  have hbr_t : Tendsto (fun n => cs.ωm n * cs.Q n * (cs.m n *
      ((∫ r in (1 : ℝ)..N, ((cs.m n * r) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) /
          (cs.m n * wBranch (cs.lp n) 1 r (cs.m n))) *
        ((cs.lp n).k * ((-1 : ℤ) : ℝ) - UBranch (cs.lp n) 1 r (cs.m n) /
          wBranch (cs.lp n) 1 r (cs.m n) ^ 2)) +
       (∫ r in (1 : ℝ)..N, ((cs.m n * r) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) /
          (cs.m n * wBranch (cs.lp n) (-1) r (cs.m n))) *
        ((cs.lp n).k * ((-1 : ℤ) : ℝ) - UBranch (cs.lp n) (-1) r (cs.m n) /
          wBranch (cs.lp n) (-1) r (cs.m n) ^ 2))) +
      2 * ((∫ r in (1 : ℝ)..N, (cs.m n * r) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) /
          wBranch (cs.lp n) 1 r (cs.m n)) +
        (∫ r in (1 : ℝ)..N, (cs.m n * r) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) /
          wBranch (cs.lp n) (-1) r (cs.m n))))) atTop (𝓝 (B_N + 2 * A_N)) := by
    have hT' := hTN_t.const_mul 2
    change Tendsto _ atTop (𝓝 B_N) at hdTN_t
    change Tendsto _ atTop (𝓝 (2 * A_N)) at hT'
    have hsum := hdTN_t.add hT'
    refine hsum.congr fun n => ?_
    simp only [Int.cast_neg, Int.cast_one, neg_neg, Real.rpow_one]
    ring
  have hbr_ev := hbr_t (Iio_mem_nhds (by linarith [mul_pos hε hA2_pos] : B_N + 2 * A_N < ε * A_2 / 4))
  have htl_ev := case1_neg1_tail_est ctx M_F hMF_pos.le hFm_ev N hN2
  filter_upwards [hGE_N, hT_lo_ev, hbr_ev, htl_ev] with n ⟨hmN, he_bd, _, _, _⟩ hT_lo hbr htl
  have he_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by rw [ctx.hcF_eq n]; exact he_bd
  have hsp := case1_T_and_deriv_split (ctx.ib n) he_bd' (cs.hm_gt n) hN1 hmN (-1)
  have hωQ_pos : 0 < cs.ωm n * cs.Q n := mul_pos (cs.ωm_pos n) (Real.rpow_pos_of_pos (cs.m_pos n) _)
  have hT_pos : 0 < T_int (cs.lp n) ctx.z₀ (cs.m n) (-1) :=
    pos_of_mul_pos_right ((half_pos hA2_pos).trans_le hT_lo) hωQ_pos.le
  have hbr_le : cs.ωm n * cs.Q n * (cs.m n *
      ((∫ r in (1 : ℝ)..N, ((cs.m n * r) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) /
          (cs.m n * wBranch (cs.lp n) 1 r (cs.m n))) *
        ((cs.lp n).k * ((-1 : ℤ) : ℝ) - UBranch (cs.lp n) 1 r (cs.m n) /
          wBranch (cs.lp n) 1 r (cs.m n) ^ 2)) +
       (∫ r in (1 : ℝ)..N, ((cs.m n * r) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) /
          (cs.m n * wBranch (cs.lp n) (-1) r (cs.m n))) *
        ((cs.lp n).k * ((-1 : ℤ) : ℝ) - UBranch (cs.lp n) (-1) r (cs.m n) /
          wBranch (cs.lp n) (-1) r (cs.m n) ^ 2))) +
      2 * ((∫ r in (1 : ℝ)..N, (cs.m n * r) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) /
          wBranch (cs.lp n) 1 r (cs.m n)) +
        (∫ r in (1 : ℝ)..N, (cs.m n * r) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) /
          wBranch (cs.lp n) (-1) r (cs.m n)))) ≤ ε * A_2 / 4 := (Set.mem_preimage.1 hbr).le
  have hsum_le : cs.ωm n * cs.Q n * (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m (-1)) (cs.m n) +
      2 * T_int (cs.lp n) ctx.z₀ (cs.m n) (-1)) ≤ ε * (cs.ωm n * cs.Q n * T_int (cs.lp n) ctx.z₀ (cs.m n) (-1)) := by
    dsimp only at hsp htl
    have htl1_nn : cs.ωm n * cs.Q n * (cs.m n * _) ≤ C_tl * N ^ (-7 / 4 : ℝ) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) (cs.m_pos n).le) hωQ_pos.le).trans htl.1
    calc cs.ωm n * cs.Q n * (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m (-1)) (cs.m n) +
          2 * T_int (cs.lp n) ctx.z₀ (cs.m n) (-1))
        = (cs.ωm n * cs.Q n * (cs.m n *
            ((∫ r in (1 : ℝ)..N, ((cs.m n * r) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) /
                (cs.m n * wBranch (cs.lp n) 1 r (cs.m n))) *
              ((cs.lp n).k * ((-1 : ℤ) : ℝ) - UBranch (cs.lp n) 1 r (cs.m n) /
                wBranch (cs.lp n) 1 r (cs.m n) ^ 2)) +
             (∫ r in (1 : ℝ)..N, ((cs.m n * r) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) /
                (cs.m n * wBranch (cs.lp n) (-1) r (cs.m n))) *
              ((cs.lp n).k * ((-1 : ℤ) : ℝ) - UBranch (cs.lp n) (-1) r (cs.m n) /
                wBranch (cs.lp n) (-1) r (cs.m n) ^ 2))) +
            2 * ((∫ r in (1 : ℝ)..N, (cs.m n * r) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) /
                wBranch (cs.lp n) 1 r (cs.m n)) +
              (∫ r in (1 : ℝ)..N, (cs.m n * r) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) /
                wBranch (cs.lp n) (-1) r (cs.m n))))) +
          cs.ωm n * cs.Q n * (cs.m n * (
            ((∫ z in (N * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) *
              deriv (fun x => thetaBranch (cs.lp n) 1 z x) (cs.m n) / vBranch (cs.lp n) 1 z (cs.m n) ^ 3)) -
              N * ((N * cs.m n) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) 1 (N * cs.m n) (cs.m n))) +
            ((∫ z in (N * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) *
              deriv (fun x => thetaBranch (cs.lp n) (-1) z x) (cs.m n) / vBranch (cs.lp n) (-1) z (cs.m n) ^ 3)) -
              N * ((N * cs.m n) ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) (-1) (N * cs.m n) (cs.m n))))) +
          2 * (cs.ωm n * cs.Q n * (
            (∫ z in (N * cs.m n)..ctx.z₀, z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) 1 z (cs.m n)) +
            (∫ z in (N * cs.m n)..ctx.z₀, z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) (-1) z (cs.m n)))) := by
          rw [hsp.2.2.2, hsp.1]; ring
      _ ≤ ε * A_2 / 4 + C_tl * N ^ (-7 / 4 : ℝ) + 2 * (C_tl * N ^ (-7 / 4 : ℝ)) :=
          add_le_add (add_le_add hbr_le htl1_nn) (mul_le_mul_of_nonneg_left htl.2 (by norm_num))
      _ = ε * A_2 / 4 + 3 * (C_tl * N ^ (-7 / 4 : ℝ)) := by ring
      _ ≤ ε * (A_2 / 2) := by linarith [hN_pow]
      _ ≤ ε * (cs.ωm n * cs.Q n * T_int (cs.lp n) ctx.z₀ (cs.m n) (-1)) := mul_le_mul_of_nonneg_left hT_lo hε.le
  have hdiv := (div_le_iff₀ (mul_pos hωQ_pos hT_pos)).2 hsum_le
  have h_eq : cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m (-1)) (cs.m n) /
      T_int (cs.lp n) ctx.z₀ (cs.m n) (-1) + 2 =
      (cs.ωm n * cs.Q n * (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m (-1)) (cs.m n) +
        2 * T_int (cs.lp n) ctx.z₀ (cs.m n) (-1))) /
      (cs.ωm n * cs.Q n * T_int (cs.lp n) ctx.z₀ (cs.m n) (-1)) := by
    rw [div_add' _ _ _ hT_pos.ne', ← mul_div_mul_left _ _ hωQ_pos.ne']
  linarith [hdiv, h_eq]

private lemma case1_one_tail_branch (ctx : Case1Ctx) (M_F : ℝ) (hMF_nn : 0 ≤ M_F) {n : ℕ}
    (hmN : ctx.seq.m n * 2 < ctx.z₀) (he_bd : (ctx.ib n).e ≤ Real.sqrt (ctx.c_F / 512) / 8)
    (hca : (1 - ctx.seq.ell0) / 2 ≤ 1 - ctx.seq.a n / ctx.seq.m n)
    (hFm : (ctx.seq.lp n).F (ctx.seq.m n) ≤ M_F * ctx.seq.m n * ctx.seq.ωm n ^ 2)
    {σ_s : ℝ} (hσs : σ_s = 1 ∨ σ_s = -1) :
    ctx.seq.ωm n * (ctx.seq.m n * |(∫ z in (2 * ctx.seq.m n)..ctx.z₀,
        -(z ^ ((ctx.seq.lp n).k * ((1 : ℤ) : ℝ)) *
          deriv (fun x => thetaBranch (ctx.seq.lp n) σ_s z x) (ctx.seq.m n) /
          vBranch (ctx.seq.lp n) σ_s z (ctx.seq.m n) ^ 3)) -
      2 * ((2 * ctx.seq.m n) ^ ((ctx.seq.lp n).k * ((1 : ℤ) : ℝ)) /
        vBranch (ctx.seq.lp n) σ_s (2 * ctx.seq.m n) (ctx.seq.m n))|) ≤
      (Real.exp (1 / 4 : ℝ) * M_F * ((1 - ctx.seq.ell0) / 2) ^ (-1 / 4 : ℝ) / (ctx.c_F / 2048) ^ (3 / 2 : ℝ)) *
        Real.sqrt (2 * ctx.z₀) * (ctx.seq.m n) ^ (5 / 4 : ℝ) +
      (1 / Real.sqrt (ctx.c_F / 2048)) * (2 * ctx.seq.m n) ^ (ctx.seq.lp n).k := by
  let cs := ctx.seq
  have hcell_pos : 0 < (1 - cs.ell0) / 2 := half_pos (sub_pos.2 cs.hell0_lt)
  have hm_pos := cs.m_pos n
  have hωm_pos := cs.ωm_pos n
  have h2m_pos : 0 < 2 * cs.m n := by linarith
  have h2m_z0 : 2 * cs.m n < ctx.z₀ := by linarith
  have hcF2048_pos : 0 < Real.sqrt (ctx.c_F / 2048) := Real.sqrt_pos.2 (div_pos ctx.hcF_pos (by norm_num))
  have hcF_32_nn : 0 ≤ (ctx.c_F / 2048) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (div_nonneg ctx.hcF_pos.le (by norm_num)) _
  let C_t := Real.exp (1 / 4 : ℝ) * M_F * ((1 - cs.ell0) / 2) ^ (-1 / 4 : ℝ) / (ctx.c_F / 2048) ^ (3 / 2 : ℝ)
  have hCt_nn : 0 ≤ C_t := div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hMF_nn)
    (Real.rpow_nonneg hcell_pos.le _)) hcF_32_nn
  have he_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by rw [ctx.hcF_eq n]; exact he_bd
  have hti := hasDerivAt_T_int_case1 (ctx.ib n) he_bd' (cs.hm_gt n) (by norm_num : (1 : ℝ) < 2) hmN 1
  have hpt := case1_tail_pt_bound (ctx.ib n) hσs he_bd' (cs.hm_gt n) le_rfl hmN hcell_pos hca hMF_nn hFm
  rw [ctx.hcF_eq n] at hpt
  have hint_tl : IntervalIntegrable (fun z => -(z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) *
      deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3))
      volume (2 * cs.m n) ctx.z₀ := by
    rcases hσs with rfl | rfl; exact hti.2.2.1; exact hti.2.2.2.1
  have hnorm_int := intervalIntegral.norm_integral_le_integral_norm (μ := volume) h2m_z0.le
    (f := fun z => -(z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) *
      deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3))
  have hint_inv : IntervalIntegrable (fun z => C_t * (cs.m n) ^ (7 / 4 : ℝ) * z⁻¹) volume (2 * cs.m n) ctx.z₀ :=
    ((intervalIntegral.intervalIntegrable_inv (fun z hz => by
      rw [Set.uIcc_of_le h2m_z0.le] at hz; exact (h2m_pos.trans_le hz.1).ne') continuousOn_id).const_mul
      (C_t * (cs.m n) ^ (7 / 4 : ℝ))).congr_ae (Eventually.of_forall fun _ => rfl)
  have hpt_le : ∀ z ∈ Set.Icc (2 * cs.m n) ctx.z₀,
      cs.ωm n * cs.m n * ‖-(z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) *
        deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)‖ ≤
        C_t * (cs.m n) ^ (7 / 4 : ℝ) * z⁻¹ := fun z hz => by
    have h_z := hpt.1 z hz
    have hz_pos : 0 < z := h2m_pos.trans_le hz.1
    have hz_le1 : z ≤ 1 := hz.2.trans ctx.hz0_le1
    have hω_div1 : cs.ωm n / omega (cs.lp n) z ≤ 1 := (div_le_one (hωm_pos.trans_le h_z.2.1)).2 h_z.2.1
    have hv_pos : 0 < vBranch (cs.lp n) σ_s z (cs.m n) :=
      (mul_pos (mul_pos hcF2048_pos hz_pos) (hωm_pos.trans_le h_z.2.1)).trans_le h_z.1
    have hzk_le : z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) * z ^ (-11 / 4 : ℝ) ≤ z⁻¹ := by
      rw [Int.cast_one, mul_one, ← Real.rpow_add hz_pos, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hz_pos hz_le1 (by linarith [(ctx.ib n).hk_lo])
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hz_pos _),
      abs_of_pos (pow_pos hv_pos 3)]
    calc cs.ωm n * cs.m n * (z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) *
          |deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n)| / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)
        = z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) * (cs.ωm n * cs.m n *
            |deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n)| / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3) := by ring
      _ ≤ z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) *
            (C_t * (cs.ωm n / omega (cs.lp n) z) * (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left h_z.2.2.2 (Real.rpow_nonneg hz_pos.le _)
      _ ≤ z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) * (C_t * 1 * (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hω_div1 hCt_nn) (Real.rpow_nonneg hm_pos.le _))
            (Real.rpow_nonneg hz_pos.le _)) (Real.rpow_nonneg hz_pos.le _)
      _ = C_t * (cs.m n) ^ (7 / 4 : ℝ) * (z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) * z ^ (-11 / 4 : ℝ)) := by ring
      _ ≤ C_t * (cs.m n) ^ (7 / 4 : ℝ) * z⁻¹ :=
          mul_le_mul_of_nonneg_left hzk_le (mul_nonneg hCt_nn (Real.rpow_nonneg hm_pos.le _))
  have h_mon := intervalIntegral.integral_mono_on h2m_z0.le ((hint_tl.norm).const_mul (cs.ωm n * cs.m n)) hint_inv hpt_le
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h_mon
  have hlog_le : Real.log (ctx.z₀ / (2 * cs.m n)) ≤ 2 * Real.sqrt (ctx.z₀ / (2 * cs.m n)) := by
    have hrp : 0 < Real.sqrt (ctx.z₀ / (2 * cs.m n)) := Real.sqrt_pos.2 (div_pos ctx.hz0_pos h2m_pos)
    have h1 := Real.log_le_sub_one_of_pos hrp
    have h2 := Real.log_sqrt (div_pos ctx.hz0_pos h2m_pos).le
    linarith
  have hm_rt : (cs.m n) ^ (7 / 4 : ℝ) * (2 * Real.sqrt (ctx.z₀ / (2 * cs.m n))) =
      Real.sqrt (2 * ctx.z₀) * (cs.m n) ^ (5 / 4 : ℝ) := by
    have h4m : Real.sqrt (4 * cs.m n) = 2 * (cs.m n) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (ctx.z₀ / (2 * cs.m n)) = Real.sqrt (2 * ctx.z₀) / (2 * (cs.m n) ^ (1 / 2 : ℝ)) := by
      rw [show ctx.z₀ / (2 * cs.m n) = (2 * ctx.z₀) / (4 * cs.m n) by ring,
        Real.sqrt_div (by linarith [ctx.hz0_pos]), h4m]
    rw [hsq, show (cs.m n) ^ (7 / 4 : ℝ) * (2 * (Real.sqrt (2 * ctx.z₀) / (2 * (cs.m n) ^ (1 / 2 : ℝ)))) =
        Real.sqrt (2 * ctx.z₀) * ((cs.m n) ^ (7 / 4 : ℝ) * (cs.m n) ^ (-1 / 2 : ℝ)) by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hm_pos.le]; field_simp [hm_pos.ne'],
      ← Real.rpow_add hm_pos]
    norm_num
  have h_int_bd : cs.ωm n * (cs.m n * |∫ z in (2 * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) *
      deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)|) ≤
      C_t * Real.sqrt (2 * ctx.z₀) * (cs.m n) ^ (5 / 4 : ℝ) := by
    calc cs.ωm n * (cs.m n * |∫ z in (2 * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) *
          deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)|)
        = (cs.ωm n * cs.m n) * ‖∫ z in (2 * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) *
            deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)‖ := by
          rw [Real.norm_eq_abs]; ring
      _ ≤ (cs.ωm n * cs.m n) * ∫ z in (2 * cs.m n)..ctx.z₀, ‖-(z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) *
            deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)‖ :=
          mul_le_mul_of_nonneg_left hnorm_int (mul_pos hωm_pos hm_pos).le
      _ ≤ C_t * (cs.m n) ^ (7 / 4 : ℝ) * ∫ z in (2 * cs.m n)..ctx.z₀, z⁻¹ := h_mon
      _ = C_t * (cs.m n) ^ (7 / 4 : ℝ) * Real.log (ctx.z₀ / (2 * cs.m n)) := by
          rw [integral_inv_of_pos h2m_pos ctx.hz0_pos]
      _ ≤ C_t * (cs.m n) ^ (7 / 4 : ℝ) * (2 * Real.sqrt (ctx.z₀ / (2 * cs.m n))) :=
          mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hCt_nn (Real.rpow_nonneg hm_pos.le _))
      _ = C_t * Real.sqrt (2 * ctx.z₀) * (cs.m n) ^ (5 / 4 : ℝ) := by rw [mul_assoc, hm_rt]; ring
  have hv2m_pos : 0 < vBranch (cs.lp n) σ_s (2 * cs.m n) (cs.m n) :=
    (mul_pos (mul_pos hcF2048_pos h2m_pos) (hωm_pos.trans_le (hpt.1 (2 * cs.m n) ⟨le_rfl, h2m_z0.le⟩).2.1)).trans_le
      (hpt.1 (2 * cs.m n) ⟨le_rfl, h2m_z0.le⟩).1
  have hω_div1 : cs.ωm n / omega (cs.lp n) (2 * cs.m n) ≤ 1 :=
    (div_le_one (hωm_pos.trans_le (hpt.1 (2 * cs.m n) ⟨le_rfl, h2m_z0.le⟩).2.1)).2
      (hpt.1 (2 * cs.m n) ⟨le_rfl, h2m_z0.le⟩).2.1
  have h_end_bd : cs.ωm n * (cs.m n * |2 * ((2 * cs.m n) ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) /
      vBranch (cs.lp n) σ_s (2 * cs.m n) (cs.m n))|) ≤
      (1 / Real.sqrt (ctx.c_F / 2048)) * (2 * cs.m n) ^ (cs.lp n).k := by
    rw [abs_mul, abs_of_pos two_pos, abs_div, abs_of_pos (Real.rpow_pos_of_pos h2m_pos _), abs_of_pos hv2m_pos,
      Int.cast_one, mul_one]
    calc cs.ωm n * (cs.m n * (2 * ((2 * cs.m n) ^ (cs.lp n).k / vBranch (cs.lp n) σ_s (2 * cs.m n) (cs.m n))))
        = (cs.ωm n * (2 * cs.m n) / vBranch (cs.lp n) σ_s (2 * cs.m n) (cs.m n)) * (2 * cs.m n) ^ (cs.lp n).k := by ring
      _ ≤ ((1 / Real.sqrt (ctx.c_F / 2048)) * (cs.ωm n / omega (cs.lp n) (2 * cs.m n))) *
            (2 * cs.m n) ^ (cs.lp n).k := mul_le_mul_of_nonneg_right hpt.2 (Real.rpow_nonneg h2m_pos.le _)
      _ ≤ ((1 / Real.sqrt (ctx.c_F / 2048)) * 1) * (2 * cs.m n) ^ (cs.lp n).k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hω_div1 (one_div_nonneg.2 hcF2048_pos.le))
            (Real.rpow_nonneg h2m_pos.le _)
      _ = (1 / Real.sqrt (ctx.c_F / 2048)) * (2 * cs.m n) ^ (cs.lp n).k := by ring
  have htr :
      |((∫ z in (2 * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) *
          deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)) -
        2 * ((2 * cs.m n) ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s (2 * cs.m n) (cs.m n)))| ≤
      |∫ z in (2 * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) *
        deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)| +
      |2 * ((2 * cs.m n) ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s (2 * cs.m n) (cs.m n))| :=
    abs_sub _ _
  calc cs.ωm n * (cs.m n *
        |((∫ z in (2 * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) *
            deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)) -
          2 * ((2 * cs.m n) ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s (2 * cs.m n) (cs.m n)))|)
      ≤ cs.ωm n * (cs.m n * (
          |∫ z in (2 * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) *
            deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)| +
          |2 * ((2 * cs.m n) ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s (2 * cs.m n) (cs.m n))|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr hm_pos.le) hωm_pos.le
    _ = cs.ωm n * (cs.m n * |∫ z in (2 * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) *
          deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)|) +
        cs.ωm n * (cs.m n * |2 * ((2 * cs.m n) ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) /
          vBranch (cs.lp n) σ_s (2 * cs.m n) (cs.m n))|) := by ring
    _ ≤ C_t * Real.sqrt (2 * ctx.z₀) * (cs.m n) ^ (5 / 4 : ℝ) +
          (1 / Real.sqrt (ctx.c_F / 2048)) * (2 * cs.m n) ^ (cs.lp n).k :=
        add_le_add h_int_bd h_end_bd

private lemma case1_one_in_tendsto_zero (ctx : Case1Ctx) :
    Tendsto (fun n => ctx.seq.ωm n * (ctx.seq.m n * ((∫ r in (1 : ℝ)..2,
      ((ctx.seq.m n * r) ^ ((ctx.seq.lp n).k * ((1 : ℤ) : ℝ)) /
          (ctx.seq.m n * wBranch (ctx.seq.lp n) 1 r (ctx.seq.m n))) *
        ((ctx.seq.lp n).k * ((1 : ℤ) : ℝ) - UBranch (ctx.seq.lp n) 1 r (ctx.seq.m n) /
          wBranch (ctx.seq.lp n) 1 r (ctx.seq.m n) ^ 2)) +
      (∫ r in (1 : ℝ)..2, ((ctx.seq.m n * r) ^ ((ctx.seq.lp n).k * ((1 : ℤ) : ℝ)) /
          (ctx.seq.m n * wBranch (ctx.seq.lp n) (-1) r (ctx.seq.m n))) *
        ((ctx.seq.lp n).k * ((1 : ℤ) : ℝ) - UBranch (ctx.seq.lp n) (-1) r (ctx.seq.m n) /
          wBranch (ctx.seq.lp n) (-1) r (ctx.seq.m n) ^ 2)))))
      atTop (𝓝 0) := by
  obtain ⟨_, hdT12_t⟩ := trunc_limits ctx 2 (by norm_num) 1 (Or.inr (Or.inr rfl))
  have hmul := ctx.seq.Q_tendsto_zero.mul hdT12_t
  rw [zero_mul] at hmul
  have halg (q q' ω x : ℝ) (h : q * q' = 1) : q * (ω * q' * x) = ω * x := by
    calc q * (ω * q' * x) = (q * q') * (ω * x) := by ring
      _ = ω * x := by rw [h, one_mul]
  refine hmul.congr fun n => ?_
  have hQc : ctx.seq.Q n * ctx.seq.Q n ^ (-((1 : ℤ) : ℝ)) = 1 := by
    have hQp : 0 < ctx.seq.Q n := Real.rpow_pos_of_pos (ctx.seq.m_pos n) _
    rw [Int.cast_one, Real.rpow_neg_one, mul_inv_cancel₀ hQp.ne']
  dsimp only
  exact halg _ _ _ _ hQc

private lemma bp_abs_mul_add3_le {ω m a b c B : ℝ} (hω : 0 < ω) (hm : 0 < m)
    (hb : ω * (m * |b|) ≤ B) (hc : ω * (m * |c|) ≤ B) :
    |ω * (m * (a + b + c))| ≤ |ω * (m * a)| + 2 * B := by
  have h1 : |ω * (m * (a + b + c))| ≤ |ω * (m * a)| + (|ω * (m * b)| + |ω * (m * c)|) := by
    rw [show ω * (m * (a + b + c)) = ω * (m * a) + (ω * (m * b) + ω * (m * c)) by ring]
    exact (abs_add_le (ω * (m * a)) (ω * (m * b) + ω * (m * c))).trans
      (add_le_add le_rfl (abs_add_le (ω * (m * b)) (ω * (m * c))))
  have hb' : |ω * (m * b)| ≤ B := by rwa [abs_mul, abs_mul, abs_of_pos hω, abs_of_pos hm]
  have hc' : |ω * (m * c)| ≤ B := by rwa [abs_mul, abs_mul, abs_of_pos hω, abs_of_pos hm]
  linarith

private lemma case1_one_num_pt_bound (ctx : Case1Ctx) (M_F : ℝ) (hMF_nn : 0 ≤ M_F) {n : ℕ}
    (hmN : ctx.seq.m n * 2 < ctx.z₀) (he_bd : (ctx.ib n).e ≤ Real.sqrt (ctx.c_F / 512) / 8)
    (hca : (1 - ctx.seq.ell0) / 2 ≤ 1 - ctx.seq.a n / ctx.seq.m n)
    (hFm : (ctx.seq.lp n).F (ctx.seq.m n) ≤ M_F * ctx.seq.m n * ctx.seq.ωm n ^ 2) :
    let cs := ctx.seq
    let C_t := Real.exp (1 / 4 : ℝ) * M_F * ((1 - cs.ell0) / 2) ^ (-1 / 4 : ℝ) / (ctx.c_F / 2048) ^ (3 / 2 : ℝ)
    let C_end := 1 / Real.sqrt (ctx.c_F / 2048)
    |cs.ωm n * (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 1) (cs.m n))| ≤
      |cs.ωm n * (cs.m n * ((∫ r in (1 : ℝ)..2, ((cs.m n * r) ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) /
          (cs.m n * wBranch (cs.lp n) 1 r (cs.m n))) * ((cs.lp n).k * ((1 : ℤ) : ℝ) -
          UBranch (cs.lp n) 1 r (cs.m n) / wBranch (cs.lp n) 1 r (cs.m n) ^ 2)) +
        (∫ r in (1 : ℝ)..2, ((cs.m n * r) ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) /
          (cs.m n * wBranch (cs.lp n) (-1) r (cs.m n))) * ((cs.lp n).k * ((1 : ℤ) : ℝ) -
          UBranch (cs.lp n) (-1) r (cs.m n) / wBranch (cs.lp n) (-1) r (cs.m n) ^ 2))))| +
      2 * (C_t * Real.sqrt (2 * ctx.z₀) * (cs.m n) ^ (5 / 4 : ℝ) + C_end * (2 * cs.m n) ^ (cs.lp n).k) := by
  dsimp only
  have he_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by rw [ctx.hcF_eq n]; exact he_bd
  have hsp := case1_T_and_deriv_split (ctx.ib n) he_bd' (ctx.seq.hm_gt n) (by norm_num : (1 : ℝ) < 2) hmN 1
  dsimp only at hsp
  have h1 := case1_one_tail_branch ctx M_F hMF_nn hmN he_bd hca hFm (Or.inl rfl)
  have hm1 := case1_one_tail_branch ctx M_F hMF_nn hmN he_bd hca hFm (Or.inr rfl)
  rw [hsp.2.2.2]
  exact bp_abs_mul_add3_le (ctx.seq.ωm_pos n) (ctx.seq.m_pos n) h1 hm1

private lemma case1_one_num_tendsto_zero (ctx : Case1Ctx) :
    Tendsto (fun n => ctx.seq.ωm n * (ctx.seq.m n * deriv (fun m => T_int (ctx.seq.lp n) ctx.z₀ m 1) (ctx.seq.m n)))
      atTop (𝓝 0) := by
  let cs := ctx.seq
  obtain ⟨M_F, hMF_pos, hFm_ev⟩ := case1_Fm_bound_ev ctx
  let C_t := Real.exp (1 / 4 : ℝ) * M_F * ((1 - cs.ell0) / 2) ^ (-1 / 4 : ℝ) / (ctx.c_F / 2048) ^ (3 / 2 : ℝ)
  let C_end := 1 / Real.sqrt (ctx.c_F / 2048)
  obtain ⟨hGE_2, _⟩ := G_DG_and_E_limits ctx 2 (by norm_num)
  have h_in0 := case1_one_in_tendsto_zero ctx
  have htl0 : Tendsto (fun n => C_t * Real.sqrt (2 * ctx.z₀) * (cs.m n) ^ (5 / 4 : ℝ) +
      C_end * (2 * cs.m n) ^ (cs.lp n).k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (cs.m n) ^ (5 / 4 : ℝ)) atTop (𝓝 0) := by
      simpa using cs.hm0.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 5 / 4))
    have h2 : Tendsto (fun n => (2 * cs.m n) ^ (cs.lp n).k) atTop (𝓝 0) := by
      have h2m0 : Tendsto (fun n => 2 * cs.m n) atTop (𝓝 0) := by simpa using cs.hm0.const_mul 2
      have hbd2 : ∀ᶠ n in atTop, 0 ≤ (2 * cs.m n) ^ (cs.lp n).k ∧ (2 * cs.m n) ^ (cs.lp n).k ≤ (2 * cs.m n) ^ (7 / 4 : ℝ) := by
        filter_upwards [h2m0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
        have h2m_pos : 0 < 2 * cs.m n := by linarith [cs.m_pos n]
        refine ⟨Real.rpow_nonneg h2m_pos.le _, Real.rpow_le_rpow_of_exponent_ge h2m_pos (by linarith) (ctx.ib n).hk_lo⟩
      have h02 : Tendsto (fun n => (2 * cs.m n) ^ (7 / 4 : ℝ)) atTop (𝓝 0) := by
        simpa using h2m0.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 7 / 4))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h02
        (hbd2.mono fun _ h => h.1) (hbd2.mono fun _ h => h.2)
    simpa using ((h1.const_mul _).add (h2.const_mul _))
  have hbd : ∀ᶠ n in atTop, |cs.ωm n * (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 1) (cs.m n))| ≤
      |cs.ωm n * (cs.m n * ((∫ r in (1 : ℝ)..2, ((cs.m n * r) ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) /
          (cs.m n * wBranch (cs.lp n) 1 r (cs.m n))) * ((cs.lp n).k * ((1 : ℤ) : ℝ) -
          UBranch (cs.lp n) 1 r (cs.m n) / wBranch (cs.lp n) 1 r (cs.m n) ^ 2)) +
        (∫ r in (1 : ℝ)..2, ((cs.m n * r) ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) /
          (cs.m n * wBranch (cs.lp n) (-1) r (cs.m n))) * ((cs.lp n).k * ((1 : ℤ) : ℝ) -
          UBranch (cs.lp n) (-1) r (cs.m n) / wBranch (cs.lp n) (-1) r (cs.m n) ^ 2))))| +
      2 * (C_t * Real.sqrt (2 * ctx.z₀) * (cs.m n) ^ (5 / 4 : ℝ) + C_end * (2 * cs.m n) ^ (cs.lp n).k) := by
    filter_upwards [hGE_2, hFm_ev] with n ⟨hmN, he_bd, hca, _, _⟩ hFm
    exact case1_one_num_pt_bound ctx M_F hMF_pos.le hmN he_bd hca hFm
  have hrhs0 : Tendsto (fun n => |cs.ωm n * (cs.m n * ((∫ r in (1 : ℝ)..2, ((cs.m n * r) ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) /
      (cs.m n * wBranch (cs.lp n) 1 r (cs.m n))) * ((cs.lp n).k * ((1 : ℤ) : ℝ) -
      UBranch (cs.lp n) 1 r (cs.m n) / wBranch (cs.lp n) 1 r (cs.m n) ^ 2)) +
      (∫ r in (1 : ℝ)..2, ((cs.m n * r) ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) /
      (cs.m n * wBranch (cs.lp n) (-1) r (cs.m n))) * ((cs.lp n).k * ((1 : ℤ) : ℝ) -
      UBranch (cs.lp n) (-1) r (cs.m n) / wBranch (cs.lp n) (-1) r (cs.m n) ^ 2))))| +
      2 * (C_t * Real.sqrt (2 * ctx.z₀) * (cs.m n) ^ (5 / 4 : ℝ) + C_end * (2 * cs.m n) ^ (cs.lp n).k)) atTop (𝓝 0) := by
    simpa using h_in0.abs.add (htl0.const_mul 2)
  exact bp_tendsto_abs_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs0
    (Eventually.of_forall fun _ => abs_nonneg _) hbd)

private lemma case1_one_slope (ctx : Case1Ctx) :
    Tendsto (fun n => ctx.seq.m n * deriv (fun m => T_int (ctx.seq.lp n) ctx.z₀ m 1) (ctx.seq.m n) /
      T_int (ctx.seq.lp n) ctx.z₀ (ctx.seq.m n) 0) atTop (𝓝 0) := by
  let cs := ctx.seq
  obtain ⟨hA02_pos, hT0_lo⟩ := case1_T0_omega_pos_lower ctx
  let A_02 := 2 * ∫ r in (1 : ℝ)..2, r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r
  have hnum0 := case1_one_num_tendsto_zero ctx
  have hbd_fin : ∀ᶠ n in atTop,
      |cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 1) (cs.m n) / T_int (cs.lp n) ctx.z₀ (cs.m n) 0| ≤
      (2 / A_02) * |cs.ωm n * (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 1) (cs.m n))| := by
    filter_upwards [hT0_lo] with n hT0
    have hT0_pos : 0 < T_int (cs.lp n) ctx.z₀ (cs.m n) 0 :=
      pos_of_mul_pos_right ((half_pos hA02_pos).trans_le hT0) (cs.ωm_pos n).le
    rw [abs_div, abs_of_pos hT0_pos, show |cs.ωm n * (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 1) (cs.m n))| =
        cs.ωm n * |cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 1) (cs.m n)| by
      rw [abs_mul, abs_of_pos (cs.ωm_pos n)], div_le_iff₀ hT0_pos]
    calc |cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 1) (cs.m n)|
        = (2 / A_02) * (A_02 / 2) * |cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 1) (cs.m n)| := by
          rw [show (2 / A_02) * (A_02 / 2) = A_02 / A_02 by ring, div_self hA02_pos.ne', one_mul]
      _ ≤ (2 / A_02) * (cs.ωm n * T_int (cs.lp n) ctx.z₀ (cs.m n) 0) *
            |cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 1) (cs.m n)| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT0 (by positivity)) (abs_nonneg _)
      _ = _ := by ring
  have hrhs : Tendsto (fun n => (2 / A_02) * |cs.ωm n * (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 1) (cs.m n))|)
      atTop (𝓝 0) := by simpa using hnum0.abs.const_mul (2 / A_02)
  exact bp_tendsto_abs_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ => abs_nonneg _) hbd_fin)

private lemma case1_zero_tail_branch (ctx : Case1Ctx) (M_F : ℝ) (hMF_nn : 0 ≤ M_F)
    (N : ℝ) (hN2 : 2 ≤ N) {n : ℕ}
    (hmN : ctx.seq.m n * N < ctx.z₀) (he_bd : (ctx.ib n).e ≤ Real.sqrt (ctx.c_F / 512) / 8)
    (hca : (1 - ctx.seq.ell0) / 2 ≤ 1 - ctx.seq.a n / ctx.seq.m n)
    (hFm : (ctx.seq.lp n).F (ctx.seq.m n) ≤ M_F * ctx.seq.m n * ctx.seq.ωm n ^ 2)
    {σ_s : ℝ} (hσs : σ_s = 1 ∨ σ_s = -1) :
    let cs := ctx.seq
    let d_tail := (∫ z in (N * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) *
        deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)) -
      N * ((N * cs.m n) ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s (N * cs.m n) (cs.m n))
    let C_t := Real.exp (1 / 4 : ℝ) * M_F * ((1 - cs.ell0) / 2) ^ (-1 / 4 : ℝ) / (ctx.c_F / 2048) ^ (3 / 2 : ℝ)
    cs.ωm n * (cs.m n * |d_tail|) ≤ (4 / 7 : ℝ) * C_t * N ^ (-7 / 4 : ℝ) +
      (1 / Real.sqrt (ctx.c_F / 2048)) * (cs.ωm n / omega (cs.lp n) (N * cs.m n)) := by
  dsimp only
  let cs := ctx.seq
  have hN1 : 1 < N := by linarith
  have hcell_pos : 0 < (1 - cs.ell0) / 2 := half_pos (sub_pos.2 cs.hell0_lt)
  have hm_pos := cs.m_pos n
  have hωm_pos := cs.ωm_pos n
  have hNm_pos : 0 < N * cs.m n := mul_pos (by linarith) hm_pos
  have hNm_z0 : N * cs.m n < ctx.z₀ := by linarith [mul_comm N (cs.m n)]
  have hcF2048_pos : 0 < Real.sqrt (ctx.c_F / 2048) := Real.sqrt_pos.2 (div_pos ctx.hcF_pos (by norm_num))
  have hcF_32_nn : 0 ≤ (ctx.c_F / 2048) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (div_nonneg ctx.hcF_pos.le (by norm_num)) _
  let C_t := Real.exp (1 / 4 : ℝ) * M_F * ((1 - cs.ell0) / 2) ^ (-1 / 4 : ℝ) / (ctx.c_F / 2048) ^ (3 / 2 : ℝ)
  have hCt_nn : 0 ≤ C_t := div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hMF_nn)
    (Real.rpow_nonneg hcell_pos.le _)) hcF_32_nn
  have he_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by rw [ctx.hcF_eq n]; exact he_bd
  have hti := hasDerivAt_T_int_case1 (ctx.ib n) he_bd' (cs.hm_gt n) hN1 hmN 0
  have hpt := case1_tail_pt_bound (ctx.ib n) hσs he_bd' (cs.hm_gt n) hN2 hmN hcell_pos hca hMF_nn hFm
  rw [ctx.hcF_eq n] at hpt
  have hint_tl : IntervalIntegrable (fun z => -(z ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) *
      deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3))
      volume (N * cs.m n) ctx.z₀ := by
    rcases hσs with rfl | rfl; exact hti.2.2.1; exact hti.2.2.2.1
  have hnorm_int := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hNm_z0.le
    (f := fun z => -(z ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) *
      deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3))
  have hint_rhs : IntervalIntegrable (fun z => C_t * (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ))
      volume (N * cs.m n) ctx.z₀ :=
    ((rpow_neg_11_4_integrable hNm_pos hNm_z0.le).const_mul (C_t * (cs.m n) ^ (7 / 4 : ℝ))).congr_ae
      (Eventually.of_forall fun _ => by ring)
  have h_le_pt : ∀ z ∈ Set.Icc (N * cs.m n) ctx.z₀,
      cs.ωm n * cs.m n * ‖-(z ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) *
        deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)‖ ≤
        C_t * (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ) := fun z hz => by
    have h_z := hpt.1 z hz
    have hω_div1 : cs.ωm n / omega (cs.lp n) z ≤ 1 := (div_le_one (hωm_pos.trans_le h_z.2.1)).2 h_z.2.1
    have hv_pos : 0 < vBranch (cs.lp n) σ_s z (cs.m n) :=
      (mul_pos (mul_pos hcF2048_pos (hNm_pos.trans_le hz.1)) (hωm_pos.trans_le h_z.2.1)).trans_le h_z.1
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul, Int.cast_zero, mul_zero, Real.rpow_zero,
      abs_one, one_mul, abs_of_pos (pow_pos hv_pos 3)]
    calc cs.ωm n * cs.m n * (|deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n)| /
          vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)
        = cs.ωm n * cs.m n * |deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n)| /
            vBranch (cs.lp n) σ_s z (cs.m n) ^ 3 := by ring
      _ ≤ C_t * (cs.ωm n / omega (cs.lp n) z) * (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ) := h_z.2.2.2
      _ ≤ C_t * 1 * (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hω_div1 hCt_nn)
            (Real.rpow_nonneg hm_pos.le _)) (Real.rpow_nonneg (hNm_pos.trans_le hz.1).le _)
      _ = _ := by ring
  have h_mon := intervalIntegral.integral_mono_on hNm_z0.le
    ((hint_tl.norm).const_mul (cs.ωm n * cs.m n)) hint_rhs h_le_pt
  rw [intervalIntegral.integral_const_mul] at h_mon
  have hNm_pow : (N * cs.m n) ^ (-7 / 4 : ℝ) = N ^ (-7 / 4 : ℝ) * (cs.m n) ^ (-7 / 4 : ℝ) :=
    Real.mul_rpow (by linarith) hm_pos.le
  have hm_cancel : (cs.m n) ^ (7 / 4 : ℝ) * (cs.m n) ^ (-7 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hm_pos, show (7 / 4 : ℝ) + (-7 / 4) = 0 by norm_num, Real.rpow_zero]
  have h_int_bd : cs.ωm n * (cs.m n * |∫ z in (N * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) *
      deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) /
      vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)|) ≤ (4 / 7 : ℝ) * C_t * N ^ (-7 / 4 : ℝ) := by
    calc cs.ωm n * (cs.m n * |∫ z in (N * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) *
          deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)|)
        = (cs.ωm n * cs.m n) * ‖∫ z in (N * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) *
            deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)‖ := by
          rw [Real.norm_eq_abs]; ring
      _ ≤ (cs.ωm n * cs.m n) * ∫ z in (N * cs.m n)..ctx.z₀,
            ‖-(z ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) * deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) /
              vBranch (cs.lp n) σ_s z (cs.m n) ^ 3)‖ :=
          mul_le_mul_of_nonneg_left hnorm_int (mul_pos hωm_pos hm_pos).le
      _ ≤ ∫ z in (N * cs.m n)..ctx.z₀, C_t * (cs.m n) ^ (7 / 4 : ℝ) * z ^ (-11 / 4 : ℝ) := h_mon
      _ = C_t * (cs.m n) ^ (7 / 4 : ℝ) * ∫ z in (N * cs.m n)..ctx.z₀, z ^ (-11 / 4 : ℝ) := by
          simp only [mul_assoc, intervalIntegral.integral_const_mul]
      _ ≤ C_t * (cs.m n) ^ (7 / 4 : ℝ) * ((4 / 7 : ℝ) * (N * cs.m n) ^ (-7 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_rpow_neg_11_4_le hNm_pos hNm_z0.le)
            (mul_nonneg hCt_nn (Real.rpow_nonneg hm_pos.le _))
      _ = (4 / 7 : ℝ) * C_t * ((cs.m n) ^ (7 / 4 : ℝ) * (cs.m n) ^ (-7 / 4 : ℝ)) * N ^ (-7 / 4 : ℝ) := by
          rw [hNm_pow]; ring
      _ = (4 / 7 : ℝ) * C_t * N ^ (-7 / 4 : ℝ) := by rw [hm_cancel, mul_one]
  have hv_Nm_pos : 0 < vBranch (cs.lp n) σ_s (N * cs.m n) (cs.m n) :=
    (mul_pos (mul_pos hcF2048_pos hNm_pos) (hωm_pos.trans_le (hpt.1 (N * cs.m n) ⟨le_rfl, hNm_z0.le⟩).2.1)).trans_le
      (hpt.1 (N * cs.m n) ⟨le_rfl, hNm_z0.le⟩).1
  have h_end_bd : cs.ωm n * (cs.m n * |N * ((N * cs.m n) ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) /
      vBranch (cs.lp n) σ_s (N * cs.m n) (cs.m n))|) ≤
      (1 / Real.sqrt (ctx.c_F / 2048)) * (cs.ωm n / omega (cs.lp n) (N * cs.m n)) := by
    rw [abs_mul, abs_of_pos (by linarith), abs_div, Int.cast_zero, mul_zero, Real.rpow_zero,
      abs_one, abs_of_pos hv_Nm_pos]
    calc cs.ωm n * (cs.m n * (N * (1 / vBranch (cs.lp n) σ_s (N * cs.m n) (cs.m n))))
        = cs.ωm n * (N * cs.m n) / vBranch (cs.lp n) σ_s (N * cs.m n) (cs.m n) := by ring
      _ ≤ _ := hpt.2
  have htr := abs_sub
    (∫ z in (N * cs.m n)..ctx.z₀, -(z ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) *
      deriv (fun x => thetaBranch (cs.lp n) σ_s z x) (cs.m n) / vBranch (cs.lp n) σ_s z (cs.m n) ^ 3))
    (N * ((N * cs.m n) ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s (N * cs.m n) (cs.m n)))
  calc cs.ωm n * (cs.m n * |(_ - _)|)
      ≤ cs.ωm n * (cs.m n * (|_| + |_|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr hm_pos.le) hωm_pos.le
    _ = cs.ωm n * (cs.m n * |_|) + cs.ωm n * (cs.m n * |_|) := by ring
    _ ≤ (4 / 7 : ℝ) * C_t * N ^ (-7 / 4 : ℝ) +
          (1 / Real.sqrt (ctx.c_F / 2048)) * (cs.ωm n / omega (cs.lp n) (N * cs.m n)) :=
        add_le_add h_int_bd h_end_bd

private lemma case1_zero_slope_lam1 (ctx : Case1Ctx) (hl1 : ctx.seq.lam0 = 1) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      -1 - ε ≤ ctx.seq.m n * deriv (fun m => T_int (ctx.seq.lp n) ctx.z₀ m 0) (ctx.seq.m n) /
        T_int (ctx.seq.lp n) ctx.z₀ (ctx.seq.m n) 0 := by
  let cs := ctx.seq
  obtain ⟨M_F, hMF_pos, hFm_ev⟩ := case1_Fm_bound_ev ctx
  obtain ⟨hGE_2, _⟩ := G_DG_and_E_limits ctx 2 (by norm_num)
  obtain ⟨_, hdT02_t⟩ := trunc_limits ctx 2 (by norm_num) 0 (Or.inr (Or.inl rfl))
  let C_t := Real.exp (1 / 4 : ℝ) * M_F * ((1 - cs.ell0) / 2) ^ (-1 / 4 : ℝ) / (ctx.c_F / 2048) ^ (3 / 2 : ℝ)
  let B_02 := 2 * ∫ r in (1 : ℝ)..2,
    (r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r) * (2 * ((0 : ℤ) : ℝ) - ell_case1 cs.lam0 cs.ell0 r)
  let M_d : ℝ := (|B_02| + 1) + 2 * ((4 / 7 : ℝ) * C_t * (2 : ℝ) ^ (-7 / 4 : ℝ) + 1 / Real.sqrt (ctx.c_F / 2048))
  have hMd_pos : 0 < M_d := by
    have hcF := ctx.hcF_pos
    have hcell : 0 < (1 - cs.ell0) / 2 := half_pos (sub_pos.2 cs.hell0_lt)
    positivity
  have hd_bd : ∀ᶠ n in atTop, |cs.ωm n * (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 0) (cs.m n))| ≤ M_d := by
    have hin_ev : ∀ᶠ n in atTop, |cs.ωm n * (cs.m n * ((∫ r in (1 : ℝ)..2,
        ((cs.m n * r) ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) / (cs.m n * wBranch (cs.lp n) 1 r (cs.m n))) *
          ((cs.lp n).k * ((0 : ℤ) : ℝ) - UBranch (cs.lp n) 1 r (cs.m n) / wBranch (cs.lp n) 1 r (cs.m n) ^ 2)) +
        (∫ r in (1 : ℝ)..2, ((cs.m n * r) ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) /
          (cs.m n * wBranch (cs.lp n) (-1) r (cs.m n))) * ((cs.lp n).k * ((0 : ℤ) : ℝ) -
          UBranch (cs.lp n) (-1) r (cs.m n) / wBranch (cs.lp n) (-1) r (cs.m n) ^ 2))))| < |B_02| + 1 := by
      have h_lim : Tendsto (fun n => |cs.ωm n * (cs.m n * ((∫ r in (1 : ℝ)..2,
          ((cs.m n * r) ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) / (cs.m n * wBranch (cs.lp n) 1 r (cs.m n))) *
            ((cs.lp n).k * ((0 : ℤ) : ℝ) - UBranch (cs.lp n) 1 r (cs.m n) / wBranch (cs.lp n) 1 r (cs.m n) ^ 2)) +
          (∫ r in (1 : ℝ)..2, ((cs.m n * r) ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) /
            (cs.m n * wBranch (cs.lp n) (-1) r (cs.m n))) * ((cs.lp n).k * ((0 : ℤ) : ℝ) -
            UBranch (cs.lp n) (-1) r (cs.m n) / wBranch (cs.lp n) (-1) r (cs.m n) ^ 2))))|)
          atTop (𝓝 |B_02|) := (hdT02_t.congr fun n => by
        dsimp only [cs]; simp only [Int.cast_zero, neg_zero, Real.rpow_zero, mul_one]).abs
      exact h_lim (Iio_mem_nhds (lt_add_one _))
    filter_upwards [hGE_2, hFm_ev, hin_ev] with n ⟨hmN, he_bd, hca, _, _⟩ hFm hin
    have he_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by rw [ctx.hcF_eq n]; exact he_bd
    have hsp := case1_T_and_deriv_split (ctx.ib n) he_bd' (cs.hm_gt n) (by norm_num : (1 : ℝ) < 2) hmN 0
    dsimp only at hsp
    have h1 := case1_zero_tail_branch ctx M_F hMF_pos.le 2 le_rfl hmN he_bd hca hFm (Or.inl rfl)
    have hm1 := case1_zero_tail_branch ctx M_F hMF_pos.le 2 le_rfl hmN he_bd hca hFm (Or.inr rfl)
    dsimp only at h1 hm1
    have hω_le : cs.ωm n / omega (cs.lp n) (2 * cs.m n) ≤ 1 := by
      have hω1 := cs.ωm_pos n
      have hm_le2m : cs.m n ≤ 2 * cs.m n := by linarith [cs.m_pos n]
      have hω2 : cs.ωm n ≤ omega (cs.lp n) (2 * cs.m n) :=
        Real.sqrt_le_sqrt (add_le_add_right (Real.rpow_le_rpow (cs.m_pos n).le hm_le2m (cs.lp n).hk_pos.le) _)
      exact (div_le_one (hω1.trans_le hω2)).2 hω2
    have hcF2048_nn : 0 ≤ 1 / Real.sqrt (ctx.c_F / 2048) := by have := ctx.hcF_pos; positivity
    have h1' := h1.trans (add_le_add le_rfl (mul_le_of_le_one_right hcF2048_nn hω_le))
    have hm1' := hm1.trans (add_le_add le_rfl (mul_le_of_le_one_right hcF2048_nn hω_le))
    rw [hsp.2.2.2]
    exact (bp_abs_mul_add3_le (cs.ωm_pos n) (cs.m_pos n) h1' hm1').trans
      (by dsimp [M_d, C_t]; linarith [hin])
  have hT0_top : Tendsto (fun n => cs.ωm n * T_int (cs.lp n) ctx.z₀ (cs.m n) 0) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro K
    let N : ℝ := max 2 (Real.exp (max K 0 + 1))
    have hN1 : 1 < N := lt_of_lt_of_le one_lt_two (le_max_left _ _)
    have hlog := (inv_W_case1_integrable_and_lower cs.hlam0_nn cs.hlam0_le cs.hell0_nn cs.hell0_lt hN1).2 hl1
    have hAN_ge : 2 * (max K 0 + 1) ≤ 2 * ∫ r in (1 : ℝ)..N,
        r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r := by
      have hlogK : max K 0 + 1 ≤ Real.log N := by
        rw [← Real.log_exp (max K 0 + 1)]
        exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
      have heq_int : (fun r : ℝ => r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r) =
          fun r => 1 / W_case1 cs.lam0 cs.ell0 r := by
        ext r; simp only [Int.cast_zero, mul_zero, Real.rpow_zero]
      rw [heq_int]; linarith [hlog]
    have hAN_pos : 0 < 2 * ∫ r in (1 : ℝ)..N, r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r := by
      have : 0 < 2 * (max K 0 + 1) := by positivity
      linarith
    obtain ⟨hTN_t, _⟩ := trunc_limits ctx N hN1 0 (Or.inr (Or.inl rfl))
    obtain ⟨hGE_N, _⟩ := G_DG_and_E_limits ctx N hN1.le
    filter_upwards [hGE_N, hTN_t (Ioi_mem_nhds (half_lt_self hAN_pos))] with n ⟨hmN, he_bd, _, _, _⟩ hTN
    have he_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by rw [ctx.hcF_eq n]; exact he_bd
    have hsp := case1_T_and_deriv_split (ctx.ib n) he_bd' (cs.hm_gt n) hN1 hmN 0
    simp only [Int.cast_zero, neg_zero, Real.rpow_zero, mul_one] at hTN
    have hge : cs.ωm n * ((∫ r in (1 : ℝ)..N, (cs.m n * r) ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) /
        wBranch (cs.lp n) 1 r (cs.m n)) +
        (∫ r in (1 : ℝ)..N, (cs.m n * r) ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) / wBranch (cs.lp n) (-1) r (cs.m n))) ≤
        cs.ωm n * T_int (cs.lp n) ctx.z₀ (cs.m n) 0 := by
      rw [hsp.1]; exact mul_le_mul_of_nonneg_left (by linarith [hsp.2.1, hsp.2.2.1]) (cs.ωm_pos n).le
    have hK : K ≤ max K 0 + 1 := by linarith [le_max_left K 0]
    have hTN_le : (2 * ∫ r in (1 : ℝ)..N, r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r) / 2 ≤
        cs.ωm n * ((∫ r in (1 : ℝ)..N, (cs.m n * r) ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) /
          wBranch (cs.lp n) 1 r (cs.m n)) +
          (∫ r in (1 : ℝ)..N, (cs.m n * r) ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) /
          wBranch (cs.lp n) (-1) r (cs.m n))) := le_of_lt (by simpa only [Int.cast_zero, Set.mem_preimage, Set.mem_Ioi] using hTN)
    linarith [hTN_le, hAN_ge, hge, hK]
  intro ε hε
  filter_upwards [hd_bd, hT0_top.eventually (Filter.Ioi_mem_atTop (M_d / ε))] with n hd hT
  have hT_pos : 0 < cs.ωm n * T_int (cs.lp n) ctx.z₀ (cs.m n) 0 :=
    (div_pos hMd_pos hε).trans hT
  have hT0_pos : 0 < T_int (cs.lp n) ctx.z₀ (cs.m n) 0 :=
    pos_of_mul_pos_right hT_pos (cs.ωm_pos n).le
  have habs : |cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 0) (cs.m n) /
      T_int (cs.lp n) ctx.z₀ (cs.m n) 0| ≤ ε := by
    rw [show cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 0) (cs.m n) /
        T_int (cs.lp n) ctx.z₀ (cs.m n) 0 =
        (cs.ωm n * (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 0) (cs.m n))) /
        (cs.ωm n * T_int (cs.lp n) ctx.z₀ (cs.m n) 0) by field_simp [(cs.ωm_pos n).ne'],
      abs_div, abs_of_pos hT_pos, div_le_iff₀ hT_pos]
    have h1 : M_d < ε * (cs.ωm n * T_int (cs.lp n) ctx.z₀ (cs.m n) 0) := by
      rw [← div_lt_iff₀' hε]; exact hT
    exact hd.trans h1.le
  linarith [(abs_le.1 habs).1]

private lemma case1_zero_ω_ratio_lam_lt (ctx : Case1Ctx) (hlam_lt : ctx.seq.lam0 < 1)
    (N : ℝ) (hN2 : 2 ≤ N) :
    ∀ᶠ n in atTop, ctx.seq.ωm n / omega (ctx.seq.lp n) (N * ctx.seq.m n) ≤
      Real.sqrt (2 / (1 - ctx.seq.lam0)) * N ^ (-7 / 8 : ℝ) := by
  let cs := ctx.seq
  have h1lam_pos : 0 < 1 - cs.lam0 := sub_pos.2 hlam_lt
  have hQ_ω : Tendsto (fun n => cs.Q n / cs.ωm n ^ 2) atTop (𝓝 (1 - cs.lam0)) := by
    have heq : (fun n => cs.Q n / cs.ωm n ^ 2) = fun n => 1 - (cs.lp n).σ / cs.ωm n ^ 2 := by
      ext n
      have hω2 : cs.ωm n ^ 2 = (cs.lp n).σ + cs.Q n := cs.ωm_sq n
      field_simp [(cs.ωm_pos n).ne']; linarith [hω2]
    rw [heq]; exact tendsto_const_nhds.sub cs.hlam0
  filter_upwards [hQ_ω (Ioi_mem_nhds (half_lt_self h1lam_pos))] with n hQω
  have hωN_pos : 0 < omega (cs.lp n) (N * cs.m n) := bp_omega_pos (mul_pos (by linarith) (cs.m_pos n))
  have hQ_pos : 0 < cs.Q n := Real.rpow_pos_of_pos (cs.m_pos n) _
  have hNk : N ^ (7 / 4 : ℝ) ≤ N ^ (cs.lp n).k :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (ctx.ib n).hk_lo
  have hωN_sq : N ^ (7 / 4 : ℝ) * cs.Q n ≤ omega (cs.lp n) (N * cs.m n) ^ 2 := by
    have hpow : (N * cs.m n) ^ (cs.lp n).k = N ^ (cs.lp n).k * cs.Q n :=
      Real.mul_rpow (by linarith) (cs.m_pos n).le
    have h1 : omega (cs.lp n) (N * cs.m n) ^ 2 = (cs.lp n).σ + (N * cs.m n) ^ (cs.lp n).k := by
      dsimp [omega]; exact Real.sq_sqrt (add_pos_of_pos_of_nonneg (cs.lp n).hσ_pos
        (Real.rpow_nonneg (mul_pos (by linarith) (cs.m_pos n)).le _)).le
    rw [h1, hpow]
    nlinarith [(cs.lp n).hσ_pos, hQ_pos, hNk]
  have hsq_le : (cs.ωm n / omega (cs.lp n) (N * cs.m n)) ^ 2 ≤ (2 / (1 - cs.lam0)) * N ^ (-7 / 4 : ℝ) := by
    have hN74_pos : 0 < N ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hQ_lo : ((1 - cs.lam0) / 2) * cs.ωm n ^ 2 ≤ cs.Q n := (lt_div_iff₀ (pow_pos (cs.ωm_pos n) 2)).1 hQω |>.le
    calc (cs.ωm n / omega (cs.lp n) (N * cs.m n)) ^ 2
        = cs.ωm n ^ 2 / omega (cs.lp n) (N * cs.m n) ^ 2 := by rw [div_pow]
      _ ≤ cs.ωm n ^ 2 / (N ^ (7 / 4 : ℝ) * cs.Q n) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hN74_pos hQ_pos) hωN_sq
      _ ≤ cs.ωm n ^ 2 / (N ^ (7 / 4 : ℝ) * (((1 - cs.lam0) / 2) * cs.ωm n ^ 2)) :=
          div_le_div_of_nonneg_left (sq_nonneg _)
            (mul_pos hN74_pos (mul_pos (half_pos h1lam_pos) (pow_pos (cs.ωm_pos n) 2)))
            (mul_le_mul_of_nonneg_left hQ_lo hN74_pos.le)
      _ = (2 / (1 - cs.lam0)) * N ^ (-7 / 4 : ℝ) := by
          rw [show (-7 / 4 : ℝ) = -(7 / 4) by norm_num, Real.rpow_neg (by linarith)]
          field_simp [(cs.ωm_pos n).ne', h1lam_pos.ne', hN74_pos.ne']
  have hrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (div_pos (cs.ωm_pos n) hωN_pos).le, Real.sqrt_mul (div_nonneg zero_le_two h1lam_pos.le)] at hrt
  have hN_rt : Real.sqrt (N ^ (-7 / 4 : ℝ)) = N ^ (-7 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; norm_num
  rwa [hN_rt] at hrt

private lemma bp_neg_add_lower {ω m dIn dT1 dTm1 TIn TT1 TTm1 B D L : ℝ}
    (hω : 0 < ω) (hm : 0 < m)
    (hbr : -L ≤ ω * (m * dIn + TIn)) (h1 : ω * (m * |dT1|) ≤ D) (hm1 : ω * (m * |dTm1|) ≤ D)
    (hTT1 : 0 ≤ TT1) (hTTm1 : 0 ≤ TTm1) (hLB : L + 2 * D ≤ B) :
    -B ≤ ω * (m * (dIn + dT1 + dTm1) + (TIn + (TT1 + TTm1))) := by
  have h1' : -D ≤ ω * (m * dT1) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (neg_abs_le dT1) hm.le) hω.le
    linarith
  have hm1' : -D ≤ ω * (m * dTm1) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (neg_abs_le dTm1) hm.le) hω.le
    linarith
  have hT : 0 ≤ ω * (TT1 + TTm1) := mul_nonneg hω.le (add_nonneg hTT1 hTTm1)
  linarith [show ω * (m * (dIn + dT1 + dTm1) + (TIn + (TT1 + TTm1))) =
    ω * (m * dIn + TIn) + ω * (m * dT1) + ω * (m * dTm1) + ω * (TT1 + TTm1) by ring]

private lemma case1_zero_BN_AN_ge (ctx : Case1Ctx) (hlam_lt : ctx.seq.lam0 < 1) {N : ℝ} (hN1 : 1 < N) :
    let cs := ctx.seq
    let A_N := 2 * ∫ r in (1 : ℝ)..N, r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r
    let B_N := 2 * ∫ r in (1 : ℝ)..N,
      (r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r) * (2 * ((0 : ℤ) : ℝ) - ell_case1 cs.lam0 cs.ell0 r)
    0 ≤ B_N + A_N := by
  let cs := ctx.seq
  have hℓ0 := (cs.lambda_lt_one_imp hlam_lt).1
  have hintA := case1_trunc_A_integrable cs.hlam0_nn cs.hlam0_le cs.hell0_nn cs.hell0_lt hN1 0
  have hintB := case1_trunc_B_integrable cs.hlam0_nn cs.hlam0_le cs.hell0_nn cs.hell0_lt hN1 0 (Or.inr (Or.inl rfl))
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hN1.le (hintA.const_mul (-1)) hintB fun r hr => by
    have hr0 : 0 < r := zero_lt_one.trans hr.1
    have hW_pos := W_case1_pos cs.hlam0_nn cs.hlam0_le cs.hell0_nn cs.hell0_lt hr.1
    have hel_le := (ell_case1_props cs.hlam0_nn cs.hlam0_le cs.hell0_nn cs.hell0_lt hr.1).2.1 hlam_lt hℓ0
    have hrp_nn : 0 ≤ r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r :=
      div_nonneg (Real.rpow_nonneg hr0.le _) hW_pos.le
    calc (-1) * (r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r)
        = (r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r) * (-1) := by ring
      _ ≤ (r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r) *
            (2 * ((0 : ℤ) : ℝ) - ell_case1 cs.lam0 cs.ell0 r) :=
          mul_le_mul_of_nonneg_left (by simp only [Int.cast_zero, mul_zero, zero_sub]; linarith) hrp_nn
  rw [intervalIntegral.integral_const_mul] at hmono
  dsimp only; linarith

private lemma case1_zero_slope_lam_lt (ctx : Case1Ctx) (hlam_lt : ctx.seq.lam0 < 1) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      -1 - ε ≤ ctx.seq.m n * deriv (fun m => T_int (ctx.seq.lp n) ctx.z₀ m 0) (ctx.seq.m n) /
        T_int (ctx.seq.lp n) ctx.z₀ (ctx.seq.m n) 0 := by
  let cs := ctx.seq
  obtain ⟨M_F, hMF_pos, hFm_ev⟩ := case1_Fm_bound_ev ctx
  obtain ⟨hA02_pos, hT0_lo⟩ := case1_T0_omega_pos_lower ctx
  let A_02 := 2 * ∫ r in (1 : ℝ)..2, r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r
  let C_t := Real.exp (1 / 4 : ℝ) * M_F * ((1 - cs.ell0) / 2) ^ (-1 / 4 : ℝ) / (ctx.c_F / 2048) ^ (3 / 2 : ℝ)
  let C_tl0 := 2 * ((4 / 7 : ℝ) * C_t + Real.sqrt (2 / (1 - cs.lam0)) / Real.sqrt (ctx.c_F / 2048))
  have hCtl0_pos : 0 < C_tl0 := by
    have hcF := ctx.hcF_pos
    have h1lam := sub_pos.2 hlam_lt
    have hcell : 0 < (1 - cs.ell0) / 2 := half_pos (sub_pos.2 cs.hell0_lt)
    positivity
  intro ε hε
  obtain ⟨N_nat, hN_gt⟩ := exists_nat_gt (max 2 (4 * C_tl0 / (ε * A_02)) ^ (8 / 7 : ℝ))
  let N : ℝ := max 2 (N_nat : ℝ)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN1 : 1 < N := by linarith
  have hN_pow : C_tl0 * N ^ (-7 / 8 : ℝ) ≤ ε * A_02 / 4 + C_tl0 * N ^ (-7 / 8 : ℝ) ∧
      2 * (C_tl0 / 2 * N ^ (-7 / 8 : ℝ)) ≤ ε * A_02 / 4 := by
    have hgt1 : max 2 (4 * C_tl0 / (ε * A_02)) ^ (8 / 7 : ℝ) < N := hN_gt.trans_le (le_max_right _ _)
    have hpow_hi : 4 * C_tl0 / (ε * A_02) ≤ N ^ (7 / 8 : ℝ) := by
      have hnon : 0 ≤ max 2 (4 * C_tl0 / (ε * A_02)) := le_max_of_le_left (by norm_num)
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hnon _) hgt1.le (by norm_num : (0 : ℝ) ≤ 7 / 8)
      rw [← Real.rpow_mul hnon, show (8 / 7 : ℝ) * (7 / 8) = 1 by norm_num, Real.rpow_one] at h1
      exact (le_max_right _ _).trans h1
    have hN78_pos : 0 < N ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hle : C_tl0 * N ^ (-7 / 8 : ℝ) ≤ ε * A_02 / 4 := by
      rw [show (-7 / 8 : ℝ) = -(7 / 8) by norm_num, Real.rpow_neg (by linarith), ← div_eq_mul_inv,
        div_le_iff₀ hN78_pos]
      have h' := (div_le_iff₀ (mul_pos hε hA02_pos)).1 hpow_hi
      have hA_eq : A_02 = 2 * ∫ r in (1 : ℝ)..2, r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r := rfl
      rw [← hA_eq] at h'; linarith
    refine ⟨le_add_of_nonneg_left (by positivity), by linarith⟩
  obtain ⟨hGE_N, _⟩ := G_DG_and_E_limits ctx N hN1.le
  obtain ⟨hTN_t, hdTN_t⟩ := trunc_limits ctx N hN1 0 (Or.inr (Or.inl rfl))
  let A_N := 2 * ∫ r in (1 : ℝ)..N, r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r
  let B_N := 2 * ∫ r in (1 : ℝ)..N,
    (r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r) * (2 * ((0 : ℤ) : ℝ) - ell_case1 cs.lam0 cs.ell0 r)
  have hBN_ge : 0 ≤ B_N + A_N := case1_zero_BN_AN_ge ctx hlam_lt hN1
  have hbr_t : Tendsto (fun n => cs.ωm n * (cs.m n *
      ((∫ r in (1 : ℝ)..N, ((cs.m n * r) ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) /
          (cs.m n * wBranch (cs.lp n) 1 r (cs.m n))) * ((cs.lp n).k * ((0 : ℤ) : ℝ) -
          UBranch (cs.lp n) 1 r (cs.m n) / wBranch (cs.lp n) 1 r (cs.m n) ^ 2)) +
       (∫ r in (1 : ℝ)..N, ((cs.m n * r) ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) /
          (cs.m n * wBranch (cs.lp n) (-1) r (cs.m n))) * ((cs.lp n).k * ((0 : ℤ) : ℝ) -
          UBranch (cs.lp n) (-1) r (cs.m n) / wBranch (cs.lp n) (-1) r (cs.m n) ^ 2))) +
      ((∫ r in (1 : ℝ)..N, (cs.m n * r) ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) /
          wBranch (cs.lp n) 1 r (cs.m n)) +
        (∫ r in (1 : ℝ)..N, (cs.m n * r) ^ ((cs.lp n).k * ((0 : ℤ) : ℝ)) /
          wBranch (cs.lp n) (-1) r (cs.m n))))) atTop (𝓝 (B_N + A_N)) := by
    have hsum := hdTN_t.add hTN_t
    change Tendsto _ atTop (𝓝 (B_N + A_N)) at hsum
    refine hsum.congr fun n => ?_
    simp only [Int.cast_zero, neg_zero, Real.rpow_zero, mul_one]; ring
  have hεA02 : 0 < ε * A_02 / 4 := by dsimp [A_02]; positivity
  have hbr_ev := hbr_t (Ioi_mem_nhds (by linarith [hεA02, hBN_ge] : -(ε * A_02 / 4) < B_N + A_N))
  have hωr_ev := case1_zero_ω_ratio_lam_lt ctx hlam_lt N hN2
  filter_upwards [hGE_N, hT0_lo, hFm_ev, hbr_ev, hωr_ev] with n ⟨hmN, he_bd, hca, _, _⟩ hT0 hFm hbr hωr
  have he_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by rw [ctx.hcF_eq n]; exact he_bd
  have hsp := case1_T_and_deriv_split (ctx.ib n) he_bd' (cs.hm_gt n) hN1 hmN 0
  dsimp only at hsp
  have h1 := case1_zero_tail_branch ctx M_F hMF_pos.le N hN2 hmN he_bd hca hFm (Or.inl rfl)
  have hm1 := case1_zero_tail_branch ctx M_F hMF_pos.le N hN2 hmN he_bd hca hFm (Or.inr rfl)
  dsimp only at h1 hm1
  have hN_cmp : N ^ (-7 / 4 : ℝ) ≤ N ^ (-7 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h_comb (X : ℝ) (hX : X ≤ (4 / 7 : ℝ) * C_t * N ^ (-7 / 4 : ℝ) +
      (1 / Real.sqrt (ctx.c_F / 2048)) * (cs.ωm n / omega (cs.lp n) (N * cs.m n))) :
      X ≤ C_tl0 / 2 * N ^ (-7 / 8 : ℝ) := by
    have hrt_le : (1 / Real.sqrt (ctx.c_F / 2048)) * (cs.ωm n / omega (cs.lp n) (N * cs.m n)) ≤
        (Real.sqrt (2 / (1 - cs.lam0)) / Real.sqrt (ctx.c_F / 2048)) * N ^ (-7 / 8 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hωr (one_div_nonneg.2 (Real.sqrt_nonneg (ctx.c_F / 2048)))
      linarith [show (1 / Real.sqrt (ctx.c_F / 2048)) * (Real.sqrt (2 / (1 - cs.lam0)) * N ^ (-7 / 8 : ℝ)) =
        (Real.sqrt (2 / (1 - cs.lam0)) / Real.sqrt (ctx.c_F / 2048)) * N ^ (-7 / 8 : ℝ) by ring]
    have hC_t_nn : 0 ≤ C_t := by
      have := ctx.hcF_pos
      have hcell : 0 < (1 - cs.ell0) / 2 := half_pos (sub_pos.2 cs.hell0_lt)
      positivity
    have h47_le : (4 / 7 : ℝ) * C_t * N ^ (-7 / 4 : ℝ) ≤ (4 / 7 : ℝ) * C_t * N ^ (-7 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left hN_cmp (mul_nonneg (by norm_num) hC_t_nn)
    linarith [show C_tl0 / 2 * N ^ (-7 / 8 : ℝ) =
      (4 / 7 : ℝ) * C_t * N ^ (-7 / 8 : ℝ) +
        (Real.sqrt (2 / (1 - cs.lam0)) / Real.sqrt (ctx.c_F / 2048)) * N ^ (-7 / 8 : ℝ) by dsimp [C_tl0]; ring]
  have htl1 := h_comb _ h1
  have htlm1 := h_comb _ hm1
  have hω_pos := cs.ωm_pos n
  have hT0_pos : 0 < T_int (cs.lp n) ctx.z₀ (cs.m n) 0 :=
    pos_of_mul_pos_right ((half_pos hA02_pos).trans_le hT0) hω_pos.le
  have hbr_ge := le_of_lt (Set.mem_Ioi.1 (Set.mem_preimage.1 hbr))
  have hsum_ge : -(ε * (A_02 / 2)) ≤ cs.ωm n * (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 0) (cs.m n) +
      T_int (cs.lp n) ctx.z₀ (cs.m n) 0) := by
    rw [hsp.2.2.2, hsp.1]
    exact bp_neg_add_lower hω_pos (cs.m_pos n) hbr_ge htl1 htlm1 hsp.2.1 hsp.2.2.1 (by linarith [hN_pow.2])
  have hsum_ge' : -(ε * (cs.ωm n * T_int (cs.lp n) ctx.z₀ (cs.m n) 0)) ≤
      cs.ωm n * (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 0) (cs.m n) +
        T_int (cs.lp n) ctx.z₀ (cs.m n) 0) := by
    have hT0' : A_02 / 2 ≤ cs.ωm n * T_int (cs.lp n) ctx.z₀ (cs.m n) 0 := hT0
    have hεT : -(ε * (cs.ωm n * T_int (cs.lp n) ctx.z₀ (cs.m n) 0)) ≤ -(ε * (A_02 / 2)) := by
      nlinarith [hT0', hε]
    exact hεT.trans hsum_ge
  have hdiv : -ε ≤ (cs.ωm n * (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 0) (cs.m n) +
      T_int (cs.lp n) ctx.z₀ (cs.m n) 0)) / (cs.ωm n * T_int (cs.lp n) ctx.z₀ (cs.m n) 0) :=
    (le_div_iff₀ (mul_pos hω_pos hT0_pos)).2 (by linarith [hsum_ge'])
  have h_eq : cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 0) (cs.m n) /
      T_int (cs.lp n) ctx.z₀ (cs.m n) 0 + 1 =
      (cs.ωm n * (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 0) (cs.m n) +
        T_int (cs.lp n) ctx.z₀ (cs.m n) 0)) /
      (cs.ωm n * T_int (cs.lp n) ctx.z₀ (cs.m n) 0) := by
    rw [div_add_one hT0_pos.ne', ← mul_div_mul_left _ _ hω_pos.ne']
  linarith [hdiv, h_eq]

private lemma case1_zero_slope (ctx : Case1Ctx) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      -1 - ε ≤ ctx.seq.m n * deriv (fun m => T_int (ctx.seq.lp n) ctx.z₀ m 0) (ctx.seq.m n) /
        T_int (ctx.seq.lp n) ctx.z₀ (ctx.seq.m n) 0 := by
  rcases eq_or_lt_of_le ctx.seq.hlam0_le with hl1 | hlt
  · exact case1_zero_slope_lam1 ctx hl1
  · exact case1_zero_slope_lam_lt ctx hlt

private lemma case1_sigma_le_one_ev (ctx : Case1Ctx) :
    ∀ᶠ n in atTop, (ctx.seq.lp n).σ ≤ 1 := by
  let cs := ctx.seq
  by_cases hdist : cs.s = -1 ∧ cs.c₀ = 0
  · have hc_t : Tendsto (fun n => (cs.p n).c) atTop (𝓝 0) := by
      have := cs.p_comps_tendsto.2.2.2.1
      rwa [hdist.2] at this
    filter_upwards [hc_t (Metric.ball_mem_nhds 0 one_pos)] with n hc
    have hca : |(cs.p n).c| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hc
    by_cases hcn : (cs.p n).c < 0
    · dsimp [cs, Case1Seq.lp]; rw [wellLienard_sigma_dist ⟨hdist.1, hdist.2, hcn⟩]
      linarith [(abs_lt.1 hca).1]
    · dsimp [cs, Case1Seq.lp]; rw [wellLienard_sigma_fin (fun h => hcn h.2.2)]
  · refine Eventually.of_forall fun n => ?_
    dsimp [cs, Case1Seq.lp]; rw [wellLienard_sigma_fin (fun h => hdist ⟨h.1, h.2.1⟩)]

private lemma case1_R1_deriv_bound (ctx : Case1Ctx) :
    ∃ c_R : ℕ → ℝ, Tendsto c_R atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        ctx.seq.m n * |deriv (R_1 ctx.op (ctx.seq.lp n)) (ctx.seq.m n)| /
          T_int (ctx.seq.lp n) ctx.z₀ (ctx.seq.m n) 0 ≤
          c_R n * ‖((ctx.seq.lp n).A, (ctx.seq.lp n).B, (ctx.seq.lp n).C)‖ := by
  let cs := ctx.seq
  obtain ⟨M_F, hMF_pos, hFm_ev⟩ := case1_Fm_bound_ev ctx
  obtain ⟨hA02_pos, hT0_lo⟩ := case1_T0_omega_pos_lower ctx
  obtain ⟨hGE_2, _⟩ := G_DG_and_E_limits ctx 2 (by norm_num)
  let c_ell := (1 - cs.ell0) / 2
  have hcell_pos : 0 < c_ell := half_pos (sub_pos.2 cs.hell0_lt)
  let C_R : ℝ := (2 / (2 * ∫ r in (1 : ℝ)..2, r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r)) *
    ctx.op.C_P * (Real.exp (1 / 4 : ℝ) * M_F * (ctx.z₀ / c_ell) ^ (1 / 4 : ℝ) * 4)
  have hCR_nn : 0 ≤ C_R := by
    have hz := ctx.hz0_pos
    have hCP := ctx.op.hC_P_pos
    positivity
  refine ⟨fun n => C_R * (cs.m n) ^ (7 / 4 : ℝ), ?_, ?_⟩
  · have hm74 : Tendsto (fun n => (cs.m n) ^ (7 / 4 : ℝ)) atTop (𝓝 0) := by
      simpa using cs.hm0.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 7 / 4))
    simpa using hm74.const_mul C_R
  · filter_upwards [hGE_2, hFm_ev, hT0_lo, case1_sigma_le_one_ev ctx,
      cs.hm0 (Iio_mem_nhds one_pos)] with n ⟨hmN, he_bd, hca, _, _⟩ hFm hT0 hσ1 hm1
    have hm_pos := cs.m_pos n
    have hωm_pos := cs.ωm_pos n
    have he_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by rw [ctx.hcF_eq n]; exact he_bd
    obtain ⟨r₁', hr₁', hr₁'_bd⟩ := hasDerivAt_R_1_bound ctx.op (ctx.ib n) (cs.hm_gt n) (ctx.hm_z0 n) (ctx.hdom n)
    have hθ_bd := (deriv_thetaBranch_z_wrt_m_eq_and_bound (ctx.ib n) (Or.inl rfl) he_bd'
      (cs.hm_gt n) (ctx.hm_z0 n) le_rfl).2
    have hθ_eq : (fun x => thetaPos (cs.lp n) ctx.z₀ x) = fun x => thetaBranch (cs.lp n) 1 ctx.z₀ x := rfl
    have hma_ge : c_ell * cs.m n ≤ cs.m n - cs.a n := by
      have h1 := mul_le_mul_of_nonneg_right hca hm_pos.le
      have h2 : (1 - cs.a n / cs.m n) * cs.m n = cs.m n - cs.a n := by
        field_simp [hm_pos.ne']
      dsimp only [c_ell, cs] at h1 h2 ⊢
      linarith [h1, h2]
    have ha_lt_z0 : ctx.seq.a n < ctx.z₀ := (cs.hm_gt n).trans (ctx.hm_z0 n)
    have hrat_le : (ctx.z₀ - cs.a n) / (cs.m n - cs.a n) ≤ (ctx.z₀ / c_ell) * (cs.m n)⁻¹ := by
      calc (ctx.z₀ - cs.a n) / (cs.m n - cs.a n)
          ≤ ctx.z₀ / (c_ell * cs.m n) :=
            div_le_div₀ ctx.hz0_pos.le (by linarith [cs.a_nn n]) (mul_pos hcell_pos hm_pos) hma_ge
        _ = (ctx.z₀ / c_ell) * (cs.m n)⁻¹ := by field_simp [hm_pos.ne', hcell_pos.ne']
    have hrt14 : ((ctx.z₀ - cs.a n) / (cs.m n - cs.a n)) ^ (1 / 4 : ℝ) ≤
        (ctx.z₀ / c_ell) ^ (1 / 4 : ℝ) * (cs.m n) ^ (-1 / 4 : ℝ) := by
      calc ((ctx.z₀ - cs.a n) / (cs.m n - cs.a n)) ^ (1 / 4 : ℝ)
          ≤ ((ctx.z₀ / c_ell) * (cs.m n)⁻¹) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (div_nonneg (sub_nonneg.2 ha_lt_z0.le)
              (sub_pos.2 (cs.hm_gt n)).le) hrat_le (by norm_num)
        _ = (ctx.z₀ / c_ell) ^ (1 / 4 : ℝ) * ((cs.m n)⁻¹) ^ (1 / 4 : ℝ) :=
            Real.mul_rpow (div_pos ctx.hz0_pos hcell_pos).le (inv_nonneg.2 hm_pos.le)
        _ = (ctx.z₀ / c_ell) ^ (1 / 4 : ℝ) * (cs.m n) ^ (-1 / 4 : ℝ) := by
            rw [Real.inv_rpow hm_pos.le, ← Real.rpow_neg hm_pos.le, show -(1 / 4 : ℝ) = -1 / 4 by norm_num]
    have hQ1 : cs.Q n ≤ 1 := Real.rpow_le_one hm_pos.le (Set.mem_preimage.1 hm1).le (cs.lp n).hk_pos.le
    have hω_sq2 : cs.ωm n ^ 2 ≤ 2 := by rw [cs.ωm_sq n]; linarith
    have hm_pow : cs.m n * cs.m n * (cs.m n) ^ (-1 / 4 : ℝ) = (cs.m n) ^ (7 / 4 : ℝ) := by
      calc cs.m n * cs.m n * (cs.m n) ^ (-1 / 4 : ℝ)
          = (cs.m n) ^ (1 : ℝ) * (cs.m n) ^ (1 : ℝ) * (cs.m n) ^ (-1 / 4 : ℝ) := by simp
        _ = (cs.m n) ^ ((1 : ℝ) + 1 + (-1 / 4)) := by rw [Real.rpow_add hm_pos, Real.rpow_add hm_pos]
        _ = (cs.m n) ^ (7 / 4 : ℝ) := by norm_num
    have hF_bd : cs.m n * |deriv (fun x => thetaPos (cs.lp n) ctx.z₀ x) (cs.m n)| ≤
        Real.exp (1 / 4 : ℝ) * M_F * (ctx.z₀ / c_ell) ^ (1 / 4 : ℝ) * cs.ωm n ^ 2 * (cs.m n) ^ (7 / 4 : ℝ) := by
      rw [hθ_eq]
      calc cs.m n * |deriv (fun x => thetaBranch (cs.lp n) 1 ctx.z₀ x) (cs.m n)|
          ≤ cs.m n * (Real.exp (1 / 4 : ℝ) * (cs.lp n).F (cs.m n) *
              ((ctx.z₀ - cs.a n) / (cs.m n - cs.a n)) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hθ_bd hm_pos.le
        _ ≤ cs.m n * (Real.exp (1 / 4 : ℝ) * (M_F * cs.m n * cs.ωm n ^ 2) *
              ((ctx.z₀ / c_ell) ^ (1 / 4 : ℝ) * (cs.m n) ^ (-1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hFm (Real.exp_pos _).le) hrt14
              (Real.rpow_nonneg (div_nonneg (sub_nonneg.2 ha_lt_z0.le) (sub_pos.2 (cs.hm_gt n)).le) _)
              (by positivity)) hm_pos.le
        _ = Real.exp (1 / 4 : ℝ) * M_F * (ctx.z₀ / c_ell) ^ (1 / 4 : ℝ) * cs.ωm n ^ 2 *
              (cs.m n * cs.m n * (cs.m n) ^ (-1 / 4 : ℝ)) := by ring
        _ = _ := by rw [hm_pow]
    have hT0_pos : 0 < T_int (cs.lp n) ctx.z₀ (cs.m n) 0 := T_int_pos (ctx.ib n) (cs.hm_gt n) (ctx.hm_z0 n) 0
    let A_02 := 2 * ∫ r in (1 : ℝ)..2, r ^ (2 * ((0 : ℤ) : ℝ)) / W_case1 cs.lam0 cs.ell0 r
    have hinv_T0 : 1 / T_int (cs.lp n) ctx.z₀ (cs.m n) 0 ≤ (2 / A_02) * cs.ωm n := by
      rw [div_le_iff₀ hT0_pos]
      have hA_pos : 0 < A_02 := mul_pos two_pos
        (case1_trunc_lim_pos cs.hlam0_nn cs.hlam0_le cs.hell0_nn cs.hell0_lt (by norm_num) 0 (Or.inr (Or.inl rfl)))
      calc (2 / A_02) * cs.ωm n * T_int (cs.lp n) ctx.z₀ (cs.m n) 0
          = (2 / A_02) * (cs.ωm n * T_int (cs.lp n) ctx.z₀ (cs.m n) 0) := by ring
        _ ≥ (2 / A_02) * (A_02 / 2) := mul_le_mul_of_nonneg_left hT0 (by positivity)
        _ = 1 := by field_simp [hA_pos.ne']
    have hA_02_pos : 0 < A_02 := mul_pos two_pos
      (case1_trunc_lim_pos cs.hlam0_nn cs.hlam0_le cs.hell0_nn cs.hell0_lt (by norm_num) 0 (Or.inr (Or.inl rfl)))
    have hCP_pos := ctx.op.hC_P_pos
    have hz_pos := ctx.hz0_pos
    rw [hr₁'.deriv, div_eq_mul_one_div]
    calc cs.m n * |r₁'| * (1 / T_int (cs.lp n) ctx.z₀ (cs.m n) 0)
        ≤ (cs.m n * (ctx.op.C_P * ‖((cs.lp n).A, (cs.lp n).B, (cs.lp n).C)‖ *
            |deriv (fun x => thetaPos (cs.lp n) ctx.z₀ x) (cs.m n)|)) * ((2 / A_02) * cs.ωm n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr₁'_bd hm_pos.le) hinv_T0 (by positivity) (by positivity)
      _ = (2 / A_02) * ctx.op.C_P * ‖((cs.lp n).A, (cs.lp n).B, (cs.lp n).C)‖ *
            (cs.m n * |deriv (fun x => thetaPos (cs.lp n) ctx.z₀ x) (cs.m n)|) * cs.ωm n := by ring
      _ ≤ (2 / A_02) * ctx.op.C_P * ‖((cs.lp n).A, (cs.lp n).B, (cs.lp n).C)‖ *
            (Real.exp (1 / 4 : ℝ) * M_F * (ctx.z₀ / c_ell) ^ (1 / 4 : ℝ) * cs.ωm n ^ 2 * (cs.m n) ^ (7 / 4 : ℝ)) *
            cs.ωm n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF_bd (by positivity)) hωm_pos.le
      _ = (2 / A_02) * ctx.op.C_P * (Real.exp (1 / 4 : ℝ) * M_F * (ctx.z₀ / c_ell) ^ (1 / 4 : ℝ) *
            cs.ωm n ^ 3) * (cs.m n) ^ (7 / 4 : ℝ) * ‖((cs.lp n).A, (cs.lp n).B, (cs.lp n).C)‖ := by ring
      _ ≤ (2 / A_02) * ctx.op.C_P * (Real.exp (1 / 4 : ℝ) * M_F * (ctx.z₀ / c_ell) ^ (1 / 4 : ℝ) * 4) *
            (cs.m n) ^ (7 / 4 : ℝ) * ‖((cs.lp n).A, (cs.lp n).B, (cs.lp n).C)‖ := by
          have hω3_le4' : cs.ωm n ^ 3 ≤ 4 := by
            have h1 : cs.ωm n ^ 2 ≤ 2 := hω_sq2
            have h2 : cs.ωm n ≤ Real.sqrt 2 := by rw [← Real.sqrt_sq hωm_pos.le]; exact Real.sqrt_le_sqrt h1
            have h3 : Real.sqrt 2 ≤ 2 := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
            nlinarith [hωm_pos]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hω3_le4' (by positivity)) (by positivity))
            (Real.rpow_nonneg hm_pos.le _)) (norm_nonneg _)
      _ = C_R * (cs.m n) ^ (7 / 4 : ℝ) * ‖((cs.lp n).A, (cs.lp n).B, (cs.lp n).C)‖ := rfl

private lemma case1_T0_top_and_T1_ratio0 (ctx : Case1Ctx) :
    Tendsto (fun n => T_int (ctx.seq.lp n) ctx.z₀ (ctx.seq.m n) 0) atTop atTop ∧
    Tendsto (fun n => T_int (ctx.seq.lp n) ctx.z₀ (ctx.seq.m n) 1 /
      T_int (ctx.seq.lp n) ctx.z₀ (ctx.seq.m n) 0) atTop (𝓝 0) := by
  let cs := ctx.seq
  have hm_2_ev : ∀ᶠ n in atTop, 2 * cs.m n ≤ ctx.z₀ := by
    filter_upwards [cs.hm0 (Iio_mem_nhds (half_pos ctx.hz0_pos))] with n hn
    have hn' : cs.m n < ctx.z₀ / 2 := hn
    linarith
  have hT0_log : ∀ᶠ n in atTop, (2 / Real.sqrt (6 * ctx.C_F)) * Real.log (ctx.z₀ / (2 * cs.m n)) ≤
      T_int (cs.lp n) ctx.z₀ (cs.m n) 0 := by
    filter_upwards [case1_sigma_le_one_ev ctx, hm_2_ev] with n hσ1 h2m
    simpa [ctx.hCF_eq n] using T_int_zero_log_lower (ctx.ib n) hσ1 ctx.hz0_le1 (cs.hm_gt n) h2m
  have hdiv_top : Tendsto (fun n => ctx.z₀ / (2 * cs.m n)) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro M
    let ε_m : ℝ := min 1 (ctx.z₀ / (2 * max M 1))
    have hεm_pos : 0 < ε_m := by have := ctx.hz0_pos; positivity
    filter_upwards [cs.hm0 (Iio_mem_nhds hεm_pos)] with n hmn
    have h1 : cs.m n < ctx.z₀ / (2 * max M 1) := hmn.trans_le (min_le_right _ _)
    have h2 : cs.m n * (2 * max M 1) < ctx.z₀ := (lt_div_iff₀ (by positivity)).1 h1
    exact (le_max_left M 1).trans ((le_div_iff₀ (by linarith [cs.m_pos n])).2 (by linarith))
  have hlog_top : Tendsto (fun n => Real.log (ctx.z₀ / (2 * cs.m n))) atTop atTop :=
    Real.tendsto_log_atTop.comp hdiv_top
  have hT0_top : Tendsto (fun n => T_int (cs.lp n) ctx.z₀ (cs.m n) 0) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro M
    have h1 := hlog_top.eventually (Filter.Ici_mem_atTop (M * Real.sqrt (6 * ctx.C_F) / 2))
    filter_upwards [hT0_log, h1] with n hbd hlg
    have hCF_pos : 0 < Real.sqrt (6 * ctx.C_F) := Real.sqrt_pos.2 (by linarith [ctx.hCF_pos])
    have h2 : M ≤ (2 / Real.sqrt (6 * ctx.C_F)) * Real.log (ctx.z₀ / (2 * cs.m n)) := by
      rw [show (2 / Real.sqrt (6 * ctx.C_F)) * Real.log (ctx.z₀ / (2 * cs.m n)) =
        Real.log (ctx.z₀ / (2 * cs.m n)) / (Real.sqrt (6 * ctx.C_F) / 2) by ring, le_div_iff₀ (by positivity)]
      linarith
    exact h2.trans hbd
  refine ⟨hT0_top, ?_⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  let r₁ : ℝ := min (ctx.z₀ / 2) ((ε / 2) ^ (4 / 7 : ℝ))
  have hr₁_pos : 0 < r₁ := by have := ctx.hz0_pos; positivity
  have hr₁_le : r₁ ≤ ctx.z₀ := (min_le_left _ _).trans (half_lt_self ctx.hz0_pos).le
  have hr₁_pow : r₁ ^ (7 / 4 : ℝ) ≤ ε / 2 := by
    have h1 : r₁ ≤ (ε / 2) ^ (4 / 7 : ℝ) := min_le_right _ _
    have h2 := Real.rpow_le_rpow hr₁_pos.le h1 (by norm_num : (0 : ℝ) ≤ 7 / 4)
    rwa [← Real.rpow_mul (by positivity), show (4 / 7 : ℝ) * (7 / 4) = 1 by norm_num, Real.rpow_one] at h2
  let C_tail : ℝ := ctx.z₀ * (2 / (Real.sqrt (ctx.c_F / 512) * (r₁ / 2) * Real.sqrt (r₁ ^ (9 / 4 : ℝ))))
  have hCtail_pos : 0 < C_tail := by have := ctx.hcF_pos; have := ctx.hz0_pos; positivity
  filter_upwards [hT0_top.eventually (Filter.Ioi_mem_atTop (2 * C_tail / ε)),
    cs.hm0 (Iio_mem_nhds (half_pos hr₁_pos))] with n hT0b hmr1
  have hT0_pos := T_int_pos (ctx.ib n) (cs.hm_gt n) (ctx.hm_z0 n) 0
  have hT1_pos := T_int_pos (ctx.ib n) (cs.hm_gt n) (ctx.hm_z0 n) 1
  have hup := T_int_one_upper (ctx.ib n) ctx.hz0_le1 (cs.hm_gt n) hr₁_pos hmr1 hr₁_le
  rw [ctx.hcF_eq n] at hup
  have hdiv : T_int (cs.lp n) ctx.z₀ (cs.m n) 1 / T_int (cs.lp n) ctx.z₀ (cs.m n) 0 ≤
      r₁ ^ (7 / 4 : ℝ) + C_tail / T_int (cs.lp n) ctx.z₀ (cs.m n) 0 := by
    rw [div_le_iff₀ hT0_pos, add_mul, div_mul_cancel₀ _ hT0_pos.ne']; exact hup
  have htail_lt : C_tail / T_int (cs.lp n) ctx.z₀ (cs.m n) 0 < ε / 2 := by
    rw [div_lt_iff₀ hT0_pos]
    have h1 : 2 * C_tail / ε < T_int (cs.lp n) ctx.z₀ (cs.m n) 0 := hT0b
    have h2 : 2 * C_tail < T_int (cs.lp n) ctx.z₀ (cs.m n) 0 * ε := (div_lt_iff₀ hε).1 h1
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hT1_pos hT0_pos)]
  linarith

private lemma case1_L_crit_hasDerivAt (ctx : Case1Ctx) {n : ℕ}
    (hm2 : ctx.seq.m n * 2 < ctx.z₀) (he_bd : (ctx.ib n).e ≤ Real.sqrt (ctx.c_F / 512) / 8) :
    let cs := ctx.seq
    ∃ r₁' : ℝ,
      HasDerivAt (L_crit ctx.op (cs.lp n))
        ((cs.lp n).A * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 0) (cs.m n) +
         (cs.lp n).B * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 1) (cs.m n) +
         (cs.lp n).C * deriv (fun m => T_int (cs.lp n) ctx.z₀ m (-1)) (cs.m n) + r₁')
        (cs.m n) ∧
      deriv (R_1 ctx.op (cs.lp n)) (cs.m n) = r₁' := by
  let cs := ctx.seq
  have he_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by rw [ctx.hcF_eq n]; exact he_bd
  have hd0 := (hasDerivAt_T_int_case1 (ctx.ib n) he_bd' (cs.hm_gt n) (by norm_num : (1 : ℝ) < 2) hm2 0).2.2.2.2
  have hd1 := (hasDerivAt_T_int_case1 (ctx.ib n) he_bd' (cs.hm_gt n) (by norm_num : (1 : ℝ) < 2) hm2 1).2.2.2.2
  have hdm1 := (hasDerivAt_T_int_case1 (ctx.ib n) he_bd' (cs.hm_gt n) (by norm_num : (1 : ℝ) < 2) hm2 (-1)).2.2.2.2
  obtain ⟨r₁', hr₁', _⟩ := hasDerivAt_R_1_bound ctx.op (ctx.ib n) (cs.hm_gt n) (ctx.hm_z0 n) (ctx.hdom n)
  refine ⟨r₁', ?_, hr₁'.deriv⟩
  have hA := (hd0.deriv ▸ hd0).const_mul (cs.lp n).A
  have hB := (hd1.deriv ▸ hd1).const_mul (cs.lp n).B
  have hC := (hdm1.deriv ▸ hdm1).const_mul (cs.lp n).C
  exact ((hA.add hB).add hC).add hr₁'

lemma prop_slope_case1 (ctx : Case1Ctx) (μ : ℕ → ℝ) (hμ_ne : ∀ n, μ n ≠ 0)
    (w : ℕ → ℝ × ℝ × ℝ) (w₀ : ℝ × ℝ × ℝ) (hw : Tendsto w atTop (𝓝 w₀)) (hwA : w₀.1 ≠ 0)
    (hA : ∀ n, (ctx.seq.lp n).A = μ n * (w n).1)
    (hB : ∀ n, (ctx.seq.lp n).B = μ n * (w n).2.1)
    (hC : ∀ n, (ctx.seq.lp n).C = μ n * (w n).2.2) :
    ∀ᶠ n in atTop, 0 < (ctx.seq.lp n).A * deriv (L_crit ctx.op (ctx.seq.lp n)) (ctx.seq.m n) := by
  let cs := ctx.seq
  obtain ⟨hT0_top, hT1_ratio0⟩ := case1_T0_top_and_T1_ratio0 ctx
  obtain ⟨c_R, hcR0, hcR_ev⟩ := case1_R1_deriv_bound ctx
  obtain ⟨hGE_2, _⟩ := G_DG_and_E_limits ctx 2 (by norm_num)
  have hw1_t : Tendsto (fun n => (w n).1) atTop (𝓝 w₀.1) := (continuous_fst.tendsto w₀).comp hw
  have hw2_t : Tendsto (fun n => (w n).2.1) atTop (𝓝 w₀.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto w₀).comp hw
  have hw_norm_t : Tendsto (fun n => ‖w n‖) atTop (𝓝 ‖w₀‖) := hw.norm
  have hBA_t : Tendsto (fun n => (ctx.seq.lp n).B / (ctx.seq.lp n).A) atTop (𝓝 (w₀.2.1 / w₀.1)) := by
    refine (hw2_t.div hw1_t hwA).congr' ?_
    filter_upwards [hw1_t.eventually_ne hwA] with n hw1
    dsimp only [Pi.div_apply]
    rw [hA n, hB n]; field_simp [hμ_ne n, hw1]
  have h_inv_w1_t : Tendsto (fun n => ‖w n‖ / |(w n).1|) atTop (𝓝 (‖w₀‖ / |w₀.1|)) :=
    hw_norm_t.div hw1_t.abs (abs_ne_zero.2 hwA)
  have hR_t : Tendsto (fun n => R_1 ctx.op (cs.lp n) (cs.m n) /
      ((cs.lp n).A * T_int (cs.lp n) ctx.z₀ (cs.m n) 0)) atTop (𝓝 0) := by
    have hup_t : Tendsto (fun n => ctx.op.C_P * (‖w n‖ / |(w n).1|) /
        T_int (cs.lp n) ctx.z₀ (cs.m n) 0) atTop (𝓝 0) := by
      have hnum : Tendsto (fun n => ctx.op.C_P * (‖w n‖ / |(w n).1|)) atTop (𝓝 (ctx.op.C_P * (‖w₀‖ / |w₀.1|))) :=
        tendsto_const_nhds.mul h_inv_w1_t
      exact hnum.div_atTop hT0_top
    have hbd : ∀ᶠ n in atTop,
        |R_1 ctx.op (cs.lp n) (cs.m n) / ((cs.lp n).A * T_int (cs.lp n) ctx.z₀ (cs.m n) 0)| ≤
        ctx.op.C_P * (‖w n‖ / |(w n).1|) / T_int (cs.lp n) ctx.z₀ (cs.m n) 0 := by
      filter_upwards [hw1_t.eventually_ne hwA] with n hw1
      have hT0_pos := T_int_pos (ctx.ib n) (cs.hm_gt n) (ctx.hm_z0 n) 0
      have hR_le : |R_1 ctx.op (cs.lp n) (cs.m n)| ≤ ctx.op.C_P * ‖((cs.lp n).A, (cs.lp n).B, (cs.lp n).C)‖ :=
        (ctx.op.eq_Pouter _ (ctx.hdom n)).1
      have hn_eq : ‖((cs.lp n).A, (cs.lp n).B, (cs.lp n).C)‖ = |μ n| * ‖w n‖ := by
        rw [hA n, hB n, hC n, ← Real.norm_eq_abs, ← norm_smul]; congr 1
      have hA_ne : (cs.lp n).A ≠ 0 := by rw [hA n]; exact mul_ne_zero (hμ_ne n) hw1
      rw [abs_div, abs_mul, abs_of_pos hT0_pos, div_le_div_iff₀ (mul_pos (abs_pos.2 hA_ne) hT0_pos) hT0_pos]
      have hA_abs : |(cs.lp n).A| = |μ n| * |(w n).1| := by rw [hA n, abs_mul]
      calc |R_1 ctx.op (cs.lp n) (cs.m n)| * T_int (cs.lp n) ctx.z₀ (cs.m n) 0
          ≤ (ctx.op.C_P * (|μ n| * ‖w n‖)) * T_int (cs.lp n) ctx.z₀ (cs.m n) 0 :=
            mul_le_mul_of_nonneg_right (hR_le.trans_eq (by rw [hn_eq])) hT0_pos.le
        _ = ctx.op.C_P * (‖w n‖ / |(w n).1|) * (|(cs.lp n).A| * T_int (cs.lp n) ctx.z₀ (cs.m n) 0) := by
            rw [hA_abs]; field_simp [abs_ne_zero.2 hw1, abs_ne_zero.2 (hμ_ne n)]
    exact bp_tendsto_abs_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_t
      (Eventually.of_forall fun _ => abs_nonneg _) hbd)
  have hCA_t : Tendsto (fun n => (cs.lp n).C * T_int (cs.lp n) ctx.z₀ (cs.m n) (-1) /
      ((cs.lp n).A * T_int (cs.lp n) ctx.z₀ (cs.m n) 0)) atTop (𝓝 (-1)) := by
    have hlim : Tendsto (fun n => -1 - ((cs.lp n).B / (cs.lp n).A) *
        (T_int (cs.lp n) ctx.z₀ (cs.m n) 1 / T_int (cs.lp n) ctx.z₀ (cs.m n) 0) -
        R_1 ctx.op (cs.lp n) (cs.m n) / ((cs.lp n).A * T_int (cs.lp n) ctx.z₀ (cs.m n) 0)) atTop (𝓝 (-1)) := by
      simpa using (tendsto_const_nhds.sub (hBA_t.mul hT1_ratio0)).sub hR_t
    refine hlim.congr' ?_
    filter_upwards [hw1_t.eventually_ne hwA] with n hw1
    have hT0_ne := (T_int_pos (ctx.ib n) (cs.hm_gt n) (ctx.hm_z0 n) 0).ne'
    have hA_ne : (cs.lp n).A ≠ 0 := by rw [hA n]; exact mul_ne_zero (hμ_ne n) hw1
    have hL0 := ctx.hL0 n
    dsimp [L_crit] at hL0
    have hC_eq : (ctx.seq.lp n).C * T_int (ctx.seq.lp n) ctx.z₀ (ctx.seq.m n) (-1) =
        -((ctx.seq.lp n).A * T_int (ctx.seq.lp n) ctx.z₀ (ctx.seq.m n) 0 +
          (ctx.seq.lp n).B * T_int (ctx.seq.lp n) ctx.z₀ (ctx.seq.m n) 1 +
          R_1 ctx.op (ctx.seq.lp n) (ctx.seq.m n)) := by linarith
    dsimp only [cs] at hA_ne hT0_ne ⊢
    rw [hC_eq]; field_simp [hA_ne, hT0_ne]; ring
  have hBA_d1_0 : Tendsto (fun n => ((cs.lp n).B / (cs.lp n).A) *
      (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 1) (cs.m n) /
        T_int (cs.lp n) ctx.z₀ (cs.m n) 0)) atTop (𝓝 0) := by
    simpa using hBA_t.mul (case1_one_slope ctx)
  have hcR_term0 : Tendsto (fun n => c_R n * (‖w n‖ / |(w n).1|)) atTop (𝓝 0) := by
    simpa using hcR0.mul h_inv_w1_t
  filter_upwards [hGE_2, hw1_t.eventually_ne hwA,
    hCA_t (Icc_mem_nhds (by norm_num : (-5 / 4 : ℝ) < -1) (by norm_num : (-1 : ℝ) < -3 / 4)),
    case1_zero_slope ctx (1 / 8) (by norm_num),
    case1_neg1_slope ctx (1 / 8) (by norm_num),
    hBA_d1_0 (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8)),
    hcR_ev, hcR_term0 (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with
    n ⟨hm2, he_bd, _, _, _⟩ hw1 hCA h0 hm1 hBA1 hcR hcR_sm
  obtain ⟨r₁', hr₁', hr₁'_eq⟩ := case1_L_crit_hasDerivAt ctx hm2 he_bd
  have hT0_pos := T_int_pos (ctx.ib n) (cs.hm_gt n) (ctx.hm_z0 n) 0
  have hTm1_pos := T_int_pos (ctx.ib n) (cs.hm_gt n) (ctx.hm_z0 n) (-1)
  have hA_ne : (cs.lp n).A ≠ 0 := by rw [hA n]; exact mul_ne_zero (hμ_ne n) hw1
  have hBA1' : |(cs.lp n).B / (cs.lp n).A * (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 1) (cs.m n) /
      T_int (cs.lp n) ctx.z₀ (cs.m n) 0)| < 1 / 8 := by
    simpa only [Real.dist_eq, sub_zero] using Metric.mem_ball.1 (Set.mem_preimage.1 hBA1)
  have hR_ratio : |cs.m n * r₁' / ((cs.lp n).A * T_int (cs.lp n) ctx.z₀ (cs.m n) 0)| < 1 / 8 := by
    have hn_eq : ‖((cs.lp n).A, (cs.lp n).B, (cs.lp n).C)‖ = |μ n| * ‖w n‖ := by
      rw [hA n, hB n, hC n, ← Real.norm_eq_abs, ← norm_smul]; congr 1
    have hA_abs : |(cs.lp n).A| = |μ n| * |(w n).1| := by rw [hA n, abs_mul]
    have h1 : cs.m n * |r₁'| / T_int (cs.lp n) ctx.z₀ (cs.m n) 0 ≤ c_R n * (|μ n| * ‖w n‖) := by
      rwa [hr₁'_eq, hn_eq] at hcR
    have h2 : |cs.m n * r₁' / ((cs.lp n).A * T_int (cs.lp n) ctx.z₀ (cs.m n) 0)| ≤
        c_R n * (‖w n‖ / |(w n).1|) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (cs.m_pos n), abs_of_pos hT0_pos]
      calc cs.m n * |r₁'| / (|(cs.lp n).A| * T_int (cs.lp n) ctx.z₀ (cs.m n) 0)
          = (cs.m n * |r₁'| / T_int (cs.lp n) ctx.z₀ (cs.m n) 0) / |(cs.lp n).A| := by ring
        _ ≤ (c_R n * (|μ n| * ‖w n‖)) / (|μ n| * |(w n).1|) := by
            rw [hA_abs]; exact div_le_div_of_nonneg_right h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = c_R n * (‖w n‖ / |(w n).1|) := by field_simp [abs_ne_zero.2 (hμ_ne n), abs_ne_zero.2 hw1]
    exact h2.trans_lt hcR_sm
  have hprod_ge : (45 / 32 : ℝ) ≤ ((cs.lp n).C * T_int (cs.lp n) ctx.z₀ (cs.m n) (-1) /
      ((cs.lp n).A * T_int (cs.lp n) ctx.z₀ (cs.m n) 0)) *
      (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m (-1)) (cs.m n) /
        T_int (cs.lp n) ctx.z₀ (cs.m n) (-1)) := by
    have hq_le : _ ≤ (-3 / 4 : ℝ) := hCA.2
    nlinarith [hm1, hq_le]
  have hslope_eq : cs.m n * deriv (L_crit ctx.op (cs.lp n)) (cs.m n) /
      ((cs.lp n).A * T_int (cs.lp n) ctx.z₀ (cs.m n) 0) =
      (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 0) (cs.m n) /
        T_int (cs.lp n) ctx.z₀ (cs.m n) 0) +
      ((cs.lp n).B / (cs.lp n).A) * (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m 1) (cs.m n) /
        T_int (cs.lp n) ctx.z₀ (cs.m n) 0) +
      ((cs.lp n).C * T_int (cs.lp n) ctx.z₀ (cs.m n) (-1) /
        ((cs.lp n).A * T_int (cs.lp n) ctx.z₀ (cs.m n) 0)) *
      (cs.m n * deriv (fun m => T_int (cs.lp n) ctx.z₀ m (-1)) (cs.m n) /
        T_int (cs.lp n) ctx.z₀ (cs.m n) (-1)) +
      (cs.m n * r₁' / ((cs.lp n).A * T_int (cs.lp n) ctx.z₀ (cs.m n) 0)) := by
    have hdr := hr₁'.deriv
    dsimp only [cs] at hA_ne hT0_pos hTm1_pos ⊢; rw [hdr]; field_simp [hA_ne, hT0_pos.ne', hTm1_pos.ne']
  have hslope_pos : 0 < cs.m n * deriv (L_crit ctx.op (cs.lp n)) (cs.m n) /
      ((cs.lp n).A * T_int (cs.lp n) ctx.z₀ (cs.m n) 0) := by
    have h1 := (abs_lt.1 hBA1').1
    have h2 := (abs_lt.1 hR_ratio).1
    linarith
  have hA_sq : 0 < (cs.lp n).A ^ 2 * T_int (cs.lp n) ctx.z₀ (cs.m n) 0 :=
    mul_pos (sq_pos_of_ne_zero hA_ne) hT0_pos
  have hnum_pos : 0 < cs.m n * ((cs.lp n).A * deriv (L_crit ctx.op (cs.lp n)) (cs.m n)) := by
    have hmul := mul_pos hslope_pos hA_sq
    dsimp only [cs] at hA_ne hT0_pos hmul ⊢
    convert hmul using 1
    field_simp [hA_ne, hT0_pos.ne']
  exact pos_of_mul_pos_right hnum_pos (cs.m_pos n).le

end Case1Ctx

end CaseOne

end TwoSaddlePairs
