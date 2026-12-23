module

public import TwoSaddlePairs.InnerPassage

@[expose] public section

/-!
# Boundary Passage: Matching `Δ`, `eq:timebounds`, `lem:two`, and Boundary Stability

This module completes Section 5.1 of *Pairs of limit cycles near quadratic Hamiltonian
two-saddle loops*:

1. Time integrals `T_int`, outer return log-derivative `R_1`, critical sum `L_crit`,
   mismatch `Δ`, and `eq:critical` (`eq_critical`);
2. Return-map conjugacy bridge along any `SingleOval` near the boundary (`singleOval_delta_bridge`);
3. Uniform asymptotic bounds `eq:timebounds` and `J_area_neg1_bound`;
4. Lemma `lem:two` (`lem_two`) and boundary stability sign tests (`boundary_stability_sign_of_BC_nonpos`).
-/

namespace TwoSaddlePairs

open Set Filter Topology MeasureTheory

section MatchingAndLemTwo

private lemma tendsto_of_abs_tendsto_zero {α : Type*} {l : Filter α} {f : α → ℝ}
    (h : Tendsto (fun x => |f x|) l (𝓝 0)) : Tendsto f l (𝓝 0) :=
  Metric.tendsto_nhds.2 fun ε hε => by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.1 h ε hε

private lemma omega_pos_of_pos {lp : LienardParams} {z : ℝ} (hz : 0 < z) : 0 < omega lp z :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg lp.hσ_pos (Real.rpow_nonneg hz.le lp.k))

private lemma omega_sq_eq' {lp : LienardParams} {z : ℝ} (hz : 0 ≤ z) :
    omega lp z ^ 2 = lp.σ + z ^ lp.k := by
  dsimp [omega]
  exact Real.sq_sqrt (add_nonneg lp.hσ_pos.le (Real.rpow_nonneg hz _))

private lemma omega_mono {lp : LienardParams} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    omega lp x ≤ omega lp y := by
  dsimp [omega]
  exact Real.sqrt_le_sqrt (add_le_add_right (Real.rpow_le_rpow hx hxy lp.hk_pos.le) lp.σ)

private lemma sqrt_lp_σ_le_omega {lp : LienardParams} {z : ℝ} (hz : 0 ≤ z) :
    Real.sqrt lp.σ ≤ omega lp z := by
  dsimp [omega]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Real.rpow_nonneg hz lp.k))

/-- Inner passage time moment `T_i = ∫_m^{z₀} z^{ki} (1/v_+ + 1/v_-) dz` (`eq:time`). -/
noncomputable def T_int (lp : LienardParams) (z₀ m : ℝ) (i : ℤ) : ℝ :=
  ∫ z in m..z₀, z ^ (lp.k * (i : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m)

/-- Outer log-derivative correction `R_1 = log P'(θ_+)` (`eq:time`). -/
noncomputable def R_1 {b₀ c₀ s c z₀ : ℝ} (op : OuterPassageData b₀ c₀ s c z₀)
    (lp : LienardParams) (m : ℝ) : ℝ :=
  Real.log (fderiv ℝ op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ m) ((0, 0), 1))

/-- Critical multiplier exponent `L = A T_0 + B T_1 + C T_{-1} + R_1` (`eq:time`). -/
noncomputable def L_crit {b₀ c₀ s c z₀ : ℝ} (op : OuterPassageData b₀ c₀ s c z₀)
    (lp : LienardParams) (m : ℝ) : ℝ :=
  lp.A * T_int lp z₀ m 0 + lp.B * T_int lp z₀ m 1 + lp.C * T_int lp z₀ m (-1) + R_1 op lp m

/-- Arrival kinetic-energy mismatch `Δ(m) = P_out(θ_+(m)) - θ_-(m)` (`eq:critical`). -/
noncomputable def Delta {b₀ c₀ s c z₀ : ℝ} (op : OuterPassageData b₀ c₀ s c z₀)
    (lp : LienardParams) (m : ℝ) : ℝ :=
  op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ m) - thetaNeg lp z₀ m

/-- Membership of `((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ m)` in `op`'s domain. -/
def OuterDomMem {b₀ c₀ s c z₀ : ℝ} (op : OuterPassageData b₀ c₀ s c z₀)
    (lp : LienardParams) (m : ℝ) : Prop :=
  ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ m) ∈
    (op.U_fp ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) op.r_g) ×ˢ Metric.ball op.θ_lim op.r_θ

lemma outerDomOpen {b₀ c₀ s c z₀ : ℝ} (op : OuterPassageData b₀ c₀ s c z₀) :
    IsOpen ((op.U_fp ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) op.r_g) ×ˢ Metric.ball op.θ_lim op.r_θ) :=
  (op.hU_fp_open.prod Metric.isOpen_ball).prod Metric.isOpen_ball

private lemma thetaPos_contDiffAt {lp : LienardParams} {a z₀ m : ℝ}
    (ib : InnerBounds lp a z₀) (ham : a < m) (hmz : m < z₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x => thetaPos lp z₀ x) m :=
  (innerBranch_joint_contDiffAt ib (Or.inl rfl) ham hmz le_rfl).2.2.comp m
    (contDiffAt_const.prodMk contDiffAt_id)

private lemma thetaNeg_contDiffAt {lp : LienardParams} {a z₀ m : ℝ}
    (ib : InnerBounds lp a z₀) (ham : a < m) (hmz : m < z₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x => thetaNeg lp z₀ x) m :=
  (innerBranch_joint_contDiffAt ib (Or.inr rfl) ham hmz le_rfl).2.2.comp m
    (contDiffAt_const.prodMk contDiffAt_id)

private lemma vPos_contDiffAt {lp : LienardParams} {a z₀ m : ℝ}
    (ib : InnerBounds lp a z₀) (ham : a < m) (hmz : m < z₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x => vPos lp z₀ x) m :=
  (innerBranch_joint_contDiffAt ib (Or.inl rfl) ham hmz le_rfl).2.1.comp m
    (contDiffAt_const.prodMk contDiffAt_id)

private lemma outerDomMem_eventually {b₀ c₀ s c z₀ : ℝ} (op : OuterPassageData b₀ c₀ s c z₀)
    {lp : LienardParams} {a m : ℝ} (ib : InnerBounds lp a z₀)
    (ham : a < m) (hmz : m < z₀) (hdom : OuterDomMem op lp m) :
    ∀ᶠ x in 𝓝 m, a < x ∧ x < z₀ ∧ OuterDomMem op lp x := by
  have hpos_ca : ContinuousAt (fun x => ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ x)) m :=
    continuousAt_const.prodMk (thetaPos_contDiffAt ib ham hmz).continuousAt
  have hev_ioo : ∀ᶠ x in 𝓝 m, x ∈ Set.Ioo a z₀ :=
    Filter.eventually_of_mem (Ioo_mem_nhds ham hmz) fun _ h => h
  have hev_dom : ∀ᶠ x in 𝓝 m, OuterDomMem op lp x :=
    hpos_ca.eventually ((outerDomOpen op).mem_nhds hdom)
  filter_upwards [hev_ioo, hev_dom] with x hx1 hx2
  exact ⟨hx1.1, hx1.2, hx2⟩

private lemma outerDomMem_nhds_Ioo {b₀ c₀ s c z₀ : ℝ} (op : OuterPassageData b₀ c₀ s c z₀)
    {lp : LienardParams} {a m : ℝ} (ib : InnerBounds lp a z₀)
    (ham : a < m) (hmz : m < z₀) (hdom : OuterDomMem op lp m) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo (m - δ) (m + δ), a < x ∧ x < z₀ ∧ OuterDomMem op lp x := by
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.mem_nhds_iff.1 (outerDomMem_eventually op ib ham hmz hdom)
  refine ⟨δ, hδ_pos, fun x hx => hδ_spec ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma vBranch_continuousOn_z {lp : LienardParams} {σ_s a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hzz₀ : z ≤ z₀) :
    ContinuousOn (fun x => vBranch lp σ_s x m) (Set.Ioc m z) := fun x hx => by
  have h1 : ContinuousAt (fun q : ℝ × ℝ => vBranch lp σ_s q.1 q.2) (x, m) :=
    (innerBranch_joint_contDiffAt ib hσs ham hx.1 (hx.2.trans hzz₀)).2.1.continuousAt
  let g : ℝ → ℝ × ℝ := fun y => (y, m)
  have hg : ContinuousAt g x := continuousAt_id.prodMk continuousAt_const
  exact (h1.comp (f := g) hg).continuousWithinAt

lemma T_int_weight_integrable {lp : LienardParams} {σ_s a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) (i : ℤ) :
    IntervalIntegrable (fun x => x ^ (lp.k * (i : ℝ)) / vBranch lp σ_s x m) volume m z := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hbase : IntervalIntegrable (fun x => 1 / vBranch lp σ_s x m) volume m z :=
    (innerTime_eq_integral ib hσs ham hmz hzz₀).1
  let M : ℝ := max (m ^ (lp.k * (i : ℝ))) (z ^ (lp.k * (i : ℝ)))
  have hM_nn : 0 ≤ M := le_max_of_le_left (Real.rpow_nonneg hm_pos.le _)
  have hpow_cont : ContinuousOn (fun x : ℝ => x ^ (lp.k * (i : ℝ))) (Set.Ioc m z) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (hm_pos.trans hx.1).ne'
  have hv_cont := vBranch_continuousOn_z ib hσs ham hzz₀
  have h_meas : AEStronglyMeasurable (fun x => x ^ (lp.k * (i : ℝ)) / vBranch lp σ_s x m)
      (volume.restrict (Set.uIoc m z)) := by
    rw [Set.uIoc_of_le hmz.le]
    exact (hpow_cont.div hv_cont fun x hx =>
      (vBranch_pos ib hσs ham hx.1 (hx.2.trans hzz₀)).ne').aestronglyMeasurable measurableSet_Ioc
  refine (hbase.const_mul M).mono_fun' h_meas ?_
  rw [Set.uIoc_of_le hmz.le]
  refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
  have hx_pos : 0 < x := hm_pos.trans hx.1
  have hv_pos : 0 < vBranch lp σ_s x m := vBranch_pos ib hσs ham hx.1 (hx.2.trans hzz₀)
  have hpow_nn : 0 ≤ x ^ (lp.k * (i : ℝ)) := Real.rpow_nonneg hx_pos.le _
  have hpow_le : x ^ (lp.k * (i : ℝ)) ≤ M := by
    rcases le_total 0 (lp.k * (i : ℝ)) with hki | hki
    · exact (Real.rpow_le_rpow hx_pos.le hx.2 hki).trans (le_max_right _ _)
    · have h1 : x ^ (lp.k * (i : ℝ)) ≤ m ^ (lp.k * (i : ℝ)) := by
        rw [← neg_neg (lp.k * (i : ℝ)), Real.rpow_neg hx_pos.le, Real.rpow_neg hm_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos _) (Real.rpow_le_rpow hm_pos.le hx.1.le (neg_nonneg.2 hki))
      exact h1.trans (le_max_left _ _)
  dsimp only
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hpow_nn, abs_of_pos hv_pos, div_eq_mul_inv,
    mul_one_div]
  exact div_le_div_of_nonneg_right hpow_le hv_pos.le

lemma T_int_eq_add {lp : LienardParams} {a z₀ m : ℝ}
    (ib : InnerBounds lp a z₀) (ham : a < m) (hmz : m < z₀) (i : ℤ) :
    T_int lp z₀ m i =
      (∫ z in m..z₀, z ^ (lp.k * (i : ℝ)) / vPos lp z m) +
      (∫ z in m..z₀, z ^ (lp.k * (i : ℝ)) / vNeg lp z m) := by
  have hp := T_int_weight_integrable ib (Or.inl rfl) ham hmz le_rfl i
  have hn := T_int_weight_integrable ib (Or.inr rfl) ham hmz le_rfl i
  dsimp [T_int, vPos, vNeg]
  rw [← intervalIntegral.integral_add hp hn]
  refine intervalIntegral.integral_congr fun z _ => ?_
  ring

lemma integral_G_div_v_sum {lp : LienardParams} {a z₀ m : ℝ}
    (ib : InnerBounds lp a z₀) (ham : a < m) (hmz : m < z₀) :
    (∫ z in m..z₀, lp.G z / vPos lp z m) + (∫ z in m..z₀, lp.G z / vNeg lp z m) =
      lp.A * T_int lp z₀ m 0 + lp.B * T_int lp z₀ m 1 + lp.C * T_int lp z₀ m (-1) := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hbranch : ∀ σ_s : ℝ, σ_s = 1 ∨ σ_s = -1 →
      ∫ z in m..z₀, lp.G z / vBranch lp σ_s z m =
        lp.A * (∫ z in m..z₀, z ^ (lp.k * ((0 : ℤ) : ℝ)) / vBranch lp σ_s z m) +
        lp.B * (∫ z in m..z₀, z ^ (lp.k * ((1 : ℤ) : ℝ)) / vBranch lp σ_s z m) +
        lp.C * (∫ z in m..z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m) := by
    intro σ_s hσs
    have h0 := (T_int_weight_integrable ib hσs ham hmz le_rfl 0).const_mul lp.A
    have h1 := (T_int_weight_integrable ib hσs ham hmz le_rfl 1).const_mul lp.B
    have hm1 := (T_int_weight_integrable ib hσs ham hmz le_rfl (-1)).const_mul lp.C
    rw [← intervalIntegral.integral_const_mul lp.A, ← intervalIntegral.integral_const_mul lp.B,
      ← intervalIntegral.integral_const_mul lp.C, ← intervalIntegral.integral_add h0 h1,
      ← intervalIntegral.integral_add (h0.add h1) hm1]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hmz.le]
    refine Filter.Eventually.of_forall fun z hz => ?_
    have hz_pos : 0 < z := hm_pos.trans hz.1
    have hzk0 : z ^ (lp.k * ((0 : ℤ) : ℝ)) = 1 := by simp
    have hzk1 : z ^ (lp.k * ((1 : ℤ) : ℝ)) = z ^ lp.k := by simp
    have hzkm1 : z ^ (lp.k * ((-1 : ℤ) : ℝ)) = (z ^ lp.k)⁻¹ := by
      rw [Int.cast_neg, Int.cast_one, mul_neg_one, Real.rpow_neg hz_pos.le]
    dsimp [LienardParams.G]
    rw [hzk0, hzk1, hzkm1, div_eq_mul_inv (lp.C) (z ^ lp.k)]
    ring
  rw [show vPos lp = vBranch lp 1 from rfl, show vNeg lp = vBranch lp (-1) from rfl,
    hbranch 1 (Or.inl rfl), hbranch (-1) (Or.inr rfl),
    T_int_eq_add ib ham hmz 0, T_int_eq_add ib ham hmz 1, T_int_eq_add ib ham hmz (-1)]
  dsimp [vPos, vNeg]; ring

theorem eq_critical {b₀ c₀ s c z₀ : ℝ} (op : OuterPassageData b₀ c₀ s c z₀)
    {lp : LienardParams} {a m : ℝ} (ib : InnerBounds lp a z₀)
    (ham : a < m) (hmz : m < z₀) (hdom : OuterDomMem op lp m) :
    HasDerivAt (Delta op lp)
      (deriv (fun x => thetaNeg lp z₀ x) m * (Real.exp (L_crit op lp m) - 1)) m := by
  let p_m := ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ m)
  have hP_cdAt : ContDiffAt ℝ (⊤ : ℕ∞) op.P_out p_m :=
    op.hP_cd.contDiffAt ((outerDomOpen op).mem_nhds hdom)
  have hpos_der := deriv_thetaPos ib ham hmz le_rfl
  have hneg_der := deriv_thetaNeg ib ham hmz le_rfl
  have hline : HasDerivAt (fun x => ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ x))
      ((-lp.F m * Real.exp (∫ z in m..z₀, lp.G z / vPos lp z m)) •
        (((0 : FParam), (0 : ℝ × ℝ × ℝ)), (1 : ℝ))) m := by
    have hd := (hasDerivAt_const m (lpToFParam lp, (lp.A, lp.B, lp.C))).prodMk hpos_der
    refine hd.congr_deriv ?_
    ext <;> simp [smul_zero, smul_eq_mul, mul_one]
  have hP_comp := (hP_cdAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt m hline
  change HasDerivAt (fun x => op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ x)) _ m
    at hP_comp
  have hΔ_der := hP_comp.fun_sub hneg_der
  have hf_exp : (fderiv ℝ op.P_out p_m) (((0 : FParam), (0 : ℝ × ℝ × ℝ)), (1 : ℝ)) =
      Real.exp (R_1 op lp m) := by
    have hlo := op.hP_deriv_lo p_m hdom
    dsimp [R_1, p_m]
    exact (Real.exp_log (by linarith)).symm
  have hsum := integral_G_div_v_sum ib ham hmz
  have hL_eq : L_crit op lp m =
      (∫ z in m..z₀, lp.G z / vPos lp z m) + (∫ z in m..z₀, lp.G z / vNeg lp z m) + R_1 op lp m := by
    dsimp [L_crit]; linarith
  have hFm_neg : -lp.F m * Real.exp (-∫ z in m..z₀, lp.G z / vNeg lp z m) =
      deriv (fun x => thetaNeg lp z₀ x) m := hneg_der.deriv.symm
  refine hΔ_der.congr_deriv ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, hf_exp, ← hFm_neg, hL_eq, Real.exp_add, Real.exp_add]
  have hcancel : Real.exp (-∫ z in m..z₀, lp.G z / vNeg lp z m) *
      Real.exp (∫ z in m..z₀, lp.G z / vNeg lp z m) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc (-lp.F m * Real.exp (∫ z in m..z₀, lp.G z / vPos lp z m)) * Real.exp (R_1 op lp m) -
        (-lp.F m * Real.exp (-∫ z in m..z₀, lp.G z / vNeg lp z m))
      = (-lp.F m * (Real.exp (-∫ z in m..z₀, lp.G z / vNeg lp z m) *
          Real.exp (∫ z in m..z₀, lp.G z / vNeg lp z m)) *
          Real.exp (∫ z in m..z₀, lp.G z / vPos lp z m)) * Real.exp (R_1 op lp m) -
        (-lp.F m * Real.exp (-∫ z in m..z₀, lp.G z / vNeg lp z m)) := by
          rw [hcancel, mul_one]
    _ = -lp.F m * Real.exp (-∫ z in m..z₀, lp.G z / vNeg lp z m) *
          (Real.exp (∫ z in m..z₀, lp.G z / vPos lp z m) *
            Real.exp (∫ z in m..z₀, lp.G z / vNeg lp z m) * Real.exp (R_1 op lp m) - 1) := by ring

lemma delta_contDiffAt {b₀ c₀ s c z₀ : ℝ} (op : OuterPassageData b₀ c₀ s c z₀)
    {lp : LienardParams} {a m : ℝ} (ib : InnerBounds lp a z₀)
    (ham : a < m) (hmz : m < z₀) (hdom : OuterDomMem op lp m) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Delta op lp) m := by
  have hpos_cd := thetaPos_contDiffAt ib ham hmz
  have hneg_cd := thetaNeg_contDiffAt ib ham hmz
  have hP_cdAt : ContDiffAt ℝ (⊤ : ℕ∞) op.P_out
      ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ m) :=
    op.hP_cd.contDiffAt ((outerDomOpen op).mem_nhds hdom)
  have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun x => op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ x)) m :=
    hP_cdAt.comp m (contDiffAt_const.prodMk hpos_cd)
  exact hcomp.sub hneg_cd

lemma L_crit_contDiffAt {b₀ c₀ s c z₀ : ℝ} (op : OuterPassageData b₀ c₀ s c z₀)
    {lp : LienardParams} {a m : ℝ} (ib : InnerBounds lp a z₀)
    (ham : a < m) (hmz : m < z₀) (hdom : OuterDomMem op lp m) :
    ContDiffAt ℝ (⊤ : ℕ∞) (L_crit op lp) m := by
  have hev_dom := outerDomMem_eventually op ib ham hmz hdom
  obtain ⟨δ, hδ_pos, hmem_Ioo⟩ := outerDomMem_nhds_Ioo op ib ham hmz hdom
  have hΔ_on : ContDiffOn ℝ (⊤ : ℕ∞) (Delta op lp) (Set.Ioo (m - δ) (m + δ)) := fun x hx =>
    (delta_contDiffAt op ib (hmem_Ioo x hx).1 (hmem_Ioo x hx).2.1
      (hmem_Ioo x hx).2.2).contDiffWithinAt
  have hneg_on : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => thetaNeg lp z₀ x) (Set.Ioo (m - δ) (m + δ)) :=
    fun x hx => (thetaNeg_contDiffAt ib (hmem_Ioo x hx).1 (hmem_Ioo x hx).2.1).contDiffWithinAt
  have hdΔ_at : ContDiffAt ℝ (⊤ : ℕ∞) (deriv (Delta op lp)) m :=
    (hΔ_on.deriv_of_isOpen isOpen_Ioo (by simp)).contDiffAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩)
  have hdneg_at : ContDiffAt ℝ (⊤ : ℕ∞) (deriv (fun x => thetaNeg lp z₀ x)) m :=
    (hneg_on.deriv_of_isOpen isOpen_Ioo (by simp)).contDiffAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩)
  have hdneg_ne : deriv (fun x => thetaNeg lp z₀ x) m ≠ 0 :=
    (deriv_thetaNeg_neg ib ham hmz le_rfl).ne
  have heq_log : L_crit op lp =ᶠ[𝓝 m]
      (Real.log ∘ fun x => 1 + deriv (Delta op lp) x / deriv (fun y => thetaNeg lp z₀ y) x) := by
    filter_upwards [hev_dom] with x hx
    have hcrit := (eq_critical op ib hx.1 hx.2.1 hx.2.2).deriv
    have hne : deriv (fun y => thetaNeg lp z₀ y) x ≠ 0 :=
      (deriv_thetaNeg_neg ib hx.1 hx.2.1 le_rfl).ne
    have hexp : 1 + deriv (Delta op lp) x / deriv (fun y => thetaNeg lp z₀ y) x =
        Real.exp (L_crit op lp x) := by
      rw [hcrit]; field_simp [hne]; ring
    dsimp [Function.comp_def]
    rw [hexp, Real.log_exp]
  have harg_ne : 1 + deriv (Delta op lp) m / deriv (fun y => thetaNeg lp z₀ y) m ≠ 0 := by
    have hcrit := (eq_critical op ib ham hmz hdom).deriv
    rw [hcrit, mul_div_cancel_left₀ _ hdneg_ne]
    linarith [Real.exp_pos (L_crit op lp m)]
  have hrat_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun x => 1 + deriv (Delta op lp) x / deriv (fun y => thetaNeg lp z₀ y) x) m :=
    contDiffAt_const.add (hdΔ_at.div hdneg_at hdneg_ne)
  exact ((Real.contDiffAt_log.2 harg_ne).comp m hrat_cd).congr_of_eventuallyEq heq_log

lemma L_crit_eq_zero_iff_deriv_delta_eq_zero {b₀ c₀ s c z₀ : ℝ}
    (op : OuterPassageData b₀ c₀ s c z₀) {lp : LienardParams} {a m : ℝ}
    (ib : InnerBounds lp a z₀) (ham : a < m) (hmz : m < z₀) (hdom : OuterDomMem op lp m) :
    L_crit op lp m = 0 ↔ deriv (Delta op lp) m = 0 := by
  rw [(eq_critical op ib ham hmz hdom).deriv]
  have hneg := (deriv_thetaNeg_neg ib ham hmz le_rfl).ne
  simp [mul_eq_zero, hneg, sub_eq_zero, Real.exp_eq_one_iff]

lemma exists_L_crit_zero_between {b₀ c₀ s c z₀ : ℝ}
    (op : OuterPassageData b₀ c₀ s c z₀) {lp : LienardParams} {a m₁ m₂ : ℝ}
    (ib : InnerBounds lp a z₀) (ham₁ : a < m₁) (hm₁₂ : m₁ < m₂) (hm₂z : m₂ < z₀)
    (hdom : ∀ x ∈ Set.Icc m₁ m₂, OuterDomMem op lp x)
    (hΔ₁ : Delta op lp m₁ = 0) (hΔ₂ : Delta op lp m₂ = 0) :
    ∃ m_star ∈ Set.Ioo m₁ m₂, L_crit op lp m_star = 0 := by
  have hcont : ContinuousOn (Delta op lp) (Set.Icc m₁ m₂) := fun x hx =>
    (delta_contDiffAt op ib (ham₁.trans_le hx.1) (hx.2.trans_lt hm₂z) (hdom x hx)).continuousAt.continuousWithinAt
  obtain ⟨m_star, hmem, hd⟩ := exists_deriv_eq_zero hm₁₂ hcont (by rw [hΔ₁, hΔ₂])
  refine ⟨m_star, hmem, ?_⟩
  exact (L_crit_eq_zero_iff_deriv_delta_eq_zero op ib (ham₁.trans hmem.1)
    (hmem.2.trans hm₂z) (hdom m_star ⟨hmem.1.le, hmem.2.le⟩)).2 hd

lemma L_crit_double_of_delta_triple {b₀ c₀ s c z₀ : ℝ}
    (op : OuterPassageData b₀ c₀ s c z₀) {lp : LienardParams} {a m : ℝ}
    (ib : InnerBounds lp a z₀) (ham : a < m) (hmz : m < z₀) (hdom : OuterDomMem op lp m)
    (hd1 : deriv (Delta op lp) m = 0) (hd2 : iteratedDeriv 2 (Delta op lp) m = 0) :
    L_crit op lp m = 0 ∧ deriv (L_crit op lp) m = 0 := by
  have hL0 : L_crit op lp m = 0 :=
    (L_crit_eq_zero_iff_deriv_delta_eq_zero op ib ham hmz hdom).2 hd1
  refine ⟨hL0, ?_⟩
  have hev_dom := outerDomMem_eventually op ib ham hmz hdom
  obtain ⟨δ, hδ_pos, hmem_Ioo⟩ := outerDomMem_nhds_Ioo op ib ham hmz hdom
  have hneg_on : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => thetaNeg lp z₀ x) (Set.Ioo (m - δ) (m + δ)) :=
    fun x hx => (thetaNeg_contDiffAt ib (hmem_Ioo x hx).1 (hmem_Ioo x hx).2.1).contDiffWithinAt
  have hdn_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (fun x => thetaNeg lp z₀ x)) (Set.Ioo (m - δ) (m + δ)) :=
    hneg_on.deriv_of_isOpen isOpen_Ioo (by simp)
  have hdn_at := hdn_cd.contDiffAt (isOpen_Ioo.mem_nhds
    (⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩ : m ∈ Set.Ioo (m - δ) (m + δ)))
  have hdneg_der : HasDerivAt (deriv (fun x => thetaNeg lp z₀ x))
      (deriv (deriv (fun x => thetaNeg lp z₀ x)) m) m :=
    (hdn_at.differentiableAt (by simp)).hasDerivAt
  have hL_der : HasDerivAt (L_crit op lp) (deriv (L_crit op lp) m) m :=
    ((L_crit_contDiffAt op ib ham hmz hdom).differentiableAt (by simp)).hasDerivAt
  have hexp_der : HasDerivAt (fun x => Real.exp (L_crit op lp x) - 1)
      (Real.exp (L_crit op lp m) * deriv (L_crit op lp) m) m :=
    (hL_der.exp.sub_const 1).congr_deriv (by ring)
  have hprod_der : HasDerivAt
      (fun x => deriv (fun y => thetaNeg lp z₀ y) x * (Real.exp (L_crit op lp x) - 1))
      (deriv (deriv (fun y => thetaNeg lp z₀ y)) m * (Real.exp (L_crit op lp m) - 1) +
        deriv (fun y => thetaNeg lp z₀ y) m * (Real.exp (L_crit op lp m) * deriv (L_crit op lp) m)) m :=
    hdneg_der.mul hexp_der
  have hev_eq : deriv (Delta op lp) =ᶠ[𝓝 m]
      fun x => deriv (fun y => thetaNeg lp z₀ y) x * (Real.exp (L_crit op lp x) - 1) :=
    hev_dom.mono fun x hx => (eq_critical op ib hx.1 hx.2.1 hx.2.2).deriv
  have hd_eq : HasDerivAt (deriv (Delta op lp))
      (deriv (fun y => thetaNeg lp z₀ y) m * deriv (L_crit op lp) m) m := by
    refine (hprod_der.congr_of_eventuallyEq hev_eq).congr_deriv ?_
    rw [hL0, Real.exp_zero]; ring
  have h2_eq : iteratedDeriv 2 (Delta op lp) m = deriv (deriv (Delta op lp)) m := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
  rw [h2_eq, hd_eq.deriv] at hd2
  exact (mul_eq_zero.1 hd2).resolve_left (deriv_thetaNeg_neg ib ham hmz le_rfl).ne

/-! ### Part 2D-B: Gluing `SingleOval` to `Delta` and `L_crit` (`singleOval_delta_bridge`) -/

private lemma lienardRHS_lp_eq (lp : LienardParams) (σ_s : ℝ) (w : ℝ × ℝ) :
    lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), w) =
      (w.2, lp.F w.1 + σ_s * lp.G w.1 * w.2) := by
  have hF : F_fam (lpToFParam lp) w.1 = lp.F w.1 :=
    (lpToFParam_eq lp (lp.A, lp.B, lp.C) 1 (one_mul _).symm (one_mul _).symm (one_mul _).symm w.1).2.1
  have hG : G_fam lp.k (lp.A, lp.B, lp.C) σ_s w.1 = σ_s * lp.G w.1 := by
    simp [G_fam, LienardParams.G]
  dsimp [lienardRHS]
  rw [show lpToFParam lp 0 = lp.k from rfl, hF, hG]

private lemma hasDerivAt_glue_three {f₁ f₂ f₃ f : ℝ → ℝ × ℝ} {rhs : ℝ × ℝ → ℝ × ℝ}
    {t₀ t₁ t₂ t₃ : ℝ} (h01 : t₀ < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (h_eq1 : f = Set.piecewise (Set.Iic t₁) f₁ (Set.piecewise (Set.Iic t₂) f₂ f₃))
    (hf1 : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt f₁ (rhs (f₁ t)) t)
    (hf2 : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt f₂ (rhs (f₂ t)) t)
    (hf3 : ∀ t ∈ Set.Icc t₂ t₃, HasDerivAt f₃ (rhs (f₃ t)) t)
    (hjoin1 : f₁ t₁ = f₂ t₁) (hjoin2 : f₂ t₂ = f₃ t₂) :
    ∀ r ∈ Set.Icc t₀ t₃, HasDerivAt f (rhs (f r)) r := by
  intro r hr
  rcases lt_trichotomy r t₁ with hrt1 | hrt1 | hrt1
  · have hcon : f =ᶠ[𝓝 r] f₁ :=
      Filter.eventually_of_mem (Iio_mem_nhds hrt1) fun t ht => by
        simp [h_eq1, (Set.mem_Iio.1 ht).le]
    have hfval : f r = f₁ r := by simp [h_eq1, hrt1.le]
    rw [hfval]
    exact (hf1 r ⟨hr.1, hrt1.le⟩).congr_of_eventuallyEq hcon
  · subst hrt1
    have hleft : HasDerivWithinAt f (rhs (f₁ r)) (Set.Iic r) r := by
      have hcon : Set.EqOn f f₁ (Set.Iic r) := fun t ht => by simp [h_eq1, ht]
      exact (hf1 r ⟨hr.1, le_rfl⟩).hasDerivWithinAt.congr hcon (hcon (Set.mem_Iic.2 le_rfl))
    have hright : HasDerivWithinAt f (rhs (f₁ r)) (Set.Ici r) r := by
      have hev : f =ᶠ[𝓝[Set.Ici r] r] f₂ := by
        refine eventually_nhdsWithin_iff.2
          (Filter.eventually_of_mem (Iio_mem_nhds h12) fun t ht hti => ?_)
        have ht_lt : t < t₂ := Set.mem_Iio.1 ht
        rcases eq_or_lt_of_le (show r ≤ t from hti) with h_eq | hgt
        · rw [← h_eq]; simp [h_eq1, hjoin1]
        · simp [h_eq1, not_le.2 hgt, ht_lt.le]
      have h2 := (hf2 r ⟨le_rfl, h12.le⟩).hasDerivWithinAt.congr_of_eventuallyEq hev
        (by simp [h_eq1, hjoin1])
      rwa [← hjoin1] at h2
    have hfval : f r = f₁ r := by simp [h_eq1]
    rw [hfval]
    exact hasDerivWithinAt_univ.1 (by simpa [Set.Iic_union_Ici] using hleft.union hright)
  · rcases lt_trichotomy r t₂ with hrt2 | hrt2 | hrt2
    · have hcon : f =ᶠ[𝓝 r] f₂ :=
        Filter.eventually_of_mem (Ioo_mem_nhds hrt1 hrt2) fun t ht => by
          have ht' := Set.mem_Ioo.1 ht
          simp [h_eq1, not_le.2 ht'.1, ht'.2.le]
      have hfval : f r = f₂ r := by simp [h_eq1, not_le.2 hrt1, hrt2.le]
      rw [hfval]
      exact (hf2 r ⟨hrt1.le, hrt2.le⟩).congr_of_eventuallyEq hcon
    · subst hrt2
      have hleft : HasDerivWithinAt f (rhs (f₂ r)) (Set.Iic r) r := by
        have hev : f =ᶠ[𝓝[Set.Iic r] r] f₂ := by
          refine eventually_nhdsWithin_iff.2
            (Filter.eventually_of_mem (Ioi_mem_nhds h12) fun t ht hti => ?_)
          have ht_gt : t₁ < t := Set.mem_Ioi.1 ht
          simp [h_eq1, not_le.2 ht_gt, show t ≤ r from hti]
        exact (hf2 r ⟨h12.le, le_rfl⟩).hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [h_eq1, not_le.2 h12])
      have hright : HasDerivWithinAt f (rhs (f₂ r)) (Set.Ici r) r := by
        have hcon : Set.EqOn f f₃ (Set.Ici r) := fun t ht => by
          rcases eq_or_lt_of_le (show r ≤ t from ht) with h_eq | hgt
          · rw [← h_eq]; simp [h_eq1, not_le.2 h12, hjoin2]
          · simp [h_eq1, not_le.2 (h12.trans hgt), not_le.2 hgt]
        have h3 := (hf3 r ⟨le_rfl, h23.le⟩).hasDerivWithinAt.congr hcon (by simp [h_eq1, not_le.2 h12, hjoin2])
        rwa [← hjoin2] at h3
      have hfval : f r = f₂ r := by simp [h_eq1, not_le.2 h12]
      rw [hfval]
      exact hasDerivWithinAt_univ.1 (by simpa [Set.Iic_union_Ici] using hleft.union hright)
    · have hcon : f =ᶠ[𝓝 r] f₃ :=
        Filter.eventually_of_mem (Ioi_mem_nhds hrt2) fun t ht => by
          have ht_gt : t₂ < t := Set.mem_Ioi.1 ht
          simp [h_eq1, not_le.2 (h12.trans ht_gt), not_le.2 ht_gt]
      have hfval : f r = f₃ r := by simp [h_eq1, not_le.2 (h12.trans hrt2), not_le.2 hrt2]
      rw [hfval]
      exact (hf3 r ⟨hrt2.le, hr.2⟩).congr_of_eventuallyEq hcon

private lemma singleOval_times_z₀ {lp : LienardParams} {wr : WellRootData lp}
    {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ) {z₀ : ℝ}
    (hmz₀ : so.m < z₀) (hz₀n : z₀ < so.n) :
    (∃ t_pos ∈ Set.Ioo 0 so.t_max, (so.w t_pos).1 = z₀ ∧
      so.w t_pos = (z₀, so.v_pos z₀)) ∧
    (∃ t_neg ∈ Set.Ioo so.t_max so.T_L, (so.w t_neg).1 = z₀ ∧
      so.w t_neg = (z₀, -so.v_neg z₀)) := by
  have hw_cont : Continuous fun τ => (so.w τ).1 :=
    continuous_fst.comp (continuous_iff_continuousAt.2 fun τ => (so.hw_ode τ).continuousAt)
  have h1 : ∃ t_pos ∈ Set.Ioo 0 so.t_max, (so.w t_pos).1 = z₀ := by
    have hm_le : (so.w 0).1 ≤ z₀ := by rw [so.hw0]; exact hmz₀.le
    have hn_ge : z₀ ≤ (so.w so.t_max).1 := by rw [so.hwtmax]; exact hz₀n.le
    have hz_mem : z₀ ∈ Set.Ioo (so.w 0).1 (so.w so.t_max).1 := by
      rw [so.hw0, so.hwtmax]; exact ⟨hmz₀, hz₀n⟩
    exact intermediate_value_Ioo so.ht_max_Ioo.1.le hw_cont.continuousOn hz_mem
  have h2 : ∃ t_neg ∈ Set.Ioo so.t_max so.T_L, (so.w t_neg).1 = z₀ := by
    have hTL : so.w so.T_L = (so.m, 0) := by
      rw [← zero_add so.T_L, so.hw_per 0, so.hw0]
    have hz_mem : z₀ ∈ Set.Ioo (so.w so.T_L).1 (so.w so.t_max).1 := by
      rw [hTL, so.hwtmax]; exact ⟨hmz₀, hz₀n⟩
    exact intermediate_value_Ioo' so.ht_max_Ioo.2.le hw_cont.continuousOn hz_mem
  rcases h1 with ⟨t_pos, htp_Ioo, htp_eq⟩
  rcases h2 with ⟨t_neg, htn_Ioo, htn_eq⟩
  refine ⟨⟨t_pos, htp_Ioo, htp_eq, ?_⟩, ⟨t_neg, htn_Ioo, htn_eq, ?_⟩⟩
  · have := so.hw_graph_top t_pos ⟨htp_Ioo.1.le, htp_Ioo.2.le⟩
    rwa [htp_eq] at this
  · have := so.hw_graph_bot t_neg ⟨htn_Ioo.1.le, htn_Ioo.2.le⟩
    rwa [htn_eq] at this

private lemma singleOval_inner_match {b₀ c₀ s c z₀ : ℝ}
    (op : OuterPassageData b₀ c₀ s c z₀) {lp : LienardParams} {wr : WellRootData lp}
    {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ)
    (hmz₀ : so.m < z₀) (hz₀n : z₀ < so.n) (hdom : OuterDomMem op lp so.m) :
    thetaPos lp z₀ so.m = so.v_pos z₀ ^ 2 / 2 ∧
    thetaNeg lp z₀ so.m = so.v_neg z₀ ^ 2 / 2 ∧
    Delta op lp so.m = 0 ∧
    so.T_L = innerTime lp 1 z₀ so.m +
      op.T_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ so.m) +
      innerTime lp (-1) z₀ so.m := by
  obtain ⟨⟨t_pos, htp_Ioo, htp_eq, htp_w⟩, ⟨t_neg, htn_Ioo, htn_eq, htn_w⟩⟩ :=
    singleOval_times_z₀ so hmz₀ hz₀n
  have harc_pos : IsInnerArc lp 1 so.m z₀ t_pos 1 so.w := by
    refine ⟨htp_Ioo.1, one_pos, so.hw0, htp_eq, fun t _ => ⟨so.hw_pos t, ?_⟩, fun t ht => ?_⟩
    · rw [lienardRHS_lp_eq, one_mul]; exact so.hw_ode t
    · refine ⟨so.hv_pos_top t ⟨ht.1, ht.2.trans_lt htp_Ioo.2⟩, ?_, ?_⟩
      · simpa [so.hw0] using so.hz_mono ⟨le_rfl, so.ht_max_Ioo.1.le⟩
          ⟨ht.1.le, ht.2.trans htp_Ioo.2.le⟩ ht.1
      · simpa [htp_eq] using so.hz_mono.monotoneOn ⟨ht.1.le, ht.2.trans htp_Ioo.2.le⟩
          ⟨htp_Ioo.1.le, htp_Ioo.2.le⟩ ht.2
  let w_rev : ℝ → ℝ × ℝ := fun t => ((so.w (so.T_L - t)).1, -(so.w (so.T_L - t)).2)
  have hw_rev_ode : ∀ t : ℝ, HasDerivAt w_rev
      (lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), -1), w_rev t)) t := by
    intro t
    have hlin : HasDerivAt (fun r : ℝ => so.T_L - r) (-1) t := by
      simpa using (hasDerivAt_const t so.T_L).fun_sub (hasDerivAt_id t)
    have hcomp := (so.hw_ode (so.T_L - t)).scomp t hlin
    have h1 : HasDerivAt (fun r => (so.w (so.T_L - r)).1) (-(so.w (so.T_L - t)).2) t := by
      have hf := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := so.w (so.T_L - t))).comp_hasDerivAt t hcomp
      change HasDerivAt (fun r => (so.w (so.T_L - r)).1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ) (-1 • (so.w (so.T_L - t)).2,
          -1 • (lp.F (so.w (so.T_L - t)).1 + lp.G (so.w (so.T_L - t)).1 * (so.w (so.T_L - t)).2))) t at hf
      exact hf.congr_deriv (by simp)
    have h2 : HasDerivAt (fun r => -(so.w (so.T_L - r)).2)
        (lp.F (so.w (so.T_L - t)).1 + lp.G (so.w (so.T_L - t)).1 * (so.w (so.T_L - t)).2) t := by
      have hd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := so.w (so.T_L - t))).comp_hasDerivAt t hcomp
      have hd' := hd.fun_neg
      refine hd'.congr_deriv ?_
      simp [smul_eq_mul]
    refine (h1.prodMk h2).congr_deriv ?_
    rw [lienardRHS_lp_eq]; simp [w_rev]
  have harc_neg : IsInnerArc lp (-1) so.m z₀ (so.T_L - t_neg) 1 w_rev := by
    refine ⟨sub_pos.2 htn_Ioo.2, one_pos, ?_, by simp [w_rev, htn_eq],
      fun t _ => ⟨so.hw_pos (so.T_L - t), hw_rev_ode t⟩, fun t ht => ?_⟩
    · dsimp [w_rev]; rw [sub_zero, ← zero_add so.T_L, so.hw_per 0, so.hw0]; simp
    · have ht_Ioo : so.T_L - t ∈ Set.Ioo so.t_max so.T_L :=
        ⟨by linarith [ht.2, htn_Ioo.1], by linarith [ht.1]⟩
      refine ⟨neg_pos.2 (so.hv_neg_bot _ ht_Ioo), ?_, ?_⟩
      · have hTL : (so.w so.T_L).1 = so.m := by
          rw [← zero_add so.T_L, so.hw_per 0, so.hw0]
        simpa [w_rev, hTL] using so.hz_anti ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
          ⟨so.ht_max_Ioo.2.le, le_rfl⟩ ht_Ioo.2
      · have h_eq : (w_rev t).1 = (so.w (so.T_L - t)).1 := rfl
        rw [h_eq, ← htn_eq]
        exact so.hz_anti.antitoneOn ⟨htn_Ioo.1.le, htn_Ioo.2.le⟩
          ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩ (by linarith [ht.2])
  have htpos_eq : innerTime lp 1 z₀ so.m = t_pos := innerTime_eq_of_isInnerArc harc_pos
  have htneg_eq : innerTime lp (-1) z₀ so.m = so.T_L - t_neg := innerTime_eq_of_isInnerArc harc_neg
  have hθp_eq : thetaPos lp z₀ so.m = so.v_pos z₀ ^ 2 / 2 := by
    rw [thetaPos, thetaBranch_eq_of_isInnerArc harc_pos, htp_w]
  have hθn_eq : thetaNeg lp z₀ so.m = so.v_neg z₀ ^ 2 / 2 := by
    rw [thetaNeg, thetaBranch_eq_of_isInnerArc harc_neg]; simp [w_rev, htn_w]
  let p_m := ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ so.m)
  obtain ⟨γ_out, δ_out, hδout_pos, hp_pos, hγout_0, hγout_T, hγout_ode, hγout_zgt⟩ := op.h_arc p_m hdom
  have hT_out_pos : 0 < op.T_out p_m := op.hT_pos p_m hdom
  let w_mid : ℝ → ℝ × ℝ := fun t => so.w (t_pos + t)
  have hvpos_z₀ : 0 < so.v_pos z₀ := (so.hv_Ioo_pos z₀ ⟨hmz₀, hz₀n⟩).1
  have hvneg_z₀ : 0 < so.v_neg z₀ := (so.hv_Ioo_pos z₀ ⟨hmz₀, hz₀n⟩).2
  have hwmid_0 : w_mid 0 = γ_out 0 := by
    dsimp [w_mid]; rw [add_zero, htp_w, hγout_0]
    dsimp [p_m]; rw [hθp_eq, show (2 : ℝ) * (so.v_pos z₀ ^ 2 / 2) = so.v_pos z₀ ^ 2 by ring,
      Real.sqrt_sq hvpos_z₀.le]
  let T_m : ℝ := t_neg - t_pos
  have hTm_pos : 0 < T_m := sub_pos.2 (htp_Ioo.2.trans htn_Ioo.1)
  let T_min : ℝ := min T_m (op.T_out p_m)
  have hTmin_pos : 0 < T_min := lt_min hTm_pos hT_out_pos
  let f_rhs : ℝ × ℝ → ℝ × ℝ := fun q => lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), (1 : ℝ)), q)
  have hf_cd : ContDiffOn ℝ 1 f_rhs {q : ℝ × ℝ | 0 < q.1} :=
    (lienardRHS_contDiffOn.of_le (by simp)).comp
      ((contDiffOn_const.prodMk contDiffOn_id : ContDiffOn ℝ 1
        (fun q : ℝ × ℝ => ((lpToFParam lp, (lp.A, lp.B, lp.C), (1 : ℝ)), q)) {q | 0 < q.1}))
      fun _ h => h
  have hagree : ∀ t ∈ Set.Icc 0 T_min, γ_out t = w_mid t :=
    contDiff_ode_unique_Icc (isOpen_lt continuous_const continuous_fst) hf_cd hTmin_pos.le
      (fun t ht => (hγout_ode t ⟨by linarith [ht.1, hδout_pos],
        by linarith [ht.2, min_le_right T_m (op.T_out p_m), hδout_pos]⟩).1)
      (fun t _ => so.hw_pos (t_pos + t))
      (fun t ht => (hγout_ode t ⟨by linarith [ht.1, hδout_pos],
        by linarith [ht.2, min_le_right T_m (op.T_out p_m), hδout_pos]⟩).2.hasDerivWithinAt)
      (fun t _ => by
        have hlin : HasDerivAt (fun r : ℝ => t_pos + r) 1 t := by
          simpa using (hasDerivAt_const t t_pos).fun_add (hasDerivAt_id t)
        have hd := (so.hw_ode (t_pos + t)).scomp t hlin
        dsimp [f_rhs, w_mid]; rw [lienardRHS_lp_eq, one_mul]
        exact (hd.congr_deriv (by simp)).hasDerivWithinAt)
      hwmid_0.symm
  have hw_gt_z₀ : ∀ τ ∈ Set.Ioo t_pos t_neg, z₀ < (so.w τ).1 := fun τ hτ => by
    rcases le_total τ so.t_max with hle | hge
    · simpa [htp_eq] using so.hz_mono ⟨htp_Ioo.1.le, htp_Ioo.2.le⟩ ⟨htp_Ioo.1.le.trans hτ.1.le, hle⟩ hτ.1
    · simpa [htn_eq] using so.hz_anti ⟨hge, hτ.2.le.trans htn_Ioo.2.le⟩ ⟨htn_Ioo.1.le, htn_Ioo.2.le⟩ hτ.2
  have hTeq : op.T_out p_m = T_m := by
    rcases lt_trichotomy (op.T_out p_m) T_m with hlt | heq | hgt
    · have heq' := hagree (op.T_out p_m) ⟨hT_out_pos.le, le_min hlt.le le_rfl⟩
      have h1 : (γ_out (op.T_out p_m)).1 = z₀ := congrArg Prod.fst hγout_T
      have h2 := hw_gt_z₀ (t_pos + op.T_out p_m) ⟨by linarith [hT_out_pos], by dsimp [T_m] at hlt; linarith⟩
      dsimp [w_mid] at heq'; rw [← heq'] at h2; linarith
    · exact heq
    · have heq' := hagree T_m ⟨hTm_pos.le, le_min le_rfl hgt.le⟩
      have h1 : (w_mid T_m).1 = z₀ := by dsimp [w_mid, T_m]; rw [add_sub_cancel]; exact htn_eq
      have h2 := hγout_zgt T_m ⟨hTm_pos, hgt⟩
      rw [heq'] at h2; linarith
  have hP_val : op.P_out p_m = so.v_neg z₀ ^ 2 / 2 := by
    have heq' := hagree T_m ⟨hTm_pos.le, by dsimp [T_min]; rw [hTeq]; exact (min_self T_m).ge⟩
    have hv_eq : (γ_out (op.T_out p_m)).2 = (w_mid T_m).2 := by
      rw [hTeq]; exact congrArg Prod.snd heq'
    rw [hγout_T] at hv_eq
    dsimp [w_mid, T_m] at hv_eq
    rw [add_sub_cancel, htn_w] at hv_eq
    have hsq : Real.sqrt (2 * op.P_out p_m) = so.v_neg z₀ := by
      simpa using congrArg Neg.neg hv_eq
    have := congrArg (· ^ 2) hsq
    rw [Real.sq_sqrt (by linarith [op.hP_pos p_m hdom])] at this
    linarith
  refine ⟨hθp_eq, hθn_eq, ?_, ?_⟩
  · dsimp [Delta]; rw [hP_val, hθn_eq, sub_self]
  · rw [htpos_eq, htneg_eq, hTeq]; dsimp [T_m]; ring

private lemma singleOval_glued_arc {b₀ c₀ s c z₀ : ℝ}
    (op : OuterPassageData b₀ c₀ s c z₀) {lp : LienardParams} {a u : ℝ}
    (ib : InnerBounds lp a z₀) (m_ret : ℝ → ℝ)
    (hdom_u : ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2) ∈
      (op.U_fp ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) op.r_g) ×ˢ Metric.ball op.θ_lim op.r_θ)
    (hθn_ret : thetaNeg lp z₀ (m_ret (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2))) =
      op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2))
    (hmx : a < m_ret (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2)) ∧
      m_ret (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2)) < z₀)
    (hu_pos : 0 < u) :
    let m_u := m_ret (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2))
    let p_u := ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2)
    let T_val := op.T_out p_u + innerTime lp (-1) z₀ m_u + innerTime lp 1 z₀ m_u
    let P_val := vPos lp z₀ m_u
    ∃ w_sol : ℝ → ℝ × ℝ,
      (∀ r ∈ Set.Icc 0 T_val,
        HasDerivAt w_sol ((w_sol r).2, lp.F (w_sol r).1 + lp.G (w_sol r).1 * (w_sol r).2) r ∧
        0 < (w_sol r).1) ∧
      w_sol 0 = (z₀, u) ∧ w_sol T_val = (z₀, P_val) ∧ 0 < T_val := by
  let p_u := ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2)
  let m_u := m_ret (op.P_out p_u)
  obtain ⟨γ_out, δ_out, hδout_pos, _, hγout_0, hγout_T, hγout_ode, _⟩ := op.h_arc p_u hdom_u
  obtain ⟨T_neg, δ_neg, γ_neg, harc_neg⟩ :=
    exists_innerArc_of_bounds lp ib (Or.inr rfl) hmx.1 hmx.2 le_rfl
  obtain ⟨T_pos, δ_pos, γ_pos, harc_pos⟩ :=
    exists_innerArc_of_bounds lp ib (Or.inl rfl) hmx.1 hmx.2 le_rfl
  have hTn_eq : innerTime lp (-1) z₀ m_u = T_neg := innerTime_eq_of_isInnerArc harc_neg
  have hTp_eq : innerTime lp 1 z₀ m_u = T_pos := innerTime_eq_of_isInnerArc harc_pos
  have hTout_pos : 0 < op.T_out p_u := op.hT_pos p_u hdom_u
  let t₁ : ℝ := op.T_out p_u
  let t₂ : ℝ := op.T_out p_u + T_neg
  let t₃ : ℝ := op.T_out p_u + innerTime lp (-1) z₀ m_u + innerTime lp 1 z₀ m_u
  have ht₃_eq : t₃ = t₂ + T_pos := by dsimp [t₃, t₂, p_u, m_u]; rw [hTn_eq, hTp_eq]
  let f₂ : ℝ → ℝ × ℝ := fun r =>
    ((γ_neg (T_neg - (r - t₁))).1, -(γ_neg (T_neg - (r - t₁))).2)
  let f₃ : ℝ → ℝ × ℝ := fun r => γ_pos (r - t₂)
  let w_sol : ℝ → ℝ × ℝ := Set.piecewise (Set.Iic t₁) γ_out (Set.piecewise (Set.Iic t₂) f₂ f₃)
  have hf₂_ode : ∀ r ∈ Set.Icc t₁ t₂, HasDerivAt f₂
      (lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), (1 : ℝ)), f₂ r)) r := by
    intro r hr
    have hsub : T_neg - (r - t₁) ∈ Set.Ioo (-δ_neg) (T_neg + δ_neg) :=
      ⟨by dsimp [t₂] at hr; linarith [hr.2, harc_neg.2.1],
       by linarith [hr.1, harc_neg.2.1]⟩
    have hlin : HasDerivAt (fun x : ℝ => T_neg - (x - t₁)) (-1) r := by
      simpa using (hasDerivAt_const r T_neg).fun_sub ((hasDerivAt_id r).sub_const t₁)
    have hcomp : HasDerivAt (fun x : ℝ => γ_neg (T_neg - (x - t₁)))
        ((-1 : ℝ) • lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), (-1 : ℝ)), γ_neg (T_neg - (r - t₁)))) r :=
      (harc_neg.2.2.2.2.1 _ hsub).2.scomp r hlin
    have hd1 : HasDerivAt (fun x => (γ_neg (T_neg - (x - t₁))).1) (-(γ_neg (T_neg - (r - t₁))).2) r := by
      have h' := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ_neg (T_neg - (r - t₁)))).comp_hasDerivAt r hcomp
      change HasDerivAt (fun x => (γ_neg (T_neg - (x - t₁))).1)
        (((-1 : ℝ) • lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), -1), γ_neg (T_neg - (r - t₁)))).1) r at h'
      rw [Prod.smul_fst, lienardRHS_lp_eq] at h'; simpa using h'
    have hd2 : HasDerivAt (fun x => -(γ_neg (T_neg - (x - t₁))).2)
        (lp.F (γ_neg (T_neg - (r - t₁))).1 +
          lp.G (γ_neg (T_neg - (r - t₁))).1 * (-(γ_neg (T_neg - (r - t₁))).2)) r := by
      have hd' := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (p := γ_neg (T_neg - (r - t₁)))).comp_hasDerivAt r hcomp).fun_neg
      refine hd'.congr_deriv ?_
      simp only [map_smul, ContinuousLinearMap.coe_snd', smul_eq_mul, lienardRHS_lp_eq]
      ring
    refine (hd1.prodMk hd2).congr_deriv ?_
    rw [lienardRHS_lp_eq, one_mul]
  have hf₃_ode : ∀ r ∈ Set.Icc t₂ t₃, HasDerivAt f₃
      (lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), (1 : ℝ)), f₃ r)) r := by
    intro r hr
    have hsub : r - t₂ ∈ Set.Ioo (-δ_pos) (T_pos + δ_pos) :=
      ⟨by linarith [hr.1, harc_pos.2.1],
       by have hr2 : r ≤ t₂ + T_pos := by simpa [t₃, ht₃_eq] using hr.2
          linarith [hr2, harc_pos.2.1]⟩
    have hlin : HasDerivAt (fun x : ℝ => x - t₂) 1 r := by simpa using (hasDerivAt_id r).sub_const t₂
    have hd : HasDerivAt (fun x : ℝ => γ_pos (x - t₂))
        ((1 : ℝ) • lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), (1 : ℝ)), γ_pos (r - t₂))) r :=
      (harc_pos.2.2.2.2.1 _ hsub).2.scomp r hlin
    simpa [f₃] using hd
  have hjoin1 : γ_out t₁ = f₂ t₁ := by
    have hv_pos_neg : (γ_neg T_neg).2 = Real.sqrt (2 * op.P_out p_u) := by
      have hvn_eq : (γ_neg T_neg).2 = vNeg lp z₀ m_u :=
        (vBranch_eq_of_isInnerArc harc_neg).symm
      have hvn_p : 0 < vNeg lp z₀ m_u := vBranch_pos ib (Or.inr rfl) hmx.1 hmx.2 le_rfl
      have hsq : vNeg lp z₀ m_u ^ 2 = 2 * op.P_out p_u := by
        have := hθn_ret; dsimp [vNeg, thetaNeg, thetaBranch] at this ⊢; linarith
      rw [hvn_eq, ← hsq, Real.sqrt_sq hvn_p.le]
    dsimp [f₂]; rw [sub_self, sub_zero, harc_neg.2.2.2.1, hv_pos_neg, hγout_T]
  have hjoin2 : f₂ t₂ = f₃ t₂ := by
    dsimp [f₂, f₃, t₂]; rw [add_sub_cancel_left, sub_self, sub_self, harc_neg.2.2.1, harc_pos.2.2.1]; simp
  have h_ode := hasDerivAt_glue_three
    (rhs := fun q => lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), (1 : ℝ)), q))
    hTout_pos (by dsimp [t₂]; linarith [harc_neg.1])
    (show t₂ < t₃ by rw [ht₃_eq]; linarith [harc_pos.1]) rfl
    (fun r hr => (hγout_ode r ⟨by linarith [hr.1, hδout_pos], by linarith [hr.2, hδout_pos]⟩).2)
    hf₂_ode hf₃_ode hjoin1 hjoin2
  refine ⟨w_sol, fun r hr => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h' := h_ode r hr
    rwa [lienardRHS_lp_eq, one_mul] at h'
  · dsimp [w_sol, Set.piecewise]
    split_ifs with h_le1 h_le2
    · rw [Set.mem_Iic] at h_le1
      exact (hγout_ode r ⟨by linarith [hr.1, hδout_pos], by linarith [h_le1, hδout_pos]⟩).1
    · rw [Set.mem_Iic] at h_le1 h_le2
      have hsub : T_neg - (r - t₁) ∈ Set.Ioo (-δ_neg) (T_neg + δ_neg) :=
        ⟨by dsimp [t₂] at h_le2; linarith [h_le2, harc_neg.2.1],
         by linarith [h_le1, harc_neg.2.1]⟩
      exact (harc_neg.2.2.2.2.1 _ hsub).1
    · rw [Set.mem_Iic] at h_le2
      have hsub : r - t₂ ∈ Set.Ioo (-δ_pos) (T_pos + δ_pos) :=
        ⟨by linarith [h_le2, harc_pos.2.1],
         by have hr2 : r ≤ t₂ + T_pos := by
              dsimp [t₂]; rw [← hTn_eq, ← hTp_eq]; linarith [hr.2]
            linarith [hr2, harc_pos.2.1]⟩
      exact (harc_pos.2.2.2.2.1 _ hsub).1
  · dsimp [w_sol]; rw [Set.piecewise_eq_of_mem _ _ _ hTout_pos.le, hγout_0,
      show (2 : ℝ) * (u ^ 2 / 2) = u ^ 2 by ring, Real.sqrt_sq hu_pos.le]
  · have hnot1 : ¬ t₃ ≤ t₁ := by rw [ht₃_eq]; dsimp [t₂]; linarith [harc_neg.1, harc_pos.1]
    have hnot2 : ¬ t₃ ≤ t₂ := by rw [ht₃_eq]; linarith [harc_pos.1]
    dsimp [w_sol]; rw [Set.piecewise_eq_of_notMem _ _ _ hnot1,
      Set.piecewise_eq_of_notMem _ _ _ hnot2]
    change γ_pos (t₃ - t₂) = (z₀, vPos lp z₀ m_u)
    rw [ht₃_eq, add_sub_cancel_left]
    exact Prod.ext harc_pos.2.2.2.1 (vBranch_eq_of_isInnerArc harc_pos).symm
  · rw [hTn_eq, hTp_eq]; linarith [hTout_pos, harc_neg.1, harc_pos.1]

private lemma hasDerivAt_add_comp_zero {g f : ℝ → ℝ} {m₀ g' f' : ℝ}
    (hf0 : f 0 = 0) (hg : HasDerivAt g g' m₀) (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun s => g (m₀ + f s)) (g' * f') 0 := by
  have h1 : HasDerivAt g g' (m₀ + f 0) := by rw [hf0, add_zero]; exact hg
  have h2 : HasDerivAt (fun s => m₀ + f s) f' 0 :=
    ((hasDerivAt_const 0 m₀).fun_add hf).congr_deriv (zero_add _)
  exact h1.comp 0 h2

private lemma hasDerivAt_comp_zero {g f : ℝ → ℝ} {g' f' : ℝ}
    (hf0 : f 0 = 0) (hg : HasDerivAt g g' 0) (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun s => g (f s)) (g' * f') 0 := by
  have h1 : HasDerivAt g g' (f 0) := by rw [hf0]; exact hg
  exact h1.comp 0 hf

theorem singleOval_delta_bridge {b₀ c₀ s c z₀ : ℝ}
    (op : OuterPassageData b₀ c₀ s c z₀) {lp : LienardParams} {wr : WellRootData lp}
    {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ) {a : ℝ} (ib : InnerBounds lp a z₀)
    (ham : a < so.m) (hmz₀ : so.m < z₀) (hz₀n : z₀ < so.n) (hdom : OuterDomMem op lp so.m) :
    Delta op lp so.m = 0 ∧
    floquetMultiplier (normalField lp.toNormalParams) Γ = Real.exp (L_crit op lp so.m) ∧
    (2 ≤ limitCycleMultiplicity (normalField lp.toNormalParams) Γ → L_crit op lp so.m = 0) ∧
    (3 ≤ limitCycleMultiplicity (normalField lp.toNormalParams) Γ →
      L_crit op lp so.m = 0 ∧ deriv (L_crit op lp) so.m = 0) := by
  obtain ⟨hθp_eq, hθn_eq, hΔ0, hT_sum⟩ := singleOval_inner_match op so hmz₀ hz₀n hdom
  have hz₀_Ioo : z₀ ∈ Set.Ioo so.m so.n := ⟨hmz₀, hz₀n⟩
  have hvp_pos : 0 < so.v_pos z₀ := (so.hv_Ioo_pos z₀ hz₀_Ioo).1
  have hvn_pos : 0 < so.v_neg z₀ := (so.hv_Ioo_pos z₀ hz₀_Ioo).2
  set u₀ : ℝ := so.v_pos z₀
  set m₀ : ℝ := so.m
  set θn₀ : ℝ := thetaNeg lp z₀ m₀
  obtain ⟨r_m, hr_m_pos, hm_prop⟩ := outerDomMem_nhds_Ioo op ib ham hmz₀ hdom
  let add_m₀ : ℝ → ℝ := fun x => m₀ + x
  have hadd_cd : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞) add_m₀ x := fun _ =>
    (contDiffAt_const (c := m₀)).add contDiffAt_id
  have hadd_hd0 : HasDerivAt add_m₀ 1 0 := by
    simpa using (hasDerivAt_const 0 m₀).fun_add (hasDerivAt_id 0)
  let phi_neg : ℝ → ℝ := fun x => thetaNeg lp z₀ (m₀ + x) - θn₀
  have hphi_neg_cd : ContDiffOn ℝ (⊤ : ℕ∞) phi_neg (Set.Ioo (-r_m) r_m) := by
    rw [isOpen_Ioo.contDiffOn_iff]
    intro x hx
    have hmx := hm_prop (m₀ + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => thetaNeg lp z₀ (m₀ + y)) x :=
      (thetaNeg_contDiffAt ib hmx.1 hmx.2.1).comp x (hadd_cd x)
    exact hc.sub (contDiffAt_const (c := θn₀))
  have hphi_neg0 : phi_neg 0 = 0 := by simp [phi_neg, θn₀]
  have hphi_neg_d : deriv phi_neg 0 ≠ 0 := by
    have hcd0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => thetaNeg lp z₀ x) (add_m₀ 0) := by
      simpa [add_m₀] using thetaNeg_contDiffAt ib ham hmz₀
    have hcomp0 : HasDerivAt (fun x : ℝ => thetaNeg lp z₀ (m₀ + x))
        (deriv (fun x => thetaNeg lp z₀ x) m₀) 0 := by
      have hd := (hcd0.differentiableAt (by simp)).hasDerivAt.comp 0 hadd_hd0
      have h0eq : add_m₀ 0 = m₀ := add_zero m₀
      rw [h0eq] at hd
      change HasDerivAt (fun x => thetaNeg lp z₀ (m₀ + x))
        (deriv (fun x => thetaNeg lp z₀ x) m₀ * 1) 0 at hd
      exact hd.congr_deriv (mul_one _)
    have h1 := hcomp0.sub_const θn₀
    have h2 : deriv phi_neg 0 = deriv (fun x => thetaNeg lp z₀ x) m₀ := h1.deriv
    rw [h2]
    exact (deriv_thetaNeg_neg ib ham hmz₀ le_rfl).ne
  obtain ⟨δ_θ, m_inv0, hδθ_pos, hm_inv_cd, hm_inv0, hm_inv_d, hm_inv_eq⟩ :=
    exists_local_inverse_1d hr_m_pos hphi_neg_cd hphi_neg0 hphi_neg_d
  let m_ret : ℝ → ℝ := fun θ => m₀ + m_inv0 (θ - θn₀)
  have hm_ret_cd : ∀ θ, |θ - θn₀| < δ_θ → ContDiffAt ℝ (⊤ : ℕ∞) m_ret θ := fun θ hθ => by
    let subθ : ℝ → ℝ := fun t => t - θn₀
    have hsub_t : ContDiffAt ℝ (⊤ : ℕ∞) subθ θ := contDiffAt_id.sub (contDiffAt_const (c := θn₀))
    exact (contDiffAt_const (c := m₀)).add
      ((hm_inv_cd.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.1 hθ))).comp θ hsub_t)
  have hm_ret_eq : ∀ᶠ θ in 𝓝 θn₀, thetaNeg lp z₀ (m_ret θ) = θ := by
    have hsub : ContinuousAt (fun θ : ℝ => θ - θn₀) θn₀ :=
      continuousAt_id.sub continuousAt_const
    have hev0 : ∀ᶠ u in 𝓝 (0 : ℝ), phi_neg (m_inv0 u) = u := hm_inv_eq.mono fun _ h => h
    have hev := hsub.eventually (by simpa only [sub_self] using hev0)
    filter_upwards [hev] with θ hθ
    dsimp [phi_neg, m_ret] at hθ ⊢
    linarith
  have hm_ret_0 : m_ret θn₀ = m₀ := by simp [m_ret, hm_inv0]
  have hm_ret_ca : ContinuousAt m_ret θn₀ :=
    continuousAt_const.add
      ((hm_inv_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδθ_pos, hδθ_pos⟩)).comp_of_eq
        (continuousAt_id.sub continuousAt_const : ContinuousAt (fun θ => θ - θn₀) θn₀)
        (sub_self θn₀))
  have hP_out_eq0 : op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u₀ ^ 2 / 2) = θn₀ := by
    have h1 : u₀ ^ 2 / 2 = thetaPos lp z₀ m₀ := hθp_eq.symm
    dsimp [Delta] at hΔ0
    rw [h1]; linarith
  have hP_out_ca : ContinuousAt
      (fun u : ℝ => op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2)) u₀ := by
    have hdom_u0 : ((lpToFParam lp, (lp.A, lp.B, lp.C)), u₀ ^ 2 / 2) ∈
        (op.U_fp ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) op.r_g) ×ˢ Metric.ball op.θ_lim op.r_θ := by
      rwa [← hθp_eq]
    have hc := op.hP_cd.continuousOn.continuousAt ((outerDomOpen op).mem_nhds hdom_u0)
    have hmap : ContinuousAt (fun u : ℝ => ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2)) u₀ :=
      continuousAt_const.prodMk ((continuousAt_id.pow 2).div_const 2)
    exact ContinuousAt.comp (g := op.P_out) hc hmap
  let P_L : ℝ → ℝ := fun u =>
    vPos lp z₀ (m_ret (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2)))
  let T_L : ℝ → ℝ := fun u =>
    op.T_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2) +
    innerTime lp (-1) z₀ (m_ret (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2))) +
    innerTime lp 1 z₀ (m_ret (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2)))
  have hev_u : ∀ᶠ u in 𝓝 u₀,
      ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2) ∈
        (op.U_fp ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) op.r_g) ×ˢ Metric.ball op.θ_lim op.r_θ ∧
      |op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2) - θn₀| < δ_θ ∧
      thetaNeg lp z₀ (m_ret (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2))) =
        op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2) ∧
      m_ret (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2)) ∈
        Set.Ioo (m₀ - r_m) (m₀ + r_m) ∧
      0 < u := by
    have h1 : ∀ᶠ u in 𝓝 u₀, ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2) ∈
        (op.U_fp ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) op.r_g) ×ˢ Metric.ball op.θ_lim op.r_θ := by
      have hm_u0 : ((lpToFParam lp, (lp.A, lp.B, lp.C)), u₀ ^ 2 / 2) ∈
          (op.U_fp ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) op.r_g) ×ˢ Metric.ball op.θ_lim op.r_θ := by
        rwa [← hθp_eq]
      exact (continuousAt_const.prodMk ((continuousAt_id.pow 2).div_const 2)).eventually
        ((outerDomOpen op).mem_nhds hm_u0)
    have h2 : ∀ᶠ u in 𝓝 u₀, |op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2) - θn₀| < δ_θ :=
      hP_out_ca.eventually (by dsimp only; rw [hP_out_eq0]; exact Metric.ball_mem_nhds θn₀ hδθ_pos)
    have h3 : ∀ᶠ u in 𝓝 u₀, thetaNeg lp z₀
        (m_ret (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2))) =
        op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2) :=
      hP_out_ca.eventually (by dsimp only; rw [hP_out_eq0]; exact hm_ret_eq)
    have h4 : ∀ᶠ u in 𝓝 u₀, m_ret (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2)) ∈
        Set.Ioo (m₀ - r_m) (m₀ + r_m) := by
      have hc : ContinuousAt (fun u => m_ret (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2))) u₀ :=
        hm_ret_ca.comp_of_eq hP_out_ca hP_out_eq0
      exact hc.eventually (by dsimp only; rw [hP_out_eq0, hm_ret_0]; exact isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    have h5 : ∀ᶠ u in 𝓝 u₀, 0 < u := Ioi_mem_nhds hvp_pos
    exact h1.and (h2.and (h3.and (h4.and h5)))
  obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.mem_nhds_iff.1 hev_u
  have hPL_cd : ContDiffOn ℝ (⊤ : ℕ∞) P_L (Set.Ioo (u₀ - δ') (u₀ + δ')) := by
    rw [isOpen_Ioo.contDiffOn_iff]
    intro u hu
    have hu_ball : u ∈ Metric.ball u₀ δ' := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨hdom_u, hδθ_u, _, hm_u, _⟩ := hδ'_sub hu_ball
    have hP_at : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y => op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), y ^ 2 / 2)) u :=
      (op.hP_cd.contDiffAt ((outerDomOpen op).mem_nhds hdom_u)).comp u
        (contDiffAt_const.prodMk ((contDiffAt_id.pow 2).div_const 2))
    have hm_at : ContDiffAt ℝ (⊤ : ℕ∞) m_ret
        (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2)) :=
      hm_ret_cd _ hδθ_u
    have hm_P : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y => m_ret (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), y ^ 2 / 2))) u :=
      (contDiffAt_const (c := m₀)).add
        ((hm_inv_cd.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.1 hδθ_u))).comp u
          (hP_at.sub (contDiffAt_const (c := θn₀))))
    have hmx := hm_prop _ hm_u
    have hv_at := vPos_contDiffAt ib hmx.1 hmx.2.1
    exact hv_at.comp u hm_P
  have hTL_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_L (Set.Ioo (u₀ - δ') (u₀ + δ')) := by
    rw [isOpen_Ioo.contDiffOn_iff]
    intro u hu
    have h_ball : u ∈ Metric.ball u₀ δ' := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨hdom_u, hδθ_u, _, hm_u, _⟩ := hδ'_sub h_ball
    have hT_at : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y => op.T_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), y ^ 2 / 2)) u :=
      (op.hT_cd.contDiffAt ((outerDomOpen op).mem_nhds hdom_u)).comp u
        (contDiffAt_const.prodMk ((contDiffAt_id.pow 2).div_const 2))
    have hP_at : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y => op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), y ^ 2 / 2)) u :=
      (op.hP_cd.contDiffAt ((outerDomOpen op).mem_nhds hdom_u)).comp u
        (contDiffAt_const.prodMk ((contDiffAt_id.pow 2).div_const 2))
    have hm_P : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y => m_ret (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), y ^ 2 / 2))) u :=
      (contDiffAt_const (c := m₀)).add
        ((hm_inv_cd.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.1 hδθ_u))).comp u
          (hP_at.sub (contDiffAt_const (c := θn₀))))
    have hmx := hm_prop _ hm_u
    have hTm_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => innerTime lp (-1) z₀ x)
        (m_ret (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2))) :=
      (innerBranch_joint_contDiffAt ib (Or.inr rfl) hmx.1 hmx.2.1 le_rfl).1.comp _
        (contDiffAt_const.prodMk contDiffAt_id)
    have hTp_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => innerTime lp 1 z₀ x)
        (m_ret (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), u ^ 2 / 2))) :=
      (innerBranch_joint_contDiffAt ib (Or.inl rfl) hmx.1 hmx.2.1 le_rfl).1.comp _
        (contDiffAt_const.prodMk contDiffAt_id)
    exact (hT_at.add (hTm_at.comp u hm_P)).add (hTp_at.comp u hm_P)
  have hPL_0 : P_L u₀ = u₀ := by
    dsimp [P_L]; rw [hP_out_eq0, hm_ret_0]
    have hsq : vPos lp z₀ m₀ ^ 2 = u₀ ^ 2 := by
      have htmp : thetaPos lp z₀ m₀ = u₀ ^ 2 / 2 := hθp_eq
      change vPos lp z₀ m₀ ^ 2 / 2 = u₀ ^ 2 / 2 at htmp
      linarith
    have hv_p : 0 < vPos lp z₀ m₀ := vBranch_pos ib (Or.inl rfl) ham hmz₀ le_rfl
    rw [← Real.sqrt_sq hv_p.le, hsq, Real.sqrt_sq hvp_pos.le]
  have hTL_0 : T_L u₀ = so.T_L := by
    dsimp [T_L]; rw [hP_out_eq0, hm_ret_0, hT_sum, ← hθp_eq]; ring
  have hsol : ∀ u ∈ Set.Ioo (u₀ - δ') (u₀ + δ'), ∃ w_sol : ℝ → ℝ × ℝ,
      (∀ r ∈ Set.Icc 0 (T_L u),
        HasDerivAt w_sol ((w_sol r).2, lp.F (w_sol r).1 + lp.G (w_sol r).1 * (w_sol r).2) r ∧
        0 < (w_sol r).1) ∧
      w_sol 0 = (z₀, u) ∧ w_sol (T_L u) = (z₀, P_L u) ∧ 0 < T_L u := by
    intro u hu
    have h_ball : u ∈ Metric.ball u₀ δ' := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨hdom_u, _, hθn_ret, hm_u, hu_pos⟩ := hδ'_sub h_ball
    have hmx := hm_prop _ hm_u
    exact singleOval_glued_arc op ib m_ret hdom_u hθn_ret ⟨hmx.1, hmx.2.1⟩ hu_pos
  obtain ⟨δ'', _, hret⟩ :=
    lienard_section_isFirstReturnMap lp wr so hz₀_Ioo (Or.inl rfl) hδ'_pos hPL_cd hTL_cd hPL_0 hTL_0 hsol
  -- Conjugate `P_L (u₀ + s) - u₀` with `P_m s := m_ret (P_out (..., thetaPos (m₀ + s))) - m₀`
  let ψ : ℝ → ℝ := fun s => vPos lp z₀ (m₀ + s) - u₀
  let P_m : ℝ → ℝ := fun s =>
    m_ret (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ (m₀ + s))) - m₀
  let P₁ : ℝ → ℝ := fun s => P_L (u₀ + s) - u₀
  have hψ_cd_0 : ContDiffAt ℝ (⊤ : ℕ∞) ψ 0 := by
    have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => vPos lp z₀ x) (add_m₀ 0) := by
      simpa [add_m₀] using vPos_contDiffAt ib ham hmz₀
    have h_vp : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => vPos lp z₀ (add_m₀ s)) 0 :=
      h0.comp 0 (hadd_cd 0)
    exact h_vp.sub (contDiffAt_const (c := u₀))
  have hψ_0 : ψ 0 = 0 := by
    dsimp [ψ]; rw [add_zero]
    have hsq : vPos lp z₀ m₀ ^ 2 = u₀ ^ 2 := by
      have htmp : thetaPos lp z₀ m₀ = u₀ ^ 2 / 2 := hθp_eq
      change vPos lp z₀ m₀ ^ 2 / 2 = u₀ ^ 2 / 2 at htmp
      linarith
    have hv_p : 0 < vPos lp z₀ m₀ := vBranch_pos ib (Or.inl rfl) ham hmz₀ le_rfl
    have h_eq : vPos lp z₀ m₀ = u₀ := by
      rw [← Real.sqrt_sq hv_p.le, hsq, Real.sqrt_sq hvp_pos.le]
    rw [h_eq, sub_self]
  have hψ_d0 : deriv ψ 0 ≠ 0 := by
    have hpos_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => thetaPos lp z₀ x) (add_m₀ 0) := by
      simpa [add_m₀] using thetaPos_contDiffAt ib ham hmz₀
    have hv_der := ((hψ_cd_0.differentiableAt (by simp)).hasDerivAt).add_const u₀
    have hsq_der : HasDerivAt (fun x => (ψ x + u₀) ^ 2 / 2)
        ((ψ 0 + u₀) * deriv ψ 0) 0 := by
      simpa using ((hv_der.pow 2).div_const 2).congr_deriv (by ring)
    have htp_der : HasDerivAt (fun x => thetaPos lp z₀ (m₀ + x))
        (deriv (fun x => thetaPos lp z₀ x) m₀) 0 := by
      have h := (hpos_cd.differentiableAt (by simp)).hasDerivAt.comp 0 hadd_hd0
      have h0eq : add_m₀ 0 = m₀ := add_zero m₀
      rw [h0eq] at h
      change HasDerivAt (fun x => thetaPos lp z₀ (m₀ + x))
        (deriv (fun x => thetaPos lp z₀ x) m₀ * 1) 0 at h
      exact h.congr_deriv (mul_one _)
    have hsq_eq : (fun x => (ψ x + u₀) ^ 2 / 2) = fun x => thetaPos lp z₀ (m₀ + x) := by
      ext x; dsimp [ψ]; rw [sub_add_cancel]; rfl
    rw [hsq_eq] at hsq_der
    have h_mul : (ψ 0 + u₀) * deriv ψ 0 = deriv (fun x => thetaPos lp z₀ x) m₀ :=
      hsq_der.unique htp_der
    have htp_neg : deriv (fun x => thetaPos lp z₀ x) m₀ ≠ 0 := by
      rw [(deriv_thetaPos ib ham hmz₀ le_rfl).deriv]
      exact mul_ne_zero (neg_ne_zero.2 (ib.hF_pos ⟨ham, hmz₀.le⟩).ne') (Real.exp_pos _).ne'
    intro hz; rw [hz, mul_zero] at h_mul; exact htp_neg h_mul.symm
  have hPm_cd_0 : ContDiffAt ℝ (⊤ : ℕ∞) P_m 0 := by
    have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => thetaPos lp z₀ x) (add_m₀ 0) := by
      simpa [add_m₀] using thetaPos_contDiffAt ib ham hmz₀
    have hpos_0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => thetaPos lp z₀ (add_m₀ x)) 0 :=
      h0.comp 0 (hadd_cd 0)
    have hdom_0 : OuterDomMem op lp (add_m₀ 0) := by simpa [add_m₀] using hdom
    have hP_at : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun s => op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ (m₀ + s))) 0 :=
      (op.hP_cd.contDiffAt ((outerDomOpen op).mem_nhds hdom_0)).comp (0 : ℝ) (contDiffAt_const.prodMk hpos_0)
    have h0_eq : op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ (m₀ + 0)) = θn₀ := by
      dsimp [Delta] at hΔ0; rw [add_zero]; linarith
    have hm_inv_at : ContDiffAt ℝ (⊤ : ℕ∞) m_inv0
        (op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ (m₀ + 0)) - θn₀) := by
      rw [h0_eq, sub_self]
      exact hm_inv_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδθ_pos, hδθ_pos⟩)
    exact ((contDiffAt_const (c := m₀)).add
      (hm_inv_at.comp (0 : ℝ) (hP_at.sub (contDiffAt_const (c := θn₀))))).sub
      (contDiffAt_const (c := m₀))
  have hPm_0 : P_m 0 = 0 := by
    have h0_eq : op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ m₀) = θn₀ := by
      dsimp [Delta] at hΔ0; linarith
    dsimp [P_m]; rw [add_zero, h0_eq, hm_ret_0, sub_self]
  have hconj : (fun s => P₁ (ψ s)) =ᶠ[𝓝 0] (fun s => ψ (P_m s)) := by
    refine Filter.Eventually.of_forall fun s => ?_
    dsimp [P₁, P_L, ψ, P_m]
    have hsq : (u₀ + (vPos lp z₀ (m₀ + s) - u₀)) ^ 2 / 2 = thetaPos lp z₀ (m₀ + s) := by
      rw [add_sub_cancel]; rfl
    rw [hsq, add_sub_cancel]
  -- Unify explicit open interval `Ioo (-δ_c) δ_c` on which `P₁, P_m, ψ` are `ContDiffOn`
  have hPm_ev_0 : ∀ᶠ s in 𝓝 (0 : ℝ),
      m₀ + s ∈ Set.Ioo (m₀ - r_m) (m₀ + r_m) ∧
      OuterDomMem op lp (m₀ + s) ∧
      |op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ (m₀ + s)) - θn₀| < δ_θ := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), m₀ + s ∈ Set.Ioo (m₀ - r_m) (m₀ + r_m) :=
      Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hr_m_pos) hr_m_pos)
        fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdom_0 : OuterDomMem op lp (add_m₀ 0) := by simpa [add_m₀] using hdom
    have hpos_m0 : ContinuousAt (fun s => ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ (add_m₀ s))) 0 := by
      have h_tp : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => thetaPos lp z₀ (add_m₀ x)) 0 := by
        have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => thetaPos lp z₀ x) (add_m₀ 0) := by
          simpa [add_m₀] using thetaPos_contDiffAt ib ham hmz₀
        exact h0.comp 0 (hadd_cd 0)
      exact continuousAt_const.prodMk h_tp.continuousAt
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), OuterDomMem op lp (m₀ + s) :=
      hpos_m0.eventually ((outerDomOpen op).mem_nhds hdom_0)
    have hP_m0 : ContinuousAt (fun s => op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ (m₀ + s))) 0 := by
      have h_tp : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => thetaPos lp z₀ (add_m₀ x)) 0 := by
        have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => thetaPos lp z₀ x) (add_m₀ 0) := by
          simpa [add_m₀] using thetaPos_contDiffAt ib ham hmz₀
        exact h0.comp 0 (hadd_cd 0)
      exact ((op.hP_cd.contDiffAt ((outerDomOpen op).mem_nhds hdom_0)).comp (0 : ℝ)
        (contDiffAt_const.prodMk h_tp)).continuousAt
    have h0_eq : op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ (m₀ + 0)) = θn₀ := by
      dsimp [Delta] at hΔ0; rw [add_zero]; linarith
    have h3 : ∀ᶠ s in 𝓝 (0 : ℝ),
        |op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ (m₀ + s)) - θn₀| < δ_θ :=
      hP_m0.eventually (by dsimp only; rw [h0_eq]; exact Metric.ball_mem_nhds θn₀ hδθ_pos)
    exact h1.and (h2.and h3)
  obtain ⟨δ_m, hδm_pos, hδm_sub⟩ := Metric.mem_nhds_iff.1 hPm_ev_0
  let δ_c : ℝ := min δ' (min r_m δ_m)
  have hδc_pos : 0 < δ_c := lt_min hδ'_pos (lt_min hr_m_pos hδm_pos)
  have hS₁_cd : ContDiffOn ℝ (⊤ : ℕ∞) P₁ (Set.Ioo (-δ_c) δ_c) := by
    have h_add : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => u₀ + s) (Set.Ioo (-δ_c) δ_c) :=
      contDiffOn_const.add contDiffOn_id
    have h_cmp := hPL_cd.comp h_add fun s hs =>
      ⟨by linarith [hs.1, min_le_left δ' (min r_m δ_m)], by linarith [hs.2, min_le_left δ' (min r_m δ_m)]⟩
    exact h_cmp.sub contDiffOn_const
  have hS₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) ψ (Set.Ioo (-δ_c) δ_c) := by
    rw [isOpen_Ioo.contDiffOn_iff]
    intro s hs
    have hmx := hm_prop (m₀ + s)
      ⟨by linarith [hs.1, min_le_right δ' (min r_m δ_m), min_le_left r_m δ_m],
       by linarith [hs.2, min_le_right δ' (min r_m δ_m), min_le_left r_m δ_m]⟩
    exact ((vPos_contDiffAt ib hmx.1 hmx.2.1).comp s (hadd_cd s)).sub (contDiffAt_const (c := u₀))
  have hS₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) P_m (Set.Ioo (-δ_c) δ_c) := by
    rw [isOpen_Ioo.contDiffOn_iff]
    intro s hs
    have hs_ball : s ∈ Metric.ball (0 : ℝ) δ_m := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hle : δ_c ≤ δ_m := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨hm_s, hdom_s, hδθ_s⟩ := hδm_sub hs_ball
    have hmx := hm_prop (m₀ + s) hm_s
    have hpos_s : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => thetaPos lp z₀ (add_m₀ x)) s :=
      (thetaPos_contDiffAt ib hmx.1 hmx.2.1).comp s (hadd_cd s)
    have hP_s : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x => op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ (m₀ + x))) s :=
      (op.hP_cd.contDiffAt ((outerDomOpen op).mem_nhds hdom_s)).comp s (contDiffAt_const.prodMk hpos_s)
    let θ_s := op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ (m₀ + s))
    let subθ : ℝ → ℝ := fun θ => θ - θn₀
    have hsub_s : ContDiffAt ℝ (⊤ : ℕ∞) subθ θ_s := contDiffAt_id.sub (contDiffAt_const (c := θn₀))
    have hm_at_s : ContDiffAt ℝ (⊤ : ℕ∞) m_ret θ_s :=
      (contDiffAt_const (c := m₀)).add
        ((hm_inv_cd.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.1 hδθ_s))).comp θ_s hsub_s)
    exact (hm_at_s.comp s hP_s).sub (contDiffAt_const (c := m₀))
  have hP₁_cd_0 : ContDiffAt ℝ (⊤ : ℕ∞) P₁ 0 :=
    hS₁_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδc_pos, hδc_pos⟩)
  have h_mult_eq : returnMultiplicity P_m = returnMultiplicity P₁ :=
    returnMultiplicity_congr_conjugacy hδc_pos hS₂_cd hS₁_cd hS₃_cd
      hPm_0 (by simp [P₁, hPL_0]) hψ_0 hψ_d0 hconj.symm
  -- Compute `deriv P_m 0 = exp (L_crit op lp m₀)` from `thetaNeg (m₀ + P_m s) = thetaNeg (m₀ + s) + Delta (m₀ + s)`
  have hev_neg_ret : (fun s => thetaNeg lp z₀ (m₀ + P_m s)) =ᶠ[𝓝 0]
      fun s => thetaNeg lp z₀ (m₀ + s) + Delta op lp (m₀ + s) := by
    have h1 : Tendsto (fun s => op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ (m₀ + s)))
        (𝓝 0) (𝓝 θn₀) := by
      have hdom_0 : OuterDomMem op lp (add_m₀ 0) := by simpa [add_m₀] using hdom
      have hP_ca : ContinuousAt (fun s => op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ (m₀ + s))) 0 := by
        have h_tp : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => thetaPos lp z₀ (add_m₀ x)) 0 := by
          have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => thetaPos lp z₀ x) (add_m₀ 0) := by
            simpa [add_m₀] using thetaPos_contDiffAt ib ham hmz₀
          exact h0.comp 0 (hadd_cd 0)
        exact ((op.hP_cd.contDiffAt ((outerDomOpen op).mem_nhds hdom_0)).comp (0 : ℝ)
          (contDiffAt_const.prodMk h_tp)).continuousAt
      have h0_eq : op.P_out ((lpToFParam lp, (lp.A, lp.B, lp.C)), thetaPos lp z₀ (m₀ + 0)) = θn₀ := by
        dsimp [Delta] at hΔ0; rw [add_zero]; linarith
      have ht := hP_ca.tendsto
      rwa [h0_eq] at ht
    filter_upwards [h1.eventually hm_ret_eq] with s hs
    dsimp [P_m, Delta]
    rw [add_sub_cancel, hs]; ring
  have hneg_0_cd := thetaNeg_contDiffAt ib ham hmz₀
  have hPm_der0 : deriv P_m 0 = Real.exp (L_crit op lp m₀) := by
    have hL : HasDerivAt (fun s => thetaNeg lp z₀ (m₀ + P_m s))
        (deriv (fun x => thetaNeg lp z₀ x) m₀ * deriv P_m 0) 0 :=
      hasDerivAt_add_comp_zero hPm_0
        ((hneg_0_cd.differentiableAt (by simp)).hasDerivAt)
        ((hPm_cd_0.differentiableAt (by simp)).hasDerivAt)
    have hR : HasDerivAt (fun s => thetaNeg lp z₀ (m₀ + s) + Delta op lp (m₀ + s))
        (deriv (fun x => thetaNeg lp z₀ x) m₀ * Real.exp (L_crit op lp m₀)) 0 := by
      have h1 : HasDerivAt (fun s => thetaNeg lp z₀ (m₀ + s)) (deriv (fun x => thetaNeg lp z₀ x) m₀) 0 := by
        simpa using hasDerivAt_add_comp_zero (f := id) rfl
          ((hneg_0_cd.differentiableAt (by simp)).hasDerivAt) (hasDerivAt_id 0)
      have h2 : HasDerivAt (fun s => Delta op lp (m₀ + s))
          (deriv (fun x => thetaNeg lp z₀ x) m₀ * (Real.exp (L_crit op lp m₀) - 1)) 0 := by
        simpa using hasDerivAt_add_comp_zero (f := id) rfl
          (eq_critical op ib ham hmz₀ hdom) (hasDerivAt_id 0)
      exact (h1.add h2).congr_deriv (by ring)
    have h_eq := (hL.congr_of_eventuallyEq hev_neg_ret.symm).unique hR
    exact mul_left_cancel₀ (deriv_thetaNeg_neg ib ham hmz₀ le_rfl).ne h_eq
  have hP₁_der0 : deriv P₁ 0 = deriv P_m 0 := by
    have h1 := hasDerivAt_comp_zero hψ_0
      ((hP₁_cd_0.differentiableAt (by simp)).hasDerivAt)
      ((hψ_cd_0.differentiableAt (by simp)).hasDerivAt)
    have h2 := hasDerivAt_comp_zero hPm_0
      ((hψ_cd_0.differentiableAt (by simp)).hasDerivAt)
      ((hPm_cd_0.differentiableAt (by simp)).hasDerivAt)
    have hmul := (h1.congr_of_eventuallyEq hconj.symm).unique h2
    exact mul_right_cancel₀ hψ_d0 (by linarith)
  refine ⟨hΔ0, ?_, ?_, ?_⟩
  · rw [floquetMultiplier_eq_deriv hret, show deriv P₁ 0 = deriv P_m 0 from hP₁_der0, hPm_der0]
  · intro h2
    rw [limitCycleMultiplicity_eq_returnMultiplicity hret, ← h_mult_eq] at h2
    have hd_sub : iteratedDeriv 1 (fun s => P_m s - s) 0 = 0 := by
      by_contra hne
      have h_le := sInf_le (s := {m : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = m ∧ iteratedDeriv n (fun s => P_m s - s) 0 ≠ 0})
        ⟨1, rfl, hne⟩
      have h21 : (2 : ℕ) ≤ 1 := by exact_mod_cast h2.trans h_le
      omega
    have hd1 : deriv (fun s => P_m s - s) 0 = deriv P_m 0 - 1 :=
      (((hPm_cd_0.differentiableAt (by simp)).hasDerivAt).fun_sub (hasDerivAt_id 0)).deriv
    rw [iteratedDeriv_one, hd1, hPm_der0, sub_eq_zero, Real.exp_eq_one_iff] at hd_sub
    exact hd_sub
  · intro h3
    rw [limitCycleMultiplicity_eq_returnMultiplicity hret, ← h_mult_eq] at h3
    have hd_zero : ∀ j : ℕ, j < 3 → iteratedDeriv j (fun s => P_m s - s) 0 = 0 := by
      intro j hj
      by_contra hne
      have h_le := sInf_le (s := {m : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = m ∧ iteratedDeriv n (fun s => P_m s - s) 0 ≠ 0})
        ⟨j, rfl, hne⟩
      have h3j : 3 ≤ j := by exact_mod_cast h3.trans h_le
      omega
    have hd1_sub := hd_zero 1 (by norm_num)
    have hd1 : deriv (fun s => P_m s - s) 0 = deriv P_m 0 - 1 :=
      (((hPm_cd_0.differentiableAt (by simp)).hasDerivAt).fun_sub (hasDerivAt_id 0)).deriv
    rw [iteratedDeriv_one, hd1, hPm_der0, sub_eq_zero, Real.exp_eq_one_iff] at hd1_sub
    have hPm1 : deriv P_m 0 = 1 := by rw [hPm_der0, hd1_sub, Real.exp_zero]
    have hdPm_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv P_m) (Set.Ioo (-δ_c) δ_c) :=
      hS₂_cd.deriv_of_isOpen isOpen_Ioo (by simp)
    have hPm_d_at : ContDiffAt ℝ (⊤ : ℕ∞) (deriv P_m) 0 :=
      hdPm_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδc_pos, hδc_pos⟩)
    have hd2_Pm : deriv (deriv P_m) 0 = 0 := by
      have hd2_sub := hd_zero 2 (by norm_num)
      have h_ball : ∀ s ∈ Set.Ioo (-δ_c) δ_c, deriv (fun x => P_m x - x) s = deriv P_m s - 1 := by
        intro s hs
        have hPm_at : DifferentiableAt ℝ P_m s :=
          (hS₂_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
        exact ((hPm_at.hasDerivAt).fun_sub (hasDerivAt_id s)).deriv
      have hev_ball : deriv (fun x => P_m x - x) =ᶠ[𝓝 (0 : ℝ)] fun x => deriv P_m x - 1 :=
        Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hδc_pos) hδc_pos) h_ball
      have hPm_d_diff : DifferentiableAt ℝ (deriv P_m) 0 := hPm_d_at.differentiableAt (by simp)
      have hd2_eq : iteratedDeriv 2 (fun x => P_m x - x) 0 = deriv (deriv P_m) 0 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
        have hda := ((hPm_d_diff.hasDerivAt).sub_const 1).congr_of_eventuallyEq hev_ball
        exact hda.deriv
      rw [hd2_eq] at hd2_sub
      exact hd2_sub
    have hΔ1 : deriv (Delta op lp) m₀ = 0 :=
      (L_crit_eq_zero_iff_deriv_delta_eq_zero op ib ham hmz₀ hdom).1 hd1_sub
    have hΔ2 : iteratedDeriv 2 (Delta op lp) m₀ = 0 := by
      have hneg_Ioo : ∀ x ∈ Set.Ioo (m₀ - r_m) (m₀ + r_m),
          ContDiffAt ℝ (⊤ : ℕ∞) (fun y => thetaNeg lp z₀ y) x := fun x hx =>
        thetaNeg_contDiffAt ib (hm_prop x hx).1 (hm_prop x hx).2.1
      have hΔ_Ioo : ∀ x ∈ Set.Ioo (m₀ - r_m) (m₀ + r_m),
          ContDiffAt ℝ (⊤ : ℕ∞) (Delta op lp) x := fun x hx =>
        delta_contDiffAt op ib (hm_prop x hx).1 (hm_prop x hx).2.1 (hm_prop x hx).2.2
      have hneg_d1_on : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (fun y => thetaNeg lp z₀ y)) (Set.Ioo (m₀ - r_m) (m₀ + r_m)) :=
        (isOpen_Ioo.contDiffOn_iff.2 fun x hx => (hneg_Ioo x hx).contDiffWithinAt).deriv_of_isOpen isOpen_Ioo (by simp)
      have hΔ_d1_on : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (Delta op lp)) (Set.Ioo (m₀ - r_m) (m₀ + r_m)) :=
        (isOpen_Ioo.contDiffOn_iff.2 fun x hx => (hΔ_Ioo x hx).contDiffWithinAt).deriv_of_isOpen isOpen_Ioo (by simp)
      have hneg_d2 : ContDiffAt ℝ (⊤ : ℕ∞) (deriv (fun y => thetaNeg lp z₀ y)) m₀ :=
        hneg_d1_on.contDiffAt (isOpen_Ioo.mem_nhds
          (⟨by linarith [hr_m_pos], by linarith [hr_m_pos]⟩ : m₀ ∈ Set.Ioo (m₀ - r_m) (m₀ + r_m)))
      have hΔ_d2 : ContDiffAt ℝ (⊤ : ℕ∞) (deriv (Delta op lp)) m₀ :=
        hΔ_d1_on.contDiffAt (isOpen_Ioo.mem_nhds
          (⟨by linarith [hr_m_pos], by linarith [hr_m_pos]⟩ : m₀ ∈ Set.Ioo (m₀ - r_m) (m₀ + r_m)))
      have hL_ev : deriv (fun s => thetaNeg lp z₀ (m₀ + P_m s)) =ᶠ[𝓝 (0 : ℝ)]
          fun s => deriv (fun y => thetaNeg lp z₀ y) (m₀ + P_m s) * deriv P_m s := by
        have hm_ball : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Set.Ioo (-δ_c) δ_c ∧
            m₀ + P_m s ∈ Set.Ioo (m₀ - r_m) (m₀ + r_m) := by
          have hP_ca : ContinuousAt (fun s => m₀ + P_m s) 0 :=
            continuousAt_const.add (hPm_cd_0.continuousAt)
          have hev_ioo : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Set.Ioo (-δ_c) δ_c :=
            Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hδc_pos) hδc_pos) fun _ h => h
          have hm0_mem : m₀ + P_m 0 ∈ Set.Ioo (m₀ - r_m) (m₀ + r_m) := by
            rw [hPm_0, add_zero]; exact ⟨by linarith [hr_m_pos], by linarith [hr_m_pos]⟩
          exact hev_ioo.and (hP_ca.eventually (isOpen_Ioo.mem_nhds hm0_mem))
        filter_upwards [hm_ball] with s hs
        have h1 : DifferentiableAt ℝ (fun y => thetaNeg lp z₀ y) (m₀ + P_m s) :=
          (hneg_Ioo _ hs.2).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ P_m s :=
          (hS₂_cd.contDiffAt (isOpen_Ioo.mem_nhds hs.1)).differentiableAt (by simp)
        have hadd : HasDerivAt (fun x => m₀ + P_m x) (deriv P_m s) s :=
          ((hasDerivAt_const s m₀).fun_add h2.hasDerivAt).congr_deriv (zero_add _)
        exact (h1.hasDerivAt.comp s hadd).deriv
      have hR_ev : deriv (fun s => thetaNeg lp z₀ (m₀ + s) + Delta op lp (m₀ + s)) =ᶠ[𝓝 (0 : ℝ)]
          fun s => deriv (fun y => thetaNeg lp z₀ y) (m₀ + s) + deriv (Delta op lp) (m₀ + s) := by
        have h_ball : ∀ᶠ s in 𝓝 (0 : ℝ), m₀ + s ∈ Set.Ioo (m₀ - r_m) (m₀ + r_m) :=
          Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hr_m_pos) hr_m_pos)
            fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
        filter_upwards [h_ball] with s hs
        have hadd : HasDerivAt (fun x => m₀ + x) 1 s :=
          ((hasDerivAt_const s m₀).fun_add (hasDerivAt_id s)).congr_deriv (zero_add _)
        have h1 : HasDerivAt (fun x => thetaNeg lp z₀ (m₀ + x)) (deriv (fun y => thetaNeg lp z₀ y) (m₀ + s)) s :=
          (((hneg_Ioo _ hs).differentiableAt (by simp)).hasDerivAt.comp s hadd).congr_deriv (mul_one _)
        have h2 : HasDerivAt (fun x => Delta op lp (m₀ + x)) (deriv (Delta op lp) (m₀ + s)) s :=
          (((hΔ_Ioo _ hs).differentiableAt (by simp)).hasDerivAt.comp s hadd).congr_deriv (mul_one _)
        exact (h1.add h2).deriv
      have h_eq_deriv : (fun s => deriv (fun y => thetaNeg lp z₀ y) (m₀ + P_m s) * deriv P_m s) =ᶠ[𝓝 0]
          fun s => deriv (fun y => thetaNeg lp z₀ y) (m₀ + s) + deriv (Delta op lp) (m₀ + s) := by
        obtain ⟨U_ev, hU_sub, hU_open, h0_U⟩ := eventually_nhds_iff.1 hev_neg_ret
        have hd_ev : deriv (fun s => thetaNeg lp z₀ (m₀ + P_m s)) =ᶠ[𝓝 0]
            deriv (fun s => thetaNeg lp z₀ (m₀ + s) + Delta op lp (m₀ + s)) := by
          filter_upwards [hU_open.mem_nhds h0_U] with s hs
          exact Filter.EventuallyEq.deriv_eq (eventually_nhds_iff.2 ⟨U_ev, hU_sub, hU_open, hs⟩)
        exact hL_ev.symm.trans (hd_ev.trans hR_ev)
      have hL2 : HasDerivAt (fun s => deriv (fun y => thetaNeg lp z₀ y) (m₀ + P_m s) * deriv P_m s)
          (deriv (deriv (fun y => thetaNeg lp z₀ y)) m₀) 0 := by
        have h1 := hasDerivAt_add_comp_zero hPm_0
          ((hneg_d2.differentiableAt (by simp)).hasDerivAt)
          (show HasDerivAt P_m 1 0 by
            have hd := (hPm_cd_0.differentiableAt (by simp)).hasDerivAt
            rwa [hPm1] at hd)
        have h2 : HasDerivAt (deriv P_m) 0 0 :=
          ((hPm_d_at.differentiableAt (by simp)).hasDerivAt).congr_deriv hd2_Pm
        exact (h1.mul h2).congr_deriv (by rw [hPm1]; ring)
      have hR2 : HasDerivAt
          (fun s => deriv (fun y => thetaNeg lp z₀ y) (m₀ + s) + deriv (Delta op lp) (m₀ + s))
          (deriv (deriv (fun y => thetaNeg lp z₀ y)) m₀ + deriv (deriv (Delta op lp)) m₀) 0 := by
        have h1 : HasDerivAt (fun s => deriv (fun y => thetaNeg lp z₀ y) (m₀ + s))
            (deriv (deriv (fun y => thetaNeg lp z₀ y)) m₀) 0 := by
          simpa using hasDerivAt_add_comp_zero (f := id) rfl
            ((hneg_d2.differentiableAt (by simp)).hasDerivAt) (hasDerivAt_id 0)
        have h2 : HasDerivAt (fun s => deriv (Delta op lp) (m₀ + s))
            (deriv (deriv (Delta op lp)) m₀) 0 := by
          simpa using hasDerivAt_add_comp_zero (f := id) rfl
            ((hΔ_d2.differentiableAt (by simp)).hasDerivAt) (hasDerivAt_id 0)
        exact h1.add h2
      have h_d2 := (hL2.congr_of_eventuallyEq h_eq_deriv.symm).unique hR2
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
      linarith
    exact L_crit_double_of_delta_triple op ib ham hmz₀ hdom hΔ1 hΔ2

/-! ### Part 2D-C: Time Bounds (`eq:timebounds`) and `J_area_neg1_bound` -/

lemma vBranch_self_eq_zero (lp : LienardParams) (σ_s m : ℝ) :
    vBranch lp σ_s m m = 0 := by
  have hno : ¬ ∃ T δ : ℝ, ∃ γ : ℝ → ℝ × ℝ, IsInnerArc lp σ_s m m T δ γ := by
    rintro ⟨T, δ, γ, harc⟩
    have hmem := (harc.2.2.2.2.2 T ⟨harc.1, le_rfl⟩).2
    rw [harc.2.2.2.1] at hmem
    exact (lt_irrefl m) hmem.1
  dsimp [vBranch, innerCurve, innerTime]
  rw [dif_neg hno]

lemma vBranch_asymptotic {lp : LienardParams} {σ_s a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    Real.sqrt (ib.c_F / 512) * Real.sqrt ((z - m) * (z - a)) * omega lp z ≤ vBranch lp σ_s z m ∧
    vBranch lp σ_s z m ≤ Real.sqrt (3 * ib.C_F) * Real.sqrt ((z - m) * (z - a)) * omega lp z := by
  have hθ := thetaBranch_bounds ib hσs ham hmz hzz₀
  have hE := ib.hE_bd m z ham.le hmz.le hzz₀
  have hz_nn : 0 ≤ z := (ib.ha_nn.trans_lt (ham.trans hmz)).le
  have hω_nn : 0 ≤ omega lp z := Real.sqrt_nonneg _
  have hzm_nn : 0 ≤ z - m := sub_nonneg.2 hmz.le
  have hza_nn : 0 ≤ z - a := sub_nonneg.2 (ham.trans hmz).le
  have hzma_nn : 0 ≤ (z - m) * (z - a) := mul_nonneg hzm_nn hza_nn
  have hcF_nn : 0 ≤ ib.c_F / 512 := div_nonneg ib.hcF_pos.le (by norm_num)
  have hCF_nn : 0 ≤ 3 * ib.C_F := mul_nonneg (by norm_num) ib.hCF_pos.le
  have hv_pos : 0 < vBranch lp σ_s z m := vBranch_pos ib hσs ham hmz hzz₀
  have hK1 : 1 / 2 ≤ 1 - 3 * (16 * Real.sqrt (2 * ib.C_F) / ib.c_F) * ib.e := by
    linarith [ib.he_small]
  have hK2 : 1 + 3 * (16 * Real.sqrt (2 * ib.C_F) / ib.c_F) * ib.e ≤ 3 / 2 := by
    linarith [ib.he_small]
  have hE_nn : 0 ≤ innerE lp z m :=
    (mul_nonneg (mul_nonneg hcF_nn hzma_nn) (sq_nonneg (omega lp z))).trans
      (by simpa [mul_assoc] using hE.1)
  have hv_sq : vBranch lp σ_s z m ^ 2 = 2 * thetaBranch lp σ_s z m := by
    dsimp [thetaBranch]; ring
  have hlo_sq : (Real.sqrt (ib.c_F / 512) * Real.sqrt ((z - m) * (z - a)) * omega lp z) ^ 2 ≤
      vBranch lp σ_s z m ^ 2 := by
    have hsq : (Real.sqrt (ib.c_F / 512) * Real.sqrt ((z - m) * (z - a)) * omega lp z) ^ 2 =
        (ib.c_F / 512) * (z - m) * (z - a) * omega lp z ^ 2 := by
      calc (Real.sqrt (ib.c_F / 512) * Real.sqrt ((z - m) * (z - a)) * omega lp z) ^ 2
          = Real.sqrt (ib.c_F / 512) ^ 2 * Real.sqrt ((z - m) * (z - a)) ^ 2 * omega lp z ^ 2 := by ring
        _ = (ib.c_F / 512) * ((z - m) * (z - a)) * omega lp z ^ 2 := by
            rw [Real.sq_sqrt hcF_nn, Real.sq_sqrt hzma_nn]
        _ = (ib.c_F / 512) * (z - m) * (z - a) * omega lp z ^ 2 := by ring
    have h1 : innerE lp z m ≤ 2 * thetaBranch lp σ_s z m := by
      have hmul := mul_le_mul_of_nonneg_right hK1 hE_nn
      linarith [hθ.1]
    rw [hv_sq, hsq]
    exact hE.1.trans h1
  have hhi_sq : vBranch lp σ_s z m ^ 2 ≤
      (Real.sqrt (3 * ib.C_F) * Real.sqrt ((z - m) * (z - a)) * omega lp z) ^ 2 := by
    have hsq : (Real.sqrt (3 * ib.C_F) * Real.sqrt ((z - m) * (z - a)) * omega lp z) ^ 2 =
        3 * ib.C_F * (z - m) * (z - a) * omega lp z ^ 2 := by
      calc (Real.sqrt (3 * ib.C_F) * Real.sqrt ((z - m) * (z - a)) * omega lp z) ^ 2
          = Real.sqrt (3 * ib.C_F) ^ 2 * Real.sqrt ((z - m) * (z - a)) ^ 2 * omega lp z ^ 2 := by ring
        _ = (3 * ib.C_F) * ((z - m) * (z - a)) * omega lp z ^ 2 := by
            rw [Real.sq_sqrt hCF_nn, Real.sq_sqrt hzma_nn]
        _ = 3 * ib.C_F * (z - m) * (z - a) * omega lp z ^ 2 := by ring
    have h1 : 2 * thetaBranch lp σ_s z m ≤ 3 * innerE lp z m := by
      have hmul := mul_le_mul_of_nonneg_right hK2 hE_nn
      linarith [hθ.2]
    have h2 : 3 * innerE lp z m ≤ 3 * (ib.C_F * (z - m) * (z - a) * omega lp z ^ 2) :=
      mul_le_mul_of_nonneg_left hE.2 (by norm_num)
    rw [hv_sq, hsq]
    exact (h1.trans h2).trans_eq (by ring)
  have hL_nn : 0 ≤ Real.sqrt (ib.c_F / 512) * Real.sqrt ((z - m) * (z - a)) * omega lp z :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hω_nn
  have hR_nn : 0 ≤ Real.sqrt (3 * ib.C_F) * Real.sqrt ((z - m) * (z - a)) * omega lp z :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hω_nn
  refine ⟨?_, ?_⟩
  · calc Real.sqrt (ib.c_F / 512) * Real.sqrt ((z - m) * (z - a)) * omega lp z
        = Real.sqrt ((Real.sqrt (ib.c_F / 512) * Real.sqrt ((z - m) * (z - a)) * omega lp z) ^ 2) :=
          (Real.sqrt_sq hL_nn).symm
      _ ≤ Real.sqrt (vBranch lp σ_s z m ^ 2) := Real.sqrt_le_sqrt hlo_sq
      _ = vBranch lp σ_s z m := Real.sqrt_sq hv_pos.le
  · calc vBranch lp σ_s z m
        = Real.sqrt (vBranch lp σ_s z m ^ 2) := (Real.sqrt_sq hv_pos.le).symm
      _ ≤ Real.sqrt ((Real.sqrt (3 * ib.C_F) * Real.sqrt ((z - m) * (z - a)) * omega lp z) ^ 2) :=
          Real.sqrt_le_sqrt hhi_sq
      _ = Real.sqrt (3 * ib.C_F) * Real.sqrt ((z - m) * (z - a)) * omega lp z := Real.sqrt_sq hR_nn

lemma vBranch_le_z_omega {lp : LienardParams} {σ_s a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    vBranch lp σ_s z m ≤ Real.sqrt (3 * ib.C_F) * z * omega lp z := by
  have hz_pos : 0 < z := ib.ha_nn.trans_lt (ham.trans hmz)
  have hprod : (z - m) * (z - a) ≤ z * z := by
    have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
    exact mul_le_mul (by linarith) (by linarith [ib.ha_nn]) (sub_nonneg.2 (ham.trans hmz).le) hz_pos.le
  have hrt : Real.sqrt ((z - m) * (z - a)) ≤ z := by
    calc Real.sqrt ((z - m) * (z - a)) ≤ Real.sqrt (z * z) := Real.sqrt_le_sqrt hprod
      _ = z := by rw [← sq]; exact Real.sqrt_sq hz_pos.le
  have h1 := (vBranch_asymptotic ib hσs ham hmz hzz₀).2
  have hmul := mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg (3 * ib.C_F))
  have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (lp.σ + z ^ lp.k))
  exact h1.trans hmul2

lemma vBranch_ge_half_z_omega {lp : LienardParams} {σ_s a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (h2mz : 2 * m ≤ z) (hzz₀ : z ≤ z₀) :
    (Real.sqrt (ib.c_F / 512) / 2) * z * omega lp z ≤ vBranch lp σ_s z m := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmz : m < z := by linarith
  have hz_pos : 0 < z := hm_pos.trans hmz
  have hzm : z / 2 ≤ z - m := by linarith
  have hza : z / 2 ≤ z - a := by linarith [ham]
  have hprod : (z / 2) * (z / 2) ≤ (z - m) * (z - a) :=
    mul_le_mul hzm hza (by linarith) (sub_nonneg.2 hmz.le)
  have hrt : z / 2 ≤ Real.sqrt ((z - m) * (z - a)) := by
    calc z / 2 = Real.sqrt ((z / 2) * (z / 2)) := by rw [← sq, Real.sqrt_sq (by linarith)]
      _ ≤ Real.sqrt ((z - m) * (z - a)) := Real.sqrt_le_sqrt hprod
  have h1 := (vBranch_asymptotic ib hσs ham hmz hzz₀).1
  have hmul := mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg (ib.c_F / 512))
  have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (lp.σ + z ^ lp.k))
  calc (Real.sqrt (ib.c_F / 512) / 2) * z * omega lp z
      = Real.sqrt (ib.c_F / 512) * (z / 2) * omega lp z := by ring
    _ ≤ Real.sqrt (ib.c_F / 512) * Real.sqrt ((z - m) * (z - a)) * omega lp z := hmul2
    _ ≤ vBranch lp σ_s z m := h1

lemma T_int_integrable {lp : LienardParams} {a z₀ m : ℝ}
    (ib : InnerBounds lp a z₀) (ham : a < m) (hmz₀ : m < z₀) (i : ℤ) :
    IntervalIntegrable (fun z => z ^ (lp.k * (i : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m))
      volume m z₀ := by
  have hpos := (innerTime_eq_integral ib (Or.inl rfl) ham hmz₀ le_rfl).1
  have hneg := (innerTime_eq_integral ib (Or.inr rfl) ham hmz₀ le_rfl).1
  change IntervalIntegrable (fun x => 1 / vPos lp x m) volume m z₀ at hpos
  change IntervalIntegrable (fun x => 1 / vNeg lp x m) volume m z₀ at hneg
  have hsum := hpos.add hneg
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hpow : ContinuousOn (fun z : ℝ => z ^ (lp.k * (i : ℝ))) (Set.uIcc m z₀) := by
    rw [Set.uIcc_of_le hmz₀.le]
    exact continuousOn_id.rpow_const fun z hz => Or.inl (hm_pos.trans_le hz.1).ne'
  exact hsum.continuousOn_mul hpow

private lemma inv_vSum_nonneg_on {lp : LienardParams} {a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (ham : a < m) (hmz : m ≤ z) (hzz₀ : z ≤ z₀) :
    0 ≤ 1 / vPos lp z m + 1 / vNeg lp z m := by
  rcases eq_or_lt_of_le hmz with rfl | hmz_lt
  · rw [vPos, vBranch_self_eq_zero, vNeg, vBranch_self_eq_zero]; norm_num
  · have hp := vBranch_pos ib (Or.inl rfl) ham hmz_lt hzz₀
    have hn := vBranch_pos ib (Or.inr rfl) ham hmz_lt hzz₀
    exact add_nonneg (div_nonneg zero_le_one hp.le) (div_nonneg zero_le_one hn.le)

lemma T_int_pos {lp : LienardParams} {a z₀ m : ℝ}
    (ib : InnerBounds lp a z₀) (ham : a < m) (hmz₀ : m < z₀) (i : ℤ) :
    0 < T_int lp z₀ m i := by
  have hint := T_int_integrable ib ham hmz₀ i
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  let mid := (m + z₀) / 2
  have hm_mid : m < mid := by dsimp [mid]; linarith
  have hmid_z₀ : mid < z₀ := by dsimp [mid]; linarith
  have hi1 := hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
    (Set.mem_uIcc.2 (Or.inl ⟨hm_mid.le, hmid_z₀.le⟩)))
  have hi2 := hint.mono_set (Set.uIcc_subset_uIcc
    (Set.mem_uIcc.2 (Or.inl ⟨hm_mid.le, hmid_z₀.le⟩)) Set.right_mem_uIcc)
  have h1_nn : 0 ≤ ∫ z in m..mid, z ^ (lp.k * (i : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) := by
    refine intervalIntegral.integral_nonneg hm_mid.le fun z hz => ?_
    have hz_pos : 0 < z := hm_pos.trans_le hz.1
    exact mul_nonneg (Real.rpow_nonneg hz_pos.le _)
      (inv_vSum_nonneg_on ib ham hz.1 (hz.2.trans hmid_z₀.le))
  let M_inv : ℝ := min (mid ^ (lp.k * (i : ℝ))) (z₀ ^ (lp.k * (i : ℝ))) *
    (2 / (Real.sqrt (3 * ib.C_F) * z₀ * omega lp z₀))
  have hω_pos : 0 < omega lp z₀ := omega_pos_of_pos (hm_pos.trans hmz₀)
  have hM_pos : 0 < M_inv := by
    dsimp [M_inv]
    refine mul_pos (lt_min (Real.rpow_pos_of_pos (hm_pos.trans hm_mid) _)
      (Real.rpow_pos_of_pos (hm_pos.trans hmz₀) _)) ?_
    exact div_pos two_pos (mul_pos (mul_pos (Real.sqrt_pos.2 (by linarith [ib.hCF_pos]))
      (hm_pos.trans hmz₀)) hω_pos)
  have h2_lo : (z₀ - mid) * M_inv ≤
      ∫ z in mid..z₀, z ^ (lp.k * (i : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) := by
    have hpt : ∀ z ∈ Set.Icc mid z₀,
        M_inv ≤ z ^ (lp.k * (i : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) := fun z hz => by
      have hz_pos : 0 < z := hm_pos.trans_le (hm_mid.le.trans hz.1)
      have hmz_lt : m < z := hm_mid.trans_le hz.1
      have hpow_lo : min (mid ^ (lp.k * (i : ℝ))) (z₀ ^ (lp.k * (i : ℝ))) ≤ z ^ (lp.k * (i : ℝ)) := by
        rcases le_total 0 (lp.k * (i : ℝ)) with hki | hki
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow (hm_pos.trans hm_mid).le hz.1 hki)
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hz_pos hz.2 hki)
      have hden_pos : 0 < Real.sqrt (3 * ib.C_F) * z₀ * omega lp z₀ :=
        mul_pos (mul_pos (Real.sqrt_pos.2 (by linarith [ib.hCF_pos])) (hm_pos.trans hmz₀)) hω_pos
      have hv_bd : ∀ {σ_s : ℝ}, σ_s = 1 ∨ σ_s = -1 →
          vBranch lp σ_s z m ≤ Real.sqrt (3 * ib.C_F) * z₀ * omega lp z₀ := fun {σ_s} hσs => by
        have h1 := vBranch_le_z_omega ib hσs ham hmz_lt hz.2
        have h2 := mul_le_mul_of_nonneg_left hz.2 (Real.sqrt_nonneg (3 * ib.C_F))
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (lp.σ + z ^ lp.k))
        have h4 := mul_le_mul_of_nonneg_left (omega_mono (lp := lp) hz_pos.le hz.2)
          (mul_nonneg (Real.sqrt_nonneg (3 * ib.C_F)) (hm_pos.trans hmz₀).le)
        exact h1.trans (h3.trans h4)
      have hvp_inv : 1 / (Real.sqrt (3 * ib.C_F) * z₀ * omega lp z₀) ≤ 1 / vPos lp z m :=
        div_le_div_of_nonneg_left zero_le_one (vBranch_pos ib (Or.inl rfl) ham hmz_lt hz.2)
          (hv_bd (Or.inl rfl))
      have hvn_inv : 1 / (Real.sqrt (3 * ib.C_F) * z₀ * omega lp z₀) ≤ 1 / vNeg lp z m :=
        div_le_div_of_nonneg_left zero_le_one (vBranch_pos ib (Or.inr rfl) ham hmz_lt hz.2)
          (hv_bd (Or.inr rfl))
      have hsum_lo : 2 / (Real.sqrt (3 * ib.C_F) * z₀ * omega lp z₀) ≤
          1 / vPos lp z m + 1 / vNeg lp z m := by
        have := add_le_add hvp_inv hvn_inv
        linarith [show 1 / (Real.sqrt (3 * ib.C_F) * z₀ * omega lp z₀) +
          1 / (Real.sqrt (3 * ib.C_F) * z₀ * omega lp z₀) =
          2 / (Real.sqrt (3 * ib.C_F) * z₀ * omega lp z₀) by ring]
      exact mul_le_mul hpow_lo hsum_lo
        (div_nonneg two_pos.le hden_pos.le) (Real.rpow_nonneg hz_pos.le _)
    calc (z₀ - mid) * M_inv = ∫ _ in mid..z₀, M_inv := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ z in mid..z₀, z ^ (lp.k * (i : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) :=
          intervalIntegral.integral_mono_on hmid_z₀.le intervalIntegrable_const hi2 hpt
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hpos2 : 0 < (z₀ - mid) * M_inv := mul_pos (sub_pos.2 hmid_z₀) hM_pos
  dsimp [T_int]
  linarith [hsplit, h1_nn, h2_lo, hpos2]

lemma T_int_zero_lower_piece {lp : LienardParams} {a z₀ m z₁ : ℝ}
    (ib : InnerBounds lp a z₀) (ham : a < m) (hz₁_pos : 0 < z₁)
    (hm_lt : m < z₁ / 2) (hz₁_le : z₁ ≤ z₀) :
    1 / (Real.sqrt (3 * ib.C_F) * omega lp z₁) ≤ T_int lp z₀ m 0 := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmz₁ : m < z₀ := hm_lt.trans_le ((half_lt_self hz₁_pos).le.trans hz₁_le)
  have hint := T_int_integrable ib ham hmz₁ 0
  have hm_h : m ≤ z₁ / 2 := hm_lt.le
  have hh_z₁ : z₁ / 2 ≤ z₁ := (half_lt_self hz₁_pos).le
  have hmem1 : z₁ / 2 ∈ Set.uIcc m z₀ :=
    Set.mem_uIcc.2 (Or.inl ⟨hm_h, hh_z₁.trans hz₁_le⟩)
  have hmem2 : z₁ ∈ Set.uIcc m z₀ :=
    Set.mem_uIcc.2 (Or.inl ⟨hm_h.trans hh_z₁, hz₁_le⟩)
  have hi_m_h := hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem1)
  have hi_h_z1 := hint.mono_set (Set.uIcc_subset_uIcc hmem1 hmem2)
  have hi_z1_z0 := hint.mono_set (Set.uIcc_subset_uIcc hmem2 Set.right_mem_uIcc)
  have hi_h_z0 := hint.mono_set (Set.uIcc_subset_uIcc hmem1 Set.right_mem_uIcc)
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals hi_m_h hi_h_z0
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals hi_h_z1 hi_z1_z0
  have hnn1 : 0 ≤ ∫ z in m..(z₁ / 2), z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) :=
    intervalIntegral.integral_nonneg hm_h fun z hz => by
      simp only [mul_zero, Real.rpow_zero, one_mul]
      exact inv_vSum_nonneg_on ib ham hz.1 (hz.2.trans (hh_z₁.trans hz₁_le))
  have hnn3 : 0 ≤ ∫ z in z₁..z₀, z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) :=
    intervalIntegral.integral_nonneg hz₁_le fun z hz => by
      simp only [mul_zero, Real.rpow_zero, one_mul]
      exact inv_vSum_nonneg_on ib ham (hm_h.trans (hh_z₁.trans hz.1)) hz.2
  have hω_pos : 0 < omega lp z₁ := omega_pos_of_pos hz₁_pos
  have hden_pos : 0 < Real.sqrt (3 * ib.C_F) * z₁ * omega lp z₁ :=
    mul_pos (mul_pos (Real.sqrt_pos.2 (by linarith [ib.hCF_pos])) hz₁_pos) hω_pos
  have hmid_lo : (z₁ / 2) * (2 / (Real.sqrt (3 * ib.C_F) * z₁ * omega lp z₁)) ≤
      ∫ z in (z₁ / 2)..z₁, z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) := by
    have hpt : ∀ z ∈ Set.Icc (z₁ / 2) z₁,
        2 / (Real.sqrt (3 * ib.C_F) * z₁ * omega lp z₁) ≤
          z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) := fun z hz => by
      simp only [mul_zero, Real.rpow_zero, one_mul]
      have hmz_lt : m < z := hm_lt.trans_le hz.1
      have hzz₀ : z ≤ z₀ := hz.2.trans hz₁_le
      have hz_pos : 0 < z := hm_pos.trans hmz_lt
      have hv_bd : ∀ {σ_s : ℝ}, σ_s = 1 ∨ σ_s = -1 →
          vBranch lp σ_s z m ≤ Real.sqrt (3 * ib.C_F) * z₁ * omega lp z₁ := fun {σ_s} hσs => by
        have h1 := vBranch_le_z_omega ib hσs ham hmz_lt hzz₀
        have h2 := mul_le_mul_of_nonneg_left hz.2 (Real.sqrt_nonneg (3 * ib.C_F))
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (lp.σ + z ^ lp.k))
        have h4 := mul_le_mul_of_nonneg_left (omega_mono (lp := lp) hz_pos.le hz.2)
          (mul_nonneg (Real.sqrt_nonneg (3 * ib.C_F)) hz₁_pos.le)
        exact h1.trans (h3.trans h4)
      have hp1 : 1 / (Real.sqrt (3 * ib.C_F) * z₁ * omega lp z₁) ≤ 1 / vPos lp z m :=
        div_le_div_of_nonneg_left zero_le_one (vBranch_pos ib (Or.inl rfl) ham hmz_lt hzz₀) (hv_bd (Or.inl rfl))
      have hn1 : 1 / (Real.sqrt (3 * ib.C_F) * z₁ * omega lp z₁) ≤ 1 / vNeg lp z m :=
        div_le_div_of_nonneg_left zero_le_one (vBranch_pos ib (Or.inr rfl) ham hmz_lt hzz₀) (hv_bd (Or.inr rfl))
      linarith [add_le_add hp1 hn1, show 1 / (Real.sqrt (3 * ib.C_F) * z₁ * omega lp z₁) +
        1 / (Real.sqrt (3 * ib.C_F) * z₁ * omega lp z₁) =
        2 / (Real.sqrt (3 * ib.C_F) * z₁ * omega lp z₁) by ring]
    calc (z₁ / 2) * (2 / (Real.sqrt (3 * ib.C_F) * z₁ * omega lp z₁))
        = (z₁ - z₁ / 2) * (2 / (Real.sqrt (3 * ib.C_F) * z₁ * omega lp z₁)) := by ring
      _ = ∫ _ in (z₁ / 2)..z₁, 2 / (Real.sqrt (3 * ib.C_F) * z₁ * omega lp z₁) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ z in (z₁ / 2)..z₁, z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) :=
          intervalIntegral.integral_mono_on hh_z₁ intervalIntegrable_const (by simpa only [Int.cast_zero] using hi_h_z1) hpt
  have hsimp : (z₁ / 2) * (2 / (Real.sqrt (3 * ib.C_F) * z₁ * omega lp z₁)) =
      1 / (Real.sqrt (3 * ib.C_F) * omega lp z₁) := by
    field_simp [hz₁_pos.ne']
  dsimp [T_int]
  linarith [hsp1, hsp2, hnn1, hnn3, hmid_lo, hsimp]

lemma T_int_one_upper {lp : LienardParams} {a z₀ m r₁ : ℝ}
    (ib : InnerBounds lp a z₀) (hz₀_le1 : z₀ ≤ 1) (ham : a < m) (hr₁_pos : 0 < r₁)
    (hm_lt : m < r₁ / 2) (hr₁_le : r₁ ≤ z₀) :
    T_int lp z₀ m 1 ≤ r₁ ^ (7 / 4 : ℝ) * T_int lp z₀ m 0 +
      z₀ * (2 / (Real.sqrt (ib.c_F / 512) * (r₁ / 2) * Real.sqrt (r₁ ^ (9 / 4 : ℝ)))) := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmz₀ : m < z₀ := hm_lt.trans_le ((half_lt_self hr₁_pos).le.trans hr₁_le)
  have hr₁_le1 : r₁ ≤ 1 := hr₁_le.trans hz₀_le1
  have hm_r₁ : m ≤ r₁ := (hm_lt.trans (half_lt_self hr₁_pos)).le
  have hi1 := T_int_integrable ib ham hmz₀ 1
  have hi0 := T_int_integrable ib ham hmz₀ 0
  have hmem : r₁ ∈ Set.uIcc m z₀ := Set.mem_uIcc.2 (Or.inl ⟨hm_r₁, hr₁_le⟩)
  have hi1_L := hi1.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem)
  have hi1_R := hi1.mono_set (Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc)
  have hi0_L := hi0.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem)
  have hi0_R := hi0.mono_set (Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc)
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals hi1_L hi1_R
  have hsp0 := intervalIntegral.integral_add_adjacent_intervals hi0_L hi0_R
  have h0R_nn : 0 ≤ ∫ z in r₁..z₀, z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) :=
    intervalIntegral.integral_nonneg hr₁_le fun z hz => by
      simp only [mul_zero, Real.rpow_zero, one_mul]
      exact inv_vSum_nonneg_on ib ham (hm_r₁.trans hz.1) hz.2
  have hL_bd : ∫ z in m..r₁, z ^ (lp.k * (1 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) ≤
      r₁ ^ (7 / 4 : ℝ) * T_int lp z₀ m 0 := by
    have hpt : ∀ z ∈ Set.Icc m r₁,
        z ^ (lp.k * (1 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) ≤
          r₁ ^ (7 / 4 : ℝ) * (z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m)) := by
      intro z hz
      simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, Real.rpow_zero, one_mul]
      have hz_pos : 0 < z := hm_pos.trans_le hz.1
      have hpow : z ^ lp.k ≤ r₁ ^ (7 / 4 : ℝ) :=
        (Real.rpow_le_rpow hz_pos.le hz.2 lp.hk_pos.le).trans
          (Real.rpow_le_rpow_of_exponent_ge hr₁_pos hr₁_le1 ib.hk_lo)
      exact mul_le_mul_of_nonneg_right hpow (inv_vSum_nonneg_on ib ham hz.1 (hz.2.trans hr₁_le))
    calc ∫ z in m..r₁, z ^ (lp.k * (1 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m)
        ≤ ∫ z in m..r₁, r₁ ^ (7 / 4 : ℝ) * (z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m)) :=
          intervalIntegral.integral_mono_on hm_r₁ (by simpa only [Int.cast_one] using hi1_L) (by simpa only [Int.cast_zero] using hi0_L.const_mul _) hpt
      _ = r₁ ^ (7 / 4 : ℝ) * ∫ z in m..r₁, z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ r₁ ^ (7 / 4 : ℝ) * T_int lp z₀ m 0 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr₁_pos.le _)
          dsimp [T_int]; simp only [Int.cast_zero] at hsp0 ⊢; linarith [hsp0, h0R_nn]
  let M_tail : ℝ := 2 / (Real.sqrt (ib.c_F / 512) * (r₁ / 2) * Real.sqrt (r₁ ^ (9 / 4 : ℝ)))
  have hrt_pos : 0 < Real.sqrt (r₁ ^ (9 / 4 : ℝ)) := Real.sqrt_pos.2 (Real.rpow_pos_of_pos hr₁_pos _)
  have hcF_rt_pos : 0 < Real.sqrt (ib.c_F / 512) := Real.sqrt_pos.2 (div_pos ib.hcF_pos (by norm_num))
  have hden_pos : 0 < Real.sqrt (ib.c_F / 512) * (r₁ / 2) * Real.sqrt (r₁ ^ (9 / 4 : ℝ)) :=
    mul_pos (mul_pos hcF_rt_pos (half_pos hr₁_pos)) hrt_pos
  have hR_bd : ∫ z in r₁..z₀, z ^ (lp.k * (1 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) ≤ z₀ * M_tail := by
    have hpt : ∀ z ∈ Set.Icc r₁ z₀,
        z ^ (lp.k * (1 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) ≤ M_tail := fun z hz => by
      simp only [mul_one]
      have hmz_lt : m < z := (hm_lt.trans (half_lt_self hr₁_pos)).trans_le hz.1
      have hz_pos : 0 < z := hm_pos.trans hmz_lt
      have hz_le1 : z ≤ 1 := hz.2.trans hz₀_le1
      have hpow_le1 : z ^ lp.k ≤ 1 := Real.rpow_le_one hz_pos.le hz_le1 lp.hk_pos.le
      have hzm : r₁ / 2 ≤ z - m := by linarith [hz.1, hm_lt]
      have hza : r₁ / 2 ≤ z - a := by linarith [hzm, ham]
      have hprod : (r₁ / 2) * (r₁ / 2) ≤ (z - m) * (z - a) :=
        mul_le_mul hzm hza (by linarith) (sub_nonneg.2 hmz_lt.le)
      have hrt1 : r₁ / 2 ≤ Real.sqrt ((z - m) * (z - a)) := by
        calc r₁ / 2 = Real.sqrt ((r₁ / 2) * (r₁ / 2)) := by rw [← sq, Real.sqrt_sq (by linarith)]
          _ ≤ Real.sqrt ((z - m) * (z - a)) := Real.sqrt_le_sqrt hprod
      have hω_lo : Real.sqrt (r₁ ^ (9 / 4 : ℝ)) ≤ omega lp z := by
        dsimp [omega]
        apply Real.sqrt_le_sqrt
        have h1 : r₁ ^ (9 / 4 : ℝ) ≤ r₁ ^ lp.k :=
          Real.rpow_le_rpow_of_exponent_ge hr₁_pos hr₁_le1 ib.hk_hi
        have h2 : r₁ ^ lp.k ≤ z ^ lp.k := Real.rpow_le_rpow hr₁_pos.le hz.1 lp.hk_pos.le
        linarith [lp.hσ_pos]
      have hv_bd : ∀ {σ_s : ℝ}, σ_s = 1 ∨ σ_s = -1 →
          Real.sqrt (ib.c_F / 512) * (r₁ / 2) * Real.sqrt (r₁ ^ (9 / 4 : ℝ)) ≤ vBranch lp σ_s z m := by
        intro σ_s hσs
        have h1 := (vBranch_asymptotic ib hσs ham hmz_lt hz.2).1
        have h2 := mul_le_mul_of_nonneg_left hrt1 hcF_rt_pos.le
        have h3 := mul_le_mul h2 hω_lo hrt_pos.le (mul_nonneg hcF_rt_pos.le (Real.sqrt_nonneg _))
        exact h3.trans h1
      have hp1 : 1 / vPos lp z m ≤ 1 / (Real.sqrt (ib.c_F / 512) * (r₁ / 2) * Real.sqrt (r₁ ^ (9 / 4 : ℝ))) :=
        div_le_div_of_nonneg_left zero_le_one hden_pos (hv_bd (Or.inl rfl))
      have hn1 : 1 / vNeg lp z m ≤ 1 / (Real.sqrt (ib.c_F / 512) * (r₁ / 2) * Real.sqrt (r₁ ^ (9 / 4 : ℝ))) :=
        div_le_div_of_nonneg_left zero_le_one hden_pos (hv_bd (Or.inr rfl))
      have hsum_hi : 1 / vPos lp z m + 1 / vNeg lp z m ≤ M_tail := by
        dsimp [M_tail]
        linarith [add_le_add hp1 hn1, show 1 / (Real.sqrt (ib.c_F / 512) * (r₁ / 2) * Real.sqrt (r₁ ^ (9 / 4 : ℝ))) +
          1 / (Real.sqrt (ib.c_F / 512) * (r₁ / 2) * Real.sqrt (r₁ ^ (9 / 4 : ℝ))) =
          2 / (Real.sqrt (ib.c_F / 512) * (r₁ / 2) * Real.sqrt (r₁ ^ (9 / 4 : ℝ))) by ring]
      exact (mul_le_mul_of_nonneg_right hpow_le1 (inv_vSum_nonneg_on ib ham hmz_lt.le hz.2)).trans
        ((one_mul _).le.trans hsum_hi)
    calc ∫ z in r₁..z₀, z ^ (lp.k * (1 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m)
        ≤ ∫ _ in r₁..z₀, M_tail := intervalIntegral.integral_mono_on hr₁_le (by simpa only [Int.cast_one] using hi1_R) intervalIntegrable_const hpt
      _ = (z₀ - r₁) * M_tail := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ z₀ * M_tail := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg two_pos.le hden_pos.le)
  dsimp [T_int]
  simp only [Int.cast_one, mul_one] at hsp1 hL_bd hR_bd ⊢
  exact hsp1.symm.trans_le (add_le_add hL_bd hR_bd)

lemma omega_three_mul_le {lp : LienardParams} {m : ℝ} (ib_hi : lp.k ≤ 9 / 4) (hm_pos : 0 < m) :
    omega lp (3 * m) ≤ 6 * omega lp m := by
  have h3pow : (3 : ℝ) ^ lp.k ≤ 27 := by
    have h1 : (3 : ℝ) ^ lp.k ≤ (3 : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [show (3 : ℝ) ^ (3 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_cast] at h1
    linarith
  have hmul : (3 * m) ^ lp.k ≤ 27 * m ^ lp.k := by
    rw [Real.mul_rpow (by norm_num) hm_pos.le]
    exact mul_le_mul_of_nonneg_right h3pow (Real.rpow_nonneg hm_pos.le _)
  have hsq : lp.σ + (3 * m) ^ lp.k ≤ 36 * (lp.σ + m ^ lp.k) := by
    linarith [lp.hσ_pos, Real.rpow_nonneg hm_pos.le lp.k]
  calc omega lp (3 * m) = Real.sqrt (lp.σ + (3 * m) ^ lp.k) := rfl
    _ ≤ Real.sqrt (36 * (lp.σ + m ^ lp.k)) := Real.sqrt_le_sqrt hsq
    _ = 6 * omega lp m := by
        rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt 36 = 6 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        rfl

lemma T_int_zero_log_lower {lp : LienardParams} {a z₀ m : ℝ}
    (ib : InnerBounds lp a z₀) (hσ_le1 : lp.σ ≤ 1) (hz₀_le1 : z₀ ≤ 1)
    (ham : a < m) (h2m : 2 * m ≤ z₀) :
    (2 / Real.sqrt (6 * ib.C_F)) * Real.log (z₀ / (2 * m)) ≤ T_int lp z₀ m 0 := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hz₀_pos : 0 < z₀ := by linarith
  have hmz₀ : m < z₀ := by linarith
  have h2m_le : m ≤ 2 * m := by linarith
  have hi0 := T_int_integrable ib ham hmz₀ 0
  have hmem : 2 * m ∈ Set.uIcc m z₀ := Set.mem_uIcc.2 (Or.inl ⟨h2m_le, h2m⟩)
  have hi0_L := hi0.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem)
  have hi0_R := hi0.mono_set (Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc)
  have hsp0 := intervalIntegral.integral_add_adjacent_intervals hi0_L hi0_R
  have hnnL : 0 ≤ ∫ z in m..(2 * m),
      z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) :=
    intervalIntegral.integral_nonneg h2m_le fun z hz => by
      simp only [mul_zero, Real.rpow_zero, one_mul]
      exact inv_vSum_nonneg_on ib ham hz.1 (hz.2.trans h2m)
  have hCF_pos : 0 < Real.sqrt (6 * ib.C_F) := Real.sqrt_pos.2 (by linarith [ib.hCF_pos])
  have hinv_int : IntervalIntegrable (fun z : ℝ => (2 / Real.sqrt (6 * ib.C_F)) * z⁻¹)
      volume (2 * m) z₀ := by
    have hc : ContinuousOn (fun z : ℝ => z⁻¹) (Set.Icc (2 * m) z₀) :=
      continuousOn_inv₀.mono fun z hz => (lt_of_lt_of_le (by linarith) hz.1).ne'
    exact (hc.intervalIntegrable_of_Icc h2m).const_mul _
  have hpt : ∀ z ∈ Set.Icc (2 * m) z₀,
      (2 / Real.sqrt (6 * ib.C_F)) * z⁻¹ ≤
        z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) := fun z hz => by
    simp only [mul_zero, Real.rpow_zero, one_mul]
    have hmz_lt : m < z := by linarith [hz.1]
    have hz_pos : 0 < z := hm_pos.trans hmz_lt
    have hω_le : omega lp z ≤ Real.sqrt 2 := by
      dsimp [omega]; apply Real.sqrt_le_sqrt
      linarith [Real.rpow_le_one hz_pos.le (hz.2.trans hz₀_le1) lp.hk_pos.le]
    have hv_bd : ∀ {σ_s : ℝ}, σ_s = 1 ∨ σ_s = -1 →
        vBranch lp σ_s z m ≤ Real.sqrt (6 * ib.C_F) * z := fun {σ_s} hσs => by
      have h1 := vBranch_le_z_omega ib hσs ham hmz_lt hz.2
      have h2 := mul_le_mul_of_nonneg_left hω_le (mul_nonneg (Real.sqrt_nonneg (3 * ib.C_F)) hz_pos.le)
      calc vBranch lp σ_s z m ≤ Real.sqrt (3 * ib.C_F) * z * omega lp z := h1
        _ ≤ Real.sqrt (3 * ib.C_F) * z * Real.sqrt 2 := h2
        _ = (Real.sqrt (3 * ib.C_F) * Real.sqrt 2) * z := by ring
        _ = Real.sqrt ((3 * ib.C_F) * 2) * z := by rw [← Real.sqrt_mul (by linarith [ib.hCF_pos])]
        _ = Real.sqrt (6 * ib.C_F) * z := by rw [show (3 * ib.C_F) * 2 = 6 * ib.C_F by ring]
    have hden_pos : 0 < Real.sqrt (6 * ib.C_F) * z := mul_pos hCF_pos hz_pos
    have hp1 : 1 / (Real.sqrt (6 * ib.C_F) * z) ≤ 1 / vPos lp z m :=
      div_le_div_of_nonneg_left zero_le_one (vBranch_pos ib (Or.inl rfl) ham hmz_lt hz.2) (hv_bd (Or.inl rfl))
    have hn1 : 1 / (Real.sqrt (6 * ib.C_F) * z) ≤ 1 / vNeg lp z m :=
      div_le_div_of_nonneg_left zero_le_one (vBranch_pos ib (Or.inr rfl) ham hmz_lt hz.2) (hv_bd (Or.inr rfl))
    have heq : 1 / (Real.sqrt (6 * ib.C_F) * z) + 1 / (Real.sqrt (6 * ib.C_F) * z) =
        (2 / Real.sqrt (6 * ib.C_F)) * z⁻¹ := by
      rw [← add_div, one_add_one_eq_two]
      field_simp [hCF_pos.ne', hz_pos.ne']
    linarith [add_le_add hp1 hn1, heq]
  have hR_lo : (2 / Real.sqrt (6 * ib.C_F)) * Real.log (z₀ / (2 * m)) ≤
      ∫ z in (2 * m)..z₀,
        z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) := by
    calc (2 / Real.sqrt (6 * ib.C_F)) * Real.log (z₀ / (2 * m))
        = ∫ z in (2 * m)..z₀, (2 / Real.sqrt (6 * ib.C_F)) * z⁻¹ := by
            rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by linarith) hz₀_pos]
      _ ≤ ∫ z in (2 * m)..z₀,
            z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) :=
            intervalIntegral.integral_mono_on h2m hinv_int (by simpa only [Int.cast_zero] using hi0_R) hpt
  dsimp [T_int]; linarith [hsp0, hnnL, hR_lo]

lemma T_int_neg1_lower {lp : LienardParams} {a z₀ m : ℝ}
    (ib : InnerBounds lp a z₀) (ham : a < m) (h3m : 3 * m ≤ z₀) :
    2 / (486 * Real.sqrt (3 * ib.C_F) * m ^ lp.k * omega lp m) ≤ T_int lp z₀ m (-1) := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmz₀ : m < z₀ := by linarith
  have h2m : m ≤ 2 * m := by linarith
  have h2m_3m : 2 * m ≤ 3 * m := by linarith
  have hint := T_int_integrable ib ham hmz₀ (-1)
  have hmem2 : 2 * m ∈ Set.uIcc m z₀ := Set.mem_uIcc.2 (Or.inl ⟨h2m, h2m_3m.trans h3m⟩)
  have hmem3 : 3 * m ∈ Set.uIcc m z₀ := Set.mem_uIcc.2 (Or.inl ⟨h2m.trans h2m_3m, h3m⟩)
  have hi1 := hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem2)
  have hi2 := hint.mono_set (Set.uIcc_subset_uIcc hmem2 hmem3)
  have hi3 := hint.mono_set (Set.uIcc_subset_uIcc hmem3 Set.right_mem_uIcc)
  have hi23 := hint.mono_set (Set.uIcc_subset_uIcc hmem2 Set.right_mem_uIcc)
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi23
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals hi2 hi3
  have hnn1 : 0 ≤ ∫ z in m..(2 * m), z ^ (lp.k * (-1 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) :=
    intervalIntegral.integral_nonneg h2m fun z hz =>
      mul_nonneg (Real.rpow_nonneg (hm_pos.trans_le hz.1).le _)
        (inv_vSum_nonneg_on ib ham hz.1 (hz.2.trans (h2m_3m.trans h3m)))
  have hnn3 : 0 ≤ ∫ z in (3 * m)..z₀, z ^ (lp.k * (-1 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) :=
    intervalIntegral.integral_nonneg h3m fun z hz =>
      mul_nonneg (Real.rpow_nonneg (hm_pos.trans_le ((h2m.trans h2m_3m).trans hz.1)).le _)
        (inv_vSum_nonneg_on ib ham ((h2m.trans h2m_3m).trans hz.1) hz.2)
  have hω_3m_pos : 0 < omega lp (3 * m) := omega_pos_of_pos (by linarith)
  have hω_m_pos : 0 < omega lp m := omega_pos_of_pos hm_pos
  have h3mk_pos : 0 < (3 * m) ^ lp.k := Real.rpow_pos_of_pos (by linarith) _
  have hC_pos : 0 < Real.sqrt (3 * ib.C_F) := Real.sqrt_pos.2 (by linarith [ib.hCF_pos])
  let c_pt : ℝ := (3 * m) ^ (-lp.k) * (2 / (Real.sqrt (3 * ib.C_F) * (3 * m) * omega lp (3 * m)))
  have hmid_lo : m * c_pt ≤
      ∫ z in (2 * m)..(3 * m), z ^ (lp.k * (-1 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) := by
    have hpt : ∀ z ∈ Set.Icc (2 * m) (3 * m),
        c_pt ≤ z ^ (lp.k * (-1 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) := fun z hz => by
      have hz_pos : 0 < z := by linarith [hz.1]
      have hmz_lt : m < z := by linarith [hz.1]
      have hzz₀ : z ≤ z₀ := hz.2.trans h3m
      have hpow_lo : (3 * m) ^ (-lp.k) ≤ z ^ (lp.k * (-1 : ℝ)) := by
        rw [show lp.k * (-1 : ℝ) = -lp.k by ring]
        exact Real.rpow_le_rpow_of_nonpos hz_pos hz.2 (by linarith [lp.hk_pos])
      have hv_bd : ∀ {σ_s : ℝ}, σ_s = 1 ∨ σ_s = -1 →
          vBranch lp σ_s z m ≤ Real.sqrt (3 * ib.C_F) * (3 * m) * omega lp (3 * m) := fun {σ_s} hσs => by
        have h1 := vBranch_le_z_omega ib hσs ham hmz_lt hzz₀
        have h2 := mul_le_mul_of_nonneg_left hz.2 hC_pos.le
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (lp.σ + z ^ lp.k))
        have h4 := mul_le_mul_of_nonneg_left (omega_mono (lp := lp) hz_pos.le hz.2)
          (mul_nonneg hC_pos.le (by linarith : (0 : ℝ) ≤ 3 * m))
        exact h1.trans (h3.trans h4)
      have hp1 : 1 / (Real.sqrt (3 * ib.C_F) * (3 * m) * omega lp (3 * m)) ≤ 1 / vPos lp z m :=
        div_le_div_of_nonneg_left zero_le_one (vBranch_pos ib (Or.inl rfl) ham hmz_lt hzz₀) (hv_bd (Or.inl rfl))
      have hn1 : 1 / (Real.sqrt (3 * ib.C_F) * (3 * m) * omega lp (3 * m)) ≤ 1 / vNeg lp z m :=
        div_le_div_of_nonneg_left zero_le_one (vBranch_pos ib (Or.inr rfl) ham hmz_lt hzz₀) (hv_bd (Or.inr rfl))
      have hsum_lo : 2 / (Real.sqrt (3 * ib.C_F) * (3 * m) * omega lp (3 * m)) ≤
          1 / vPos lp z m + 1 / vNeg lp z m := by
        linarith [add_le_add hp1 hn1, show 1 / (Real.sqrt (3 * ib.C_F) * (3 * m) * omega lp (3 * m)) +
          1 / (Real.sqrt (3 * ib.C_F) * (3 * m) * omega lp (3 * m)) =
          2 / (Real.sqrt (3 * ib.C_F) * (3 * m) * omega lp (3 * m)) by ring]
      exact mul_le_mul hpow_lo hsum_lo
        (div_nonneg two_pos.le (mul_pos (mul_pos hC_pos (by linarith)) hω_3m_pos).le)
        (Real.rpow_nonneg (by linarith) _)
    calc m * c_pt = (3 * m - 2 * m) * c_pt := by ring
      _ = ∫ _ in (2 * m)..(3 * m), c_pt := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ z in (2 * m)..(3 * m), z ^ (lp.k * (-1 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) :=
          intervalIntegral.integral_mono_on h2m_3m intervalIntegrable_const (by simpa only [Int.cast_neg, Int.cast_one] using hi2) hpt
  have h3pow : (3 : ℝ) ^ lp.k ≤ 27 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (by linarith [ib.hk_hi] : lp.k ≤ (3 : ℝ))
    have h3nat : (3 : ℝ) ^ (3 : ℝ) = (27 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    linarith
  have hω_le := omega_three_mul_le ib.hk_hi hm_pos
  have hden_le : 3 ^ lp.k * 3 * (6 * omega lp m) ≤ 486 * omega lp m := by
    nlinarith [hω_m_pos.le, h3pow]
  have h_eq1 : m * c_pt = 2 / (Real.sqrt (3 * ib.C_F) * (3 ^ lp.k * 3) * m ^ lp.k * omega lp (3 * m)) := by
    dsimp [c_pt]
    rw [Real.rpow_neg (by linarith), Real.mul_rpow (by norm_num) hm_pos.le]
    field_simp [hm_pos.ne', (Real.rpow_pos_of_pos hm_pos lp.k).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) lp.k).ne', hC_pos.ne', hω_3m_pos.ne']
  have h_lo_final : 2 / (486 * Real.sqrt (3 * ib.C_F) * m ^ lp.k * omega lp m) ≤ m * c_pt := by
    rw [h_eq1]
    have hpos_den : 0 < Real.sqrt (3 * ib.C_F) * (3 ^ lp.k * 3) * m ^ lp.k * omega lp (3 * m) :=
      mul_pos (mul_pos (mul_pos hC_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) lp.k) (by norm_num)))
        (Real.rpow_pos_of_pos hm_pos lp.k)) hω_3m_pos
    refine div_le_div_of_nonneg_left two_pos.le hpos_den ?_
    have h1 : Real.sqrt (3 * ib.C_F) * (3 ^ lp.k * 3) * m ^ lp.k * omega lp (3 * m) ≤
        Real.sqrt (3 * ib.C_F) * (3 ^ lp.k * 3) * m ^ lp.k * (6 * omega lp m) :=
      mul_le_mul_of_nonneg_left hω_le (by positivity)
    have h2 : Real.sqrt (3 * ib.C_F) * (3 ^ lp.k * 3) * m ^ lp.k * (6 * omega lp m) ≤
        Real.sqrt (3 * ib.C_F) * 486 * m ^ lp.k * omega lp m := by
      have hm_nn : 0 ≤ Real.sqrt (3 * ib.C_F) * m ^ lp.k :=
        mul_nonneg hC_pos.le (Real.rpow_nonneg hm_pos.le _)
      have : Real.sqrt (3 * ib.C_F) * (3 ^ lp.k * 3) * m ^ lp.k * (6 * omega lp m) =
          (Real.sqrt (3 * ib.C_F) * m ^ lp.k) * (3 ^ lp.k * 3 * (6 * omega lp m)) := by ring
      have this2 : Real.sqrt (3 * ib.C_F) * 486 * m ^ lp.k * omega lp m =
          (Real.sqrt (3 * ib.C_F) * m ^ lp.k) * (486 * omega lp m) := by ring
      rw [this, this2]
      exact mul_le_mul_of_nonneg_left hden_le hm_nn
    linarith [h1, h2]
  dsimp [T_int]
  linarith [hsp1, hsp2, hnn1, hnn3, hmid_lo, h_lo_final]

lemma T_int_zero_le_neg1 {lp : LienardParams} {a z₀ m : ℝ}
    (ib : InnerBounds lp a z₀) (hz₀_le1 : z₀ ≤ 1) (ham : a < m) (h3m : 3 * m ≤ z₀) :
    T_int lp z₀ m 0 ≤ (2 * m) ^ lp.k * T_int lp z₀ m (-1) +
      (4 / (Real.sqrt (ib.c_F / 512) * omega lp m)) * Real.log (z₀ / (2 * m)) := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmz₀ : m < z₀ := by linarith
  have h2m : m ≤ 2 * m := by linarith
  have h2m_z0 : 2 * m ≤ z₀ := by linarith
  have hi0 := T_int_integrable ib ham hmz₀ 0
  have hin := T_int_integrable ib ham hmz₀ (-1)
  have hmem : 2 * m ∈ Set.uIcc m z₀ := Set.mem_uIcc.2 (Or.inl ⟨h2m, h2m_z0⟩)
  have hi0_L := hi0.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem)
  have hi0_R := hi0.mono_set (Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc)
  have hin_L := hin.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem)
  have hin_R := hin.mono_set (Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc)
  have hsp0 := intervalIntegral.integral_add_adjacent_intervals hi0_L hi0_R
  have hspn := intervalIntegral.integral_add_adjacent_intervals hin_L hin_R
  have hinR_nn : 0 ≤ ∫ z in (2 * m)..z₀, z ^ (lp.k * (-1 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) :=
    intervalIntegral.integral_nonneg h2m_z0 fun z hz =>
      mul_nonneg (Real.rpow_nonneg (by linarith [hz.1]) _)
        (inv_vSum_nonneg_on ib ham (h2m.trans hz.1) hz.2)
  have hL_bd : ∫ z in m..(2 * m), z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) ≤
      (2 * m) ^ lp.k * T_int lp z₀ m (-1) := by
    have hpt : ∀ z ∈ Set.Icc m (2 * m),
        z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) ≤
          (2 * m) ^ lp.k * (z ^ (lp.k * (-1 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m)) := by
      intro z hz
      simp only [mul_zero, Real.rpow_zero, one_mul]
      have hz_pos : 0 < z := hm_pos.trans_le hz.1
      have hzk_pos : 0 < z ^ lp.k := Real.rpow_pos_of_pos hz_pos lp.k
      have hpow : z ^ lp.k ≤ (2 * m) ^ lp.k :=
        Real.rpow_le_rpow hz_pos.le hz.2 lp.hk_pos.le
      have h1 : 1 ≤ (2 * m) ^ lp.k * z ^ (lp.k * (-1 : ℝ)) := by
        rw [show lp.k * (-1 : ℝ) = -lp.k by ring, Real.rpow_neg hz_pos.le]
        calc 1 = z ^ lp.k * (z ^ lp.k)⁻¹ := (mul_inv_cancel₀ hzk_pos.ne').symm
          _ ≤ (2 * m) ^ lp.k * (z ^ lp.k)⁻¹ :=
              mul_le_mul_of_nonneg_right hpow (inv_nonneg.2 hzk_pos.le)
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_vSum_nonneg_on ib ham hz.1 (hz.2.trans h2m_z0))
      linarith [show (2 * m) ^ lp.k * z ^ (lp.k * (-1 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) =
        (2 * m) ^ lp.k * (z ^ (lp.k * (-1 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m)) by ring]
    calc ∫ z in m..(2 * m), z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m)
        ≤ ∫ z in m..(2 * m), (2 * m) ^ lp.k * (z ^ (lp.k * (-1 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m)) :=
          intervalIntegral.integral_mono_on h2m (by simpa only [Int.cast_zero] using hi0_L) (by simpa only [Int.cast_neg, Int.cast_one] using hin_L.const_mul _) hpt
      _ = (2 * m) ^ lp.k * ∫ z in m..(2 * m), z ^ (lp.k * (-1 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (2 * m) ^ lp.k * T_int lp z₀ m (-1) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) _)
          dsimp [T_int]; simp only [Int.cast_neg, Int.cast_one] at hspn ⊢; linarith [hspn, hinR_nn]
  have hω_m_pos : 0 < omega lp m := omega_pos_of_pos hm_pos
  have hcF_rt_pos : 0 < Real.sqrt (ib.c_F / 512) := Real.sqrt_pos.2 (div_pos ib.hcF_pos (by norm_num))
  have hcoeff_pos : 0 < 4 / (Real.sqrt (ib.c_F / 512) * omega lp m) :=
    div_pos (by norm_num) (mul_pos hcF_rt_pos hω_m_pos)
  have hR_bd : ∫ z in (2 * m)..z₀, z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) ≤
      (4 / (Real.sqrt (ib.c_F / 512) * omega lp m)) * Real.log (z₀ / (2 * m)) := by
    have hinv_int : IntervalIntegrable (fun z : ℝ => (4 / (Real.sqrt (ib.c_F / 512) * omega lp m)) * z⁻¹)
        volume (2 * m) z₀ := by
      have hcont : ContinuousOn (fun z : ℝ => z⁻¹) (Set.Icc (2 * m) z₀) :=
        continuousOn_inv₀.mono fun z hz => (lt_of_lt_of_le (by linarith) hz.1).ne'
      exact (hcont.intervalIntegrable_of_Icc h2m_z0).const_mul _
    have hpt : ∀ z ∈ Set.Icc (2 * m) z₀,
        z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m) ≤
          (4 / (Real.sqrt (ib.c_F / 512) * omega lp m)) * z⁻¹ := fun z hz => by
      simp only [mul_zero, Real.rpow_zero, one_mul]
      have hz_pos : 0 < z := by linarith [hz.1]
      have hω_lo : omega lp m ≤ omega lp z := omega_mono hm_pos.le (by linarith [hz.1])
      have hv_bd : ∀ {σ_s : ℝ}, σ_s = 1 ∨ σ_s = -1 →
          (Real.sqrt (ib.c_F / 512) / 2) * z * omega lp m ≤ vBranch lp σ_s z m := fun {σ_s} hσs => by
        have h1 := vBranch_ge_half_z_omega ib hσs ham hz.1 hz.2
        have h2 := mul_le_mul_of_nonneg_left hω_lo (mul_nonneg (half_pos hcF_rt_pos).le hz_pos.le)
        exact h2.trans h1
      have hden_pos : 0 < (Real.sqrt (ib.c_F / 512) / 2) * z * omega lp m :=
        mul_pos (mul_pos (half_pos hcF_rt_pos) hz_pos) hω_m_pos
      have hp1 : 1 / vPos lp z m ≤ 1 / ((Real.sqrt (ib.c_F / 512) / 2) * z * omega lp m) :=
        div_le_div_of_nonneg_left zero_le_one hden_pos (hv_bd (Or.inl rfl))
      have hn1 : 1 / vNeg lp z m ≤ 1 / ((Real.sqrt (ib.c_F / 512) / 2) * z * omega lp m) :=
        div_le_div_of_nonneg_left zero_le_one hden_pos (hv_bd (Or.inr rfl))
      have heq : 1 / ((Real.sqrt (ib.c_F / 512) / 2) * z * omega lp m) +
          1 / ((Real.sqrt (ib.c_F / 512) / 2) * z * omega lp m) =
          (4 / (Real.sqrt (ib.c_F / 512) * omega lp m)) * z⁻¹ := by
        field_simp [hcF_rt_pos.ne', hω_m_pos.ne', hz_pos.ne']; ring
      linarith [add_le_add hp1 hn1, heq]
    calc ∫ z in (2 * m)..z₀, z ^ (lp.k * (0 : ℝ)) * (1 / vPos lp z m + 1 / vNeg lp z m)
        ≤ ∫ z in (2 * m)..z₀, (4 / (Real.sqrt (ib.c_F / 512) * omega lp m)) * z⁻¹ :=
          intervalIntegral.integral_mono_on h2m_z0 (by simpa only [Int.cast_zero] using hi0_R) hinv_int hpt
      _ = (4 / (Real.sqrt (ib.c_F / 512) * omega lp m)) * Real.log (z₀ / (2 * m)) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by linarith) (hm_pos.trans hmz₀)]
  dsimp [T_int]
  simp only [Int.cast_zero, mul_zero, Real.rpow_zero, one_mul] at hsp0 hL_bd hR_bd ⊢
  exact hsp0.symm.trans_le (add_le_add hL_bd hR_bd)

lemma T_int_ratio_bound {lp : LienardParams} {a z₀ m : ℝ}
    (ib : InnerBounds lp a z₀) (hz₀_le1 : z₀ ≤ 1) (ham : a < m) (h3m : 3 * m ≤ z₀) :
    let C_rat := 2 ^ (9 / 4 : ℝ) +
      4 * 486 * Real.sqrt (3 * ib.C_F) / Real.sqrt (ib.c_F / 512) * (2 * Real.sqrt (z₀ / 2))
    let C_inv := 486 * Real.sqrt (3 * ib.C_F) * omega lp z₀ / 2
    T_int lp z₀ m 0 / T_int lp z₀ m (-1) ≤ C_rat * m ^ (5 / 4 : ℝ) ∧
    1 / T_int lp z₀ m (-1) ≤ C_inv * m ^ (7 / 4 : ℝ) := by
  dsimp only
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmz₀ : m < z₀ := by linarith
  have hm_le1 : m ≤ 1 := hmz₀.le.trans hz₀_le1
  have hTn_pos : 0 < T_int lp z₀ m (-1) := T_int_pos ib ham hmz₀ (-1)
  have hTn_lo := T_int_neg1_lower ib ham h3m
  have hT0_le := T_int_zero_le_neg1 ib hz₀_le1 ham h3m
  have hω_m_pos : 0 < omega lp m := omega_pos_of_pos hm_pos
  have hC_pos : 0 < Real.sqrt (3 * ib.C_F) := Real.sqrt_pos.2 (by linarith [ib.hCF_pos])
  have hcF_rt_pos : 0 < Real.sqrt (ib.c_F / 512) := Real.sqrt_pos.2 (div_pos ib.hcF_pos (by norm_num))
  have hmk_le : m ^ lp.k ≤ m ^ (7 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hm_pos hm_le1 ib.hk_lo
  have h2m_pow : (2 * m) ^ lp.k ≤ 2 ^ (9 / 4 : ℝ) * m ^ (5 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hm_pos.le]
    have h2 : (2 : ℝ) ^ lp.k ≤ 2 ^ (9 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) ib.hk_hi
    have hm54 : m ^ lp.k ≤ m ^ (5 / 4 : ℝ) :=
      hmk_le.trans (Real.rpow_le_rpow_of_exponent_ge hm_pos hm_le1 (by norm_num))
    exact mul_le_mul h2 hm54 (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg (by norm_num) _)
  have hinv_Tn : 1 / T_int lp z₀ m (-1) ≤ (486 * Real.sqrt (3 * ib.C_F) * m ^ lp.k * omega lp m) / 2 := by
    have h1 := div_le_div_of_nonneg_left zero_le_one
      (div_pos two_pos (by positivity)) hTn_lo
    simpa [one_div_div] using h1
  have hlog_bd : Real.log (z₀ / (2 * m)) ≤ 2 * Real.sqrt (z₀ / 2) * m ^ (-(1 / 2 : ℝ)) := by
    have hz2m_pos : 0 < z₀ / (2 * m) := div_pos (hm_pos.trans hmz₀) (by linarith)
    let t := Real.sqrt (z₀ / (2 * m))
    have ht_pos : 0 < t := Real.sqrt_pos.2 hz2m_pos
    have hsq_t : t ^ 2 = z₀ / (2 * m) := Real.sq_sqrt hz2m_pos.le
    have hlog_eq : Real.log (z₀ / (2 * m)) = 2 * Real.log t := by
      rw [← hsq_t, Real.log_pow]; ring
    have hlog_t : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht_pos]
    have ht_eq : t = Real.sqrt (z₀ / 2) * m ^ (-(1 / 2 : ℝ)) := by
      dsimp [t]
      rw [show z₀ / (2 * m) = (z₀ / 2) * m⁻¹ by ring, Real.sqrt_mul (by linarith),
        Real.sqrt_inv, Real.sqrt_eq_rpow m, ← Real.rpow_neg hm_pos.le, one_div]
    have h2 := mul_le_mul_of_nonneg_left hlog_t two_pos.le
    rw [← hlog_eq] at h2
    calc Real.log (z₀ / (2 * m)) ≤ 2 * t := h2
      _ = 2 * Real.sqrt (z₀ / 2) * m ^ (-(1 / 2 : ℝ)) := by rw [ht_eq]; ring
  have h_rat : T_int lp z₀ m 0 / T_int lp z₀ m (-1) ≤
      (2 ^ (9 / 4 : ℝ) +
        4 * 486 * Real.sqrt (3 * ib.C_F) / Real.sqrt (ib.c_F / 512) * (2 * Real.sqrt (z₀ / 2))) *
      m ^ (5 / 4 : ℝ) := by
    have h1 : T_int lp z₀ m 0 / T_int lp z₀ m (-1) ≤
        (2 * m) ^ lp.k +
          (4 / (Real.sqrt (ib.c_F / 512) * omega lp m)) * Real.log (z₀ / (2 * m)) * (1 / T_int lp z₀ m (-1)) := by
      rw [div_eq_mul_inv]
      have hmul := mul_le_mul_of_nonneg_right hT0_le (inv_nonneg.2 hTn_pos.le)
      calc T_int lp z₀ m 0 * (T_int lp z₀ m (-1))⁻¹
          ≤ ((2 * m) ^ lp.k * T_int lp z₀ m (-1) +
              (4 / (Real.sqrt (ib.c_F / 512) * omega lp m)) * Real.log (z₀ / (2 * m))) *
              (T_int lp z₀ m (-1))⁻¹ := hmul
        _ = (2 * m) ^ lp.k +
              (4 / (Real.sqrt (ib.c_F / 512) * omega lp m)) * Real.log (z₀ / (2 * m)) *
              (1 / T_int lp z₀ m (-1)) := by
            field_simp [hTn_pos.ne']
    have hlog_nn : 0 ≤ Real.log (z₀ / (2 * m)) :=
      Real.log_nonneg ((one_le_div (by linarith : 0 < 2 * m)).2 (by linarith))
    have hterm2 : (4 / (Real.sqrt (ib.c_F / 512) * omega lp m)) * Real.log (z₀ / (2 * m)) *
        (1 / T_int lp z₀ m (-1)) ≤
        4 * 486 * Real.sqrt (3 * ib.C_F) / Real.sqrt (ib.c_F / 512) *
          (2 * Real.sqrt (z₀ / 2)) * m ^ (5 / 4 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hinv_Tn
        (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg hcF_rt_pos.le hω_m_pos.le)) hlog_nn)
      have heq_cancel : (4 / (Real.sqrt (ib.c_F / 512) * omega lp m)) * Real.log (z₀ / (2 * m)) *
          ((486 * Real.sqrt (3 * ib.C_F) * m ^ lp.k * omega lp m) / 2) =
          (2 * 486 * Real.sqrt (3 * ib.C_F) / Real.sqrt (ib.c_F / 512)) *
            (m ^ lp.k * Real.log (z₀ / (2 * m))) := by
        field_simp [hcF_rt_pos.ne', hω_m_pos.ne']; ring
      have hmk_log : m ^ lp.k * Real.log (z₀ / (2 * m)) ≤
          2 * Real.sqrt (z₀ / 2) * m ^ (5 / 4 : ℝ) := by
        have hmul2 := mul_le_mul_of_nonneg_left hlog_bd (Real.rpow_nonneg hm_pos.le lp.k)
        have hmul3 : m ^ lp.k * (2 * Real.sqrt (z₀ / 2) * m ^ (-(1 / 2 : ℝ))) ≤
            m ^ (7 / 4 : ℝ) * (2 * Real.sqrt (z₀ / 2) * m ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hmk_le (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
            (Real.rpow_nonneg hm_pos.le _))
        have hrpow_id : m ^ (7 / 4 : ℝ) * m ^ (-(1 / 2 : ℝ)) = m ^ (5 / 4 : ℝ) := by
          rw [← Real.rpow_add hm_pos]; norm_num
        calc m ^ lp.k * Real.log (z₀ / (2 * m))
            ≤ m ^ lp.k * (2 * Real.sqrt (z₀ / 2) * m ^ (-(1 / 2 : ℝ))) := hmul2
          _ ≤ m ^ (7 / 4 : ℝ) * (2 * Real.sqrt (z₀ / 2) * m ^ (-(1 / 2 : ℝ))) := hmul3
          _ = 2 * Real.sqrt (z₀ / 2) * (m ^ (7 / 4 : ℝ) * m ^ (-(1 / 2 : ℝ))) := by ring
          _ = 2 * Real.sqrt (z₀ / 2) * m ^ (5 / 4 : ℝ) := by rw [hrpow_id]
      have hconst_le : 2 * 486 * Real.sqrt (3 * ib.C_F) / Real.sqrt (ib.c_F / 512) ≤
          4 * 486 * Real.sqrt (3 * ib.C_F) / Real.sqrt (ib.c_F / 512) := by
        refine div_le_div_of_nonneg_right ?_ hcF_rt_pos.le
        nlinarith [hC_pos]
      calc (4 / (Real.sqrt (ib.c_F / 512) * omega lp m)) * Real.log (z₀ / (2 * m)) *
              (1 / T_int lp z₀ m (-1))
          ≤ (2 * 486 * Real.sqrt (3 * ib.C_F) / Real.sqrt (ib.c_F / 512)) *
              (m ^ lp.k * Real.log (z₀ / (2 * m))) := by linarith [hmul, heq_cancel]
        _ ≤ (4 * 486 * Real.sqrt (3 * ib.C_F) / Real.sqrt (ib.c_F / 512)) *
              (2 * Real.sqrt (z₀ / 2) * m ^ (5 / 4 : ℝ)) :=
            mul_le_mul hconst_le hmk_log (mul_nonneg (Real.rpow_nonneg hm_pos.le _) hlog_nn) (by positivity)
        _ = 4 * 486 * Real.sqrt (3 * ib.C_F) / Real.sqrt (ib.c_F / 512) *
              (2 * Real.sqrt (z₀ / 2)) * m ^ (5 / 4 : ℝ) := by ring
    linarith [h1, h2m_pow, hterm2]
  have h_inv : 1 / T_int lp z₀ m (-1) ≤ (486 * Real.sqrt (3 * ib.C_F) * omega lp z₀ / 2) * m ^ (7 / 4 : ℝ) := by
    have hω_le : omega lp m ≤ omega lp z₀ := omega_mono hm_pos.le hmz₀.le
    calc 1 / T_int lp z₀ m (-1)
        ≤ (486 * Real.sqrt (3 * ib.C_F) * m ^ lp.k * omega lp m) / 2 := hinv_Tn
      _ ≤ (486 * Real.sqrt (3 * ib.C_F) * m ^ (7 / 4 : ℝ) * omega lp z₀) / 2 := by
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hmk_le (by positivity))
            hω_le hω_m_pos.le (by positivity)
      _ = (486 * Real.sqrt (3 * ib.C_F) * omega lp z₀ / 2) * m ^ (7 / 4 : ℝ) := by ring
  exact ⟨h_rat, h_inv⟩

lemma singleOval_v_eq_vBranch {lp : LienardParams} {wr : WellRootData lp}
    {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ) {z₀ : ℝ}
    (hmz₀ : so.m < z₀) (hz₀n : z₀ < so.n) :
    ∀ z ∈ Set.Ioc so.m z₀, so.v_pos z = vPos lp z so.m ∧ so.v_neg z = vNeg lp z so.m := by
  obtain ⟨⟨t_pos, htp_Ioo, htp_eq, _⟩, ⟨t_neg, htn_Ioo, htn_eq, _⟩⟩ :=
    singleOval_times_z₀ so hmz₀ hz₀n
  have harc_pos : IsInnerArc lp 1 so.m z₀ t_pos 1 so.w := by
    refine ⟨htp_Ioo.1, one_pos, so.hw0, htp_eq, fun t _ => ⟨so.hw_pos t, ?_⟩, fun t ht => ?_⟩
    · rw [lienardRHS_lp_eq, one_mul]; exact so.hw_ode t
    · refine ⟨so.hv_pos_top t ⟨ht.1, ht.2.trans_lt htp_Ioo.2⟩, ?_, ?_⟩
      · simpa [so.hw0] using so.hz_mono ⟨le_rfl, so.ht_max_Ioo.1.le⟩
          ⟨ht.1.le, ht.2.trans htp_Ioo.2.le⟩ ht.1
      · simpa [htp_eq] using so.hz_mono.monotoneOn ⟨ht.1.le, ht.2.trans htp_Ioo.2.le⟩
          ⟨htp_Ioo.1.le, htp_Ioo.2.le⟩ ht.2
  let w_rev : ℝ → ℝ × ℝ := fun t => ((so.w (so.T_L - t)).1, -(so.w (so.T_L - t)).2)
  have hw_rev_ode : ∀ t : ℝ, HasDerivAt w_rev
      (lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), -1), w_rev t)) t := by
    intro t
    have hlin : HasDerivAt (fun r : ℝ => so.T_L - r) (-1) t := by
      simpa using (hasDerivAt_const t so.T_L).fun_sub (hasDerivAt_id t)
    have hcomp := (so.hw_ode (so.T_L - t)).scomp t hlin
    have h1 : HasDerivAt (fun r => (so.w (so.T_L - r)).1) (-(so.w (so.T_L - t)).2) t := by
      have hf := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := so.w (so.T_L - t))).comp_hasDerivAt t hcomp
      change HasDerivAt (fun r => (so.w (so.T_L - r)).1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ) (-1 • (so.w (so.T_L - t)).2,
          -1 • (lp.F (so.w (so.T_L - t)).1 + lp.G (so.w (so.T_L - t)).1 * (so.w (so.T_L - t)).2))) t at hf
      exact hf.congr_deriv (by simp)
    have h2 : HasDerivAt (fun r => -(so.w (so.T_L - r)).2)
        (lp.F (so.w (so.T_L - t)).1 + lp.G (so.w (so.T_L - t)).1 * (so.w (so.T_L - t)).2) t := by
      have hd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := so.w (so.T_L - t))).comp_hasDerivAt t hcomp
      exact hd.fun_neg.congr_deriv (by simp)
    refine (h1.prodMk h2).congr_deriv ?_
    rw [lienardRHS_lp_eq]; simp [w_rev]
  have harc_neg : IsInnerArc lp (-1) so.m z₀ (so.T_L - t_neg) 1 w_rev := by
    refine ⟨sub_pos.2 htn_Ioo.2, one_pos, ?_, by simp [w_rev, htn_eq],
      fun t _ => ⟨so.hw_pos (so.T_L - t), hw_rev_ode t⟩, fun t ht => ?_⟩
    · dsimp [w_rev]; rw [sub_zero, ← zero_add so.T_L, so.hw_per 0, so.hw0]; simp
    · have ht_Ioo : so.T_L - t ∈ Set.Ioo so.t_max so.T_L :=
        ⟨by linarith [ht.2, htn_Ioo.1], by linarith [ht.1]⟩
      refine ⟨neg_pos.2 (so.hv_neg_bot _ ht_Ioo), ?_, ?_⟩
      · have hTL : (so.w so.T_L).1 = so.m := by rw [← zero_add so.T_L, so.hw_per 0, so.hw0]
        simpa [w_rev, hTL] using so.hz_anti ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
          ⟨so.ht_max_Ioo.2.le, le_rfl⟩ ht_Ioo.2
      · have h_eq : (w_rev t).1 = (so.w (so.T_L - t)).1 := rfl
        rw [h_eq, ← htn_eq]
        exact so.hz_anti.antitoneOn ⟨htn_Ioo.1.le, htn_Ioo.2.le⟩
          ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩ (by linarith [ht.2])
  have hw_cont : Continuous fun t => (so.w t).1 :=
    continuous_fst.comp (continuous_iff_continuousAt.2 fun t => (so.hw_ode t).continuousAt)
  have hrev_cont : Continuous fun t => (w_rev t).1 :=
    continuous_fst.comp (continuous_iff_continuousAt.2 fun t => (hw_rev_ode t).continuousAt)
  intro z hz
  refine ⟨?_, ?_⟩
  · have hz_mem : z ∈ Set.Ioc (so.w 0).1 (so.w t_pos).1 := by rwa [so.hw0, htp_eq]
    obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc htp_Ioo.1.le hw_cont.continuousOn
      ⟨hz_mem.1.le, hz_mem.2⟩
    have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht_Icc.1 with rfl | hgt
      · exfalso; dsimp only at ht_eq; rw [so.hw0] at ht_eq; linarith [hz.1]
      · exact hgt
    have hgraph := so.hw_graph_top t ⟨ht_Icc.1, ht_Icc.2.trans htp_Ioo.2.le⟩
    have hbranch := innerCurve_v_eq_vBranch harc_pos ⟨ht_pos, ht_Icc.2⟩
    dsimp only at ht_eq
    have hgsnd : (so.w t).2 = so.v_pos (so.w t).1 := congrArg Prod.snd hgraph
    rw [ht_eq] at hgsnd hbranch
    exact hgsnd.symm.trans hbranch
  · have hz_mem : z ∈ Set.Ioc (w_rev 0).1 (w_rev (so.T_L - t_neg)).1 := by
      have hTL : (w_rev 0).1 = so.m := by
        dsimp [w_rev]; rw [sub_zero, ← zero_add so.T_L, so.hw_per 0, so.hw0]
      have htn : (w_rev (so.T_L - t_neg)).1 = z₀ := by dsimp [w_rev]; simp [htn_eq]
      rwa [hTL, htn]
    obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc (sub_pos.2 htn_Ioo.2).le hrev_cont.continuousOn
      ⟨hz_mem.1.le, hz_mem.2⟩
    have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht_Icc.1 with rfl | hgt
      · exfalso
        have hTL : (w_rev 0).1 = so.m := by
          dsimp [w_rev]; rw [sub_zero, ← zero_add so.T_L, so.hw_per 0, so.hw0]
        dsimp only at ht_eq
        rw [hTL] at ht_eq; linarith [hz.1]
      · exact hgt
    have hgraph := so.hw_graph_bot (so.T_L - t)
      ⟨by linarith [ht_Icc.2, htn_Ioo.1], by linarith [ht_Icc.1]⟩
    have hbranch := innerCurve_v_eq_vBranch harc_neg ⟨ht_pos, ht_Icc.2⟩
    have hv_eq : (w_rev t).2 = -(so.w (so.T_L - t)).2 := rfl
    have hgsnd : (so.w (so.T_L - t)).2 = -so.v_neg (so.w (so.T_L - t)).1 := congrArg Prod.snd hgraph
    dsimp only at ht_eq
    have hz_eq' : (so.w (so.T_L - t)).1 = z := ht_eq
    rw [hv_eq, hgsnd, hz_eq'] at hbranch
    rw [neg_neg] at hbranch
    exact hbranch

lemma J_area_neg1_bound {lp : LienardParams} {wr : WellRootData lp}
    {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ) {a z₀ M : ℝ}
    (ib : InnerBounds lp a z₀) (hz₀_le1 : z₀ ≤ 1) (ham : a < so.m)
    (hmz₀ : so.m < z₀) (hz₀n : z₀ < so.n) (hM_nn : 0 ≤ M)
    (hM_bd : ∀ z ∈ Set.Icc z₀ so.n, so.v_pos z ≤ M ∧ so.v_neg z ≤ M) :
    J_area lp wr so (-1) ≤
      8 * Real.sqrt (3 * ib.C_F) * omega lp z₀ * so.m ^ (-1 / 4 : ℝ) +
      (so.n - z₀) * z₀ ^ (-9 / 4 : ℝ) * (2 * M) := by
  have hm_pos : 0 < so.m := so.hm_pos
  have hz₀_pos : 0 < z₀ := hm_pos.trans hmz₀
  have hmn : so.m ≤ so.n := (hmz₀.trans hz₀n).le
  have hint_all : IntervalIntegrable
      (fun z => z ^ (lp.k * (-1 : ℝ)) * (so.v_pos z + so.v_neg z)) volume so.m so.n := by
    have hcp : ContinuousOn (fun z : ℝ => z ^ (lp.k * (-1 : ℝ))) (Set.Icc so.m so.n) :=
      continuousOn_id.rpow_const fun z hz => Or.inl (hm_pos.trans_le hz.1).ne'
    exact (hcp.mul (so.hv_pos_cont.add so.hv_neg_cont)).intervalIntegrable_of_Icc hmn
  have hmem : z₀ ∈ Set.uIcc so.m so.n := Set.mem_uIcc.2 (Or.inl ⟨hmz₀.le, hz₀n.le⟩)
  have hi_L := hint_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem)
  have hi_R := hint_all.mono_set (Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc)
  have hsp := intervalIntegral.integral_add_adjacent_intervals hi_L hi_R
  have hv_eq := singleOval_v_eq_vBranch so hmz₀ hz₀n
  have hC_nn : 0 ≤ Real.sqrt (3 * ib.C_F) := Real.sqrt_nonneg _
  have hωz₀_nn : 0 ≤ omega lp z₀ := Real.sqrt_nonneg _
  let K_in : ℝ := 2 * Real.sqrt (3 * ib.C_F) * omega lp z₀
  have hKin_nn : 0 ≤ K_in := mul_nonneg (mul_nonneg two_pos.le hC_nn) hωz₀_nn
  have hL_bd : ∫ z in so.m..z₀, z ^ (lp.k * (-1 : ℝ)) * (so.v_pos z + so.v_neg z) ≤
      8 * Real.sqrt (3 * ib.C_F) * omega lp z₀ * so.m ^ (-1 / 4 : ℝ) := by
    have h54_c : ContinuousOn (fun z : ℝ => K_in * z ^ (-5 / 4 : ℝ)) (Set.Icc so.m z₀) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun z hz => Or.inl (hm_pos.trans_le hz.1).ne')
    have hpt : ∀ z ∈ Set.Icc so.m z₀,
        z ^ (lp.k * (-1 : ℝ)) * (so.v_pos z + so.v_neg z) ≤ K_in * z ^ (-5 / 4 : ℝ) := fun z hz => by
      have hz_pos : 0 < z := hm_pos.trans_le hz.1
      rcases eq_or_lt_of_le hz.1 with rfl | hmz_lt
      · rw [so.hv_zero.1, so.hv_zero.2.2.1, add_zero, mul_zero]
        exact mul_nonneg hKin_nn (Real.rpow_nonneg hm_pos.le _)
      · have hveq := hv_eq z ⟨hmz_lt, hz.2⟩
        have hvp : so.v_pos z ≤ Real.sqrt (3 * ib.C_F) * z * omega lp z₀ := by
          rw [hveq.1]
          exact (vBranch_le_z_omega ib (Or.inl rfl) ham hmz_lt hz.2).trans
            (mul_le_mul_of_nonneg_left (omega_mono hz_pos.le hz.2) (mul_nonneg hC_nn hz_pos.le))
        have hvn : so.v_neg z ≤ Real.sqrt (3 * ib.C_F) * z * omega lp z₀ := by
          rw [hveq.2]
          exact (vBranch_le_z_omega ib (Or.inr rfl) ham hmz_lt hz.2).trans
            (mul_le_mul_of_nonneg_left (omega_mono hz_pos.le hz.2) (mul_nonneg hC_nn hz_pos.le))
        have hpow_le : z ^ (1 - lp.k) ≤ z ^ (-5 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hz_pos (hz.2.trans hz₀_le1) (by linarith [ib.hk_hi])
        have hpow_eq : z ^ (lp.k * (-1 : ℝ)) * z = z ^ (1 - lp.k) := by
          calc z ^ (lp.k * (-1 : ℝ)) * z = z ^ (-lp.k) * z ^ (1 : ℝ) := by
                rw [Real.rpow_one, show lp.k * (-1 : ℝ) = -lp.k by ring]
            _ = z ^ (-lp.k + 1) := (Real.rpow_add hz_pos _ _).symm
            _ = z ^ (1 - lp.k) := by ring_nf
        calc z ^ (lp.k * (-1 : ℝ)) * (so.v_pos z + so.v_neg z)
            ≤ z ^ (lp.k * (-1 : ℝ)) * (K_in * z) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hz_pos.le _)
              dsimp [K_in]; linarith [hvp, hvn]
          _ = K_in * (z ^ (lp.k * (-1 : ℝ)) * z) := by ring
          _ = K_in * z ^ (1 - lp.k) := by rw [hpow_eq]
          _ ≤ K_in * z ^ (-5 / 4 : ℝ) := mul_le_mul_of_nonneg_left hpow_le hKin_nn
    have hftc : ∫ z in so.m..z₀, z ^ (-5 / 4 : ℝ) = -4 * z₀ ^ (-1 / 4 : ℝ) - (-4 * so.m ^ (-1 / 4 : ℝ)) := by
      have hd : ∀ z ∈ Set.uIcc so.m z₀,
          HasDerivAt (fun x : ℝ => -4 * x ^ (-1 / 4 : ℝ)) (z ^ (-5 / 4 : ℝ)) z := fun z hz => by
        rw [Set.uIcc_of_le hmz₀.le] at hz
        have := (Real.hasDerivAt_rpow_const (Or.inl (hm_pos.trans_le hz.1).ne') :
          HasDerivAt (fun x : ℝ => x ^ (-1 / 4 : ℝ)) ((-1 / 4 : ℝ) * z ^ ((-1 / 4 : ℝ) - 1)) z).const_mul (-4)
        refine this.congr_deriv ?_
        rw [show (-1 / 4 : ℝ) - 1 = -5 / 4 by norm_num]; ring
      have h54_0 : ContinuousOn (fun z : ℝ => z ^ (-5 / 4 : ℝ)) (Set.Icc so.m z₀) :=
        continuousOn_id.rpow_const fun z hz => Or.inl (hm_pos.trans_le hz.1).ne'
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h54_0.intervalIntegrable_of_Icc hmz₀.le)
    have hz0_nn : 0 ≤ 4 * z₀ ^ (-1 / 4 : ℝ) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hz₀_pos.le _)
    calc ∫ z in so.m..z₀, z ^ (lp.k * (-1 : ℝ)) * (so.v_pos z + so.v_neg z)
        ≤ ∫ z in so.m..z₀, K_in * z ^ (-5 / 4 : ℝ) :=
          intervalIntegral.integral_mono_on hmz₀.le hi_L (h54_c.intervalIntegrable_of_Icc hmz₀.le) hpt
      _ = K_in * ∫ z in so.m..z₀, z ^ (-5 / 4 : ℝ) := intervalIntegral.integral_const_mul _ _
      _ ≤ K_in * (4 * so.m ^ (-1 / 4 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hKin_nn
          linarith [hftc, hz0_nn]
      _ = 8 * Real.sqrt (3 * ib.C_F) * omega lp z₀ * so.m ^ (-1 / 4 : ℝ) := by dsimp [K_in]; ring
  have hR_bd : ∫ z in z₀..so.n, z ^ (lp.k * (-1 : ℝ)) * (so.v_pos z + so.v_neg z) ≤
      (so.n - z₀) * z₀ ^ (-9 / 4 : ℝ) * (2 * M) := by
    have hpt : ∀ z ∈ Set.Icc z₀ so.n,
        z ^ (lp.k * (-1 : ℝ)) * (so.v_pos z + so.v_neg z) ≤ z₀ ^ (-9 / 4 : ℝ) * (2 * M) := fun z hz => by
      have hz_pos : 0 < z := hz₀_pos.trans_le hz.1
      have hpow : z ^ (lp.k * (-1 : ℝ)) ≤ z₀ ^ (-9 / 4 : ℝ) := by
        rw [show lp.k * (-1 : ℝ) = -lp.k by ring]
        calc z ^ (-lp.k) ≤ z₀ ^ (-lp.k) :=
              Real.rpow_le_rpow_of_nonpos hz₀_pos hz.1 (by linarith [lp.hk_pos])
          _ ≤ z₀ ^ (-9 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hz₀_pos hz₀_le1 (by linarith [ib.hk_hi])
      have hv := hM_bd z hz
      have hv_nn : 0 ≤ so.v_pos z + so.v_neg z := by
        rcases eq_or_lt_of_le hz.2 with rfl | hzn
        · rw [so.hv_zero.2.1, so.hv_zero.2.2.2, add_zero]
        · have hv_p := so.hv_Ioo_pos z ⟨hmz₀.trans_le hz.1, hzn⟩
          linarith [hv_p.1, hv_p.2]
      exact mul_le_mul hpow (by linarith [hv.1, hv.2]) hv_nn (Real.rpow_nonneg hz₀_pos.le _)
    calc ∫ z in z₀..so.n, z ^ (lp.k * (-1 : ℝ)) * (so.v_pos z + so.v_neg z)
        ≤ ∫ _ in z₀..so.n, z₀ ^ (-9 / 4 : ℝ) * (2 * M) :=
          intervalIntegral.integral_mono_on hz₀n.le hi_R intervalIntegrable_const hpt
      _ = (so.n - z₀) * (z₀ ^ (-9 / 4 : ℝ) * (2 * M)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = (so.n - z₀) * z₀ ^ (-9 / 4 : ℝ) * (2 * M) := by ring
  dsimp [J_area]
  linarith [hsp, hL_bd, hR_bd]

/-! ### Part 2D-D: Uniform Neighborhoods, `lem:two`, and Boundary Stability -/

lemma SingleOval.hm_gt_a {lp : LienardParams} {wr : WellRootData lp} {Γ : Set (ℝ × ℝ)}
    (so : SingleOval lp wr Γ) :
    (if lp.d = 0 then 0 else wr.L ^ (1 / lp.k)) < so.m := by
  split_ifs with hd
  · exact so.hm_pos
  · have h := Real.rpow_lt_rpow wr.hL_nonneg so.hmk_gt_L (one_div_pos.2 lp.hk_pos)
    rwa [← Real.rpow_mul so.hm_pos.le, mul_one_div_cancel lp.hk_pos.ne', Real.rpow_one] at h

private lemma np_norm_components_le (p : NormalParams) :
    |p.k| ≤ ‖p‖ ∧ |p.ρ| ≤ ‖p‖ ∧ |p.b| ≤ ‖p‖ ∧ |p.c| ≤ ‖p‖ ∧
    |p.d| ≤ ‖p‖ ∧ |p.α| ≤ ‖p‖ ∧ |p.β| ≤ ‖p‖ := by
  have h : ∀ i : Fin 7, |NormalParams.toFin p i| ≤ ‖p‖ := fun i =>
    norm_le_pi_norm (NormalParams.toFin p) i
  exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩

lemma exists_B_bound_uniform {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2)
    (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀)) {b₁ : ℝ} (hb₁ : 0 < b₁) :
    ∃ r > (0 : ℝ), ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
      ¬ isUnavailableSide b₀ c₀ s p.c → ∀ hk : 0 < p.k,
        let lp := wellLienard c₀ s hs p hk
        (∀ wr : WellRootData lp, ∀ Γ, IsPeriodicOrbit (normalField p) Γ →
          (∀ q ∈ Γ, 0 < s * q.1) → |lp.B| < b₁) := by
  by_cases hdist : s = -1 ∧ c₀ = 0
  · obtain ⟨r, hr, hdist_B⟩ := distant_well_B_bound hb₁
    refine ⟨r, hr, fun p hp havail hk wr Γ hΓ hside => ?_⟩
    have hpc_neg : p.c < 0 := lt_of_not_ge fun hc_ge => havail ⟨hdist.1, Or.inr ⟨hdist.2, hc_ge⟩⟩
    have hb0 : b₀ = -2 := hc0_eq hdist.2
    rcases hdist with ⟨rfl, rfl⟩
    subst hb0
    have hlp : wellLienard (0 : ℝ) (-1) hs p hk = wellLienard 0 (-1) (Or.inr rfl) p hk := rfl
    exact hdist_B p hp hpc_neg hk (hlp ▸ wr) Γ hΓ fun q hq => by linarith [hside q hq]
  · refine ⟨b₁, hb₁, fun p hp _ hk wr Γ _ _ => ?_⟩
    have hcomp := np_norm_components_le (p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩)
    have hdist_norm : ‖p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩‖ < b₁ := by simpa [dist_eq_norm] using hp
    have hβ_lt : |p.β| < b₁ := by simpa using (hcomp.2.2.2.2.2.2).trans_lt hdist_norm
    have hnot : ¬ (s = -1 ∧ c₀ = 0 ∧ p.c < 0) := fun h => hdist ⟨h.1, h.2.1⟩
    have hδ1 : (wellLienard c₀ s hs p hk).δ = 1 := by
      simp [wellLienard, wellDelta, hnot]
    have hB_eq : |(wellLienard c₀ s hs p hk).B| = |p.β| := by
      have hB0 : (wellLienard c₀ s hs p hk).B = s * p.β / (wellLienard c₀ s hs p hk).δ := rfl
      rw [hB0, hδ1, div_one, abs_mul]
      rcases hs with rfl | rfl <;> simp
    rwa [hB_eq]

lemma eventually_B_tendsto_zero {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2)
    (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hk : ∀ n, 0 < (p n).k)
    (wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n)))
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1) :
    Tendsto (fun n => (wellLienard c₀ s hs (p n) (hk n)).B) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr, hbd⟩ := exists_B_bound_uniform hval hc0_eq hs hnot_pos hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hp r hr
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact hbd (p n) (hN n hn) (havail n) (hk n) (wr n) (Γ n) (hΓ n) (hside n)

lemma eventually_innerBounds {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀)) :
    let z₀ := wellZ0 b₀ c₀ s
    ∃ r > (0 : ℝ), ∃ b₁ > (0 : ℝ), ∃ c_F C_F : ℝ, 0 < c_F ∧ 0 < C_F ∧
      ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
        ¬ isUnavailableSide b₀ c₀ s p.c →
        ∀ (hk : 0 < p.k) (wr : WellRootData (wellLienard c₀ s hs p hk)),
          let lp := wellLienard c₀ s hs p hk
          let a := if lp.d = 0 then 0 else wr.L ^ (1 / lp.k)
          |lp.B| < b₁ →
          ∃ ib : InnerBounds lp a z₀, ib.c_F = c_F ∧ ib.C_F = C_F ∧
            ib.e = 12 * (|p.α| + |2 - p.k| + |lp.B|) ∧
            a < wr.p_ν ^ (1 / lp.k) := by
  dsimp only
  let z₀ := wellZ0 b₀ c₀ s
  obtain ⟨r₀, hr₀, c_F, C_F, hcF_pos, hCF_pos, hF_all⟩ := eq_F_bounds hval hc0_eq hs hnot_pos
  let K_c : ℝ := 36 * (16 * Real.sqrt (2 * C_F) / c_F)
  have hKc_pos : 0 < K_c := by positivity
  let r := min r₀ (1 / (12 * K_c))
  let b₁ := 1 / (6 * K_c)
  refine ⟨r, lt_min hr₀ (by positivity), b₁, by positivity, c_F, C_F, hcF_pos, hCF_pos, ?_⟩
  intro p hp havail hk wr hB_lt
  let lp := wellLienard c₀ s hs p hk
  let a := if lp.d = 0 then 0 else wr.L ^ (1 / lp.k)
  let e := 12 * (|p.α| + |2 - p.k| + |lp.B|)
  have hp0 : dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r₀ := hp.trans_le (min_le_left _ _)
  obtain ⟨hk_lo, hk_hi, ha_nn, ha_lt, ha_lt_p, hpt, hE⟩ := hF_all p hp0 havail hk wr
  have hcomp := np_norm_components_le (p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩)
  have hdist_norm : ‖p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩‖ < r := by simpa [dist_eq_norm] using hp
  have hk_lt : |2 - p.k| < r := by rw [abs_sub_comm]; exact (hcomp.1).trans_lt hdist_norm
  have hα_lt : |p.α| < r := by simpa using (hcomp.2.2.2.2.2.1).trans_lt hdist_norm
  have hr_le : r ≤ 1 / (12 * K_c) := min_le_right _ _
  have he_small : 3 * (16 * Real.sqrt (2 * C_F) / c_F) * e ≤ 1 / 2 := by
    have he_lt : |p.α| + |2 - p.k| + |lp.B| < 2 * r + b₁ := by linarith
    have hprod_eq : 3 * (16 * Real.sqrt (2 * C_F) / c_F) * e = K_c * (|p.α| + |2 - p.k| + |lp.B|) := by
      dsimp [K_c, e]; ring
    rw [hprod_eq]
    calc K_c * (|p.α| + |2 - p.k| + |lp.B|) ≤ K_c * (2 * (1 / (12 * K_c)) + 1 / (6 * K_c)) :=
          mul_le_mul_of_nonneg_left (by linarith) hKc_pos.le
      _ = 1 / 3 := by field_simp [hKc_pos.ne']; ring
      _ ≤ 1 / 2 := by norm_num
  have hz₀_lt : a < z₀ := ha_lt.trans (by linarith [wellZ0_pos hval hs hnot_pos])
  refine ⟨eq_F_bounds_to_InnerBounds hcF_pos hCF_pos hk_lo hk_hi he_small ha_nn hz₀_lt hpt hE,
    rfl, rfl, rfl, ha_lt_p⟩

private lemma wellParams_nav_clim {b₀ c₀ s : ℝ} (hnot_pos : ¬ (s = -1 ∧ 0 < c₀)) :
    ¬ isUnavailableSide b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) := by
  rintro ⟨hs1, hc_gt | ⟨hc0, hclim_ge⟩⟩
  · exact hnot_pos ⟨hs1, hc_gt⟩
  · have hif : (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) = -1 := by simp [hs1, hc0]
    linarith

private lemma F_fam_base_eq_and_ftc {b₀ c₀ s c_lim : ℝ} (hs : s = 1 ∨ s = -1) (z₀ : ℝ) :
    let fp₀ := baseFParam b₀ c₀ s c_lim
    (∀ t : ℝ, F_fam fp₀ t = t * wellU0 b₀ c₀ s c_lim (t ^ 2)) ∧
    Continuous (F_fam fp₀) ∧
    ∫ t in (0 : ℝ)..z₀, F_fam fp₀ t = -wellV0 b₀ c₀ s c_lim (z₀ ^ 2) / 2 := by
  dsimp only
  set fp₀ := baseFParam b₀ c₀ s c_lim
  have hF0_eq : ∀ t : ℝ, F_fam fp₀ t = t * wellU0 b₀ c₀ s c_lim (t ^ 2) := fun t => by
    have hzp : t ^ fp₀ 0 = t ^ 2 := by
      have : fp₀ 0 = 2 := by dsimp [fp₀, baseFParam]; split_ifs <;> rfl
      rw [this]; norm_cast
    dsimp [F_fam]; rw [hzp]
    refine congrArg (t * ·) ?_
    by_cases hdt : s = -1 ∧ c₀ = 0 ∧ c_lim < 0
    · simp [fp₀, U_fam, baseFParam, wellU0, hdt]; ring
    · simp [fp₀, U_fam, baseFParam, wellU0, hdt]
  have hF0_cont : Continuous (F_fam fp₀) := by
    have hF0_fn : F_fam fp₀ = fun t => t * wellU0 b₀ c₀ s c_lim (t ^ 2) := funext hF0_eq
    have hU0_cont : Continuous (fun t : ℝ => wellU0 b₀ c₀ s c_lim (t ^ 2)) := by
      by_cases hdt : s = -1 ∧ c₀ = 0 ∧ c_lim < 0
      · have hfn : (fun t : ℝ => wellU0 b₀ c₀ s c_lim (t ^ 2)) = fun t => 2 * t ^ 2 - (t ^ 2) ^ 2 := by
          ext t; dsimp [wellU0]; rw [if_pos hdt]
        rw [hfn]; fun_prop
      · have hfn : (fun t : ℝ => wellU0 b₀ c₀ s c_lim (t ^ 2)) =
            fun t => 1 + (s * b₀) * t ^ 2 + c₀ * (t ^ 2) ^ 2 := by
          ext t; dsimp [wellU0]; rw [if_neg hdt]
        rw [hfn]; fun_prop
    rw [hF0_fn]; exact continuous_id.mul hU0_cont
  have hftc_lim : ∫ t in (0 : ℝ)..z₀, F_fam fp₀ t = -wellV0 b₀ c₀ s c_lim (z₀ ^ 2) / 2 := by
    have hV0 : wellV0 b₀ c₀ s c_lim 0 = 0 := by simp [wellV0]
    have hd : ∀ t ∈ Set.uIcc 0 z₀,
        HasDerivAt (fun x : ℝ => -wellV0 b₀ c₀ s c_lim (x ^ 2) / 2) (F_fam fp₀ t) t := fun t _ => by
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have hV := (hasDerivAt_wellV0 b₀ c₀ s c_lim (t ^ 2)).comp t h2
      have hV' : HasDerivAt (fun x : ℝ => -wellV0 b₀ c₀ s c_lim (x ^ 2) / 2)
          (t * wellU0 b₀ c₀ s c_lim (t ^ 2)) t := (hV.neg.div_const 2).congr_deriv (by ring)
      rwa [← hF0_eq t] at hV'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hF0_cont.intervalIntegrable 0 z₀)
    rw [hftc]; simp [hV0]
  exact ⟨hF0_eq, hF0_cont, hftc_lim⟩

private lemma integral_F_fam_base_small {b₀ c₀ s c_lim δ₁ ε : ℝ}
    (hs : s = 1 ∨ s = -1) (hδ₁_pos : 0 < δ₁) (hδ₁_le1 : δ₁ ≤ 1) (hε : 0 < ε)
    (hF0_eq : ∀ t : ℝ, F_fam (baseFParam b₀ c₀ s c_lim) t = t * wellU0 b₀ c₀ s c_lim (t ^ 2))
    (hδ_sq : δ₁ ^ 2 ≤ ε / (8 * (1 + (|b₀| + 2) + (|c₀| + 1)) + 4)) :
    |∫ t in (0 : ℝ)..δ₁, F_fam (baseFParam b₀ c₀ s c_lim) t| < ε / 4 := by
  let M_U : ℝ := 1 + (|b₀| + 2) + (|c₀| + 1)
  have hM_U_pos : 0 < M_U := by dsimp [M_U]; positivity
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) δ₁, ‖F_fam (baseFParam b₀ c₀ s c_lim) t‖ ≤ M_U * δ₁ := fun t ht => by
    rw [Real.norm_eq_abs, hF0_eq t, abs_mul]
    have ht_le1 : t ≤ 1 := ht.2.trans hδ₁_le1
    have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
    have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht_le1]
    have ht4_le1 : (t ^ 2) ^ 2 ≤ 1 := by
      calc (t ^ 2) ^ 2 = (t ^ 2) * (t ^ 2) := sq _
        _ ≤ 1 * 1 := mul_le_mul ht2_le1 ht2_le1 ht2_nn zero_le_one
        _ = 1 := one_mul 1
    have hU_bd : |wellU0 b₀ c₀ s c_lim (t ^ 2)| ≤ M_U := by
      by_cases hdt : s = -1 ∧ c₀ = 0 ∧ c_lim < 0
      · dsimp [wellU0]; rw [if_pos hdt]
        calc |2 * t ^ 2 - (t ^ 2) ^ 2| ≤ |2 * t ^ 2| + |(t ^ 2) ^ 2| := abs_sub _ _
          _ = 2 * t ^ 2 + (t ^ 2) ^ 2 := by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          _ ≤ 3 := by linarith
          _ ≤ M_U := by dsimp [M_U]; linarith [abs_nonneg b₀, abs_nonneg c₀]
      · dsimp [wellU0]; rw [if_neg hdt]
        have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
        have hsb : |s * b₀ * t ^ 2| ≤ |b₀| := by
          rw [abs_mul, abs_mul, hs1, one_mul, abs_of_nonneg ht2_nn]
          exact mul_le_of_le_one_right (abs_nonneg b₀) ht2_le1
        have hct : |c₀ * (t ^ 2) ^ 2| ≤ |c₀| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (t ^ 2))]
          exact mul_le_of_le_one_right (abs_nonneg c₀) ht4_le1
        have htri1 := abs_add_le (1 : ℝ) (s * b₀ * t ^ 2)
        have htri2 := abs_add_le (1 + s * b₀ * t ^ 2) (c₀ * (t ^ 2) ^ 2)
        rw [abs_one] at htri1
        dsimp [M_U]; linarith
    calc |t| * |wellU0 b₀ c₀ s c_lim (t ^ 2)| ≤ δ₁ * M_U :=
          mul_le_mul (by rw [abs_of_nonneg ht.1]; exact ht.2) hU_bd (abs_nonneg _) hδ₁_pos.le
      _ = M_U * δ₁ := by ring
  have hle : |∫ t in (0 : ℝ)..δ₁, F_fam (baseFParam b₀ c₀ s c_lim) t| ≤ M_U * δ₁ ^ 2 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δ₁) (C := M_U * δ₁)
      (fun t ht => hpt t (by rw [Set.uIoc_of_le hδ₁_pos.le] at ht; exact ⟨ht.1.le, ht.2⟩))
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hδ₁_pos] at h1
    linarith [show M_U * δ₁ * δ₁ = M_U * δ₁ ^ 2 by ring]
  have h1 : M_U * δ₁ ^ 2 ≤ M_U * (ε / (8 * M_U + 4)) := mul_le_mul_of_nonneg_left hδ_sq hM_U_pos.le
  have h2 : M_U * (ε / (8 * M_U + 4)) < ε / 4 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hM_U_pos, hε]
  exact hle.trans_lt (h1.trans_lt h2)

private lemma U_fam_diff_pointwise {b₀ c₀ s c_lim δ₁ z₀ ε_fp : ℝ}
    {lp : LienardParams} (hk_hi : lp.k ≤ 9 / 4) (hδ₁_pos : 0 < δ₁) (hδ₁_le1 : δ₁ ≤ 1)
    (hz₀_le1 : z₀ ≤ 1) (hε_fp_pos : 0 < ε_fp) (hε_fp_le : ε_fp ≤ 1 / 2)
    (hfp_dist : dist (lpToFParam lp) (baseFParam b₀ c₀ s c_lim) < ε_fp)
    {t : ℝ} (ht : t ∈ Set.Icc δ₁ z₀) :
    let fp₀ := baseFParam b₀ c₀ s c_lim
    let K_F : ℝ := 4 + (|fp₀ 2| + 2 * |fp₀ 3|) * |Real.log δ₁| + δ₁ ^ (-3 : ℝ) + δ₁ ^ (-6 : ℝ)
    ‖lp.F t - F_fam fp₀ t‖ ≤ K_F * ε_fp := by
  dsimp only
  set fp := lpToFParam lp
  set fp₀ := baseFParam b₀ c₀ s c_lim
  let K_F : ℝ := 4 + (|fp₀ 2| + 2 * |fp₀ 3|) * |Real.log δ₁| + δ₁ ^ (-3 : ℝ) + δ₁ ^ (-6 : ℝ)
  have hKF_pos : 0 < K_F := by positivity
  change |lp.F t - F_fam fp₀ t| ≤ K_F * ε_fp
  have hcoord : ∀ i : Fin 6, |fp i - fp₀ i| < ε_fp := fun i => by
    have h1 : ‖fp - fp₀‖ < ε_fp := by simpa [dist_eq_norm] using hfp_dist
    exact (norm_le_pi_norm (fp - fp₀) i).trans_lt h1
  have hfp4_0 : fp₀ 4 = 0 := by dsimp [fp₀, baseFParam]; split_ifs <;> rfl
  have hfp5_0 : fp₀ 5 = 0 := by dsimp [fp₀, baseFParam]; split_ifs <;> rfl
  have hfp4 : |fp 4| < ε_fp := by simpa [hfp4_0] using hcoord 4
  have hfp5 : |fp 5| < ε_fp := by simpa [hfp5_0] using hcoord 5
  have ht_pos : 0 < t := hδ₁_pos.trans_le ht.1
  have ht_le1 : t ≤ 1 := ht.2.trans hz₀_le1
  have hFeq : lp.F t = t * U_fam fp (t ^ lp.k) := by
    have h1 := (lpToFParam_eq lp (lp.A, lp.B, lp.C) 1 (by ring) (by ring) (by ring) t).2.1
    exact h1.symm.trans (by dsimp [F_fam, fp]; rfl)
  have hF0_t : F_fam fp₀ t = t * U_fam fp₀ (t ^ 2) := by
    dsimp [F_fam]
    have hzp : t ^ fp₀ 0 = t ^ 2 := by
      have : fp₀ 0 = 2 := by dsimp [fp₀, baseFParam]; split_ifs <;> rfl
      rw [this]; norm_cast
    rw [hzp]
  set q := t ^ lp.k
  set q₀ := t ^ 2
  have hq_le1 : q ≤ 1 := Real.rpow_le_one ht_pos.le ht_le1 lp.hk_pos.le
  have hq0_le1 : q₀ ≤ 1 := by nlinarith [ht_pos, ht_le1]
  have hq_lo : δ₁ ^ 3 ≤ q := by
    have h1 : δ₁ ^ 3 ≤ δ₁ ^ lp.k := by
      have h := Real.rpow_le_rpow_of_exponent_ge hδ₁_pos hδ₁_le1 (by linarith [hk_hi] : lp.k ≤ 3)
      rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h1.trans (Real.rpow_le_rpow hδ₁_pos.le ht.1 lp.hk_pos.le)
  have hq_diff : |q - q₀| ≤ |Real.log δ₁| * ε_fp := by
    have hq_exp : q = Real.exp (lp.k * Real.log t) := by
      dsimp [q]; rw [Real.rpow_def_of_pos ht_pos, mul_comm]
    have hq0_exp : q₀ = Real.exp (2 * Real.log t) := by
      dsimp [q₀]; rw [show t ^ 2 = t ^ (2 : ℝ) by norm_cast, Real.rpow_def_of_pos ht_pos, mul_comm]
    rw [hq_exp, hq0_exp]
    have hlog_np : Real.log t ≤ 0 := Real.log_nonpos ht_pos.le ht_le1
    have hx_np : lp.k * Real.log t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos lp.hk_pos.le hlog_np
    have hy_np : 2 * Real.log t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) hlog_np
    have hlip : |Real.exp (lp.k * Real.log t) - Real.exp (2 * Real.log t)| ≤
        |lp.k * Real.log t - 2 * Real.log t| := by
      rcases le_total (lp.k * Real.log t) (2 * Real.log t) with hle | hge
      · rcases eq_or_lt_of_le hle with heq | hlt
        · simp [heq]
        · obtain ⟨c, hc, hdc⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
            (Real.continuous_exp.continuousOn) (fun x _ => Real.hasDerivAt_exp x)
          have hexp_le : Real.exp c ≤ 1 := Real.exp_le_one_iff.2 (hc.2.le.trans hy_np)
          have hderiv_eq : Real.exp (2 * Real.log t) - Real.exp (lp.k * Real.log t) =
              Real.exp c * (2 * Real.log t - lp.k * Real.log t) := by
            rw [eq_div_iff (sub_pos.2 hlt).ne'] at hdc; linarith
          rw [abs_sub_comm, abs_sub_comm (lp.k * Real.log t), hderiv_eq, abs_mul, abs_of_pos (Real.exp_pos c)]
          exact mul_le_of_le_one_left (abs_nonneg _) hexp_le
      · rcases eq_or_lt_of_le hge with heq | hlt
        · simp [heq]
        · obtain ⟨c, hc, hdc⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
            (Real.continuous_exp.continuousOn) (fun x _ => Real.hasDerivAt_exp x)
          have hexp_le : Real.exp c ≤ 1 := Real.exp_le_one_iff.2 (hc.2.le.trans hx_np)
          have hderiv_eq : Real.exp (lp.k * Real.log t) - Real.exp (2 * Real.log t) =
              Real.exp c * (lp.k * Real.log t - 2 * Real.log t) := by
            rw [eq_div_iff (sub_pos.2 hlt).ne'] at hdc; linarith
          rw [hderiv_eq, abs_mul, abs_of_pos (Real.exp_pos c)]
          exact mul_le_of_le_one_left (abs_nonneg _) hexp_le
    have hlog_bd : |Real.log t| ≤ |Real.log δ₁| := by
      have h1 : Real.log δ₁ ≤ Real.log t := Real.log_le_log hδ₁_pos ht.1
      rw [abs_of_nonpos hlog_np, abs_of_nonpos (Real.log_nonpos hδ₁_pos.le hδ₁_le1)]
      linarith
    have hfp0 : fp 0 - fp₀ 0 = lp.k - 2 := by
      have : fp₀ 0 = 2 := by dsimp [fp₀, baseFParam]; split_ifs <;> rfl
      change lp.k - fp₀ 0 = lp.k - 2; rw [this]
    have hk_lt : |lp.k - 2| < ε_fp := by rw [← hfp0]; exact hcoord 0
    calc |Real.exp (lp.k * Real.log t) - Real.exp (2 * Real.log t)|
        ≤ |lp.k * Real.log t - 2 * Real.log t| := hlip
      _ = |lp.k - 2| * |Real.log t| := by rw [← sub_mul, abs_mul]
      _ ≤ |Real.log δ₁| * ε_fp := by
          rw [mul_comm]; exact mul_le_mul hlog_bd hk_lt.le (abs_nonneg _) (abs_nonneg _)
  have hU_diff : |U_fam fp q - U_fam fp₀ q₀| ≤ K_F * ε_fp := by
    have hsub : U_fam fp q - U_fam fp₀ q₀ =
        (fp 1 - fp₀ 1) + ((fp 2 - fp₀ 2) * q + fp₀ 2 * (q - q₀)) +
        ((fp 3 - fp₀ 3) * q ^ 2 + fp₀ 3 * (q + q₀) * (q - q₀)) -
        fp 5 / q - fp 4 ^ 2 / q ^ 2 := by
      dsimp [U_fam]
      have h40 : fp₀ 4 = 0 := by dsimp [fp₀, baseFParam]; split_ifs <;> rfl
      have h50 : fp₀ 5 = 0 := by dsimp [fp₀, baseFParam]; split_ifs <;> rfl
      rw [h40, h50]; ring
    have h1 : |fp 1 - fp₀ 1| ≤ ε_fp := (hcoord 1).le
    have h2 : |(fp 2 - fp₀ 2) * q + fp₀ 2 * (q - q₀)| ≤ ε_fp + |fp₀ 2| * |Real.log δ₁| * ε_fp := by
      have hq_pos : 0 < q := lt_of_lt_of_le (pow_pos hδ₁_pos 3) hq_lo
      calc |(fp 2 - fp₀ 2) * q + fp₀ 2 * (q - q₀)|
          ≤ |(fp 2 - fp₀ 2) * q| + |fp₀ 2 * (q - q₀)| := abs_add_le _ _
        _ = |fp 2 - fp₀ 2| * q + |fp₀ 2| * |q - q₀| := by rw [abs_mul, abs_mul, abs_of_pos hq_pos]
        _ ≤ ε_fp * 1 + |fp₀ 2| * (|Real.log δ₁| * ε_fp) :=
            add_le_add (mul_le_mul (hcoord 2).le hq_le1 hq_pos.le hε_fp_pos.le)
              (mul_le_mul_of_nonneg_left hq_diff (abs_nonneg _))
        _ = ε_fp + |fp₀ 2| * |Real.log δ₁| * ε_fp := by ring
    have h3 : |(fp 3 - fp₀ 3) * q ^ 2 + fp₀ 3 * (q + q₀) * (q - q₀)| ≤
        ε_fp + 2 * |fp₀ 3| * |Real.log δ₁| * ε_fp := by
      have hq2_le1 : q ^ 2 ≤ 1 := by nlinarith [hq_le1, Real.rpow_nonneg ht_pos.le lp.k]
      have hsum_le2 : |q + q₀| ≤ 2 := by
        rw [abs_of_nonneg (add_nonneg (Real.rpow_nonneg ht_pos.le lp.k) (sq_nonneg t))]; linarith
      calc |(fp 3 - fp₀ 3) * q ^ 2 + fp₀ 3 * (q + q₀) * (q - q₀)|
          ≤ |(fp 3 - fp₀ 3) * q ^ 2| + |fp₀ 3 * (q + q₀) * (q - q₀)| := abs_add_le _ _
        _ = |fp 3 - fp₀ 3| * q ^ 2 + |fp₀ 3| * |q + q₀| * |q - q₀| := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg q), abs_mul, abs_mul]
        _ ≤ ε_fp * 1 + (|fp₀ 3| * 2) * (|Real.log δ₁| * ε_fp) :=
            add_le_add (mul_le_mul (hcoord 3).le hq2_le1 (sq_nonneg q) hε_fp_pos.le)
              (mul_le_mul (mul_le_mul_of_nonneg_left hsum_le2 (abs_nonneg _)) hq_diff
                (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by norm_num)))
        _ = ε_fp + 2 * |fp₀ 3| * |Real.log δ₁| * ε_fp := by ring
    have h4 : |fp 5 / q| ≤ δ₁ ^ (-3 : ℝ) * ε_fp := by
      rw [abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hq_lo)]
      have hinv : q⁻¹ ≤ δ₁ ^ (-3 : ℝ) := by
        rw [Real.rpow_neg hδ₁_pos.le, inv_le_inv₀ (lt_of_lt_of_le (by positivity) hq_lo) (by positivity)]
        simpa [Real.rpow_natCast] using hq_lo
      calc |fp 5| / q = |fp 5| * q⁻¹ := div_eq_mul_inv _ _
        _ ≤ ε_fp * δ₁ ^ (-3 : ℝ) := mul_le_mul hfp5.le hinv (inv_nonneg.2 (by positivity)) hε_fp_pos.le
        _ = δ₁ ^ (-3 : ℝ) * ε_fp := by ring
    have h5 : |fp 4 ^ 2 / q ^ 2| ≤ δ₁ ^ (-6 : ℝ) * ε_fp := by
      have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos (lt_of_lt_of_le (by positivity) hq_lo)
      rw [abs_div, abs_of_pos hq2_pos, abs_pow]
      have hinv2 : (q ^ 2)⁻¹ ≤ δ₁ ^ (-6 : ℝ) := by
        have hq2_lo : (δ₁ ^ 3) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (pow_nonneg hδ₁_pos.le 3) hq_lo 2
        rw [Real.rpow_neg hδ₁_pos.le, inv_le_inv₀ hq2_pos (by positivity)]
        calc (δ₁ ^ (6 : ℝ)) = (δ₁ ^ (3 : ℕ)) ^ 2 := by
              rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          _ ≤ q ^ 2 := hq2_lo
      have hfp4_sq : |fp 4| ^ 2 ≤ ε_fp := by nlinarith [hfp4, abs_nonneg (fp 4), hε_fp_le]
      calc |fp 4| ^ 2 / q ^ 2 = |fp 4| ^ 2 * (q ^ 2)⁻¹ := div_eq_mul_inv _ _
        _ ≤ ε_fp * δ₁ ^ (-6 : ℝ) := mul_le_mul hfp4_sq hinv2 (inv_nonneg.2 hq2_pos.le) hε_fp_pos.le
        _ = δ₁ ^ (-6 : ℝ) * ε_fp := by ring
    have h_tri : |U_fam fp q - U_fam fp₀ q₀| ≤
        |fp 1 - fp₀ 1| + |(fp 2 - fp₀ 2) * q + fp₀ 2 * (q - q₀)| +
        |(fp 3 - fp₀ 3) * q ^ 2 + fp₀ 3 * (q + q₀) * (q - q₀)| +
        |fp 5 / q| + |fp 4 ^ 2 / q ^ 2| := by
      rw [hsub]
      set A1 := (fp 1 - fp₀ 1) + ((fp 2 - fp₀ 2) * q + fp₀ 2 * (q - q₀)) +
        ((fp 3 - fp₀ 3) * q ^ 2 + fp₀ 3 * (q + q₀) * (q - q₀))
      have hA1 : |A1| ≤ |fp 1 - fp₀ 1| + |(fp 2 - fp₀ 2) * q + fp₀ 2 * (q - q₀)| +
          |(fp 3 - fp₀ 3) * q ^ 2 + fp₀ 3 * (q + q₀) * (q - q₀)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hA2 : |A1 - fp 5 / q - fp 4 ^ 2 / q ^ 2| ≤ |A1| + |fp 5 / q| + |fp 4 ^ 2 / q ^ 2| :=
        (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl le_rfl)) le_rfl)
      linarith
    dsimp [K_F]; linarith
  rw [hFeq, hF0_t, ← mul_sub, abs_mul, abs_of_pos ht_pos]
  exact (mul_le_mul_of_nonneg_left hU_diff ht_pos.le).trans
    ((mul_le_mul_of_nonneg_right ht_le1 (mul_nonneg hKF_pos.le hε_fp_pos.le)).trans (by rw [one_mul]))

private lemma innerE_close_to_theta_lim {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {C_F ε : ℝ} (hCF : 0 < C_F) (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∃ m_hi > (0 : ℝ), m_hi < wellZ0 b₀ c₀ s ∧
      ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
        ¬ isUnavailableSide b₀ c₀ s p.c →
        ∀ (hk : 0 < p.k) (wr : WellRootData (wellLienard c₀ s hs p hk)),
          ∀ (ib : InnerBounds (wellLienard c₀ s hs p hk)
              (if (wellLienard c₀ s hs p hk).d = 0 then 0
               else wr.L ^ (1 / (wellLienard c₀ s hs p hk).k))
              (wellZ0 b₀ c₀ s)),
            ib.C_F = C_F →
            ∀ m : ℝ, (if (wellLienard c₀ s hs p hk).d = 0 then 0
              else wr.L ^ (1 / (wellLienard c₀ s hs p hk).k)) < m → m < m_hi →
              |innerE (wellLienard c₀ s hs p hk) (wellZ0 b₀ c₀ s) m -
                (-wellV0 b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)
                  ((wellZ0 b₀ c₀ s) ^ 2) / 2)| < ε := by
  let z₀ := wellZ0 b₀ c₀ s
  let c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  let fp₀ := baseFParam b₀ c₀ s c_lim
  have hz₀_pos : 0 < z₀ := wellZ0_pos hval hs hnot_pos
  have hz₀_le1 : z₀ ≤ 1 := (wellZ0_le_quarter b₀ c₀ s).trans (by norm_num)
  let M_U : ℝ := 1 + (|b₀| + 2) + (|c₀| + 1)
  have hM_U_pos : 0 < M_U := by dsimp [M_U]; positivity
  let δ₁ : ℝ := min (z₀ / 2) (min (Real.sqrt (ε / (16 * C_F + 4))) (Real.sqrt (ε / (8 * M_U + 4))))
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_lt : δ₁ < z₀ := (min_le_left _ _).trans_lt (half_lt_self hz₀_pos)
  have hδ₁_le1 : δ₁ ≤ 1 := hδ₁_lt.le.trans hz₀_le1
  let K_F : ℝ := 4 + (|fp₀ 2| + 2 * |fp₀ 3|) * |Real.log δ₁| + δ₁ ^ (-3 : ℝ) + δ₁ ^ (-6 : ℝ)
  have hKF_pos : 0 < K_F := by positivity
  let ε_fp : ℝ := min (ε / (8 * z₀ * K_F)) (1 / 2)
  have hε_fp_pos : 0 < ε_fp := by positivity
  obtain ⟨r_fp, hr_fp_pos, hfp_close⟩ := lpToFParam_close (b₀ := b₀) (c := c_lim) hc0_eq hs hε_fp_pos
  refine ⟨min r_fp (1 / 4), lt_min hr_fp_pos (by norm_num), δ₁, hδ₁_pos, hδ₁_lt, ?_⟩
  intro p hp havail hk wr ib hCF_eq m ham hm_lt
  let lp := wellLienard c₀ s hs p hk
  let a := if lp.d = 0 then 0 else wr.L ^ (1 / lp.k)
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hmz₀ : m < z₀ := hm_lt.trans hδ₁_lt
  have hcond : ((s = -1 ∧ c₀ = 0 ∧ p.c < 0) ↔ (s = -1 ∧ c₀ = 0 ∧ c_lim < 0)) := by
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2, by simp [c_lim, h1, h2]⟩
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2, lt_of_not_ge fun hge => havail ⟨h1, Or.inr ⟨h2, hge⟩⟩⟩
  have hfp_dist : dist (lpToFParam lp) fp₀ < ε_fp :=
    hfp_close p hk (hp.trans_le (min_le_left _ _)) hcond
  have hσ_le1 : lp.σ ≤ 1 := by
    by_cases hdt : s = -1 ∧ c₀ = 0 ∧ p.c < 0
    · rw [wellLienard_sigma_dist hdt]
      have hc0' : c₀ = 0 := hdt.2.1
      have hcomp := np_norm_components_le (p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩)
      have hdist_norm : ‖p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩‖ < min r_fp (1 / 4) := by
        simpa [dist_eq_norm] using hp
      have hc_d : |p.c - c₀| < 1 / 4 := (hcomp.2.2.2.1).trans_lt (hdist_norm.trans_le (min_le_right _ _))
      rw [hc0', sub_zero] at hc_d; linarith [(abs_lt.1 hc_d).1]
    · rw [wellLienard_sigma_fin hdt]
  obtain ⟨hF0_eq, hF0_cont, hftc_lim⟩ := F_fam_base_eq_and_ftc (b₀ := b₀) (c₀ := c₀) (c_lim := c_lim) hs z₀
  have hF_int : IntervalIntegrable lp.F volume m z₀ :=
    (lp.contDiffOn_F_G.1.continuousOn.mono fun t (ht : t ∈ Set.Icc m z₀) =>
      hm_pos.trans_le ht.1).intervalIntegrable_of_Icc hmz₀.le
  have hF0_int : IntervalIntegrable (F_fam fp₀) volume 0 z₀ := hF0_cont.intervalIntegrable 0 z₀
  have hiF_L := hF_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
    (Set.mem_uIcc.2 (Or.inl ⟨hm_lt.le, hδ₁_lt.le⟩)))
  have hiF_R := hF_int.mono_set (Set.uIcc_subset_uIcc
    (Set.mem_uIcc.2 (Or.inl ⟨hm_lt.le, hδ₁_lt.le⟩)) Set.right_mem_uIcc)
  have hiF0_L := hF0_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
    (Set.mem_uIcc.2 (Or.inl ⟨hδ₁_pos.le, hδ₁_lt.le⟩)))
  have hiF0_R := hF0_int.mono_set (Set.uIcc_subset_uIcc
    (Set.mem_uIcc.2 (Or.inl ⟨hδ₁_pos.le, hδ₁_lt.le⟩)) Set.right_mem_uIcc)
  have hspF := intervalIntegral.integral_add_adjacent_intervals hiF_L hiF_R
  have hspF0 := intervalIntegral.integral_add_adjacent_intervals hiF0_L hiF0_R
  have h1_abs : |∫ t in m..δ₁, lp.F t| < ε / 4 := by
    have hnn : 0 ≤ ∫ t in m..δ₁, lp.F t :=
      intervalIntegral.integral_nonneg hm_lt.le fun t ht =>
        (ib.hF_pos ⟨ham.trans_le ht.1, ht.2.trans hδ₁_lt.le⟩).le
    have hpt : ∀ t ∈ Set.Icc m δ₁, lp.F t ≤ 2 * C_F * δ₁ := fun t ht => by
      have ht_mem : t ∈ Set.Ioc a z₀ := ⟨ham.trans_le ht.1, ht.2.trans hδ₁_lt.le⟩
      have ht_pos : 0 < t := ib.ha_nn.trans_lt ht_mem.1
      have hq_le1 : t ^ lp.k ≤ 1 := Real.rpow_le_one ht_pos.le (ht_mem.2.trans hz₀_le1) lp.hk_pos.le
      have hbd := (ib.hF_bd t ht_mem).2
      rw [hCF_eq, omega_sq_eq' ht_pos.le] at hbd
      have hta : t - a ≤ δ₁ := by linarith [ht.2, ib.ha_nn]
      have hω : lp.σ + t ^ lp.k ≤ 2 := by linarith
      calc lp.F t ≤ C_F * (t - a) * (lp.σ + t ^ lp.k) := hbd
        _ ≤ C_F * δ₁ * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hta hCF.le) hω
            (add_nonneg lp.hσ_pos.le (Real.rpow_nonneg ht_pos.le _)) (mul_nonneg hCF.le hδ₁_pos.le)
        _ = 2 * C_F * δ₁ := by ring
    have hle : ∫ t in m..δ₁, lp.F t ≤ 2 * C_F * δ₁ ^ 2 := by
      calc ∫ t in m..δ₁, lp.F t ≤ ∫ _ in m..δ₁, 2 * C_F * δ₁ :=
            intervalIntegral.integral_mono_on hm_lt.le hiF_L intervalIntegrable_const hpt
        _ = (δ₁ - m) * (2 * C_F * δ₁) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ δ₁ * (2 * C_F * δ₁) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * C_F * δ₁ ^ 2 := by ring
    have hδ_sq : δ₁ ^ 2 ≤ ε / (16 * C_F + 4) := by
      have h1 : δ₁ ≤ Real.sqrt (ε / (16 * C_F + 4)) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 := sq_le_sq' (by linarith [hδ₁_pos]) h1
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hlt : 2 * C_F * δ₁ ^ 2 < ε / 4 := by
      have h1 : 2 * C_F * δ₁ ^ 2 ≤ 2 * C_F * (ε / (16 * C_F + 4)) :=
        mul_le_mul_of_nonneg_left hδ_sq (by positivity)
      have h2 : 2 * C_F * (ε / (16 * C_F + 4)) < ε / 4 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hCF, hε]
      exact h1.trans_lt h2
    rw [abs_of_nonneg hnn]; exact hle.trans_lt hlt
  have h2_abs : |∫ t in (0 : ℝ)..δ₁, F_fam fp₀ t| < ε / 4 := by
    have hδ_sq : δ₁ ^ 2 ≤ ε / (8 * M_U + 4) := by
      have h1 : δ₁ ≤ Real.sqrt (ε / (8 * M_U + 4)) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 := sq_le_sq' (by linarith [hδ₁_pos]) h1
      rwa [Real.sq_sqrt (by positivity)] at h2
    exact integral_F_fam_base_small hs hδ₁_pos hδ₁_le1 hε hF0_eq hδ_sq
  have h3_abs : |∫ t in δ₁..z₀, (lp.F t - F_fam fp₀ t)| < ε / 4 := by
    have hpt : ∀ t ∈ Set.Icc δ₁ z₀, ‖lp.F t - F_fam fp₀ t‖ ≤ K_F * ε_fp := fun t ht =>
      U_fam_diff_pointwise ib.hk_hi hδ₁_pos hδ₁_le1 hz₀_le1 hε_fp_pos (min_le_right _ _) hfp_dist ht
    have hle : |∫ t in δ₁..z₀, (lp.F t - F_fam fp₀ t)| ≤ z₀ * (K_F * ε_fp) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ₁) (b := z₀) (C := K_F * ε_fp)
        (fun t ht => hpt t (by rw [Set.uIoc_of_le hδ₁_lt.le] at ht; exact ⟨ht.1.le, ht.2⟩))
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hδ₁_lt.le), mul_comm (K_F * ε_fp)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hKF_pos.le hε_fp_pos.le))
    have hε_le : z₀ * (K_F * ε_fp) < ε / 4 := by
      have h1 : ε_fp ≤ ε / (8 * z₀ * K_F) := min_le_left _ _
      have h2 : z₀ * (K_F * ε_fp) ≤ ε / 8 := by
        calc z₀ * (K_F * ε_fp) ≤ z₀ * (K_F * (ε / (8 * z₀ * K_F))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hKF_pos.le) hz₀_pos.le
          _ = ε / 8 := by field_simp [hz₀_pos.ne', hKF_pos.ne']
      linarith
    exact hle.trans_lt hε_le
  have hdiff_eq : innerE lp z₀ m - (-wellV0 b₀ c₀ s c_lim (z₀ ^ 2) / 2) =
      (∫ t in m..δ₁, lp.F t) - (∫ t in (0 : ℝ)..δ₁, F_fam fp₀ t) +
      (∫ t in δ₁..z₀, (lp.F t - F_fam fp₀ t)) := by
    have hsub_eq : ∫ t in δ₁..z₀, (lp.F t - F_fam fp₀ t) =
        (∫ t in δ₁..z₀, lp.F t) - ∫ t in δ₁..z₀, F_fam fp₀ t :=
      intervalIntegral.integral_sub hiF_R hiF0_R
    dsimp [innerE]; linarith [hspF, hspF0, hftc_lim, hsub_eq]
  rw [hdiff_eq]
  have htri1 := abs_add_le ((∫ t in m..δ₁, lp.F t) - ∫ t in (0 : ℝ)..δ₁, F_fam fp₀ t)
    (∫ t in δ₁..z₀, (lp.F t - F_fam fp₀ t))
  have htri2 := abs_sub (∫ t in m..δ₁, lp.F t) (∫ t in (0 : ℝ)..δ₁, F_fam fp₀ t)
  linarith [htri1, htri2, h1_abs, h2_abs, h3_abs]

theorem exists_outerDomMem_nhds {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {c_lim : ℝ} (hc_lim : c_lim = if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s)) :
    let z₀ := wellZ0 b₀ c₀ s
    ∃ r > (0 : ℝ), ∃ b₁ > (0 : ℝ), ∃ m_hi > (0 : ℝ), m_hi < z₀ ∧
      ∃ c_F C_F : ℝ, 0 < c_F ∧ 0 < C_F ∧
        ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
          ¬ isUnavailableSide b₀ c₀ s p.c →
          ∀ (hk : 0 < p.k) (wr : WellRootData (wellLienard c₀ s hs p hk)),
            let lp := wellLienard c₀ s hs p hk
            let a := if lp.d = 0 then 0 else wr.L ^ (1 / lp.k)
            |lp.B| < b₁ →
            ∃ ib : InnerBounds lp a z₀,
              ib.c_F = c_F ∧ ib.C_F = C_F ∧
              ib.e = 12 * (|p.α| + |2 - p.k| + |lp.B|) ∧
              a < wr.p_ν ^ (1 / lp.k) ∧
              ∀ m : ℝ, a < m → m < m_hi → OuterDomMem op lp m := by
  dsimp only
  let z₀ := wellZ0 b₀ c₀ s
  obtain ⟨r_ib, hr_ib, b₁_ib, hb₁_ib, c_F, C_F, hcF, hCF, hib_all⟩ :=
    eventually_innerBounds hval hc0_eq hs hnot_pos
  obtain ⟨r_e, hr_e, m_hi, hm_hi_pos, hm_hi_lt, hE_close⟩ :=
    innerE_close_to_theta_lim hval hc0_eq hs hnot_pos hCF (half_pos op.hr_θ_pos)
  obtain ⟨ε_fp, hε_fp_pos, hU_sub⟩ := Metric.isOpen_iff.1 op.hU_fp_open _ op.hfp₀_mem
  obtain ⟨r_fp, hr_fp_pos, hfp_close⟩ := lpToFParam_close (b₀ := b₀) (c := c_lim) hc0_eq hs hε_fp_pos
  let K_1c : ℝ := 3 * (16 * Real.sqrt (2 * C_F) / c_F)
  let θ_cap : ℝ := op.θ_lim + op.r_θ / 2
  have hθ_cap_pos : 0 < θ_cap := add_pos op.hθ_lim_pos (half_pos op.hr_θ_pos)
  let r_k : ℝ := op.r_θ / (2 * (12 * K_1c * θ_cap + 1))
  have hr_k_pos : 0 < r_k := by
    have : 0 ≤ K_1c := by dsimp [K_1c]; positivity
    exact div_pos op.hr_θ_pos (by positivity)
  let r := min (min r_ib r_e) (min r_fp (min (op.r_g / 2) (min (r_k / 4) (1 / 4))))
  let b₁ := min b₁_ib (min op.r_g (r_k / 2))
  have hr_pos : 0 < r := lt_min (lt_min hr_ib hr_e)
    (lt_min hr_fp_pos (lt_min (half_pos op.hr_g_pos) (lt_min (by positivity) (by norm_num))))
  have hb₁_pos : 0 < b₁ := lt_min hb₁_ib (lt_min op.hr_g_pos (half_pos hr_k_pos))
  refine ⟨r, hr_pos, b₁, hb₁_pos, m_hi, hm_hi_pos, hm_hi_lt, c_F, C_F, hcF, hCF, ?_⟩
  intro p hp havail hk wr hB_lt
  let lp := wellLienard c₀ s hs p hk
  let a := if lp.d = 0 then 0 else wr.L ^ (1 / lp.k)
  obtain ⟨ib, hcF_eq, hCF_eq, he_eq, ha_p⟩ := hib_all p (hp.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    havail hk wr (hB_lt.trans_le (min_le_left _ _))
  refine ⟨ib, hcF_eq, hCF_eq, he_eq, ha_p, fun m ham hm_lt => ?_⟩
  have hcomp := np_norm_components_le (p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩)
  have hdist_norm : ‖p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩‖ < r := by simpa [dist_eq_norm] using hp
  have hk_d : |2 - p.k| < r := by rw [abs_sub_comm]; exact (hcomp.1).trans_lt hdist_norm
  have hc_d : |p.c - c₀| < r := (hcomp.2.2.2.1).trans_lt hdist_norm
  have hd_d : |p.d| < r := by simpa using (hcomp.2.2.2.2.1).trans_lt hdist_norm
  have hα_d : |p.α| < r := by simpa using (hcomp.2.2.2.2.2.1).trans_lt hdist_norm
  have hσ_le1 : lp.σ ≤ 1 := by
    by_cases hdt : s = -1 ∧ c₀ = 0 ∧ p.c < 0
    · rw [wellLienard_sigma_dist hdt]
      have hc0' : c₀ = 0 := hdt.2.1
      have hr14 : r ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      rw [hc0', sub_zero] at hc_d; linarith [(abs_lt.1 hc_d).1]
    · rw [wellLienard_sigma_fin hdt]
  have hδ_le1 : lp.δ ≤ 1 := by
    have : lp.δ ^ 2 ≤ 1 ^ 2 := by
      have hsq : lp.δ ^ 2 = lp.σ := rfl
      linarith
    nlinarith [lp.hδ_pos]
  have hfp_mem : lpToFParam lp ∈ op.U_fp := by
    have hcond : ((s = -1 ∧ c₀ = 0 ∧ p.c < 0) ↔ (s = -1 ∧ c₀ = 0 ∧ c_lim < 0)) := by
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2, by simp [hc_lim, h1, h2]⟩
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2, lt_of_not_ge fun hge => havail ⟨h1, Or.inr ⟨h2, hge⟩⟩⟩
    exact hU_sub (hfp_close p hk (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hcond)
  have hg_mem : (lp.A, lp.B, lp.C) ∈ Metric.ball (0 : ℝ × ℝ × ℝ) op.r_g := by
    rw [Metric.mem_ball, dist_zero_right, show ‖(lp.A, lp.B, lp.C)‖ = max |lp.A| (max |lp.B| |lp.C|) by
      simp [Prod.norm_def, Real.norm_eq_abs]]
    have hA_bd : |lp.A| < op.r_g := by
      have h1 : lp.A = lp.δ * p.α := rfl
      rw [h1, abs_mul, abs_of_pos lp.hδ_pos]
      have h2 := mul_le_mul_of_nonneg_right hδ_le1 (abs_nonneg p.α)
      have hr_rg : r ≤ op.r_g / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith [op.hr_g_pos]
    have hB_bd : |lp.B| < op.r_g := hB_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hC_bd : |lp.C| < op.r_g := by
      have h1 : lp.C = lp.s * lp.δ ^ 3 * (2 - lp.k) * lp.d := by
        dsimp [LienardParams.C, LienardParams.D]; ring
      have hs1 : |lp.s| = 1 := by rcases lp.hs with h | h <;> simp [h]
      have hδ3 : lp.δ ^ 3 ≤ 1 := by
        have h1' : 0 ≤ lp.δ ^ 2 := sq_nonneg _
        nlinarith [lp.hδ_pos, hδ_le1]
      rw [h1, abs_mul, abs_mul, abs_mul, hs1, one_mul, abs_of_pos (pow_pos lp.hδ_pos 3)]
      have h2 : lp.δ ^ 3 * |2 - lp.k| * |lp.d| ≤ 1 * r * r := by
        refine mul_le_mul (mul_le_mul hδ3 hk_d.le (abs_nonneg _) zero_le_one) hd_d.le
          (abs_nonneg _) (mul_nonneg zero_le_one hr_pos.le)
      have hr_rg : r ≤ op.r_g / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hr_14 : r ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hrr : 1 * r * r ≤ op.r_g / 2 := by
        rw [one_mul]
        exact (mul_le_mul hr_14 hr_rg hr_pos.le (by norm_num)).trans (by linarith [op.hr_g_pos])
      exact (h2.trans hrr).trans_lt (half_lt_self op.hr_g_pos)
    exact max_lt hA_bd (max_lt hB_bd hC_bd)
  have hθ_mem : thetaPos lp z₀ m ∈ Metric.ball op.θ_lim op.r_θ := by
    have hE_diff := hE_close p (hp.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      havail hk wr ib hCF_eq m ham hm_lt
    have hθ_lim_eq : -wellV0 b₀ c₀ s c_lim (z₀ ^ 2) / 2 = op.θ_lim := op.hθ_lim_eq.symm
    rw [← hc_lim, hθ_lim_eq] at hE_diff
    have hE_abs := abs_lt.1 hE_diff
    have hE_pos : 0 < innerE lp z₀ m := by
      have hmz₀ : m < z₀ := hm_lt.trans hm_hi_lt
      have h1 := (ib.hE_bd m z₀ ham.le hmz₀.le le_rfl).1
      have hω2 : 0 < omega lp z₀ ^ 2 := sq_pos_of_pos (omega_pos_of_pos (ib.ha_nn.trans_lt (ham.trans hmz₀)))
      have hpos1 : 0 < (ib.c_F / 512) * (z₀ - m) * (z₀ - a) * omega lp z₀ ^ 2 :=
        mul_pos (mul_pos (mul_pos (div_pos ib.hcF_pos (by norm_num)) (sub_pos.2 hmz₀))
          (sub_pos.2 (ham.trans hmz₀))) hω2
      exact hpos1.trans_le h1
    have hθb := thetaBranch_bounds ib (Or.inl rfl) ham (hm_lt.trans hm_hi_lt) le_rfl
    have hK1_eq : 3 * (16 * Real.sqrt (2 * ib.C_F) / ib.c_F) * ib.e = K_1c * ib.e := by
      dsimp [K_1c]; rw [hcF_eq, hCF_eq]
    have hθ_diff : |thetaPos lp z₀ m - innerE lp z₀ m| ≤ K_1c * ib.e * innerE lp z₀ m := by
      change |thetaBranch lp 1 z₀ m - innerE lp z₀ m| ≤ K_1c * ib.e * innerE lp z₀ m
      rw [hK1_eq] at hθb
      exact abs_le.2 ⟨by linarith [hθb.1], by linarith [hθb.2]⟩
    have he_lt_rk : ib.e < 12 * r_k := by
      have hr_rk : r ≤ r_k / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hb1_rk : b₁ ≤ r_k / 2 := (min_le_right _ _).trans (min_le_right _ _)
      rw [he_eq]
      linarith [hα_d, hk_d, hB_lt]
    have hK_prod : K_1c * ib.e * innerE lp z₀ m < op.r_θ / 2 := by
      have hK1c_nn : 0 ≤ K_1c := by dsimp [K_1c]; positivity
      have hE_le : innerE lp z₀ m ≤ θ_cap := by dsimp [θ_cap]; linarith [hE_abs.2]
      have hden : 0 < 2 * (12 * K_1c * θ_cap + 1) := by positivity
      calc K_1c * ib.e * innerE lp z₀ m
          ≤ K_1c * (12 * r_k) * θ_cap :=
            mul_le_mul (mul_le_mul_of_nonneg_left he_lt_rk.le hK1c_nn) hE_le hE_pos.le (by positivity)
        _ = (12 * K_1c * θ_cap) * (op.r_θ / (2 * (12 * K_1c * θ_cap + 1))) := by dsimp [r_k]; ring
        _ < (12 * K_1c * θ_cap + 1) * (op.r_θ / (2 * (12 * K_1c * θ_cap + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one _) (div_pos op.hr_θ_pos hden)
        _ = op.r_θ / 2 := by field_simp [hden.ne']
    rw [Metric.mem_ball, Real.dist_eq]
    exact (abs_sub_le (thetaPos lp z₀ m) (innerE lp z₀ m) op.θ_lim).trans_lt (by linarith)
  exact ⟨⟨hfp_mem, hg_mem⟩, hθ_mem⟩

private lemma sigma_le_one_of_dist {b₀ c₀ s : ℝ} (hs : s = 1 ∨ s = -1) {p : NormalParams}
    (hk : 0 < p.k) (h14 : dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < 1 / 4) :
    (wellLienard c₀ s hs p hk).σ ≤ 1 := by
  by_cases hdt : s = -1 ∧ c₀ = 0 ∧ p.c < 0
  · rw [wellLienard_sigma_dist hdt]
    have hcomp := np_norm_components_le (p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩)
    have hdist_norm : ‖p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩‖ < 1 / 4 := by simpa [dist_eq_norm] using h14
    have hc_d : |p.c - c₀| < 1 / 4 := (hcomp.2.2.2.1).trans_lt hdist_norm
    rw [hdt.2.1, sub_zero] at hc_d; linarith [(abs_lt.1 hc_d).1]
  · rw [wellLienard_sigma_fin hdt]

private lemma T_int_seq_asymptotics {b₀ c₀ s c_lim r b₁ m_hi c_F C_F : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s))
    (hm_hi_pos : 0 < m_hi) (hm_hi_lt : m_hi < wellZ0 b₀ c₀ s) (hcF : 0 < c_F) (hCF : 0 < C_F)
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    (hp_ev : ∀ᶠ n in atTop, dist (p n) ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r)
    (hB_ev : ∀ᶠ n in atTop, |(wellLienard c₀ s hs (p n) (hk n)).B| < b₁)
    (hdom_all : ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
      ¬ isUnavailableSide b₀ c₀ s p.c → ∀ (hk : 0 < p.k) (wr : WellRootData (wellLienard c₀ s hs p hk)),
        let lp := wellLienard c₀ s hs p hk
        let a := if lp.d = 0 then 0 else wr.L ^ (1 / lp.k)
        |lp.B| < b₁ → ∃ ib : InnerBounds lp a (wellZ0 b₀ c₀ s),
          ib.c_F = c_F ∧ ib.C_F = C_F ∧ ib.e = 12 * (|p.α| + |2 - p.k| + |lp.B|) ∧
          a < wr.p_ν ^ (1 / lp.k) ∧ ∀ m : ℝ, a < m → m < m_hi → OuterDomMem op lp m)
    {m : ℕ → ℝ}
    (hm_gt : ∀ n, (if (wellLienard c₀ s hs (p n) (hk n)).d = 0 then 0
      else (wr n).L ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k)) < m n)
    (hm0 : Tendsto m atTop (𝓝 0)) :
    Tendsto (fun n => T_int (wellLienard c₀ s hs (p n) (hk n)) (wellZ0 b₀ c₀ s) (m n) 0) atTop atTop ∧
    Tendsto (fun n =>
      T_int (wellLienard c₀ s hs (p n) (hk n)) (wellZ0 b₀ c₀ s) (m n) 1 /
        T_int (wellLienard c₀ s hs (p n) (hk n)) (wellZ0 b₀ c₀ s) (m n) 0) atTop (𝓝 0) := by
  let z₀ := wellZ0 b₀ c₀ s
  have hz₀_pos : 0 < z₀ := wellZ0_pos hval hs hnot_pos
  have hz₀_le1 : z₀ ≤ 1 := (wellZ0_le_quarter b₀ c₀ s).trans (by norm_num)
  have h14_ev : ∀ᶠ n in atTop, dist (p n) ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < 1 / 4 :=
    hp.eventually (Metric.ball_mem_nhds (⟨2, 1, b₀, c₀, 0, 0, 0⟩ : NormalParams) (by norm_num : (0 : ℝ) < 1 / 4))
  have hm_hi_ev : ∀ᶠ n in atTop, m n < m_hi := hm0.eventually (Iio_mem_nhds hm_hi_pos)
  have hm_2_ev : ∀ᶠ n in atTop, 2 * m n ≤ z₀ := by
    filter_upwards [hm0.eventually (Iio_mem_nhds (show (0 : ℝ) < z₀ / 2 by linarith))] with n hn; linarith
  have hm_pos_ev : ∀ᶠ n in atTop, 0 < m n := Eventually.of_forall fun n => by
    have ha_nn : 0 ≤ if (wellLienard c₀ s hs (p n) (hk n)).d = 0 then 0
        else (wr n).L ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k) := by
      split_ifs; exact le_rfl; exact Real.rpow_nonneg (wr n).hL_nonneg _
    exact ha_nn.trans_lt (hm_gt n)
  have hT0_log_bd : ∀ᶠ n in atTop,
      (2 / Real.sqrt (6 * C_F)) * Real.log (z₀ / (2 * m n)) ≤
        T_int (wellLienard c₀ s hs (p n) (hk n)) z₀ (m n) 0 := by
    filter_upwards [hp_ev, hB_ev, h14_ev, hm_2_ev, hm_hi_ev] with n hpn hBn h14n h2mn _
    obtain ⟨ib, _, hCF_eq, _, _, _⟩ := hdom_all (p n) hpn (havail n) (hk n) (wr n) hBn
    have hσ_le1 := sigma_le_one_of_dist hs (hk n) h14n
    simpa [hCF_eq] using T_int_zero_log_lower ib hσ_le1 hz₀_le1 (hm_gt n) h2mn
  have hlog_top : Tendsto (fun n => Real.log (z₀ / (2 * m n))) atTop atTop := by
    have hdiv_top : Tendsto (fun n => z₀ / (2 * m n)) atTop atTop := by
      rw [Filter.tendsto_atTop]; intro M
      let ε_m : ℝ := min 1 (z₀ / (2 * max M 1))
      have hεm_pos : 0 < ε_m := by positivity
      filter_upwards [hm0.eventually (Iio_mem_nhds hεm_pos), hm_pos_ev] with n hmn hmpos
      have h1 : m n < z₀ / (2 * max M 1) := hmn.trans_le (min_le_right _ _)
      have h2 : m n * (2 * max M 1) < z₀ := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * max M 1)).1 h1
      exact (le_max_left M 1).trans ((le_div_iff₀ (by linarith)).2 (by linarith))
    exact Real.tendsto_log_atTop.comp hdiv_top
  have hT0_top : Tendsto (fun n => T_int (wellLienard c₀ s hs (p n) (hk n)) z₀ (m n) 0) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro M
    have h1 := hlog_top.eventually (Filter.Ici_mem_atTop (M * Real.sqrt (6 * C_F) / 2))
    filter_upwards [hT0_log_bd, h1] with n hbd hlg
    have hCF_pos : 0 < Real.sqrt (6 * C_F) := Real.sqrt_pos.2 (by linarith)
    have h2 : M ≤ (2 / Real.sqrt (6 * C_F)) * Real.log (z₀ / (2 * m n)) := by
      rw [show (2 / Real.sqrt (6 * C_F)) * Real.log (z₀ / (2 * m n)) =
        Real.log (z₀ / (2 * m n)) / (Real.sqrt (6 * C_F) / 2) by ring, le_div_iff₀ (by positivity)]
      linarith
    exact h2.trans hbd
  refine ⟨hT0_top, ?_⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  let r₁ : ℝ := min (z₀ / 2) ((ε / 2) ^ (4 / 7 : ℝ))
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_le : r₁ ≤ z₀ := (min_le_left _ _).trans (half_lt_self hz₀_pos).le
  have hr₁_pow : r₁ ^ (7 / 4 : ℝ) ≤ ε / 2 := by
    have h1 : r₁ ≤ (ε / 2) ^ (4 / 7 : ℝ) := min_le_right _ _
    have h2 := Real.rpow_le_rpow hr₁_pos.le h1 (by norm_num : (0 : ℝ) ≤ 7 / 4)
    rwa [← Real.rpow_mul (by positivity), show (4 / 7 : ℝ) * (7 / 4) = 1 by norm_num, Real.rpow_one] at h2
  let C_tail : ℝ := z₀ * (2 / (Real.sqrt (c_F / 512) * (r₁ / 2) * Real.sqrt (r₁ ^ (9 / 4 : ℝ))))
  have hCtail_pos : 0 < C_tail := by positivity
  have hT0_big := hT0_top.eventually (Filter.Ioi_mem_atTop (2 * C_tail / ε))
  have hm_r1_ev := hm0.eventually (Iio_mem_nhds (half_pos hr₁_pos))
  filter_upwards [hp_ev, hB_ev, hm_hi_ev, hT0_big, hm_r1_ev] with n hpn hBn hmh hT0b hmr1
  obtain ⟨ib, hcF_eq, _, _, _, _⟩ := hdom_all (p n) hpn (havail n) (hk n) (wr n) hBn
  have hmz₀ : m n < z₀ := hmh.trans hm_hi_lt
  have hT0_pos := T_int_pos ib (hm_gt n) hmz₀ 0
  have hT1_pos := T_int_pos ib (hm_gt n) hmz₀ 1
  have hup := T_int_one_upper ib hz₀_le1 (hm_gt n) hr₁_pos hmr1 hr₁_le
  rw [hcF_eq] at hup
  have hdiv : T_int (wellLienard c₀ s hs (p n) (hk n)) z₀ (m n) 1 /
      T_int (wellLienard c₀ s hs (p n) (hk n)) z₀ (m n) 0 ≤
      r₁ ^ (7 / 4 : ℝ) + C_tail / T_int (wellLienard c₀ s hs (p n) (hk n)) z₀ (m n) 0 := by
    rw [div_le_iff₀ hT0_pos, add_mul, div_mul_cancel₀ _ hT0_pos.ne']; exact hup
  have htail_lt : C_tail / T_int (wellLienard c₀ s hs (p n) (hk n)) z₀ (m n) 0 < ε / 2 := by
    rw [div_lt_iff₀ hT0_pos]; have := (div_lt_iff₀ hε).1 hT0b; linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hT1_pos hT0_pos)]; linarith

private lemma eta_area_seq_bound {b₀ c₀ s c_lim r b₁ m_hi c_F C_F : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hc0_eq : c₀ = 0 → b₀ = -2)
    (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    (hc_lim : c_lim = if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s))
    (hm_hi_pos : 0 < m_hi) (hm_hi_lt : m_hi < wellZ0 b₀ c₀ s) (hCF : 0 < C_F)
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n))
    (hso_m0 : Tendsto (fun n => (so n).m) atTop (𝓝 0))
    (hp_ev : ∀ᶠ n in atTop, dist (p n) ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r)
    (hB_ev : ∀ᶠ n in atTop, |(wellLienard c₀ s hs (p n) (hk n)).B| < b₁)
    (hdom_all : ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
      ¬ isUnavailableSide b₀ c₀ s p.c → ∀ (hk : 0 < p.k) (wr : WellRootData (wellLienard c₀ s hs p hk)),
        let lp := wellLienard c₀ s hs p hk
        let a := if lp.d = 0 then 0 else wr.L ^ (1 / lp.k)
        |lp.B| < b₁ → ∃ ib : InnerBounds lp a (wellZ0 b₀ c₀ s),
          ib.c_F = c_F ∧ ib.C_F = C_F ∧ ib.e = 12 * (|p.α| + |2 - p.k| + |lp.B|) ∧
          a < wr.p_ν ^ (1 / lp.k) ∧ ∀ m : ℝ, a < m → m < m_hi → OuterDomMem op lp m)
    {m : ℕ → ℝ}
    (hm_gt : ∀ n, (if (wellLienard c₀ s hs (p n) (hk n)).d = 0 then 0
      else (wr n).L ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k)) < m n)
    (hm_le : ∀ᶠ n in atTop, m n ≤ (so n).m)
    (hm_pos_ev : ∀ᶠ n in atTop, 0 < m n) :
    ∃ C_J1 C_J2 : ℝ, 0 ≤ C_J1 ∧ 0 ≤ C_J2 ∧
      ∀ᶠ n in atTop, η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) ≤
        C_J1 * m n ^ (-1 / 4 : ℝ) + C_J2 := by
  let z₀ := wellZ0 b₀ c₀ s
  have hz₀_pos : 0 < z₀ := wellZ0_pos hval hs hnot_pos
  have hz₀_le1 : z₀ ≤ 1 := (wellZ0_le_quarter b₀ c₀ s).trans (by norm_num)
  obtain ⟨r_lim, hr_lim, C_S, _, _, hCS_pos, _, _, hlim_all⟩ :=
    lem_limits hval hc0_eq hs hnot_pos (by norm_num : (0 : ℝ) < 1 / 4)
  have hp_lim_ev : ∀ᶠ n in atTop, dist (p n) ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r_lim :=
    hp.eventually (Metric.ball_mem_nhds (⟨2, 1, b₀, c₀, 0, 0, 0⟩ : NormalParams) hr_lim)
  obtain ⟨hn_t, hJ0_tend, _, _, _, _⟩ :=
    boundary_area_limits hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hso_m0
  rw [← hc_lim] at hn_t hJ0_tend
  have hnav_clim := wellParams_nav_clim (b₀ := b₀) hnot_pos
  have hJ0_pos : 0 < wellJ_bnd b₀ c₀ s c_lim 0 :=
    (wellJ_bnd_tendsto hval hs (hc_lim ▸ hnav_clim)).1
  have hJ0_ev : ∀ᶠ n in atTop, wellJ_bnd b₀ c₀ s c_lim 0 / 2 <
      J_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) 0 :=
    hJ0_tend.eventually (Ioi_mem_nhds (half_lt_self hJ0_pos))
  have hzlim_gt : z₀ < Real.sqrt (wellZlim b₀ c₀ s c_lim) := by
    have h1 := wellZ0_lt_sqrt_wellPlim hval hs hnot_pos
    rw [← hc_lim] at h1
    have hP_pos := (well_limit_props hval hs (hc_lim ▸ hnav_clim)).1
    have hPZ := (well_limit_props hval hs (hc_lim ▸ hnav_clim)).2.1
    exact h1.trans ((half_lt_self (Real.sqrt_pos.2 hP_pos)).trans (Real.sqrt_lt_sqrt hP_pos.le hPZ))
  have hn_gt_ev : ∀ᶠ n in atTop, z₀ < (so n).n := hn_t.eventually (Ioi_mem_nhds hzlim_gt)
  have hn_hi_ev : ∀ᶠ n in atTop, (so n).n ≤ Real.sqrt (wellZlim b₀ c₀ s c_lim) + 1 :=
    hn_t.eventually (Iic_mem_nhds (lt_add_one _))
  let N_hi : ℝ := Real.sqrt (wellZlim b₀ c₀ s c_lim) + 1
  let M_out : ℝ := C_S * N_hi * Real.sqrt (1 + N_hi ^ (9 / 4 : ℝ))
  let C_J1 : ℝ := 8 * Real.sqrt (3 * C_F) * Real.sqrt (1 + z₀ ^ (7 / 4 : ℝ)) / (wellJ_bnd b₀ c₀ s c_lim 0 / 2)
  let C_J2 : ℝ := (N_hi - z₀) * z₀ ^ (-9 / 4 : ℝ) * (2 * M_out) / (wellJ_bnd b₀ c₀ s c_lim 0 / 2)
  have hM_out_nn : 0 ≤ M_out := mul_nonneg (mul_nonneg hCS_pos.le
    (by linarith [Real.sqrt_nonneg (wellZlim b₀ c₀ s c_lim)])) (Real.sqrt_nonneg _)
  have hCJ1_nn : 0 ≤ C_J1 := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)) (half_pos hJ0_pos).le
  have hCJ2_nn : 0 ≤ C_J2 := div_nonneg (mul_nonneg (mul_nonneg
    (by linarith [hzlim_gt, Real.sqrt_nonneg (wellZlim b₀ c₀ s c_lim)]) (Real.rpow_nonneg hz₀_pos.le _))
    (mul_nonneg (by norm_num) hM_out_nn)) (half_pos hJ0_pos).le
  have h14_ev : ∀ᶠ n in atTop, dist (p n) ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < 1 / 4 :=
    hp.eventually (Metric.ball_mem_nhds (⟨2, 1, b₀, c₀, 0, 0, 0⟩ : NormalParams) (by norm_num : (0 : ℝ) < 1 / 4))
  have hso_m_ev : ∀ᶠ n in atTop, (so n).m < m_hi := hso_m0.eventually (Iio_mem_nhds hm_hi_pos)
  refine ⟨C_J1, C_J2, hCJ1_nn, hCJ2_nn, ?_⟩
  filter_upwards [hp_ev, hB_ev, h14_ev, hp_lim_ev, hso_m_ev, hm_le, hm_pos_ev, hn_gt_ev, hn_hi_ev, hJ0_ev] with
      n hpn hBn h14n hplim hsom hmle hmpos hngt hnhi hJ0n
  let lp := wellLienard c₀ s hs (p n) (hk n)
  obtain ⟨ib, _, hCF_eq, _, _, _⟩ := hdom_all (p n) hpn (havail n) (hk n) (wr n) hBn
  obtain ⟨hk', wr', _, _, _, _, hlim_so⟩ := hlim_all (p n) hplim (havail n)
  have hside_s : ∀ q ∈ Γ n, 0 < lp.s * q.1 := fun q hq => hside n q hq
  obtain ⟨so'⟩ := (wellLienard c₀ s hs (p n) hk').exists_single_oval_of_well wr' (hΓ n) hside_s
  have hbr := singleOval_branches_eq (so n) so'
  have hlim_n := hlim_so (Γ n) (hΓ n) hside_s so'
  have hσ_le1 := sigma_le_one_of_dist hs (hk n) h14n
  have hM_bd : ∀ z ∈ Set.Icc z₀ (so n).n, (so n).v_pos z ≤ M_out ∧ (so n).v_neg z ≤ M_out := fun z hz => by
    have hz_mn : z ∈ Set.Icc (so n).m (so n).n := ⟨(hsom.trans hm_hi_lt).le.trans hz.1, hz.2⟩
    have hz' : z ∈ Set.Icc so'.m so'.n := ⟨by rw [← hbr.1]; exact hz_mn.1, by rw [← hbr.2.1]; exact hz_mn.2⟩
    have hsp := hlim_n.2.1 z hz'
    have hz_le_N : z ≤ N_hi := hz.2.trans hnhi
    have hN_gt1 : 1 ≤ N_hi := by linarith [Real.sqrt_nonneg (wellZlim b₀ c₀ s c_lim)]
    have hω_le : Real.sqrt (lp.σ + z ^ lp.k) ≤ Real.sqrt (1 + N_hi ^ (9 / 4 : ℝ)) := by
      apply Real.sqrt_le_sqrt
      have h1 : z ^ lp.k ≤ N_hi ^ (9 / 4 : ℝ) :=
        (Real.rpow_le_rpow (hz₀_pos.trans_le hz.1).le hz_le_N lp.hk_pos.le).trans
          (Real.rpow_le_rpow_of_exponent_le hN_gt1 ib.hk_hi)
      linarith
    have hN_nn : 0 ≤ N_hi := by linarith [hz₀_pos, Real.sqrt_nonneg (wellZlim b₀ c₀ s c_lim)]
    have hCSz : C_S * z * Real.sqrt (lp.σ + z ^ lp.k) ≤ M_out :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz_le_N hCS_pos.le) hω_le
        (Real.sqrt_nonneg _) (mul_nonneg hCS_pos.le hN_nn)
    have hv_eq := hbr.2.2 z hz_mn
    exact ⟨by rw [hv_eq.1]; exact hsp.1.trans hCSz, by rw [hv_eq.2]; exact hsp.2.trans hCSz⟩
  have hJ_n1 := J_area_neg1_bound (so n) ib hz₀_le1 ((hm_gt n).trans_le hmle) (hsom.trans hm_hi_lt) hngt hM_out_nn hM_bd
  rw [hCF_eq] at hJ_n1
  have hω_le : omega lp z₀ ≤ Real.sqrt (1 + z₀ ^ (7 / 4 : ℝ)) := by
    dsimp [omega]; apply Real.sqrt_le_sqrt
    linarith [Real.rpow_le_rpow_of_exponent_ge hz₀_pos hz₀_le1 ib.hk_lo]
  have hs_le : (so n).m ^ (-1 / 4 : ℝ) ≤ m n ^ (-1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hmpos hmle (by norm_num)
  have hnum : J_area lp (wr n) (so n) (-1) ≤
      8 * Real.sqrt (3 * C_F) * Real.sqrt (1 + z₀ ^ (7 / 4 : ℝ)) * m n ^ (-1 / 4 : ℝ) +
      (N_hi - z₀) * z₀ ^ (-9 / 4 : ℝ) * (2 * M_out) := by
    have h1 : 8 * Real.sqrt (3 * C_F) * omega lp z₀ * (so n).m ^ (-1 / 4 : ℝ) ≤
        8 * Real.sqrt (3 * C_F) * Real.sqrt (1 + z₀ ^ (7 / 4 : ℝ)) * m n ^ (-1 / 4 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hω_le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) hs_le
        (Real.rpow_nonneg (so n).hm_pos.le _) (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    have h2 : ((so n).n - z₀) * z₀ ^ (-9 / 4 : ℝ) * (2 * M_out) ≤
        (N_hi - z₀) * z₀ ^ (-9 / 4 : ℝ) * (2 * M_out) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hz₀_pos.le _))
        (mul_nonneg (by norm_num) hM_out_nn)
    linarith
  have hJ0_pos_n : 0 < wellJ_bnd b₀ c₀ s c_lim 0 / 2 := half_pos hJ0_pos
  dsimp [η_area, C_J1, C_J2]
  calc J_area lp (wr n) (so n) (-1) / J_area lp (wr n) (so n) 0
      ≤ J_area lp (wr n) (so n) (-1) / (wellJ_bnd b₀ c₀ s c_lim 0 / 2) :=
        div_le_div_of_nonneg_left (J_area_pos _ _ _ (-1)).le hJ0_pos_n hJ0n.le
    _ ≤ (8 * Real.sqrt (3 * C_F) * Real.sqrt (1 + z₀ ^ (7 / 4 : ℝ)) * m n ^ (-1 / 4 : ℝ) +
          (N_hi - z₀) * z₀ ^ (-9 / 4 : ℝ) * (2 * M_out)) / (wellJ_bnd b₀ c₀ s c_lim 0 / 2) :=
        div_le_div_of_nonneg_right hnum hJ0_pos_n.le
    _ = _ := by ring

private lemma lem_two_wC_bound {b₀ c₀ s c_lim r b₁ m_hi c_F C_F : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s))
    (hm_hi_pos : 0 < m_hi) (hm_hi_lt : m_hi < wellZ0 b₀ c₀ s) (hcF : 0 < c_F) (hCF : 0 < C_F)
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    (hp_ev : ∀ᶠ n in atTop, dist (p n) ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r)
    (hB_ev : ∀ᶠ n in atTop, |(wellLienard c₀ s hs (p n) (hk n)).B| < b₁)
    (hdom_all : ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
      ¬ isUnavailableSide b₀ c₀ s p.c → ∀ (hk : 0 < p.k) (wr : WellRootData (wellLienard c₀ s hs p hk)),
        let lp := wellLienard c₀ s hs p hk
        let a := if lp.d = 0 then 0 else wr.L ^ (1 / lp.k)
        |lp.B| < b₁ → ∃ ib : InnerBounds lp a (wellZ0 b₀ c₀ s),
          ib.c_F = c_F ∧ ib.C_F = C_F ∧ ib.e = 12 * (|p.α| + |2 - p.k| + |lp.B|) ∧
          a < wr.p_ν ^ (1 / lp.k) ∧ ∀ m : ℝ, a < m → m < m_hi → OuterDomMem op lp m)
    {m : ℕ → ℝ}
    (hm_gt : ∀ n, (if (wellLienard c₀ s hs (p n) (hk n)).d = 0 then 0
      else (wr n).L ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k)) < m n)
    (hm0 : Tendsto m atTop (𝓝 0))
    (hL0 : ∀ᶠ n in atTop, L_crit op (wellLienard c₀ s hs (p n) (hk n)) (m n) = 0)
    {μ : ℕ → ℝ} (hμ_ne : ∀ n, μ n ≠ 0)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w₀))
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2) :
    let W_bd := |w₀.1| + |w₀.2.1| + |w₀.2.2| + 1
    ∃ K_w ≥ (0 : ℝ),
      (∀ᶠ n in atTop, |(w n).2.2| ≤ W_bd * K_w * m n ^ (5 / 4 : ℝ)) ∧
      w₀.2.2 = 0 := by
  let z₀ := wellZ0 b₀ c₀ s
  have hz₀_pos : 0 < z₀ := wellZ0_pos hval hs hnot_pos
  have hz₀_le1 : z₀ ≤ 1 := (wellZ0_le_quarter b₀ c₀ s).trans (by norm_num)
  let W_bd : ℝ := |w₀.1| + |w₀.2.1| + |w₀.2.2| + 1
  have hW_nn : 0 ≤ W_bd := by dsimp [W_bd]; positivity
  have hwA_t := (continuous_fst.tendsto w₀).comp hw
  have hwB_t := ((continuous_fst.comp continuous_snd).tendsto w₀).comp hw
  have hwC_t := ((continuous_snd.comp continuous_snd).tendsto w₀).comp hw
  have hw_bd_ev : ∀ᶠ n in atTop, |(w n).1| + |(w n).2.1| + |(w n).2.2| ≤ W_bd := by
    have h1 := hwA_t.eventually (Metric.ball_mem_nhds w₀.1 (by norm_num : (0 : ℝ) < 1 / 3))
    have h2 := hwB_t.eventually (Metric.ball_mem_nhds w₀.2.1 (by norm_num : (0 : ℝ) < 1 / 3))
    have h3 := hwC_t.eventually (Metric.ball_mem_nhds w₀.2.2 (by norm_num : (0 : ℝ) < 1 / 3))
    filter_upwards [h1, h2, h3] with n ha hb hc
    rw [Real.dist_eq] at ha hb hc
    dsimp only [Function.comp_apply] at ha hb hc
    have := abs_sub_abs_le_abs_sub (w n).1 w₀.1
    have := abs_sub_abs_le_abs_sub (w n).2.1 w₀.2.1
    have := abs_sub_abs_le_abs_sub (w n).2.2 w₀.2.2
    dsimp [W_bd]; linarith
  have h14_ev : ∀ᶠ n in atTop, dist (p n) ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < 1 / 4 :=
    hp.eventually (Metric.ball_mem_nhds (⟨2, 1, b₀, c₀, 0, 0, 0⟩ : NormalParams) (by norm_num : (0 : ℝ) < 1 / 4))
  have hm_hi_ev : ∀ᶠ n in atTop, m n < m_hi := hm0.eventually (Iio_mem_nhds hm_hi_pos)
  have hm_3_ev : ∀ᶠ n in atTop, 3 * m n ≤ z₀ := by
    filter_upwards [hm0.eventually (Iio_mem_nhds (show (0 : ℝ) < z₀ / 3 by linarith))] with n hn; linarith
  let K_rat : ℝ := 2 ^ (9 / 4 : ℝ) +
    4 * 486 * Real.sqrt (3 * C_F) / Real.sqrt (c_F / 512) * (2 * Real.sqrt (z₀ / 2))
  let K_inv : ℝ := 486 * Real.sqrt (3 * C_F) * Real.sqrt (1 + z₀ ^ (7 / 4 : ℝ)) / 2
  let K_w : ℝ := K_rat + op.C_P * (1 + Real.sqrt (2 : ℝ)) * K_inv
  have hKrat_nn : 0 ≤ K_rat := by positivity
  have hKinv_nn : 0 ≤ K_inv := by positivity
  have hKw_nn : 0 ≤ K_w := add_nonneg hKrat_nn (mul_nonneg (mul_nonneg op.hC_P_pos.le (by positivity)) hKinv_nn)
  have hwC_bound_ev : ∀ᶠ n in atTop, |(w n).2.2| ≤ W_bd * K_w * m n ^ (5 / 4 : ℝ) := by
    filter_upwards [hp_ev, hB_ev, h14_ev, hm_hi_ev, hm_3_ev, hL0, hw_bd_ev] with
        n hpn hBn h14n hmh h3m hL_n hwbd
    obtain ⟨ib, hcF_eq, hCF_eq, _, _, hdom_fn⟩ := hdom_all (p n) hpn (havail n) (hk n) (wr n) hBn
    let lp := wellLienard c₀ s hs (p n) (hk n)
    have hmz₀ : m n < z₀ := hmh.trans hm_hi_lt
    have hm_pos : 0 < m n := ib.ha_nn.trans_lt (hm_gt n)
    have hm_le1 : m n ≤ 1 := hmz₀.le.trans hz₀_le1
    have hσ_le1 := sigma_le_one_of_dist hs (hk n) h14n
    have hω_le : omega lp z₀ ≤ Real.sqrt (1 + z₀ ^ (7 / 4 : ℝ)) := by
      dsimp [omega]; apply Real.sqrt_le_sqrt
      linarith [Real.rpow_le_rpow_of_exponent_ge hz₀_pos hz₀_le1 ib.hk_lo]
    have hrat := T_int_ratio_bound ib hz₀_le1 (hm_gt n) h3m
    rw [hcF_eq, hCF_eq] at hrat
    have hrat1 : T_int lp z₀ (m n) 0 / T_int lp z₀ (m n) (-1) ≤ K_rat * m n ^ (5 / 4 : ℝ) := hrat.1
    have hrat2 : 1 / T_int lp z₀ (m n) (-1) ≤
        (486 * Real.sqrt (3 * C_F) * omega lp z₀ / 2) * m n ^ (7 / 4 : ℝ) := hrat.2
    have hT1_le_T0 : T_int lp z₀ (m n) 1 ≤ T_int lp z₀ (m n) 0 := by
      refine intervalIntegral.integral_mono_on hmz₀.le (T_int_integrable ib (hm_gt n) hmz₀ 1)
        (T_int_integrable ib (hm_gt n) hmz₀ 0) fun z hz => ?_
      simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, Real.rpow_zero, one_mul]
      exact mul_le_of_le_one_left (inv_vSum_nonneg_on ib (hm_gt n) hz.1 hz.2)
        (Real.rpow_le_one (hm_pos.trans_le hz.1).le (hz.2.trans hz₀_le1) lp.hk_pos.le)
    have hTn_pos : 0 < T_int lp z₀ (m n) (-1) := T_int_pos ib (hm_gt n) hmz₀ (-1)
    have hR_bd : |R_1 op lp (m n)| ≤ op.C_P * |μ n| * W_bd := by
      have heqP := (op.eq_Pouter _ (hdom_fn (m n) (hm_gt n) hmh)).1
      have hnorm : ‖(lp.A, lp.B, lp.C)‖ ≤ |μ n| * W_bd := by
        rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          hA n, hB n, hC n, abs_mul, abs_mul, abs_mul]
        exact max_le (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (w n).2.1, abs_nonneg (w n).2.2]) (abs_nonneg _))
          (max_le (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (w n).1, abs_nonneg (w n).2.2]) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (w n).1, abs_nonneg (w n).2.1]) (abs_nonneg _)))
      dsimp [R_1]; rw [mul_assoc]
      change |Real.log _| ≤ op.C_P * (|μ n| * W_bd)
      exact heqP.trans (mul_le_mul_of_nonneg_left hnorm op.hC_P_pos.le)
    have hL_eq : (w n).2.2 * T_int lp z₀ (m n) (-1) =
        -((w n).1 * T_int lp z₀ (m n) 0 + (w n).2.1 * T_int lp z₀ (m n) 1 + R_1 op lp (m n) / μ n) := by
      dsimp [L_crit] at hL_n; rw [hA n, hB n, hC n] at hL_n
      have h1 : μ n * ((w n).1 * T_int lp z₀ (m n) 0 + (w n).2.1 * T_int lp z₀ (m n) 1 +
          (w n).2.2 * T_int lp z₀ (m n) (-1) + R_1 op lp (m n) / μ n) = 0 := by
        have hmne := hμ_ne n; field_simp [hmne]; linarith
      linarith [(mul_eq_zero.1 h1).resolve_left (hμ_ne n)]
    have hwC_div : |(w n).2.2| ≤ |(w n).1| * (T_int lp z₀ (m n) 0 / T_int lp z₀ (m n) (-1)) +
        |(w n).2.1| * (T_int lp z₀ (m n) 1 / T_int lp z₀ (m n) (-1)) +
        |R_1 op lp (m n) / μ n| * (1 / T_int lp z₀ (m n) (-1)) := by
      have h1 : |(w n).2.2| * T_int lp z₀ (m n) (-1) =
          |(w n).1 * T_int lp z₀ (m n) 0 + (w n).2.1 * T_int lp z₀ (m n) 1 + R_1 op lp (m n) / μ n| := by
        rw [← abs_of_pos hTn_pos, ← abs_mul, hL_eq, abs_neg]
      have h2 : |(w n).1 * T_int lp z₀ (m n) 0 + (w n).2.1 * T_int lp z₀ (m n) 1 + R_1 op lp (m n) / μ n| ≤
          |(w n).1| * T_int lp z₀ (m n) 0 + |(w n).2.1| * T_int lp z₀ (m n) 1 + |R_1 op lp (m n) / μ n| := by
        calc |(w n).1 * T_int lp z₀ (m n) 0 + (w n).2.1 * T_int lp z₀ (m n) 1 + R_1 op lp (m n) / μ n|
            ≤ |(w n).1 * T_int lp z₀ (m n) 0 + (w n).2.1 * T_int lp z₀ (m n) 1| + |R_1 op lp (m n) / μ n| := abs_add_le _ _
          _ ≤ |(w n).1 * T_int lp z₀ (m n) 0| + |(w n).2.1 * T_int lp z₀ (m n) 1| + |R_1 op lp (m n) / μ n| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ = |(w n).1| * T_int lp z₀ (m n) 0 + |(w n).2.1| * T_int lp z₀ (m n) 1 + |R_1 op lp (m n) / μ n| := by
              rw [abs_mul, abs_mul, abs_of_pos (T_int_pos ib (hm_gt n) hmz₀ 0), abs_of_pos (T_int_pos ib (hm_gt n) hmz₀ 1)]
      have hdiv_eq : (|(w n).1| * T_int lp z₀ (m n) 0 + |(w n).2.1| * T_int lp z₀ (m n) 1 + |R_1 op lp (m n) / μ n|) /
          T_int lp z₀ (m n) (-1) =
          |(w n).1| * (T_int lp z₀ (m n) 0 / T_int lp z₀ (m n) (-1)) +
          |(w n).2.1| * (T_int lp z₀ (m n) 1 / T_int lp z₀ (m n) (-1)) +
          |R_1 op lp (m n) / μ n| * (1 / T_int lp z₀ (m n) (-1)) := by field_simp [hTn_pos.ne']
      rw [← h1] at h2
      have hdiv := div_le_div_of_nonneg_right h2 hTn_pos.le
      rwa [mul_div_cancel_right₀ _ hTn_pos.ne', hdiv_eq] at hdiv
    have hRdiv_bd : |R_1 op lp (m n) / μ n| ≤ op.C_P * W_bd := by
      rw [abs_div, div_le_iff₀ (abs_pos.2 (hμ_ne n))]; linarith [hR_bd]
    have hinv_bd : 1 / T_int lp z₀ (m n) (-1) ≤ K_inv * m n ^ (5 / 4 : ℝ) := by
      have h1 : 486 * Real.sqrt (3 * C_F) * omega lp z₀ / 2 ≤ K_inv :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hω_le (by positivity)) (by norm_num)
      exact hrat2.trans (mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_ge hm_pos hm_le1 (by norm_num))
        (Real.rpow_nonneg hm_pos.le _) hKinv_nn)
    have hm54_nn : 0 ≤ m n ^ (5 / 4 : ℝ) := Real.rpow_nonneg hm_pos.le _
    have h1w : |(w n).1| + |(w n).2.1| ≤ W_bd := by linarith [abs_nonneg (w n).2.2]
    have h2c : op.C_P * K_inv ≤ op.C_P * (1 + Real.sqrt 2) * K_inv :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right op.hC_P_pos.le (by linarith [Real.sqrt_nonneg 2])) hKinv_nn
    have hw_c1 := mul_le_mul_of_nonneg_left hrat1 (abs_nonneg (w n).1)
    have hw_c2 := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hT1_le_T0 hTn_pos.le).trans hrat1) (abs_nonneg (w n).2.1)
    have hw_c3 := mul_le_mul hRdiv_bd hinv_bd (div_nonneg zero_le_one hTn_pos.le) (mul_nonneg op.hC_P_pos.le hW_nn)
    have hsum1 := mul_le_mul_of_nonneg_right h1w (mul_nonneg hKrat_nn hm54_nn)
    have hsum2 : op.C_P * W_bd * (K_inv * m n ^ (5 / 4 : ℝ)) ≤
        W_bd * ((op.C_P * (1 + Real.sqrt 2) * K_inv) * m n ^ (5 / 4 : ℝ)) := by
      calc op.C_P * W_bd * (K_inv * m n ^ (5 / 4 : ℝ))
          = W_bd * ((op.C_P * K_inv) * m n ^ (5 / 4 : ℝ)) := by ring
        _ ≤ W_bd * ((op.C_P * (1 + Real.sqrt 2) * K_inv) * m n ^ (5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2c hm54_nn) hW_nn
    calc |(w n).2.2| ≤ (|(w n).1| + |(w n).2.1|) * (K_rat * m n ^ (5 / 4 : ℝ)) + op.C_P * W_bd * (K_inv * m n ^ (5 / 4 : ℝ)) := by
          linarith [hwC_div, hw_c1, hw_c2, hw_c3]
      _ ≤ W_bd * (K_rat * m n ^ (5 / 4 : ℝ)) + W_bd * ((op.C_P * (1 + Real.sqrt 2) * K_inv) * m n ^ (5 / 4 : ℝ)) :=
          add_le_add hsum1 hsum2
      _ = W_bd * K_w * m n ^ (5 / 4 : ℝ) := by dsimp [K_w]; ring
  have hm54_t0 : Tendsto (fun n => m n ^ (5 / 4 : ℝ)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ (5 / 4 : ℝ)) 0 :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 4)).continuousAt
    rw [← Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0)]; exact hcont.tendsto.comp hm0
  have hbd0 : Tendsto (fun n => W_bd * K_w * m n ^ (5 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa using hm54_t0.const_mul (W_bd * K_w)
  have habs0 : Tendsto (fun n => |(w n).2.2|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd0
      (Eventually.of_forall fun _ => abs_nonneg _) hwC_bound_ev
  have habs0' : Tendsto (fun n => |(w n).2.2|) atTop (𝓝 |w₀.2.2|) :=
    continuous_abs.continuousAt.tendsto.comp hwC_t
  exact ⟨K_w, hKw_nn, hwC_bound_ev, abs_eq_zero.1 (tendsto_nhds_unique habs0' habs0)⟩

theorem lem_two {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n))
    (hso_m0 : Tendsto (fun n => (so n).m) atTop (𝓝 0))
    {c_lim : ℝ} (hc_lim : c_lim = if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s))
    {m : ℕ → ℝ}
    (hm_gt : ∀ n, (if (wellLienard c₀ s hs (p n) (hk n)).d = 0 then 0
      else (wr n).L ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k)) < m n)
    (hm_lt : ∀ n, m n < wellZ0 b₀ c₀ s)
    (hm_le : ∀ᶠ n in atTop, m n ≤ (so n).m)
    (hm0 : Tendsto m atTop (𝓝 0))
    (hL0 : ∀ᶠ n in atTop, L_crit op (wellLienard c₀ s hs (p n) (hk n)) (m n) = 0)
    {μ : ℕ → ℝ} (hμ_ne : ∀ n, μ n ≠ 0)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w₀))
    (hw_ne : w₀.1 ≠ 0 ∨ w₀.2.1 ≠ 0 ∨ w₀.2.2 ≠ 0)
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2) :
    w₀.2.2 = 0 ∧
    w₀.1 + w₀.2.1 * wellXiBnd b₀ c₀ s c_lim = 0 ∧
    w₀.1 ≠ 0 ∧ w₀.2.1 ≠ 0 ∧ w₀.1 * w₀.2.1 < 0 ∧
    (∀ᶠ n in atTop, 0 < (wellLienard c₀ s hs (p n) (hk n)).B *
      (wellLienard c₀ s hs (p n) (hk n)).C) ∧
    (∀ h ∈ Set.Ico (wellHctr b₀ c₀ s c_lim) 0,
      mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2 h ≠ 0) := by
  let z₀ := wellZ0 b₀ c₀ s
  obtain ⟨r, hr, b₁, hb₁, m_hi, hm_hi_pos, hm_hi_lt, c_F, C_F, hcF, hCF, hdom_all⟩ :=
    exists_outerDomMem_nhds hval hc0_eq hs hnot_pos hc_lim op
  have hB_t := eventually_B_tendsto_zero hval hc0_eq hs hnot_pos hp havail hk wr hΓ hside
  have hB_ev : ∀ᶠ n in atTop, |(wellLienard c₀ s hs (p n) (hk n)).B| < b₁ :=
    (hB_t.eventually (Metric.ball_mem_nhds 0 hb₁)).mono fun n h => by
      simpa [Metric.mem_ball, Real.dist_eq] using h
  have hp_ev : ∀ᶠ n in atTop, dist (p n) ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r :=
    hp.eventually (Metric.ball_mem_nhds (⟨2, 1, b₀, c₀, 0, 0, 0⟩ : NormalParams) hr)
  have hm_hi_ev : ∀ᶠ n in atTop, m n < m_hi := hm0.eventually (Iio_mem_nhds hm_hi_pos)
  obtain ⟨hT0_top, hT1_ratio0⟩ := T_int_seq_asymptotics hval hs hnot_pos op hm_hi_pos hm_hi_lt
    hcF hCF hp havail hk hp_ev hB_ev hdom_all hm_gt hm0
  obtain ⟨K_w, hKw_nn, hwC_bound_ev, hwC0⟩ := lem_two_wC_bound hval hs hnot_pos op hm_hi_pos hm_hi_lt
    hcF hCF hp havail hk hp_ev hB_ev hdom_all hm_gt hm0 hL0 hμ_ne hw hA hB hC
  have hm_pos_ev : ∀ᶠ n in atTop, 0 < m n := Eventually.of_forall fun n => by
    have ha_nn : 0 ≤ if (wellLienard c₀ s hs (p n) (hk n)).d = 0 then 0
        else (wr n).L ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k) := by
      split_ifs; exact le_rfl; exact Real.rpow_nonneg (wr n).hL_nonneg _
    exact ha_nn.trans_lt (hm_gt n)
  obtain ⟨C_J1, C_J2, hCJ1_nn, hCJ2_nn, heta_ev⟩ := eta_area_seq_bound hval hc0_eq hs hnot_pos hc_lim op
    hm_hi_pos hm_hi_lt hCF hp havail hk hΓ hside so hso_m0 hp_ev hB_ev hdom_all hm_gt hm_le hm_pos_ev
  obtain ⟨_, _, _, hxi_t, _, _⟩ :=
    boundary_area_limits hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hso_m0
  rw [← hc_lim] at hxi_t
  have hnav_clim := wellParams_nav_clim (b₀ := b₀) hnot_pos
  have hxi_pos : 0 < wellXiBnd b₀ c₀ s c_lim :=
    (wellJ_bnd_tendsto hval hs (hc_lim ▸ hnav_clim)).2.1
  have hwA_t := (continuous_fst.tendsto w₀).comp hw
  have hwB_t := ((continuous_fst.comp continuous_snd).tendsto w₀).comp hw
  let W_bd : ℝ := |w₀.1| + |w₀.2.1| + |w₀.2.2| + 1
  have hW_nn : 0 ≤ W_bd := by dsimp [W_bd]; positivity
  have hwC_eta0 : Tendsto (fun n => (w n).2.2 *
      η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n)) atTop (𝓝 0) := by
    have hm54_t0 : Tendsto (fun n => m n ^ (5 / 4 : ℝ)) atTop (𝓝 0) := by
      have hcont : ContinuousAt (fun x : ℝ => x ^ (5 / 4 : ℝ)) 0 :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 4)).continuousAt
      rw [← Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0)]; exact hcont.tendsto.comp hm0
    have hprod_ev : ∀ᶠ n in atTop,
        |(w n).2.2 * η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n)| ≤
          W_bd * K_w * C_J1 * m n + W_bd * K_w * C_J2 * m n ^ (5 / 4 : ℝ) := by
      filter_upwards [hwC_bound_ev, heta_ev, hm_pos_ev] with n hwCbd heta hmpos
      have heta_nn : 0 ≤ η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) :=
        div_nonneg (J_area_pos _ _ _ (-1)).le (J_area_pos _ _ _ 0).le
      have hrpow_id : m n ^ (5 / 4 : ℝ) * m n ^ (-1 / 4 : ℝ) = m n := by
        rw [← Real.rpow_add hmpos, show (5 / 4 : ℝ) + (-1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
      rw [abs_mul, abs_of_nonneg heta_nn]
      calc |(w n).2.2| * η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n)
          ≤ (W_bd * K_w * m n ^ (5 / 4 : ℝ)) * (C_J1 * m n ^ (-1 / 4 : ℝ) + C_J2) :=
            mul_le_mul hwCbd heta heta_nn (mul_nonneg (mul_nonneg hW_nn hKw_nn) (Real.rpow_nonneg hmpos.le _))
        _ = W_bd * K_w * C_J1 * (m n ^ (5 / 4 : ℝ) * m n ^ (-1 / 4 : ℝ)) +
            W_bd * K_w * C_J2 * m n ^ (5 / 4 : ℝ) := by ring
        _ = W_bd * K_w * C_J1 * m n + W_bd * K_w * C_J2 * m n ^ (5 / 4 : ℝ) := by rw [hrpow_id]
    have hbd0 : Tendsto (fun n => W_bd * K_w * C_J1 * m n + W_bd * K_w * C_J2 * m n ^ (5 / 4 : ℝ)) atTop (𝓝 0) := by
      simpa using ((hm0.const_mul (W_bd * K_w * C_J1)).add (hm54_t0.const_mul (W_bd * K_w * C_J2)))
    exact tendsto_of_abs_tendsto_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hbd0 (Eventually.of_forall fun _ => abs_nonneg _) hprod_ev)
  have hbal_lim : w₀.1 + w₀.2.1 * wellXiBnd b₀ c₀ s c_lim = 0 := by
    have h_ev : ∀ n, (w n).1 + (w n).2.1 *
        ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) +
        (w n).2.2 * η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) = 0 := fun n => by
      have hbal := (area_balance (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n)).2
      rw [hA n, hB n, hC n] at hbal
      have hmul : μ n * ((w n).1 + (w n).2.1 * ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) +
          (w n).2.2 * η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n)) = 0 := by linarith
      exact (mul_eq_zero.1 hmul).resolve_left (hμ_ne n)
    have ht := (hwA_t.add (hwB_t.mul hxi_t)).add hwC_eta0
    have h0 := tendsto_nhds_unique ht (tendsto_const_nhds.congr (fun n => (h_ev n).symm))
    dsimp only [Function.comp_apply] at h0; linarith
  have hwB_ne : w₀.2.1 ≠ 0 := fun hB0 => by
    have hA0 : w₀.1 = 0 := by rw [hB0, zero_mul, add_zero] at hbal_lim; exact hbal_lim
    rcases hw_ne with h | h | h
    · exact h hA0
    · exact h hB0
    · exact h hwC0
  have hwA_ne : w₀.1 ≠ 0 := fun hA0 => by
    rw [hA0, zero_add] at hbal_lim
    exact (mul_eq_zero.1 hbal_lim).elim hwB_ne hxi_pos.ne'
  have hwAB_neg : w₀.1 * w₀.2.1 < 0 := by
    have h1 : w₀.1 = -(w₀.2.1 * wellXiBnd b₀ c₀ s c_lim) := by linarith
    rw [h1, show -(w₀.2.1 * wellXiBnd b₀ c₀ s c_lim) * w₀.2.1 = -(w₀.2.1 ^ 2 * wellXiBnd b₀ c₀ s c_lim) by ring]
    exact neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero hwB_ne) hxi_pos)
  have hBC_pos_ev : ∀ᶠ n in atTop, 0 < (wellLienard c₀ s hs (p n) (hk n)).B *
      (wellLienard c₀ s hs (p n) (hk n)).C := by
    let target := -(w₀.1 * w₀.2.1)
    have htarget_pos : 0 < target := neg_pos.2 hwAB_neg
    have hwC_t := ((continuous_snd.comp continuous_snd).tendsto w₀).comp hw
    have hw_bd_ev : ∀ᶠ n in atTop, |(w n).1| + |(w n).2.1| + |(w n).2.2| ≤ W_bd := by
      have h1 := hwA_t.eventually (Metric.ball_mem_nhds w₀.1 (by norm_num : (0 : ℝ) < 1 / 3))
      have h2 := hwB_t.eventually (Metric.ball_mem_nhds w₀.2.1 (by norm_num : (0 : ℝ) < 1 / 3))
      have h3 := hwC_t.eventually (Metric.ball_mem_nhds w₀.2.2 (by norm_num : (0 : ℝ) < 1 / 3))
      filter_upwards [h1, h2, h3] with n ha hb hc
      rw [Real.dist_eq] at ha hb hc
      dsimp only [Function.comp_apply] at ha hb hc
      have := abs_sub_abs_le_abs_sub (w n).1 w₀.1
      have := abs_sub_abs_le_abs_sub (w n).2.1 w₀.2.1
      have := abs_sub_abs_le_abs_sub (w n).2.2 w₀.2.2
      dsimp [W_bd]; linarith
    have hR_t0 : Tendsto (fun n => R_1 op (wellLienard c₀ s hs (p n) (hk n)) (m n) /
        (μ n * T_int (wellLienard c₀ s hs (p n) (hk n)) z₀ (m n) 0)) atTop (𝓝 0) := by
      have hbd0 : Tendsto (fun n => op.C_P * W_bd / T_int (wellLienard c₀ s hs (p n) (hk n)) z₀ (m n) 0) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hT0_top
      have hR_le : ∀ᶠ n in atTop,
          |R_1 op (wellLienard c₀ s hs (p n) (hk n)) (m n) /
            (μ n * T_int (wellLienard c₀ s hs (p n) (hk n)) z₀ (m n) 0)| ≤
            op.C_P * W_bd / T_int (wellLienard c₀ s hs (p n) (hk n)) z₀ (m n) 0 := by
        filter_upwards [hp_ev, hB_ev, hm_hi_ev, hw_bd_ev] with n hpn hBn hmh hwbd
        obtain ⟨ib, _, _, _, _, hdom_fn⟩ := hdom_all (p n) hpn (havail n) (hk n) (wr n) hBn
        let lp := wellLienard c₀ s hs (p n) (hk n)
        have hT0_pos := T_int_pos ib (hm_gt n) (hmh.trans hm_hi_lt) 0
        have heqP := (op.eq_Pouter _ (hdom_fn (m n) (hm_gt n) hmh)).1
        have hnorm : ‖(lp.A, lp.B, lp.C)‖ ≤ |μ n| * W_bd := by
          rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
            hA n, hB n, hC n, abs_mul, abs_mul, abs_mul]
          exact max_le (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (w n).2.1, abs_nonneg (w n).2.2]) (abs_nonneg _))
            (max_le (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (w n).1, abs_nonneg (w n).2.2]) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (w n).1, abs_nonneg (w n).2.1]) (abs_nonneg _)))
        have hR_bd : |R_1 op lp (m n)| ≤ op.C_P * |μ n| * W_bd := by
          rw [mul_assoc]; change |Real.log _| ≤ op.C_P * (|μ n| * W_bd)
          exact heqP.trans (mul_le_mul_of_nonneg_left hnorm op.hC_P_pos.le)
        rw [abs_div, abs_mul, abs_of_pos hT0_pos]
        calc |R_1 op lp (m n)| / (|μ n| * T_int lp z₀ (m n) 0)
            ≤ (op.C_P * |μ n| * W_bd) / (|μ n| * T_int lp z₀ (m n) 0) :=
              div_le_div_of_nonneg_right hR_bd (mul_nonneg (abs_nonneg _) hT0_pos.le)
          _ = op.C_P * W_bd / T_int lp z₀ (m n) 0 := by field_simp [(abs_pos.2 (hμ_ne n)).ne']
      exact tendsto_of_abs_tendsto_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hbd0 (Eventually.of_forall fun _ => abs_nonneg _) hR_le)
    have hlim_rhs : Tendsto (fun n =>
        (-(w n).1 - (w n).2.1 * (T_int (wellLienard c₀ s hs (p n) (hk n)) z₀ (m n) 1 /
          T_int (wellLienard c₀ s hs (p n) (hk n)) z₀ (m n) 0) -
          R_1 op (wellLienard c₀ s hs (p n) (hk n)) (m n) /
            (μ n * T_int (wellLienard c₀ s hs (p n) (hk n)) z₀ (m n) 0)) * (w n).2.1) atTop (𝓝 target) := by
      simpa [target] using (((hwA_t.neg.sub (hwB_t.mul hT1_ratio0)).sub hR_t0).mul hwB_t)
    filter_upwards [hp_ev, hB_ev, hm_hi_ev, hL0, hlim_rhs.eventually (Ioi_mem_nhds htarget_pos)] with
        n hpn hBn hmh hL_n hrhs_pos
    obtain ⟨ib, _, _, _, _, _⟩ := hdom_all (p n) hpn (havail n) (hk n) (wr n) hBn
    let lp := wellLienard c₀ s hs (p n) (hk n)
    have hmz₀ : m n < z₀ := hmh.trans hm_hi_lt
    have hT0_pos : 0 < T_int lp z₀ (m n) 0 := T_int_pos ib (hm_gt n) hmz₀ 0
    have hTn_pos : 0 < T_int lp z₀ (m n) (-1) := T_int_pos ib (hm_gt n) hmz₀ (-1)
    have h_eq : (w n).2.2 * (T_int lp z₀ (m n) (-1) / T_int lp z₀ (m n) 0) =
        -(w n).1 - (w n).2.1 * (T_int lp z₀ (m n) 1 / T_int lp z₀ (m n) 0) -
          R_1 op lp (m n) / (μ n * T_int lp z₀ (m n) 0) := by
      have hL_n' : lp.A * T_int lp z₀ (m n) 0 + lp.B * T_int lp z₀ (m n) 1 +
          lp.C * T_int lp z₀ (m n) (-1) + R_1 op lp (m n) = 0 := hL_n
      rw [hA n, hB n, hC n] at hL_n'
      calc (w n).2.2 * (T_int lp z₀ (m n) (-1) / T_int lp z₀ (m n) 0)
          = (μ n * (w n).2.2 * T_int lp z₀ (m n) (-1)) / (μ n * T_int lp z₀ (m n) 0) := by
              field_simp [hμ_ne n, hT0_pos.ne']
        _ = (-(μ n * (w n).1 * T_int lp z₀ (m n) 0 + μ n * (w n).2.1 * T_int lp z₀ (m n) 1 +
              R_1 op lp (m n))) / (μ n * T_int lp z₀ (m n) 0) := by
              congr 1; linarith [hL_n']
        _ = -(w n).1 - (w n).2.1 * (T_int lp z₀ (m n) 1 / T_int lp z₀ (m n) 0) -
              R_1 op lp (m n) / (μ n * T_int lp z₀ (m n) 0) := by
              field_simp [hμ_ne n, hT0_pos.ne']; ring
    have hprod_pos : 0 < ((w n).2.2 * (w n).2.1) * (T_int lp z₀ (m n) (-1) / T_int lp z₀ (m n) 0) := by
      rw [show ((w n).2.2 * (w n).2.1) * (T_int lp z₀ (m n) (-1) / T_int lp z₀ (m n) 0) =
          ((w n).2.2 * (T_int lp z₀ (m n) (-1) / T_int lp z₀ (m n) 0)) * (w n).2.1 by ring, h_eq]
      exact hrhs_pos
    have hwBC_pos := pos_of_mul_pos_left hprod_pos (div_pos hTn_pos hT0_pos).le
    rw [hB n, hC n]
    calc 0 < μ n ^ 2 * ((w n).2.2 * (w n).2.1) := mul_pos (sq_pos_of_ne_zero (hμ_ne n)) hwBC_pos
      _ = (μ n * (w n).2.1) * (μ n * (w n).2.2) := by ring
  have hmRatio_ne : ∀ h ∈ Set.Ico (wellHctr b₀ c₀ s c_lim) 0,
      mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2 h ≠ 0 := fun h hh h0 => by
    dsimp [mRatio] at h0; rw [hwC0, zero_mul, add_zero] at h0
    have hlt := (wellJ_bnd_tendsto hval hs (hc_lim ▸ hnav_clim)).2.2.2.2.2 h hh
    have h1 : w₀.2.1 * (wellXi b₀ c₀ s c_lim h - wellXiBnd b₀ c₀ s c_lim) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with hB0 | hdiff0
    · exact hwB_ne hB0
    · linarith
  exact ⟨hwC0, hbal_lim, hwA_ne, hwB_ne, hwAB_neg, hBC_pos_ev, hmRatio_ne⟩

private lemma boundary_L_crit_sign {b₀ c₀ s c_lim : ℝ}
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s))
    (lp : LienardParams) (wr : WellRootData lp) {Γ : Set (ℝ × ℝ)}
    (so : SingleOval lp wr Γ) (hΓ : IsPeriodicOrbit (normalField lp.toNormalParams) Γ)
    (hBC_or : lp.B ≠ 0 ∨ lp.C ≠ 0)
    (hR_bd : |R_1 op lp so.m| ≤
      op.C_P * ((1 + 2 * wellXiBnd b₀ c₀ s c_lim) * |lp.B| + (1 + η_area lp wr so) * |lp.C|))
    (hB_coeff : op.C_P * (1 + 2 * wellXiBnd b₀ c₀ s c_lim) <
      (ξ_area lp wr so * T_int lp (wellZ0 b₀ c₀ s) so.m 0 - T_int lp (wellZ0 b₀ c₀ s) so.m 1))
    (hC_coeff : op.C_P * (1 + η_area lp wr so) <
      (T_int lp (wellZ0 b₀ c₀ s) so.m (-1) - η_area lp wr so * T_int lp (wellZ0 b₀ c₀ s) so.m 0))
    (hA_eq : lp.A = -(lp.B * ξ_area lp wr so + lp.C * η_area lp wr so))
    (hfl_eq : floquetMultiplier (normalField lp.toNormalParams) Γ = Real.exp (L_crit op lp so.m)) :
    ((0 ≤ lp.B ∧ lp.C ≤ 0) → IsAttracting (normalField lp.toNormalParams) Γ) ∧
    ((lp.B ≤ 0 ∧ 0 ≤ lp.C) → IsRepelling (normalField lp.toNormalParams) Γ) := by
  let z₀ := wellZ0 b₀ c₀ s
  have hL_id : L_crit op lp so.m =
      lp.B * (T_int lp z₀ so.m 1 - ξ_area lp wr so * T_int lp z₀ so.m 0) +
      lp.C * (T_int lp z₀ so.m (-1) - η_area lp wr so * T_int lp z₀ so.m 0) +
      R_1 op lp so.m := by
    dsimp [L_crit]; rw [hA_eq]; ring
  have hstrict :
      |lp.B| * ((ξ_area lp wr so * T_int lp z₀ so.m 0 - T_int lp z₀ so.m 1) -
        op.C_P * (1 + 2 * wellXiBnd b₀ c₀ s c_lim)) +
      |lp.C| * ((T_int lp z₀ so.m (-1) - η_area lp wr so * T_int lp z₀ so.m 0) -
        op.C_P * (1 + η_area lp wr so)) > 0 := by
    rcases hBC_or with hBne | hCne
    · linarith [mul_pos (abs_pos.2 hBne) (sub_pos.2 hB_coeff),
        mul_nonneg (abs_nonneg lp.C) (sub_pos.2 hC_coeff).le]
    · linarith [mul_nonneg (abs_nonneg lp.B) (sub_pos.2 hB_coeff).le,
        mul_pos (abs_pos.2 hCne) (sub_pos.2 hC_coeff)]
  refine ⟨?_, ?_⟩
  · rintro ⟨hBp, hCn⟩
    have hL_neg : L_crit op lp so.m < 0 := by
      have h1 : lp.B * (T_int lp z₀ so.m 1 - ξ_area lp wr so * T_int lp z₀ so.m 0) =
          -|lp.B| * (ξ_area lp wr so * T_int lp z₀ so.m 0 - T_int lp z₀ so.m 1) := by
        rw [abs_of_nonneg hBp]; ring
      have h2 : lp.C * (T_int lp z₀ so.m (-1) - η_area lp wr so * T_int lp z₀ so.m 0) =
          -|lp.C| * (T_int lp z₀ so.m (-1) - η_area lp wr so * T_int lp z₀ so.m 0) := by
        rw [abs_of_nonpos hCn]; ring
      have h3 := (abs_le.1 hR_bd).2
      rw [hL_id, h1, h2]; linarith
    exact ⟨floquetMultiplier_pos hΓ, by rw [hfl_eq]; exact Real.exp_lt_one_iff.2 hL_neg⟩
  · rintro ⟨hBn, hCp⟩
    have hL_pos : 0 < L_crit op lp so.m := by
      have h1' : lp.B * (T_int lp z₀ so.m 1 - ξ_area lp wr so * T_int lp z₀ so.m 0) =
          |lp.B| * (ξ_area lp wr so * T_int lp z₀ so.m 0 - T_int lp z₀ so.m 1) := by
        rw [abs_of_nonpos hBn]; ring
      have h2' : lp.C * (T_int lp z₀ so.m (-1) - η_area lp wr so * T_int lp z₀ so.m 0) =
          |lp.C| * (T_int lp z₀ so.m (-1) - η_area lp wr so * T_int lp z₀ so.m 0) := by
        rw [abs_of_nonneg hCp]
      have h3 := (abs_le.1 hR_bd).1
      rw [hL_id, h1', h2']; linarith
    change 1 < floquetMultiplier (normalField lp.toNormalParams) Γ
    rw [hfl_eq]; exact Real.one_lt_exp_iff.2 hL_pos

private lemma boundary_small_m_ev {C_P K_rat c_neg1 C_J1 C_J2 : ℝ}
    (hCP : 0 < C_P) (hKrat_nn : 0 ≤ K_rat) (hc_neg1_pos : 0 < c_neg1)
    (hCJ1_nn : 0 ≤ C_J1) (hCJ2_nn : 0 ≤ C_J2)
    {m : ℕ → ℝ} (hm_pos : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      (K_rat * C_J1 * m n + K_rat * C_J2 * m n ^ (5 / 4 : ℝ) < 1 / 2) ∧
      (C_P * (1 + C_J1 * m n ^ (-1 / 4 : ℝ) + C_J2) <
        (c_neg1 / 2) * m n ^ (-7 / 4 : ℝ)) := by
  have hm1_ev := hm0.eventually (Iio_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1)
    (mul_pos (by norm_num : (0 : ℝ) < 4) (add_pos_of_nonneg_of_pos (mul_nonneg hKrat_nn hCJ1_nn) zero_lt_one))))
  have hm54_t0 : Tendsto (fun n => m n ^ (5 / 4 : ℝ)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ (5 / 4 : ℝ)) 0 :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 4)).continuousAt
    rw [← Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0)]; exact hcont.tendsto.comp hm0
  have hm54_ev := hm54_t0.eventually (Iio_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1)
    (mul_pos (by norm_num : (0 : ℝ) < 4) (add_pos_of_nonneg_of_pos (mul_nonneg hKrat_nn hCJ2_nn) zero_lt_one))))
  have hden1 : 0 < 4 * (C_P * C_J1 + 1) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (mul_nonneg hCP.le hCJ1_nn) zero_lt_one)
  have hden2 : 0 < 4 * (C_P * (1 + C_J2) + 1) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (mul_nonneg hCP.le (by linarith)) zero_lt_one)
  let thr : ℝ := min ((c_neg1 / (4 * (C_P * C_J1 + 1))) ^ (2 / 3 : ℝ))
    ((c_neg1 / (4 * (C_P * (1 + C_J2) + 1))) ^ (4 / 7 : ℝ))
  have hthr_pos : 0 < thr := lt_min (Real.rpow_pos_of_pos (div_pos hc_neg1_pos hden1) _)
    (Real.rpow_pos_of_pos (div_pos hc_neg1_pos hden2) _)
  filter_upwards [hm1_ev, hm54_ev, hm0.eventually (Iio_mem_nhds hthr_pos)] with n hm1 hm54 hmth
  have hmp : 0 < m n := hm_pos n
  have h1 : K_rat * C_J1 * m n < 1 / 4 := by
    have := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4)
      (add_pos_of_nonneg_of_pos (mul_nonneg hKrat_nn hCJ1_nn) zero_lt_one))).1 hm1
    nlinarith
  have h2 : K_rat * C_J2 * m n ^ (5 / 4 : ℝ) < 1 / 4 := by
    have := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4)
      (add_pos_of_nonneg_of_pos (mul_nonneg hKrat_nn hCJ2_nn) zero_lt_one))).1 hm54
    nlinarith [Real.rpow_pos_of_pos hmp (5 / 4 : ℝ)]
  have ha : C_P * C_J1 * m n ^ (-1 / 4 : ℝ) < (c_neg1 / 4) * m n ^ (-7 / 4 : ℝ) := by
    have hm32 : m n ^ (3 / 2 : ℝ) < c_neg1 / (4 * (C_P * C_J1 + 1)) := by
      have h1' := Real.rpow_lt_rpow hmp.le (hmth.trans_le (min_le_left _ _)) (by norm_num : (0 : ℝ) < 3 / 2)
      rwa [← Real.rpow_mul (div_pos hc_neg1_pos hden1).le, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one] at h1'
    have hmul2 : C_P * C_J1 * m n ^ (3 / 2 : ℝ) < c_neg1 / 4 := by
      have := (lt_div_iff₀ hden1).1 hm32
      nlinarith [Real.rpow_pos_of_pos hmp (3 / 2 : ℝ)]
    have hrpow_id : m n ^ (3 / 2 : ℝ) * m n ^ (-7 / 4 : ℝ) = m n ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_add hmp]; norm_num
    have hmul3 := mul_lt_mul_of_pos_right hmul2 (Real.rpow_pos_of_pos hmp (-7 / 4 : ℝ))
    rwa [mul_assoc, hrpow_id] at hmul3
  have hb : C_P * (1 + C_J2) < (c_neg1 / 4) * m n ^ (-7 / 4 : ℝ) := by
    have hm74 : m n ^ (7 / 4 : ℝ) < c_neg1 / (4 * (C_P * (1 + C_J2) + 1)) := by
      have h1' := Real.rpow_lt_rpow hmp.le (hmth.trans_le (min_le_right _ _)) (by norm_num : (0 : ℝ) < 7 / 4)
      rwa [← Real.rpow_mul (div_pos hc_neg1_pos hden2).le, show (4 / 7 : ℝ) * (7 / 4) = 1 by norm_num, Real.rpow_one] at h1'
    have hmul : C_P * (1 + C_J2) * m n ^ (7 / 4 : ℝ) < c_neg1 / 4 := by
      have := (lt_div_iff₀ hden2).1 hm74; nlinarith [Real.rpow_pos_of_pos hmp (7 / 4 : ℝ)]
    rw [show (-7 / 4 : ℝ) = -(7 / 4) by norm_num, Real.rpow_neg hmp.le,
      lt_mul_inv_iff₀ (Real.rpow_pos_of_pos hmp (7 / 4 : ℝ))]
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma boundary_stability_step {b₀ c₀ s c_lim m_hi c_F C_F C_J1 C_J2 : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s))
    (hm_hi_lt : m_hi < wellZ0 b₀ c₀ s) (hcF : 0 < c_F) (hCF : 0 < C_F)
    (hxi_pos : 0 < wellXiBnd b₀ c₀ s c_lim)
    {p : NormalParams} (hk : 0 < p.k) (wr : WellRootData (wellLienard c₀ s hs p hk))
    {Γ : Set (ℝ × ℝ)} (hΓ : IsPeriodicOrbit (normalField p) Γ)
    (so : SingleOval (wellLienard c₀ s hs p hk) wr Γ)
    (ib : InnerBounds (wellLienard c₀ s hs p hk)
      (if (wellLienard c₀ s hs p hk).d = 0 then 0 else wr.L ^ (1 / (wellLienard c₀ s hs p hk).k))
      (wellZ0 b₀ c₀ s))
    (hcF_eq : ib.c_F = c_F) (hCF_eq : ib.C_F = C_F)
    (hσ_le1 : (wellLienard c₀ s hs p hk).σ ≤ 1)
    (hm_hi : so.m < m_hi) (h3m : 3 * so.m ≤ wellZ0 b₀ c₀ s) (hngt : wellZ0 b₀ c₀ s < so.n)
    (hdom_n : OuterDomMem op (wellLienard c₀ s hs p hk) so.m)
    (hG_ne : ¬ ((wellLienard c₀ s hs p hk).A = 0 ∧
      (wellLienard c₀ s hs p hk).B = 0 ∧ (wellLienard c₀ s hs p hk).C = 0))
    (heta_bd : η_area (wellLienard c₀ s hs p hk) wr so ≤ C_J1 * so.m ^ (-1 / 4 : ℝ) + C_J2)
    (hxin : wellXiBnd b₀ c₀ s c_lim * (3 / 4) < ξ_area (wellLienard c₀ s hs p hk) wr so ∧
      ξ_area (wellLienard c₀ s hs p hk) wr so < 2 * wellXiBnd b₀ c₀ s c_lim)
    (hT1_lt : T_int (wellLienard c₀ s hs p hk) (wellZ0 b₀ c₀ s) so.m 1 /
      T_int (wellLienard c₀ s hs p hk) (wellZ0 b₀ c₀ s) so.m 0 < wellXiBnd b₀ c₀ s c_lim / 4)
    (hT0_big : 2 * op.C_P * (1 + 2 * wellXiBnd b₀ c₀ s c_lim) / (wellXiBnd b₀ c₀ s c_lim / 2) <
      T_int (wellLienard c₀ s hs p hk) (wellZ0 b₀ c₀ s) so.m 0)
    (hmsm : ((2 ^ (9 / 4 : ℝ) + 4 * 486 * Real.sqrt (3 * C_F) / Real.sqrt (c_F / 512) *
        (2 * Real.sqrt (wellZ0 b₀ c₀ s / 2))) * C_J1 * so.m +
        (2 ^ (9 / 4 : ℝ) + 4 * 486 * Real.sqrt (3 * C_F) / Real.sqrt (c_F / 512) *
          (2 * Real.sqrt (wellZ0 b₀ c₀ s / 2))) * C_J2 * so.m ^ (5 / 4 : ℝ) < 1 / 2) ∧
      (op.C_P * (1 + C_J1 * so.m ^ (-1 / 4 : ℝ) + C_J2) <
        ((2 / (486 * Real.sqrt (3 * C_F) * Real.sqrt (1 + wellZ0 b₀ c₀ s ^ (7 / 4 : ℝ)))) / 2) *
          so.m ^ (-7 / 4 : ℝ))) :
    ((0 ≤ (wellLienard c₀ s hs p hk).B ∧ (wellLienard c₀ s hs p hk).C ≤ 0) →
      IsAttracting (normalField p) Γ) ∧
    (((wellLienard c₀ s hs p hk).B ≤ 0 ∧ 0 ≤ (wellLienard c₀ s hs p hk).C) →
      IsRepelling (normalField p) Γ) := by
  let z₀ := wellZ0 b₀ c₀ s
  let lp := wellLienard c₀ s hs p hk
  have hz₀_pos : 0 < z₀ := wellZ0_pos hval hs hnot_pos
  have hz₀_le1 : z₀ ≤ 1 := (wellZ0_le_quarter b₀ c₀ s).trans (by norm_num)
  have ha_lt := so.hm_gt_a
  have hmz₀ : so.m < z₀ := hm_hi.trans hm_hi_lt
  have hω_le : omega lp z₀ ≤ Real.sqrt (1 + z₀ ^ (7 / 4 : ℝ)) := by
    dsimp [omega]; apply Real.sqrt_le_sqrt
    linarith [Real.rpow_le_rpow_of_exponent_ge hz₀_pos hz₀_le1 ib.hk_lo]
  have hrat := T_int_ratio_bound ib hz₀_le1 ha_lt h3m
  rw [hcF_eq, hCF_eq] at hrat
  let K_rat := 2 ^ (9 / 4 : ℝ) + 4 * 486 * Real.sqrt (3 * C_F) / Real.sqrt (c_F / 512) * (2 * Real.sqrt (z₀ / 2))
  let c_neg1 := 2 / (486 * Real.sqrt (3 * C_F) * Real.sqrt (1 + z₀ ^ (7 / 4 : ℝ)))
  have hKrat_nn : 0 ≤ K_rat := by positivity
  have hrat1 : T_int lp z₀ so.m 0 / T_int lp z₀ so.m (-1) ≤ K_rat * so.m ^ (5 / 4 : ℝ) := hrat.1
  have hTn_lo : c_neg1 * so.m ^ (-7 / 4 : ℝ) ≤ T_int lp z₀ so.m (-1) := by
    have h1 := T_int_neg1_lower ib ha_lt h3m
    rw [hCF_eq] at h1
    have hω_m : omega lp so.m ≤ Real.sqrt (1 + z₀ ^ (7 / 4 : ℝ)) :=
      (omega_mono so.hm_pos.le hmz₀.le).trans hω_le
    have hmk_le : so.m ^ lp.k ≤ so.m ^ (7 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge so.hm_pos (hmz₀.le.trans hz₀_le1) ib.hk_lo
    have hden_pos1 : 0 < 486 * Real.sqrt (3 * C_F) * so.m ^ lp.k * omega lp so.m :=
      mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos (by norm_num) hCF)))
        (Real.rpow_pos_of_pos so.hm_pos _)) (omega_pos_of_pos so.hm_pos)
    have hden_le : 486 * Real.sqrt (3 * C_F) * so.m ^ lp.k * omega lp so.m ≤
        486 * Real.sqrt (3 * C_F) * so.m ^ (7 / 4 : ℝ) * Real.sqrt (1 + z₀ ^ (7 / 4 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmk_le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) hω_m
        (omega_pos_of_pos so.hm_pos).le
        (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.rpow_nonneg so.hm_pos.le _))
    have h2 : c_neg1 * so.m ^ (-7 / 4 : ℝ) =
        2 / (486 * Real.sqrt (3 * C_F) * so.m ^ (7 / 4 : ℝ) * Real.sqrt (1 + z₀ ^ (7 / 4 : ℝ))) := by
      dsimp [c_neg1]; rw [show (-7 / 4 : ℝ) = -(7 / 4) by norm_num, Real.rpow_neg so.hm_pos.le]
      field_simp [(Real.rpow_pos_of_pos so.hm_pos (7 / 4 : ℝ)).ne']
    rw [h2]
    exact (div_le_div_of_nonneg_left two_pos.le hden_pos1 hden_le).trans h1
  have hT0_pos : 0 < T_int lp z₀ so.m 0 := T_int_pos ib ha_lt hmz₀ 0
  have hTn_pos : 0 < T_int lp z₀ so.m (-1) := T_int_pos ib ha_lt hmz₀ (-1)
  have hbal := (area_balance lp wr so).2
  have hBC_or : lp.B ≠ 0 ∨ lp.C ≠ 0 := by
    by_contra h0; push Not at h0
    apply hG_ne
    have hA0 : lp.A = 0 := by rw [h0.1, h0.2, zero_mul, zero_mul, add_zero, add_zero] at hbal; exact hbal
    exact ⟨hA0, h0.1, h0.2⟩
  have hA_eq : lp.A = -(lp.B * ξ_area lp wr so + lp.C * η_area lp wr so) := by linarith
  have hR_bd : |R_1 op lp so.m| ≤
      op.C_P * ((1 + 2 * wellXiBnd b₀ c₀ s c_lim) * |lp.B| + (1 + η_area lp wr so) * |lp.C|) := by
    have heqP := (op.eq_Pouter _ hdom_n).1
    have hxi_nn : 0 ≤ ξ_area lp wr so := div_nonneg (J_area_pos _ _ _ 1).le (J_area_pos _ _ _ 0).le
    have heta_pos : 0 < η_area lp wr so := div_pos (J_area_pos _ _ _ (-1)) (J_area_pos _ _ _ 0)
    have hA_bd : |lp.A| ≤ (2 * wellXiBnd b₀ c₀ s c_lim) * |lp.B| + η_area lp wr so * |lp.C| := by
      rw [hA_eq, abs_neg]
      calc |lp.B * ξ_area lp wr so + lp.C * η_area lp wr so|
          ≤ |lp.B * ξ_area lp wr so| + |lp.C * η_area lp wr so| := abs_add_le _ _
        _ = ξ_area lp wr so * |lp.B| + η_area lp wr so * |lp.C| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hxi_nn, abs_of_pos heta_pos]; ring
        _ ≤ (2 * wellXiBnd b₀ c₀ s c_lim) * |lp.B| + η_area lp wr so * |lp.C| :=
            add_le_add (mul_le_mul_of_nonneg_right hxin.2.le (abs_nonneg _)) le_rfl
    have hsum_bd : |lp.A| ≤ (1 + 2 * wellXiBnd b₀ c₀ s c_lim) * |lp.B| + (1 + η_area lp wr so) * |lp.C| := by
      linarith [abs_nonneg lp.B, abs_nonneg lp.C]
    have hB_bd : |lp.B| ≤ (1 + 2 * wellXiBnd b₀ c₀ s c_lim) * |lp.B| + (1 + η_area lp wr so) * |lp.C| := by
      have h1 : |lp.B| ≤ (1 + 2 * wellXiBnd b₀ c₀ s c_lim) * |lp.B| := by
        simpa using mul_le_mul_of_nonneg_right (by linarith [hxi_pos] : 1 ≤ 1 + 2 * wellXiBnd b₀ c₀ s c_lim) (abs_nonneg lp.B)
      linarith [mul_nonneg (add_nonneg zero_le_one heta_pos.le) (abs_nonneg lp.C)]
    have hC_bd : |lp.C| ≤ (1 + 2 * wellXiBnd b₀ c₀ s c_lim) * |lp.B| + (1 + η_area lp wr so) * |lp.C| := by
      have h1 : |lp.C| ≤ (1 + η_area lp wr so) * |lp.C| := by
        simpa using mul_le_mul_of_nonneg_right (by linarith [heta_pos] : 1 ≤ 1 + η_area lp wr so) (abs_nonneg lp.C)
      linarith [mul_nonneg (by positivity : 0 ≤ 1 + 2 * wellXiBnd b₀ c₀ s c_lim) (abs_nonneg lp.B)]
    have hnorm : ‖(lp.A, lp.B, lp.C)‖ ≤
        (1 + 2 * wellXiBnd b₀ c₀ s c_lim) * |lp.B| + (1 + η_area lp wr so) * |lp.C| := by
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le hsum_bd (max_le hB_bd hC_bd)
    dsimp [R_1]; change |Real.log _| ≤ _
    exact heqP.trans (mul_le_mul_of_nonneg_left hnorm op.hC_P_pos.le)
  have hB_coeff : op.C_P * (1 + 2 * wellXiBnd b₀ c₀ s c_lim) <
      (ξ_area lp wr so * T_int lp z₀ so.m 0 - T_int lp z₀ so.m 1) := by
    have hT1' : T_int lp z₀ so.m 1 < (wellXiBnd b₀ c₀ s c_lim / 4) * T_int lp z₀ so.m 0 :=
      (div_lt_iff₀ hT0_pos).1 hT1_lt
    have h1 : wellXiBnd b₀ c₀ s c_lim * (3 / 4) * T_int lp z₀ so.m 0 <
        ξ_area lp wr so * T_int lp z₀ so.m 0 := mul_lt_mul_of_pos_right hxin.1 hT0_pos
    have h2 : op.C_P * (1 + 2 * wellXiBnd b₀ c₀ s c_lim) <
        (wellXiBnd b₀ c₀ s c_lim / 4) * T_int lp z₀ so.m 0 := by
      have h2' := (div_lt_iff₀ (half_pos hxi_pos)).1 hT0_big
      have h2'' : 2 * (op.C_P * (1 + 2 * wellXiBnd b₀ c₀ s c_lim)) <
          (wellXiBnd b₀ c₀ s c_lim / 2) * T_int lp z₀ so.m 0 := by
        calc 2 * (op.C_P * (1 + 2 * wellXiBnd b₀ c₀ s c_lim))
            = 2 * op.C_P * (1 + 2 * wellXiBnd b₀ c₀ s c_lim) := by ring
          _ < T_int lp z₀ so.m 0 * (wellXiBnd b₀ c₀ s c_lim / 2) := h2'
          _ = (wellXiBnd b₀ c₀ s c_lim / 2) * T_int lp z₀ so.m 0 := by ring
      linarith
    have hW_pos : 0 < (wellXiBnd b₀ c₀ s c_lim / 4) * T_int lp z₀ so.m 0 :=
      mul_pos (div_pos hxi_pos (by norm_num)) hT0_pos
    calc op.C_P * (1 + 2 * wellXiBnd b₀ c₀ s c_lim)
        < (wellXiBnd b₀ c₀ s c_lim / 4) * T_int lp z₀ so.m 0 := h2
      _ < 2 * ((wellXiBnd b₀ c₀ s c_lim / 4) * T_int lp z₀ so.m 0) := lt_two_mul_self hW_pos
      _ = wellXiBnd b₀ c₀ s c_lim * (3 / 4) * T_int lp z₀ so.m 0 -
          (wellXiBnd b₀ c₀ s c_lim / 4) * T_int lp z₀ so.m 0 := by ring
      _ < ξ_area lp wr so * T_int lp z₀ so.m 0 - T_int lp z₀ so.m 1 := sub_lt_sub h1 hT1'
  have hC_coeff : op.C_P * (1 + η_area lp wr so) <
      (T_int lp z₀ so.m (-1) - η_area lp wr so * T_int lp z₀ so.m 0) := by
    have heta_pos : 0 < η_area lp wr so := div_pos (J_area_pos _ _ _ (-1)) (J_area_pos _ _ _ 0)
    have hT0_le_Tn := (div_le_iff₀ hTn_pos).1 hrat1
    have hrpow_id : so.m ^ (5 / 4 : ℝ) * so.m ^ (-1 / 4 : ℝ) = so.m := by
      rw [← Real.rpow_add so.hm_pos]; norm_num
    have hprod1 : η_area lp wr so * (K_rat * so.m ^ (5 / 4 : ℝ)) ≤ 1 / 2 := by
      calc η_area lp wr so * (K_rat * so.m ^ (5 / 4 : ℝ))
          ≤ (C_J1 * so.m ^ (-1 / 4 : ℝ) + C_J2) * (K_rat * so.m ^ (5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right heta_bd (mul_nonneg hKrat_nn (Real.rpow_nonneg so.hm_pos.le _))
        _ = K_rat * C_J1 * (so.m ^ (5 / 4 : ℝ) * so.m ^ (-1 / 4 : ℝ)) +
            K_rat * C_J2 * so.m ^ (5 / 4 : ℝ) := by ring
        _ = K_rat * C_J1 * so.m + K_rat * C_J2 * so.m ^ (5 / 4 : ℝ) := by rw [hrpow_id]
        _ ≤ 1 / 2 := hmsm.1.le
    have heta_T0 : η_area lp wr so * T_int lp z₀ so.m 0 ≤ (1 / 2) * T_int lp z₀ so.m (-1) :=
      (mul_le_mul_of_nonneg_left hT0_le_Tn heta_pos.le).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hprod1 hTn_pos.le)
    have hR_lt_half : op.C_P * (1 + η_area lp wr so) < (1 / 2) * T_int lp z₀ so.m (-1) := by
      have h1 : op.C_P * (1 + η_area lp wr so) ≤
          op.C_P * (1 + C_J1 * so.m ^ (-1 / 4 : ℝ) + C_J2) :=
        mul_le_mul_of_nonneg_left (by linarith [heta_bd]) op.hC_P_pos.le
      have hmsm2 : op.C_P * (1 + C_J1 * so.m ^ (-1 / 4 : ℝ) + C_J2) <
          (c_neg1 / 2) * so.m ^ (-7 / 4 : ℝ) := hmsm.2
      linarith [h1, hmsm2, hTn_lo]
    linarith
  have hp_eq : lp.toNormalParams = p := rfl
  have hΓ' : IsPeriodicOrbit (normalField lp.toNormalParams) Γ := by simpa [hp_eq] using hΓ
  have hfl_eq : floquetMultiplier (normalField lp.toNormalParams) Γ = Real.exp (L_crit op lp so.m) := by
    simpa [lp, hp_eq] using (singleOval_delta_bridge op so ib ha_lt hmz₀ hngt hdom_n).2.1
  simpa [hp_eq] using boundary_L_crit_sign op lp wr so hΓ' hBC_or hR_bd hB_coeff hC_coeff hA_eq hfl_eq

theorem boundary_stability_sign_of_BC_nonpos {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n))
    (hso_m0 : Tendsto (fun n => (so n).m) atTop (𝓝 0))
    (_hBC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B * (wellLienard c₀ s hs (p n) (hk n)).C ≤ 0)
    (hG_ne : ∀ n, ¬ ((wellLienard c₀ s hs (p n) (hk n)).A = 0 ∧
      (wellLienard c₀ s hs (p n) (hk n)).B = 0 ∧
      (wellLienard c₀ s hs (p n) (hk n)).C = 0)) :
    ∀ᶠ n in atTop,
      ((0 ≤ (wellLienard c₀ s hs (p n) (hk n)).B ∧ (wellLienard c₀ s hs (p n) (hk n)).C ≤ 0) →
        IsAttracting (normalField (p n)) (Γ n)) ∧
      (((wellLienard c₀ s hs (p n) (hk n)).B ≤ 0 ∧ 0 ≤ (wellLienard c₀ s hs (p n) (hk n)).C) →
        IsRepelling (normalField (p n)) (Γ n)) := by
  let z₀ := wellZ0 b₀ c₀ s
  let c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  have hz₀_pos : 0 < z₀ := wellZ0_pos hval hs hnot_pos
  have hnav_clim := wellParams_nav_clim (b₀ := b₀) hnot_pos
  have hz₀_lt_P : z₀ < Real.sqrt (wellPlim b₀ c₀ s c_lim) :=
    (wellZ0_lt_sqrt_wellPlim hval hs hnot_pos).trans (half_lt_self (Real.sqrt_pos.2 (well_limit_props hval hs hnav_clim).1))
  obtain ⟨op⟩ := exists_outerPassage hval hs hnav_clim hz₀_pos hz₀_lt_P
  obtain ⟨r, hr, b₁, hb₁, m_hi, hm_hi_pos, hm_hi_lt, c_F, C_F, hcF, hCF, hdom_all⟩ :=
    exists_outerDomMem_nhds hval hc0_eq hs hnot_pos (rfl : c_lim = _) op
  have hB_t := eventually_B_tendsto_zero hval hc0_eq hs hnot_pos hp havail hk wr hΓ hside
  have hB_ev : ∀ᶠ n in atTop, |(wellLienard c₀ s hs (p n) (hk n)).B| < b₁ :=
    (hB_t.eventually (Metric.ball_mem_nhds 0 hb₁)).mono fun n h => by
      simpa [Metric.mem_ball, Real.dist_eq] using h
  have hp_ev : ∀ᶠ n in atTop, dist (p n) ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r :=
    hp.eventually (Metric.ball_mem_nhds (⟨2, 1, b₀, c₀, 0, 0, 0⟩ : NormalParams) hr)
  have h14_ev : ∀ᶠ n in atTop, dist (p n) ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < 1 / 4 :=
    hp.eventually (Metric.ball_mem_nhds (⟨2, 1, b₀, c₀, 0, 0, 0⟩ : NormalParams) (by norm_num : (0 : ℝ) < 1 / 4))
  have hm_hi_ev : ∀ᶠ n in atTop, (so n).m < m_hi := hso_m0.eventually (Iio_mem_nhds hm_hi_pos)
  have hm_3_ev : ∀ᶠ n in atTop, 3 * (so n).m ≤ z₀ := by
    filter_upwards [hso_m0.eventually (Iio_mem_nhds (show (0 : ℝ) < z₀ / 3 by linarith))] with n hn; linarith
  have hso_pos_ev : ∀ᶠ n in atTop, 0 < (so n).m := Eventually.of_forall fun n => (so n).hm_pos
  have hso_le_ev : ∀ᶠ n in atTop, (so n).m ≤ (so n).m := Eventually.of_forall fun _ => le_rfl
  obtain ⟨hT0_top, hT1_ratio0⟩ := T_int_seq_asymptotics hval hs hnot_pos op hm_hi_pos hm_hi_lt
    hcF hCF hp havail hk hp_ev hB_ev hdom_all (fun n => (so n).hm_gt_a) hso_m0
  obtain ⟨C_J1, C_J2, hCJ1_nn, hCJ2_nn, heta_ev⟩ := eta_area_seq_bound hval hc0_eq hs hnot_pos (rfl : c_lim = _) op
    hm_hi_pos hm_hi_lt hCF hp havail hk hΓ hside so hso_m0 hp_ev hB_ev hdom_all (fun n => (so n).hm_gt_a) hso_le_ev hso_pos_ev
  obtain ⟨hn_t, _, _, hxi_t, _, _⟩ :=
    boundary_area_limits hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hso_m0
  have hxi_pos : 0 < wellXiBnd b₀ c₀ s c_lim := (wellJ_bnd_tendsto hval hs hnav_clim).2.1
  have hxi_ev : ∀ᶠ n in atTop, wellXiBnd b₀ c₀ s c_lim * (3 / 4) <
      ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) ∧
      ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) < 2 * wellXiBnd b₀ c₀ s c_lim :=
    hxi_t.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hzlim_gt : z₀ < Real.sqrt (wellZlim b₀ c₀ s c_lim) := by
    have h1 := wellZ0_lt_sqrt_wellPlim hval hs hnot_pos
    have hP_pos := (well_limit_props hval hs hnav_clim).1
    have hPZ := (well_limit_props hval hs hnav_clim).2.1
    exact h1.trans ((half_lt_self (Real.sqrt_pos.2 hP_pos)).trans (Real.sqrt_lt_sqrt hP_pos.le hPZ))
  have hn_gt_ev : ∀ᶠ n in atTop, z₀ < (so n).n := hn_t.eventually (Ioi_mem_nhds hzlim_gt)
  let K_rat : ℝ := 2 ^ (9 / 4 : ℝ) +
    4 * 486 * Real.sqrt (3 * C_F) / Real.sqrt (c_F / 512) * (2 * Real.sqrt (z₀ / 2))
  let c_neg1 : ℝ := 2 / (486 * Real.sqrt (3 * C_F) * Real.sqrt (1 + z₀ ^ (7 / 4 : ℝ)))
  have hT1_lt_ev : ∀ᶠ n in atTop,
      T_int (wellLienard c₀ s hs (p n) (hk n)) z₀ (so n).m 1 /
        T_int (wellLienard c₀ s hs (p n) (hk n)) z₀ (so n).m 0 < wellXiBnd b₀ c₀ s c_lim / 4 :=
    hT1_ratio0.eventually (Iio_mem_nhds (by linarith [hxi_pos] : (0 : ℝ) < wellXiBnd b₀ c₀ s c_lim / 4))
  have hT0_big_B : ∀ᶠ n in atTop,
      2 * op.C_P * (1 + 2 * wellXiBnd b₀ c₀ s c_lim) / (wellXiBnd b₀ c₀ s c_lim / 2) <
        T_int (wellLienard c₀ s hs (p n) (hk n)) z₀ (so n).m 0 :=
    hT0_top.eventually (Filter.Ioi_mem_atTop _)
  have hm_small_ev := boundary_small_m_ev op.hC_P_pos (by positivity : 0 ≤ K_rat)
    (by positivity : 0 < c_neg1) hCJ1_nn hCJ2_nn (fun n => (so n).hm_pos) hso_m0
  filter_upwards [hp_ev, hB_ev, h14_ev, hm_hi_ev, hm_3_ev, hn_gt_ev,
    heta_ev, hxi_ev, hT1_lt_ev, hT0_big_B, hm_small_ev] with
      n hpn hBn h14n hmh h3m hngt heta_bd hxin hT1_lt hT0_big hmsm
  obtain ⟨ib, hcF_eq, hCF_eq, _, _, hdom_fn⟩ := hdom_all (p n) hpn (havail n) (hk n) (wr n) hBn
  exact boundary_stability_step hval hs hnot_pos op hm_hi_lt hcF hCF hxi_pos (hk n) (wr n) (hΓ n)
    (so n) ib hcF_eq hCF_eq (sigma_le_one_of_dist hs (hk n) h14n) hmh h3m hngt
    (hdom_fn (so n).m (so n).hm_gt_a hmh) (hG_ne n) heta_bd hxin hT1_lt hT0_big hmsm

end MatchingAndLemTwo

end TwoSaddlePairs
