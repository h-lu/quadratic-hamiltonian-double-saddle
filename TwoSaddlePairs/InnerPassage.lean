module

public import TwoSaddlePairs.MelnikovReturn

@[expose] public section

/-!
# Boundary Passage: Two Arrivals (`eq:F`..`eq:timebounds`, `lem:two`)

This module formalizes Section 5.1 of *Pairs of limit cycles near quadratic Hamiltonian
two-saddle loops*:

1. Compact-box Picard-Lindelöf exit curves for `C^1` Liénard flows (`exists_box_ode_exit`);
2. Uniform restoring and damping bounds `eq:F` (`wellZ0`, `eq_F_bounds`);
3. Inner branches `v_±(z, m)` (`eq:speed`), Wronskian variational derivative `eq:var`,
   and outer return map `P_out` (`eq:Pouter`);
4. Mismatch `Δ`, critical sum `L_crit` (`eq:critical`), `eq:timebounds`, `lem:two`, and
   boundary Floquet multiplier sign tests.
-/

namespace TwoSaddlePairs

open Set Filter Topology MeasureTheory

private lemma normalParams_norm_components_le (p : NormalParams) :
    |p.k| ≤ ‖p‖ ∧ |p.ρ| ≤ ‖p‖ ∧ |p.b| ≤ ‖p‖ ∧ |p.c| ≤ ‖p‖ ∧
    |p.d| ≤ ‖p‖ ∧ |p.α| ≤ ‖p‖ ∧ |p.β| ≤ ‖p‖ := by
  have h : ∀ i : Fin 7, |NormalParams.toFin p i| ≤ ‖p‖ := fun i =>
    norm_le_pi_norm (NormalParams.toFin p) i
  exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩

@[simp] private lemma normalParams_sub_k (p q : NormalParams) : (p - q).k = p.k - q.k := rfl
@[simp] private lemma normalParams_sub_ρ (p q : NormalParams) : (p - q).ρ = p.ρ - q.ρ := rfl
@[simp] private lemma normalParams_sub_b (p q : NormalParams) : (p - q).b = p.b - q.b := rfl
@[simp] private lemma normalParams_sub_c (p q : NormalParams) : (p - q).c = p.c - q.c := rfl
@[simp] private lemma normalParams_sub_d (p q : NormalParams) : (p - q).d = p.d - q.d := rfl
@[simp] private lemma normalParams_sub_α (p q : NormalParams) : (p - q).α = p.α - q.α := rfl
@[simp] private lemma normalParams_sub_β (p q : NormalParams) : (p - q).β = p.β - q.β := rfl

/-! ## Section 1: Compact-Box ODE Exit Helper -/

section BoxODE

private lemma exists_local_box_ode {f : ℝ × ℝ → ℝ × ℝ}
    (hf : ContDiffOn ℝ 1 f {q | 0 < q.1})
    {z_lo z_hi V_bd : ℝ} (hz_lo : 0 < z_lo) (hz_le : z_lo ≤ z_hi) (hV_pos : 0 < V_bd) :
    ∃ ε > (0 : ℝ), ∀ p ∈ Set.Icc z_lo z_hi ×ˢ Set.Icc (-V_bd) V_bd,
      ∃ γ : ℝ → ℝ × ℝ, γ 0 = p ∧ ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt γ (f (γ t)) t := by
  let S_box : Set (ℝ × ℝ) := Set.Icc z_lo z_hi ×ˢ Set.Icc (-V_bd) V_bd
  let r_loc : ℝ := z_lo / 2
  have hr_pos : 0 < r_loc := half_pos hz_lo
  let K_fat : Set (ℝ × ℝ) := Set.Icc (z_lo / 2) (z_hi + z_lo / 2) ×ˢ
    Set.Icc (-V_bd - z_lo / 2) (V_bd + z_lo / 2)
  have hK_sub : K_fat ⊆ {q : ℝ × ℝ | 0 < q.1} := fun q hq =>
    (half_pos hz_lo).trans_le hq.1.1
  have hK_comp : IsCompact K_fat := isCompact_Icc.prod isCompact_Icc
  have hK_conv : Convex ℝ K_fat := convex_Icc _ _ |>.prod (convex_Icc _ _)
  have hcont_f : ContinuousOn f K_fat := hf.continuousOn.mono hK_sub
  obtain ⟨L_raw, hL_raw⟩ := (hK_comp.image_of_continuousOn hcont_f).isBounded.subset_closedBall 0
  let L_val : ℝ := max L_raw 0
  let L : NNReal := ⟨L_val, le_max_right _ _⟩
  have hbound : ∀ q ∈ K_fat, ‖f q‖ ≤ L_val := fun q hq =>
    (mem_closedBall_zero_iff.1 (hL_raw ⟨q, hq, rfl⟩)).trans (le_max_left _ _)
  have hfd_cont : ContinuousOn (fun q => ‖fderiv ℝ f q‖₊) K_fat :=
    ((hf.continuousOn_fderiv_of_isOpen (isOpen_lt continuous_const continuous_fst) le_rfl).mono hK_sub).nnNorm
  obtain ⟨K_lip, hK_lip⟩ := hK_comp.bddAbove_image hfd_cont
  have hLip_K : LipschitzOnWith K_lip f K_fat :=
    hK_conv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun q hq => (hf.differentiableOn (by simp) q (hK_sub hq)).differentiableAt
        ((isOpen_lt continuous_const continuous_fst).mem_nhds (hK_sub hq)))
      (fun q hq => hK_lip ⟨q, hq, rfl⟩)
  let ε : ℝ := r_loc / (2 * (L_val + 1))
  have hε_pos : 0 < ε := by positivity
  refine ⟨ε, hε_pos, fun p hp => ?_⟩
  have hcb_sub : Metric.closedBall p r_loc ⊆ K_fat := by
    intro q hq
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hq
    have h1 := abs_le.1 (Real.dist_eq q.1 p.1 ▸ hq.1)
    have h2 := abs_le.1 (Real.dist_eq q.2 p.2 ▸ hq.2)
    have hp1 : z_lo ≤ p.1 ∧ p.1 ≤ z_hi := hp.1
    have hp2 : -V_bd ≤ p.2 ∧ p.2 ≤ V_bd := hp.2
    refine ⟨⟨by dsimp [r_loc] at h1; linarith [hp1.1, h1.1],
        by dsimp [r_loc] at h1; linarith [hp1.2, h1.2]⟩,
      ⟨by dsimp [r_loc] at h2; linarith [hp2.1, h2.1],
        by dsimp [r_loc] at h2; linarith [hp2.2, h2.2]⟩⟩
  have hPL : IsPicardLindelof (fun _ => f) (tmin := -ε) (tmax := ε)
      ⟨0, ⟨(neg_lt_zero.2 hε_pos).le, hε_pos.le⟩⟩ p ⟨r_loc, hr_pos.le⟩ 0 L K_lip := by
    refine IsPicardLindelof.of_time_independent (fun q hq => hbound q (hcb_sub hq))
      (hLip_K.mono hcb_sub) ?_
    simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_mk]
    have hL_le : L_val ≤ L_val + 1 := by linarith
    change L_val * ε ≤ r_loc - 0
    rw [sub_zero]
    calc L_val * ε ≤ (L_val + 1) * (r_loc / (2 * (L_val + 1))) :=
          mul_le_mul_of_nonneg_right hL_le hε_pos.le
      _ = r_loc / 2 := by field_simp [(show 0 < L_val + 1 by positivity).ne']
      _ ≤ r_loc := half_le_self hr_pos.le
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL
    (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ (0 : NNReal)))
  refine ⟨α.compProj, ?_, fun t ht => ?_⟩
  · have h0 := (ODE.FunSpace.isFixedPt_next_iff hPL
      (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ (0 : NNReal)))).1 hα
      ⟨0, ⟨(neg_lt_zero.2 hε_pos).le, hε_pos.le⟩⟩
    rw [ODE.FunSpace.compProj_of_mem ⟨(neg_lt_zero.2 hε_pos).le, hε_pos.le⟩]
    simpa using h0
  · have hderiv_within : HasDerivWithinAt (ODE.picard (fun _ => f) 0 p α.compProj)
        (f (α.compProj t)) (Set.Icc (-ε) ε) t := by
      refine ODE.hasDerivWithinAt_picard_Icc ⟨(neg_lt_zero.2 hε_pos).le, hε_pos.le⟩ ?_
        α.continuous_compProj.continuousOn
        (fun s _ => α.compProj_mem_closedBall hPL.mul_max_le) p ⟨ht.1.le, ht.2.le⟩
      exact (hf.continuousOn.mono hK_sub).comp continuousOn_snd
        (fun _ hs => hcb_sub hs.2)
    have heq_on : Set.EqOn α.compProj (ODE.picard (fun _ => f) 0 p α.compProj)
        (Set.Icc (-ε) ε) := fun s hs => by
      have hfix := (ODE.FunSpace.isFixedPt_next_iff hPL
        (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ (0 : NNReal)))).1 hα ⟨s, hs⟩
      rw [ODE.FunSpace.compProj_of_mem hs]; exact hfix
    have hdw := hderiv_within.congr (fun s hs => heq_on hs) (heq_on ⟨ht.1.le, ht.2.le⟩)
    exact hdw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private lemma glue_ode_right {f : ℝ × ℝ → ℝ × ℝ} {a T δ : ℝ} (ha : a < 0) (hT : 0 ≤ T)
    (hδ : 0 < δ) {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (h1 : ∀ t ∈ Set.Ioo a (T + δ), HasDerivAt γ₁ (f (γ₁ t)) t)
    (h2 : ∀ t ∈ Set.Ioo (-δ) (2 * δ), HasDerivAt γ₂ (f (γ₂ t)) t)
    (hjoin : γ₂ 0 = γ₁ T) :
    let γ := fun t => if t ≤ T then γ₁ t else γ₂ (t - T)
    (∀ t ∈ Set.Icc a T, γ t = γ₁ t) ∧
    (∀ t ∈ Set.Icc 0 (2 * δ), γ (T + t) = γ₂ t) ∧
    (∀ t ∈ Set.Ioo a (T + 2 * δ), HasDerivAt γ (f (γ t)) t) := by
  intro γ
  refine ⟨fun t ht => if_pos ht.2, fun t ht => ?_, fun t ht => ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [γ, hjoin]
    · dsimp [γ]; rw [if_neg (by linarith), add_sub_cancel_left]
  · rcases lt_trichotomy t T with hlt | rfl | hgt
    · have hev : γ =ᶠ[𝓝 t] γ₁ := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact if_pos hs.le
      have hval : γ t = γ₁ t := if_pos hlt.le
      rw [hval]
      exact (h1 t ⟨ht.1, by linarith [hlt, hδ]⟩).congr_of_eventuallyEq hev
    · have hL : HasDerivWithinAt γ (f (γ t)) (Set.Iic t) t := by
        have hval : γ t = γ₁ t := if_pos le_rfl
        have h1' : HasDerivWithinAt γ₁ (f (γ t)) (Set.Iic t) t := by
          rw [hval]; exact (h1 t ⟨ht.1, by linarith [hδ]⟩).hasDerivWithinAt
        refine h1'.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.2 le_rfl)
        exact eventually_nhdsWithin_of_forall fun s hs => by
          dsimp [γ]; exact if_pos hs
      have hR : HasDerivWithinAt γ (f (γ t)) (Set.Ici t) t := by
        let φ : ℝ → ℝ := fun r => r - t
        have hφ0 : φ t = 0 := sub_self t
        have hm : HasDerivAt φ 1 t := by simpa [φ] using (hasDerivAt_id t).sub_const t
        have h2_0 := h2 0 ⟨neg_lt_zero.2 hδ, by linarith⟩
        have h2_0' : HasDerivAt γ₂ (f (γ₂ (φ t))) (φ t) := hφ0.symm ▸ h2_0
        have h2' := h2_0'.scomp t hm
        rw [one_smul] at h2'
        have hval : γ t = γ₂ (φ t) := by simp [γ, φ, sub_self, hjoin]
        rw [← hval] at h2'
        refine h2'.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Ici.2 le_rfl)
        refine eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) => ?_
        rcases eq_or_lt_of_le hs with rfl | hgt'
        · simp [γ, φ, hjoin]
        · dsimp [γ]; exact ite_eq_right (fun h => not_le.2 hgt' h)
      exact (hL.union hR).hasDerivAt (by simp)
    · have hmem : t - T ∈ Set.Ioo (-δ) (2 * δ) := ⟨by linarith, by linarith [ht.2]⟩
      have hm : HasDerivAt (fun r : ℝ => r - T) 1 t := by simpa using (hasDerivAt_id t).sub_const T
      have h2' := (h2 (t - T) hmem).scomp t hm
      rw [one_smul] at h2'
      have hev : γ =ᶠ[𝓝 t] fun r => γ₂ (r - T) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        dsimp [γ]; exact if_neg (not_le.2 hs)
      have hval : γ t = γ₂ (t - T) := if_neg (not_le.2 hgt)
      rw [hval]
      exact h2'.congr_of_eventuallyEq hev

/-- Step forward inside `S_box` along `Stay` until `Done` is reached within `N_max` steps. -/
lemma exists_box_ode_exit {f : ℝ × ℝ → ℝ × ℝ}
    (hf : ContDiffOn ℝ 1 f {q | 0 < q.1})
    {z_lo z_hi V_bd : ℝ} (hz_lo : 0 < z_lo) (hz_le : z_lo ≤ z_hi) (hV_pos : 0 < V_bd)
    {Stay Done : ℝ × ℝ → Prop}
    (hstep : ∀ δ > (0 : ℝ), ∃ N_max : ℕ,
      (∀ (n : ℕ) (γ : ℝ → ℝ × ℝ),
        (∀ t ∈ Set.Icc 0 (n * δ), γ t ∈ Set.Icc z_lo z_hi ×ˢ Set.Icc (-V_bd) V_bd ∧ Stay (γ t)) →
        (∀ t ∈ Set.Ioo 0 (n * δ), HasDerivAt γ (f (γ t)) t) → n ≤ N_max) ∧
      (∀ p ∈ Set.Icc z_lo z_hi ×ˢ Set.Icc (-V_bd) V_bd, Stay p →
        ∀ γ : ℝ → ℝ × ℝ, γ 0 = p → (∀ t ∈ Set.Ioo (- (2 * δ)) (2 * δ), HasDerivAt γ (f (γ t)) t) →
          (∀ t ∈ Set.Icc 0 δ, γ t ∈ Set.Icc z_lo z_hi ×ˢ Set.Icc (-V_bd) V_bd ∧ Stay (γ t)) ∨
          (∃ t ∈ Set.Icc 0 δ, (∀ s ∈ Set.Icc 0 t, γ s ∈ Set.Icc z_lo z_hi ×ˢ Set.Icc (-V_bd) V_bd) ∧
            Done (γ t))))
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Set.Icc z_lo z_hi ×ˢ Set.Icc (-V_bd) V_bd) (hstay₀ : Stay p₀) :
    ∃ (T δ : ℝ) (γ : ℝ → ℝ × ℝ), 0 ≤ T ∧ 0 < δ ∧ γ 0 = p₀ ∧
      (∀ t ∈ Set.Ioo (-δ) (T + δ), HasDerivAt γ (f (γ t)) t) ∧
      (∀ t ∈ Set.Icc 0 T, γ t ∈ Set.Icc z_lo z_hi ×ˢ Set.Icc (-V_bd) V_bd) ∧
      Done (γ T) := by
  obtain ⟨ε, hε_pos, hloc⟩ := exists_local_box_ode hf hz_lo hz_le hV_pos
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  have h2δ : 2 * δ = ε := by dsimp [δ]; ring
  obtain ⟨N_max, hN_bd, hbranch⟩ := hstep δ hδ_pos
  have hchain : ∀ n : ℕ,
      (∃ (γ : ℝ → ℝ × ℝ), γ 0 = p₀ ∧
        (∀ t ∈ Set.Ioo (-δ) (n * δ + δ), HasDerivAt γ (f (γ t)) t) ∧
        (∀ t ∈ Set.Icc 0 (n * δ), γ t ∈ Set.Icc z_lo z_hi ×ˢ Set.Icc (-V_bd) V_bd ∧ Stay (γ t))) ∨
      (∃ (T : ℝ) (γ : ℝ → ℝ × ℝ), 0 ≤ T ∧ γ 0 = p₀ ∧
        (∀ t ∈ Set.Ioo (-δ) (T + δ), HasDerivAt γ (f (γ t)) t) ∧
        (∀ t ∈ Set.Icc 0 T, γ t ∈ Set.Icc z_lo z_hi ×ˢ Set.Icc (-V_bd) V_bd) ∧
        Done (γ T)) := by
    intro n
    induction n with
    | zero =>
      left
      obtain ⟨γ₀, hγ₀0, hγ₀⟩ := hloc p₀ hp₀
      refine ⟨γ₀, hγ₀0, fun t ht => ?_, ?_⟩
      · simp only [Nat.cast_zero, zero_mul, zero_add] at ht
        exact hγ₀ t ⟨by linarith [ht.1, hδ_pos], by linarith [ht.2, hδ_pos]⟩
      · intro t ht
        simp only [Nat.cast_zero, zero_mul] at ht
        have ht0 : t = 0 := by linarith [ht.1, ht.2]
        subst ht0; rw [hγ₀0]; exact ⟨hp₀, hstay₀⟩
    | succ k ih =>
      rcases ih with ⟨γ, hγ0, hγ_ode, hγ_stay⟩ | hdone
      · have hk_nn : (0 : ℝ) ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
        have hkT_mem := hγ_stay ((k : ℝ) * δ) ⟨hk_nn, le_rfl⟩
        obtain ⟨γ₂, hγ₂0, hγ₂_ode⟩ := hloc (γ ((k : ℝ) * δ)) hkT_mem.1
        rcases hbranch (γ ((k : ℝ) * δ)) hkT_mem.1 hkT_mem.2 γ₂ hγ₂0
            (fun t ht => hγ₂_ode t (h2δ ▸ ht)) with hstay_next | ⟨t_ex, ht_ex, hbox, hdone_ex⟩
        · left
          let γ' : ℝ → ℝ × ℝ := fun t => if t ≤ (k : ℝ) * δ then γ t else γ₂ (t - (k : ℝ) * δ)
          have hγ₂' : ∀ t ∈ Set.Ioo (-δ) (2 * δ), HasDerivAt γ₂ (f (γ₂ t)) t :=
            fun t ht => hγ₂_ode t (h2δ ▸ ⟨by linarith [ht.1, hδ_pos], ht.2⟩)
          have hglue := glue_ode_right (neg_lt_zero.2 hδ_pos) hk_nn hδ_pos
            (fun t ht => hγ_ode t ⟨ht.1, ht.2⟩) hγ₂' hγ₂0
          have hk1 : (((k + 1 : ℕ) : ℝ)) * δ = (k : ℝ) * δ + δ := by push_cast; ring
          refine ⟨γ', ?_, fun t ht => ?_, fun t ht => ?_⟩
          · exact (hglue.1 0 ⟨(neg_lt_zero.2 hδ_pos).le, hk_nn⟩).trans hγ0
          · rw [hk1] at ht; exact hglue.2.2 t ⟨ht.1, by linarith [ht.2, hδ_pos]⟩
          · rw [hk1] at ht
            rcases le_total t ((k : ℝ) * δ) with hle | hge
            · have hpt : γ' t = γ t := hglue.1 t ⟨(neg_lt_zero.2 hδ_pos).le.trans ht.1, hle⟩
              rw [hpt]; exact hγ_stay t ⟨ht.1, hle⟩
            · have hs : t - (k : ℝ) * δ ∈ Set.Icc 0 δ := ⟨by linarith, by linarith [ht.2]⟩
              have harg : (k : ℝ) * δ + (t - (k : ℝ) * δ) = t := by ring
              have hpt : γ' ((k : ℝ) * δ + (t - (k : ℝ) * δ)) = γ₂ (t - (k : ℝ) * δ) :=
                hglue.2.1 (t - (k : ℝ) * δ) ⟨hs.1, hs.2.trans (by linarith [hδ_pos])⟩
              rw [harg] at hpt
              rw [hpt]; exact hstay_next (t - (k : ℝ) * δ) hs
        · right
          let γ' : ℝ → ℝ × ℝ := fun t => if t ≤ (k : ℝ) * δ then γ t else γ₂ (t - (k : ℝ) * δ)
          have hγ₂' : ∀ t ∈ Set.Ioo (-δ) (2 * δ), HasDerivAt γ₂ (f (γ₂ t)) t :=
            fun t ht => hγ₂_ode t (h2δ ▸ ⟨by linarith [ht.1, hδ_pos], ht.2⟩)
          have hglue := glue_ode_right (neg_lt_zero.2 hδ_pos) hk_nn hδ_pos
            (fun t ht => hγ_ode t ⟨ht.1, ht.2⟩) hγ₂' hγ₂0
          refine ⟨(k : ℝ) * δ + t_ex, γ', add_nonneg hk_nn ht_ex.1, ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
          · exact (hglue.1 0 ⟨(neg_lt_zero.2 hδ_pos).le, hk_nn⟩).trans hγ0
          · exact hglue.2.2 t ⟨ht.1, by linarith [ht.2, ht_ex.2, hδ_pos]⟩
          · rcases le_total t ((k : ℝ) * δ) with hle | hge
            · have hpt : γ' t = γ t := hglue.1 t ⟨(neg_lt_zero.2 hδ_pos).le.trans ht.1, hle⟩
              rw [hpt]; exact (hγ_stay t ⟨ht.1, hle⟩).1
            · have hs : t - (k : ℝ) * δ ∈ Set.Icc 0 t_ex := ⟨by linarith, by linarith [ht.2]⟩
              have harg : (k : ℝ) * δ + (t - (k : ℝ) * δ) = t := by ring
              have hpt : γ' ((k : ℝ) * δ + (t - (k : ℝ) * δ)) = γ₂ (t - (k : ℝ) * δ) :=
                hglue.2.1 (t - (k : ℝ) * δ) ⟨hs.1, hs.2.trans (ht_ex.2.trans (by linarith [hδ_pos]))⟩
              rw [harg] at hpt
              rw [hpt]; exact hbox (t - (k : ℝ) * δ) hs
          · have hpt : γ' ((k : ℝ) * δ + t_ex) = γ₂ t_ex :=
              hglue.2.1 t_ex ⟨ht_ex.1, ht_ex.2.trans (by linarith [hδ_pos])⟩
            rw [hpt]; exact hdone_ex
      · right; exact hdone
  rcases hchain (N_max + 1) with ⟨γ, _, hγ_ode, hγ_stay⟩ | ⟨T, γ, hT, hγ0, hγ_ode, hbox, hdone⟩
  · exfalso
    have hle := hN_bd (N_max + 1) γ hγ_stay
      (fun t ht => hγ_ode t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    omega
  · exact ⟨T, δ, γ, hT, hδ_pos, hγ0, hγ_ode, hbox, hdone⟩

end BoxODE

/-! ## Section 2A: Section `z₀` and Uniform `eq:F` Bounds -/

section EqF

/-- Small inner-outer matching section `z₀` on the limiting well. -/
noncomputable def wellZ0 (b₀ c₀ s : ℝ) : ℝ :=
  let c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  min (min (Real.sqrt (wellPlim b₀ c₀ s c_lim) / 4) (1 / 4))
    (min (1 / (64 * (|b₀| + |c₀| + 1))) (1 / 64))

lemma wellZ0_pos {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (hnot_pos : ¬ (s = -1 ∧ 0 < c₀)) : 0 < wellZ0 b₀ c₀ s := by
  dsimp [wellZ0]
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  have hnav : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩
    · exact hnot_pos ⟨rfl, hc⟩
    · simp [c_lim, hc0] at hc_nn; linarith
  have hP := (well_limit_props hval hs hnav).1
  refine lt_min (lt_min (div_pos (Real.sqrt_pos.2 hP) (by norm_num)) (by norm_num))
    (lt_min (by positivity) (by norm_num))

lemma wellZ0_lt_sqrt_wellPlim {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (hnot_pos : ¬ (s = -1 ∧ 0 < c₀)) :
    let c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
    wellZ0 b₀ c₀ s < Real.sqrt (wellPlim b₀ c₀ s c_lim) / 2 := by
  dsimp only [wellZ0]
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  have hnav : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩
    · exact hnot_pos ⟨rfl, hc⟩
    · simp [c_lim, hc0] at hc_nn; linarith
  have hP := (well_limit_props hval hs hnav).1
  exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt
    (div_lt_div_of_pos_left (Real.sqrt_pos.2 hP) (by norm_num) (by norm_num)))

lemma wellZ0_le_quarter (b₀ c₀ s : ℝ) : wellZ0 b₀ c₀ s ≤ 1 / 4 :=
  (min_le_left _ _).trans (min_le_right _ _)

/-- Inner scaling speed scale `ω(lp, z) = √(lp.σ + z ^ lp.k)`. -/
noncomputable def omega (lp : LienardParams) (z : ℝ) : ℝ :=
  Real.sqrt (lp.σ + z ^ lp.k)

/-- Energy integral `E(lp, z, m) = ∫ t in m..z, lp.F t`. -/
noncomputable def innerE (lp : LienardParams) (z m : ℝ) : ℝ :=
  ∫ t in m..z, lp.F t

private lemma hasDerivAt_F_pos (lp : LienardParams) {z : ℝ} (hz : 0 < z) :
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
    have hd := (((((hasDerivAt_const z (lp.σ * lp.R)).add (hq.const_mul lp.b_s)).add
      (hq2.const_mul lp.c_s)).sub (hinv1.const_mul (lp.A * lp.D))).sub
      (hinv2.const_mul (lp.D ^ 2)))
    convert hd using 1
    ring
  have heqF : lp.F = id * fun x : ℝ => lp.U (x ^ lp.k) := by
    ext x; simp [LienardParams.F]
  rw [heqF]
  have hF_der := (hasDerivAt_id z).mul hU_der
  refine hF_der.congr_deriv ?_
  have hmul1 : z * (lp.b_s * (lp.k * z ^ (lp.k - 1))) = lp.k * lp.b_s * z ^ lp.k := by
    calc z * (lp.b_s * (lp.k * z ^ (lp.k - 1))) = lp.b_s * (z * (lp.k * z ^ (lp.k - 1))) := by ring
      _ = lp.b_s * (lp.k * z ^ lp.k) := by rw [hz_mul]
      _ = lp.k * lp.b_s * z ^ lp.k := by ring
  have hmul2 : z * (lp.c_s * (2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1)))) =
      2 * lp.k * lp.c_s * (z ^ lp.k) ^ 2 := by
    calc z * (lp.c_s * (2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1))))
        = 2 * lp.c_s * z ^ lp.k * (z * (lp.k * z ^ (lp.k - 1))) := by ring
      _ = 2 * lp.c_s * z ^ lp.k * (lp.k * z ^ lp.k) := by rw [hz_mul]
      _ = 2 * lp.k * lp.c_s * (z ^ lp.k) ^ 2 := by ring
  have hmul3 : z * (lp.A * lp.D * (-(lp.k * z ^ (lp.k - 1)) / (z ^ lp.k) ^ 2)) =
      -(lp.k * lp.A * lp.D / z ^ lp.k) := by
    calc z * (lp.A * lp.D * (-(lp.k * z ^ (lp.k - 1)) / (z ^ lp.k) ^ 2))
        = -(lp.A * lp.D * (z * (lp.k * z ^ (lp.k - 1))) / (z ^ lp.k) ^ 2) := by ring
      _ = -(lp.A * lp.D * (lp.k * z ^ lp.k) / (z ^ lp.k) ^ 2) := by rw [hz_mul]
      _ = -(lp.k * lp.A * lp.D / z ^ lp.k) := by field_simp [hq_pos.ne']
  have hmul4 : z * (lp.D ^ 2 * (-(2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1))) / ((z ^ lp.k) ^ 2) ^ 2)) =
      -(2 * lp.k * lp.D ^ 2 / (z ^ lp.k) ^ 2) := by
    calc z * (lp.D ^ 2 * (-(2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1))) / ((z ^ lp.k) ^ 2) ^ 2))
        = -(lp.D ^ 2 * 2 * z ^ lp.k * (z * (lp.k * z ^ (lp.k - 1))) / ((z ^ lp.k) ^ 2) ^ 2) := by ring
      _ = -(lp.D ^ 2 * 2 * z ^ lp.k * (lp.k * z ^ lp.k) / ((z ^ lp.k) ^ 2) ^ 2) := by rw [hz_mul]
      _ = -(2 * lp.k * lp.D ^ 2 / (z ^ lp.k) ^ 2) := by field_simp [hq_pos.ne']
  dsimp [LienardParams.U]
  have hterm :
      z * (lp.b_s * (lp.k * z ^ (lp.k - 1)) + lp.c_s * (2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1))) -
          lp.A * lp.D * (-(lp.k * z ^ (lp.k - 1)) / (z ^ lp.k) ^ 2) -
        lp.D ^ 2 * (-(2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1))) / ((z ^ lp.k) ^ 2) ^ 2)) =
      lp.k * lp.b_s * z ^ lp.k + 2 * lp.k * lp.c_s * (z ^ lp.k) ^ 2 -
        -(lp.k * lp.A * lp.D / z ^ lp.k) - -(2 * lp.k * lp.D ^ 2 / (z ^ lp.k) ^ 2) := by
    rw [mul_sub, mul_sub, mul_add, hmul1, hmul2, hmul3, hmul4]
  calc 1 * (lp.σ * lp.R + lp.b_s * z ^ lp.k + lp.c_s * (z ^ lp.k) ^ 2 -
          lp.A * lp.D / z ^ lp.k - lp.D ^ 2 / (z ^ lp.k) ^ 2) +
        z * (lp.b_s * (lp.k * z ^ (lp.k - 1)) +
          lp.c_s * (2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1))) -
          lp.A * lp.D * (-(lp.k * z ^ (lp.k - 1)) / (z ^ lp.k) ^ 2) -
          lp.D ^ 2 * (-(2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1))) / ((z ^ lp.k) ^ 2) ^ 2))
      = lp.σ * lp.R + lp.b_s * z ^ lp.k + lp.c_s * (z ^ lp.k) ^ 2 -
          lp.A * lp.D / z ^ lp.k - lp.D ^ 2 / (z ^ lp.k) ^ 2 +
        (lp.k * lp.b_s * z ^ lp.k + 2 * lp.k * lp.c_s * (z ^ lp.k) ^ 2 -
          -(lp.k * lp.A * lp.D / z ^ lp.k) - -(2 * lp.k * lp.D ^ 2 / (z ^ lp.k) ^ 2)) := by
        rw [hterm]; ring
    _ = lp.σ * lp.R + (lp.k + 1) * lp.b_s * z ^ lp.k + (2 * lp.k + 1) * lp.c_s * (z ^ lp.k) ^ 2 +
        (lp.k - 1) * lp.A * lp.D / z ^ lp.k + (2 * lp.k - 1) * lp.D ^ 2 / (z ^ lp.k) ^ 2 := by ring

private lemma hasDerivAt_G_pos (lp : LienardParams) {z : ℝ} (hz : 0 < z) :
    HasDerivAt lp.G (lp.k / z * (lp.B * z ^ lp.k - lp.C / z ^ lp.k)) z := by
  have hq : HasDerivAt (fun x : ℝ => x ^ lp.k) (lp.k * z ^ (lp.k - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have hq_pos : 0 < z ^ lp.k := Real.rpow_pos_of_pos hz _
  have hinv : HasDerivAt (fun x : ℝ => (x ^ lp.k)⁻¹) (-(lp.k * z ^ (lp.k - 1)) / (z ^ lp.k) ^ 2) z :=
    hq.inv hq_pos.ne'
  have heqG : lp.G = fun x => lp.A + lp.B * x ^ lp.k + lp.C * (x ^ lp.k)⁻¹ := by
    ext x; simp [LienardParams.G, div_eq_mul_inv]
  rw [heqG]
  have hd := ((hasDerivAt_const z lp.A).add (hq.const_mul lp.B)).add (hinv.const_mul lp.C)
  convert hd using 1
  have hz_mul : z * z ^ (lp.k - 1) = z ^ lp.k := by
    calc z * z ^ (lp.k - 1) = z ^ (1 : ℝ) * z ^ (lp.k - 1) := by rw [Real.rpow_one]
      _ = z ^ (1 + (lp.k - 1)) := by rw [← Real.rpow_add hz]
      _ = z ^ lp.k := by ring_nf
  rw [← hz_mul]
  field_simp [hz.ne', hq_pos.ne']
  ring

private lemma smallAC_AD_D2 (lp : LienardParams) {q : ℝ} (hq_pos : 0 < q)
    (hD_q : |lp.D| / q ≤ 2 * lp.δ) :
    |lp.A * lp.D| / q ≤ 2 * lp.σ * |lp.α| ∧ lp.D ^ 2 / q ^ 2 ≤ 4 * lp.σ := by
  have hA : |lp.A| = lp.δ * |lp.α| := by dsimp [LienardParams.A]; rw [abs_mul, abs_of_pos lp.hδ_pos]
  have hAD : |lp.A * lp.D| / q ≤ 2 * lp.σ * |lp.α| := by
    rw [abs_mul, mul_div_assoc, hA]
    calc lp.δ * |lp.α| * (|lp.D| / q) ≤ lp.δ * |lp.α| * (2 * lp.δ) :=
          mul_le_mul_of_nonneg_left hD_q (mul_nonneg lp.hδ_pos.le (abs_nonneg _))
      _ = 2 * lp.σ * |lp.α| := by dsimp [LienardParams.σ]; ring
  have hD2 : lp.D ^ 2 / q ^ 2 ≤ 4 * lp.σ := by
    have hsq : (|lp.D| / q) ^ 2 ≤ (2 * lp.δ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hq_pos.le) hD_q 2
    rw [div_pow, sq_abs] at hsq
    calc lp.D ^ 2 / q ^ 2 ≤ (2 * lp.δ) ^ 2 := hsq
      _ = 4 * lp.σ := by dsimp [LienardParams.σ]; ring
  exact ⟨hAD, hD2⟩

private lemma fin_kb_kc_bd {B C0 k b_s c_s q : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C0)
    (hk1 : 7 / 4 ≤ k) (hk2 : k ≤ 9 / 4) (hq_pos : 0 < q) (hq1 : q ≤ 1)
    (hz_bd : q ≤ 1 / (64 * (B + C0 + 1))) (hbs : |b_s| ≤ B + 1) (hcs : |c_s| ≤ C0 + 1) :
    |(k + 1) * b_s * q| ≤ 1 / 8 ∧ |(2 * k + 1) * c_s * q ^ 2| ≤ 1 / 8 ∧
      (k + 1) * b_s * q ≤ 4 * (B + 1) * q ∧ (2 * k + 1) * c_s * q ^ 2 ≤ 6 * (C0 + 1) * q := by
  have hden_pos : 0 < B + C0 + 1 := by linarith
  have hq2 : q ^ 2 ≤ q := by
    calc q ^ 2 = q * q := sq _
      _ ≤ q * 1 := mul_le_mul_of_nonneg_left hq1 hq_pos.le
      _ = q := mul_one _
  have hk4 : |k + 1| ≤ 4 := by rw [abs_of_pos (by linarith)]; linarith
  have hk6 : |2 * k + 1| ≤ 6 := by rw [abs_of_pos (by linarith)]; linarith
  have hkb : |(k + 1) * b_s * q| ≤ 1 / 8 := by
    rw [abs_mul, abs_mul, abs_of_pos hq_pos]
    calc |k + 1| * |b_s| * q
        ≤ 4 * (B + 1) * (1 / (64 * (B + C0 + 1))) :=
          mul_le_mul (mul_le_mul hk4 hbs (abs_nonneg _) (by norm_num)) hz_bd hq_pos.le (by positivity)
      _ ≤ 4 * (B + C0 + 1) * (1 / (64 * (B + C0 + 1))) := by
          gcongr; linarith
      _ = 1 / 16 := by field_simp [hden_pos.ne']; ring
      _ ≤ 1 / 8 := by norm_num
  have hkc : |(2 * k + 1) * c_s * q ^ 2| ≤ 1 / 8 := by
    rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hq_pos)]
    calc |2 * k + 1| * |c_s| * q ^ 2
        ≤ 6 * (C0 + 1) * (1 / (64 * (B + C0 + 1))) :=
          mul_le_mul (mul_le_mul hk6 hcs (abs_nonneg _) (by norm_num))
            (hq2.trans hz_bd) (sq_nonneg _) (by positivity)
      _ ≤ 6 * (B + C0 + 1) * (1 / (64 * (B + C0 + 1))) := by
          gcongr; linarith
      _ = 3 / 32 := by field_simp [hden_pos.ne']; ring
      _ ≤ 1 / 8 := by norm_num
  have hhi_kb : (k + 1) * b_s * q ≤ 4 * (B + 1) * q := by
    have h4 : (k + 1) * b_s ≤ 4 * (B + 1) :=
      calc (k + 1) * b_s ≤ (k + 1) * |b_s| := mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
        _ ≤ 4 * (B + 1) := mul_le_mul (by linarith) hbs (abs_nonneg _) (by norm_num)
    exact mul_le_mul_of_nonneg_right h4 hq_pos.le
  have hhi_kc : (2 * k + 1) * c_s * q ^ 2 ≤ 6 * (C0 + 1) * q := by
    have h6 : (2 * k + 1) * c_s ≤ 6 * (C0 + 1) :=
      calc (2 * k + 1) * c_s ≤ (2 * k + 1) * |c_s| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
        _ ≤ 6 * (C0 + 1) := mul_le_mul (by linarith) hcs (abs_nonneg _) (by norm_num)
    calc (2 * k + 1) * c_s * q ^ 2
        ≤ (6 * (C0 + 1)) * q ^ 2 := mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
      _ ≤ 6 * (C0 + 1) * q := mul_le_mul_of_nonneg_left hq2 (by positivity)
  exact ⟨hkb, hkc, hhi_kb, hhi_kc⟩

private lemma fin_deriv_sum_combine {B C0 R kb kc ad d2 q : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C0)
    (hq_pos : 0 < q) (hq1 : q ≤ 1)
    (hR_ge : 7 / 8 ≤ R) (hR_le : R ≤ 2)
    (hkb_lo : -(1 / 8) ≤ kb) (hkc_lo : -(1 / 8) ≤ kc) (had_lo : -(1 / 8) ≤ ad) (had_hi : ad ≤ 1 / 8)
    (hd2_nn : 0 ≤ d2) (hd2_le : d2 ≤ 16)
    (hhi_kb : kb ≤ 4 * (B + 1) * q) (hhi_kc : kc ≤ 6 * (C0 + 1) * q) :
    1 / 4 * (1 + q) ≤ 1 * R + kb + kc + ad + d2 ∧
      1 * R + kb + kc + ad + d2 ≤ (32 + 4 * B + 6 * C0) * (1 + q) := by
  constructor
  · linarith
  · calc 1 * R + kb + kc + ad + d2
        ≤ 2 + 4 * (B + 1) * q + 6 * (C0 + 1) * q + 1 / 8 + 16 := by linarith
      _ ≤ (32 + 4 * B + 6 * C0) * (1 + q) := by nlinarith [hq_pos, hB, hC]

private lemma eq_F_deriv_bounds_fin {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (hnot_pos : ¬ (s = -1 ∧ 0 < c₀)) (hfin : ¬ (s = -1 ∧ c₀ = 0)) :
    let z₀ := wellZ0 b₀ c₀ s
    ∃ r > (0 : ℝ), ∃ c_F C_F : ℝ, 0 < c_F ∧ 0 < C_F ∧
      ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
        ¬ isUnavailableSide b₀ c₀ s p.c →
        ∀ (hk : 0 < p.k) (wr : WellRootData (wellLienard c₀ s hs p hk)) (z : ℝ),
          let lp := wellLienard c₀ s hs p hk
          (if lp.d = 0 then 0 else wr.L ^ (1 / lp.k)) ≤ z → 0 < z → z ≤ z₀ →
          c_F * (lp.σ + z ^ lp.k) ≤ deriv lp.F z ∧ deriv lp.F z ≤ C_F * (lp.σ + z ^ lp.k) := by
  let z₀ := wellZ0 b₀ c₀ s
  have hz₀_pos : 0 < z₀ := wellZ0_pos hval hs hnot_pos
  have hz₀_le : z₀ ≤ 1 / (64 * (|b₀| + |c₀| + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  let r := min (1 / 32) (1 / (64 * (|b₀| + |c₀| + 1)))
  have hr_pos : 0 < r := by positivity
  refine ⟨r, hr_pos, 1 / 4, 32 + 4 * |b₀| + 6 * |c₀|, by norm_num, by positivity, ?_⟩
  intro p hp _ hk wr z; dsimp only; intro hz_a hz_pos hz_le
  let lp := wellLienard c₀ s hs p hk
  have hnot_dist : ¬ (s = -1 ∧ c₀ = 0 ∧ p.c < 0) := fun h => hfin ⟨h.1, h.2.1⟩
  have hσ_eq : lp.σ = 1 := wellLienard_sigma_fin hnot_dist
  have hcomp := normalParams_norm_components_le (p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩)
  have hdist : ‖p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩‖ < r := by simpa [dist_eq_norm] using hp
  have hk_d : |p.k - 2| < r := (hcomp.1).trans_lt hdist
  have hρ_d : |p.ρ - 1| < r := (hcomp.2.1).trans_lt hdist
  have hb_d : |p.b - b₀| < r := (hcomp.2.2.1).trans_lt hdist
  have hc_d : |p.c - c₀| < r := (hcomp.2.2.2.1).trans_lt hdist
  have hd_d : |p.d| < r := by simpa using (hcomp.2.2.2.2.1).trans_lt hdist
  have hα_d : |p.α| < r := by simpa using (hcomp.2.2.2.2.2.1).trans_lt hdist
  have hβ_d : |p.β| < r := by simpa using (hcomp.2.2.2.2.2.2).trans_lt hdist
  have hr_le : r ≤ 1 / 32 := min_le_left _ _
  have hk_bounds : 7 / 4 ≤ lp.k ∧ lp.k ≤ 9 / 4 := by
    have : lp.k = p.k := rfl
    have h1 := abs_lt.1 hk_d
    constructor <;> linarith
  have hq_pos : 0 < z ^ lp.k := Real.rpow_pos_of_pos hz_pos _
  have hz_le_1 : z ≤ 1 := hz_le.trans ((wellZ0_le_quarter b₀ c₀ s).trans (by norm_num))
  have hq_le_z : z ^ lp.k ≤ z :=
    Real.rpow_le_self_of_le_one hz_pos.le hz_le_1 (by linarith [hk_bounds.1])
  have hq_le_1 : z ^ lp.k ≤ 1 := hq_le_z.trans hz_le_1
  have hq_ge_L : wr.L ≤ z ^ lp.k := by
    by_cases hd0 : lp.d = 0
    · rw [(wr.hL_eq0_iff.1 hd0)]; exact hq_pos.le
    · have hz_a' : (if lp.d = 0 then 0 else wr.L ^ (1 / lp.k)) ≤ z := hz_a
      have ha_le_z : wr.L ^ (1 / lp.k) ≤ z := by
        simpa [hd0] using hz_a'
      have ha_pos : 0 < wr.L ^ (1 / lp.k) :=
        Real.rpow_pos_of_pos (lt_of_le_of_ne wr.hL_nonneg (Ne.symm (mt wr.hL_eq0_iff.2 hd0))) _
      have h1 := Real.rpow_le_rpow ha_pos.le ha_le_z (by linarith [hk_bounds.1] : 0 ≤ lp.k)
      have hpow : (wr.L ^ (1 / lp.k)) ^ lp.k = wr.L := by
        rw [← Real.rpow_mul (lt_of_le_of_ne wr.hL_nonneg (Ne.symm (mt wr.hL_eq0_iff.2 hd0))).le,
          one_div_mul_cancel lp.hk_pos.ne', Real.rpow_one]
      linarith
  have hsm := lp.smallAC_bounds (fun hd => (wr.hL_lo hd).le) hq_ge_L hq_pos
  obtain ⟨hAD_q, hD2_q⟩ := smallAC_AD_D2 lp hq_pos hsm.1
  have hR_ge : 7 / 8 ≤ lp.R := by
    have h1 := abs_lt.1 hρ_d
    have h2 : |p.β * p.d| ≤ r * r := by
      rw [abs_mul]; exact mul_le_mul hβ_d.le hd_d.le (abs_nonneg _) (by positivity)
    have hrr : r * r ≤ 1 / 1024 := by nlinarith [hr_le, hr_pos]
    have h3 := abs_le.1 h2
    change 7 / 8 ≤ p.ρ - p.β * p.d
    linarith [h1.1, h3.2, hr_le]
  have hR_le : lp.R ≤ 2 := by
    have h1 := abs_lt.1 hρ_d
    have h2 : |p.β * p.d| ≤ r * r := by
      rw [abs_mul]; exact mul_le_mul hβ_d.le hd_d.le (abs_nonneg _) (by positivity)
    have hrr : r * r ≤ 1 / 1024 := by nlinarith [hr_le, hr_pos]
    have h3 := abs_le.1 h2
    change p.ρ - p.β * p.d ≤ 2
    linarith [h1.2, h3.1, hr_le]
  have hbs_abs : |lp.b_s| ≤ |b₀| + 1 := by
    have hs_abs : |lp.s| = 1 := by rcases lp.hs with h | h <;> simp [h]
    have hb_eq : lp.b_s = lp.s * p.b := rfl
    rw [hb_eq, abs_mul, hs_abs, one_mul]
    have := abs_lt.1 hb_d
    rw [abs_le]; constructor <;> linarith [le_abs_self b₀, neg_le_abs b₀, hr_le]
  have hcs_abs : |lp.c_s| ≤ |c₀| + 1 := by
    have hcs_eq : lp.c_s = p.c := by rw [LienardParams.c_s, hσ_eq, div_one]; rfl
    rw [hcs_eq]
    have := abs_lt.1 hc_d
    rw [abs_le]; constructor <;> linarith [le_abs_self c₀, neg_le_abs c₀, hr_le]
  have hz_bd : z ^ lp.k ≤ 1 / (64 * (|b₀| + |c₀| + 1)) := hq_le_z.trans (hz_le.trans hz₀_le)
  obtain ⟨hkb_bd, hkc_bd, hhi_kb, hhi_kc⟩ := fin_kb_kc_bd (abs_nonneg b₀) (abs_nonneg c₀)
    hk_bounds.1 hk_bounds.2 hq_pos hq_le_1 hz_bd hbs_abs hcs_abs
  have hAD_bd : |(lp.k - 1) * lp.A * lp.D / z ^ lp.k| ≤ 1 / 8 := by
    have hA_eq : |lp.α| < 1 / 32 := hα_d.trans_le hr_le
    have hk2 : |lp.k - 1| ≤ 2 := by rw [abs_of_pos (by linarith [hk_bounds.1])]; linarith [hk_bounds.2]
    have hrew : (lp.k - 1) * lp.A * lp.D / z ^ lp.k = (lp.k - 1) * ((lp.A * lp.D) / z ^ lp.k) := by ring
    rw [hrew, abs_mul, abs_div, abs_of_pos hq_pos]
    have h2 : |lp.A * lp.D| / z ^ lp.k ≤ 2 * |lp.α| := by simpa [hσ_eq] using hAD_q
    calc |lp.k - 1| * (|lp.A * lp.D| / z ^ lp.k) ≤ 2 * (2 * (1 / 32)) :=
          mul_le_mul hk2 (h2.trans (by linarith [hA_eq])) (by positivity) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hD2_nn : 0 ≤ (2 * lp.k - 1) * lp.D ^ 2 / (z ^ lp.k) ^ 2 := by
    have : 0 < 2 * lp.k - 1 := by linarith [hk_bounds.1]
    positivity
  have hD2_le : (2 * lp.k - 1) * lp.D ^ 2 / (z ^ lp.k) ^ 2 ≤ 16 := by
    have hk4 : 2 * lp.k - 1 ≤ 4 := by linarith [hk_bounds.2]
    have h1 : lp.D ^ 2 / (z ^ lp.k) ^ 2 ≤ 4 := by simpa [hσ_eq] using hD2_q
    have : (2 * lp.k - 1) * lp.D ^ 2 / (z ^ lp.k) ^ 2 = (2 * lp.k - 1) * (lp.D ^ 2 / (z ^ lp.k) ^ 2) := by ring
    rw [this]; exact (mul_le_mul hk4 h1 (by positivity) (by norm_num)).trans_eq (by norm_num)
  have hder_eq := (hasDerivAt_F_pos lp hz_pos).deriv
  rw [hder_eq, hσ_eq]
  have h1 := abs_le.1 hkb_bd
  have h2 := abs_le.1 hkc_bd
  have h3 := abs_le.1 hAD_bd
  exact fin_deriv_sum_combine (abs_nonneg b₀) (abs_nonneg c₀) hq_pos hq_le_1 hR_ge hR_le
    h1.1 h2.1 h3.1 h3.2 hD2_nn hD2_le hhi_kb hhi_kc

private lemma eq_F_deriv_bounds_dist {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hdist : s = -1 ∧ c₀ = 0) :
    let z₀ := wellZ0 b₀ c₀ s
    ∃ r > (0 : ℝ), ∃ c_F C_F : ℝ, 0 < c_F ∧ 0 < C_F ∧
      ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
        ¬ isUnavailableSide b₀ c₀ s p.c →
        ∀ (hk : 0 < p.k) (wr : WellRootData (wellLienard c₀ s hs p hk)) (z : ℝ),
          let lp := wellLienard c₀ s hs p hk
          (if lp.d = 0 then 0 else wr.L ^ (1 / lp.k)) ≤ z → 0 < z → z ≤ z₀ →
          c_F * (lp.σ + z ^ lp.k) ≤ deriv lp.F z ∧ deriv lp.F z ≤ C_F * (lp.σ + z ^ lp.k) := by
  let z₀ := wellZ0 b₀ c₀ s
  have hz₀_le64 : z₀ ≤ 1 / 64 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨1 / 32, by norm_num, 3 / 4, 20, by norm_num, by norm_num, ?_⟩
  intro p hp havail hk wr z; dsimp only; intro hz_a hz_pos hz_le
  let lp := wellLienard c₀ s hs p hk
  have hc_neg : p.c < 0 := lt_of_not_ge fun hge => havail ⟨hdist.1, Or.inr ⟨hdist.2, hge⟩⟩
  have hdist' : s = -1 ∧ c₀ = 0 ∧ p.c < 0 := ⟨hdist.1, hdist.2, hc_neg⟩
  have hσ_eq : lp.σ = -p.c := wellLienard_sigma_dist hdist'
  have hσ_pos : 0 < lp.σ := lp.hσ_pos
  have hcomp := normalParams_norm_components_le (p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩)
  have hnorm : ‖p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩‖ < 1 / 32 := by simpa [dist_eq_norm] using hp
  have hk_d : |p.k - 2| < 1 / 32 := (hcomp.1).trans_lt hnorm
  have hρ_d : |p.ρ - 1| < 1 / 32 := (hcomp.2.1).trans_lt hnorm
  have hb_d : |p.b - (-2)| < 1 / 32 := by simpa [hc0_eq hdist.2] using (hcomp.2.2.1).trans_lt hnorm
  have hd_d : |p.d| < 1 / 32 := by simpa using (hcomp.2.2.2.2.1).trans_lt hnorm
  have hα_d : |p.α| < 1 / 32 := by simpa using (hcomp.2.2.2.2.2.1).trans_lt hnorm
  have hβ_d : |p.β| < 1 / 32 := by simpa using (hcomp.2.2.2.2.2.2).trans_lt hnorm
  have hk_bounds : 7 / 4 ≤ lp.k ∧ lp.k ≤ 9 / 4 := by
    have : lp.k = p.k := rfl
    have h1 := abs_lt.1 hk_d
    constructor <;> linarith
  have hq_pos : 0 < z ^ lp.k := Real.rpow_pos_of_pos hz_pos _
  have hz_le_1 : z ≤ 1 := hz_le.trans ((wellZ0_le_quarter b₀ c₀ s).trans (by norm_num))
  have hq_le_z : z ^ lp.k ≤ z :=
    Real.rpow_le_self_of_le_one hz_pos.le hz_le_1 (by linarith [hk_bounds.1])
  have hq_le64 : z ^ lp.k ≤ 1 / 64 := hq_le_z.trans (hz_le.trans hz₀_le64)
  have hq_ge_L : wr.L ≤ z ^ lp.k := by
    by_cases hd0 : lp.d = 0
    · rw [(wr.hL_eq0_iff.1 hd0)]; exact hq_pos.le
    · have hz_a' : (if lp.d = 0 then 0 else wr.L ^ (1 / lp.k)) ≤ z := hz_a
      have ha_le_z : wr.L ^ (1 / lp.k) ≤ z := by simpa [hd0] using hz_a'
      have ha_pos : 0 < wr.L ^ (1 / lp.k) :=
        Real.rpow_pos_of_pos (lt_of_le_of_ne wr.hL_nonneg (Ne.symm (mt wr.hL_eq0_iff.2 hd0))) _
      have h1 := Real.rpow_le_rpow ha_pos.le ha_le_z (by linarith [hk_bounds.1] : 0 ≤ lp.k)
      have hpow : (wr.L ^ (1 / lp.k)) ^ lp.k = wr.L := by
        rw [← Real.rpow_mul (lt_of_le_of_ne wr.hL_nonneg (Ne.symm (mt wr.hL_eq0_iff.2 hd0))).le,
          one_div_mul_cancel lp.hk_pos.ne', Real.rpow_one]
      linarith
  have hsm := lp.smallAC_bounds (fun hd => (wr.hL_lo hd).le) hq_ge_L hq_pos
  obtain ⟨hAD_q, hD2_q⟩ := smallAC_AD_D2 lp hq_pos hsm.1
  have hR_ge : 7 / 8 ≤ lp.R := by
    have h1 := abs_lt.1 hρ_d
    have h2 : |p.β * p.d| ≤ (1 / 32) * (1 / 32) := by
      rw [abs_mul]; exact mul_le_mul hβ_d.le hd_d.le (abs_nonneg _) (by positivity)
    have h3 := abs_le.1 h2
    change 7 / 8 ≤ p.ρ - p.β * p.d; linarith [h1.1, h3.2]
  have hR_le : lp.R ≤ 2 := by
    have h1 := abs_lt.1 hρ_d
    have h2 : |p.β * p.d| ≤ (1 / 32) * (1 / 32) := by
      rw [abs_mul]; exact mul_le_mul hβ_d.le hd_d.le (abs_nonneg _) (by positivity)
    have h3 := abs_le.1 h2
    change p.ρ - p.β * p.d ≤ 2; linarith [h1.2, h3.1]
  have hs_m1 : lp.s = -1 := hdist.1
  have hbs_ge : 3 / 2 ≤ lp.b_s := by
    have hbs_eq : lp.b_s = -p.b := by
      dsimp [LienardParams.b_s]; rw [hs_m1]; change (-1 : ℝ) * p.b = -p.b; ring
    rw [hbs_eq]; linarith [(abs_lt.1 hb_d).2]
  have hbs_le : lp.b_s ≤ 5 / 2 := by
    have hbs_eq : lp.b_s = -p.b := by
      dsimp [LienardParams.b_s]; rw [hs_m1]; change (-1 : ℝ) * p.b = -p.b; ring
    rw [hbs_eq]; linarith [(abs_lt.1 hb_d).1]
  have hcs_eq : lp.c_s = -1 := by
    have hcs_def : lp.c_s = p.c / -p.c := by dsimp [LienardParams.c_s]; rw [hσ_eq]; rfl
    rw [hcs_def]; field_simp [hc_neg.ne]
  have hAD_bd : |(lp.k - 1) * lp.A * lp.D / z ^ lp.k| ≤ lp.σ / 8 := by
    have hk2 : |lp.k - 1| ≤ 2 := by rw [abs_of_pos (by linarith [hk_bounds.1])]; linarith [hk_bounds.2]
    have hrew : (lp.k - 1) * lp.A * lp.D / z ^ lp.k = (lp.k - 1) * ((lp.A * lp.D) / z ^ lp.k) := by ring
    rw [hrew, abs_mul, abs_div, abs_of_pos hq_pos]
    have hα_lp : |lp.α| < 1 / 32 := hα_d
    calc |lp.k - 1| * (|lp.A * lp.D| / z ^ lp.k) ≤ 2 * (2 * lp.σ * |lp.α|) :=
          mul_le_mul hk2 hAD_q (by positivity) (by norm_num)
      _ ≤ 2 * (2 * lp.σ * (1 / 32)) := by
          gcongr
      _ = lp.σ / 8 := by ring
  have hD2_nn : 0 ≤ (2 * lp.k - 1) * lp.D ^ 2 / (z ^ lp.k) ^ 2 := by
    have : 0 < 2 * lp.k - 1 := by linarith [hk_bounds.1]
    positivity
  have hD2_le : (2 * lp.k - 1) * lp.D ^ 2 / (z ^ lp.k) ^ 2 ≤ 16 * lp.σ := by
    have hk4 : 2 * lp.k - 1 ≤ 4 := by linarith [hk_bounds.2]
    have : (2 * lp.k - 1) * lp.D ^ 2 / (z ^ lp.k) ^ 2 = (2 * lp.k - 1) * (lp.D ^ 2 / (z ^ lp.k) ^ 2) := by ring
    rw [this]
    calc (2 * lp.k - 1) * (lp.D ^ 2 / (z ^ lp.k) ^ 2) ≤ 4 * (4 * lp.σ) :=
          mul_le_mul hk4 hD2_q (by positivity) (by norm_num)
      _ = 16 * lp.σ := by ring
  have hder_eq := (hasDerivAt_F_pos lp hz_pos).deriv
  rw [hder_eq]
  have hkb_lo : 4 * z ^ lp.k ≤ (lp.k + 1) * lp.b_s * z ^ lp.k := by
    have h4 : 4 ≤ (lp.k + 1) * lp.b_s :=
      calc (4 : ℝ) = (11 / 4) * (16 / 11) := by norm_num
        _ ≤ (lp.k + 1) * lp.b_s := mul_le_mul (by linarith [hk_bounds.1]) (by linarith [hbs_ge])
            (by norm_num) (by linarith [hk_bounds.1])
    exact mul_le_mul_of_nonneg_right h4 hq_pos.le
  have hkb_hi : (lp.k + 1) * lp.b_s * z ^ lp.k ≤ 9 * z ^ lp.k := by
    have h9 : (lp.k + 1) * lp.b_s ≤ 9 :=
      calc (lp.k + 1) * lp.b_s ≤ (13 / 4) * (5 / 2) :=
            mul_le_mul (by linarith [hk_bounds.2]) hbs_le (by linarith [hbs_ge]) (by norm_num)
        _ ≤ 9 := by norm_num
    exact mul_le_mul_of_nonneg_right h9 hq_pos.le
  have hkc_lo : -z ^ lp.k ≤ (2 * lp.k + 1) * lp.c_s * (z ^ lp.k) ^ 2 := by
    rw [hcs_eq]
    have h1 : 2 * lp.k + 1 ≤ 6 := by linarith [hk_bounds.2]
    have h2 : (z ^ lp.k) ^ 2 ≤ (1 / 64) * z ^ lp.k := by
      calc (z ^ lp.k) ^ 2 = z ^ lp.k * z ^ lp.k := sq _
        _ ≤ z ^ lp.k * (1 / 64) := mul_le_mul_of_nonneg_left hq_le64 hq_pos.le
        _ = (1 / 64) * z ^ lp.k := mul_comm _ _
    have h3 : (2 * lp.k + 1) * (z ^ lp.k) ^ 2 ≤ 6 * ((1 / 64) * z ^ lp.k) :=
      mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
    linarith [hq_pos]
  have hkc_hi : (2 * lp.k + 1) * lp.c_s * (z ^ lp.k) ^ 2 ≤ 0 := by
    rw [hcs_eq]
    have h0 : 0 ≤ (2 * lp.k + 1) * (z ^ lp.k) ^ 2 :=
      mul_nonneg (by linarith [hk_bounds.1]) (sq_nonneg _)
    linarith
  have hσR_lo : 7 / 8 * lp.σ ≤ lp.σ * lp.R :=
    (mul_le_mul_of_nonneg_left hR_ge hσ_pos.le).trans_eq' (mul_comm _ _)
  have hσR_hi : lp.σ * lp.R ≤ 2 * lp.σ :=
    (mul_le_mul_of_nonneg_left hR_le hσ_pos.le).trans_eq (mul_comm _ _)
  have h3 := abs_le.1 hAD_bd
  set t1 := lp.σ * lp.R
  set t2 := (lp.k + 1) * lp.b_s * z ^ lp.k
  set t3 := (2 * lp.k + 1) * lp.c_s * (z ^ lp.k) ^ 2
  set t4 := (lp.k - 1) * lp.A * lp.D / z ^ lp.k
  set t5 := (2 * lp.k - 1) * lp.D ^ 2 / (z ^ lp.k) ^ 2
  set σs := lp.σ
  set qs := z ^ lp.k
  constructor <;> linarith [hσR_lo, hσR_hi, hkb_lo, hkb_hi, hkc_lo, hkc_hi, h3.1, h3.2, hD2_nn, hD2_le, hq_pos, hσ_pos]

/-- Combined uniform `eq:F` bounds (`F'`, `F`, `G`, `G'`, and energy `E`) on `[a, z₀]`. -/
theorem eq_F_bounds {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀)) :
    let z₀ := wellZ0 b₀ c₀ s
    ∃ r > (0 : ℝ), ∃ c_F C_F : ℝ, 0 < c_F ∧ 0 < C_F ∧
      ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
        ¬ isUnavailableSide b₀ c₀ s p.c →
        ∀ (hk : 0 < p.k) (wr : WellRootData (wellLienard c₀ s hs p hk)),
          let lp := wellLienard c₀ s hs p hk
          let a := if lp.d = 0 then 0 else wr.L ^ (1 / lp.k)
          let e := 12 * (|p.α| + |2 - p.k| + |lp.B|)
          7 / 4 ≤ lp.k ∧ lp.k ≤ 9 / 4 ∧ 0 ≤ a ∧ a < z₀ / 4 ∧ a < wr.p_ν ^ (1 / lp.k) ∧
          (∀ z ∈ Set.Ioc a z₀,
            c_F * (lp.σ + z ^ lp.k) ≤ deriv lp.F z ∧ deriv lp.F z ≤ C_F * (lp.σ + z ^ lp.k) ∧
            (c_F / 16) * (z - a) * (lp.σ + z ^ lp.k) ≤ lp.F z ∧ lp.F z ≤ C_F * (z - a) * (lp.σ + z ^ lp.k) ∧
            |lp.G z| + z * |deriv lp.G z| ≤ e * omega lp z) ∧
          (∀ m z, a ≤ m → m ≤ z → z ≤ z₀ →
            (c_F / 512) * (z - m) * (z - a) * (lp.σ + z ^ lp.k) ≤ innerE lp z m ∧
            innerE lp z m ≤ C_F * (z - m) * (z - a) * (lp.σ + z ^ lp.k)) := by
  let z₀ := wellZ0 b₀ c₀ s
  have hz₀_pos : 0 < z₀ := wellZ0_pos hval hs hnot_pos
  obtain ⟨r_der, hr_der, c_F, C_F, hcF_pos, hCF_pos, hder_all⟩ :
      ∃ r > (0 : ℝ), ∃ c_F C_F : ℝ, 0 < c_F ∧ 0 < C_F ∧
        ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
          ¬ isUnavailableSide b₀ c₀ s p.c →
          ∀ (hk : 0 < p.k) (wr : WellRootData (wellLienard c₀ s hs p hk)) (z : ℝ),
            let lp := wellLienard c₀ s hs p hk
            (if lp.d = 0 then 0 else wr.L ^ (1 / lp.k)) ≤ z → 0 < z → z ≤ z₀ →
            c_F * (lp.σ + z ^ lp.k) ≤ deriv lp.F z ∧ deriv lp.F z ≤ C_F * (lp.σ + z ^ lp.k) := by
    by_cases hdist : s = -1 ∧ c₀ = 0
    · exact eq_F_deriv_bounds_dist hval hc0_eq hs hdist
    · exact eq_F_deriv_bounds_fin hval hs hnot_pos hdist
  let r := min r_der (min (z₀ ^ 3 / 256) (1 / 16))
  have hr_pos : 0 < r := by positivity
  refine ⟨r, hr_pos, c_F, C_F, hcF_pos, hCF_pos, ?_⟩
  intro p hp havail hk wr; dsimp only
  let lp := wellLienard c₀ s hs p hk
  let a := if lp.d = 0 then 0 else wr.L ^ (1 / lp.k)
  let e := 12 * (|p.α| + |2 - p.k| + |lp.B|)
  have hcomp := normalParams_norm_components_le (p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩)
  have hdist : ‖p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩‖ < r := by simpa [dist_eq_norm] using hp
  have hk_d : |p.k - 2| < r := (hcomp.1).trans_lt hdist
  have hc_d : |p.c - c₀| < r := (hcomp.2.2.2.1).trans_lt hdist
  have hd_d : |p.d| < r := by simpa using (hcomp.2.2.2.2.1).trans_lt hdist
  have hk_bounds : 7 / 4 ≤ lp.k ∧ lp.k ≤ 9 / 4 := by
    have : lp.k = p.k := rfl
    have h1 := abs_lt.1 hk_d
    have hr16 : r ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
    constructor <;> linarith
  have ha_nn : 0 ≤ a := by
    dsimp [a]; split_ifs with hd0
    · exact le_rfl
    · exact Real.rpow_nonneg wr.hL_nonneg _
  have ha_lt : a < z₀ / 4 := by
    dsimp [a]; split_ifs with hd0
    · positivity
    · have hL_hi := wr.hL_hi hd0
      have hr_z0 : r ≤ z₀ ^ 3 / 256 := (min_le_right _ _).trans (min_le_left _ _)
      have hd_r : |lp.d| < r := hd_d
      have hσ_le : lp.σ ≤ 1 := by
        by_cases hdt : s = -1 ∧ c₀ = 0 ∧ p.c < 0
        · rw [wellLienard_sigma_dist hdt]
          have hr16 : r ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
          have hc0' : c₀ = 0 := hdt.2.1
          rw [hc0', sub_zero] at hc_d
          linarith [(abs_lt.1 hc_d).1]
        · rw [wellLienard_sigma_fin hdt]
      have h1 : wr.L < z₀ ^ 3 / 128 := by nlinarith [hL_hi, hd_r, hr_z0, lp.hσ_pos, hσ_le]
      have hz_lt1 : z₀ / 4 < 1 := by linarith [wellZ0_le_quarter b₀ c₀ s]
      have hpow_ge : (z₀ / 4) ^ (9 / 4 : ℝ) ≤ (z₀ / 4) ^ lp.k :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) hz_lt1.le hk_bounds.2
      have hpow2 : (z₀ / 4) ^ (3 : ℝ) ≤ (z₀ / 4) ^ (9 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) hz_lt1.le (by norm_num)
      have hpow3 : (z₀ / 4) ^ (3 : ℝ) = (z₀ / 4) ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hL_lt : wr.L < (z₀ / 4) ^ lp.k := by
        have h2 : z₀ ^ 3 / 128 < (z₀ / 4) ^ 3 := by
          have : 0 < z₀ ^ 3 := pow_pos hz₀_pos 3
          linarith
        linarith [h1, h2, hpow_ge, hpow2, hpow3]
      have ha_pow := Real.rpow_lt_rpow wr.hL_nonneg hL_lt (div_pos one_pos lp.hk_pos)
      rwa [← Real.rpow_mul (by positivity : 0 ≤ z₀ / 4),
        mul_one_div_cancel lp.hk_pos.ne', Real.rpow_one] at ha_pow
  have ha_lt_e : a < wr.p_ν ^ (1 / lp.k) := by
    have hp_pos : 0 < wr.p_ν := wr.hL_nonneg.trans_lt wr.hp_gt
    dsimp [a]; split_ifs with hd0
    · exact Real.rpow_pos_of_pos hp_pos _
    · exact Real.rpow_lt_rpow wr.hL_nonneg wr.hp_gt (div_pos one_pos lp.hk_pos)
  have hp_rder : dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r_der := hp.trans_le (min_le_left _ _)
  have hder_on : ∀ z ∈ Set.Ioc a z₀,
      c_F * (lp.σ + z ^ lp.k) ≤ deriv lp.F z ∧ deriv lp.F z ≤ C_F * (lp.σ + z ^ lp.k) :=
    fun z hz => hder_all p hp_rder havail hk wr z hz.1.le (ha_nn.trans_lt hz.1) hz.2
  have hF_a : lp.F a = 0 := by
    dsimp [a]; split_ifs with hd0
    · have hD0 : lp.D = 0 := by dsimp [LienardParams.D]; rw [hd0, mul_zero]
      simp [LienardParams.F, LienardParams.U, hD0]
    · have ha_pos : 0 < wr.L ^ (1 / lp.k) :=
        Real.rpow_pos_of_pos (lt_of_le_of_ne wr.hL_nonneg (Ne.symm (mt wr.hL_eq0_iff.2 hd0))) _
      have hapow : (wr.L ^ (1 / lp.k)) ^ lp.k = wr.L := by
        rw [← Real.rpow_mul wr.hL_nonneg, one_div_mul_cancel lp.hk_pos.ne', Real.rpow_one]
      dsimp [LienardParams.F]; rw [hapow, wr.hUL hd0, mul_zero]
  have hF_cont : ContinuousOn lp.F (Set.Icc a z₀) := by
    by_cases hd0 : lp.d = 0
    · have hD0 : lp.D = 0 := by dsimp [LienardParams.D]; rw [hd0, mul_zero]
      have heqF : ∀ z ∈ Set.Icc a z₀,
          lp.F z = z * (lp.σ * lp.R + lp.b_s * z ^ lp.k + lp.c_s * (z ^ lp.k) ^ 2) := fun z _ => by
        simp [LienardParams.F, LienardParams.U, hD0]
      refine ContinuousOn.congr ?_ heqF
      have hpow : ContinuousOn (fun z : ℝ => z ^ lp.k) (Set.Icc a z₀) :=
        continuousOn_id.rpow_const fun z hz => Or.inr (by linarith [hk_bounds.1])
      exact continuousOn_id.mul (((continuousOn_const.add (continuousOn_const.mul hpow)).add
        (continuousOn_const.mul (hpow.pow 2))))
    · have ha_pos : 0 < a := by
        dsimp [a]; simp only [hd0, ↓reduceIte]
        exact Real.rpow_pos_of_pos (lt_of_le_of_ne wr.hL_nonneg (Ne.symm (mt wr.hL_eq0_iff.2 hd0))) _
      exact lp.contDiffOn_F_G.1.continuousOn.mono fun z hz => ha_pos.trans_le hz.1
  have hF_hasDeriv : ∀ t ∈ Set.Ioo a z₀, HasDerivAt lp.F (deriv lp.F t) t := fun t ht =>
    ((lp.contDiffOn_F_G.1.differentiableOn (by simp) t (ha_nn.trans_lt ht.1)).differentiableAt
      ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds (ha_nn.trans_lt ht.1))).hasDerivAt
  have hF_bd : ∀ z ∈ Set.Ioc a z₀,
      (c_F / 16) * (z - a) * (lp.σ + z ^ lp.k) ≤ lp.F z ∧ lp.F z ≤ C_F * (z - a) * (lp.σ + z ^ lp.k) := by
    intro z hz
    have hmid_lt : (a + z) / 2 < z := by linarith [hz.1]
    have ha_lt_mid : a < (a + z) / 2 := by linarith [hz.1]
    obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope lp.F (deriv lp.F) ha_lt_mid
      (hF_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith [hz.2])))
      (fun t ht => hF_hasDeriv t ⟨ht.1, ht.2.trans (hmid_lt.trans_le hz.2)⟩)
    obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope lp.F (deriv lp.F) hmid_lt
      (hF_cont.mono (Set.Icc_subset_Icc ha_lt_mid.le hz.2))
      (fun t ht => hF_hasDeriv t ⟨ha_lt_mid.trans ht.1, ht.2.trans_le hz.2⟩)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope lp.F (deriv lp.F) hz.1
      (hF_cont.mono (Set.Icc_subset_Icc le_rfl hz.2))
      (fun t ht => hF_hasDeriv t ⟨ht.1, ht.2.trans_le hz.2⟩)
    have hc1_der := hder_on c₁ ⟨hc₁_mem.1, hc₁_mem.2.le.trans (by linarith [hz.2])⟩
    have hF_mid_nn : 0 ≤ lp.F ((a + z) / 2) := by
      have hsub : (a + z) / 2 - a > 0 := by linarith [hz.1]
      rw [eq_div_iff hsub.ne'] at hc₁_eq
      rw [hF_a, sub_zero] at hc₁_eq
      have hder_nn : 0 ≤ deriv lp.F c₁ :=
        (mul_nonneg hcF_pos.le (add_nonneg lp.hσ_pos.le (Real.rpow_nonneg (ha_nn.trans hc₁_mem.1.le) _))).trans hc1_der.1
      nlinarith
    have hc2_der := hder_on c₂ ⟨ha_lt_mid.trans hc₂_mem.1, hc₂_mem.2.le.trans hz.2⟩
    have hc2_ge_z2 : z / 2 ≤ c₂ := by linarith [ha_nn, hc₂_mem.1]
    have hpow_z2 : (1 / 8 : ℝ) * z ^ lp.k ≤ c₂ ^ lp.k := by
      have hz_pos : 0 < z := ha_nn.trans_lt hz.1
      have h1 := Real.rpow_le_rpow (by positivity : 0 ≤ z / 2) hc2_ge_z2 hk.le
      have h2 : (z / 2) ^ lp.k = (1 / 2 : ℝ) ^ lp.k * z ^ lp.k := by
        rw [div_eq_mul_inv, mul_comm, one_div, Real.mul_rpow (by positivity) hz_pos.le]
      have h3 : (1 / 2 : ℝ) ^ (9 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ lp.k :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk_bounds.2
      have h4 : (1 / 8 : ℝ) ≤ (1 / 2 : ℝ) ^ (9 / 4 : ℝ) := by
        have h3p : (1 / 2 : ℝ) ^ (3 : ℝ) ≤ (1 / 2 : ℝ) ^ (9 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h3p
        linarith
      calc (1 / 8 : ℝ) * z ^ lp.k ≤ (1 / 2 : ℝ) ^ lp.k * z ^ lp.k :=
            mul_le_mul_of_nonneg_right (h4.trans h3) (Real.rpow_nonneg hz_pos.le _)
        _ = (z / 2) ^ lp.k := h2.symm
        _ ≤ c₂ ^ lp.k := h1
    have hlo : (c_F / 16) * (z - a) * (lp.σ + z ^ lp.k) ≤ lp.F z := by
      have hsub : z - (a + z) / 2 > 0 := by linarith [hz.1]
      rw [eq_div_iff hsub.ne'] at hc₂_eq
      have hder_c2 : (c_F / 8) * (lp.σ + z ^ lp.k) ≤ deriv lp.F c₂ := by
        have h1 : (1 / 8 : ℝ) * (lp.σ + z ^ lp.k) ≤ lp.σ + c₂ ^ lp.k := by
          linarith [lp.hσ_pos, hpow_z2]
        exact ((mul_le_mul_of_nonneg_left h1 hcF_pos.le).trans_eq' (by ring)).trans hc2_der.1
      have hlen : z - (a + z) / 2 = (z - a) / 2 := by ring
      rw [hlen] at hc₂_eq
      have hprod : ((c_F / 8) * (lp.σ + z ^ lp.k)) * ((z - a) / 2) ≤ lp.F z - lp.F ((a + z) / 2) := by
        rw [← hc₂_eq]
        exact mul_le_mul_of_nonneg_right hder_c2 (by linarith [hz.1])
      linarith [hF_mid_nn, hprod]
    have hhi : lp.F z ≤ C_F * (z - a) * (lp.σ + z ^ lp.k) := by
      have hsub : z - a > 0 := sub_pos.2 hz.1
      rw [eq_div_iff hsub.ne', hF_a, sub_zero] at hc_eq
      have hc_der := hder_on c ⟨hc_mem.1, hc_mem.2.le.trans hz.2⟩
      have hpow_le : c ^ lp.k ≤ z ^ lp.k :=
        Real.rpow_le_rpow (ha_nn.trans hc_mem.1.le) hc_mem.2.le hk.le
      have hc_bd : deriv lp.F c ≤ C_F * (lp.σ + z ^ lp.k) :=
        hc_der.2.trans (mul_le_mul_of_nonneg_left (by linarith) hCF_pos.le)
      rw [← hc_eq]
      calc deriv lp.F c * (z - a) ≤ (C_F * (lp.σ + z ^ lp.k)) * (z - a) :=
            mul_le_mul_of_nonneg_right hc_bd hsub.le
        _ = C_F * (z - a) * (lp.σ + z ^ lp.k) := by ring
    exact ⟨hlo, hhi⟩
  have hG_bd : ∀ z ∈ Set.Ioc a z₀, |lp.G z| + z * |deriv lp.G z| ≤ e * omega lp z := by
    intro z hz
    have hz_pos : 0 < z := ha_nn.trans_lt hz.1
    have hq_pos : 0 < z ^ lp.k := Real.rpow_pos_of_pos hz_pos _
    have hz_le1 : z ≤ 1 := hz.2.trans ((wellZ0_le_quarter b₀ c₀ s).trans (by norm_num))
    have hq_le1 : z ^ lp.k ≤ 1 := Real.rpow_le_one hz_pos.le hz_le1 hk.le
    have hq_ge_L : wr.L ≤ z ^ lp.k := by
      by_cases hd0 : lp.d = 0
      · rw [(wr.hL_eq0_iff.1 hd0)]; exact hq_pos.le
      · have hapow : a ^ lp.k = wr.L := by
          dsimp [a]; simp only [hd0, ↓reduceIte]
          rw [← Real.rpow_mul wr.hL_nonneg, one_div_mul_cancel lp.hk_pos.ne', Real.rpow_one]
        rw [← hapow]
        exact Real.rpow_le_rpow ha_nn hz.1.le hk.le
    have hsm := lp.smallAC_bounds (fun hd => (wr.hL_lo hd).le) hq_ge_L hq_pos
    have hδ_le_ω : lp.δ ≤ omega lp z := by
      dsimp [omega]
      rw [show lp.δ = Real.sqrt lp.σ from (Real.sqrt_sq lp.hδ_pos.le).symm]
      exact Real.sqrt_le_sqrt (by linarith [hq_pos])
    have hB_abs : |lp.B| * z ^ lp.k ≤ |lp.B| * omega lp z := by
      have hsq : Real.sqrt (z ^ lp.k) * Real.sqrt (z ^ lp.k) = z ^ lp.k :=
        Real.mul_self_sqrt hq_pos.le
      have h1 : Real.sqrt (z ^ lp.k) ≤ 1 := Real.sqrt_le_one.2 hq_le1
      have h2 : Real.sqrt (z ^ lp.k) ≤ omega lp z :=
        Real.sqrt_le_sqrt (by linarith [lp.hσ_pos])
      have hq_le_ω : z ^ lp.k ≤ omega lp z := by
        calc z ^ lp.k = Real.sqrt (z ^ lp.k) * Real.sqrt (z ^ lp.k) := hsq.symm
          _ ≤ 1 * omega lp z := mul_le_mul h1 h2 (Real.sqrt_nonneg _) zero_le_one
          _ = omega lp z := one_mul _
      exact mul_le_mul_of_nonneg_left hq_le_ω (abs_nonneg _)
    have hAC_bd : |lp.A| + |lp.C| / z ^ lp.k ≤ (|p.α| + 2 * |2 - p.k|) * omega lp z := by
      calc |lp.A| + |lp.C| / z ^ lp.k ≤ lp.δ * (|p.α| + 2 * |2 - p.k|) := hsm.2.2.1
        _ ≤ omega lp z * (|p.α| + 2 * |2 - p.k|) :=
            mul_le_mul_of_nonneg_right hδ_le_ω (by positivity)
        _ = (|p.α| + 2 * |2 - p.k|) * omega lp z := by ring
    have hG_abs : |lp.G z| ≤ (2 * (|p.α| + |2 - p.k| + |lp.B|)) * omega lp z := by
      have h1 : |lp.G z| ≤ |lp.A| + |lp.B| * z ^ lp.k + |lp.C| / z ^ lp.k := by
        dsimp [LienardParams.G]
        calc |lp.A + lp.B * z ^ lp.k + lp.C / z ^ lp.k|
            ≤ |lp.A + lp.B * z ^ lp.k| + |lp.C / z ^ lp.k| := abs_add_le _ _
          _ ≤ |lp.A| + |lp.B * z ^ lp.k| + |lp.C| / z ^ lp.k := by
              rw [abs_div, abs_of_pos hq_pos]; gcongr; exact abs_add_le _ _
          _ = |lp.A| + |lp.B| * z ^ lp.k + |lp.C| / z ^ lp.k := by
              rw [abs_mul, abs_of_pos hq_pos]
      have hω_nn : 0 ≤ omega lp z := Real.sqrt_nonneg _
      set ak : ℝ := |p.α| + |2 - p.k|
      set ωz : ℝ := omega lp z
      have hAC_bd2 : |lp.A| + |lp.C| / z ^ lp.k ≤ 2 * ak * ωz := by
        have hle : |p.α| + 2 * |2 - p.k| ≤ 2 * ak := by dsimp [ak]; linarith [abs_nonneg p.α]
        exact hAC_bd.trans (mul_le_mul_of_nonneg_right hle hω_nn |>.trans_eq (by ring))
      calc |lp.G z| ≤ |lp.B| * z ^ lp.k + (|lp.A| + |lp.C| / z ^ lp.k) := by linarith
        _ ≤ |lp.B| * ωz + 2 * ak * ωz := add_le_add hB_abs hAC_bd2
        _ ≤ 2 * (ak + |lp.B|) * ωz := by
            have hB2 : |lp.B| * ωz ≤ 2 * |lp.B| * ωz := by
              rw [show (2 : ℝ) * |lp.B| * ωz = 2 * (|lp.B| * ωz) by ring]
              exact le_mul_of_one_le_left (mul_nonneg (abs_nonneg lp.B) hω_nn) (by norm_num)
            have hadd := add_le_add hB2 (le_refl (2 * ak * ωz))
            calc |lp.B| * ωz + 2 * ak * ωz ≤ 2 * |lp.B| * ωz + 2 * ak * ωz := hadd
              _ = 2 * (ak + |lp.B|) * ωz := by ring
    have hzGd_abs : z * |deriv lp.G z| ≤ (6 * (|p.α| + |2 - p.k| + |lp.B|)) * omega lp z := by
      rw [(hasDerivAt_G_pos lp hz_pos).deriv, abs_mul, abs_div, abs_of_pos hz_pos,
        abs_of_pos lp.hk_pos, show z * (lp.k / z * |lp.B * z ^ lp.k - lp.C / z ^ lp.k|) =
          lp.k * |lp.B * z ^ lp.k - lp.C / z ^ lp.k| by field_simp [hz_pos.ne']]
      have hdiff : |lp.B * z ^ lp.k - lp.C / z ^ lp.k| ≤ |lp.B| * z ^ lp.k + |lp.C| / z ^ lp.k := by
        calc |lp.B * z ^ lp.k - lp.C / z ^ lp.k|
            ≤ |lp.B * z ^ lp.k| + |lp.C / z ^ lp.k| := abs_sub _ _
          _ = |lp.B| * z ^ lp.k + |lp.C| / z ^ lp.k := by
              rw [abs_mul, abs_div, abs_of_pos hq_pos]
      have h2 : lp.k * |lp.B * z ^ lp.k - lp.C / z ^ lp.k| ≤
          3 * (|lp.B| * z ^ lp.k + |lp.C| / z ^ lp.k) :=
        mul_le_mul (by linarith [hk_bounds.2]) hdiff (abs_nonneg _) (by norm_num)
      have hω_nn : 0 ≤ omega lp z := Real.sqrt_nonneg _
      have hC_bd : |lp.C| / z ^ lp.k ≤ 2 * (|p.α| + |2 - p.k|) * omega lp z := by
        have hle : |p.α| + 2 * |2 - p.k| ≤ 2 * (|p.α| + |2 - p.k|) := by linarith [abs_nonneg p.α]
        have hAC2 : |lp.A| + |lp.C| / z ^ lp.k ≤ 2 * (|p.α| + |2 - p.k|) * omega lp z :=
          hAC_bd.trans (mul_le_mul_of_nonneg_right hle hω_nn |>.trans_eq (by ring))
        exact (le_add_of_nonneg_left (abs_nonneg lp.A)).trans hAC2
      have hsum : |lp.B| * z ^ lp.k + |lp.C| / z ^ lp.k ≤
          2 * (|p.α| + |2 - p.k| + |lp.B|) * omega lp z := by
        have hB2 : |lp.B| * omega lp z ≤ 2 * |lp.B| * omega lp z := by
          rw [show (2 : ℝ) * |lp.B| * omega lp z = 2 * (|lp.B| * omega lp z) by ring]
          exact le_mul_of_one_le_left (mul_nonneg (abs_nonneg lp.B) hω_nn) (by norm_num)
        calc |lp.B| * z ^ lp.k + |lp.C| / z ^ lp.k
            ≤ |lp.B| * omega lp z + 2 * (|p.α| + |2 - p.k|) * omega lp z := add_le_add hB_abs hC_bd
          _ ≤ 2 * |lp.B| * omega lp z + 2 * (|p.α| + |2 - p.k|) * omega lp z := add_le_add hB2 le_rfl
          _ = 2 * (|p.α| + |2 - p.k| + |lp.B|) * omega lp z := by ring
      calc lp.k * |lp.B * z ^ lp.k - lp.C / z ^ lp.k|
          ≤ 3 * (|lp.B| * z ^ lp.k + |lp.C| / z ^ lp.k) := h2
        _ ≤ 3 * (2 * (|p.α| + |2 - p.k| + |lp.B|) * omega lp z) :=
            mul_le_mul_of_nonneg_left hsum (by norm_num)
        _ = (6 * (|p.α| + |2 - p.k| + |lp.B|)) * omega lp z := by ring
    have hω_nn : 0 ≤ omega lp z := Real.sqrt_nonneg _
    have hakb_nn : 0 ≤ |p.α| + |2 - p.k| + |lp.B| :=
      add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    calc |lp.G z| + z * |deriv lp.G z|
        ≤ 2 * (|p.α| + |2 - p.k| + |lp.B|) * omega lp z +
            6 * (|p.α| + |2 - p.k| + |lp.B|) * omega lp z := add_le_add hG_abs hzGd_abs
      _ = 8 * ((|p.α| + |2 - p.k| + |lp.B|) * omega lp z) := by ring
      _ ≤ 12 * ((|p.α| + |2 - p.k| + |lp.B|) * omega lp z) :=
          mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hakb_nn hω_nn)
      _ = e * omega lp z := by dsimp [e]; ring
  have hE_bd : ∀ m z, a ≤ m → m ≤ z → z ≤ z₀ →
      (c_F / 512) * (z - m) * (z - a) * (lp.σ + z ^ lp.k) ≤ innerE lp z m ∧
      innerE lp z m ≤ C_F * (z - m) * (z - a) * (lp.σ + z ^ lp.k) := by
    intro m z ham hmz hzz₀
    have hF_sub : ContinuousOn lp.F (Set.Icc m z) := hF_cont.mono (Set.Icc_subset_Icc ham hzz₀)
    have hiF : IntervalIntegrable lp.F volume m z := hF_sub.intervalIntegrable_of_Icc hmz
    have hσ_nn : 0 ≤ lp.σ := lp.hσ_pos.le
    have hhi : innerE lp z m ≤ C_F * (z - m) * (z - a) * (lp.σ + z ^ lp.k) := by
      have hpt : ∀ t ∈ Set.Icc m z, lp.F t ≤ C_F * (z - a) * (lp.σ + z ^ lp.k) := fun t ht => by
        rcases eq_or_lt_of_le (ham.trans ht.1) with hta | hta
        · rw [← hta, hF_a]
          exact mul_nonneg (mul_nonneg hCF_pos.le (sub_nonneg.2 (ham.trans hmz)))
            (add_nonneg hσ_nn (Real.rpow_nonneg (ha_nn.trans (ham.trans hmz)) _))
        · have ht_bd := (hF_bd t ⟨hta, ht.2.trans hzz₀⟩).2
          have ht_le_z : t - a ≤ z - a := sub_le_sub_right ht.2 a
          have hq_le : t ^ lp.k ≤ z ^ lp.k :=
            Real.rpow_le_rpow (ha_nn.trans (ham.trans ht.1)) ht.2 hk.le
          have h1 : C_F * (t - a) * (lp.σ + t ^ lp.k) ≤ C_F * (z - a) * (lp.σ + z ^ lp.k) := by
            have hωt_nn : 0 ≤ lp.σ + t ^ lp.k := add_nonneg hσ_nn (Real.rpow_nonneg (ha_nn.trans_lt hta).le _)
            have hza_nn : 0 ≤ z - a := sub_nonneg.2 (hta.le.trans ht.2)
            calc C_F * (t - a) * (lp.σ + t ^ lp.k)
                = C_F * ((t - a) * (lp.σ + t ^ lp.k)) := by ring
              _ ≤ C_F * ((z - a) * (lp.σ + z ^ lp.k)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul ht_le_z (add_le_add le_rfl hq_le) hωt_nn hza_nn) hCF_pos.le
              _ = C_F * (z - a) * (lp.σ + z ^ lp.k) := by ring
          exact ht_bd.trans h1
      calc innerE lp z m = ∫ t in m..z, lp.F t := rfl
        _ ≤ ∫ _ in m..z, C_F * (z - a) * (lp.σ + z ^ lp.k) :=
            intervalIntegral.integral_mono_on hmz hiF intervalIntegrable_const hpt
        _ = (z - m) * (C_F * (z - a) * (lp.σ + z ^ lp.k)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = C_F * (z - m) * (z - a) * (lp.σ + z ^ lp.k) := by ring
    have hlo : (c_F / 512) * (z - m) * (z - a) * (lp.σ + z ^ lp.k) ≤ innerE lp z m := by
      rcases eq_or_lt_of_le hmz with rfl | hmz_lt
      · simp [innerE]
      · let mid := (m + z) / 2
        have hm_mid : m ≤ mid := by dsimp [mid]; linarith
        have hmid_z : mid ≤ z := by dsimp [mid]; linarith
        have hi1 : IntervalIntegrable lp.F volume m mid :=
          (hF_sub.mono (Set.Icc_subset_Icc le_rfl hmid_z)).intervalIntegrable_of_Icc hm_mid
        have hi2 : IntervalIntegrable lp.F volume mid z :=
          (hF_sub.mono (Set.Icc_subset_Icc hm_mid le_rfl)).intervalIntegrable_of_Icc hmid_z
        have h1_nn : 0 ≤ ∫ t in m..mid, lp.F t := by
          refine intervalIntegral.integral_nonneg hm_mid fun t ht => ?_
          rcases eq_or_lt_of_le (ham.trans ht.1) with hta | hta
          · rw [← hta, hF_a]
          · have h_nonneg : 0 ≤ (c_F / 16) * (t - a) * (lp.σ + t ^ lp.k) :=
              mul_nonneg (mul_nonneg (div_nonneg hcF_pos.le (by norm_num)) (sub_nonneg.2 hta.le))
                (add_nonneg hσ_nn (Real.rpow_nonneg (ha_nn.trans_lt hta).le _))
            exact h_nonneg.trans (hF_bd t ⟨hta, ht.2.trans (hmid_z.trans hzz₀)⟩).1
        have h2_lo : (c_F / 512) * (z - m) * (z - a) * (lp.σ + z ^ lp.k) ≤ ∫ t in mid..z, lp.F t := by
          have hpt : ∀ t ∈ Set.Icc mid z,
              (c_F / 256) * (z - a) * (lp.σ + z ^ lp.k) ≤ lp.F t := fun t ht => by
            have hta : a < t := ham.trans_lt (by dsimp [mid] at ht; linarith [ht.1, hmz_lt])
            have ht_bd := (hF_bd t ⟨hta, ht.2.trans hzz₀⟩).1
            have ht_a : (z - a) / 2 ≤ t - a := by dsimp [mid] at ht; linarith [ht.1, ham]
            have ht_z2 : z / 2 ≤ t := by dsimp [mid] at ht; linarith [ht.1, ha_nn, ham]
            have hz_pos : 0 < z := (ha_nn.trans ham).trans_lt hmz_lt
            have hpow_z2 : (1 / 8 : ℝ) * z ^ lp.k ≤ t ^ lp.k := by
              have h1 := Real.rpow_le_rpow (by positivity : 0 ≤ z / 2) ht_z2 hk.le
              have h2 : (z / 2) ^ lp.k = (1 / 2 : ℝ) ^ lp.k * z ^ lp.k := by
                rw [div_eq_mul_inv, mul_comm, one_div, Real.mul_rpow (by positivity) hz_pos.le]
              have h3 : (1 / 2 : ℝ) ^ (9 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ lp.k :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk_bounds.2
              have h4 : (1 / 8 : ℝ) ≤ (1 / 2 : ℝ) ^ (9 / 4 : ℝ) := by
                have h3p : (1 / 2 : ℝ) ^ (3 : ℝ) ≤ (1 / 2 : ℝ) ^ (9 / 4 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
                rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h3p
                linarith
              calc (1 / 8 : ℝ) * z ^ lp.k ≤ (1 / 2 : ℝ) ^ lp.k * z ^ lp.k :=
                    mul_le_mul_of_nonneg_right (h4.trans h3) (Real.rpow_nonneg hz_pos.le _)
                _ = (z / 2) ^ lp.k := h2.symm
                _ ≤ t ^ lp.k := h1
            have hω_lo : (1 / 8 : ℝ) * (lp.σ + z ^ lp.k) ≤ lp.σ + t ^ lp.k := by
              linarith [lp.hσ_pos, hpow_z2]
            have hta_nn : 0 ≤ t - a := sub_nonneg.2 hta.le
            have hωz_nn : 0 ≤ (1 / 8 : ℝ) * (lp.σ + z ^ lp.k) :=
              mul_nonneg (by norm_num) (add_nonneg hσ_nn (Real.rpow_nonneg hz_pos.le _))
            have hcomb : (1 / 16 : ℝ) * (z - a) * (lp.σ + z ^ lp.k) ≤ (t - a) * (lp.σ + t ^ lp.k) := by
              calc (1 / 16 : ℝ) * (z - a) * (lp.σ + z ^ lp.k)
                  = ((z - a) / 2) * ((1 / 8 : ℝ) * (lp.σ + z ^ lp.k)) := by ring
                _ ≤ (t - a) * (lp.σ + t ^ lp.k) :=
                    mul_le_mul ht_a hω_lo hωz_nn hta_nn
            calc (c_F / 256) * (z - a) * (lp.σ + z ^ lp.k)
                = (c_F / 16) * ((1 / 16 : ℝ) * (z - a) * (lp.σ + z ^ lp.k)) := by ring
              _ ≤ (c_F / 16) * ((t - a) * (lp.σ + t ^ lp.k)) :=
                  mul_le_mul_of_nonneg_left hcomb (div_nonneg hcF_pos.le (by norm_num))
              _ = (c_F / 16) * (t - a) * (lp.σ + t ^ lp.k) := by ring
              _ ≤ lp.F t := ht_bd
          calc (c_F / 512) * (z - m) * (z - a) * (lp.σ + z ^ lp.k)
              = ((z - m) / 2) * ((c_F / 256) * (z - a) * (lp.σ + z ^ lp.k)) := by ring
            _ = (z - mid) * ((c_F / 256) * (z - a) * (lp.σ + z ^ lp.k)) := by
                dsimp [mid]; ring
            _ = ∫ _ in mid..z, (c_F / 256) * (z - a) * (lp.σ + z ^ lp.k) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
            _ ≤ ∫ t in mid..z, lp.F t :=
                intervalIntegral.integral_mono_on hmid_z intervalIntegrable_const hi2 hpt
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        rw [innerE, ← hsplit]
        exact le_add_of_nonneg_of_le h1_nn h2_lo
    exact ⟨hlo, hhi⟩
  refine ⟨hk_bounds.1, hk_bounds.2, ha_nn, ha_lt, ha_lt_e, fun z hz => ?_, hE_bd⟩
  exact ⟨(hder_on z hz).1, (hder_on z hz).2, (hF_bd z hz).1, (hF_bd z hz).2, hG_bd z hz⟩

end EqF

/-! ## Section 2B: Inner Branches (`eq:speed` and `eq:var`) -/

section InnerBranches

private lemma lienardRHS_eq_lp (lp : LienardParams) (σ_s : ℝ) (q : ℝ × ℝ) :
    lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), q) =
      (q.2, lp.F q.1 + σ_s * lp.G q.1 * q.2) := by
  have heq := lpToFParam_eq lp (lp.A, lp.B, lp.C) 1
    (one_mul lp.A).symm (one_mul lp.B).symm (one_mul lp.C).symm q.1
  dsimp [lienardRHS]
  rw [heq.2.1]
  have hG : G_fam (lpToFParam lp 0) (lp.A, lp.B, lp.C) σ_s q.1 = σ_s * lp.G q.1 := by
    have h1 := heq.2.2
    dsimp [G_fam] at h1 ⊢
    rw [one_mul] at h1
    rw [h1]
  rw [hG]

private lemma lienardRHS_hasFDerivAt_spatial (lp : LienardParams) (σ_s : ℝ)
    {z v : ℝ} (hz : 0 < z) :
    HasFDerivAt (fun q : ℝ × ℝ => lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), q))
      (ContinuousLinearMap.snd ℝ ℝ ℝ |>.prod
        (((deriv lp.F z + σ_s * deriv lp.G z * v) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          ((σ_s * lp.G z) • ContinuousLinearMap.snd ℝ ℝ ℝ))) (z, v) := by
  have hcd := lp.contDiffOn_F_G
  have hF_der : HasDerivAt lp.F (deriv lp.F z) z :=
    ((hcd.1.differentiableOn (by simp) z hz).differentiableAt (isOpen_Ioi.mem_nhds hz)).hasDerivAt
  have hG_der : HasDerivAt lp.G (deriv lp.G z) z :=
    ((hcd.2.differentiableOn (by simp) z hz).differentiableAt (isOpen_Ioi.mem_nhds hz)).hasDerivAt
  have heq : (fun q : ℝ × ℝ => lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), q)) =
      fun q => (q.2, lp.F q.1 + σ_s * lp.G q.1 * q.2) := by
    ext q <;> simp [lienardRHS_eq_lp]
  rw [heq]
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (z, v) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hF_q : HasFDerivAt (fun q : ℝ × ℝ => lp.F q.1)
      ((deriv lp.F z) • ContinuousLinearMap.fst ℝ ℝ ℝ) (z, v) := by
    have h := hF_der.comp_hasFDerivAt (z, v) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (z, v)))
    exact h
  have hG_q : HasFDerivAt (fun q : ℝ × ℝ => σ_s * lp.G q.1)
      ((σ_s * deriv lp.G z) • ContinuousLinearMap.fst ℝ ℝ ℝ) (z, v) := by
    have h := (hG_der.const_mul σ_s).comp_hasFDerivAt (z, v)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (z, v)))
    exact h
  have hGv_q := hG_q.mul (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h2 := hF_q.add hGv_q
  refine (h1.prodMk h2).congr_fderiv ?_
  ext p <;> simp [smul_eq_mul] <;> ring

private lemma hasDerivAt_innerE (lp : LienardParams) {a m z₀ : ℝ}
    (ha_nn : 0 ≤ a) (ham : a < m) (_hmz : m ≤ z₀)
    {z : ℝ} (hz : z ∈ Set.Icc m z₀) :
    HasDerivAt (fun x => innerE lp x m) (lp.F z) z := by
  have hz_pos : 0 < z := ha_nn.trans_lt (ham.trans_le hz.1)
  have hcd := lp.contDiffOn_F_G.1.continuousOn
  have hi : ∀ᶠ x in 𝓝 z, IntervalIntegrable lp.F volume m x := by
    filter_upwards [Ioo_mem_nhds (ha_nn.trans_lt (ham.trans_le hz.1)) (by linarith [hz.2] : z < z₀ + 1)] with x hx
    exact (hcd.mono fun y (hy : y ∈ Set.uIcc m x) => by
      rcases Set.mem_uIcc.1 hy with hmy | hym
      · exact (ha_nn.trans_lt ham).trans_le hmy.1
      · exact hx.1.trans_le hym.1).intervalIntegrable
  have hsm : StronglyMeasurableAtFilter lp.F (𝓝 z) volume :=
    hcd.stronglyMeasurableAtFilter isOpen_Ioi z hz_pos
  exact intervalIntegral.integral_hasDerivAt_right hi.self_of_nhds hsm
    (hcd.continuousAt (isOpen_Ioi.mem_nhds hz_pos))

private lemma abs_G_mul_sqrt_innerE_le (lp : LienardParams) {c_F C_F e a m z z₀ : ℝ}
    (hcF_pos : 0 < c_F) (hCF_pos : 0 < C_F) (ha_nn : 0 ≤ a) (ham : a < m) (hmz : m ≤ z) (_hzz₀ : z ≤ z₀)
    (hF_lo : (c_F / 16) * (z - a) * (lp.σ + z ^ lp.k) ≤ lp.F z)
    (hG_bd : |lp.G z| ≤ e * omega lp z)
    (hE_hi : innerE lp z m ≤ C_F * (z - m) * (z - a) * (lp.σ + z ^ lp.k)) :
    |lp.G z| * Real.sqrt (2 * innerE lp z m) ≤ (16 * Real.sqrt (2 * C_F) / c_F) * e * lp.F z := by
  have hz_pos : 0 < z := ha_nn.trans_lt (ham.trans_le hmz)
  have hω_sq : (omega lp z) ^ 2 = lp.σ + z ^ lp.k :=
    Real.sq_sqrt (add_nonneg lp.hσ_pos.le (Real.rpow_nonneg hz_pos.le _))
  have hω_nn : 0 ≤ omega lp z := Real.sqrt_nonneg _
  have hza_nn : 0 ≤ z - a := sub_nonneg.2 (ham.le.trans hmz)
  have hzm_le : z - m ≤ z - a := sub_le_sub_left ham.le z
  have he_nn : 0 ≤ e := by
    have : 0 ≤ |lp.G z| := abs_nonneg _
    have hω_pos : 0 < omega lp z := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg lp.hσ_pos (Real.rpow_nonneg hz_pos.le _))
    exact nonneg_of_mul_nonneg_left (this.trans hG_bd) hω_pos
  have h2E_le : 2 * innerE lp z m ≤ (Real.sqrt (2 * C_F) * (z - a) * omega lp z) ^ 2 := by
    have hrhs : (Real.sqrt (2 * C_F) * (z - a) * omega lp z) ^ 2 =
        2 * C_F * (z - a) * (z - a) * (lp.σ + z ^ lp.k) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hω_sq]; ring
    rw [hrhs]
    have h1 : C_F * (z - m) * (z - a) * (lp.σ + z ^ lp.k) ≤
        C_F * (z - a) * (z - a) * (lp.σ + z ^ lp.k) := by
      have hω2_nn : 0 ≤ lp.σ + z ^ lp.k := add_nonneg lp.hσ_pos.le (Real.rpow_nonneg hz_pos.le _)
      have hCFza : 0 ≤ C_F * (z - a) := mul_nonneg hCF_pos.le hza_nn
      calc C_F * (z - m) * (z - a) * (lp.σ + z ^ lp.k)
          = (C_F * (z - m)) * ((z - a) * (lp.σ + z ^ lp.k)) := by ring
        _ ≤ (C_F * (z - a)) * ((z - a) * (lp.σ + z ^ lp.k)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzm_le hCF_pos.le)
              (mul_nonneg hza_nn hω2_nn)
        _ = C_F * (z - a) * (z - a) * (lp.σ + z ^ lp.k) := by ring
    linarith [hE_hi, h1]
  have hsqrt_le : Real.sqrt (2 * innerE lp z m) ≤ Real.sqrt (2 * C_F) * (z - a) * omega lp z :=
    Real.sqrt_le_iff.2 ⟨mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hza_nn) hω_nn, h2E_le⟩
  have hprod : |lp.G z| * Real.sqrt (2 * innerE lp z m) ≤
      (e * omega lp z) * (Real.sqrt (2 * C_F) * (z - a) * omega lp z) :=
    mul_le_mul hG_bd hsqrt_le (Real.sqrt_nonneg _) (mul_nonneg he_nn hω_nn)
  have h_eq : (e * omega lp z) * (Real.sqrt (2 * C_F) * (z - a) * omega lp z) =
      Real.sqrt (2 * C_F) * e * ((z - a) * (lp.σ + z ^ lp.k)) := by
    calc (e * omega lp z) * (Real.sqrt (2 * C_F) * (z - a) * omega lp z)
        = Real.sqrt (2 * C_F) * e * ((z - a) * (omega lp z) ^ 2) := by ring
      _ = Real.sqrt (2 * C_F) * e * ((z - a) * (lp.σ + z ^ lp.k)) := by rw [hω_sq]
  have hza_F : (z - a) * (lp.σ + z ^ lp.k) ≤ (16 / c_F) * lp.F z := by
    calc (z - a) * (lp.σ + z ^ lp.k)
        = (16 / c_F) * ((c_F / 16) * (z - a) * (lp.σ + z ^ lp.k)) := by field_simp [hcF_pos.ne']
      _ ≤ (16 / c_F) * lp.F z := mul_le_mul_of_nonneg_left hF_lo (by positivity)
  calc |lp.G z| * Real.sqrt (2 * innerE lp z m)
      ≤ Real.sqrt (2 * C_F) * e * ((z - a) * (lp.σ + z ^ lp.k)) := hprod.trans_eq h_eq
    _ ≤ Real.sqrt (2 * C_F) * e * ((16 / c_F) * lp.F z) :=
        mul_le_mul_of_nonneg_left hza_F (mul_nonneg (Real.sqrt_nonneg _) he_nn)
    _ = (16 * Real.sqrt (2 * C_F) / c_F) * e * lp.F z := by ring

private lemma ratio_theta_innerE_tendsto_one (lp : LienardParams) (σ_s : ℝ)
    {a m z₀ T : ℝ} (ha_nn : 0 ≤ a) (ham : a < m) (hmz₀ : m < z₀) (hT : 0 < T)
    (hF_pos : ∀ z ∈ Set.Icc m z₀, 0 < lp.F z)
    {γ : ℝ → ℝ × ℝ} (hγ0 : γ 0 = (m, 0))
    (hγ_mem : ∀ t ∈ Set.Icc 0 T, (γ t).1 ∈ Set.Icc m z₀ ∧ 0 ≤ (γ t).2)
    (hγ_vpos : ∀ t ∈ Set.Ioc 0 T, 0 < (γ t).2)
    (hγ_ode : ∀ t ∈ Set.Icc 0 T, HasDerivAt γ (lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), γ t)) t) :
    Tendsto (fun t => ((γ t).2 ^ 2 / 2) / innerE lp (γ t).1 m) (𝓝[>] 0) (𝓝 1) := by
  let θ : ℝ → ℝ := fun t => (γ t).2 ^ 2 / 2
  let E : ℝ → ℝ := fun t => innerE lp (γ t).1 m
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := fun t ht =>
    (hγ_ode t ht).continuousAt.continuousWithinAt
  have hθ_cont : ContinuousOn θ (Set.Icc 0 T) :=
    ((hγ_cont.snd.pow 2).div_const 2)
  have hE_cont : ContinuousOn E (Set.Icc 0 T) := by
    have hF_cont : ContinuousOn lp.F (Set.Ioi 0) := lp.contDiffOn_F_G.1.continuousOn
    have hE_F_cont : ContinuousOn (fun x => innerE lp x m) (Set.Icc m z₀) := fun x hx =>
      (hasDerivAt_innerE lp ha_nn ham (hmz₀.le) hx).continuousAt.continuousWithinAt
    exact hE_F_cont.comp hγ_cont.fst fun t ht => (hγ_mem t ht).1
  have hz_der : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s => (γ s).1) (γ t).2 t := fun t ht => by
    have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_ode t ht)
    simpa [Function.comp_def, lienardRHS_eq_lp] using hd
  have hv_der : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s => (γ s).2) (lp.F (γ t).1 + σ_s * lp.G (γ t).1 * (γ t).2) t := fun t ht => by
    have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_ode t ht)
    simpa [Function.comp_def, lienardRHS_eq_lp] using hd
  have hθ_der : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt θ ((γ t).2 * (lp.F (γ t).1 + σ_s * lp.G (γ t).1 * (γ t).2)) t := fun t ht => by
    have hd := ((hv_der t ht).pow 2).div_const 2
    convert hd using 1; ring
  have hE_der : ∀ t ∈ Set.Icc 0 T, HasDerivAt E (lp.F (γ t).1 * (γ t).2) t := fun t ht => by
    have hE' := (hasDerivAt_innerE lp ha_nn ham hmz₀.le (hγ_mem t ht).1).comp t (hz_der t ht)
    exact hE'
  have hz_gt : ∀ t ∈ Set.Ioc 0 T, m < (γ t).1 := fun t ht => by
    have hsub := Set.Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
    have hmono : StrictMonoOn (fun s => (γ s).1) (Set.Icc 0 t) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 t) (hγ_cont.fst.mono hsub) fun s hs => by
        rw [interior_Icc] at hs
        rw [(hz_der s (hsub ⟨hs.1.le, hs.2.le⟩)).deriv]
        exact hγ_vpos s ⟨hs.1, hs.2.le.trans ht.2⟩
    simpa [hγ0] using hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
  have h_lim_ratio :
      Tendsto (fun c => (1 : ℝ) + σ_s * lp.G (γ c).1 * (γ c).2 / lp.F (γ c).1) (𝓝[>] 0) (𝓝 1) := by
    have hγc : Tendsto γ (𝓝[>] 0) (𝓝 (m, 0)) := by
      rw [← hγ0]
      exact (hγ_ode 0 ⟨le_rfl, hT.le⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hG_at : ContinuousAt lp.G m :=
      (lp.contDiffOn_F_G.2.continuousOn.continuousAt (isOpen_Ioi.mem_nhds (ha_nn.trans_lt ham)))
    have hF_at : ContinuousAt lp.F m :=
      (lp.contDiffOn_F_G.1.continuousOn.continuousAt (isOpen_Ioi.mem_nhds (ha_nn.trans_lt ham)))
    have ht_num : Tendsto (fun c => σ_s * lp.G (γ c).1 * (γ c).2) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun c => σ_s * lp.G (γ c).1) (𝓝[>] 0) (𝓝 (σ_s * lp.G m)) :=
        tendsto_const_nhds.mul (hG_at.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hγc))
      have h2 : Tendsto (fun c => (γ c).2) (𝓝[>] 0) (𝓝 0) :=
        continuous_snd.continuousAt.tendsto.comp hγc
      simpa using h1.mul h2
    have ht_den : Tendsto (fun c => lp.F (γ c).1) (𝓝[>] 0) (𝓝 (lp.F m)) :=
      hF_at.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hγc)
    have hFm_ne : lp.F m ≠ 0 := (hF_pos m ⟨le_rfl, hmz₀.le⟩).ne'
    have hq := ht_num.div ht_den hFm_ne
    rw [zero_div] at hq
    simpa using tendsto_const_nhds.add hq
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ := Metric.tendsto_nhdsWithin_nhds.1 h_lim_ratio ε hε
  refine ⟨min δ₁ T, lt_min hδ₁_pos hT, fun t ht_pos ht_dist => ?_⟩
  rw [mem_Ioi] at ht_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
  have ht_le_T : t ≤ T := (ht_dist.trans_le (min_le_right _ _)).le
  have ht_Icc : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl ht_le_T
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope θ (fun s => (γ s).2 * (lp.F (γ s).1 + σ_s * lp.G (γ s).1 * (γ s).2))
    ht_pos (hθ_cont.mono ht_Icc) (fun s hs => hθ_der s (ht_Icc ⟨hs.1.le, hs.2.le⟩))
    E (fun s => lp.F (γ s).1 * (γ s).2)
    (hE_cont.mono ht_Icc) (fun s hs => hE_der s (ht_Icc ⟨hs.1.le, hs.2.le⟩))
  have hc_Ioc : c ∈ Set.Ioc 0 T := ⟨hc_mem.1, hc_mem.2.le.trans ht_le_T⟩
  have hθ0 : θ 0 = 0 := by simp [θ, hγ0]
  have hE0 : E 0 = 0 := by simp [E, hγ0, innerE]
  have hEt_pos : 0 < E t := by
    have hz_t : m < (γ t).1 := hz_gt t ⟨ht_pos, ht_le_T⟩
    have hiF : IntervalIntegrable lp.F volume m (γ t).1 :=
      (lp.contDiffOn_F_G.1.continuousOn.mono fun x (hx : x ∈ Set.Icc m (γ t).1) =>
        (ha_nn.trans_lt ham).trans_le hx.1).intervalIntegrable_of_Icc hz_t.le
    exact intervalIntegral.intervalIntegral_pos_of_pos_on hiF
      (fun x hx => hF_pos x ⟨hx.1.le, hx.2.le.trans (hγ_mem t ⟨ht_pos.le, ht_le_T⟩).1.2⟩) hz_t
  have hvc_ne : (γ c).2 ≠ 0 := (hγ_vpos c hc_Ioc).ne'
  have hFc_ne : lp.F (γ c).1 ≠ 0 := (hF_pos _ (hγ_mem c ⟨hc_Ioc.1.le, hc_Ioc.2⟩).1).ne'
  have hratio_eq : θ t / E t = 1 + σ_s * lp.G (γ c).1 * (γ c).2 / lp.F (γ c).1 := by
    rw [hθ0, hE0, sub_zero, sub_zero] at hc_eq
    have h1 : E t * (lp.F (γ c).1 + σ_s * lp.G (γ c).1 * (γ c).2) = θ t * lp.F (γ c).1 :=
      mul_left_cancel₀ hvc_ne (by linarith [hc_eq])
    field_simp [hEt_pos.ne', hFc_ne]
    linarith [h1]
  rw [show ((γ t).2 ^ 2 / 2) / innerE lp (γ t).1 m = θ t / E t from rfl, hratio_eq]
  refine hδ₁_spec hc_mem.1 ?_
  rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
  exact hc_mem.2.trans (ht_dist.trans_le (min_le_left _ _))

private lemma hasDerivAt_innerE_Ioi (lp : LienardParams) {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    HasDerivAt (fun t => innerE lp t m) (lp.F x) x := by
  have hcd := lp.contDiffOn_F_G.1.continuousOn
  have hmem : Set.Ioo (x / 2) (x + 1) ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨half_lt_self hx, lt_add_one x⟩
  have hi : ∀ᶠ t in 𝓝 x, IntervalIntegrable lp.F volume m t := by
    filter_upwards [hmem] with t ht
    exact (hcd.mono fun y (hy : y ∈ Set.uIcc m t) => by
      rcases Set.mem_uIcc.1 hy with hmy | hty
      · exact hm.trans_le hmy.1
      · exact ((half_pos hx).trans ht.1).trans_le hty.1).intervalIntegrable
  have hsm : StronglyMeasurableAtFilter lp.F (𝓝 x) volume :=
    hcd.stronglyMeasurableAtFilter isOpen_Ioi x hx
  exact intervalIntegral.integral_hasDerivAt_right hi.self_of_nhds hsm
    (hcd.continuousAt (isOpen_Ioi.mem_nhds hx))

private lemma pos_of_pos_init_and_zero_deriv_pos {φ : ℝ → ℝ} {η T : ℝ}
    (hηT : η ≤ T) (hφ_cont : ContinuousOn φ (Set.Icc η T)) (hinit : 0 < φ η)
    (hder : ∀ t ∈ Set.Ioc η T, φ t = 0 → ∃ d > 0, HasDerivAt φ d t) :
    ∀ t ∈ Set.Icc η T, 0 < φ t := by
  by_contra hbad
  push Not at hbad
  obtain ⟨t_bad, ht_bad, hφ_bad⟩ := hbad
  let S : Set ℝ := Set.Icc η T ∩ φ ⁻¹' Set.Iic 0
  have hS_ne : S.Nonempty := ⟨t_bad, ht_bad, hφ_bad⟩
  have hS_closed : IsClosed S :=
    hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_comp : IsCompact S := IsCompact.of_isClosed_subset isCompact_Icc hS_closed Set.inter_subset_left
  obtain ⟨t_star, ht_star_S, ht_star_min⟩ := hS_comp.exists_isMinOn hS_ne continuous_id.continuousOn
  have ht_star_Icc : t_star ∈ Set.Icc η T := ht_star_S.1
  have hφ_star_le : φ t_star ≤ 0 := ht_star_S.2
  have ht_star_gt : η < t_star := by
    refine lt_of_le_of_ne ht_star_Icc.1 ?_
    rintro rfl
    linarith [hinit, hφ_star_le]
  have hφ_star_ge : 0 ≤ φ t_star := by
    by_contra hlt
    push Not at hlt
    have hmem : ∀ᶠ t in 𝓝[Set.Icc η T] t_star, φ t < 0 :=
      (hφ_cont t_star ht_star_Icc).eventually (Iio_mem_nhds hlt)
    have hleft : ∀ᶠ t in 𝓝[<] t_star, t ∈ Set.Icc η T := by
      filter_upwards [Ioo_mem_nhdsLT ht_star_gt] with t ht
      exact ⟨ht.1.le, ht.2.le.trans ht_star_Icc.2⟩
    have hboth : ∀ᶠ t in 𝓝[<] t_star, t ∈ S := by
      have h1 : 𝓝[<] t_star ≤ 𝓝[Set.Icc η T] t_star := nhdsWithin_le_iff.2 hleft
      filter_upwards [hleft, h1 hmem] with t ht1 ht2
      exact ⟨ht1, ht2.le⟩
    obtain ⟨t, ht_in, ht_lt⟩ := (hboth.and self_mem_nhdsWithin).exists
    exact not_lt_of_ge (ht_star_min ht_in) ht_lt
  have hφ_star_eq : φ t_star = 0 := le_antisymm hφ_star_le hφ_star_ge
  obtain ⟨d, hd_pos, hd_has⟩ := hder t_star ⟨ht_star_gt, ht_star_Icc.2⟩ hφ_star_eq
  have hslope : Tendsto (fun t => (φ t - φ t_star) / (t - t_star)) (𝓝[<] t_star) (𝓝 d) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hd_has).mono_left
      (nhdsWithin_mono t_star (s := Set.Iio t_star) fun t ht => ne_of_lt ht)
    rw [show (fun t => (φ t - φ t_star) / (t - t_star)) = slope φ t_star from by
      ext t; simp [slope_def_field]]
    exact h1
  obtain ⟨t, ⟨ht_mem, hpos_q⟩, ht_lt⟩ :=
    ((Filter.Eventually.and (Ioo_mem_nhdsLT ht_star_gt) (hslope (Ioi_mem_nhds hd_pos))).and
      self_mem_nhdsWithin).exists
  have hsub_neg : t - t_star < 0 := sub_neg.2 ht_lt
  have hφt_neg : φ t < 0 := by
    have hmul : φ t - φ t_star < 0 := by
      rw [← div_mul_cancel₀ (φ t - φ t_star) hsub_neg.ne]
      exact mul_neg_of_pos_of_neg hpos_q hsub_neg
    linarith [hφ_star_eq]
  have ht_in_S : t ∈ S := ⟨⟨ht_mem.1.le, ht_mem.2.le.trans ht_star_Icc.2⟩, hφt_neg.le⟩
  exact not_lt_of_ge (ht_star_min ht_in_S) ht_lt

private lemma nonneg_of_nonneg_init_and_zero_deriv_pos {φ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hφ_cont : ContinuousOn φ (Set.Icc a b)) (hinit : 0 ≤ φ a)
    (hder : ∀ t ∈ Set.Ico a b, φ t = 0 → ∃ d > 0, HasDerivAt φ d t) :
    ∀ t ∈ Set.Icc a b, 0 ≤ φ t := by
  intro t₀ ht₀
  by_contra hlt
  push Not at hlt
  let S : Set ℝ := Set.Icc a t₀ ∩ φ ⁻¹' Set.Ici 0
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, ht₀.1⟩, hinit⟩
  have hsub : Set.Icc a t₀ ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl ht₀.2
  have hS_closed : IsClosed S :=
    (hφ_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_comp : IsCompact S := IsCompact.of_isClosed_subset isCompact_Icc hS_closed Set.inter_subset_left
  obtain ⟨t_star, ht_star_S, ht_star_max⟩ := hS_comp.exists_isMaxOn hS_ne continuous_id.continuousOn
  have ht_star_Icc : t_star ∈ Set.Icc a t₀ := ht_star_S.1
  have hφ_star_ge : 0 ≤ φ t_star := ht_star_S.2
  have ht_star_lt : t_star < t₀ := by
    refine lt_of_le_of_ne ht_star_Icc.2 ?_
    rintro rfl
    linarith [hlt, hφ_star_ge]
  have hφ_star_le : φ t_star ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hmem : ∀ᶠ t in 𝓝[Set.Icc a t₀] t_star, 0 < φ t :=
      ((hφ_cont.mono hsub) t_star ht_star_Icc).eventually (Ioi_mem_nhds hpos)
    have hright : ∀ᶠ t in 𝓝[>] t_star, t ∈ Set.Icc a t₀ := by
      filter_upwards [Ioo_mem_nhdsGT ht_star_lt] with t ht
      exact ⟨ht_star_Icc.1.trans ht.1.le, ht.2.le⟩
    have hboth : ∀ᶠ t in 𝓝[>] t_star, t ∈ S := by
      have h1 : 𝓝[>] t_star ≤ 𝓝[Set.Icc a t₀] t_star := nhdsWithin_le_iff.2 hright
      filter_upwards [hright, h1 hmem] with t ht1 ht2
      exact ⟨ht1, ht2.le⟩
    obtain ⟨t, ht_in, ht_gt⟩ := (hboth.and self_mem_nhdsWithin).exists
    exact not_lt_of_ge (ht_star_max ht_in) ht_gt
  have hφ_star_eq : φ t_star = 0 := le_antisymm hφ_star_le hφ_star_ge
  obtain ⟨d, hd_pos, hd_has⟩ := hder t_star ⟨ht_star_Icc.1, ht_star_lt.trans_le ht₀.2⟩ hφ_star_eq
  have hslope : Tendsto (fun t => (φ t - φ t_star) / (t - t_star)) (𝓝[>] t_star) (𝓝 d) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hd_has).mono_left
      (nhdsWithin_mono t_star (s := Set.Ioi t_star) fun t ht => ne_of_gt ht)
    rw [show (fun t => (φ t - φ t_star) / (t - t_star)) = slope φ t_star from by
      ext t; simp [slope_def_field]]
    exact h1
  obtain ⟨t, ⟨ht_mem, hpos_q⟩, ht_gt⟩ :=
    ((Filter.Eventually.and (Ioo_mem_nhdsGT ht_star_lt) (hslope (Ioi_mem_nhds hd_pos))).and
      self_mem_nhdsWithin).exists
  have hsub_pos : 0 < t - t_star := sub_pos.2 ht_gt
  have hφt_pos : 0 < φ t := by
    have hmul : 0 < φ t - φ t_star := by
      rw [← div_mul_cancel₀ (φ t - φ t_star) hsub_pos.ne']
      exact mul_pos hpos_q hsub_pos
    linarith [hφ_star_eq]
  have ht_in_S : t ∈ S := ⟨⟨ht_star_Icc.1.trans ht_gt.le, ht_mem.2.le⟩, hφt_pos.le⟩
  exact not_lt_of_ge (ht_star_max ht_in_S) ht_gt

theorem inner_energy_barrier (lp : LienardParams) {σ_s c_F C_F e a m z₀ T : ℝ}
    (hσs : σ_s = 1 ∨ σ_s = -1) (hcF_pos : 0 < c_F) (hCF_pos : 0 < C_F)
    (ha_nn : 0 ≤ a) (ham : a < m) (hmz₀ : m < z₀) (hT : 0 ≤ T)
    (he_small : 3 * (16 * Real.sqrt (2 * C_F) / c_F) * e ≤ 1 / 2)
    (hF_lo : ∀ z ∈ Set.Icc m z₀, (c_F / 16) * (z - a) * (lp.σ + z ^ lp.k) ≤ lp.F z)
    (hG_bd : ∀ z ∈ Set.Icc m z₀, |lp.G z| ≤ e * omega lp z)
    (hE_hi : ∀ z ∈ Set.Icc m z₀, innerE lp z m ≤ C_F * (z - m) * (z - a) * (lp.σ + z ^ lp.k))
    {γ : ℝ → ℝ × ℝ} (hγ0 : γ 0 = (m, 0))
    (hγ_mem : ∀ t ∈ Set.Icc 0 T, (γ t).1 ∈ Set.Icc m z₀ ∧ 0 ≤ (γ t).2)
    (hγ_vpos : ∀ t ∈ Set.Ioc 0 T, 0 < (γ t).2)
    (hγ_ode : ∀ t ∈ Set.Icc 0 T, HasDerivAt γ (lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), γ t)) t) :
    let K_1 := 3 * (16 * Real.sqrt (2 * C_F) / c_F) * e
    ∀ τ ∈ Set.Icc 0 T,
      (1 - K_1) * innerE lp (γ τ).1 m ≤ (γ τ).2 ^ 2 / 2 ∧
        (γ τ).2 ^ 2 / 2 ≤ (1 + K_1) * innerE lp (γ τ).1 m := by
  intro K_1 τ hτ
  have hF_pos : ∀ z ∈ Set.Icc m z₀, 0 < lp.F z := fun z hz => by
    have hz_pos : 0 < z := ha_nn.trans_lt (ham.trans_le hz.1)
    have h1 : 0 < (c_F / 16) * (z - a) * (lp.σ + z ^ lp.k) :=
      mul_pos (mul_pos (div_pos hcF_pos (by norm_num)) (sub_pos.2 (ham.trans_le hz.1)))
        (add_pos_of_pos_of_nonneg lp.hσ_pos (Real.rpow_nonneg hz_pos.le _))
    exact h1.trans_le (hF_lo z hz)
  have he_nn : 0 ≤ e := by
    have hm_pos : 0 < m := ha_nn.trans_lt ham
    have hω : 0 < omega lp m := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg lp.hσ_pos (Real.rpow_nonneg hm_pos.le _))
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hG_bd m ⟨le_rfl, hmz₀.le⟩)) hω
  let C_g : ℝ := 16 * Real.sqrt (2 * C_F) / c_F
  have hCg_pos : 0 < C_g := by positivity
  let θ : ℝ → ℝ := fun t => (γ t).2 ^ 2 / 2
  let E : ℝ → ℝ := fun t => innerE lp (γ t).1 m
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := fun t ht =>
    (hγ_ode t ht).continuousAt.continuousWithinAt
  have hθ_cont : ContinuousOn θ (Set.Icc 0 T) := (hγ_cont.snd.pow 2).div_const 2
  have hE_cont : ContinuousOn E (Set.Icc 0 T) := by
    have hE_F_cont : ContinuousOn (fun x => innerE lp x m) (Set.Icc m z₀) := fun x hx =>
      (hasDerivAt_innerE lp ha_nn ham hmz₀.le hx).continuousAt.continuousWithinAt
    exact hE_F_cont.comp hγ_cont.fst fun t ht => (hγ_mem t ht).1
  have hz_der : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s => (γ s).1) (γ t).2 t := fun t ht => by
    have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_ode t ht)
    simpa [Function.comp_def, lienardRHS_eq_lp] using hd
  have hv_der : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s => (γ s).2) (lp.F (γ t).1 + σ_s * lp.G (γ t).1 * (γ t).2) t := fun t ht => by
    have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_ode t ht)
    simpa [Function.comp_def, lienardRHS_eq_lp] using hd
  have hθ_der : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt θ ((γ t).2 * (lp.F (γ t).1 + σ_s * lp.G (γ t).1 * (γ t).2)) t := fun t ht => by
    have hd := ((hv_der t ht).pow 2).div_const 2
    convert hd using 1; ring
  have hE_der : ∀ t ∈ Set.Icc 0 T, HasDerivAt E (lp.F (γ t).1 * (γ t).2) t := fun t ht => by
    simpa [E, Function.comp_def] using
      (hasDerivAt_innerE lp ha_nn ham hmz₀.le (hγ_mem t ht).1).comp t (hz_der t ht)
  rcases eq_or_lt_of_le he_nn with he0 | he_pos
  · have hG0 : ∀ t ∈ Set.Icc 0 T, lp.G (γ t).1 = 0 := fun t ht => by
      have h1 := hG_bd (γ t).1 (hγ_mem t ht).1
      rw [← he0, zero_mul, abs_nonpos_iff] at h1
      exact h1
    have hftc_τ := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => θ s - E s)
      (f' := fun _ => (0 : ℝ))
      (fun t ht => by
        rw [Set.uIcc_of_le hτ.1] at ht
        have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.trans hτ.2⟩
        have hd := (hθ_der t ht_Icc).sub (hE_der t ht_Icc)
        convert hd using 1
        rw [hG0 t ht_Icc]; ring)
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hftc_τ
    have h0 : θ 0 - E 0 = 0 := by simp [θ, E, hγ0, innerE]
    have hK0 : K_1 = 0 := by simp [K_1, ← he0]
    rw [hK0, sub_zero, add_zero, one_mul]
    have heq : θ τ = E τ := sub_eq_zero.1 (by linarith [hftc_τ, h0])
    exact ⟨heq.ge, heq.le⟩
  · rcases eq_or_lt_of_le hT with rfl | hT_pos
    · have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      simp [hτ0, hγ0, innerE]
    · have hK_pos : 0 < K_1 := mul_pos (mul_pos (by norm_num) hCg_pos) he_pos
      have hrat := ratio_theta_innerE_tendsto_one lp σ_s ha_nn ham hmz₀ hT_pos hF_pos hγ0 hγ_mem hγ_vpos hγ_ode
      obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.tendsto_nhdsWithin_nhds.1 hrat K_1 hK_pos
      let η : ℝ := min (δ / 2) T
      have hη_pos : 0 < η := lt_min (half_pos hδ_pos) hT_pos
      have hη_le_T : η ≤ T := min_le_right _ _
      have hE_pos_on : ∀ t ∈ Set.Ioc 0 T, 0 < E t := fun t ht => by
        have hsub := Set.Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
        have hz_t : m < (γ t).1 := by
          have hmono : StrictMonoOn (fun s => (γ s).1) (Set.Icc 0 t) :=
            strictMonoOn_of_deriv_pos (convex_Icc 0 t) (hγ_cont.fst.mono hsub) fun s hs => by
              rw [interior_Icc] at hs
              rw [(hz_der s (hsub ⟨hs.1.le, hs.2.le⟩)).deriv]
              exact hγ_vpos s ⟨hs.1, hs.2.le.trans ht.2⟩
          simpa [hγ0] using hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
        have hiF : IntervalIntegrable lp.F volume m (γ t).1 :=
          (lp.contDiffOn_F_G.1.continuousOn.mono fun x (hx : x ∈ Set.Icc m (γ t).1) =>
            (ha_nn.trans_lt ham).trans_le hx.1).intervalIntegrable_of_Icc hz_t.le
        exact intervalIntegral.intervalIntegral_pos_of_pos_on hiF (fun x hx =>
          hF_pos x ⟨hx.1.le, hx.2.le.trans (hγ_mem t ⟨ht.1.le, ht.2⟩).1.2⟩) hz_t
      have h_init : ∀ t ∈ Set.Ioc 0 η,
          (1 - K_1) * E t < θ t ∧ θ t < (1 + K_1) * E t := fun t ht => by
        have ht_dist : dist t 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
          exact ht.2.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
        have h1 := hδ_spec ht.1 ht_dist
        rw [Real.dist_eq, abs_sub_lt_iff] at h1
        have hEt := hE_pos_on t ⟨ht.1, ht.2.trans hη_le_T⟩
        exact ⟨(lt_div_iff₀ hEt).1 (by linarith [h1.2]), (div_lt_iff₀ hEt).1 (by linarith [h1.1])⟩
      have h_hi : ∀ t ∈ Set.Icc η T, 0 < (1 + K_1) * E t - θ t := by
        refine pos_of_pos_init_and_zero_deriv_pos hη_le_T
          ((continuousOn_const.mul (hE_cont.mono (Set.Icc_subset_Icc hη_pos.le le_rfl))).sub
            (hθ_cont.mono (Set.Icc_subset_Icc hη_pos.le le_rfl)))
          (sub_pos.2 (h_init η ⟨hη_pos, le_rfl⟩).2) fun t ht hφ0 => ?_
        have ht_Icc : t ∈ Set.Icc 0 T := ⟨hη_pos.le.trans ht.1.le, ht.2⟩
        have ht_Ioc : t ∈ Set.Ioc 0 T := ⟨hη_pos.trans ht.1, ht.2⟩
        have hv_pos : 0 < (γ t).2 := hγ_vpos t ht_Ioc
        have hEt_nn : 0 ≤ E t := (hE_pos_on t ht_Ioc).le
        have hθ_eq : (γ t).2 ^ 2 / 2 = (1 + K_1) * E t := by
          dsimp [θ] at hφ0; linarith [hφ0]
        have hv_sq : (γ t).2 ^ 2 = 2 * (1 + K_1) * E t := by linarith
        have hv_le : (γ t).2 ≤ Real.sqrt 2 * Real.sqrt (2 * E t) := by
          have h4E : (γ t).2 ^ 2 ≤ 2 * (2 * E t) := by rw [hv_sq]; nlinarith [he_small, hEt_nn]
          calc (γ t).2 ≤ Real.sqrt (2 * (2 * E t)) := Real.le_sqrt_of_sq_le h4E
            _ = Real.sqrt 2 * Real.sqrt (2 * E t) := Real.sqrt_mul (by norm_num) (2 * E t)
        have hG_sqrt := abs_G_mul_sqrt_innerE_le lp hcF_pos hCF_pos ha_nn ham
          (hγ_mem t ht_Icc).1.1 (hγ_mem t ht_Icc).1.2
          (hF_lo _ (hγ_mem t ht_Icc).1) (hG_bd _ (hγ_mem t ht_Icc).1) (hE_hi _ (hγ_mem t ht_Icc).1)
        have hGv_le : |lp.G (γ t).1| * (γ t).2 ≤ 2 * C_g * e * lp.F (γ t).1 := by
          calc |lp.G (γ t).1| * (γ t).2
              ≤ |lp.G (γ t).1| * (Real.sqrt 2 * Real.sqrt (2 * E t)) :=
                mul_le_mul_of_nonneg_left hv_le (abs_nonneg _)
            _ = Real.sqrt 2 * (|lp.G (γ t).1| * Real.sqrt (2 * E t)) := by ring
            _ ≤ Real.sqrt 2 * (C_g * e * lp.F (γ t).1) :=
                mul_le_mul_of_nonneg_left hG_sqrt (Real.sqrt_nonneg _)
            _ ≤ 2 * (C_g * e * lp.F (γ t).1) := by
                have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
                exact mul_le_mul_of_nonneg_right hs2 (mul_nonneg (mul_nonneg hCg_pos.le he_nn) (hF_pos _ (hγ_mem t ht_Icc).1).le)
            _ = 2 * C_g * e * lp.F (γ t).1 := by ring
        have hderiv_pos : 0 < (γ t).2 * (K_1 * lp.F (γ t).1 - σ_s * lp.G (γ t).1 * (γ t).2) := by
          have hσ_abs : |σ_s * lp.G (γ t).1 * (γ t).2| ≤ |lp.G (γ t).1| * (γ t).2 := by
            have hs1 : |σ_s| = 1 := by rcases hσs with rfl | rfl <;> norm_num
            rw [abs_mul, abs_mul, hs1, one_mul, abs_of_pos hv_pos]
          have hF_t : 0 < lp.F (γ t).1 := hF_pos _ (hγ_mem t ht_Icc).1
          have hgap : 2 * C_g * e * lp.F (γ t).1 < K_1 * lp.F (γ t).1 := by
            have : 2 * C_g * e < K_1 := by dsimp [K_1, C_g]; nlinarith [hCg_pos, he_pos]
            exact mul_lt_mul_of_pos_right this hF_t
          exact mul_pos hv_pos (by linarith [(abs_le.1 hσ_abs).2, hGv_le, hgap])
        refine ⟨_, hderiv_pos, ?_⟩
        have hd := ((hE_der t ht_Icc).const_mul (1 + K_1)).sub (hθ_der t ht_Icc)
        convert hd using 1; ring
      have h_lo : ∀ t ∈ Set.Icc η T, 0 < θ t - (1 - K_1) * E t := by
        refine pos_of_pos_init_and_zero_deriv_pos hη_le_T
          ((hθ_cont.mono (Set.Icc_subset_Icc hη_pos.le le_rfl)).sub
            (continuousOn_const.mul (hE_cont.mono (Set.Icc_subset_Icc hη_pos.le le_rfl))))
          (sub_pos.2 (h_init η ⟨hη_pos, le_rfl⟩).1) fun t ht hφ0 => ?_
        have ht_Icc : t ∈ Set.Icc 0 T := ⟨hη_pos.le.trans ht.1.le, ht.2⟩
        have ht_Ioc : t ∈ Set.Ioc 0 T := ⟨hη_pos.trans ht.1, ht.2⟩
        have hv_pos : 0 < (γ t).2 := hγ_vpos t ht_Ioc
        have hEt_nn : 0 ≤ E t := (hE_pos_on t ht_Ioc).le
        have hθ_eq : (γ t).2 ^ 2 / 2 = (1 - K_1) * E t := by
          dsimp [θ] at hφ0; linarith [hφ0]
        have hv_le : (γ t).2 ≤ Real.sqrt (2 * E t) :=
          Real.le_sqrt_of_sq_le (by linarith [mul_nonneg hK_pos.le hEt_nn])
        have hG_sqrt := abs_G_mul_sqrt_innerE_le lp hcF_pos hCF_pos ha_nn ham
          (hγ_mem t ht_Icc).1.1 (hγ_mem t ht_Icc).1.2
          (hF_lo _ (hγ_mem t ht_Icc).1) (hG_bd _ (hγ_mem t ht_Icc).1) (hE_hi _ (hγ_mem t ht_Icc).1)
        have hGv_le : |lp.G (γ t).1| * (γ t).2 ≤ C_g * e * lp.F (γ t).1 :=
          (mul_le_mul_of_nonneg_left hv_le (abs_nonneg _)).trans hG_sqrt
        have hderiv_pos : 0 < (γ t).2 * (K_1 * lp.F (γ t).1 + σ_s * lp.G (γ t).1 * (γ t).2) := by
          have hσ_abs : |σ_s * lp.G (γ t).1 * (γ t).2| ≤ |lp.G (γ t).1| * (γ t).2 := by
            have hs1 : |σ_s| = 1 := by rcases hσs with rfl | rfl <;> norm_num
            rw [abs_mul, abs_mul, hs1, one_mul, abs_of_pos hv_pos]
          have hF_t : 0 < lp.F (γ t).1 := hF_pos _ (hγ_mem t ht_Icc).1
          have hgap : C_g * e * lp.F (γ t).1 < K_1 * lp.F (γ t).1 := by
            have : C_g * e < K_1 := by dsimp [K_1, C_g]; nlinarith [hCg_pos, he_pos]
            exact mul_lt_mul_of_pos_right this hF_t
          exact mul_pos hv_pos (by linarith [(abs_le.1 hσ_abs).1, hGv_le, hgap])
        refine ⟨_, hderiv_pos, ?_⟩
        have hd := (hθ_der t ht_Icc).sub ((hE_der t ht_Icc).const_mul (1 - K_1))
        convert hd using 1; ring
      rcases le_or_gt τ η with hτη | hητ
      · rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
        · simp [hγ0, innerE]
        · exact ⟨(h_init τ ⟨hτ_pos, hτη⟩).1.le, (h_init τ ⟨hτ_pos, hτη⟩).2.le⟩
      · have hlo_τ := h_lo τ ⟨hητ.le, hτ.2⟩
        have hhi_τ := h_hi τ ⟨hητ.le, hτ.2⟩
        dsimp [θ, E] at hlo_τ hhi_τ
        exact ⟨by linarith, by linarith⟩

private lemma glue_ode_interval {f : ℝ × ℝ → ℝ × ℝ} {a T δ b₂ : ℝ} (ha : a < 0) (hT : 0 ≤ T)
    (hδ : 0 < δ) (hb₂ : 0 < b₂) {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (h1 : ∀ t ∈ Set.Ioo a (T + δ), HasDerivAt γ₁ (f (γ₁ t)) t)
    (h2 : ∀ t ∈ Set.Ioo (-δ) b₂, HasDerivAt γ₂ (f (γ₂ t)) t)
    (hjoin : γ₂ 0 = γ₁ T) :
    let γ := fun t => if t ≤ T then γ₁ t else γ₂ (t - T)
    (∀ t ∈ Set.Icc a T, γ t = γ₁ t) ∧
    (∀ t ∈ Set.Ico 0 b₂, γ (T + t) = γ₂ t) ∧
    (∀ t ∈ Set.Ioo a (T + b₂), HasDerivAt γ (f (γ t)) t) := by
  intro γ
  refine ⟨fun t ht => ite_eq_left ht.2, fun t ht => ?_, fun t ht => ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [γ, hjoin]
    · dsimp [γ]; rw [ite_eq_right (not_le.2 (by linarith)), add_sub_cancel_left]
  · rcases lt_trichotomy t T with hlt | rfl | hgt
    · have hev : γ =ᶠ[𝓝 t] γ₁ := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        dsimp [γ]; exact ite_eq_left hs.le
      have hval : γ t = γ₁ t := ite_eq_left hlt.le
      rw [hval]
      exact (h1 t ⟨ht.1, by linarith [hlt, hδ]⟩).congr_of_eventuallyEq hev
    · have hL : HasDerivWithinAt γ (f (γ t)) (Set.Iic t) t := by
        have hval : γ t = γ₁ t := ite_eq_left le_rfl
        have h1' : HasDerivWithinAt γ₁ (f (γ t)) (Set.Iic t) t := by
          rw [hval]; exact (h1 t ⟨ht.1, by linarith [hδ]⟩).hasDerivWithinAt
        refine h1'.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.2 le_rfl)
        exact eventually_nhdsWithin_of_forall fun s hs => by
          dsimp [γ]; exact ite_eq_left hs
      have hR : HasDerivWithinAt γ (f (γ t)) (Set.Ici t) t := by
        let φ : ℝ → ℝ := fun r => r - t
        have hφ0 : φ t = 0 := sub_self t
        have hm : HasDerivAt φ 1 t := by simpa [φ] using (hasDerivAt_id t).sub_const t
        have h2_0 := h2 0 ⟨neg_lt_zero.2 hδ, hb₂⟩
        have h2_0' : HasDerivAt γ₂ (f (γ₂ (φ t))) (φ t) := hφ0.symm ▸ h2_0
        have h2' := h2_0'.scomp t hm
        rw [one_smul] at h2'
        have hval : γ t = γ₂ (φ t) := by simp [γ, φ, hjoin]
        rw [← hval] at h2'
        refine h2'.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Ici.2 le_rfl)
        refine eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) => ?_
        rcases eq_or_lt_of_le hs with rfl | hgt'
        · simp [γ, φ, hjoin]
        · dsimp [γ]; exact ite_eq_right (not_le.2 hgt')
      exact (hL.union hR).hasDerivAt (by simp)
    · have hmem : t - T ∈ Set.Ioo (-δ) b₂ := ⟨by linarith, by linarith [ht.2]⟩
      have hm : HasDerivAt (fun r : ℝ => r - T) 1 t := by simpa using (hasDerivAt_id t).sub_const T
      have h2' := (h2 (t - T) hmem).scomp t hm
      rw [one_smul] at h2'
      have hev : γ =ᶠ[𝓝 t] fun r => γ₂ (r - T) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        dsimp [γ]; exact ite_eq_right (not_le.2 hs)
      have hval : γ t = γ₂ (t - T) := ite_eq_right (not_le.2 hgt)
      rw [hval]
      exact h2'.congr_of_eventuallyEq hev

private lemma inner_box_invariant (lp : LienardParams) {σ_s c_F C_F e a m z₀ z₁ E₁ v_lo V_bd : ℝ}
    (hσs : σ_s = 1 ∨ σ_s = -1) (hcF_pos : 0 < c_F) (hCF_pos : 0 < C_F)
    (ha_nn : 0 ≤ a) (ham : a < m) (hz₁_gt : m < z₁) (hz₁_lt : z₁ < z₀)
    (he_small : 3 * (16 * Real.sqrt (2 * C_F) / c_F) * e ≤ 1 / 2)
    (hE₁_def : E₁ = innerE lp z₁ m) (hE₁_pos : 0 < E₁)
    (hv_lo_def : v_lo = Real.sqrt E₁) (hV_def : V_bd = 1 + Real.sqrt (4 * innerE lp z₀ m + 1))
    (hF_lo : ∀ z ∈ Set.Ioc a z₀, (c_F / 16) * (z - a) * (lp.σ + z ^ lp.k) ≤ lp.F z)
    (hG_bd : ∀ z ∈ Set.Ioc a z₀, |lp.G z| ≤ e * omega lp z)
    (hE_hi : ∀ m' z', a ≤ m' → m' ≤ z' → z' ≤ z₀ →
      innerE lp z' m' ≤ C_F * (z' - m') * (z' - a) * (lp.σ + z' ^ lp.k))
    {T_end δ_rad ε_rad : ℝ} {γ : ℝ → ℝ × ℝ}
    (hT_end : 0 ≤ T_end) (hδ_rad : 0 < δ_rad) (hT_rad : T_end < ε_rad)
    (hStay0 : (γ 0).1 < z₀ ∧ 0 < (γ 0).2 ∧
      (1 / 2) * innerE lp (γ 0).1 m ≤ (γ 0).2 ^ 2 / 2 ∧
      (γ 0).2 ^ 2 / 2 ≤ (3 / 2) * innerE lp (γ 0).1 m)
    (hq0_mem : (γ 0).1 ∈ Set.Icc z₁ z₀)
    (hz_le_z₀ : ∀ t ∈ Set.Icc 0 T_end, (γ t).1 ≤ z₀)
    (hγ_ode_all : ∀ t ∈ Set.Ioo (-δ_rad) ε_rad,
      HasDerivAt γ (lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), γ t)) t) :
    ∀ t ∈ Set.Icc 0 T_end, γ t ∈ Set.Icc z₁ z₀ ×ˢ Set.Icc (-V_bd) V_bd ∧
      0 < (γ t).2 ∧ (1 / 2) * innerE lp (γ t).1 m ≤ (γ t).2 ^ 2 / 2 ∧
      (γ t).2 ^ 2 / 2 ≤ (3 / 2) * innerE lp (γ t).1 m := by
  have hm_pos : 0 < m := ha_nn.trans_lt ham
  have hmz₀ : m < z₀ := hz₁_gt.trans hz₁_lt
  have hz₁_pos : 0 < z₁ := hm_pos.trans hz₁_gt
  have hv_lo_pos : 0 < v_lo := hv_lo_def ▸ Real.sqrt_pos.2 hE₁_pos
  have hF_pos_Icc : ∀ z ∈ Set.Icc m z₀, 0 < lp.F z := fun z hz => by
    have hz_pos : 0 < z := ha_nn.trans_lt (ham.trans_le hz.1)
    have h1 : 0 < (c_F / 16) * (z - a) * (lp.σ + z ^ lp.k) :=
      mul_pos (mul_pos (div_pos hcF_pos (by norm_num)) (sub_pos.2 (ham.trans_le hz.1)))
        (add_pos_of_pos_of_nonneg lp.hσ_pos (Real.rpow_nonneg hz_pos.le _))
    exact h1.trans_le (hF_lo z ⟨ham.trans_le hz.1, hz.2⟩)
  have hEz₀_nn : 0 ≤ innerE lp z₀ m :=
    intervalIntegral.integral_nonneg hmz₀.le fun x hx => (hF_pos_Icc x hx).le
  let C_g : ℝ := 16 * Real.sqrt (2 * C_F) / c_F
  have hCg_pos : 0 < C_g := by positivity
  let Ok : ℝ → Prop := fun t =>
    (γ t).1 ∈ Set.Icc z₁ z₀ ∧ v_lo ≤ (γ t).2 ∧ (γ t).2 ≤ V_bd ∧
    (1 / 2) * innerE lp (γ t).1 m ≤ (γ t).2 ^ 2 / 2 ∧ (γ t).2 ^ 2 / 2 ≤ (3 / 2) * innerE lp (γ t).1 m
  have hE_ge_E₁ : ∀ z ∈ Set.Icc z₁ z₀, E₁ ≤ innerE lp z m := fun z hz => by
    have hi1 : IntervalIntegrable lp.F volume m z₁ :=
      (lp.contDiffOn_F_G.1.continuousOn.mono fun x (hx : x ∈ Set.Icc m z₁) =>
        hm_pos.trans_le hx.1).intervalIntegrable_of_Icc hz₁_gt.le
    have hi2 : IntervalIntegrable lp.F volume z₁ z :=
      (lp.contDiffOn_F_G.1.continuousOn.mono fun x (hx : x ∈ Set.Icc z₁ z) =>
        hz₁_pos.trans_le hx.1).intervalIntegrable_of_Icc hz.1
    have hs := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hnn : 0 ≤ ∫ x in z₁..z, lp.F x :=
      intervalIntegral.integral_nonneg hz.1 fun x hx => (hF_pos_Icc x ⟨hz₁_gt.le.trans hx.1, hx.2.trans hz.2⟩).le
    rw [hE₁_def]; dsimp [innerE]; linarith
  have hE_le_Ez₀ : ∀ z ∈ Set.Icc z₁ z₀, innerE lp z m ≤ innerE lp z₀ m := fun z hz => by
    have hi1 : IntervalIntegrable lp.F volume m z :=
      (lp.contDiffOn_F_G.1.continuousOn.mono fun x (hx : x ∈ Set.Icc m z) =>
        hm_pos.trans_le hx.1).intervalIntegrable_of_Icc (hz₁_gt.le.trans hz.1)
    have hi2 : IntervalIntegrable lp.F volume z z₀ :=
      (lp.contDiffOn_F_G.1.continuousOn.mono fun x (hx : x ∈ Set.Icc z z₀) =>
        (hz₁_pos.trans_le hz.1).trans_le hx.1).intervalIntegrable_of_Icc hz.2
    have hs := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hnn : 0 ≤ ∫ x in z..z₀, lp.F x :=
      intervalIntegral.integral_nonneg hz.2 fun x hx => (hF_pos_Icc x ⟨hz₁_gt.le.trans (hz.1.trans hx.1), hx.2⟩).le
    dsimp [innerE]; linarith
  have hOk0 : Ok 0 := by
    have hv_ge : v_lo ≤ (γ 0).2 := by
      have h1 : v_lo ^ 2 ≤ (γ 0).2 ^ 2 := by
        rw [hv_lo_def, Real.sq_sqrt hE₁_pos.le]; linarith [hStay0.2.2.1, hE_ge_E₁ (γ 0).1 hq0_mem]
      nlinarith [hv_lo_pos, hStay0.2.1]
    have hv_le : (γ 0).2 ≤ V_bd := by
      have hsq : (γ 0).2 ^ 2 ≤ 4 * innerE lp z₀ m + 1 := by
        linarith [hStay0.2.2.2, hE_le_Ez₀ (γ 0).1 hq0_mem, hEz₀_nn]
      calc (γ 0).2 ≤ Real.sqrt (4 * innerE lp z₀ m + 1) := Real.le_sqrt_of_sq_le hsq
        _ ≤ V_bd := by rw [hV_def]; linarith
    exact ⟨hq0_mem, hv_ge, hv_le, hStay0.2.2.1, hStay0.2.2.2⟩
  have hOk_all : ∀ t ∈ Set.Icc 0 T_end, Ok t := by
    by_contra hbad
    push Not at hbad
    obtain ⟨t_bad, ht_bad, hbad_not⟩ := hbad
    let S_pref : Set ℝ := {t ∈ Set.Icc 0 t_bad | ∀ s ∈ Set.Icc 0 t, Ok s}
    have h0_mem : (0 : ℝ) ∈ S_pref := ⟨⟨le_rfl, ht_bad.1⟩, fun s hs => by
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0; exact hOk0⟩
    have hSpref_ne : S_pref.Nonempty := ⟨0, h0_mem⟩
    have hSpref_bdd : BddAbove S_pref := ⟨t_bad, fun t ht => ht.1.2⟩
    let t_star := sSup S_pref
    have ht_star_ge0 : 0 ≤ t_star := le_csSup hSpref_bdd h0_mem
    have ht_star_le_bad : t_star ≤ t_bad := csSup_le hSpref_ne fun t ht => ht.1.2
    have ht_star_le_T : t_star ≤ T_end := ht_star_le_bad.trans ht_bad.2
    have h_before : ∀ s ∈ Set.Ico 0 t_star, Ok s := fun s hs => by
      obtain ⟨u, hu_S, hsu⟩ := (lt_csSup_iff hSpref_bdd hSpref_ne).1 hs.2
      exact hu_S.2 s ⟨hs.1, hsu.le⟩
    have hγ_at_star : ContinuousAt γ t_star :=
      (hγ_ode_all t_star ⟨by linarith [ht_star_ge0, hδ_rad],
        ht_star_le_T.trans_lt hT_rad⟩).continuousAt
    have hOk_star : Ok t_star := by
      rcases eq_or_lt_of_le ht_star_ge0 with h0 | ht_star_pos
      · rw [← h0]; exact hOk0
      · have hev_ok : ∀ᶠ s in 𝓝[<] t_star, Ok s := by
          filter_upwards [Ico_mem_nhdsLT ht_star_pos] with s hs
          exact h_before s hs
        have hγ_fst_lt : Tendsto (fun t => (γ t).1) (𝓝[<] t_star) (𝓝 (γ t_star).1) :=
          hγ_at_star.fst.tendsto.mono_left nhdsWithin_le_nhds
        have hγ_snd_lt : Tendsto (fun t => (γ t).2) (𝓝[<] t_star) (𝓝 (γ t_star).2) :=
          hγ_at_star.snd.tendsto.mono_left nhdsWithin_le_nhds
        have hz_ge : z₁ ≤ (γ t_star).1 := ge_of_tendsto hγ_fst_lt (hev_ok.mono fun s hs => hs.1.1)
        have hz_le : (γ t_star).1 ≤ z₀ := hz_le_z₀ t_star ⟨ht_star_ge0, ht_star_le_T⟩
        have hv_ge : v_lo ≤ (γ t_star).2 := ge_of_tendsto hγ_snd_lt (hev_ok.mono fun s hs => hs.2.1)
        have hv_le : (γ t_star).2 ≤ V_bd := le_of_tendsto hγ_snd_lt (hev_ok.mono fun s hs => hs.2.2.1)
        have hE_at_star : ContinuousAt (fun t => innerE lp (γ t).1 m) t_star :=
          ContinuousAt.comp (f := fun t => (γ t).1)
            (hasDerivAt_innerE_Ioi lp hm_pos (hz₁_pos.trans_le hz_ge)).continuousAt hγ_at_star.fst
        have hθ_at_star : ContinuousAt (fun t => (γ t).2 ^ 2 / 2) t_star :=
          (hγ_at_star.snd.pow 2).div_const 2
        have hlo_star : (1 / 2) * innerE lp (γ t_star).1 m ≤ (γ t_star).2 ^ 2 / 2 :=
          le_of_tendsto_of_tendsto ((continuousAt_const.mul hE_at_star).tendsto.mono_left nhdsWithin_le_nhds)
            (hθ_at_star.tendsto.mono_left nhdsWithin_le_nhds) (hev_ok.mono fun s hs => hs.2.2.2.1)
        have hhi_star : (γ t_star).2 ^ 2 / 2 ≤ (3 / 2) * innerE lp (γ t_star).1 m :=
          le_of_tendsto_of_tendsto (hθ_at_star.tendsto.mono_left nhdsWithin_le_nhds)
            ((continuousAt_const.mul hE_at_star).tendsto.mono_left nhdsWithin_le_nhds)
            (hev_ok.mono fun s hs => hs.2.2.2.2)
        exact ⟨⟨hz_ge, hz_le⟩, hv_ge, hv_le, hlo_star, hhi_star⟩
    have ht_star_lt_bad : t_star < t_bad := by
      refine lt_of_le_of_ne ht_star_le_bad ?_
      intro heq
      exact hbad_not (heq ▸ hOk_star)
    have hE_star_pos : 0 < innerE lp (γ t_star).1 m :=
      hE₁_pos.trans_le (hE_ge_E₁ (γ t_star).1 hOk_star.1)
    have hz_star_pos : 0 < (γ t_star).1 := hz₁_pos.trans_le hOk_star.1.1
    have hE_at_star : ContinuousAt (fun t => innerE lp (γ t).1 m) t_star :=
      ContinuousAt.comp (f := fun t => (γ t).1)
        (hasDerivAt_innerE_Ioi lp hm_pos hz_star_pos).continuousAt hγ_at_star.fst
    have hθ_at_star : ContinuousAt (fun t => (γ t).2 ^ 2 / 2) t_star :=
      (hγ_at_star.snd.pow 2).div_const 2
    have hev_win : ∀ᶠ t in 𝓝 t_star,
        z₁ / 2 < (γ t).1 ∧ 0 < (γ t).2 ∧ (γ t).2 ^ 2 / 2 < 2 * innerE lp (γ t).1 m := by
      have h1 : ∀ᶠ t in 𝓝 t_star, z₁ / 2 < (γ t).1 :=
        hγ_at_star.fst.eventually (Ioi_mem_nhds (by linarith [hOk_star.1.1, hz₁_pos]))
      have h2 : ∀ᶠ t in 𝓝 t_star, 0 < (γ t).2 :=
        hγ_at_star.snd.eventually (Ioi_mem_nhds (hv_lo_pos.trans_le hOk_star.2.1))
      have h3 : ∀ᶠ t in 𝓝 t_star, (γ t).2 ^ 2 / 2 < 2 * innerE lp (γ t).1 m := by
        have hlt : (γ t_star).2 ^ 2 / 2 < 2 * innerE lp (γ t_star).1 m := by
          linarith [hOk_star.2.2.2.2, hE_star_pos]
        exact hθ_at_star.tendsto.eventually_lt ((continuousAt_const.mul hE_at_star).tendsto) hlt
      exact h1.and (h2.and h3)
    obtain ⟨η, hη_pos, hη_spec⟩ := Metric.eventually_nhds_iff.1 hev_win
    let δ' : ℝ := min (η / 2) (t_bad - t_star)
    have hδ'_pos : 0 < δ' := lt_min (half_pos hη_pos) (sub_pos.2 ht_star_lt_bad)
    have hδ'_spec : ∀ t ∈ Set.Icc t_star (t_star + δ'),
        z₁ / 2 < (γ t).1 ∧ 0 < (γ t).2 ∧ (γ t).2 ^ 2 / 2 < 2 * innerE lp (γ t).1 m := fun t ht => by
      refine hη_spec ?_
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
      have h1 : t - t_star ≤ η / 2 :=
        (sub_le_sub_right ht.2 t_star).trans (by rw [add_sub_cancel_left]; exact min_le_left _ _)
      linarith
    have h_sub_Icc : Set.Icc t_star (t_star + δ') ⊆ Set.Ioo (-δ_rad) ε_rad := fun t ht =>
      ⟨by linarith [ht.1, ht_star_ge0, hδ_rad],
        (ht.2.trans (by linarith [min_le_right (η / 2) (t_bad - t_star), ht_bad.2])).trans_lt hT_rad⟩
    have hz_der_win : ∀ t ∈ Set.Icc t_star (t_star + δ'), HasDerivAt (fun s => (γ s).1) (γ t).2 t := fun t ht => by
      have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t (hγ_ode_all t (h_sub_Icc ht))
      simpa [Function.comp_def, lienardRHS_eq_lp] using hd
    have hv_der_win : ∀ t ∈ Set.Icc t_star (t_star + δ'),
        HasDerivAt (fun s => (γ s).2) (lp.F (γ t).1 + σ_s * lp.G (γ t).1 * (γ t).2) t := fun t ht => by
      have hd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t (hγ_ode_all t (h_sub_Icc ht))
      simpa [Function.comp_def, lienardRHS_eq_lp] using hd
    have hθ_der_win : ∀ t ∈ Set.Icc t_star (t_star + δ'),
        HasDerivAt (fun s => (γ s).2 ^ 2 / 2) ((γ t).2 * (lp.F (γ t).1 + σ_s * lp.G (γ t).1 * (γ t).2)) t := fun t ht => by
      have hd := ((hv_der_win t ht).pow 2).div_const 2
      convert hd using 1; ring
    have hE_der_win : ∀ t ∈ Set.Icc t_star (t_star + δ'),
        HasDerivAt (fun s => innerE lp (γ s).1 m) (lp.F (γ t).1 * (γ t).2) t := fun t ht => by
      have hg : HasDerivAt (fun x => innerE lp x m) (lp.F (γ t).1) (γ t).1 :=
        hasDerivAt_innerE_Ioi lp hm_pos ((half_pos hz₁_pos).trans (hδ'_spec t ht).1)
      exact hg.comp t (hz_der_win t ht)
    have hz_win_mem : ∀ t ∈ Set.Icc t_star (t_star + δ'), (γ t).1 ∈ Set.Icc z₁ z₀ := fun t ht => by
      have hz_mono : MonotoneOn (fun s => (γ s).1) (Set.Icc t_star (t_star + δ')) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun s hs => (hz_der_win s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hz_der_win s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          fun s hs => by
            rw [interior_Icc] at hs
            have hmem : s ∈ Set.Icc t_star (t_star + δ') := ⟨hs.1.le, hs.2.le⟩
            rw [(hz_der_win s hmem).deriv]
            exact (hδ'_spec s hmem).2.1.le
      have hlo_z : z₁ ≤ (γ t).1 := hOk_star.1.1.trans (hz_mono ⟨le_rfl, by linarith⟩ ht ht.1)
      have hhi_z : (γ t).1 ≤ z₀ := hz_le_z₀ t
        ⟨ht_star_ge0.trans ht.1, ht.2.trans (by linarith [min_le_right (η / 2) (t_bad - t_star), ht_bad.2])⟩
      exact ⟨hlo_z, hhi_z⟩
    have h_win_cont : ContinuousOn (fun t => (γ t).2 ^ 2 / 2 - (1 / 2) * innerE lp (γ t).1 m)
        (Set.Icc t_star (t_star + δ')) := fun t ht =>
      ((hθ_der_win t ht).sub ((hE_der_win t ht).const_mul (1 / 2))).continuousAt.continuousWithinAt
    have h_win_lo : ∀ t ∈ Set.Icc t_star (t_star + δ'),
        (1 / 2) * innerE lp (γ t).1 m ≤ (γ t).2 ^ 2 / 2 := by
      have hres := nonneg_of_nonneg_init_and_zero_deriv_pos (by linarith : t_star ≤ t_star + δ')
        h_win_cont (sub_nonneg.2 hOk_star.2.2.2.1) fun t ht hφ0 => ?_
      · intro t ht; exact sub_nonneg.1 (hres t ht)
      · have ht_Icc : t ∈ Set.Icc t_star (t_star + δ') := ⟨ht.1, ht.2.le⟩
        have hv_pos : 0 < (γ t).2 := (hδ'_spec t ht_Icc).2.1
        have hzt_mem := hz_win_mem t ht_Icc
        have hzt_Ioc : (γ t).1 ∈ Set.Ioc a z₀ := ⟨ham.trans_le (hz₁_gt.le.trans hzt_mem.1), hzt_mem.2⟩
        have hEt_nn : 0 ≤ innerE lp (γ t).1 m := hE₁_pos.le.trans (hE_ge_E₁ _ hzt_mem)
        have hv_le : (γ t).2 ≤ Real.sqrt (2 * innerE lp (γ t).1 m) :=
          Real.le_sqrt_of_sq_le (by linarith [hφ0, hEt_nn])
        have hG_sqrt := abs_G_mul_sqrt_innerE_le lp hcF_pos hCF_pos ha_nn ham
          (hz₁_gt.le.trans hzt_mem.1) hzt_mem.2 (hF_lo _ hzt_Ioc) (hG_bd _ hzt_Ioc)
          (hE_hi m _ ham.le (hz₁_gt.le.trans hzt_mem.1) hzt_mem.2)
        have hGv_le : |lp.G (γ t).1| * (γ t).2 ≤ C_g * e * lp.F (γ t).1 :=
          (mul_le_mul_of_nonneg_left hv_le (abs_nonneg _)).trans hG_sqrt
        have hFt_pos : 0 < lp.F (γ t).1 := hF_pos_Icc _ ⟨hz₁_gt.le.trans hzt_mem.1, hzt_mem.2⟩
        have hσ_abs : |σ_s * lp.G (γ t).1 * (γ t).2| ≤ |lp.G (γ t).1| * (γ t).2 := by
          have hs1 : |σ_s| = 1 := by rcases hσs with rfl | rfl <;> norm_num
          rw [abs_mul, abs_mul, hs1, one_mul, abs_of_pos hv_pos]
        have he_nn : 0 ≤ e := by
          have hω : 0 < omega lp m :=
            Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg lp.hσ_pos (Real.rpow_nonneg hm_pos.le lp.k))
          exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hG_bd m ⟨ham, hmz₀.le⟩)) hω
        have hCge_le : C_g * e ≤ 1 / 4 := by dsimp [C_g]; linarith [he_small]
        have hderiv_pos : 0 < (γ t).2 * ((1 / 2) * lp.F (γ t).1 + σ_s * lp.G (γ t).1 * (γ t).2) := by
          have hgap : C_g * e * lp.F (γ t).1 ≤ (1 / 4) * lp.F (γ t).1 :=
            mul_le_mul_of_nonneg_right hCge_le hFt_pos.le
          exact mul_pos hv_pos (by linarith [(abs_le.1 hσ_abs).1, hGv_le, hgap, hFt_pos])
        refine ⟨_, hderiv_pos, ?_⟩
        have hd := (hθ_der_win t ht_Icc).sub ((hE_der_win t ht_Icc).const_mul (1 / 2))
        convert hd using 1; ring
    have h_win_cont2 : ContinuousOn (fun t => (3 / 2) * innerE lp (γ t).1 m - (γ t).2 ^ 2 / 2)
        (Set.Icc t_star (t_star + δ')) := fun t ht =>
      (((hE_der_win t ht).const_mul (3 / 2)).sub (hθ_der_win t ht)).continuousAt.continuousWithinAt
    have h_win_hi : ∀ t ∈ Set.Icc t_star (t_star + δ'),
        (γ t).2 ^ 2 / 2 ≤ (3 / 2) * innerE lp (γ t).1 m := by
      have hres := nonneg_of_nonneg_init_and_zero_deriv_pos (by linarith : t_star ≤ t_star + δ')
        h_win_cont2 (sub_nonneg.2 hOk_star.2.2.2.2) fun t ht hφ0 => ?_
      · intro t ht; exact sub_nonneg.1 (hres t ht)
      · have ht_Icc : t ∈ Set.Icc t_star (t_star + δ') := ⟨ht.1, ht.2.le⟩
        have hv_pos : 0 < (γ t).2 := (hδ'_spec t ht_Icc).2.1
        have hzt_mem := hz_win_mem t ht_Icc
        have hzt_Ioc : (γ t).1 ∈ Set.Ioc a z₀ := ⟨ham.trans_le (hz₁_gt.le.trans hzt_mem.1), hzt_mem.2⟩
        have hEt_nn : 0 ≤ innerE lp (γ t).1 m := hE₁_pos.le.trans (hE_ge_E₁ _ hzt_mem)
        have hv_le : (γ t).2 ≤ Real.sqrt 2 * Real.sqrt (2 * innerE lp (γ t).1 m) := by
          have h4E : (γ t).2 ^ 2 ≤ 2 * (2 * innerE lp (γ t).1 m) := by linarith [hφ0, hEt_nn]
          calc (γ t).2 ≤ Real.sqrt (2 * (2 * innerE lp (γ t).1 m)) := Real.le_sqrt_of_sq_le h4E
            _ = Real.sqrt 2 * Real.sqrt (2 * innerE lp (γ t).1 m) := Real.sqrt_mul (by norm_num) _
        have hG_sqrt := abs_G_mul_sqrt_innerE_le lp hcF_pos hCF_pos ha_nn ham
          (hz₁_gt.le.trans hzt_mem.1) hzt_mem.2 (hF_lo _ hzt_Ioc) (hG_bd _ hzt_Ioc)
          (hE_hi m _ ham.le (hz₁_gt.le.trans hzt_mem.1) hzt_mem.2)
        have hGv_le : |lp.G (γ t).1| * (γ t).2 ≤ 2 * C_g * e * lp.F (γ t).1 := by
          have he_nn : 0 ≤ e := by
            have hω : 0 < omega lp m :=
              Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg lp.hσ_pos (Real.rpow_nonneg hm_pos.le lp.k))
            exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hG_bd m ⟨ham, hmz₀.le⟩)) hω
          have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
          have hFt_nn : 0 ≤ lp.F (γ t).1 := (hF_pos_Icc _ ⟨hz₁_gt.le.trans hzt_mem.1, hzt_mem.2⟩).le
          calc |lp.G (γ t).1| * (γ t).2
              ≤ |lp.G (γ t).1| * (Real.sqrt 2 * Real.sqrt (2 * innerE lp (γ t).1 m)) :=
                mul_le_mul_of_nonneg_left hv_le (abs_nonneg _)
            _ = Real.sqrt 2 * (|lp.G (γ t).1| * Real.sqrt (2 * innerE lp (γ t).1 m)) := by ring
            _ ≤ Real.sqrt 2 * (C_g * e * lp.F (γ t).1) := mul_le_mul_of_nonneg_left hG_sqrt (Real.sqrt_nonneg _)
            _ ≤ 2 * (C_g * e * lp.F (γ t).1) := mul_le_mul_of_nonneg_right hs2 (mul_nonneg (mul_nonneg hCg_pos.le he_nn) hFt_nn)
            _ = 2 * C_g * e * lp.F (γ t).1 := by ring
        have hFt_pos : 0 < lp.F (γ t).1 := hF_pos_Icc _ ⟨hz₁_gt.le.trans hzt_mem.1, hzt_mem.2⟩
        have hσ_abs : |σ_s * lp.G (γ t).1 * (γ t).2| ≤ |lp.G (γ t).1| * (γ t).2 := by
          have hs1 : |σ_s| = 1 := by rcases hσs with rfl | rfl <;> norm_num
          rw [abs_mul, abs_mul, hs1, one_mul, abs_of_pos hv_pos]
        have hCge2_le : 2 * C_g * e ≤ 1 / 3 := by dsimp [C_g]; linarith [he_small]
        have hderiv_pos : 0 < (γ t).2 * ((1 / 2) * lp.F (γ t).1 - σ_s * lp.G (γ t).1 * (γ t).2) := by
          have hgap : 2 * C_g * e * lp.F (γ t).1 ≤ (1 / 3) * lp.F (γ t).1 :=
            mul_le_mul_of_nonneg_right hCge2_le hFt_pos.le
          exact mul_pos hv_pos (by linarith [(abs_le.1 hσ_abs).2, hGv_le, hgap, hFt_pos])
        refine ⟨_, hderiv_pos, ?_⟩
        have hd := ((hE_der_win t ht_Icc).const_mul (3 / 2)).sub (hθ_der_win t ht_Icc)
        convert hd using 1; ring
    have h_win_ok : ∀ t ∈ Set.Icc t_star (t_star + δ'), Ok t := fun t ht => by
      have hzt := hz_win_mem t ht
      have hlo := h_win_lo t ht
      have hhi := h_win_hi t ht
      have hv_pos := (hδ'_spec t ht).2.1
      have hv_ge : v_lo ≤ (γ t).2 := by
        have h1 : v_lo ^ 2 ≤ (γ t).2 ^ 2 := by rw [hv_lo_def, Real.sq_sqrt hE₁_pos.le]; linarith [hlo, hE_ge_E₁ _ hzt]
        nlinarith [hv_lo_pos, hv_pos]
      have hv_le : (γ t).2 ≤ V_bd := by
        have hsq : (γ t).2 ^ 2 ≤ 4 * innerE lp z₀ m + 1 := by linarith [hhi, hE_le_Ez₀ _ hzt, hEz₀_nn]
        calc (γ t).2 ≤ Real.sqrt (4 * innerE lp z₀ m + 1) := Real.le_sqrt_of_sq_le hsq
          _ ≤ V_bd := by rw [hV_def]; linarith
      exact ⟨hzt, hv_ge, hv_le, hlo, hhi⟩
    have h_in_pref : t_star + δ' ∈ S_pref := by
      refine ⟨⟨by linarith [ht_star_ge0, hδ'_pos], by linarith [min_le_right (η / 2) (t_bad - t_star)]⟩, fun s hs => ?_⟩
      rcases lt_or_ge s t_star with hlt | hge
      · exact h_before s ⟨hs.1, hlt⟩
      · exact h_win_ok s ⟨hge, hs.2⟩
    linarith [le_csSup hSpref_bdd h_in_pref, hδ'_pos]
  have hV_pos : 0 < V_bd := by rw [hV_def]; positivity
  intro t ht
  have hok := hOk_all t ht
  exact ⟨⟨hok.1, by linarith [hv_lo_pos, hok.2.1, hV_pos], hok.2.2.1⟩, hv_lo_pos.trans_le hok.2.1,
    hok.2.2.2.1, hok.2.2.2.2⟩

theorem exists_inner_branch (lp : LienardParams) {σ_s c_F C_F e a m z₀ : ℝ}
    (hσs : σ_s = 1 ∨ σ_s = -1) (hcF_pos : 0 < c_F) (hCF_pos : 0 < C_F)
    (ha_nn : 0 ≤ a) (ham : a < m) (hmz₀ : m < z₀)
    (he_small : 3 * (16 * Real.sqrt (2 * C_F) / c_F) * e ≤ 1 / 2)
    (hF_lo : ∀ z ∈ Set.Ioc a z₀, (c_F / 16) * (z - a) * (lp.σ + z ^ lp.k) ≤ lp.F z)
    (hG_bd : ∀ z ∈ Set.Ioc a z₀, |lp.G z| ≤ e * omega lp z)
    (hE_hi : ∀ m' z', a ≤ m' → m' ≤ z' → z' ≤ z₀ →
      innerE lp z' m' ≤ C_F * (z' - m') * (z' - a) * (lp.σ + z' ^ lp.k)) :
    ∃ T δ : ℝ, ∃ γ : ℝ → ℝ × ℝ,
      0 < T ∧ 0 < δ ∧ γ 0 = (m, 0) ∧ (γ T).1 = z₀ ∧
      (∀ t ∈ Set.Ioo (-δ) (T + δ),
        HasDerivAt γ (lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), γ t)) t) ∧
      (∀ t ∈ Set.Ioc 0 T, 0 < (γ t).2 ∧ (γ t).1 ∈ Set.Ioc m z₀) ∧
      (1 / 2) * innerE lp z₀ m ≤ (γ T).2 ^ 2 / 2 ∧
      (γ T).2 ^ 2 / 2 ≤ (3 / 2) * innerE lp z₀ m := by
  let f : ℝ × ℝ → ℝ × ℝ := fun q => lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), q)
  have hf_cd : ContDiffOn ℝ 1 f {q | 0 < q.1} :=
    (lienardRHS_contDiffOn.of_le (by simp)).comp
      ((contDiffOn_const.prodMk contDiffOn_id : ContDiffOn ℝ 1
        (fun q : ℝ × ℝ => ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), q)) {q | 0 < q.1}))
      (fun q hq => hq)
  have hF_pos_Icc : ∀ z ∈ Set.Icc m z₀, 0 < lp.F z := fun z hz => by
    have hz_pos : 0 < z := ha_nn.trans_lt (ham.trans_le hz.1)
    have h1 : 0 < (c_F / 16) * (z - a) * (lp.σ + z ^ lp.k) :=
      mul_pos (mul_pos (div_pos hcF_pos (by norm_num)) (sub_pos.2 (ham.trans_le hz.1)))
        (add_pos_of_pos_of_nonneg lp.hσ_pos (Real.rpow_nonneg hz_pos.le _))
    exact h1.trans_le (hF_lo z ⟨ham.trans_le hz.1, hz.2⟩)
  have hm_pos : 0 < m := ha_nn.trans_lt ham
  have hEz₀_nn : 0 ≤ innerE lp z₀ m :=
    intervalIntegral.integral_nonneg hmz₀.le fun x hx => (hF_pos_Icc x hx).le
  let V_bd : ℝ := 1 + Real.sqrt (4 * innerE lp z₀ m + 1)
  have hV_pos : 0 < V_bd := by positivity
  obtain ⟨ε₀, hε₀_pos, hbox₀⟩ := exists_local_box_ode hf_cd (z_lo := m / 2) (z_hi := z₀)
    (half_pos hm_pos) (by linarith [hm_pos, hmz₀]) hV_pos
  obtain ⟨γ₀, hγ₀_0, hγ₀_ode⟩ := hbox₀ (m, 0) ⟨⟨by linarith, hmz₀.le⟩, ⟨by linarith, hV_pos.le⟩⟩
  have hFm_pos : 0 < lp.F m := hF_pos_Icc m ⟨le_rfl, hmz₀.le⟩
  have hev_z : ∀ᶠ t in 𝓝 (0 : ℝ), (γ₀ t).1 < z₀ ∧ m / 2 < (γ₀ t).1 := by
    have hmem_oo : Set.Ioo (m / 2) z₀ ∈ 𝓝 (γ₀ 0).1 :=
      isOpen_Ioo.mem_nhds (by rw [hγ₀_0]; exact ⟨half_lt_self hm_pos, hmz₀⟩)
    exact ((hγ₀_ode 0 ⟨neg_lt_zero.2 hε₀_pos, hε₀_pos⟩).continuousAt.fst.eventually hmem_oo).mono
      fun x hx => ⟨hx.2, hx.1⟩
  have hev_vder : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (f (γ₀ t)).2 ∧ (γ₀ t).2 < V_bd := by
    have hcont_f : ContinuousAt (fun t => f (γ₀ t)) 0 := by
      have hmem_open : ({q : ℝ × ℝ | 0 < q.1} : Set (ℝ × ℝ)) ∈ 𝓝 (m, 0) :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds hm_pos
      have hf_at : ContinuousAt f (γ₀ 0) := by
        rw [hγ₀_0]; exact hf_cd.continuousOn.continuousAt hmem_open
      exact hf_at.comp (hγ₀_ode 0 ⟨neg_lt_zero.2 hε₀_pos, hε₀_pos⟩).continuousAt
    have h1 := hcont_f.snd.eventually (Ioi_mem_nhds (by simpa [f, hγ₀_0, lienardRHS_eq_lp] using hFm_pos))
    have h2 := (hγ₀_ode 0 ⟨neg_lt_zero.2 hε₀_pos, hε₀_pos⟩).continuousAt.snd.eventually
      (Iio_mem_nhds (show (γ₀ 0).2 < V_bd by rw [hγ₀_0]; exact hV_pos))
    exact h1.and h2
  obtain ⟨τ₁, hτ₁_pos, hτ₁_lt_ε, hτ₁_spec⟩ :
      ∃ τ₁, 0 < τ₁ ∧ τ₁ < ε₀ ∧
        ∀ t ∈ Set.Icc 0 τ₁, (γ₀ t).1 < z₀ ∧ m / 2 < (γ₀ t).1 ∧ 0 < (f (γ₀ t)).2 ∧ (γ₀ t).2 < V_bd := by
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.eventually_nhds_iff.1 (hev_z.and hev_vder)
    let τ₁ := min (ε₀ / 2) (η / 2)
    have hτ₁_p : 0 < τ₁ := lt_min (half_pos hε₀_pos) (half_pos hη_pos)
    refine ⟨τ₁, hτ₁_p, (min_le_left _ _).trans_lt (half_lt_self hε₀_pos), fun t ht => ?_⟩
    have ht_dist : dist t 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη_pos))
    have h := hη_sub ht_dist
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  have hγ₀_vpos : ∀ t ∈ Set.Ioc 0 τ₁, 0 < (γ₀ t).2 := fun t ht => by
    have hv_mono : StrictMonoOn (fun s => (γ₀ s).2) (Set.Icc 0 t) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 t)
        (fun s hs => (hγ₀_ode s ⟨by linarith [hs.1, hε₀_pos],
          by linarith [hs.2, ht.2, hτ₁_lt_ε]⟩).continuousAt.snd.continuousWithinAt)
        fun s hs => by
          rw [interior_Icc] at hs
          have hode := hγ₀_ode s ⟨by linarith [hs.1, hε₀_pos], by linarith [hs.2, ht.2, hτ₁_lt_ε]⟩
          have hd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ₀ s)).comp_hasDerivAt s hode
          have hd' : deriv (fun u => (γ₀ u).2) s = (f (γ₀ s)).2 := hd.deriv
          rw [hd']
          exact (hτ₁_spec s ⟨hs.1.le, hs.2.le.trans ht.2⟩).2.2.1
    simpa [hγ₀_0] using hv_mono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
  have hγ₀_zgt : ∀ t ∈ Set.Ioc 0 τ₁, m < (γ₀ t).1 := fun t ht => by
    have hz_mono : StrictMonoOn (fun s => (γ₀ s).1) (Set.Icc 0 t) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 t)
        (fun s hs => (hγ₀_ode s ⟨by linarith [hs.1, hε₀_pos],
          by linarith [hs.2, ht.2, hτ₁_lt_ε]⟩).continuousAt.fst.continuousWithinAt)
        fun s hs => by
          rw [interior_Icc] at hs
          have hode := hγ₀_ode s ⟨by linarith [hs.1, hε₀_pos], by linarith [hs.2, ht.2, hτ₁_lt_ε]⟩
          have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ₀ s)).comp_hasDerivAt s hode
          have hd' : deriv (fun u => (γ₀ u).1) s = (γ₀ s).2 := by
            simpa [Function.comp_def, f, lienardRHS_eq_lp] using hd.deriv
          rw [hd']
          exact hγ₀_vpos s ⟨hs.1, hs.2.le.trans ht.2⟩
    simpa [hγ₀_0] using hz_mono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
  have hγ₀_mem_Icc : ∀ t ∈ Set.Icc 0 τ₁, (γ₀ t).1 ∈ Set.Icc m z₀ ∧ 0 ≤ (γ₀ t).2 := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_p
    · simp [hγ₀_0, hmz₀.le]
    · exact ⟨⟨(hγ₀_zgt t ⟨ht_p, ht.2⟩).le, (hτ₁_spec t ht).1.le⟩, (hγ₀_vpos t ⟨ht_p, ht.2⟩).le⟩
  have hγ₀_ode_Icc : ∀ t ∈ Set.Icc 0 τ₁, HasDerivAt γ₀ (f (γ₀ t)) t := fun t ht =>
    hγ₀_ode t ⟨by linarith [ht.1], ht.2.trans_lt hτ₁_lt_ε⟩
  have hbar₀ := inner_energy_barrier lp hσs hcF_pos hCF_pos ha_nn ham hmz₀ hτ₁_pos.le he_small
    (fun z hz => hF_lo z ⟨ham.trans_le hz.1, hz.2⟩) (fun z hz => hG_bd z ⟨ham.trans_le hz.1, hz.2⟩)
    (fun z hz => hE_hi m z ham.le hz.1 hz.2) hγ₀_0 hγ₀_mem_Icc hγ₀_vpos hγ₀_ode_Icc
  let z₁ : ℝ := (γ₀ τ₁).1
  let v₁ : ℝ := (γ₀ τ₁).2
  have hz₁_gt : m < z₁ := hγ₀_zgt τ₁ ⟨hτ₁_pos, le_rfl⟩
  have hz₁_lt : z₁ < z₀ := (hτ₁_spec τ₁ ⟨hτ₁_pos.le, le_rfl⟩).1
  have hv₁_pos : 0 < v₁ := hγ₀_vpos τ₁ ⟨hτ₁_pos, le_rfl⟩
  have hz₁_pos : 0 < z₁ := hm_pos.trans hz₁_gt
  let E₁ : ℝ := innerE lp z₁ m
  have hE₁_pos : 0 < E₁ := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((lp.contDiffOn_F_G.1.continuousOn.mono fun x (hx : x ∈ Set.Icc m z₁) =>
      hm_pos.trans_le hx.1).intervalIntegrable_of_Icc hz₁_gt.le)
    (fun x hx => hF_pos_Icc x ⟨hx.1.le, (hx.2.trans hz₁_lt).le⟩) hz₁_gt
  let v_lo : ℝ := Real.sqrt E₁
  have hv_lo_pos : 0 < v_lo := Real.sqrt_pos.2 hE₁_pos
  have hv₁_lo_E : (1 / 2) * E₁ ≤ v₁ ^ 2 / 2 := by
    nlinarith [(hbar₀ τ₁ ⟨hτ₁_pos.le, le_rfl⟩).1, he_small, hE₁_pos]
  have hv₁_hi_E : v₁ ^ 2 / 2 ≤ (3 / 2) * E₁ := by
    nlinarith [(hbar₀ τ₁ ⟨hτ₁_pos.le, le_rfl⟩).2, he_small, hE₁_pos]
  have hE₁_le_Ez₀ : E₁ ≤ innerE lp z₀ m := by
    have hi1 : IntervalIntegrable lp.F volume m z₁ :=
      (lp.contDiffOn_F_G.1.continuousOn.mono fun x (hx : x ∈ Set.Icc m z₁) =>
        hm_pos.trans_le hx.1).intervalIntegrable_of_Icc hz₁_gt.le
    have hi2 : IntervalIntegrable lp.F volume z₁ z₀ :=
      (lp.contDiffOn_F_G.1.continuousOn.mono fun x (hx : x ∈ Set.Icc z₁ z₀) =>
        hz₁_pos.trans_le hx.1).intervalIntegrable_of_Icc hz₁_lt.le
    have hs := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hnn : 0 ≤ ∫ x in z₁..z₀, lp.F x :=
      intervalIntegral.integral_nonneg hz₁_lt.le fun x hx => (hF_pos_Icc x ⟨hz₁_gt.le.trans hx.1, hx.2⟩).le
    dsimp [E₁, innerE]; linarith
  have hv₁_le : v₁ ≤ V_bd := by
    have hsq : v₁ ^ 2 ≤ 4 * innerE lp z₀ m + 1 := by linarith [hv₁_hi_E, hE₁_le_Ez₀, hE₁_pos]
    calc v₁ ≤ Real.sqrt (4 * innerE lp z₀ m + 1) := Real.le_sqrt_of_sq_le hsq
      _ ≤ V_bd := by dsimp [V_bd]; linarith
  let Stay : ℝ × ℝ → Prop := fun q =>
    q.1 < z₀ ∧ 0 < q.2 ∧ (1 / 2) * innerE lp q.1 m ≤ q.2 ^ 2 / 2 ∧ q.2 ^ 2 / 2 ≤ (3 / 2) * innerE lp q.1 m
  let Done : ℝ × ℝ → Prop := fun q =>
    q.1 = z₀ ∧ 0 < q.2 ∧ (1 / 2) * innerE lp q.1 m ≤ q.2 ^ 2 / 2 ∧ q.2 ^ 2 / 2 ≤ (3 / 2) * innerE lp q.1 m
  let hinv_call := fun (T_end δ_rad ε_rad : ℝ) (γ : ℝ → ℝ × ℝ)
      (hT : 0 ≤ T_end) (hδ : 0 < δ_rad) (hrad : T_end < ε_rad)
      (hS0 : Stay (γ 0)) (hq0 : (γ 0).1 ∈ Set.Icc z₁ z₀)
      (hzle : ∀ t ∈ Set.Icc 0 T_end, (γ t).1 ≤ z₀)
      (hode : ∀ t ∈ Set.Ioo (-δ_rad) ε_rad, HasDerivAt γ (f (γ t)) t) =>
    inner_box_invariant lp hσs hcF_pos hCF_pos ha_nn ham hz₁_gt hz₁_lt he_small rfl hE₁_pos rfl rfl
      hF_lo hG_bd hE_hi hT hδ hrad hS0 hq0 hzle hode
  have hexit := exists_box_ode_exit hf_cd hz₁_pos hz₁_lt.le hV_pos (Stay := Stay) (Done := Done)
    (fun δ hδ_pos => by
      let N_max : ℕ := Nat.ceil ((z₀ - z₁) / (δ * v_lo)) + 1
      refine ⟨N_max, ?_, ?_⟩
      · intro n γ hstay hode
        by_contra hn
        have hn_gt : N_max < n := Nat.lt_of_not_ge hn
        have h1_le_N : 1 ≤ N_max := Nat.le_add_left 1 _
        have hn_ge2 : 2 ≤ n := by omega
        have hlo_t : δ / 2 < (n : ℝ) * δ - δ / 2 := by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
          nlinarith [hδ_pos]
        have hsub_oo : Set.Icc (δ / 2) ((n : ℝ) * δ - δ / 2) ⊆ Set.Ioo 0 ((n : ℝ) * δ) := fun t ht =>
          ⟨by linarith [ht.1, hδ_pos], by linarith [ht.2, hδ_pos]⟩
        have hcont_z : ContinuousOn (fun t => (γ t).1) (Set.Icc (δ / 2) ((n : ℝ) * δ - δ / 2)) := fun t ht =>
          (hode t (hsub_oo ht)).continuousAt.fst.continuousWithinAt
        have hder_z : ∀ t ∈ Set.Ioo (δ / 2) ((n : ℝ) * δ - δ / 2), HasDerivAt (fun s => (γ s).1) (γ t).2 t := fun t ht => by
          have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t
            (hode t (hsub_oo ⟨ht.1.le, ht.2.le⟩))
          simpa [Function.comp_def, f, lienardRHS_eq_lp] using hd
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t => (γ t).1) (fun t => (γ t).2)
          hlo_t hcont_z hder_z
        have hc_Icc : c ∈ Set.Icc 0 ((n : ℝ) * δ) :=
          ⟨by linarith [hc_mem.1, hδ_pos], by linarith [hc_mem.2, hδ_pos]⟩
        have hc_stay := (hstay c hc_Icc).2
        have hc_box := (hstay c hc_Icc).1
        have hE_ge_c : E₁ ≤ innerE lp (γ c).1 m := by
          have hi1 : IntervalIntegrable lp.F volume m z₁ :=
            (lp.contDiffOn_F_G.1.continuousOn.mono fun x (hx : x ∈ Set.Icc m z₁) =>
              hm_pos.trans_le hx.1).intervalIntegrable_of_Icc hz₁_gt.le
          have hi2 : IntervalIntegrable lp.F volume z₁ (γ c).1 :=
            (lp.contDiffOn_F_G.1.continuousOn.mono fun x (hx : x ∈ Set.Icc z₁ (γ c).1) =>
              hz₁_pos.trans_le hx.1).intervalIntegrable_of_Icc hc_box.1.1
          have hs := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
          have hnn : 0 ≤ ∫ x in z₁..(γ c).1, lp.F x :=
            intervalIntegral.integral_nonneg hc_box.1.1 fun x hx => (hF_pos_Icc x ⟨hz₁_gt.le.trans hx.1, hx.2.trans hc_box.1.2⟩).le
          dsimp [E₁, innerE]; linarith
        have hv_c_ge : v_lo ≤ (γ c).2 := by
          have h1 : v_lo ^ 2 ≤ (γ c).2 ^ 2 := by rw [Real.sq_sqrt hE₁_pos.le]; linarith [hc_stay.2.2.1, hE_ge_c]
          nlinarith [hv_lo_pos, hc_stay.2.1]
        have hlen : ((n : ℝ) * δ - δ / 2) - δ / 2 = ((n : ℝ) - 1) * δ := by ring
        have hdiff_gt : 0 < ((n : ℝ) - 1) * δ := by linarith
        rw [show (n : ℝ) * δ - δ / 2 - δ / 2 = ((n : ℝ) - 1) * δ from hlen, eq_div_iff hdiff_gt.ne'] at hc_eq
        have hlo_box := (hstay (δ / 2) ⟨by linarith, by linarith⟩).1.1.1
        have hhi_box := (hstay ((n : ℝ) * δ - δ / 2) ⟨by linarith, by linarith⟩).1.1.2
        have hmul_le : v_lo * (((n : ℝ) - 1) * δ) ≤ z₀ - z₁ := by
          calc v_lo * (((n : ℝ) - 1) * δ)
              ≤ (γ c).2 * (((n : ℝ) - 1) * δ) :=
                mul_le_mul_of_nonneg_right hv_c_ge hdiff_gt.le
            _ = (γ ((n : ℝ) * δ - δ / 2)).1 - (γ (δ / 2)).1 := hc_eq
            _ ≤ z₀ - z₁ := by linarith
        have hceil := Nat.le_ceil ((z₀ - z₁) / (δ * v_lo))
        have hdiv_le : (n : ℝ) - 1 ≤ (z₀ - z₁) / (δ * v_lo) := by
          rw [le_div_iff₀ (mul_pos hδ_pos hv_lo_pos)]
          linarith [hmul_le]
        have hn_le_ceil : n - 1 ≤ Nat.ceil ((z₀ - z₁) / (δ * v_lo)) := by
          rw [← @Nat.cast_le ℝ]; push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; exact hdiv_le.trans hceil
        dsimp [N_max] at hn_gt; omega
      · intro p hp hStay γ hγ0 hγ_ode
        have h2δ_gt : δ < 2 * δ := lt_two_mul_self hδ_pos
        have h2δ_pos : 0 < 2 * δ := mul_pos two_pos hδ_pos
        have hsub_oo : Set.Icc 0 δ ⊆ Set.Ioo (-(2 * δ)) (2 * δ) := fun t ht =>
          ⟨lt_of_lt_of_le (neg_lt_zero.2 h2δ_pos) ht.1, lt_of_le_of_lt ht.2 h2δ_gt⟩
        by_cases hhit : ∃ t ∈ Set.Icc 0 δ, z₀ ≤ (γ t).1
        · right
          let S_hit : Set ℝ := Set.Icc 0 δ ∩ (fun t => (γ t).1) ⁻¹' Set.Ici z₀
          have hS_closed : IsClosed S_hit :=
            ContinuousOn.preimage_isClosed_of_isClosed
              (fun t ht => (hγ_ode t (hsub_oo ht)).continuousAt.fst.continuousWithinAt)
              isClosed_Icc isClosed_Ici
          have hS_comp : IsCompact S_hit :=
            IsCompact.of_isClosed_subset isCompact_Icc hS_closed Set.inter_subset_left
          obtain ⟨t_hit, ht_hit_S, ht_hit_min⟩ :=
            hS_comp.exists_isMinOn (by obtain ⟨t, ht1, ht2⟩ := hhit; exact ⟨t, ht1, ht2⟩) continuous_id.continuousOn
          have ht_hit_pos : 0 < t_hit := by
            refine lt_of_le_of_ne ht_hit_S.1.1 ?_
            intro h0
            have h0_mem : (γ 0).1 ∈ Set.Ici z₀ := by
              have hs := ht_hit_S.2; rwa [h0]
            rw [hγ0] at h0_mem; exact (not_le.2 hStay.1) h0_mem
          have hz_le_on : ∀ t ∈ Set.Icc 0 t_hit, (γ t).1 ≤ z₀ := fun t ht => by
            rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · by_contra hgt; push Not at hgt
              have hcont_t : ContinuousWithinAt (fun s => (γ s).1) (Set.Icc 0 δ) t :=
                (hγ_ode t (hsub_oo ⟨ht.1, ht_hit_S.1.2⟩)).continuousAt.fst.continuousWithinAt
              have hmem := hcont_t.eventually (Ioi_mem_nhds hgt)
              have hleft : ∀ᶠ s in 𝓝[<] t, s ∈ Set.Icc 0 δ := by
                filter_upwards [Ioo_mem_nhdsLT ht_hit_pos] with s hs
                exact ⟨hs.1.le, hs.2.le.trans ht_hit_S.1.2⟩
              have hboth : ∀ᶠ s in 𝓝[<] t, s ∈ S_hit := by
                have h1 : 𝓝[<] t ≤ 𝓝[Set.Icc 0 δ] t := nhdsWithin_le_iff.2 hleft
                filter_upwards [hleft, h1 hmem] with s hs1 hs2
                exact ⟨hs1, hs2.le⟩
              obtain ⟨s, hs_in, hs_lt⟩ := (hboth.and self_mem_nhdsWithin).exists
              exact not_lt_of_ge (ht_hit_min hs_in) hs_lt
            · by_contra hgt; push Not at hgt
              exact not_lt_of_ge (ht_hit_min ⟨⟨ht.1, hlt.le.trans ht_hit_S.1.2⟩, hgt.le⟩) hlt
          have hzt_eq : (γ t_hit).1 = z₀ := le_antisymm (hz_le_on t_hit ⟨ht_hit_pos.le, le_rfl⟩) ht_hit_S.2
          have hinv := hinv_call t_hit (2 * δ) (2 * δ) γ ht_hit_pos.le h2δ_pos
            (lt_of_le_of_lt ht_hit_S.1.2 h2δ_gt)
            (by rw [hγ0]; exact hStay) (by rw [hγ0]; exact hp.1) hz_le_on hγ_ode
          exact ⟨t_hit, ht_hit_S.1, fun s hs => (hinv s hs).1, hzt_eq, (hinv t_hit ⟨ht_hit_pos.le, le_rfl⟩).2⟩
        · left
          push Not at hhit
          have hinv := hinv_call δ (2 * δ) (2 * δ) γ hδ_pos.le h2δ_pos h2δ_gt
            (by rw [hγ0]; exact hStay) (by rw [hγ0]; exact hp.1)
            (fun t ht => (hhit t ht).le) hγ_ode
          exact fun t ht => ⟨(hinv t ht).1, hhit t ht, (hinv t ht).2⟩)
    (p₀ := (z₁, v₁)) ⟨⟨le_rfl, hz₁_lt.le⟩, ⟨by linarith [hv₁_pos, hv₁_le], hv₁_le⟩⟩
    ⟨hz₁_lt, hv₁_pos, hv₁_lo_E, hv₁_hi_E⟩
  obtain ⟨T₂, δ₂, γ₂, hT₂_nn, hδ₂_pos, hγ₂_0, hγ₂_ode, hγ₂_box, hγ₂_done⟩ := hexit
  have hinv₂ := hinv_call T₂ δ₂ (T₂ + δ₂) γ₂ hT₂_nn hδ₂_pos (by linarith)
    (by rw [hγ₂_0]; exact ⟨hz₁_lt, hv₁_pos, hv₁_lo_E, hv₁_hi_E⟩)
    (by rw [hγ₂_0]; exact ⟨le_rfl, hz₁_lt.le⟩)
    (fun t ht => (hγ₂_box t ht).1.2) hγ₂_ode
  let δ_g : ℝ := min (ε₀ - τ₁) δ₂
  have hδg_pos : 0 < δ_g := lt_min (sub_pos.2 hτ₁_lt_ε) hδ₂_pos
  let a_g : ℝ := -(min ε₀ δ_g)
  have hag_neg : a_g < 0 := neg_lt_zero.2 (lt_min hε₀_pos hδg_pos)
  have hγ₀_glue : ∀ t ∈ Set.Ioo a_g (τ₁ + δ_g), HasDerivAt γ₀ (f (γ₀ t)) t := fun t ht =>
    hγ₀_ode t ⟨by linarith [ht.1, min_le_left ε₀ δ_g], by linarith [ht.2, min_le_left (ε₀ - τ₁) δ₂]⟩
  have hγ₂_glue : ∀ t ∈ Set.Ioo (-δ_g) (T₂ + δ₂), HasDerivAt γ₂ (f (γ₂ t)) t := fun t ht =>
    hγ₂_ode t ⟨by linarith [ht.1, min_le_right (ε₀ - τ₁) δ₂], ht.2⟩
  obtain ⟨hgl_1, hgl_2, hgl_ode⟩ := glue_ode_interval hag_neg hτ₁_pos.le hδg_pos (by linarith : 0 < T₂ + δ₂)
    hγ₀_glue hγ₂_glue (by simpa [z₁, v₁] using hγ₂_0)
  let γ := fun t => if t ≤ τ₁ then γ₀ t else γ₂ (t - τ₁)
  let T := τ₁ + T₂
  let δ_out := min ε₀ δ_g
  have hT_pos : 0 < T := by linarith
  have hδout_pos : 0 < δ_out := lt_min hε₀_pos hδg_pos
  have hγT_eq : γ T = γ₂ T₂ := hgl_2 T₂ ⟨hT₂_nn, by linarith⟩
  refine ⟨T, δ_out, γ, hT_pos, hδout_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hgl_1 0 ⟨hag_neg.le, hτ₁_pos.le⟩).trans hγ₀_0
  · rw [hγT_eq]; exact hγ₂_done.1
  · intro t ht
    exact hgl_ode t ⟨by linarith [ht.1], by linarith [ht.2, min_le_right ε₀ δ_g, min_le_right (ε₀ - τ₁) δ₂]⟩
  · intro t ht
    rcases le_or_gt t τ₁ with htle | htgt
    · have h_eq : γ t = γ₀ t := hgl_1 t ⟨by linarith [ht.1, hag_neg], htle⟩
      rw [h_eq]
      exact ⟨hγ₀_vpos t ⟨ht.1, htle⟩, hγ₀_zgt t ⟨ht.1, htle⟩, (hτ₁_spec t ⟨ht.1.le, htle⟩).1.le⟩
    · have hs_nn : 0 ≤ t - τ₁ := sub_nonneg.2 htgt.le
      have hs_le : t - τ₁ ≤ T₂ := by linarith [ht.2]
      have h_eq : γ t = γ₂ (t - τ₁) := by
        have h := hgl_2 (t - τ₁) ⟨hs_nn, by linarith⟩
        rwa [add_sub_cancel] at h
      rw [h_eq]
      have hbox := (hinv₂ (t - τ₁) ⟨hs_nn, hs_le⟩).1.1
      have hv_pos_s := (hinv₂ (t - τ₁) ⟨hs_nn, hs_le⟩).2.1
      exact ⟨hv_pos_s, hz₁_gt.trans_le hbox.1, hbox.2⟩
  · rw [hγT_eq]
    have h := hγ₂_done.2.2.1; rwa [hγ₂_done.1] at h
  · rw [hγT_eq]
    have h := hγ₂_done.2.2.2; rwa [hγ₂_done.1] at h

/-- Packaged uniform `eq:F` and energy bounds on `[a, z₀]` for inner passage. -/
structure InnerBounds (lp : LienardParams) (a z₀ : ℝ) where
  c_F : ℝ
  C_F : ℝ
  e : ℝ
  hcF_pos : 0 < c_F
  hCF_pos : 0 < C_F
  hk_lo : 7 / 4 ≤ lp.k
  hk_hi : lp.k ≤ 9 / 4
  he_small : 3 * (16 * Real.sqrt (2 * C_F) / c_F) * e ≤ 1 / 2
  ha_nn : 0 ≤ a
  ha_lt : a < z₀
  hF_deriv : ∀ z ∈ Set.Ioc a z₀,
    c_F * omega lp z ^ 2 ≤ deriv lp.F z ∧ deriv lp.F z ≤ C_F * omega lp z ^ 2
  hF_bd : ∀ z ∈ Set.Ioc a z₀,
    (c_F / 16) * (z - a) * omega lp z ^ 2 ≤ lp.F z ∧ lp.F z ≤ C_F * (z - a) * omega lp z ^ 2
  hG_bd : ∀ z ∈ Set.Ioc a z₀, |lp.G z| + z * |deriv lp.G z| ≤ e * omega lp z
  hE_bd : ∀ m z : ℝ, a ≤ m → m ≤ z → z ≤ z₀ →
    (c_F / 512) * (z - m) * (z - a) * omega lp z ^ 2 ≤ innerE lp z m ∧
      innerE lp z m ≤ C_F * (z - m) * (z - a) * omega lp z ^ 2

lemma omega_sq_eq {lp : LienardParams} {z : ℝ} (hz : 0 ≤ z) :
    omega lp z ^ 2 = lp.σ + z ^ lp.k := by
  dsimp [omega]
  exact Real.sq_sqrt (add_nonneg lp.hσ_pos.le (Real.rpow_nonneg hz _))

lemma InnerBounds.he_nn {lp : LienardParams} {a z₀ : ℝ} (ib : InnerBounds lp a z₀) :
    0 ≤ ib.e := by
  have hz₀_pos : 0 < z₀ := ib.ha_nn.trans_lt ib.ha_lt
  have hω : 0 < omega lp z₀ :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg lp.hσ_pos (Real.rpow_nonneg hz₀_pos.le lp.k))
  have h0 : 0 ≤ ib.e * omega lp z₀ :=
    (add_nonneg (abs_nonneg _) (mul_nonneg hz₀_pos.le (abs_nonneg _))).trans
      (ib.hG_bd z₀ ⟨ib.ha_lt, le_rfl⟩)
  exact nonneg_of_mul_nonneg_left h0 hω

lemma InnerBounds.hF_pos {lp : LienardParams} {a z₀ z : ℝ} (ib : InnerBounds lp a z₀)
    (hz : z ∈ Set.Ioc a z₀) : 0 < lp.F z := by
  have hz_pos : 0 < z := ib.ha_nn.trans_lt hz.1
  have hω2 : 0 < omega lp z ^ 2 := by
    rw [omega_sq_eq hz_pos.le]
    exact add_pos_of_pos_of_nonneg lp.hσ_pos (Real.rpow_nonneg hz_pos.le _)
  have h1 : 0 < (ib.c_F / 16) * (z - a) * omega lp z ^ 2 :=
    mul_pos (mul_pos (div_pos ib.hcF_pos (by norm_num)) (sub_pos.2 hz.1)) hω2
  exact h1.trans_le (ib.hF_bd z hz).1

/-- Convert `eq_F_bounds` assumptions at parameter `p` into `InnerBounds`. -/
noncomputable def eq_F_bounds_to_InnerBounds {lp : LienardParams} {a z₀ c_F C_F e : ℝ}
    (hcF : 0 < c_F) (hCF : 0 < C_F) (hk_lo : 7 / 4 ≤ lp.k) (hk_hi : lp.k ≤ 9 / 4)
    (he_small : 3 * (16 * Real.sqrt (2 * C_F) / c_F) * e ≤ 1 / 2)
    (ha_nn : 0 ≤ a) (ha_lt : a < z₀)
    (hpt : ∀ z ∈ Set.Ioc a z₀,
      c_F * (lp.σ + z ^ lp.k) ≤ deriv lp.F z ∧
      deriv lp.F z ≤ C_F * (lp.σ + z ^ lp.k) ∧
      (c_F / 16) * (z - a) * (lp.σ + z ^ lp.k) ≤ lp.F z ∧
      lp.F z ≤ C_F * (z - a) * (lp.σ + z ^ lp.k) ∧
      |lp.G z| + z * |deriv lp.G z| ≤ e * omega lp z)
    (hE : ∀ m z : ℝ, a ≤ m → m ≤ z → z ≤ z₀ →
      (c_F / 512) * (z - m) * (z - a) * (lp.σ + z ^ lp.k) ≤ innerE lp z m ∧
      innerE lp z m ≤ C_F * (z - m) * (z - a) * (lp.σ + z ^ lp.k)) :
    InnerBounds lp a z₀ := by
  refine ⟨c_F, C_F, e, hcF, hCF, hk_lo, hk_hi, he_small, ha_nn, ha_lt,
    fun z hz => ?_, fun z hz => ?_, fun z hz => (hpt z hz).2.2.2.2, fun m z ham hmz hzz => ?_⟩
  · have hz_nn : 0 ≤ z := (ha_nn.trans_lt hz.1).le
    rw [omega_sq_eq hz_nn]; exact ⟨(hpt z hz).1, (hpt z hz).2.1⟩
  · have hz_nn : 0 ≤ z := (ha_nn.trans_lt hz.1).le
    rw [omega_sq_eq hz_nn]; exact ⟨(hpt z hz).2.2.1, (hpt z hz).2.2.2.1⟩
  · have hz_nn : 0 ≤ z := (ha_nn.trans ham).trans hmz
    simpa [omega_sq_eq hz_nn] using hE m z ham hmz hzz

/-- Canonical inner branch predicate from `(m, 0)` to `z` with positive velocity on `(0, T]`. -/
def IsInnerArc (lp : LienardParams) (σ_s m z T δ : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  0 < T ∧ 0 < δ ∧ γ 0 = (m, 0) ∧ (γ T).1 = z ∧
  (∀ t ∈ Set.Ioo (-δ) (T + δ),
    0 < (γ t).1 ∧ HasDerivAt γ (lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), γ t)) t) ∧
  (∀ t ∈ Set.Ioc 0 T, 0 < (γ t).2 ∧ (γ t).1 ∈ Set.Ioc m z)

private lemma innerArc_ode_unique (lp : LienardParams) (σ_s : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (h1 : ∀ t ∈ Set.Icc 0 T,
      0 < (γ₁ t).1 ∧ HasDerivAt γ₁ (lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), γ₁ t)) t)
    (h2 : ∀ t ∈ Set.Icc 0 T,
      0 < (γ₂ t).1 ∧ HasDerivAt γ₂ (lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), γ₂ t)) t)
    (h0 : γ₁ 0 = γ₂ 0) :
    ∀ t ∈ Set.Icc 0 T, γ₁ t = γ₂ t := by
  let f : ℝ × ℝ → ℝ × ℝ := fun q => lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), q)
  have hf_cd : ContDiffOn ℝ 1 f {q | 0 < q.1} :=
    (lienardRHS_contDiffOn.of_le (by simp)).comp
      ((contDiffOn_const.prodMk contDiffOn_id : ContDiffOn ℝ 1
        (fun q : ℝ × ℝ => ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), q)) {q | 0 < q.1}))
      (fun q hq => hq)
  exact contDiff_ode_unique_Icc (isOpen_lt continuous_const continuous_fst) hf_cd hT
    (fun t ht => (h1 t ht).1) (fun t ht => (h2 t ht).1)
    (fun t ht => (h1 t ht).2.hasDerivWithinAt) (fun t ht => (h2 t ht).2.hasDerivWithinAt) h0

lemma innerArc_z_strictMono {lp : LienardParams} {σ_s m z T δ : ℝ} {γ : ℝ → ℝ × ℝ}
    (harc : IsInnerArc lp σ_s m z T δ γ) :
    StrictMonoOn (fun t => (γ t).1) (Set.Icc 0 T) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 T)
    (fun t ht => (harc.2.2.2.2.1 t ⟨by linarith [ht.1, harc.2.1],
      by linarith [ht.2, harc.2.1]⟩).2.continuousAt.fst.continuousWithinAt)
    fun t ht => ?_
  rw [interior_Icc] at ht
  have hode := (harc.2.2.2.2.1 t ⟨by linarith [ht.1, harc.2.1],
    by linarith [ht.2, harc.2.1]⟩).2
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t hode
  have hd' : deriv (fun s => (γ s).1) t = (γ t).2 := by
    simpa [Function.comp_def, lienardRHS_eq_lp] using hd.deriv
  rw [hd']
  exact (harc.2.2.2.2.2 t ⟨ht.1, ht.2.le⟩).1

theorem innerArc_unique {lp : LienardParams} {σ_s m z T₁ δ₁ T₂ δ₂ : ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (h1 : IsInnerArc lp σ_s m z T₁ δ₁ γ₁) (h2 : IsInnerArc lp σ_s m z T₂ δ₂ γ₂) :
    T₁ = T₂ ∧ (∀ t ∈ Set.Icc 0 T₁, γ₁ t = γ₂ t) ∧ (γ₁ T₁).2 = (γ₂ T₂).2 := by
  have h_le : ∀ {T_a δ_a T_b δ_b : ℝ} {γ_a γ_b : ℝ → ℝ × ℝ},
      IsInnerArc lp σ_s m z T_a δ_a γ_a → IsInnerArc lp σ_s m z T_b δ_b γ_b →
      T_a ≤ T_b → T_a = T_b := by
    intro T_a δ_a T_b δ_b γ_a γ_b ha hb hle
    have hagree := innerArc_ode_unique lp σ_s ha.1.le
      (fun t ht => ha.2.2.2.2.1 t ⟨by linarith [ht.1, ha.2.1], by linarith [ht.2, ha.2.1]⟩)
      (fun t ht => hb.2.2.2.2.1 t ⟨by linarith [ht.1, hb.2.1], by linarith [ht.2, hle, hb.2.1]⟩)
      (ha.2.2.1.trans hb.2.2.1.symm)
    have hza : (γ_b T_a).1 = z := by rw [← hagree T_a ⟨ha.1.le, le_rfl⟩]; exact ha.2.2.2.1
    by_contra hne
    have hlt : T_a < T_b := lt_of_le_of_ne hle hne
    have hsm := innerArc_z_strictMono hb ⟨ha.1.le, hle⟩ ⟨hb.1.le, le_rfl⟩ hlt
    linarith [hb.2.2.2.1]
  have hTeq : T₁ = T₂ := by
    rcases le_total T₁ T₂ with hle | hle
    · exact h_le h1 h2 hle
    · exact (h_le h2 h1 hle).symm
  subst hTeq
  have hagree := innerArc_ode_unique lp σ_s h1.1.le
    (fun t ht => h1.2.2.2.2.1 t ⟨by linarith [ht.1, h1.2.1], by linarith [ht.2, h1.2.1]⟩)
    (fun t ht => h2.2.2.2.2.1 t ⟨by linarith [ht.1, h2.2.1], by linarith [ht.2, h2.2.1]⟩)
    (h1.2.2.1.trans h2.2.2.1.symm)
  exact ⟨rfl, hagree, congrArg Prod.snd (hagree T₁ ⟨h1.1.le, le_rfl⟩)⟩

theorem exists_innerArc_of_bounds (lp : LienardParams) {σ_s a m z₀ z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    ∃ T δ : ℝ, ∃ γ : ℝ → ℝ × ℝ, IsInnerArc lp σ_s m z T δ γ := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  obtain ⟨T_full, δ_full, γ, hTf_pos, hδf_pos, hγ0, hγT, hγ_ode, hγ_pos, _, _⟩ :=
    exists_inner_branch lp hσs ib.hcF_pos ib.hCF_pos ib.ha_nn ham (hmz.trans_le hzz₀) ib.he_small
      (fun w hw => by
        have hw_pos : 0 < w := ib.ha_nn.trans_lt hw.1
        simpa [omega_sq_eq hw_pos.le] using (ib.hF_bd w hw).1)
      (fun w hw => by
        have hw_pos : 0 ≤ w := (ib.ha_nn.trans_lt hw.1).le
        exact (le_add_of_nonneg_right (mul_nonneg hw_pos (abs_nonneg _))).trans (ib.hG_bd w hw))
      (fun m' w' hm' hm'w hw' => by
        have hw'_pos : 0 ≤ w' := (ib.ha_nn.trans hm').trans hm'w
        simpa [omega_sq_eq hw'_pos] using (ib.hE_bd m' w' hm' hm'w hw').2)
  have hz_mem : z ∈ Set.Icc (γ 0).1 (γ T_full).1 := by
    rw [hγ0, hγT]; exact ⟨hmz.le, hzz₀⟩
  have hcont_z : ContinuousOn (fun t => (γ t).1) (Set.Icc 0 T_full) := fun t ht =>
    (hγ_ode t ⟨by linarith [ht.1, hδf_pos], by linarith [ht.2, hδf_pos]⟩).continuousAt.fst.continuousWithinAt
  obtain ⟨T, hT_mem, hT_eq⟩ := intermediate_value_Icc hTf_pos.le hcont_z hz_mem
  have hT_pos : 0 < T := by
    refine lt_of_le_of_ne hT_mem.1 ?_
    intro h0
    have hT0 : (γ 0).1 = z := by rwa [h0]
    rw [hγ0] at hT0; linarith [hmz]
  have hev0 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (γ t).1 :=
    (hγ_ode 0 ⟨neg_lt_zero.2 hδf_pos, by linarith [hTf_pos, hδf_pos]⟩).continuousAt.fst.eventually
      (Ioi_mem_nhds (show 0 < (γ 0).1 by rw [hγ0]; exact hm_pos))
  have hevT : ∀ᶠ t in 𝓝 T, 0 < (γ t).1 :=
    (hγ_ode T ⟨by linarith [hT_pos, hδf_pos],
      by linarith [hT_mem.2, hδf_pos]⟩).continuousAt.fst.eventually
      (Ioi_mem_nhds (show (0 : ℝ) < (γ T).1 by
        rw [show (γ T).1 = z from hT_eq]; exact hm_pos.trans hmz))
  obtain ⟨r₀, hr₀_pos, hr₀_spec⟩ := Metric.eventually_nhds_iff.1 hev0
  obtain ⟨rT, hrT_pos, hrT_spec⟩ := Metric.eventually_nhds_iff.1 hevT
  let δ : ℝ := min (min δ_full r₀) rT
  have hδ_pos : 0 < δ := lt_min (lt_min hδf_pos hr₀_pos) hrT_pos
  have h_ode_sub : ∀ t ∈ Set.Ioo (-δ) (T + δ),
      0 < (γ t).1 ∧ HasDerivAt γ (lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), γ t)) t := by
    intro t ht
    refine ⟨?_, hγ_ode t ⟨by linarith [ht.1, min_le_left δ_full r₀, min_le_left (min δ_full r₀) rT],
      by linarith [ht.2, hT_mem.2, min_le_left δ_full r₀, min_le_left (min δ_full r₀) rT]⟩⟩
    rcases lt_or_ge t 0 with hlt | hge
    · refine hr₀_spec ?_
      rw [Real.dist_eq, sub_zero, abs_of_neg hlt]
      linarith [ht.1, min_le_right δ_full r₀, min_le_left (min δ_full r₀) rT]
    · rcases le_or_gt t T with hle | hgt
      · rcases eq_or_lt_of_le hge with rfl | ht_p
        · rw [hγ0]; exact hm_pos
        · exact hm_pos.trans (hγ_pos t ⟨ht_p, hle.trans hT_mem.2⟩).2.1
      · refine hrT_spec ?_
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hgt)]
        linarith [ht.2, min_le_right (min δ_full r₀) rT]
  refine ⟨T, δ, γ, hT_pos, hδ_pos, hγ0, hT_eq, h_ode_sub, fun t ht => ?_⟩
  have hpos_t := hγ_pos t ⟨ht.1, ht.2.trans hT_mem.2⟩
  refine ⟨hpos_t.1, hpos_t.2.1, ?_⟩
  have hmono_t : MonotoneOn (fun s => (γ s).1) (Set.Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun s hs => (h_ode_sub s ⟨by linarith [hs.1, hδ_pos],
        by linarith [hs.2, hδ_pos]⟩).2.continuousAt.fst.continuousWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        exact ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ s)).comp_hasDerivAt s
          (h_ode_sub s ⟨by linarith [hs.1, hδ_pos],
            by linarith [hs.2, hδ_pos]⟩).2).differentiableAt.differentiableWithinAt)
      fun s hs => by
        rw [interior_Icc] at hs
        have hode := (h_ode_sub s ⟨by linarith [hs.1, hδ_pos], by linarith [hs.2, hδ_pos]⟩).2
        have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ s)).comp_hasDerivAt s hode
        have hd' : deriv (fun u => (γ u).1) s = (γ s).2 := by
          simpa [Function.comp_def, lienardRHS_eq_lp] using hd.deriv
        rw [hd']
        exact (hγ_pos s ⟨hs.1, hs.2.le.trans hT_mem.2⟩).1.le
  rw [← hT_eq]
  exact hmono_t ⟨ht.1.le, ht.2⟩ ⟨hT_pos.le, le_rfl⟩ ht.2

section ClassicalBranch
open Classical

/-- Canonical inner arrival time from `(m, 0)` to `{z = z_target}` along direction `σ_s`. -/
noncomputable def innerTime (lp : LienardParams) (σ_s z m : ℝ) : ℝ :=
  if h : ∃ T δ : ℝ, ∃ γ : ℝ → ℝ × ℝ, IsInnerArc lp σ_s m z T δ γ then h.choose else 0

/-- Canonical inner arrival curve from `(m, 0)` to `{z = z_target}`. -/
noncomputable def innerCurve (lp : LienardParams) (σ_s z m : ℝ) : ℝ → ℝ × ℝ :=
  if h : ∃ T δ : ℝ, ∃ γ : ℝ → ℝ × ℝ, IsInnerArc lp σ_s m z T δ γ then h.choose_spec.choose_spec.choose else fun _ => (m, 0)

end ClassicalBranch

/-- Canonical inner velocity `v_±(z, m)` (`σ_s = 1` for forward `+`, `σ_s = -1` for backward `-`). -/
noncomputable def vBranch (lp : LienardParams) (σ_s z m : ℝ) : ℝ :=
  (innerCurve lp σ_s z m (innerTime lp σ_s z m)).2

/-- Canonical inner kinetic energy `Θ_±(z, m) = v_±(z, m)^2 / 2`. -/
noncomputable def thetaBranch (lp : LienardParams) (σ_s z m : ℝ) : ℝ :=
  vBranch lp σ_s z m ^ 2 / 2

noncomputable def vPos (lp : LienardParams) (z m : ℝ) : ℝ := vBranch lp 1 z m
noncomputable def vNeg (lp : LienardParams) (z m : ℝ) : ℝ := vBranch lp (-1) z m
noncomputable def thetaPos (lp : LienardParams) (z m : ℝ) : ℝ := thetaBranch lp 1 z m
noncomputable def thetaNeg (lp : LienardParams) (z m : ℝ) : ℝ := thetaBranch lp (-1) z m

lemma innerTime_eq_of_isInnerArc {lp : LienardParams} {σ_s m z T δ : ℝ} {γ : ℝ → ℝ × ℝ}
    (harc : IsInnerArc lp σ_s m z T δ γ) : innerTime lp σ_s z m = T := by
  have hex : ∃ T' δ' : ℝ, ∃ γ' : ℝ → ℝ × ℝ, IsInnerArc lp σ_s m z T' δ' γ' := ⟨T, δ, γ, harc⟩
  dsimp [innerTime]; rw [dif_pos hex]
  exact (innerArc_unique hex.choose_spec.choose_spec.choose_spec harc).1

lemma vBranch_eq_of_isInnerArc {lp : LienardParams} {σ_s m z T δ : ℝ} {γ : ℝ → ℝ × ℝ}
    (harc : IsInnerArc lp σ_s m z T δ γ) : vBranch lp σ_s z m = (γ T).2 := by
  have hex : ∃ T' δ' : ℝ, ∃ γ' : ℝ → ℝ × ℝ, IsInnerArc lp σ_s m z T' δ' γ' := ⟨T, δ, γ, harc⟩
  dsimp [vBranch, innerCurve, innerTime]; simp only [dif_pos hex]
  exact (innerArc_unique hex.choose_spec.choose_spec.choose_spec harc).2.2

lemma thetaBranch_eq_of_isInnerArc {lp : LienardParams} {σ_s m z T δ : ℝ} {γ : ℝ → ℝ × ℝ}
    (harc : IsInnerArc lp σ_s m z T δ γ) : thetaBranch lp σ_s z m = (γ T).2 ^ 2 / 2 := by
  rw [thetaBranch, vBranch_eq_of_isInnerArc harc]

lemma isInnerArc_canonical {lp : LienardParams} {σ_s z m : ℝ}
    (hex : ∃ T δ : ℝ, ∃ γ : ℝ → ℝ × ℝ, IsInnerArc lp σ_s m z T δ γ) :
    IsInnerArc lp σ_s m z (innerTime lp σ_s z m)
      hex.choose_spec.choose (innerCurve lp σ_s z m) := by
  dsimp [innerTime, innerCurve]; simp only [dif_pos hex]
  exact hex.choose_spec.choose_spec.choose_spec

lemma innerCurve_v_eq_vBranch {lp : LienardParams} {σ_s m z T δ : ℝ} {γ : ℝ → ℝ × ℝ}
    (harc : IsInnerArc lp σ_s m z T δ γ) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    (γ t).2 = vBranch lp σ_s (γ t).1 m := by
  have ht_le : (γ t).1 ∈ Set.Ioc m z := (harc.2.2.2.2.2 t ht).2
  have harc_t : IsInnerArc lp σ_s m (γ t).1 t (min δ (T - t + δ)) γ := by
    refine ⟨ht.1, lt_min harc.2.1 (by linarith [ht.2, harc.2.1]), harc.2.2.1, rfl, fun s hs => ?_, fun s hs => ?_⟩
    · refine harc.2.2.2.2.1 s ⟨by linarith [hs.1, min_le_left δ (T - t + δ)],
        by linarith [hs.2, min_le_right δ (T - t + δ)]⟩
    · have hs' : s ∈ Set.Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      refine ⟨(harc.2.2.2.2.2 s hs').1, (harc.2.2.2.2.2 s hs').2.1, ?_⟩
      exact (innerArc_z_strictMono harc).monotoneOn ⟨hs.1.le, hs'.2⟩ ⟨ht.1.le, ht.2⟩ hs.2
  exact (vBranch_eq_of_isInnerArc harc_t).symm

lemma vBranch_pos {lp : LienardParams} {σ_s a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    0 < vBranch lp σ_s z m := by
  obtain ⟨T, δ, γ, harc⟩ := exists_innerArc_of_bounds lp ib hσs ham hmz hzz₀
  rw [vBranch_eq_of_isInnerArc harc]
  exact (harc.2.2.2.2.2 T ⟨harc.1, le_rfl⟩).1

lemma thetaBranch_pos {lp : LienardParams} {σ_s a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    0 < thetaBranch lp σ_s z m := by
  dsimp [thetaBranch]
  exact div_pos (sq_pos_of_pos (vBranch_pos ib hσs ham hmz hzz₀)) (by norm_num)

theorem thetaBranch_bounds {lp : LienardParams} {σ_s a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    let K_1 := 3 * (16 * Real.sqrt (2 * ib.C_F) / ib.c_F) * ib.e
    (1 - K_1) * innerE lp z m ≤ thetaBranch lp σ_s z m ∧
      thetaBranch lp σ_s z m ≤ (1 + K_1) * innerE lp z m := by
  obtain ⟨T, δ, γ, harc⟩ := exists_innerArc_of_bounds lp ib hσs ham hmz hzz₀
  have hmem_Icc : ∀ t ∈ Set.Icc 0 T, (γ t).1 ∈ Set.Icc m z ∧ 0 ≤ (γ t).2 := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · rw [harc.2.2.1]; exact ⟨⟨le_rfl, hmz.le⟩, le_rfl⟩
    · have ht' := harc.2.2.2.2.2 t ⟨hpos, ht.2⟩
      exact ⟨⟨ht'.2.1.le, ht'.2.2⟩, ht'.1.le⟩
  have hbar := inner_energy_barrier lp hσs ib.hcF_pos ib.hCF_pos ib.ha_nn ham hmz harc.1.le ib.he_small
    (fun w hw => by
      have hw_pos : 0 ≤ w := (ib.ha_nn.trans_lt (ham.trans_le hw.1)).le
      simpa [omega_sq_eq hw_pos] using (ib.hF_bd w ⟨ham.trans_le hw.1, hw.2.trans hzz₀⟩).1)
    (fun w hw => by
      have hw_pos : 0 ≤ w := (ib.ha_nn.trans_lt (ham.trans_le hw.1)).le
      exact (le_add_of_nonneg_right (mul_nonneg hw_pos (abs_nonneg _))).trans
        (ib.hG_bd w ⟨ham.trans_le hw.1, hw.2.trans hzz₀⟩))
    (fun w hw => by
      have hw_pos : 0 ≤ w := (ib.ha_nn.trans_lt (ham.trans_le hw.1)).le
      simpa [omega_sq_eq hw_pos] using (ib.hE_bd m w ham.le hw.1 (hw.2.trans hzz₀)).2)
    harc.2.2.1 hmem_Icc (fun t ht => (harc.2.2.2.2.2 t ht).1)
    (fun t ht => (harc.2.2.2.2.1 t ⟨by linarith [ht.1, harc.2.1], by linarith [ht.2, harc.2.1]⟩).2)
    T ⟨harc.1.le, le_rfl⟩
  rw [thetaBranch_eq_of_isInnerArc harc, ← harc.2.2.2.1]
  exact hbar

private structure InnerLocalSetup (lp : LienardParams) (σ_s z_star m_star : ℝ) where
  T_star : ℝ
  δ_star : ℝ
  γ_star : ℝ → ℝ × ℝ
  harc : IsInnerArc lp σ_s m_star z_star T_star δ_star γ_star
  a_sol : ℝ
  b_sol : ℝ
  ha_sol : a_sol < 0
  hb_sol : 0 < b_sol
  hab_sol : a_sol ≤ b_sol
  sol : ParametricODESolution a_sol b_sol
    (fun q : Unit × (ℝ × ℝ) => lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), q.2))
    {q : Unit × (ℝ × ℝ) | 0 < q.2.1} () (m_star, 0) γ_star
  W_p : Set (Unit × (ℝ × ℝ))
  hWp_open : IsOpen W_p
  hWp_mem : ((), (m_star, 0)) ∈ W_p
  hWp_joint : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun q : ℝ × Unit × (ℝ × ℝ) => sol.solMap q.2 (clampIcc a_sol b_sol hab_sol q.1))
    (Set.Ioo a_sol b_sol ×ˢ W_p)
  hWp_pos : ∀ p ∈ W_p, ∀ t : Set.Icc a_sol b_sol, 0 < (sol.solMap p t).1
  hWp_zero : ∀ p ∈ W_p, sol.solMap p ⟨0, ha_sol.le, hb_sol.le⟩ = p.2
  hWp_deriv : ∀ p ∈ W_p, ∀ t : Set.Icc a_sol b_sol,
    HasDerivWithinAt (fun s => sol.solMap p (clampIcc a_sol b_sol hab_sol s))
      (lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), sol.solMap p t)) (Set.Icc a_sol b_sol) t
  W₀ : Set (ℝ × ℝ)
  g : ℝ × ℝ → ℝ
  hW₀_open : IsOpen W₀
  hW₀_mem : (z_star, m_star) ∈ W₀
  hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g W₀
  hg_eq : g (z_star, m_star) = T_star
  hg_pos : ∀ q ∈ W₀, 0 < g q
  hg_lt_b : ∀ q ∈ W₀, g q < b_sol
  hW₀_Wp : ∀ q ∈ W₀, ((), (q.2, 0)) ∈ W_p
  hW₀_arc : ∀ q ∈ W₀, IsInnerArc lp σ_s q.2 q.1 (g q) (δ_star / 4)
    (fun t => sol.solMap ((), (q.2, 0)) (clampIcc a_sol b_sol hab_sol t))

private lemma exists_innerLocalSetup (lp : LienardParams) (σ_s z_star m_star : ℝ)
    {T_star δ_star : ℝ} {γ_star : ℝ → ℝ × ℝ}
    (harc : IsInnerArc lp σ_s m_star z_star T_star δ_star γ_star)
    (hFm : 0 < lp.F m_star) :
    Nonempty (InnerLocalSetup lp σ_s z_star m_star) := by
  have hm_pos : 0 < m_star := by
    have h0 := (harc.2.2.2.2.1 0 ⟨neg_lt_zero.2 harc.2.1, by linarith [harc.1, harc.2.1]⟩).1
    rwa [harc.2.2.1] at h0
  let a_sol : ℝ := -(δ_star / 2)
  let b_sol : ℝ := T_star + δ_star / 2
  have ha_sol : a_sol < 0 := neg_lt_zero.2 (half_pos harc.2.1)
  have hb_sol : 0 < b_sol := by linarith [harc.1, harc.2.1]
  have hab_sol : a_sol ≤ b_sol := ha_sol.le.trans hb_sol.le
  let f_ode : Unit × (ℝ × ℝ) → ℝ × ℝ :=
    fun q => lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), q.2)
  let U_ode : Set (Unit × (ℝ × ℝ)) := {q | 0 < q.2.1}
  have hU_open : IsOpen U_ode := isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_ode U_ode :=
    lienardRHS_contDiffOn.comp
      ((contDiffOn_const.prodMk contDiffOn_snd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : Unit × (ℝ × ℝ) => ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), q.2)) U_ode))
      (fun _ hq => hq)
  have hsub_oo : Set.Icc a_sol b_sol ⊆ Set.Ioo (-δ_star) (T_star + δ_star) := fun t ht =>
    ⟨by dsimp [a_sol] at ht; linarith [ht.1, harc.2.1],
      by dsimp [b_sol] at ht; linarith [ht.2, harc.2.1]⟩
  have hu_mem : ∀ t ∈ Set.Icc a_sol b_sol, ((), γ_star t) ∈ U_ode := fun t ht =>
    (harc.2.2.2.2.1 t (hsub_oo ht)).1
  have hu_ode : ∀ t ∈ Set.Icc a_sol b_sol, HasDerivWithinAt γ_star (f_ode ((), γ_star t)) (Set.Icc a_sol b_sol) t :=
    fun t ht => (harc.2.2.2.2.1 t (hsub_oo ht)).2.hasDerivWithinAt
  obtain ⟨sol⟩ := exists_parametricODESolution ha_sol.le hb_sol.le hU_open hf_cd hu_mem harc.2.2.1 hu_ode
  obtain ⟨W_p1, hWp1_open, hWp1_mem, _, hWp1_joint⟩ :=
    parametricODESolution_joint_contDiffOn ha_sol hb_sol hU_open hf_cd hu_mem harc.2.2.1 hu_ode sol
  rcases mem_nhds_iff.1 (sol.solMap_mem.and (sol.solMap_zero.and sol.solMap_derivWithin)) with
    ⟨W_s, hWs_sub, hWs_open, hWs_mem⟩
  let W_p := W_p1 ∩ W_s
  have hWp_open : IsOpen W_p := hWp1_open.inter hWs_open
  have hWp_mem : ((), (m_star, 0)) ∈ W_p := ⟨hWp1_mem, hWs_mem⟩
  have hWp_joint : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × Unit × (ℝ × ℝ) => sol.solMap q.2 (clampIcc a_sol b_sol hab_sol q.1))
      (Set.Ioo a_sol b_sol ×ˢ W_p) :=
    hWp1_joint.mono (Set.prod_mono_right Set.inter_subset_left)
  have hWp_pos : ∀ p ∈ W_p, ∀ t : Set.Icc a_sol b_sol, 0 < (sol.solMap p t).1 :=
    fun p hp t => (hWs_sub hp.2).1 t
  have hWp_zero : ∀ p ∈ W_p, sol.solMap p ⟨0, ha_sol.le, hb_sol.le⟩ = p.2 :=
    fun p hp => (hWs_sub hp.2).2.1 ha_sol.le hb_sol.le
  have hWp_deriv : ∀ p ∈ W_p, ∀ t : Set.Icc a_sol b_sol,
      HasDerivWithinAt (fun s => sol.solMap p (clampIcc a_sol b_sol hab_sol s))
        (f_ode (p.1, sol.solMap p t)) (Set.Icc a_sol b_sol) t :=
    fun p hp t => (hWs_sub hp.2).2.2 hab_sol t
  let W_Φ : Set ((ℝ × ℝ) × ℝ) := {q | ((), (q.1.2, (0 : ℝ))) ∈ W_p ∧ q.2 ∈ Set.Ioo a_sol b_sol}
  have hWΦ_open : IsOpen W_Φ :=
    (hWp_open.preimage (continuous_const.prodMk
      ((continuous_snd.comp continuous_fst).prodMk (continuous_const : Continuous fun _ : (ℝ × ℝ) × ℝ => (0 : ℝ))))).inter
      (isOpen_Ioo.preimage continuous_snd)
  let Φ : (ℝ × ℝ) × ℝ → ℝ :=
    fun q => (sol.solMap ((), (q.1.2, (0 : ℝ))) (clampIcc a_sol b_sol hab_sol q.2)).1 - q.1.1
  have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ W_Φ := by
    have hmap : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : (ℝ × ℝ) × ℝ => (q.2, ((), (q.1.2, (0 : ℝ))))) W_Φ :=
      (contDiff_snd.prodMk ((contDiff_const (c := ())).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_const (c := (0 : ℝ)))))).contDiffOn
    have hcomp := hWp_joint.comp hmap fun q hq => ⟨hq.2, hq.1⟩
    exact (contDiff_fst.comp_contDiffOn hcomp).sub (contDiff_fst.comp contDiff_fst).contDiffOn
  have hT_Ioo : T_star ∈ Set.Ioo a_sol b_sol := ⟨by linarith [harc.1, ha_sol], by dsimp [b_sol]; linarith [harc.2.1]⟩
  have hΦ₀ : Φ ((z_star, m_star), T_star) = 0 := by
    dsimp [Φ]
    have hcl : clampIcc a_sol b_sol hab_sol T_star = ⟨T_star, hT_Ioo.1.le, hT_Ioo.2.le⟩ :=
      Subtype.ext (clampIcc_of_mem hab_sol ⟨hT_Ioo.1.le, hT_Ioo.2.le⟩)
    rw [hcl, sol.solMap_self]
    simp [harc.2.2.2.1]
  have hv_star_pos : 0 < (γ_star T_star).2 := (harc.2.2.2.2.2 T_star ⟨harc.1, le_rfl⟩).1
  have hΦ_deriv : deriv (fun τ => Φ ((z_star, m_star), τ)) T_star ≠ 0 := by
    have hev : (fun τ => Φ ((z_star, m_star), τ)) =ᶠ[𝓝 T_star] fun τ => (γ_star τ).1 - z_star := by
      filter_upwards [Ioo_mem_nhds hT_Ioo.1 hT_Ioo.2] with τ hτ
      dsimp [Φ]
      have hcl : clampIcc a_sol b_sol hab_sol τ = ⟨τ, hτ.1.le, hτ.2.le⟩ :=
        Subtype.ext (clampIcc_of_mem hab_sol ⟨hτ.1.le, hτ.2.le⟩)
      rw [hcl, sol.solMap_self]
    have hode_T := (harc.2.2.2.2.1 T_star ⟨by linarith [harc.1, harc.2.1], by linarith [harc.2.1]⟩).2
    have hdz : HasDerivAt (fun τ => (γ_star τ).1 - z_star) (γ_star T_star).2 T_star := by
      have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ_star T_star)).comp_hasDerivAt T_star hode_T
      have hd1 : HasDerivAt (fun τ => (γ_star τ).1) (γ_star T_star).2 T_star := by
        simpa [Function.comp_def, lienardRHS_eq_lp] using hd
      simpa using hd1.sub_const z_star
    rw [(hdz.congr_of_eventuallyEq hev).deriv]
    exact hv_star_pos.ne'
  obtain ⟨U_zm, δ_imp, g, hUzm_open, hzm_mem, hδimp_pos, hg_cd, hg_self, hg_mem, hg_uniq⟩ :=
    exists_implicitFunction_contDiffOn hWΦ_open hΦ_cd ⟨hWp_mem, hT_Ioo⟩ hΦ₀ hΦ_deriv
  -- Near `(m_star, 0)`, `v'(t, m) > 0`; on `[η, T_star + δ_2]`, `v(t, m) > 0`
  let γ_fn : ℝ → ℝ → ℝ × ℝ := fun m t => sol.solMap ((), (m, (0 : ℝ))) (clampIcc a_sol b_sol hab_sol t)
  have hcont_γ : ContinuousOn (fun q : ℝ × ℝ => γ_fn q.1 q.2)
      ({m | ((), (m, (0 : ℝ))) ∈ W_p} ×ˢ Set.Ioo a_sol b_sol) := by
    have hmap : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (q.2, ((), (q.1, (0 : ℝ)))))
        ({m | ((), (m, (0 : ℝ))) ∈ W_p} ×ˢ Set.Ioo a_sol b_sol) :=
      (contDiff_snd.prodMk ((contDiff_const (c := ())).prodMk
        (contDiff_fst.prodMk (contDiff_const (c := (0 : ℝ)))))).contDiffOn
    exact (hWp_joint.comp hmap fun q hq => ⟨hq.2, hq.1⟩).continuousOn
  have hγ_self : ∀ t ∈ Set.Ioo a_sol b_sol, γ_fn m_star t = γ_star t := fun t ht => by
    dsimp [γ_fn]
    have hcl : clampIcc a_sol b_sol hab_sol t = ⟨t, ht.1.le, ht.2.le⟩ :=
      Subtype.ext (clampIcc_of_mem hab_sol ⟨ht.1.le, ht.2.le⟩)
    rw [hcl]; exact sol.solMap_self ⟨t, ht.1.le, ht.2.le⟩
  have hψ_at : ContinuousAt (fun q : ℝ × ℝ => (f_ode ((), γ_fn q.1 q.2)).2) (m_star, 0) := by
    have hopen_m : IsOpen ({m : ℝ | ((), (m, (0 : ℝ))) ∈ W_p} ×ˢ Set.Ioo a_sol b_sol) :=
      (hWp_open.preimage (continuous_const.prodMk
        (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))))).prod isOpen_Ioo
    have hγ_at0 : ContinuousAt (fun q : ℝ × ℝ => γ_fn q.1 q.2) (m_star, 0) :=
      hcont_γ.continuousAt (hopen_m.mem_nhds ⟨hWp_mem, ⟨ha_sol, hb_sol⟩⟩)
    have hval0 : γ_fn m_star 0 = (m_star, 0) := by
      rw [hγ_self 0 ⟨ha_sol, hb_sol⟩, harc.2.2.1]
    have hf_at : ContinuousAt (fun p : ℝ × ℝ => (f_ode ((), p)).2) ((fun q : ℝ × ℝ => γ_fn q.1 q.2) (m_star, (0 : ℝ))) := by
      have hf2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (f_ode ((), p)).2) {p | 0 < p.1} :=
        contDiff_snd.comp_contDiffOn (hf_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hp => hp)
      have hmem_p : ({p : ℝ × ℝ | 0 < p.1} : Set (ℝ × ℝ)) ∈ 𝓝 ((fun q : ℝ × ℝ => γ_fn q.1 q.2) (m_star, (0 : ℝ))) :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds (by dsimp only; rw [hval0]; exact hm_pos)
      exact hf2.continuousOn.continuousAt hmem_p
    exact ContinuousAt.comp (f := fun q : ℝ × ℝ => γ_fn q.1 q.2) hf_at hγ_at0
  have hev_ψ : ∀ᶠ q : ℝ × ℝ in 𝓝 (m_star, 0), 0 < (f_ode ((), γ_fn q.1 q.2)).2 := by
    refine hψ_at.eventually (Ioi_mem_nhds ?_)
    have hval0 : γ_fn m_star 0 = (m_star, 0) := by rw [hγ_self 0 ⟨ha_sol, hb_sol⟩, harc.2.2.1]
    dsimp only; rw [hval0]; simpa [f_ode, lienardRHS_eq_lp] using hFm
  obtain ⟨r_v0, hr_v0_pos, hr_v0_spec⟩ := Metric.eventually_nhds_iff.1 hev_ψ
  have hev_vT : ∀ᶠ t in 𝓝 T_star, 0 < (γ_star t).2 :=
    (harc.2.2.2.2.1 T_star ⟨by linarith [harc.1, harc.2.1], by linarith [harc.2.1]⟩).2.continuousAt.snd.eventually
      (Ioi_mem_nhds hv_star_pos)
  obtain ⟨r_vT, hr_vT_pos, hr_vT_spec⟩ := Metric.eventually_nhds_iff.1 hev_vT
  let η : ℝ := min (min (r_v0 / 2) (T_star / 2)) (δ_star / 4)
  have hη_pos : 0 < η := lt_min (lt_min (half_pos hr_v0_pos) (half_pos harc.1)) (by linarith [harc.2.1])
  let δ₂ : ℝ := min (r_vT / 2) (δ_star / 4)
  have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hr_vT_pos) (by linarith [harc.2.1])
  have hη_lt_T : η < T_star + δ₂ := by
    have : η ≤ T_star / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [harc.1, hδ₂_pos]
  have hv_pos_mid : ∀ t ∈ Set.Icc η (T_star + δ₂), 0 < (γ_star t).2 := fun t ht => by
    rcases le_or_gt t T_star with hle | hgt
    · exact (harc.2.2.2.2.2 t ⟨hη_pos.trans_le ht.1, hle⟩).1
    · refine hr_vT_spec ?_
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hgt)]
      linarith [ht.2, min_le_left (r_vT / 2) (δ_star / 4), hr_vT_pos]
  have hcont_γT : ContinuousOn (fun t => (γ_star t).2) (Set.Icc η (T_star + δ₂)) := fun t ht =>
    (harc.2.2.2.2.1 t ⟨by linarith [hη_pos, ht.1, harc.2.1],
      by linarith [ht.2, min_le_right (r_vT / 2) (δ_star / 4), harc.2.1]⟩).2.continuousAt.snd.continuousWithinAt
  obtain ⟨t_min, ht_min_mem, ht_min_is⟩ := isCompact_Icc.exists_isMinOn
    ⟨η, left_mem_Icc.2 hη_lt_T.le⟩ hcont_γT
  let v_min : ℝ := (γ_star t_min).2
  have hv_min_pos : 0 < v_min := hv_pos_mid t_min ht_min_mem
  have hm_nhds : {m : ℝ | ((), (m, (0 : ℝ))) ∈ W_p} ∈ 𝓝 m_star :=
    (hWp_open.preimage (continuous_const.prodMk
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))))).mem_nhds hWp_mem
  obtain ⟨r_m0, hr_m0_pos, hr_m0_spec⟩ := Metric.mem_nhds_iff.1 hm_nhds
  let r_box : ℝ := r_m0 / 2
  have hr_box_pos : 0 < r_box := half_pos hr_m0_pos
  have hsub_box : (Set.Icc (m_star - r_box) (m_star + r_box) ×ˢ Set.Icc η (T_star + δ₂)) ⊆
      ({m | ((), (m, (0 : ℝ))) ∈ W_p} ×ˢ Set.Ioo a_sol b_sol) := fun q hq => by
    refine ⟨hr_m0_spec (Metric.mem_ball.2 ?_), ⟨by linarith [hη_pos, hq.2.1, ha_sol], ?_⟩⟩
    · rw [Real.dist_eq]; dsimp [r_box] at hq
      exact (abs_sub_le_iff.2 ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩).trans_lt (half_lt_self hr_m0_pos)
    · dsimp [b_sol]
      linarith [hq.2.2, min_le_right (r_vT / 2) (δ_star / 4), harc.2.1]
  have huc : UniformContinuousOn (fun q : ℝ × ℝ => (γ_fn q.1 q.2).2)
      (Set.Icc (m_star - r_box) (m_star + r_box) ×ˢ Set.Icc η (T_star + δ₂)) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      ((continuous_snd.comp_continuousOn hcont_γ).mono hsub_box)
  obtain ⟨δ_u, hδu_pos, hδu_spec⟩ := Metric.uniformContinuousOn_iff.1 huc (v_min / 2) (half_pos hv_min_pos)
  have hg_cont_zm : ContinuousAt g (z_star, m_star) := hg_cd.continuousOn.continuousAt (hUzm_open.mem_nhds hzm_mem)
  have hev_zm : ∀ᶠ q : ℝ × ℝ in 𝓝 (z_star, m_star),
      q ∈ U_zm ∧ 0 < q.2 ∧ q.2 < q.1 ∧ (η < g q ∧ g q < T_star + δ₂) ∧
      |q.2 - m_star| < min (min (r_v0 / 2) r_box) δ_u := by
    have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (z_star, m_star), q ∈ U_zm := hUzm_open.mem_nhds hzm_mem
    have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (z_star, m_star), 0 < q.2 :=
      continuous_snd.continuousAt.eventually (Ioi_mem_nhds hm_pos)
    have h3 : ∀ᶠ q : ℝ × ℝ in 𝓝 (z_star, m_star), q.2 < q.1 := by
      have hpos : 0 < z_star - m_star :=
        sub_pos.2 (harc.2.2.2.1 ▸ (harc.2.2.2.2.2 T_star ⟨harc.1, le_rfl⟩).2.1)
      exact ((continuous_fst.sub continuous_snd).continuousAt.eventually (Ioi_mem_nhds hpos)).mono
        fun _ h => sub_pos.1 h
    have hg_lo : η < g (z_star, m_star) := by
      rw [hg_self]; exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self harc.1))
    have hg_hi : g (z_star, m_star) < T_star + δ₂ := by
      rw [hg_self]; linarith [hδ₂_pos]
    have h4 : ∀ᶠ q : ℝ × ℝ in 𝓝 (z_star, m_star), η < g q ∧ g q < T_star + δ₂ :=
      hg_cont_zm.eventually (Ioo_mem_nhds hg_lo hg_hi)
    have h5 : ∀ᶠ q : ℝ × ℝ in 𝓝 (z_star, m_star), |q.2 - m_star| < min (min (r_v0 / 2) r_box) δ_u := by
      have hm_ev : ∀ᶠ y : ℝ in 𝓝 m_star, y ∈ Metric.ball m_star (min (min (r_v0 / 2) r_box) δ_u) :=
        Metric.ball_mem_nhds m_star (lt_min (lt_min (half_pos hr_v0_pos) hr_box_pos) hδu_pos)
      exact (continuous_snd.continuousAt.eventually hm_ev).mono fun q hq => by
        rwa [Metric.mem_ball, Real.dist_eq] at hq
    exact h1.and (h2.and (h3.and (h4.and h5)))
  rcases mem_nhds_iff.1 hev_zm with ⟨W₀, hW₀_sub, hW₀_open, hW₀_mem⟩
  refine ⟨⟨T_star, δ_star, γ_star, harc, a_sol, b_sol, ha_sol, hb_sol, hab_sol, sol,
    W_p, hWp_open, hWp_mem, hWp_joint, hWp_pos, hWp_zero, hWp_deriv,
    W₀, g, hW₀_open, hW₀_mem, hg_cd.mono (fun q hq => (hW₀_sub hq).1), hg_self,
    fun q hq => hη_pos.trans (hW₀_sub hq).2.2.2.1.1,
    fun q hq => lt_trans (hW₀_sub hq).2.2.2.1.2
      (by dsimp [b_sol, δ₂]; linarith [min_le_right (r_vT / 2) (δ_star / 4), harc.2.1]),
    fun q hq => (hg_mem q (hW₀_sub hq).1).1.1, ?_⟩⟩
  intro q hq
  rcases hW₀_sub hq with ⟨hq_U, _, _, ⟨hT_gt_η, hT_lt_bd⟩, hm_ball⟩
  have hWp_m : ((), (q.2, (0 : ℝ))) ∈ W_p := (hg_mem q hq_U).1.1
  have h_ode : ∀ t ∈ Set.Ioo (-(δ_star / 4)) (g q + δ_star / 4),
      0 < (γ_fn q.2 t).1 ∧ HasDerivAt (γ_fn q.2) (f_ode ((), γ_fn q.2 t)) t := by
    intro t ht
    have ht_oo : t ∈ Set.Ioo a_sol b_sol :=
      ⟨by dsimp [a_sol]; linarith [ht.1, harc.2.1],
        by dsimp [b_sol]; linarith [ht.2, hT_lt_bd, min_le_right (r_vT / 2) (δ_star / 4)]⟩
    have ht_cc : t ∈ Set.Icc a_sol b_sol := ⟨ht_oo.1.le, ht_oo.2.le⟩
    have hcl : clampIcc a_sol b_sol hab_sol t = ⟨t, ht_cc⟩ :=
      Subtype.ext (clampIcc_of_mem hab_sol ht_cc)
    refine ⟨?_, ?_⟩
    · dsimp [γ_fn]; rw [hcl]; exact hWp_pos _ hWp_m ⟨t, ht_cc⟩
    · simpa [γ_fn, hcl] using
        (hWp_deriv _ hWp_m ⟨t, ht_cc⟩).hasDerivAt (Icc_mem_nhds ht_oo.1 ht_oo.2)
  have hγ_0 : γ_fn q.2 0 = (q.2, 0) := by
    dsimp [γ_fn]
    have hcl : clampIcc a_sol b_sol hab_sol 0 = ⟨0, ha_sol.le, hb_sol.le⟩ :=
      Subtype.ext (clampIcc_of_mem hab_sol ⟨ha_sol.le, hb_sol.le⟩)
    rw [hcl]; exact hWp_zero _ hWp_m
  have hγ_T : (γ_fn q.2 (g q)).1 = q.1 := by
    have hΦg := (hg_mem q hq_U).2.2
    dsimp [Φ] at hΦg
    linarith [hΦg]
  have hv_pos_on : ∀ t ∈ Set.Ioc 0 (g q), 0 < (γ_fn q.2 t).2 := fun t ht => by
    rcases le_or_gt t η with hle | hgt
    · have hv_cont : ContinuousOn (fun s => (γ_fn q.2 s).2) (Set.Icc 0 t) := fun s hs =>
        (h_ode s ⟨by linarith [hs.1, harc.2.1],
          by linarith [hs.2, ht.2, harc.2.1]⟩).2.continuousAt.snd.continuousWithinAt
      have hv_deriv_pos : ∀ s ∈ interior (Set.Icc 0 t), 0 < deriv (fun s => (γ_fn q.2 s).2) s := by
        intro s hs
        rw [interior_Icc] at hs
        have hode := (h_ode s ⟨by linarith [hs.1, harc.2.1], by linarith [hs.2, ht.2, harc.2.1]⟩).2
        have hd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ_fn q.2 s)).comp_hasDerivAt s hode
        dsimp only [Function.comp_def] at hd
        rw [hd.deriv]
        refine @hr_v0_spec (q.2, s) ?_
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs.1]
        have hm_lt : |q.2 - m_star| < r_v0 := by
          have h1 : |q.2 - m_star| < r_v0 / 2 :=
            hm_ball.trans_le ((min_le_left _ _).trans (min_le_left _ _))
          linarith [hr_v0_pos]
        have hs_lt : s < r_v0 := by
          have hη_le : η ≤ r_v0 / 2 := (min_le_left _ _).trans (min_le_left _ _)
          linarith [hs.2, hle, hr_v0_pos]
        exact max_lt hm_lt hs_lt
      have hv_mono : StrictMonoOn (fun s => (γ_fn q.2 s).2) (Set.Icc 0 t) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 t) hv_cont hv_deriv_pos
      simpa [hγ_0] using hv_mono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
    · have ht_mid : t ∈ Set.Icc η (T_star + δ₂) := ⟨hgt.le, ht.2.trans hT_lt_bd.le⟩
      have hm_abs := abs_sub_le_iff.1 (hm_ball.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
      have hm_box : q.2 ∈ Set.Icc (m_star - r_box) (m_star + r_box) :=
        ⟨by linarith [hm_abs.2], by linarith [hm_abs.1]⟩
      have hdiff : dist (γ_fn q.2 t).2 (γ_fn m_star t).2 < v_min / 2 := by
        refine hδu_spec (q.2, t) ⟨hm_box, ht_mid⟩ (m_star, t)
          ⟨⟨by linarith, by linarith⟩, ht_mid⟩ ?_
        rw [Prod.dist_eq, Real.dist_eq, dist_self]
        exact max_lt (hm_ball.trans_le (min_le_right _ _)) hδu_pos
      have hv_star_ge : v_min ≤ (γ_fn m_star t).2 := by
        rw [hγ_self t ⟨by linarith [hη_pos, hgt, ha_sol], by dsimp [b_sol]; linarith [ht_mid.2, min_le_right (r_vT / 2) (δ_star / 4), harc.2.1]⟩]
        exact ht_min_is ht_mid
      rw [Real.dist_eq] at hdiff
      linarith [(abs_lt.1 hdiff).1]
  have hz_strict : StrictMonoOn (fun s => (γ_fn q.2 s).1) (Set.Icc 0 (g q)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (g q))
      (fun s hs => (h_ode s ⟨by linarith [hs.1, harc.2.1],
        by linarith [hs.2, harc.2.1]⟩).2.continuousAt.fst.continuousWithinAt)
      fun s hs => by
        rw [interior_Icc] at hs
        have hode := (h_ode s ⟨by linarith [hs.1, harc.2.1], by linarith [hs.2, harc.2.1]⟩).2
        have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ_fn q.2 s)).comp_hasDerivAt s hode
        have hd' : deriv (fun u => (γ_fn q.2 u).1) s = (γ_fn q.2 s).2 := by
          simpa [Function.comp_def, f_ode, lienardRHS_eq_lp] using hd.deriv
        rw [hd']
        exact hv_pos_on s ⟨hs.1, hs.2.le⟩
  refine ⟨hη_pos.trans hT_gt_η, div_pos harc.2.1 (by norm_num), hγ_0, hγ_T, h_ode, fun t ht => ?_⟩
  refine ⟨hv_pos_on t ht, ?_, ?_⟩
  · simpa [hγ_0] using hz_strict ⟨le_rfl, (hη_pos.trans hT_gt_η).le⟩ ⟨ht.1.le, ht.2⟩ ht.1
  · rw [← hγ_T]
    exact hz_strict.monotoneOn ⟨ht.1.le, ht.2⟩ ⟨(hη_pos.trans hT_gt_η).le, le_rfl⟩ ht.2

theorem innerBranch_joint_contDiffAt {lp : LienardParams} {σ_s a z₀ z_star m_star : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m_star) (hmz : m_star < z_star) (hzz₀ : z_star ≤ z₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => innerTime lp σ_s q.1 q.2) (z_star, m_star) ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => vBranch lp σ_s q.1 q.2) (z_star, m_star) ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => thetaBranch lp σ_s q.1 q.2) (z_star, m_star) := by
  obtain ⟨T_star, δ_star, γ_star, harc⟩ := exists_innerArc_of_bounds lp ib hσs ham hmz hzz₀
  obtain ⟨st⟩ := exists_innerLocalSetup lp σ_s z_star m_star harc
    (ib.hF_pos ⟨ham, (hmz.trans_le hzz₀).le⟩)
  have hg_ev : (fun q : ℝ × ℝ => innerTime lp σ_s q.1 q.2) =ᶠ[𝓝 (z_star, m_star)] st.g := by
    filter_upwards [st.hW₀_open.mem_nhds st.hW₀_mem] with q hq
    exact innerTime_eq_of_isInnerArc (st.hW₀_arc q hq)
  have hv_eq : (fun q : ℝ × ℝ => vBranch lp σ_s q.1 q.2) =ᶠ[𝓝 (z_star, m_star)]
      fun q => (st.sol.solMap ((), (q.2, (0 : ℝ))) (clampIcc st.a_sol st.b_sol st.hab_sol (st.g q))).2 := by
    filter_upwards [st.hW₀_open.mem_nhds st.hW₀_mem] with q hq
    exact vBranch_eq_of_isInnerArc (st.hW₀_arc q hq)
  have hg_cd_at : ContDiffAt ℝ (⊤ : ℕ∞) st.g (z_star, m_star) :=
    st.hg_cd.contDiffAt (st.hW₀_open.mem_nhds st.hW₀_mem)
  have hv_cd_at : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ => (st.sol.solMap ((), (q.2, (0 : ℝ)))
        (clampIcc st.a_sol st.b_sol st.hab_sol (st.g q))).2) (z_star, m_star) := by
    have hmap_at : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : ℝ × ℝ => (st.g q, ((), (q.2, (0 : ℝ))))) (z_star, m_star) :=
      hg_cd_at.prodMk ((contDiffAt_const (c := ())).prodMk
        (contDiffAt_snd.prodMk (contDiffAt_const (c := (0 : ℝ)))))
    have hj_at : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Unit × (ℝ × ℝ) => st.sol.solMap p.2 (clampIcc st.a_sol st.b_sol st.hab_sol p.1))
        (st.g (z_star, m_star), ((), (m_star, (0 : ℝ)))) := by
      refine st.hWp_joint.contDiffAt ((isOpen_Ioo.prod st.hWp_open).mem_nhds ?_)
      exact ⟨⟨st.ha_sol.trans (st.hg_pos _ st.hW₀_mem), st.hg_lt_b _ st.hW₀_mem⟩,
        st.hW₀_Wp _ st.hW₀_mem⟩
    have hj_comp := hj_at.comp (z_star, m_star) hmap_at
    exact contDiffAt_snd.comp (z_star, m_star) hj_comp
  have hT_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => innerTime lp σ_s q.1 q.2) (z_star, m_star) :=
    hg_cd_at.congr_of_eventuallyEq hg_ev
  have hv_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => vBranch lp σ_s q.1 q.2) (z_star, m_star) :=
    hv_cd_at.congr_of_eventuallyEq hv_eq
  have hθ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => thetaBranch lp σ_s q.1 q.2) (z_star, m_star) :=
    (hv_cd.pow 2).div_const 2
  exact ⟨hT_cd, hv_cd, hθ_cd⟩

lemma hasDerivAt_vBranch_and_thetaBranch_z {lp : LienardParams} {σ_s a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    HasDerivAt (fun x => innerTime lp σ_s x m) (1 / vBranch lp σ_s z m) z ∧
    HasDerivAt (fun x => vBranch lp σ_s x m)
      ((lp.F z + σ_s * lp.G z * vBranch lp σ_s z m) / vBranch lp σ_s z m) z ∧
    HasDerivAt (fun x => thetaBranch lp σ_s x m)
      (lp.F z + σ_s * lp.G z * vBranch lp σ_s z m) z := by
  obtain ⟨T_star, δ_star, γ_star, harc⟩ := exists_innerArc_of_bounds lp ib hσs ham hmz hzz₀
  obtain ⟨st⟩ := exists_innerLocalSetup lp σ_s z m harc (ib.hF_pos ⟨ham, (hmz.trans_le hzz₀).le⟩)
  have hcd := innerBranch_joint_contDiffAt ib hσs ham hmz hzz₀
  have hslice : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => (x, m)) z := contDiffAt_id.prodMk contDiffAt_const
  have hT_der : HasDerivAt (fun x => innerTime lp σ_s x m)
      (deriv (fun x => innerTime lp σ_s x m) z) z := by
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) ((fun q : ℝ × ℝ => innerTime lp σ_s q.1 q.2) ∘ fun x => (x, m)) z :=
      hcd.1.comp z hslice
    exact (hc.differentiableAt (by simp)).hasDerivAt
  have hv_der : HasDerivAt (fun x => vBranch lp σ_s x m)
      (deriv (fun x => vBranch lp σ_s x m) z) z := by
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) ((fun q : ℝ × ℝ => vBranch lp σ_s q.1 q.2) ∘ fun x => (x, m)) z :=
      hcd.2.1.comp z hslice
    exact (hc.differentiableAt (by simp)).hasDerivAt
  have hγ_eq : ∀ᶠ x in 𝓝 z,
      (st.γ_star (innerTime lp σ_s x m)).1 = x ∧
      (st.γ_star (innerTime lp σ_s x m)).2 = vBranch lp σ_s x m := by
    have hmem : ∀ᶠ x in 𝓝 z, (x, m) ∈ st.W₀ :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (st.hW₀_open.mem_nhds st.hW₀_mem)
    filter_upwards [hmem] with x hx
    have hτ_eq : innerTime lp σ_s x m = st.g (x, m) := innerTime_eq_of_isInnerArc (st.hW₀_arc (x, m) hx)
    have hτ_oo : innerTime lp σ_s x m ∈ Set.Ioo st.a_sol st.b_sol := by
      rw [hτ_eq]; exact ⟨st.ha_sol.trans (st.hg_pos _ hx), st.hg_lt_b _ hx⟩
    have hcl : clampIcc st.a_sol st.b_sol st.hab_sol (innerTime lp σ_s x m) =
        ⟨innerTime lp σ_s x m, hτ_oo.1.le, hτ_oo.2.le⟩ :=
      Subtype.ext (clampIcc_of_mem st.hab_sol ⟨hτ_oo.1.le, hτ_oo.2.le⟩)
    have hself := st.sol.solMap_self ⟨innerTime lp σ_s x m, hτ_oo.1.le, hτ_oo.2.le⟩
    have harc_x := st.hW₀_arc (x, m) hx
    rw [← hτ_eq] at harc_x
    have hfst : (st.sol.solMap ((), (m, (0 : ℝ))) (clampIcc st.a_sol st.b_sol st.hab_sol (innerTime lp σ_s x m))).1 = x :=
      harc_x.2.2.2.1
    have hsnd : (st.sol.solMap ((), (m, (0 : ℝ))) (clampIcc st.a_sol st.b_sol st.hab_sol (innerTime lp σ_s x m))).2 =
        vBranch lp σ_s x m :=
      (vBranch_eq_of_isInnerArc harc_x).symm
    rw [hcl, hself] at hfst hsnd
    exact ⟨hfst, hsnd⟩
  have hT_star_eq : innerTime lp σ_s z m = st.T_star := innerTime_eq_of_isInnerArc st.harc
  have hv_star_eq : (st.γ_star st.T_star).2 = vBranch lp σ_s z m :=
    (vBranch_eq_of_isInnerArc st.harc).symm
  have hode_T := (st.harc.2.2.2.2.1 st.T_star ⟨by linarith [st.harc.1, st.harc.2.1],
    by linarith [st.harc.2.1]⟩).2
  have hdz_T : HasDerivAt (fun t => (st.γ_star t).1) (vBranch lp σ_s z m) (innerTime lp σ_s z m) := by
    rw [hT_star_eq, ← hv_star_eq]
    have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := st.γ_star st.T_star)).comp_hasDerivAt st.T_star hode_T
    simpa [Function.comp_def, lienardRHS_eq_lp] using hd
  have hdv_T : HasDerivAt (fun t => (st.γ_star t).2)
      (lp.F z + σ_s * lp.G z * vBranch lp σ_s z m) (innerTime lp σ_s z m) := by
    rw [hT_star_eq]
    have hd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := st.γ_star st.T_star)).comp_hasDerivAt st.T_star hode_T
    simpa [Function.comp_def, lienardRHS_eq_lp, st.harc.2.2.2.1, hv_star_eq] using hd
  have hcomp_z : HasDerivAt id (vBranch lp σ_s z m * deriv (fun x => innerTime lp σ_s x m) z) z := by
    refine (hdz_T.comp z hT_der).congr_of_eventuallyEq ?_
    filter_upwards [hγ_eq] with x hx
    exact hx.1.symm
  have hT_mul : vBranch lp σ_s z m * deriv (fun x => innerTime lp σ_s x m) z = 1 :=
    (HasDerivAt.unique hcomp_z (hasDerivAt_id z))
  have hv_pos : 0 < vBranch lp σ_s z m := vBranch_pos ib hσs ham hmz hzz₀
  have hT_d_val : deriv (fun x => innerTime lp σ_s x m) z = 1 / vBranch lp σ_s z m := by
    field_simp [hv_pos.ne']; linarith
  have hcomp_v : HasDerivAt (fun x => vBranch lp σ_s x m)
      ((lp.F z + σ_s * lp.G z * vBranch lp σ_s z m) * deriv (fun x => innerTime lp σ_s x m) z) z := by
    refine (hdv_T.comp z hT_der).congr_of_eventuallyEq ?_
    filter_upwards [hγ_eq] with x hx
    exact hx.2.symm
  have hv_d_val : deriv (fun x => vBranch lp σ_s x m) z =
      (lp.F z + σ_s * lp.G z * vBranch lp σ_s z m) / vBranch lp σ_s z m := by
    have heq := HasDerivAt.unique hcomp_v hv_der
    rw [hT_d_val] at heq; rw [← heq]; ring
  have hv_der' : HasDerivAt (fun x => vBranch lp σ_s x m)
      ((lp.F z + σ_s * lp.G z * vBranch lp σ_s z m) / vBranch lp σ_s z m) z :=
    hv_d_val ▸ hv_der
  have hθ_d_val : HasDerivAt (fun x => thetaBranch lp σ_s x m)
      (lp.F z + σ_s * lp.G z * vBranch lp σ_s z m) z := by
    have hpow := (hv_der'.mul hv_der').div_const 2
    have heq_f : (fun x => thetaBranch lp σ_s x m) = fun x => (vBranch lp σ_s x m * vBranch lp σ_s x m) / 2 := by
      ext x; simp [thetaBranch, sq]
    rw [heq_f]; convert hpow using 1; field_simp [hv_pos.ne']; ring
  rw [hT_d_val] at hT_der
  exact ⟨hT_der, hv_der', hθ_d_val⟩

private lemma continuousOn_deriv_Ioi {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioi 0)) :
    ContinuousOn (deriv f) (Set.Ioi 0) := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (derivWithin f (Set.Ioi 0)) (Set.Ioi 0) :=
    hf.derivWithin isOpen_Ioi.uniqueDiffOn (by simp)
  intro x hx
  have heq : derivWithin f (Set.Ioi 0) =ᶠ[𝓝 x] deriv f := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact derivWithin_of_isOpen isOpen_Ioi hy
  exact ((hd.continuousOn x hx).continuousAt (isOpen_Ioi.mem_nhds hx) |>.congr heq).continuousWithinAt

private lemma inner_wronskian_ode {lp : LienardParams} {σ_s m z : ℝ}
    (st : InnerLocalSetup lp σ_s z m) :
    let V : ℝ → ℝ × ℝ := fun t =>
      (fderiv ℝ (fun x : ℝ × ℝ => st.sol.solMap ((), x)) (m, (0 : ℝ)) ((1 : ℝ), (0 : ℝ)))
        (clampIcc st.a_sol st.b_sol st.hab_sol t)
    (st.γ_star st.T_star).2 * (V st.T_star).2 -
        (lp.F z + σ_s * lp.G z * (st.γ_star st.T_star).2) * (V st.T_star).1 =
      -lp.F m * Real.exp (∫ t in (0 : ℝ)..st.T_star, σ_s * lp.G (st.γ_star t).1) := by
  intro V
  let W_lin := fderiv ℝ (fun x : ℝ × ℝ => st.sol.solMap ((), x)) (m, (0 : ℝ)) ((1 : ℝ), (0 : ℝ))
  let z_fn : ℝ → ℝ := fun t => (st.γ_star t).1
  let v_fn : ℝ → ℝ := fun t => (st.γ_star t).2
  let dz_fn : ℝ → ℝ := fun t => (V t).1
  let dv_fn : ℝ → ℝ := fun t => (V t).2
  let vp_fn : ℝ → ℝ := fun t => lp.F (z_fn t) + σ_s * lp.G (z_fn t) * v_fn t
  let Ψ : ℝ → ℝ := fun t => v_fn t * dv_fn t - vp_fn t * dz_fn t
  have hT_pos : 0 < st.T_star := st.harc.1
  have hT_lt_b : st.T_star < st.b_sol := st.hg_eq ▸ st.hg_lt_b _ st.hW₀_mem
  have hγ_oo : ∀ t ∈ Set.Ioo st.a_sol st.b_sol,
      0 < z_fn t ∧ HasDerivAt st.γ_star (v_fn t, vp_fn t) t := by
    intro t ht
    have ht_cc : t ∈ Set.Icc st.a_sol st.b_sol := ⟨ht.1.le, ht.2.le⟩
    have hpos : 0 < z_fn t := by
      have hp := st.hWp_pos ((), (m, (0 : ℝ))) st.hWp_mem ⟨t, ht_cc⟩
      simpa [z_fn, st.sol.solMap_self ⟨t, ht_cc⟩] using hp
    have hdw := st.hWp_deriv ((), (m, (0 : ℝ))) st.hWp_mem ⟨t, ht_cc⟩
    have hcon : (fun s => st.sol.solMap ((), (m, (0 : ℝ))) (clampIcc st.a_sol st.b_sol st.hab_sol s)) =ᶠ[𝓝 t]
        st.γ_star := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hcl : clampIcc st.a_sol st.b_sol st.hab_sol s = ⟨s, hs.1.le, hs.2.le⟩ :=
        Subtype.ext (clampIcc_of_mem st.hab_sol ⟨hs.1.le, hs.2.le⟩)
      rw [hcl, st.sol.solMap_self]
    have hda : HasDerivAt st.γ_star
        (lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), st.γ_star t)) t := by
      have hda0 := (hdw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_of_eventuallyEq hcon.symm
      simpa [st.sol.solMap_self ⟨t, ht_cc⟩] using hda0
    rw [lienardRHS_eq_lp] at hda
    exact ⟨hpos, hda⟩
  let DF : ℝ → (ℝ × ℝ) →L[ℝ] ℝ × ℝ := fun s =>
    fderiv ℝ (fun y : ℝ × ℝ => lienardRHS ((lpToFParam lp, (lp.A, lp.B, lp.C), σ_s), y)) (st.γ_star s)
  let L : ℝ → ℝ × ℝ := fun s => DF s (V s)
  have hDF_eq : ∀ s ∈ Set.Ioo st.a_sol st.b_sol, L s =
      (dv_fn s, (deriv lp.F (z_fn s) + σ_s * deriv lp.G (z_fn s) * v_fn s) * dz_fn s +
        σ_s * lp.G (z_fn s) * dv_fn s) := by
    intro s hs
    have hfd := lienardRHS_hasFDerivAt_spatial lp σ_s (v := v_fn s) (hγ_oo s hs).1
    have hfeq : DF s = _ := hfd.fderiv
    change (DF s) (V s) = _
    rw [hfeq]
    ext <;> simp [dz_fn, dv_fn, z_fn, v_fn, smul_eq_mul]
  have hz_cont_oo : ContinuousOn z_fn (Set.Ioo st.a_sol st.b_sol) := fun s hs =>
    (hγ_oo s hs).2.continuousAt.fst.continuousWithinAt
  have hv_cont_oo : ContinuousOn v_fn (Set.Ioo st.a_sol st.b_sol) := fun s hs =>
    (hγ_oo s hs).2.continuousAt.snd.continuousWithinAt
  have hV_cont : Continuous V := W_lin.continuous.comp (continuous_clampIcc st.a_sol st.b_sol st.hab_sol)
  have hL_cont_oo : ContinuousOn L (Set.Ioo st.a_sol st.b_sol) := by
    have hF_c := lp.contDiffOn_F_G.1.continuousOn
    have hG_c := lp.contDiffOn_F_G.2.continuousOn
    have hdF_c := continuousOn_deriv_Ioi lp.contDiffOn_F_G.1
    have hdG_c := continuousOn_deriv_Ioi lp.contDiffOn_F_G.2
    have h_rhs : ContinuousOn (fun s =>
        (dv_fn s, (deriv lp.F (z_fn s) + σ_s * deriv lp.G (z_fn s) * v_fn s) * dz_fn s +
          σ_s * lp.G (z_fn s) * dv_fn s)) (Set.Ioo st.a_sol st.b_sol) := by
      refine ContinuousOn.prodMk hV_cont.snd.continuousOn ?_
      have hz_mem : ∀ s ∈ Set.Ioo st.a_sol st.b_sol, z_fn s ∈ Set.Ioi 0 := fun s hs => (hγ_oo s hs).1
      have h1 := hdF_c.comp hz_cont_oo hz_mem
      have h2 : ContinuousOn (fun s => σ_s * deriv lp.G (z_fn s) * v_fn s) (Set.Ioo st.a_sol st.b_sol) :=
        ((continuousOn_const.mul (hdG_c.comp hz_cont_oo hz_mem)).mul hv_cont_oo)
      have h3 := (h1.add h2).mul hV_cont.fst.continuousOn
      have h4 : ContinuousOn (fun s => σ_s * lp.G (z_fn s) * dv_fn s) (Set.Ioo st.a_sol st.b_sol) :=
        (continuousOn_const.mul (hG_c.comp hz_cont_oo hz_mem)).mul hV_cont.snd.continuousOn
      exact h3.add h4
    exact h_rhs.congr fun s hs => hDF_eq s hs
  have hV_deriv : ∀ t ∈ Set.Icc 0 st.T_star, HasDerivAt V (L t) t := by
    intro t ht
    have ht_oo : t ∈ Set.Ioo st.a_sol st.b_sol :=
      ⟨st.ha_sol.trans_le ht.1, ht.2.trans_lt hT_lt_b⟩
    have hsub_oo : Set.uIcc 0 t ⊆ Set.Ioo st.a_sol st.b_sol := by
      rw [Set.uIcc_of_le ht.1]
      intro s hs; exact ⟨st.ha_sol.trans_le hs.1, hs.2.trans_lt (ht.2.trans_lt hT_lt_b)⟩
    have hi : IntervalIntegrable L volume 0 t :=
      (hL_cont_oo.mono hsub_oo).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter L (𝓝 t) volume :=
      hL_cont_oo.stronglyMeasurableAtFilter isOpen_Ioo t ht_oo
    have hca : ContinuousAt L t := hL_cont_oo.continuousAt (isOpen_Ioo.mem_nhds ht_oo)
    have hint := (intervalIntegral.integral_hasDerivAt_right hi hsm hca).const_add ((1 : ℝ), (0 : ℝ))
    refine hint.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht_oo] with s hs
    have hs_cc : s ∈ Set.Icc st.a_sol st.b_sol := ⟨hs.1.le, hs.2.le⟩
    have hcl : clampIcc st.a_sol st.b_sol st.hab_sol s = ⟨s, hs_cc⟩ :=
      Subtype.ext (clampIcc_of_mem st.hab_sol hs_cc)
    dsimp [V]; rw [hcl]
    exact st.sol.variational_integral st.ha_sol.le st.hb_sol.le ((1 : ℝ), (0 : ℝ)) ⟨s, hs_cc⟩
  have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 st.T_star) := by
    have hsub : Set.Icc 0 st.T_star ⊆ Set.Ioo st.a_sol st.b_sol := fun s hs =>
      ⟨st.ha_sol.trans_le hs.1, hs.2.trans_lt hT_lt_b⟩
    have hz_c := hz_cont_oo.mono hsub
    have hv_c := hv_cont_oo.mono hsub
    have hvp_c : ContinuousOn vp_fn (Set.Icc 0 st.T_star) :=
      (lp.contDiffOn_F_G.1.continuousOn.comp hz_c fun s hs => (hγ_oo s (hsub hs)).1).add
        ((continuousOn_const.mul (lp.contDiffOn_F_G.2.continuousOn.comp hz_c fun s hs =>
          (hγ_oo s (hsub hs)).1)).mul hv_c)
    exact (hv_c.mul hV_cont.snd.continuousOn).sub (hvp_c.mul hV_cont.fst.continuousOn)
  have ha_cont : ContinuousOn (fun t => σ_s * lp.G (z_fn t)) (Set.Icc 0 st.T_star) := by
    have hsub : Set.Icc 0 st.T_star ⊆ Set.Ioo st.a_sol st.b_sol := fun s hs =>
      ⟨st.ha_sol.trans_le hs.1, hs.2.trans_lt hT_lt_b⟩
    exact continuousOn_const.mul (lp.contDiffOn_F_G.2.continuousOn.comp (hz_cont_oo.mono hsub)
      fun s hs => (hγ_oo s (hsub hs)).1)
  have hΨ_ode : ∀ t ∈ Set.Ico 0 st.T_star,
      HasDerivWithinAt Ψ ((σ_s * lp.G (z_fn t)) * Ψ t + 0) (Set.Ici t) t := by
    intro t ht
    have ht_oo : t ∈ Set.Ioo st.a_sol st.b_sol :=
      ⟨st.ha_sol.trans_le ht.1, ht.2.trans hT_lt_b⟩
    have ⟨hz_pos, hγ_d⟩ := hγ_oo t ht_oo
    have hz_d : HasDerivAt z_fn (v_fn t) t :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := st.γ_star t)).comp_hasDerivAt t hγ_d
    have hv_d : HasDerivAt v_fn (vp_fn t) t :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := st.γ_star t)).comp_hasDerivAt t hγ_d
    have hV_d := hV_deriv t ⟨ht.1, ht.2.le⟩
    rw [hDF_eq t ht_oo] at hV_d
    have hdz_d : HasDerivAt dz_fn (dv_fn t) t :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := V t)).comp_hasDerivAt t hV_d
    have hdv_d : HasDerivAt dv_fn
        ((deriv lp.F (z_fn t) + σ_s * deriv lp.G (z_fn t) * v_fn t) * dz_fn t +
          σ_s * lp.G (z_fn t) * dv_fn t) t :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := V t)).comp_hasDerivAt t hV_d
    have hF_d : HasDerivAt lp.F (deriv lp.F (z_fn t)) (z_fn t) :=
      ((lp.contDiffOn_F_G.1.differentiableOn (by simp) _ hz_pos).differentiableAt
        (isOpen_Ioi.mem_nhds hz_pos)).hasDerivAt
    have hG_d : HasDerivAt lp.G (deriv lp.G (z_fn t)) (z_fn t) :=
      ((lp.contDiffOn_F_G.2.differentiableOn (by simp) _ hz_pos).differentiableAt
        (isOpen_Ioi.mem_nhds hz_pos)).hasDerivAt
    have hvp_d : HasDerivAt vp_fn
        ((deriv lp.F (z_fn t) + σ_s * deriv lp.G (z_fn t) * v_fn t) * v_fn t +
          σ_s * lp.G (z_fn t) * vp_fn t) t := by
      have hd1 : HasDerivAt (fun s => lp.F (z_fn s)) (deriv lp.F (z_fn t) * v_fn t) t :=
        hF_d.comp t hz_d
      have hd2 : HasDerivAt (fun s => σ_s * lp.G (z_fn s) * v_fn s)
          (σ_s * (deriv lp.G (z_fn t) * v_fn t) * v_fn t + σ_s * lp.G (z_fn t) * vp_fn t) t :=
        ((hG_d.comp t hz_d).const_mul σ_s).mul hv_d
      exact (hd1.add hd2).congr_deriv (by ring)
    have hΨ_d := (hv_d.mul hdv_d).sub (hvp_d.mul hdz_d)
    refine hΨ_d.hasDerivWithinAt.congr_deriv ?_
    dsimp [Ψ]; ring
  have hsol_Ψ := ode_integrating_factor hT_pos.le ha_cont continuousOn_const hΨ_cont hΨ_ode
    st.T_star ⟨hT_pos.le, le_rfl⟩
  have hV_0 : V 0 = ((1 : ℝ), (0 : ℝ)) := by
    have h0_cc : clampIcc st.a_sol st.b_sol st.hab_sol 0 = ⟨0, st.ha_sol.le, st.hb_sol.le⟩ :=
      Subtype.ext (clampIcc_of_mem st.hab_sol ⟨st.ha_sol.le, st.hb_sol.le⟩)
    dsimp [V]; rw [h0_cc]
    have hvi := st.sol.variational_integral st.ha_sol.le st.hb_sol.le ((1 : ℝ), (0 : ℝ))
      ⟨0, st.ha_sol.le, st.hb_sol.le⟩
    simpa using hvi
  have hΨ_0 : Ψ 0 = -lp.F m := by
    have hγ0 : st.γ_star 0 = (m, (0 : ℝ)) := st.harc.2.2.1
    have hv0 : v_fn 0 = 0 := by dsimp [v_fn]; rw [hγ0]
    have hz0 : z_fn 0 = m := by dsimp [z_fn]; rw [hγ0]
    have hdz0 : dz_fn 0 = 1 := by dsimp [dz_fn]; rw [hV_0]
    have hdv0 : dv_fn 0 = 0 := by dsimp [dv_fn]; rw [hV_0]
    dsimp [Ψ, vp_fn]; rw [hv0, hz0, hdz0, hdv0]; ring
  have hzT : z_fn st.T_star = z := st.harc.2.2.2.1
  have hint0 : ∫ s in (0 : ℝ)..st.T_star,
      Real.exp (-∫ r in (0 : ℝ)..s, σ_s * lp.G (st.γ_star r).1) * 0 = 0 := by simp
  rw [hΨ_0, hint0, add_zero] at hsol_Ψ
  dsimp [Ψ, vp_fn, z_fn, v_fn, dz_fn, dv_fn] at hsol_Ψ
  rw [st.harc.2.2.2.1] at hsol_Ψ
  rw [hsol_Ψ, mul_comm]

private lemma hasDerivAt_thetaBranch_wronskian {lp : LienardParams} {σ_s m z : ℝ}
    (st : InnerLocalSetup lp σ_s z m) :
    let V : ℝ → ℝ × ℝ := fun t =>
      (fderiv ℝ (fun x : ℝ × ℝ => st.sol.solMap ((), x)) (m, (0 : ℝ)) ((1 : ℝ), (0 : ℝ)))
        (clampIcc st.a_sol st.b_sol st.hab_sol t)
    HasDerivAt (fun x => thetaBranch lp σ_s z x)
      ((st.γ_star st.T_star).2 * (V st.T_star).2 -
        (lp.F z + σ_s * lp.G z * (st.γ_star st.T_star).2) * (V st.T_star).1) m := by
  intro V
  let φ : ℝ × Unit × (ℝ × ℝ) → ℝ × ℝ :=
    fun p => st.sol.solMap p.2 (clampIcc st.a_sol st.b_sol st.hab_sol p.1)
  have hT_oo : st.T_star ∈ Set.Ioo st.a_sol st.b_sol :=
    ⟨st.ha_sol.trans (st.hg_eq ▸ st.hg_pos _ st.hW₀_mem),
      st.hg_eq ▸ st.hg_lt_b _ st.hW₀_mem⟩
  have hφ_cd : ContDiffAt ℝ (⊤ : ℕ∞) φ (st.T_star, ((), (m, (0 : ℝ)))) :=
    st.hWp_joint.contDiffAt ((isOpen_Ioo.prod st.hWp_open).mem_nhds ⟨hT_oo, st.hWp_mem⟩)
  let D := fderiv ℝ φ (st.T_star, ((), (m, (0 : ℝ))))
  have hD : HasFDerivAt φ D (st.T_star, ((), (m, (0 : ℝ)))) :=
    (hφ_cd.differentiableAt (by simp)).hasFDerivAt
  have hv_star_pos : 0 < (st.γ_star st.T_star).2 :=
    (st.harc.2.2.2.2.2 st.T_star ⟨st.harc.1, le_rfl⟩).1
  have hD_t : D ((1 : ℝ), ((), ((0 : ℝ), (0 : ℝ)))) =
      ((st.γ_star st.T_star).2, lp.F z + σ_s * lp.G z * (st.γ_star st.T_star).2) := by
    let α_t : ℝ → ℝ × Unit × (ℝ × ℝ) := fun t => (t, ((), (m, (0 : ℝ))))
    have hα : HasDerivAt α_t ((1 : ℝ), ((), ((0 : ℝ), (0 : ℝ)))) st.T_star :=
      (hasDerivAt_id st.T_star).prodMk
        ((hasDerivAt_const st.T_star ()).prodMk (hasDerivAt_const st.T_star (m, (0 : ℝ))))
    have hd1 : HasDerivAt (φ ∘ α_t) (D ((1 : ℝ), ((), ((0 : ℝ), (0 : ℝ))))) st.T_star :=
      hD.comp_hasDerivAt st.T_star hα
    have hdw := st.hWp_deriv ((), (m, (0 : ℝ))) st.hWp_mem ⟨st.T_star, hT_oo.1.le, hT_oo.2.le⟩
    have hd2 : HasDerivAt (φ ∘ α_t)
        ((st.γ_star st.T_star).2, lp.F z + σ_s * lp.G z * (st.γ_star st.T_star).2) st.T_star := by
      have hda := hdw.hasDerivAt (Icc_mem_nhds hT_oo.1 hT_oo.2)
      have h_eq_fn : (fun s => st.sol.solMap ((), (m, (0 : ℝ))) (clampIcc st.a_sol st.b_sol st.hab_sol s)) =
          φ ∘ α_t := rfl
      rw [h_eq_fn] at hda
      have hself := st.sol.solMap_self ⟨st.T_star, hT_oo.1.le, hT_oo.2.le⟩
      rwa [hself, lienardRHS_eq_lp, st.harc.2.2.2.1] at hda
    exact HasDerivAt.unique hd1 hd2
  have hD_m : D ((0 : ℝ), ((), ((1 : ℝ), (0 : ℝ)))) = V st.T_star := by
    let α_m : ℝ → ℝ × Unit × (ℝ × ℝ) := fun x => (st.T_star, ((), (x, (0 : ℝ))))
    have hα : HasDerivAt α_m ((0 : ℝ), ((), ((1 : ℝ), (0 : ℝ)))) m :=
      (hasDerivAt_const m st.T_star).prodMk
        ((hasDerivAt_const m ()).prodMk ((hasDerivAt_id m).prodMk (hasDerivAt_const m (0 : ℝ))))
    have hd1 : HasDerivAt (φ ∘ α_m) (D ((0 : ℝ), ((), ((1 : ℝ), (0 : ℝ))))) m :=
      hD.comp_hasDerivAt m hα
    let T_cc : Set.Icc st.a_sol st.b_sol := ⟨st.T_star, hT_oo.1.le, hT_oo.2.le⟩
    have hcl : clampIcc st.a_sol st.b_sol st.hab_sol st.T_star = T_cc :=
      Subtype.ext (clampIcc_of_mem st.hab_sol ⟨hT_oo.1.le, hT_oo.2.le⟩)
    have hsol_diff : DifferentiableAt ℝ (fun x : ℝ × ℝ => st.sol.solMap ((), x)) (m, (0 : ℝ)) :=
      (st.sol.contDiff_solMap.comp (m, (0 : ℝ)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hsol_fd : HasFDerivAt (fun x : ℝ × ℝ => st.sol.solMap ((), x) T_cc)
        ((ContinuousMap.evalCLM ℝ T_cc).comp
          (fderiv ℝ (fun x : ℝ × ℝ => st.sol.solMap ((), x)) (m, (0 : ℝ)))) (m, (0 : ℝ)) := by
      simpa [Function.comp_def] using
        (ContinuousMap.evalCLM ℝ T_cc).hasFDerivAt.comp (m, (0 : ℝ)) hsol_diff.hasFDerivAt
    have hd2 : HasDerivAt (φ ∘ α_m) (V st.T_star) m := by
      have hβ : HasDerivAt (fun x : ℝ => (x, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) m :=
        (hasDerivAt_id m).prodMk (hasDerivAt_const m (0 : ℝ))
      have hcomp := hsol_fd.comp_hasDerivAt m hβ
      change HasDerivAt (fun x => st.sol.solMap ((), (x, (0 : ℝ))) T_cc)
        ((fderiv ℝ (fun x : ℝ × ℝ => st.sol.solMap ((), x)) (m, (0 : ℝ)) ((1 : ℝ), (0 : ℝ))) T_cc) m at hcomp
      simpa [Function.comp_def, φ, α_m, V, hcl] using hcomp
    exact HasDerivAt.unique hd1 hd2
  have hg_cd_m : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => st.g (z, x)) m :=
    (st.hg_cd.contDiffAt (st.hW₀_open.mem_nhds st.hW₀_mem)).comp m
      (contDiffAt_const.prodMk contDiffAt_id)
  let T' : ℝ := deriv (fun x => st.g (z, x)) m
  have hg_d : HasDerivAt (fun x => st.g (z, x)) T' m :=
    (hg_cd_m.differentiableAt (by simp)).hasDerivAt
  let α_zm : ℝ → ℝ × Unit × (ℝ × ℝ) := fun x => (st.g (z, x), ((), (x, (0 : ℝ))))
  have hα_zm : HasDerivAt α_zm (T', ((), ((1 : ℝ), (0 : ℝ)))) m :=
    hg_d.prodMk ((hasDerivAt_const m ()).prodMk ((hasDerivAt_id m).prodMk (hasDerivAt_const m (0 : ℝ))))
  have h_vec : (T', ((), ((1 : ℝ), (0 : ℝ)))) =
      T' • ((1 : ℝ), ((), ((0 : ℝ), (0 : ℝ)))) + ((0 : ℝ), ((), ((1 : ℝ), (0 : ℝ)))) := by
    ext <;> simp
  have hD_val : D (T', ((), ((1 : ℝ), (0 : ℝ)))) =
      (T' * (st.γ_star st.T_star).2 + (V st.T_star).1,
       T' * (lp.F z + σ_s * lp.G z * (st.γ_star st.T_star).2) + (V st.T_star).2) := by
    rw [h_vec, map_add, map_smul, hD_t, hD_m]
    ext <;> simp
  have hφ_comp : HasDerivAt (φ ∘ α_zm) (D (T', ((), ((1 : ℝ), (0 : ℝ))))) m := by
    have hα_m : α_zm m = (st.T_star, ((), (m, (0 : ℝ)))) := by
      dsimp [α_zm]; rw [st.hg_eq]
    rw [← hα_m] at hD
    exact hD.comp_hasDerivAt m hα_zm
  rw [hD_val] at hφ_comp
  have h_nhds_m : ∀ᶠ x in 𝓝 m, (z, x) ∈ st.W₀ :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (st.hW₀_open.mem_nhds st.hW₀_mem)
  have h_fst_zero : T' * (st.γ_star st.T_star).2 + (V st.T_star).1 = 0 := by
    have h_z_d : HasDerivAt (fun x => (φ (α_zm x)).1) (T' * (st.γ_star st.T_star).2 + (V st.T_star).1) m :=
      by simpa [Function.comp_def] using
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := φ (α_zm m))).comp_hasDerivAt m hφ_comp
    have h_const : HasDerivAt (fun x => (φ (α_zm x)).1) 0 m := by
      refine (hasDerivAt_const m z).congr_of_eventuallyEq ?_
      filter_upwards [h_nhds_m] with x hx
      exact (st.hW₀_arc (z, x) hx).2.2.2.1
    exact HasDerivAt.unique h_z_d h_const
  have hv_branch_d : HasDerivAt (fun x => vBranch lp σ_s z x)
      (T' * (lp.F z + σ_s * lp.G z * (st.γ_star st.T_star).2) + (V st.T_star).2) m := by
    have h_v_d : HasDerivAt (fun x => (φ (α_zm x)).2)
        (T' * (lp.F z + σ_s * lp.G z * (st.γ_star st.T_star).2) + (V st.T_star).2) m :=
      by simpa [Function.comp_def] using
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := φ (α_zm m))).comp_hasDerivAt m hφ_comp
    refine h_v_d.congr_of_eventuallyEq ?_
    filter_upwards [h_nhds_m] with x hx
    exact vBranch_eq_of_isInnerArc (st.hW₀_arc (z, x) hx)
  have hv_eq_m : vBranch lp σ_s z m = (st.γ_star st.T_star).2 := vBranch_eq_of_isInnerArc st.harc
  have hθ_d := (hv_branch_d.mul hv_branch_d).div_const 2
  have hθ_fn : (fun x => thetaBranch lp σ_s z x) = fun x => (vBranch lp σ_s z x * vBranch lp σ_s z x) / 2 := by
    ext x; simp [thetaBranch, sq]
  rw [hθ_fn]
  refine hθ_d.congr_deriv ?_
  rw [hv_eq_m]
  have hTz : T' * (st.γ_star st.T_star).2 = -(V st.T_star).1 := by linarith
  calc (((T' * (lp.F z + σ_s * lp.G z * (st.γ_star st.T_star).2) + (V st.T_star).2) * (st.γ_star st.T_star).2 +
      (st.γ_star st.T_star).2 * (T' * (lp.F z + σ_s * lp.G z * (st.γ_star st.T_star).2) + (V st.T_star).2)) / 2)
      = (st.γ_star st.T_star).2 * (V st.T_star).2 +
          (T' * (st.γ_star st.T_star).2) * (lp.F z + σ_s * lp.G z * (st.γ_star st.T_star).2) := by ring
    _ = (st.γ_star st.T_star).2 * (V st.T_star).2 -
          (lp.F z + σ_s * lp.G z * (st.γ_star st.T_star).2) * (V st.T_star).1 := by
        rw [hTz]; ring

private lemma inner_time_weight_integral_eq {lp : LienardParams} {σ_s a z₀ m z T δ M : ℝ}
    {γ : ℝ → ℝ × ℝ} {w : ℝ → ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀)
    (harc : IsInnerArc lp σ_s m z T δ γ)
    (hM_nn : 0 ≤ M) (hw_cont : ContinuousOn w (Set.Ioc m z))
    (hw_bd : ∀ x ∈ Set.Ioc m z, |w x| ≤ M * omega lp x) :
    IntervalIntegrable (fun x => w x / vBranch lp σ_s x m) volume m z ∧
      ∫ t in (0 : ℝ)..T, w (γ t).1 = ∫ x in m..z, w x / vBranch lp σ_s x m := by
  let c_min : ℝ := (ib.c_F / 512) * (m - a)
  have hcmin_pos : 0 < c_min := mul_pos (div_pos ib.hcF_pos (by norm_num)) (sub_pos.2 ham)
  have hv_cont : ContinuousOn (fun x => vBranch lp σ_s x m) (Set.Ioc m z) := fun x hx => by
    have h1 : ContinuousAt (fun q : ℝ × ℝ => vBranch lp σ_s q.1 q.2) (x, m) :=
      (innerBranch_joint_contDiffAt ib hσs ham hx.1 (hx.2.trans hzz₀)).2.1.continuousAt
    have h2 : ContinuousAt (fun y : ℝ => (y, m)) x := continuousAt_id.prodMk continuousAt_const
    exact (ContinuousAt.comp (g := fun q : ℝ × ℝ => vBranch lp σ_s q.1 q.2)
      (f := fun y : ℝ => (y, m)) h1 h2).continuousWithinAt
  have hint_x : IntervalIntegrable (fun x => w x / vBranch lp σ_s x m) volume m z := by
    have h_meas : AEStronglyMeasurable (fun x => w x / vBranch lp σ_s x m)
        (volume.restrict (Set.uIoc m z)) := by
      rw [Set.uIoc_of_le hmz.le]
      refine (hw_cont.div hv_cont fun x hx =>
        (vBranch_pos ib hσs ham hx.1 (hx.2.trans hzz₀)).ne').aestronglyMeasurable measurableSet_Ioc
    have h_dom : IntervalIntegrable (fun x => (M / Real.sqrt c_min) * (x - m) ^ (-(1 / 2 : ℝ)))
        volume m z := by
      have hr : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume (m - m) (z - m) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
      have hr_sub := hr.comp_sub_right m
      rw [sub_add_cancel, sub_add_cancel] at hr_sub
      exact hr_sub.const_mul (M / Real.sqrt c_min)
    refine h_dom.mono_fun' h_meas ?_
    rw [Set.uIoc_of_le hmz.le]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
    have hx_pos : 0 < x := ib.ha_nn.trans_lt (ham.trans hx.1)
    have hω_pos : 0 < omega lp x :=
      Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg lp.hσ_pos (Real.rpow_nonneg hx_pos.le lp.k))
    have hθ := thetaBranch_bounds ib hσs ham hx.1 (hx.2.trans hzz₀)
    have hK1_le : 3 * (16 * Real.sqrt (2 * ib.C_F) / ib.c_F) * ib.e ≤ 1 / 2 := ib.he_small
    have hE_lo := (ib.hE_bd m x ham.le hx.1.le (hx.2.trans hzz₀)).1
    have hxm_pos : 0 < x - m := sub_pos.2 hx.1
    have hma_le : m - a ≤ x - a := sub_le_sub_right hx.1.le a
    have hv_sq_lo : c_min * (x - m) * omega lp x ^ 2 ≤ vBranch lp σ_s x m ^ 2 := by
      have h1 : (1 / 2 : ℝ) * innerE lp x m ≤ thetaBranch lp σ_s x m := by
        have hE_nn : 0 ≤ innerE lp x m := le_trans
          (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg ib.hcF_pos.le (by norm_num))
            hxm_pos.le) (sub_nonneg.2 (ham.le.trans hx.1.le))) (sq_nonneg _)) hE_lo
        have := mul_le_mul_of_nonneg_right (by linarith [hK1_le] : (1 / 2 : ℝ) ≤
          1 - 3 * (16 * Real.sqrt (2 * ib.C_F) / ib.c_F) * ib.e) hE_nn
        exact this.trans hθ.1
      have h2 : c_min * (x - m) * omega lp x ^ 2 ≤ 2 * ((1 / 2 : ℝ) * innerE lp x m) := by
        have h3 : (ib.c_F / 512) * (x - m) * (m - a) * omega lp x ^ 2 ≤
            (ib.c_F / 512) * (x - m) * (x - a) * omega lp x ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hma_le
            (mul_nonneg (div_nonneg ib.hcF_pos.le (by norm_num)) hxm_pos.le)) (sq_nonneg _)
        calc c_min * (x - m) * omega lp x ^ 2
            = (ib.c_F / 512) * (x - m) * (m - a) * omega lp x ^ 2 := by dsimp [c_min]; ring
          _ ≤ (ib.c_F / 512) * (x - m) * (x - a) * omega lp x ^ 2 := h3
          _ ≤ innerE lp x m := hE_lo
          _ = 2 * ((1 / 2 : ℝ) * innerE lp x m) := by ring
      have h4 : thetaBranch lp σ_s x m = vBranch lp σ_s x m ^ 2 / 2 := rfl
      linarith
    have hv_lo : Real.sqrt c_min * Real.sqrt (x - m) * omega lp x ≤ vBranch lp σ_s x m := by
      have hl_nn : 0 ≤ Real.sqrt c_min * Real.sqrt (x - m) * omega lp x :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hω_pos.le
      have hv_pos := vBranch_pos ib hσs ham hx.1 (hx.2.trans hzz₀)
      rw [← Real.sqrt_sq hl_nn, ← Real.sqrt_sq hv_pos.le]
      apply Real.sqrt_le_sqrt
      calc (Real.sqrt c_min * Real.sqrt (x - m) * omega lp x) ^ 2
          = Real.sqrt c_min ^ 2 * Real.sqrt (x - m) ^ 2 * omega lp x ^ 2 := by ring
        _ = c_min * (x - m) * omega lp x ^ 2 := by
            rw [Real.sq_sqrt hcmin_pos.le, Real.sq_sqrt hxm_pos.le]
        _ ≤ vBranch lp σ_s x m ^ 2 := hv_sq_lo
    have hdenom_pos : 0 < Real.sqrt c_min * Real.sqrt (x - m) * omega lp x :=
      mul_pos (mul_pos (Real.sqrt_pos.2 hcmin_pos) (Real.sqrt_pos.2 hxm_pos)) hω_pos
    dsimp only
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (vBranch_pos ib hσs ham hx.1 (hx.2.trans hzz₀))]
    calc |w x| / vBranch lp σ_s x m
        ≤ (M * omega lp x) / vBranch lp σ_s x m := div_le_div_of_nonneg_right (hw_bd x hx)
            (vBranch_pos ib hσs ham hx.1 (hx.2.trans hzz₀)).le
      _ ≤ (M * omega lp x) / (Real.sqrt c_min * Real.sqrt (x - m) * omega lp x) :=
            div_le_div_of_nonneg_left (mul_nonneg hM_nn hω_pos.le) hdenom_pos hv_lo
      _ = (M / Real.sqrt c_min) * (1 / Real.sqrt (x - m)) := by
            field_simp [hω_pos.ne', (Real.sqrt_pos.2 hcmin_pos).ne', (Real.sqrt_pos.2 hxm_pos).ne']
      _ = (M / Real.sqrt c_min) * (x - m) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow (x - m), Real.rpow_neg hxm_pos.le, one_div]
  have hz_cont_0T : ContinuousOn (fun t => (γ t).1) (Set.Icc 0 T) := fun t ht =>
    (harc.2.2.2.2.1 t ⟨by linarith [ht.1, harc.2.1], by linarith [ht.2, harc.2.1]⟩).2.continuousAt.fst.continuousWithinAt
  have ht_lhs_int : IntervalIntegrable (fun t => w (γ t).1) volume 0 T := by
    have hw_t_cont : ContinuousOn (fun t => w (γ t).1) (Set.Ioc 0 T) :=
      hw_cont.comp (hz_cont_0T.mono Set.Ioc_subset_Icc_self) fun t ht => (harc.2.2.2.2.2 t ht).2
    have h_meas : AEStronglyMeasurable (fun t => w (γ t).1) (volume.restrict (Set.uIoc 0 T)) := by
      rw [Set.uIoc_of_le harc.1.le]
      exact hw_t_cont.aestronglyMeasurable measurableSet_Ioc
    have hω_bd : ∃ C, ∀ t ∈ Set.Icc 0 T, omega lp (γ t).1 ≤ C := by
      have hω_c : ContinuousOn (fun t => omega lp (γ t).1) (Set.Icc 0 T) := fun t ht => by
        have hγt := harc.2.2.2.2.1 t ⟨by linarith [ht.1, harc.2.1], by linarith [ht.2, harc.2.1]⟩
        have hz_ca : ContinuousAt (fun s => (γ s).1) t := hγt.2.continuousAt.fst
        have hrpow : ContinuousAt (fun s => lp.σ + (γ s).1 ^ lp.k) t :=
          continuousAt_const.add (hz_ca.rpow continuousAt_const (Or.inl hγt.1.ne'))
        exact (Real.continuous_sqrt.continuousAt.comp hrpow).continuousWithinAt
      obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, harc.1.le⟩ hω_c
      exact ⟨omega lp (γ t_max).1, fun t ht => ht_max ht⟩
    obtain ⟨Cω, hCω⟩ := hω_bd
    refine (intervalIntegrable_const (c := M * Cω)).mono_fun' h_meas ?_
    rw [Set.uIoc_of_le harc.1.le]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    dsimp only
    rw [Real.norm_eq_abs]
    exact (hw_bd _ (harc.2.2.2.2.2 t ht).2).trans
      (mul_le_mul_of_nonneg_left (hCω t ⟨ht.1.le, ht.2⟩) hM_nn)
  have heq_eps : ∀ ε ∈ Set.Ioo 0 T,
      ∫ t in ε..T, w (γ t).1 = ∫ x in (γ ε).1..z, w x / vBranch lp σ_s x m := by
    intro ε hε
    have hεT : ε ≤ T := hε.2.le
    have h_deriv : ∀ t ∈ Set.uIcc ε T, HasDerivAt (fun s => (γ s).1) (γ t).2 t := by
      intro t ht
      rw [Set.uIcc_of_le hεT] at ht
      have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t
        (harc.2.2.2.2.1 t ⟨by linarith [ht.1, hε.1, harc.2.1], by linarith [ht.2, harc.2.1]⟩).2
      simpa [Function.comp_def, lienardRHS_eq_lp] using hd
    have h_v_cont : ContinuousOn (fun t => (γ t).2) (Set.uIcc ε T) := by
      rw [Set.uIcc_of_le hεT]
      intro t ht
      exact (harc.2.2.2.2.1 t ⟨by linarith [ht.1, hε.1, harc.2.1],
        by linarith [ht.2, harc.2.1]⟩).2.continuousAt.snd.continuousWithinAt
    have h_img_sub : (fun t => (γ t).1) '' Set.uIcc ε T ⊆ Set.Ioc m z := by
      rw [Set.uIcc_of_le hεT]
      rintro x ⟨t, ht, rfl⟩
      exact (harc.2.2.2.2.2 t ⟨hε.1.trans_le ht.1, ht.2⟩).2
    have h_g_cont : ContinuousOn (fun x => w x / vBranch lp σ_s x m) ((fun t => (γ t).1) '' Set.uIcc ε T) :=
      (hw_cont.div hv_cont fun x hx =>
        (vBranch_pos ib hσs ham hx.1 (hx.2.trans hzz₀)).ne').mono h_img_sub
    have hsub := intervalIntegral.integral_comp_mul_deriv' h_deriv h_v_cont h_g_cont
    rw [harc.2.2.2.1] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hεT] at ht
    have ht_ioc : t ∈ Set.Ioc 0 T := ⟨hε.1.trans_le ht.1, ht.2⟩
    have hv_eq := innerCurve_v_eq_vBranch harc ht_ioc
    have hv_pos := (harc.2.2.2.2.2 t ht_ioc).1
    dsimp [Function.comp_def]
    rw [← hv_eq, div_mul_cancel₀ _ hv_pos.ne']
  have hLHS_lim : Filter.Tendsto (fun ε => ∫ t in ε..T, w (γ t).1)
      (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..T, w (γ t).1)) := by
    have hcont_r := intervalIntegral.continuousOn_primitive_interval' ht_lhs_int
      (Set.right_mem_uIcc (a := (0 : ℝ)) (b := T))
    have hcont_l : ContinuousOn (fun ε => ∫ t in ε..T, w (γ t).1) (Set.Icc 0 T) := by
      have : (fun ε => ∫ t in ε..T, w (γ t).1) = fun ε => - ∫ t in T..ε, w (γ t).1 := by
        ext ε; exact intervalIntegral.integral_symm T ε
      rw [this, ← Set.uIcc_of_le harc.1.le]
      exact hcont_r.neg
    have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, harc.1.le⟩
    have hlim := (hcont_l 0 h0).tendsto
    have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 T] 0 := by
      rw [nhdsWithin_le_iff]
      filter_upwards [Ioo_mem_nhdsGT harc.1] with ε hε
      exact ⟨hε.1.le, hε.2.le⟩
    exact hlim.mono_left hle_nhds
  have hRHS_lim : Filter.Tendsto (fun ε => ∫ x in (γ ε).1..z, w x / vBranch lp σ_s x m)
      (𝓝[>] 0) (𝓝 (∫ x in m..z, w x / vBranch lp σ_s x m)) := by
    have hcont_r := intervalIntegral.continuousOn_primitive_interval' hint_x
      (Set.right_mem_uIcc (a := m) (b := z))
    have hcont_l : ContinuousOn (fun u => ∫ x in u..z, w x / vBranch lp σ_s x m) (Set.Icc m z) := by
      have : (fun u => ∫ x in u..z, w x / vBranch lp σ_s x m) =
          fun u => - ∫ x in z..u, w x / vBranch lp σ_s x m := by
        ext u; exact intervalIntegral.integral_symm z u
      rw [this, ← Set.uIcc_of_le hmz.le]
      exact hcont_r.neg
    have hm_in : m ∈ Set.Icc m z := ⟨le_rfl, hmz.le⟩
    have hlim_u := (hcont_l m hm_in).tendsto
    have hγ_tend : Filter.Tendsto (fun ε => (γ ε).1) (𝓝[>] 0) (𝓝[Set.Icc m z] m) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0_ca : ContinuousAt (fun ε => (γ ε).1) 0 :=
          (harc.2.2.2.2.1 0 ⟨neg_lt_zero.2 harc.2.1, harc.1.trans (by linarith [harc.2.1])⟩).2.continuousAt.fst
        have h0_val : (γ 0).1 = m := congrArg Prod.fst harc.2.2.1
        rw [← h0_val]
        exact h0_ca.continuousWithinAt
      · filter_upwards [Ioo_mem_nhdsGT harc.1] with ε hε
        have hmem := (harc.2.2.2.2.2 ε ⟨hε.1, hε.2.le⟩).2
        exact ⟨hmem.1.le, hmem.2⟩
    exact hlim_u.comp hγ_tend
  have hRHS_lim' : Filter.Tendsto (fun ε => ∫ t in ε..T, w (γ t).1)
      (𝓝[>] 0) (𝓝 (∫ x in m..z, w x / vBranch lp σ_s x m)) := by
    refine hRHS_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT harc.1] with ε hε
    exact (heq_eps ε hε).symm
  exact ⟨hint_x, tendsto_nhds_unique hLHS_lim hRHS_lim'⟩

theorem eq_var_thetaBranch {lp : LienardParams} {σ_s a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    HasDerivAt (fun x => thetaBranch lp σ_s z x)
      (-lp.F m * Real.exp (σ_s * ∫ x in m..z, lp.G x / vBranch lp σ_s x m)) m := by
  obtain ⟨T_star, δ_star, γ_star, harc⟩ := exists_innerArc_of_bounds lp ib hσs ham hmz hzz₀
  obtain ⟨st⟩ := exists_innerLocalSetup lp σ_s z m harc (ib.hF_pos ⟨ham, (hmz.trans_le hzz₀).le⟩)
  have hd_wr := hasDerivAt_thetaBranch_wronskian st
  have h_ode := inner_wronskian_ode st
  have h_int := inner_time_weight_integral_eq ib hσs ham hmz hzz₀ st.harc ib.he_nn
    (lp.contDiffOn_F_G.2.continuousOn.mono fun x hx => ib.ha_nn.trans_lt (ham.trans hx.1))
    fun x hx => (le_add_of_nonneg_right (mul_nonneg (ib.ha_nn.trans_lt (ham.trans hx.1)).le
      (abs_nonneg _))).trans (ib.hG_bd x ⟨ham.trans hx.1, hx.2.trans hzz₀⟩)
  dsimp only at hd_wr h_ode
  rw [h_ode] at hd_wr
  have h_mul : (∫ t in (0 : ℝ)..st.T_star, σ_s * lp.G (st.γ_star t).1) =
      σ_s * ∫ x in m..z, lp.G x / vBranch lp σ_s x m := by
    rw [intervalIntegral.integral_const_mul, h_int.2]
  rwa [h_mul] at hd_wr

lemma deriv_thetaPos {lp : LienardParams} {a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    HasDerivAt (fun x => thetaPos lp z x)
      (-lp.F m * Real.exp (∫ x in m..z, lp.G x / vPos lp x m)) m := by
  simpa [thetaPos, vPos] using eq_var_thetaBranch ib (Or.inl rfl) ham hmz hzz₀

lemma deriv_thetaNeg {lp : LienardParams} {a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    HasDerivAt (fun x => thetaNeg lp z x)
      (-lp.F m * Real.exp (-∫ x in m..z, lp.G x / vNeg lp x m)) m := by
  simpa [thetaNeg, vNeg] using eq_var_thetaBranch ib (Or.inr rfl) ham hmz hzz₀

lemma deriv_thetaNeg_neg {lp : LienardParams} {a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    deriv (fun x => thetaNeg lp z x) m < 0 := by
  rw [(deriv_thetaNeg ib ham hmz hzz₀).deriv]
  have hFm : 0 < lp.F m := ib.hF_pos ⟨ham, (hmz.trans_le hzz₀).le⟩
  exact mul_neg_of_neg_of_pos (neg_lt_zero.2 hFm) (Real.exp_pos _)

lemma innerTime_eq_integral {lp : LienardParams} {σ_s a z₀ m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hmz : m < z) (hzz₀ : z ≤ z₀) :
    IntervalIntegrable (fun x => 1 / vBranch lp σ_s x m) volume m z ∧
      innerTime lp σ_s z m = ∫ x in m..z, 1 / vBranch lp σ_s x m := by
  obtain ⟨T, δ, γ, harc⟩ := exists_innerArc_of_bounds lp ib hσs ham hmz hzz₀
  have hσ_pos := lp.hσ_pos
  have hM_nn : 0 ≤ 1 / Real.sqrt lp.σ := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have h_res := inner_time_weight_integral_eq ib hσs ham hmz hzz₀ harc hM_nn continuousOn_const
    (w := fun _ => (1 : ℝ)) fun x hx => by
      have hx_pos : 0 < x := ib.ha_nn.trans_lt (ham.trans hx.1)
      have hω_lo : Real.sqrt lp.σ ≤ omega lp x :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (Real.rpow_nonneg hx_pos.le lp.k))
      rw [abs_one, one_div, inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 hσ_pos), one_mul]
      exact hω_lo
  refine ⟨h_res.1, ?_⟩
  rw [innerTime_eq_of_isInnerArc harc, ← h_res.2]
  simp [intervalIntegral.integral_const, smul_eq_mul]

end InnerBranches

/-! ## Section 2C: Outer Passage `P_out` and `eq:Pouter` -/

section OuterPassage

private lemma wellV0_neg_Ioo' {b₀ c₀ s c q : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hq : q ∈ Set.Ioo 0 (wellZlim b₀ c₀ s c)) :
    wellV0 b₀ c₀ s c q < 0 := by
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · have hV : wellV0 b₀ c₀ s c q = -q ^ 2 + q ^ 3 / 3 := if_pos hdist
    have hZ : wellZlim b₀ c₀ s c = 3 := if_pos hdist
    rw [hZ] at hq; rw [hV]
    nlinarith [hq.1, hq.2, sq_pos_of_pos hq.1]
  · have hnot_pos : ¬ (s = -1 ∧ 0 < c₀) := fun h => havail ⟨h.1, Or.inl h.2⟩
    have hnot0 : ¬ (s = -1 ∧ c₀ = 0) := by
      rintro ⟨rfl, rfl⟩
      rcases lt_or_ge c 0 with hlt | hge
      · exact hdist ⟨rfl, rfl, hlt⟩
      · exact havail ⟨rfl, Or.inr ⟨rfl, hge⟩⟩
    have hval_B := validBaseParams_mul_side hval hs hnot_pos hnot0
    have hV : wellV0 b₀ c₀ s c q = -q * baseF (s * b₀) c₀ q := if_neg hdist
    have hZ : wellZlim b₀ c₀ s c = baseFirstRoot (s * b₀) c₀ := if_neg hdist
    rw [hZ] at hq
    have hF := baseF_pos_of_mem_Ico hval_B ⟨hq.1.le, hq.2⟩
    rw [hV]; nlinarith [hq.1, hF]

private lemma wellU0_zlim_neg {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    wellU0 b₀ c₀ s c (wellZlim b₀ c₀ s c) < 0 := by
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · have hU : wellU0 b₀ c₀ s c (wellZlim b₀ c₀ s c) = 2 * 3 - 3 ^ 2 := by
      simp [wellU0, wellZlim, hdist]
    rw [hU]; norm_num
  · have hnot_pos : ¬ (s = -1 ∧ 0 < c₀) := fun h => havail ⟨h.1, Or.inl h.2⟩
    have hnot0 : ¬ (s = -1 ∧ c₀ = 0) := by
      rintro ⟨rfl, rfl⟩
      rcases lt_or_ge c 0 with hlt | hge
      · exact hdist ⟨rfl, rfl, hlt⟩
      · exact havail ⟨rfl, Or.inr ⟨rfl, hge⟩⟩
    have hval_B := validBaseParams_mul_side hval hs hnot_pos hnot0
    have hZ : wellZlim b₀ c₀ s c = baseFirstRoot (s * b₀) c₀ := if_neg hdist
    have hU : wellU0 b₀ c₀ s c (wellZlim b₀ c₀ s c) =
        1 + (s * b₀) * baseFirstRoot (s * b₀) c₀ + c₀ * baseFirstRoot (s * b₀) c₀ ^ 2 := by
      rw [hZ]; exact if_neg hdist
    have hζ_pos := baseFirstRoot_pos hval_B
    have h1 : baseFirstRoot (s * b₀) c₀ * deriv (baseF (s * b₀) c₀) (baseFirstRoot (s * b₀) c₀) =
        1 + (s * b₀) * baseFirstRoot (s * b₀) c₀ + c₀ * baseFirstRoot (s * b₀) c₀ ^ 2 := by
      have hz := baseF_baseFirstRoot hval_B
      rw [deriv_baseF]; dsimp [baseF] at hz ⊢; linarith
    rw [hU, ← h1]
    exact mul_neg_of_pos_of_neg hζ_pos (deriv_baseF_baseFirstRoot_neg hval_B)

private lemma hasDerivAt_wellV0_any (b₀ c₀ s c q : ℝ) :
    HasDerivAt (wellV0 b₀ c₀ s c) (-wellU0 b₀ c₀ s c q) q := by
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · have hV : wellV0 b₀ c₀ s c = fun x => -x ^ 2 + x ^ 3 / 3 := funext fun x => if_pos hdist
    have hU : wellU0 b₀ c₀ s c q = 2 * q - q ^ 2 := if_pos hdist
    rw [hV, hU]
    have h1 := ((hasDerivAt_pow 2 q).neg).add ((hasDerivAt_pow 3 q).div_const 3)
    convert h1 using 1; ring
  · have hV : wellV0 b₀ c₀ s c = fun x => -(x * baseF (s * b₀) c₀ x) := funext fun x => by
      unfold wellV0; rw [if_neg hdist]; ring
    have hU : wellU0 b₀ c₀ s c q = 1 + (s * b₀) * q + c₀ * q ^ 2 := if_neg hdist
    rw [hV, hU]
    exact (hasDerivAt_x_mul_baseF (s * b₀) c₀ q).neg

private lemma F_fam_baseFParam_eq (b₀ c₀ s c z : ℝ) :
    F_fam (baseFParam b₀ c₀ s c) z = z * wellU0 b₀ c₀ s c (z ^ 2) := by
  have hfp0 : baseFParam b₀ c₀ s c 0 = 2 := by
    by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0 <;> simp [baseFParam, hdist]
  have hzp : z ^ (2 : ℝ) = z ^ (2 : ℕ) := by norm_cast
  dsimp [F_fam]; rw [hfp0, hzp]; congr 1
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · simp [U_fam, baseFParam, wellU0, hdist]; ring
  · simp [U_fam, baseFParam, wellU0, hdist]

private lemma base_conservative_energy {b₀ c₀ s c a b : ℝ} {γ : ℝ → ℝ × ℝ}
    (hab : a ≤ b)
    (hode : ∀ t ∈ Set.Icc a b, HasDerivAt γ ((γ t).2, F_fam (baseFParam b₀ c₀ s c) (γ t).1) t) :
    ∀ t ∈ Set.Icc a b,
      (γ t).2 ^ 2 + wellV0 b₀ c₀ s c ((γ t).1 ^ 2) =
        (γ a).2 ^ 2 + wellV0 b₀ c₀ s c ((γ a).1 ^ 2) := by
  let E : ℝ → ℝ := fun t => (γ t).2 ^ 2 + wellV0 b₀ c₀ s c ((γ t).1 ^ 2)
  have hE_d : ∀ t ∈ Set.Icc a b, HasDerivAt E 0 t := fun t ht => by
    have hz_d : HasDerivAt (fun r => (γ r).1) (γ t).2 t :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t (hode t ht)
    have hv_d : HasDerivAt (fun r => (γ r).2) (F_fam (baseFParam b₀ c₀ s c) (γ t).1) t :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t (hode t ht)
    have hz2_d : HasDerivAt (fun r => (γ r).1 ^ 2) (2 * (γ t).1 * (γ t).2) t := by
      convert (hz_d.pow 2) using 1; ring
    have hV_d : HasDerivAt (fun r => wellV0 b₀ c₀ s c ((γ r).1 ^ 2))
        (-wellU0 b₀ c₀ s c ((γ t).1 ^ 2) * (2 * (γ t).1 * (γ t).2)) t := by
      simpa [Function.comp_def] using (hasDerivAt_wellV0_any b₀ c₀ s c ((γ t).1 ^ 2)).comp t hz2_d
    have hv2_d : HasDerivAt (fun r => (γ r).2 ^ 2)
        (2 * (γ t).2 * F_fam (baseFParam b₀ c₀ s c) (γ t).1) t := by
      convert (hv_d.pow 2) using 1; ring
    refine (hv2_d.add hV_d).congr_deriv ?_
    rw [F_fam_baseFParam_eq]; ring
  intro t ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hE_d s (by rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩))
    (intervalIntegrable_const (c := (0 : ℝ)))
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hftc
  dsimp [E] at hftc
  linarith

private lemma conservative_rhs_contDiffOn (fp : FParam) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => (q.2, F_fam fp q.1)) {q : ℝ × ℝ | 0 < q.1} := by
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => F_fam fp q.1) {q : ℝ × ℝ | 0 < q.1} :=
    F_fam_contDiffOn.comp (f := fun q : ℝ × ℝ => (fp, q.1))
      ((contDiffOn_const (c := fp)).prodMk contDiffOn_fst) fun _ hq => hq
  exact (contDiffOn_snd.prodMk hF).of_le (by simp)

private lemma exists_base_outer_start {b₀ c₀ s c z₀ : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hz₀_pos : 0 < z₀) (hz₀_lt : z₀ < Real.sqrt (wellZlim b₀ c₀ s c)) :
    let fp₀ := baseFParam b₀ c₀ s c
    let z_R := Real.sqrt (wellZlim b₀ c₀ s c)
    ∃ (t₁ δ₁ : ℝ) (γ₁ : ℝ → ℝ × ℝ), 0 < t₁ ∧ 0 < δ₁ ∧
      γ₁ 0 = (z_R, 0) ∧
      (∀ t ∈ Set.Ioo (-δ₁) (t₁ + δ₁), 0 < (γ₁ t).1 ∧ HasDerivAt γ₁ ((γ₁ t).2, F_fam fp₀ (γ₁ t).1) t) ∧
      (∀ t ∈ Set.Icc 0 t₁, z₀ < (γ₁ t).1) ∧
      (∀ t ∈ Set.Ioc 0 t₁, (γ₁ t).2 < 0) ∧
      (γ₁ t₁).1 < z_R := by
  intro fp₀ z_R
  have ⟨_, _, _, hV_zlim, _⟩ := well_limit_props hval hs havail
  have hzR_pos : 0 < z_R := hz₀_pos.trans hz₀_lt
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, F_fam fp₀ p.1)
  have hf_cd : ContDiffOn ℝ 1 f {q : ℝ × ℝ | 0 < q.1} := conservative_rhs_contDiffOn fp₀
  obtain ⟨ε, hε_pos, hloc⟩ := exists_local_box_ode hf_cd (half_pos hzR_pos)
    (by linarith [hzR_pos] : z_R / 2 ≤ z_R + 1) (by norm_num : (0 : ℝ) < 1)
  obtain ⟨γ₁, hγ₁_0, hγ₁_ode⟩ := hloc (z_R, 0) ⟨⟨by linarith [hzR_pos], by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
  have hFR_neg : F_fam fp₀ z_R < 0 := by
    rw [F_fam_baseFParam_eq]
    have hzR_sq : z_R ^ 2 = wellZlim b₀ c₀ s c := Real.sq_sqrt (by linarith [hzR_pos] : 0 ≤ wellZlim b₀ c₀ s c)
    rw [hzR_sq]
    exact mul_neg_of_pos_of_neg hzR_pos (wellU0_zlim_neg hval hs havail)
  have hv_d0 : HasDerivAt (fun t => (γ₁ t).2) (F_fam fp₀ z_R) 0 := by
    have h0 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ₁ 0)).comp_hasDerivAt 0
      (hγ₁_ode 0 ⟨neg_lt_zero.2 hε_pos, hε_pos⟩)
    simpa [Function.comp_def, f, hγ₁_0] using h0
  have hv_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (γ₁ t).2 < 0 := by
    have hsl := hv_d0.tendsto_slope_zero_right
    have hneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • ((γ₁ (0 + t)).2 - (γ₁ 0).2) < 0 :=
      hsl.eventually (Iio_mem_nhds hFR_neg)
    filter_upwards [hneg_ev, self_mem_nhdsWithin] with t ht ht_pos
    have ht0 : (γ₁ 0).2 = 0 := congrArg Prod.snd hγ₁_0
    rw [zero_add, ht0, sub_zero, smul_eq_mul] at ht
    have ht_pos' : 0 < t := ht_pos
    have ht_inv : 0 < t⁻¹ := inv_pos.2 ht_pos'
    exact (mul_neg_iff.1 ht).elim And.right (fun h => by linarith [h.1, ht_inv])
  have hz_ev : ∀ᶠ t in 𝓝 (0 : ℝ), z₀ < (γ₁ t).1 ∧ z_R / 2 < (γ₁ t).1 := by
    have hca : ContinuousAt (fun t => (γ₁ t).1) 0 :=
      (hγ₁_ode 0 ⟨neg_lt_zero.2 hε_pos, hε_pos⟩).continuousAt.fst
    have h1 : z₀ < (γ₁ 0).1 := by rw [hγ₁_0]; exact hz₀_lt
    have h2 : z_R / 2 < (γ₁ 0).1 := by rw [hγ₁_0]; exact half_lt_self hzR_pos
    exact (hca.eventually (Ioi_mem_nhds h1)).and (hca.eventually (Ioi_mem_nhds h2))
  have h_eps : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < ε / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hε_pos))
  have hboth : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < ε / 2 ∧ (γ₁ t).2 < 0 ∧ z₀ < (γ₁ t).1 ∧ z_R / 2 < (γ₁ t).1 :=
    h_eps.and (hv_ev.and (hz_ev.filter_mono nhdsWithin_le_nhds))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hboth
  obtain ⟨r_gt, hr_gt_pos, hr_gt_spec⟩ := hboth
  have hz_cont0 : ∀ᶠ t in 𝓝 (0 : ℝ), z₀ < (γ₁ t).1 := hz_ev.mono fun _ h => h.1
  rw [Metric.eventually_nhds_iff] at hz_cont0
  obtain ⟨r₀, hr₀_pos, hr₀_spec⟩ := hz_cont0
  let t₁ : ℝ := min (r_gt / 2) (min (r₀ / 2) (ε / 4))
  have ht₁_pos : 0 < t₁ := lt_min (half_pos hr_gt_pos) (lt_min (half_pos hr₀_pos) (by linarith))
  have ht₁_lt_eps : t₁ < ε / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have h_Ioc_sub : ∀ t ∈ Set.Ioc 0 t₁, (γ₁ t).2 < 0 ∧ z₀ < (γ₁ t).1 ∧ z_R / 2 < (γ₁ t).1 := fun t ht => by
    have hdist : dist t 0 < r_gt := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_gt_pos))
    exact (hr_gt_spec hdist ht.1).2
  have hz_strictAnti : StrictAntiOn (fun t => (γ₁ t).1) (Set.Icc 0 t₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t₁) ?_ fun t ht => ?_
    · intro t ht
      exact (hγ₁_ode t ⟨by linarith [ht.1, hε_pos],
        by linarith [ht.2, ht₁_lt_eps]⟩).continuousAt.fst.continuousWithinAt
    · rw [interior_Icc] at ht
      have hode := hγ₁_ode t ⟨by linarith [ht.1, hε_pos], by linarith [ht.2, ht₁_lt_eps]⟩
      have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ₁ t)).comp_hasDerivAt t hode
      change HasDerivAt (fun s => (γ₁ s).1) (γ₁ t).2 t at hd
      rw [hd.deriv]
      exact (h_Ioc_sub t ⟨ht.1, ht.2.le⟩).1
  have hz_cont_t1 : ∀ᶠ t in 𝓝 t₁, z₀ < (γ₁ t).1 := by
    have hca : ContinuousAt (fun t => (γ₁ t).1) t₁ :=
      (hγ₁_ode t₁ ⟨by linarith [ht₁_pos, hε_pos], by linarith [ht₁_lt_eps]⟩).continuousAt.fst
    exact hca.eventually (Ioi_mem_nhds (h_Ioc_sub t₁ ⟨ht₁_pos, le_rfl⟩).2.1)
  rw [Metric.eventually_nhds_iff] at hz_cont_t1
  obtain ⟨r₁, hr₁_pos, hr₁_spec⟩ := hz_cont_t1
  let δ₁ : ℝ := min (min r₀ r₁) (ε / 4)
  have hδ₁_pos : 0 < δ₁ := lt_min (lt_min hr₀_pos hr₁_pos) (by linarith)
  have h_ode_sub : ∀ t ∈ Set.Ioo (-δ₁) (t₁ + δ₁),
      0 < (γ₁ t).1 ∧ HasDerivAt γ₁ ((γ₁ t).2, F_fam fp₀ (γ₁ t).1) t := fun t ht => by
    have hδ_le_r0 : δ₁ ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le_r1 : δ₁ ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_le_eps : δ₁ ≤ ε / 4 := min_le_right _ _
    have ht_eps : t ∈ Set.Ioo (-ε) ε := ⟨by linarith [ht.1], by linarith [ht.2, ht₁_lt_eps]⟩
    have hda := hγ₁_ode t ht_eps
    have hpos : z₀ < (γ₁ t).1 := by
      rcases le_or_gt t 0 with hle | hgt
      · apply hr₀_spec
        rw [Real.dist_eq, sub_zero, abs_of_nonpos hle]
        linarith [ht.1]
      · rcases le_or_gt t t₁ with hle1 | hgt1
        · exact (h_Ioc_sub t ⟨hgt, hle1⟩).2.1
        · apply hr₁_spec
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hgt1)]
          linarith [ht.2]
    exact ⟨hz₀_pos.trans hpos, hda⟩
  refine ⟨t₁, δ₁, γ₁, ht₁_pos, hδ₁_pos, hγ₁_0, h_ode_sub, fun t ht => ?_, fun t ht => (h_Ioc_sub t ht).1, ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · rw [hγ₁_0]; exact hz₀_lt
    · exact (h_Ioc_sub t ⟨hgt, ht.2⟩).2.1
  · have hlt := hz_strictAnti ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos
    dsimp only at hlt
    rwa [hγ₁_0] at hlt

private lemma exists_base_outer_bot {b₀ c₀ s c z₀ : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hz₀_pos : 0 < z₀) (hz₀_lt : z₀ < Real.sqrt (wellZlim b₀ c₀ s c)) :
    let fp₀ := baseFParam b₀ c₀ s c
    let z_R := Real.sqrt (wellZlim b₀ c₀ s c)
    let θ_lim := -wellV0 b₀ c₀ s c (z₀ ^ 2) / 2
    ∃ (T_half δ_b : ℝ) (γ_b : ℝ → ℝ × ℝ), 0 < T_half ∧ 0 < δ_b ∧
      γ_b 0 = (z_R, 0) ∧
      γ_b T_half = (z₀, -Real.sqrt (2 * θ_lim)) ∧
      (∀ t ∈ Set.Ioo (-δ_b) (T_half + δ_b), 0 < (γ_b t).1 ∧ HasDerivAt γ_b ((γ_b t).2, F_fam fp₀ (γ_b t).1) t) ∧
      (∀ t ∈ Set.Ico 0 T_half, z₀ < (γ_b t).1) := by
  intro fp₀ z_R θ_lim
  obtain ⟨t₁, δ₁, γ₁, ht₁_pos, hδ₁_pos, hγ₁_0, hγ₁_ode, hγ₁_zgt, hγ₁_vneg, hγ₁_lt_zR⟩ :=
    exists_base_outer_start hval hs havail hz₀_pos hz₀_lt
  let z₁ : ℝ := (γ₁ t₁).1
  let v₁ : ℝ := (γ₁ t₁).2
  have hz₀_lt_z₁ : z₀ < z₁ := hγ₁_zgt t₁ ⟨ht₁_pos.le, le_rfl⟩
  have hv₁_neg : v₁ < 0 := hγ₁_vneg t₁ ⟨ht₁_pos, le_rfl⟩
  have ⟨hp_pos, hp_lt_z, _, hV_zlim, _⟩ := well_limit_props hval hs havail
  have hzR_sq : z_R ^ 2 = wellZlim b₀ c₀ s c :=
    Real.sq_sqrt (by linarith [hp_pos, hp_lt_z] : 0 ≤ wellZlim b₀ c₀ s c)
  have hE_start : v₁ ^ 2 + wellV0 b₀ c₀ s c (z₁ ^ 2) = 0 := by
    have hcons := base_conservative_energy ht₁_pos.le
      (fun t ht => (hγ₁_ode t ⟨by linarith [ht.1, hδ₁_pos], by linarith [ht.2, hδ₁_pos]⟩).2)
      t₁ ⟨ht₁_pos.le, le_rfl⟩
    rw [hγ₁_0] at hcons
    dsimp [z₁, v₁]
    rw [hcons, zero_pow two_ne_zero, zero_add, hzR_sq, hV_zlim]
  have hsub_q : Set.Icc (z₀ ^ 2) (z₁ ^ 2) ⊆ Set.Ioo 0 (wellZlim b₀ c₀ s c) := fun q hq => by
    have hz₁_sq_lt : z₁ ^ 2 < wellZlim b₀ c₀ s c := by
      rw [← hzR_sq]
      exact sq_lt_sq' (by linarith [hz₀_pos, hz₀_lt_z₁, hz₀_lt]) hγ₁_lt_zR
    exact ⟨(sq_pos_of_pos hz₀_pos).trans_le hq.1, hq.2.trans_lt hz₁_sq_lt⟩
  have hV_cont : ContinuousOn (fun q => -wellV0 b₀ c₀ s c q) (Set.Icc (z₀ ^ 2) (z₁ ^ 2)) := by
    refine Continuous.continuousOn ?_
    exact (continuous_iff_continuousAt.2 fun q => (hasDerivAt_wellV0_any b₀ c₀ s c q).continuousAt).neg
  have hI_ne : (Set.Icc (z₀ ^ 2) (z₁ ^ 2)).Nonempty :=
    ⟨z₀ ^ 2, le_rfl, sq_le_sq' (by linarith [hz₀_pos, hz₀_lt_z₁]) hz₀_lt_z₁.le⟩
  obtain ⟨q_min, hq_min_mem, hq_min_is⟩ := isCompact_Icc.exists_isMinOn hI_ne hV_cont
  obtain ⟨q_max, hq_max_mem, hq_max_is⟩ := isCompact_Icc.exists_isMaxOn hI_ne hV_cont
  let E_min : ℝ := -wellV0 b₀ c₀ s c q_min
  let E_max : ℝ := -wellV0 b₀ c₀ s c q_max
  have hEmin_pos : 0 < E_min := neg_pos.2 (wellV0_neg_Ioo' hval hs havail (hsub_q hq_min_mem))
  have hEmin_le_Emax : E_min ≤ E_max := hq_max_is hq_min_mem
  let c_v : ℝ := Real.sqrt E_min
  let V_bd : ℝ := Real.sqrt E_max + 1
  have hcv_pos : 0 < c_v := Real.sqrt_pos.2 hEmin_pos
  have hVbd_pos : 0 < V_bd := by positivity
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, F_fam fp₀ p.1)
  have hf_cd : ContDiffOn ℝ 1 f {q : ℝ × ℝ | 0 < q.1} := conservative_rhs_contDiffOn fp₀
  let Stay : ℝ × ℝ → Prop := fun p =>
    z₀ < p.1 ∧ p.2 ≤ -c_v ∧ p.2 ^ 2 + wellV0 b₀ c₀ s c (p.1 ^ 2) = 0
  let Done : ℝ × ℝ → Prop := fun p =>
    p.1 = z₀ ∧ p.2 = -Real.sqrt (2 * θ_lim)
  have hinv_claim : ∀ (γ : ℝ → ℝ × ℝ) {p : ℝ × ℝ} {t_end : ℝ},
      0 ≤ t_end → γ 0 = p → Stay p → p.1 ≤ z₁ →
      (∀ τ ∈ Set.Icc 0 t_end, HasDerivAt γ (f (γ τ)) τ) →
      (∀ τ ∈ Set.Icc 0 t_end, z₀ ≤ (γ τ).1) →
      ∀ τ ∈ Set.Icc 0 t_end,
        (γ τ).1 ≤ z₁ ∧ (γ τ).2 ≤ -c_v ∧ -V_bd ≤ (γ τ).2 ∧ (γ τ).2 ≤ V_bd ∧
        (γ τ).2 ^ 2 + wellV0 b₀ c₀ s c ((γ τ).1 ^ 2) = 0 := by
    intro γ p t_end ht_nn hγ0 hstay hp_le hode hz_ge
    have hv_neg_all : ∀ τ ∈ Set.Icc 0 t_end, (γ τ).2 < 0 := by
      intro τ hτ
      by_contra hge
      push Not at hge
      let S_z : Set ℝ := {r ∈ Set.Icc 0 t_end | 0 ≤ (γ r).2}
      have hSz_ne : S_z.Nonempty := ⟨τ, hτ, hge⟩
      have hSz_cont : ContinuousOn (fun r => (γ r).2) (Set.Icc 0 t_end) := fun r hr =>
        (hode r hr).continuousAt.snd.continuousWithinAt
      have hSz_closed : IsClosed S_z := hSz_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hSz_comp : IsCompact S_z := isCompact_Icc.of_isClosed_subset hSz_closed fun _ h => h.1
      set t_hit : ℝ := sInf S_z
      have ht_mem : t_hit ∈ S_z := hSz_comp.sInf_mem hSz_ne
      have ht_min : ∀ r ∈ S_z, t_hit ≤ r := fun r hr => csInf_le hSz_comp.bddBelow hr
      have ht_pos : 0 < t_hit := by
        rcases eq_or_lt_of_le ht_mem.1.1 with h0 | hpos
        · exfalso
          have h1 : (γ t_hit).2 ≤ -c_v := by rw [← h0, hγ0]; exact hstay.2.1
          linarith [ht_mem.2, hcv_pos]
        · exact hpos
      have hv_lt_hit : ∀ r ∈ Set.Ico 0 t_hit, (γ r).2 < 0 := fun r hr => by
        by_contra hge'; push Not at hge'
        exact not_lt_of_ge (ht_min r ⟨⟨hr.1, hr.2.le.trans ht_mem.1.2⟩, hge'⟩) hr.2
      have hv_nonpos_hit : ∀ r ∈ Set.Icc 0 t_hit, (γ r).2 ≤ 0 := fun r hr => by
        rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · have hca : ContinuousAt (fun u => (γ u).2) t_hit :=
            (hode t_hit ht_mem.1).continuousAt.snd
          have h_neg_ev : ∀ᶠ u in 𝓝[<] t_hit, (γ u).2 ≤ 0 := by
            filter_upwards [Ioo_mem_nhdsLT ht_pos] with u hu
            exact (hv_lt_hit u ⟨hu.1.le, hu.2⟩).le
          exact le_of_tendsto (hca.tendsto.mono_left nhdsWithin_le_nhds) h_neg_ev
        · exact (hv_lt_hit r ⟨hr.1, hlt⟩).le
      have hz_anti : AntitoneOn (fun r => (γ r).1) (Set.Icc 0 t_hit) := by
        have hmono : MonotoneOn (fun r => -(γ r).1) (Set.Icc 0 t_hit) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 t_hit)
            (fun r hr => (hode r ⟨hr.1, hr.2.trans ht_mem.1.2⟩).continuousAt.fst.neg.continuousWithinAt)
            (fun r hr => by
              rw [interior_Icc] at hr
              have hda := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ r)).comp_hasDerivAt r
                (hode r ⟨hr.1.le, hr.2.le.trans ht_mem.1.2⟩)
              exact hda.fun_neg.differentiableAt.differentiableWithinAt)
            (fun r hr => by
              rw [interior_Icc] at hr
              have hda := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ r)).comp_hasDerivAt r
                (hode r ⟨hr.1.le, hr.2.le.trans ht_mem.1.2⟩)
              have hda' : HasDerivAt (fun x => -(γ x).1) (-(γ r).2) r := hda.fun_neg
              rw [hda'.deriv]
              exact neg_nonneg.2 (hv_nonpos_hit r ⟨hr.1.le, hr.2.le⟩))
        intro a ha b hb hab
        exact neg_le_neg_iff.1 (hmono ha hb hab)
      have hz_hit_ge : z₀ ≤ (γ t_hit).1 := hz_ge t_hit ht_mem.1
      have hz_hit_le : (γ t_hit).1 ≤ z₁ := by
        have h1 := hz_anti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
        change (γ t_hit).1 ≤ (γ 0).1 at h1
        rw [hγ0] at h1
        exact h1.trans hp_le
      have hq_hit : (γ t_hit).1 ^ 2 ∈ Set.Icc (z₀ ^ 2) (z₁ ^ 2) :=
        ⟨sq_le_sq' (by linarith [hz₀_pos]) hz_hit_ge,
         sq_le_sq' (by linarith [hz₀_pos, hz_hit_ge, hz₀_lt_z₁]) hz_hit_le⟩
      have hcons := base_conservative_energy ht_pos.le
        (fun r hr => hode r ⟨hr.1, hr.2.trans ht_mem.1.2⟩) t_hit ⟨ht_pos.le, le_rfl⟩
      rw [hγ0] at hcons
      have hE0 : (γ t_hit).2 ^ 2 + wellV0 b₀ c₀ s c ((γ t_hit).1 ^ 2) = 0 := hcons.trans hstay.2.2
      have hV_neg_hit := wellV0_neg_Ioo' hval hs havail (hsub_q hq_hit)
      have hv_hit_zero : (γ t_hit).2 = 0 := le_antisymm (hv_nonpos_hit t_hit ⟨ht_pos.le, le_rfl⟩) ht_mem.2
      rw [hv_hit_zero, zero_pow two_ne_zero, zero_add] at hE0
      linarith
    have hz_anti_all : AntitoneOn (fun r => (γ r).1) (Set.Icc 0 t_end) := by
      have hmono : MonotoneOn (fun r => -(γ r).1) (Set.Icc 0 t_end) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t_end)
          (fun r hr => (hode r hr).continuousAt.fst.neg.continuousWithinAt)
          (fun r hr => by
            rw [interior_Icc] at hr
            have hda := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ r)).comp_hasDerivAt r
              (hode r ⟨hr.1.le, hr.2.le⟩)
            exact hda.fun_neg.differentiableAt.differentiableWithinAt)
          (fun r hr => by
            rw [interior_Icc] at hr
            have hda := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ r)).comp_hasDerivAt r
              (hode r ⟨hr.1.le, hr.2.le⟩)
            have hda' : HasDerivAt (fun x => -(γ x).1) (-(γ r).2) r := hda.fun_neg
            rw [hda'.deriv]
            exact neg_nonneg.2 (hv_neg_all r ⟨hr.1.le, hr.2.le⟩).le)
      intro a ha b hb hab
      exact neg_le_neg_iff.1 (hmono ha hb hab)
    have hE_all : ∀ r ∈ Set.Icc 0 t_end, (γ r).2 ^ 2 + wellV0 b₀ c₀ s c ((γ r).1 ^ 2) = 0 := fun r hr => by
      have hcons := base_conservative_energy ht_nn hode r hr
      rw [hγ0] at hcons
      exact hcons.trans hstay.2.2
    intro r hr
    have hzr_ge : z₀ ≤ (γ r).1 := hz_ge r hr
    have hzr_le : (γ r).1 ≤ z₁ := by
      have h1 := hz_anti_all ⟨le_rfl, ht_nn⟩ hr hr.1
      change (γ r).1 ≤ (γ 0).1 at h1
      rw [hγ0] at h1
      exact h1.trans hp_le
    have hqr : (γ r).1 ^ 2 ∈ Set.Icc (z₀ ^ 2) (z₁ ^ 2) :=
      ⟨sq_le_sq' (by linarith [hz₀_pos]) hzr_ge,
       sq_le_sq' (by linarith [hz₀_pos, hzr_ge, hz₀_lt_z₁]) hzr_le⟩
    have hE_sq : (γ r).2 ^ 2 = -wellV0 b₀ c₀ s c ((γ r).1 ^ 2) := by linarith [hE_all r hr]
    have hlo_sq : c_v ^ 2 ≤ (γ r).2 ^ 2 := by
      dsimp [c_v]; rw [Real.sq_sqrt hEmin_pos.le, hE_sq]; exact hq_min_is hqr
    have hhi_sq : (γ r).2 ^ 2 ≤ Real.sqrt E_max ^ 2 := by
      rw [Real.sq_sqrt (hEmin_pos.le.trans hEmin_le_Emax), hE_sq]; exact hq_max_is hqr
    have hvr_neg := hv_neg_all r hr
    have hvr_le_cv : (γ r).2 ≤ -c_v := by
      rw [← neg_le_neg_iff, neg_neg]
      rw [← Real.sqrt_sq hcv_pos.le, ← Real.sqrt_sq (neg_nonneg.2 hvr_neg.le)]
      exact Real.sqrt_le_sqrt (by simpa using hlo_sq)
    have hvr_abs : |(γ r).2| ≤ Real.sqrt E_max := by
      have h1 := Real.sqrt_le_sqrt hhi_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.sqrt_nonneg E_max)] at h1
    have hvr_bd : -V_bd ≤ (γ r).2 ∧ (γ r).2 ≤ V_bd := by
      have habs := abs_le.1 hvr_abs
      dsimp [V_bd]
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    exact ⟨hzr_le, hvr_le_cv, hvr_bd.1, hvr_bd.2, hE_all r hr⟩
  have hstep : ∀ δ > (0 : ℝ), ∃ N_max : ℕ,
      (∀ (n : ℕ) (γ : ℝ → ℝ × ℝ),
        (∀ t ∈ Set.Icc 0 (n * δ), γ t ∈ Set.Icc z₀ z₁ ×ˢ Set.Icc (-V_bd) V_bd ∧ Stay (γ t)) →
        (∀ t ∈ Set.Ioo 0 (n * δ), HasDerivAt γ (f (γ t)) t) → n ≤ N_max) ∧
      (∀ p ∈ Set.Icc z₀ z₁ ×ˢ Set.Icc (-V_bd) V_bd, Stay p →
        ∀ γ : ℝ → ℝ × ℝ, γ 0 = p → (∀ t ∈ Set.Ioo (-(2 * δ)) (2 * δ), HasDerivAt γ (f (γ t)) t) →
          (∀ t ∈ Set.Icc 0 δ, γ t ∈ Set.Icc z₀ z₁ ×ˢ Set.Icc (-V_bd) V_bd ∧ Stay (γ t)) ∨
          (∃ t ∈ Set.Icc 0 δ, (∀ τ ∈ Set.Icc 0 t, γ τ ∈ Set.Icc z₀ z₁ ×ˢ Set.Icc (-V_bd) V_bd) ∧
            Done (γ t))) := by
    intro δ hδ_pos
    refine ⟨Nat.ceil (2 * (z₁ - z₀) / (δ * c_v)), ?_, ?_⟩
    · intro n γ hbox hode
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · exact Nat.zero_le _
      · have hnδ_pos : 0 < (n : ℝ) * δ := mul_pos (Nat.cast_pos.2 hn_pos) hδ_pos
        let a_i : ℝ := (n : ℝ) * δ / 4
        let b_i : ℝ := 3 * ((n : ℝ) * δ) / 4
        have hai_pos : 0 < a_i := by dsimp [a_i]; linarith
        have hab_i : a_i ≤ b_i := by dsimp [a_i, b_i]; linarith
        have hbi_lt : b_i < (n : ℝ) * δ := by dsimp [b_i]; linarith
        have hz_deriv : ∀ t ∈ Set.Icc a_i b_i,
            HasDerivAt (fun τ => (γ τ).1 + c_v * τ) ((γ t).2 + c_v) t := fun t ht => by
          have ht_oo : t ∈ Set.Ioo 0 ((n : ℝ) * δ) :=
            ⟨hai_pos.trans_le ht.1, ht.2.trans_lt hbi_lt⟩
          have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t (hode t ht_oo)
          change HasDerivAt (fun τ => (γ τ).1) (γ t).2 t at hd
          have hcv : HasDerivAt (fun τ : ℝ => c_v * τ) c_v t := by
            simpa using (hasDerivAt_id t).const_mul c_v
          exact hd.fun_add hcv
        have hanti : AntitoneOn (fun τ => (γ τ).1 + c_v * τ) (Set.Icc a_i b_i) := by
          have hmono : MonotoneOn (fun τ => -((γ τ).1 + c_v * τ)) (Set.Icc a_i b_i) :=
            monotoneOn_of_deriv_nonneg (convex_Icc a_i b_i)
              (fun t ht => (hz_deriv t ht).continuousAt.neg.continuousWithinAt)
              (fun t ht => by
                rw [interior_Icc] at ht
                exact (hz_deriv t ⟨ht.1.le, ht.2.le⟩).fun_neg.differentiableAt.differentiableWithinAt)
              fun t ht => by
                rw [interior_Icc] at ht
                have ht_cc : t ∈ Set.Icc 0 ((n : ℝ) * δ) :=
                  ⟨(hai_pos.trans ht.1).le, (ht.2.trans hbi_lt).le⟩
                have hda : HasDerivAt (fun τ => -((γ τ).1 + c_v * τ)) (-((γ t).2 + c_v)) t :=
                  (hz_deriv t ⟨ht.1.le, ht.2.le⟩).fun_neg
                rw [hda.deriv]
                linarith [(hbox t ht_cc).2.2.1]
          intro x hx y hy hxy
          exact neg_le_neg_iff.1 (hmono hx hy hxy)
        have hle := hanti ⟨le_rfl, hab_i⟩ ⟨hab_i, le_rfl⟩ hab_i
        have ha_mem : a_i ∈ Set.Icc 0 ((n : ℝ) * δ) := ⟨hai_pos.le, hab_i.trans hbi_lt.le⟩
        have hb_mem : b_i ∈ Set.Icc 0 ((n : ℝ) * δ) := ⟨(hai_pos.trans_le hab_i).le, hbi_lt.le⟩
        have hza : (γ a_i).1 ≤ z₁ := (hbox a_i ha_mem).1.1.2
        have hzb : z₀ ≤ (γ b_i).1 := (hbox b_i hb_mem).1.1.1
        have h_diff : c_v * ((n : ℝ) * δ / 2) ≤ z₁ - z₀ := by
          have hba : b_i - a_i = (n : ℝ) * δ / 2 := by dsimp [a_i, b_i]; ring
          have h_step : c_v * (b_i - a_i) ≤ (γ a_i).1 - (γ b_i).1 := by
            dsimp only at hle
            linarith
          rw [hba] at h_step
          linarith
        have h_n_le : (n : ℝ) ≤ 2 * (z₁ - z₀) / (δ * c_v) := by
          rw [le_div_iff₀ (mul_pos hδ_pos hcv_pos)]
          linarith
        have h_cast : (n : ℝ) ≤ (Nat.ceil (2 * (z₁ - z₀) / (δ * c_v)) : ℝ) :=
          h_n_le.trans (Nat.le_ceil _)
        exact_mod_cast h_cast
    · intro p hp hstay γ hγ0 hode
      by_cases hgt : ∀ t ∈ Set.Icc 0 δ, z₀ < (γ t).1
      · left
        have hinv := hinv_claim γ hδ_pos.le hγ0 hstay hp.1.2
          (fun τ hτ => hode τ ⟨by linarith [hτ.1, hδ_pos], by linarith [hτ.2, hδ_pos]⟩)
          fun τ hτ => (hgt τ hτ).le
        intro t ht
        have h := hinv t ht
        exact ⟨⟨⟨(hgt t ht).le, h.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩⟩, ⟨hgt t ht, h.2.1, h.2.2.2.2⟩⟩
      · right
        push Not at hgt
        obtain ⟨t₀, ht₀_mem, ht₀_le⟩ := hgt
        let S_hit : Set ℝ := {t ∈ Set.Icc 0 δ | (γ t).1 ≤ z₀}
        have hS_ne : S_hit.Nonempty := ⟨t₀, ht₀_mem, ht₀_le⟩
        have hz_cont : ContinuousOn (fun t => (γ t).1) (Set.Icc 0 δ) := fun t ht =>
          (hode t ⟨by linarith [ht.1, hδ_pos], by linarith [ht.2, hδ_pos]⟩).continuousAt.fst.continuousWithinAt
        have hS_closed : IsClosed S_hit := hz_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        have hS_comp : IsCompact S_hit := isCompact_Icc.of_isClosed_subset hS_closed fun _ h => h.1
        set t_hit : ℝ := sInf S_hit
        have ht_mem : t_hit ∈ S_hit := hS_comp.sInf_mem hS_ne
        have ht_min : ∀ τ ∈ S_hit, t_hit ≤ τ := fun τ hτ => csInf_le hS_comp.bddBelow hτ
        have ht_pos : 0 < t_hit := by
          rcases eq_or_lt_of_le ht_mem.1.1 with h0 | hpos
          · exfalso
            have h1 : z₀ < (γ t_hit).1 := by rw [← h0, hγ0]; exact hstay.1
            linarith [ht_mem.2]
          · exact hpos
        have hz_ge_hit : ∀ τ ∈ Set.Icc 0 t_hit, z₀ ≤ (γ τ).1 := fun τ hτ => by
          rcases eq_or_lt_of_le hτ.2 with rfl | hlt
          · by_contra hlt_z; push Not at hlt_z
            have hleft : ∀ᶠ r in 𝓝[<] t_hit, r ∈ S_hit := by
              have hca : ContinuousAt (fun r => (γ r).1) t_hit :=
                (hode t_hit ⟨by linarith [ht_mem.1.1, hδ_pos],
                  by linarith [ht_mem.1.2, hδ_pos]⟩).continuousAt.fst
              have h1 : ∀ᶠ r in 𝓝[<] t_hit, (γ r).1 < z₀ :=
                (hca.eventually (Iio_mem_nhds hlt_z)).filter_mono nhdsWithin_le_nhds
              have h2 : ∀ᶠ r in 𝓝[<] t_hit, r ∈ Set.Icc 0 δ := by
                filter_upwards [Ioo_mem_nhdsLT ht_pos] with r hr
                exact ⟨hr.1.le, hr.2.le.trans ht_mem.1.2⟩
              filter_upwards [h1, h2] with r hr1 hr2
              exact ⟨hr2, hr1.le⟩
            obtain ⟨r, hr_in, hr_lt⟩ := (hleft.and self_mem_nhdsWithin).exists
            exact not_lt_of_ge (ht_min r hr_in) hr_lt
          · by_contra hlt_z; push Not at hlt_z
            exact not_lt_of_ge (ht_min τ ⟨⟨hτ.1, hτ.2.trans ht_mem.1.2⟩, hlt_z.le⟩) hlt
        have hinv := hinv_claim γ ht_pos.le hγ0 hstay hp.1.2
          (fun τ hτ => hode τ ⟨by linarith [hτ.1, hδ_pos], by linarith [hτ.2, ht_mem.1.2, hδ_pos]⟩)
          hz_ge_hit
        have hzt_eq : (γ t_hit).1 = z₀ := le_antisymm ht_mem.2 (hz_ge_hit t_hit ⟨ht_pos.le, le_rfl⟩)
        have h_end := hinv t_hit ⟨ht_pos.le, le_rfl⟩
        have hv_sq : (γ t_hit).2 ^ 2 = 2 * θ_lim := by
          have := h_end.2.2.2.2
          rw [hzt_eq] at this
          dsimp [θ_lim]; linarith
        have hv_end : (γ t_hit).2 = -Real.sqrt (2 * θ_lim) := by
          have hneg : (γ t_hit).2 ≤ 0 := by linarith [h_end.2.1, hcv_pos]
          have hsq : -(γ t_hit).2 = Real.sqrt (2 * θ_lim) := by
            rw [← Real.sqrt_sq (neg_nonneg.2 hneg), neg_sq, hv_sq]
          linarith
        exact ⟨t_hit, ht_mem.1, fun τ hτ => ⟨⟨hz_ge_hit τ hτ, (hinv τ hτ).1⟩,
          ⟨(hinv τ hτ).2.2.1, (hinv τ hτ).2.2.2.1⟩⟩, hzt_eq, hv_end⟩
  have hz₁_box : (z₁, v₁) ∈ Set.Icc z₀ z₁ ×ˢ Set.Icc (-V_bd) V_bd := by
    have hE1_sq : v₁ ^ 2 = -wellV0 b₀ c₀ s c (z₁ ^ 2) := by linarith [hE_start]
    have hq₁ : z₁ ^ 2 ∈ Set.Icc (z₀ ^ 2) (z₁ ^ 2) :=
      ⟨sq_le_sq' (by linarith [hz₀_pos, hz₀_lt_z₁]) hz₀_lt_z₁.le, le_rfl⟩
    have hv₁_lo_sq : c_v ^ 2 ≤ v₁ ^ 2 := by
      dsimp [c_v]; rw [Real.sq_sqrt hEmin_pos.le, hE1_sq]; exact hq_min_is hq₁
    have hv₁_hi_sq : v₁ ^ 2 ≤ Real.sqrt E_max ^ 2 := by
      rw [Real.sq_sqrt (hEmin_pos.le.trans hEmin_le_Emax), hE1_sq]; exact hq_max_is hq₁
    have hv₁_abs : |v₁| ≤ Real.sqrt E_max := by
      have h1 := Real.sqrt_le_sqrt hv₁_hi_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.sqrt_nonneg E_max)] at h1
    have habs := abs_le.1 hv₁_abs
    exact ⟨⟨hz₀_lt_z₁.le, le_rfl⟩, ⟨by dsimp [V_bd]; linarith [habs.1], by dsimp [V_bd]; linarith [habs.2]⟩⟩
  have hstay₁ : Stay (z₁, v₁) := by
    have hE1_sq : v₁ ^ 2 = -wellV0 b₀ c₀ s c (z₁ ^ 2) := by linarith [hE_start]
    have hq₁ : z₁ ^ 2 ∈ Set.Icc (z₀ ^ 2) (z₁ ^ 2) :=
      ⟨sq_le_sq' (by linarith [hz₀_pos, hz₀_lt_z₁]) hz₀_lt_z₁.le, le_rfl⟩
    have hv₁_lo_sq : c_v ^ 2 ≤ v₁ ^ 2 := by
      dsimp [c_v]; rw [Real.sq_sqrt hEmin_pos.le, hE1_sq]; exact hq_min_is hq₁
    have hv₁_le_cv : v₁ ≤ -c_v := by
      rw [← neg_le_neg_iff, neg_neg, ← Real.sqrt_sq hcv_pos.le, ← Real.sqrt_sq (neg_nonneg.2 hv₁_neg.le)]
      exact Real.sqrt_le_sqrt (by simpa using hv₁_lo_sq)
    exact ⟨hz₀_lt_z₁, hv₁_le_cv, hE_start⟩
  obtain ⟨T₂, δ₂, γ₂, hT₂_nn, hδ₂_pos, hγ₂_0, hγ₂_ode, hγ₂_box, hγ₂_done⟩ :=
    exists_box_ode_exit hf_cd hz₀_pos hz₀_lt_z₁.le hVbd_pos hstep hz₁_box hstay₁
  have hinv₂ := hinv_claim γ₂ hT₂_nn hγ₂_0 hstay₁ le_rfl
    (fun τ hτ => hγ₂_ode τ ⟨by linarith [hτ.1, hδ₂_pos], by linarith [hτ.2, hδ₂_pos]⟩)
    fun τ hτ => (hγ₂_box τ hτ).1.1
  let δ_b : ℝ := min δ₁ δ₂
  have hδb_pos : 0 < δ_b := lt_min hδ₁_pos hδ₂_pos
  have h_eq1 : ∀ t ∈ Set.Ioo (-δ_b) (t₁ + δ_b), HasDerivAt γ₁ (f (γ₁ t)) t := fun t ht =>
    (hγ₁_ode t ⟨by linarith [ht.1, min_le_left δ₁ δ₂], by linarith [ht.2, min_le_left δ₁ δ₂]⟩).2
  have h_eq2 : ∀ t ∈ Set.Ioo (-δ_b) (T₂ + δ₂), HasDerivAt γ₂ (f (γ₂ t)) t := fun t ht =>
    hγ₂_ode t ⟨by linarith [ht.1, min_le_right δ₁ δ₂], ht.2⟩
  obtain ⟨hgl_1, hgl_2, hgl_ode⟩ := glue_ode_interval (neg_lt_zero.2 hδb_pos) ht₁_pos.le hδb_pos
    (by linarith : 0 < T₂ + δ₂) h_eq1 h_eq2 hγ₂_0
  let γ_b : ℝ → ℝ × ℝ := fun t => if t ≤ t₁ then γ₁ t else γ₂ (t - t₁)
  let T_half : ℝ := t₁ + T₂
  have hT_half_pos : 0 < T_half := by linarith
  have hγb_0 : γ_b 0 = (z_R, 0) :=
    (hgl_1 0 ⟨(neg_lt_zero.2 hδb_pos).le, ht₁_pos.le⟩).trans hγ₁_0
  have hγb_T : γ_b T_half = (z₀, -Real.sqrt (2 * θ_lim)) := by
    have h := hgl_2 T₂ ⟨hT₂_nn, by linarith⟩
    change γ_b (t₁ + T₂) = γ₂ T₂ at h
    rw [show t₁ + T₂ = T_half from rfl] at h
    rw [h]
    exact Prod.ext hγ₂_done.1 hγ₂_done.2
  have hγb_pos_tail : ∃ δ_b' > (0 : ℝ), δ_b' ≤ δ_b ∧ ∀ t ∈ Set.Ioo (-δ_b') (T_half + δ_b'),
      0 < (γ_b t).1 ∧ HasDerivAt γ_b (f (γ_b t)) t := by
    have hca_T2 : ContinuousAt (fun τ => (γ₂ τ).1) T₂ :=
      (hγ₂_ode T₂ ⟨by linarith [hT₂_nn, hδ₂_pos], by linarith [hδ₂_pos]⟩).continuousAt.fst
    have h0_T2 : 0 < (γ₂ T₂).1 := by rw [hγ₂_done.1]; exact hz₀_pos
    obtain ⟨r_tail, hr_tail_pos, hr_tail⟩ := Metric.eventually_nhds_iff.1 (hca_T2.eventually (Ioi_mem_nhds h0_T2))
    let δ_b' : ℝ := min δ_b (min r_tail δ₂ / 2)
    have hδb'_pos : 0 < δ_b' := lt_min hδb_pos (half_pos (lt_min hr_tail_pos hδ₂_pos))
    refine ⟨δ_b', hδb'_pos, min_le_left _ _, fun t ht => ?_⟩
    have hδ'_le_b : δ_b' ≤ δ_b := min_le_left _ _
    have hδ'_le_2 : δ_b' ≤ δ₂ := (min_le_right _ _).trans (by linarith [min_le_right r_tail δ₂, hr_tail_pos, hδ₂_pos])
    have hode_t : HasDerivAt γ_b (f (γ_b t)) t := hgl_ode t
      ⟨by linarith [ht.1], by dsimp [T_half] at ht; linarith [ht.2]⟩
    have hpos_t : 0 < (γ_b t).1 := by
      rcases le_or_gt t t₁ with hle | hgt
      · have h_eq : γ_b t = γ₁ t := hgl_1 t ⟨by linarith [ht.1], hle⟩
        rw [h_eq]
        exact (hγ₁_ode t ⟨by linarith [ht.1, min_le_left δ₁ δ₂], by linarith [hle, hδ₁_pos]⟩).1
      · have hs_arg : t = t₁ + (t - t₁) := by ring
        rcases le_or_gt (t - t₁) T₂ with hs_le | hs_gt
        · have hs_mem : t - t₁ ∈ Set.Ico 0 (T₂ + δ₂) :=
            ⟨sub_nonneg.2 hgt.le, by linarith [hs_le, hδ₂_pos]⟩
          have h_eq := hgl_2 (t - t₁) hs_mem
          change γ_b (t₁ + (t - t₁)) = γ₂ (t - t₁) at h_eq
          rw [← hs_arg] at h_eq
          rw [h_eq]
          exact hz₀_pos.trans_le (hγ₂_box (t - t₁) ⟨hs_mem.1, hs_le⟩).1.1
        · have hs_lt : t - t₁ < T₂ + δ_b' := by dsimp [T_half] at ht; linarith [ht.2]
          have hs_mem : t - t₁ ∈ Set.Ico 0 (T₂ + δ₂) :=
            ⟨sub_nonneg.2 hgt.le, by linarith [hs_lt]⟩
          have h_eq := hgl_2 (t - t₁) hs_mem
          change γ_b (t₁ + (t - t₁)) = γ₂ (t - t₁) at h_eq
          rw [← hs_arg] at h_eq
          rw [h_eq]
          apply hr_tail
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs_gt)]
          have h1 : δ_b' ≤ min r_tail δ₂ / 2 := min_le_right _ _
          have h2 : min r_tail δ₂ ≤ r_tail := min_le_left _ _
          linarith [hr_tail_pos]
    exact ⟨hpos_t, hode_t⟩
  obtain ⟨δ_b', hδb'_pos, _, hγb_ode⟩ := hγb_pos_tail
  refine ⟨T_half, δ_b', γ_b, hT_half_pos, hδb'_pos, hγb_0, hγb_T, hγb_ode, fun t ht => ?_⟩
  rcases le_or_gt t t₁ with hle | hgt
  · have h_eq : γ_b t = γ₁ t := hgl_1 t ⟨(neg_lt_zero.2 hδb_pos).le.trans ht.1, hle⟩
    rw [h_eq]
    exact hγ₁_zgt t ⟨ht.1, hle⟩
  · have hs_nn : 0 ≤ t - t₁ := sub_nonneg.2 hgt.le
    have hs_lt : t - t₁ < T₂ := by dsimp [T_half] at ht; linarith [ht.2]
    have h_eq := hgl_2 (t - t₁) ⟨hs_nn, by linarith [hs_lt, hδ₂_pos]⟩
    change γ_b (t₁ + (t - t₁)) = γ₂ (t - t₁) at h_eq
    rw [show t₁ + (t - t₁) = t by ring] at h_eq
    rw [h_eq]
    have hanti : StrictAntiOn (fun r => (γ₂ r).1) (Set.Icc 0 T₂) := by
      have hmono : StrictMonoOn (fun r => -(γ₂ r).1) (Set.Icc 0 T₂) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 T₂)
          (fun r hr => (hγ₂_ode r ⟨by linarith [hr.1, hδ₂_pos],
            by linarith [hr.2, hδ₂_pos]⟩).continuousAt.fst.neg.continuousWithinAt)
          fun r hr => by
            rw [interior_Icc] at hr
            have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ₂ r)).comp_hasDerivAt r
              (hγ₂_ode r ⟨by linarith [hr.1, hδ₂_pos], by linarith [hr.2, hδ₂_pos]⟩)
            have hd' : HasDerivAt (fun τ => -(γ₂ τ).1) (-(γ₂ r).2) r := by
              simpa [Function.comp_def] using hd.fun_neg
            rw [hd'.deriv]
            linarith [(hinv₂ r ⟨hr.1.le, hr.2.le⟩).2.1, hcv_pos]
      intro a ha b hb hab
      exact neg_lt_neg_iff.1 (hmono ha hb hab)
    have hlt := hanti ⟨hs_nn, hs_lt.le⟩ ⟨hT₂_nn, le_rfl⟩ hs_lt
    dsimp only at hlt
    linarith [hγ₂_done.1]

private lemma exists_base_outer_arc {b₀ c₀ s c z₀ : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hz₀_pos : 0 < z₀) (hz₀_lt : z₀ < Real.sqrt (wellPlim b₀ c₀ s c)) :
    let fp₀ := baseFParam b₀ c₀ s c
    let θ_lim := -wellV0 b₀ c₀ s c (z₀ ^ 2) / 2
    ∃ (T_out0 δ₀ : ℝ) (γ₀ : ℝ → ℝ × ℝ), 0 < T_out0 ∧ 0 < δ₀ ∧
      γ₀ 0 = (z₀, Real.sqrt (2 * θ_lim)) ∧
      γ₀ T_out0 = (z₀, -Real.sqrt (2 * θ_lim)) ∧
      (∀ t ∈ Set.Ioo (-δ₀) (T_out0 + δ₀),
        0 < (γ₀ t).1 ∧ HasDerivAt γ₀ (lienardRHS ((fp₀, (0, 0, 0), 1), γ₀ t)) t) ∧
      (∀ t ∈ Set.Ioo 0 T_out0, z₀ < (γ₀ t).1) := by
  intro fp₀ θ_lim
  have ⟨hp_pos, hp_lt_z, _, _, _⟩ := well_limit_props hval hs havail
  have hz₀_lt_zR : z₀ < Real.sqrt (wellZlim b₀ c₀ s c) :=
    hz₀_lt.trans (Real.sqrt_lt_sqrt hp_pos.le hp_lt_z)
  obtain ⟨T_half, δ_b, γ_b, hT_half_pos, hδb_pos, hγb_0, hγb_T, hγb_ode, hγb_zgt⟩ :=
    exists_base_outer_bot hval hs havail hz₀_pos hz₀_lt_zR
  let γ_top : ℝ → ℝ × ℝ := fun t => ((γ_b (T_half - t)).1, -(γ_b (T_half - t)).2)
  have hγt_0 : γ_top 0 = (z₀, Real.sqrt (2 * θ_lim)) := by
    dsimp [γ_top]; rw [sub_zero, hγb_T]; simp only [neg_neg]; rfl
  have hγt_T : γ_top T_half = (Real.sqrt (wellZlim b₀ c₀ s c), 0) := by
    dsimp [γ_top]; rw [sub_self, hγb_0]; simp
  have hγt_ode : ∀ t ∈ Set.Ioo (-δ_b) (T_half + δ_b),
      0 < (γ_top t).1 ∧ HasDerivAt γ_top ((γ_top t).2, F_fam fp₀ (γ_top t).1) t := fun t ht => by
    have hs_mem : T_half - t ∈ Set.Ioo (-δ_b) (T_half + δ_b) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have ⟨hpos, hda⟩ := hγb_ode (T_half - t) hs_mem
    have h_sub : HasDerivAt (fun x : ℝ => T_half - x) (-1) t :=
      (hasDerivAt_id t).const_sub T_half
    have hz_d : HasDerivAt (fun x => (γ_b (T_half - x)).1) (-(γ_b (T_half - t)).2) t := by
      have hz0 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ_b (T_half - t))).comp_hasDerivAt
        (T_half - t) hda
      have hc := hz0.scomp t h_sub
      simpa [Function.comp_def] using hc
    have hv_d : HasDerivAt (fun x => -(γ_b (T_half - x)).2) (F_fam fp₀ (γ_b (T_half - t)).1) t := by
      have hv0 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ_b (T_half - t))).comp_hasDerivAt
        (T_half - t) hda
      have hc := (hv0.scomp t h_sub).fun_neg
      simpa [Function.comp_def] using hc
    exact ⟨hpos, hz_d.prodMk hv_d⟩
  obtain ⟨hgl_1, hgl_2, hgl_ode⟩ := glue_ode_interval
    (f := fun q : ℝ × ℝ => (q.2, F_fam fp₀ q.1))
    (neg_lt_zero.2 hδb_pos) hT_half_pos.le hδb_pos
    (by linarith : 0 < T_half + δ_b)
    (fun t ht => (hγt_ode t ht).2)
    (fun t ht => (hγb_ode t ht).2)
    (hγb_0.trans hγt_T.symm)
  let γ₀ : ℝ → ℝ × ℝ := fun t => if t ≤ T_half then γ_top t else γ_b (t - T_half)
  have hRHS_eq : ∀ q : ℝ × ℝ, lienardRHS ((fp₀, (0, 0, 0), 1), q) = (q.2, F_fam fp₀ q.1) := fun q => by
    simp [lienardRHS, G_fam]
  refine ⟨2 * T_half, δ_b, γ₀, by linarith, hδb_pos, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact (hgl_1 0 ⟨(neg_lt_zero.2 hδb_pos).le, hT_half_pos.le⟩).trans hγt_0
  · have h := hgl_2 T_half ⟨hT_half_pos.le, by linarith⟩
    change γ₀ (T_half + T_half) = γ_b T_half at h
    rw [show T_half + T_half = 2 * T_half by ring] at h
    exact h.trans hγb_T
  · have hda := hgl_ode t ⟨ht.1, by linarith [ht.2]⟩
    change HasDerivAt γ₀ ((γ₀ t).2, F_fam fp₀ (γ₀ t).1) t at hda
    rw [← hRHS_eq (γ₀ t)] at hda
    refine ⟨?_, hda⟩
    rcases le_or_gt t T_half with hle | hgt
    · have h_eq : γ₀ t = γ_top t := hgl_1 t ⟨ht.1.le, hle⟩
      rw [h_eq]
      exact (hγt_ode t ⟨ht.1, by linarith [hle, hδb_pos]⟩).1
    · have hs_mem : t - T_half ∈ Set.Ico 0 (T_half + δ_b) := ⟨sub_nonneg.2 hgt.le, by linarith [ht.2]⟩
      have h_eq := hgl_2 (t - T_half) hs_mem
      change γ₀ (T_half + (t - T_half)) = γ_b (t - T_half) at h_eq
      rw [show T_half + (t - T_half) = t by ring] at h_eq
      rw [h_eq]
      exact (hγb_ode (t - T_half) ⟨by linarith [hgt, hδb_pos], by linarith [ht.2]⟩).1
  · rcases le_or_gt t T_half with hle | hgt
    · have h_eq : γ₀ t = γ_top t := hgl_1 t ⟨(neg_lt_zero.2 hδb_pos).le.trans ht.1.le, hle⟩
      rw [h_eq]
      exact hγb_zgt (T_half - t) ⟨sub_nonneg.2 hle, by linarith [ht.1]⟩
    · have hs_mem : t - T_half ∈ Set.Ico 0 (T_half + δ_b) :=
        ⟨sub_nonneg.2 hgt.le, by linarith [ht.2, hδb_pos]⟩
      have h_eq := hgl_2 (t - T_half) hs_mem
      change γ₀ (T_half + (t - T_half)) = γ_b (t - T_half) at h_eq
      rw [show T_half + (t - T_half) = t by ring] at h_eq
      rw [h_eq]
      exact hγb_zgt (t - T_half) ⟨sub_nonneg.2 hgt.le, by linarith [ht.2]⟩

structure OuterPassageData (b₀ c₀ s c z₀ : ℝ) where
  U_fp : Set FParam
  r_g : ℝ
  r_θ : ℝ
  θ_lim : ℝ
  C_P : ℝ
  P_out : (FParam × (ℝ × ℝ × ℝ)) × ℝ → ℝ
  T_out : (FParam × (ℝ × ℝ × ℝ)) × ℝ → ℝ
  hU_fp_open : IsOpen U_fp
  hU_fp_conv : Convex ℝ U_fp
  hfp₀_mem : baseFParam b₀ c₀ s c ∈ U_fp
  hr_g_pos : 0 < r_g
  hr_θ_pos : 0 < r_θ
  hθ_lim_eq : θ_lim = -wellV0 b₀ c₀ s c (z₀ ^ 2) / 2
  hθ_lim_pos : 0 < θ_lim
  hC_P_pos : 0 < C_P
  hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) P_out ((U_fp ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) r_g) ×ˢ Metric.ball θ_lim r_θ)
  hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_out ((U_fp ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) r_g) ×ˢ Metric.ball θ_lim r_θ)
  hP_pos : ∀ p ∈ (U_fp ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) r_g) ×ˢ Metric.ball θ_lim r_θ, 0 < P_out p
  hT_pos : ∀ p ∈ (U_fp ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) r_g) ×ˢ Metric.ball θ_lim r_θ, 0 < T_out p
  hP_cons : ∀ fp ∈ U_fp, ∀ θ ∈ Metric.ball θ_lim r_θ, P_out ((fp, (0, 0, 0)), θ) = θ
  hP_deriv_lo : ∀ p ∈ (U_fp ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) r_g) ×ˢ Metric.ball θ_lim r_θ,
    1 / 2 ≤ fderiv ℝ P_out p ((0, 0), 1)
  eq_Pouter : ∀ p ∈ (U_fp ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) r_g) ×ˢ Metric.ball θ_lim r_θ,
    let L_out : (FParam × (ℝ × ℝ × ℝ)) × ℝ → ℝ := fun q => Real.log (fderiv ℝ P_out q ((0, 0), 1))
    |L_out p| ≤ C_P * ‖p.1.2‖ ∧ |fderiv ℝ L_out p ((0, 0), 1)| ≤ C_P * ‖p.1.2‖
  h_arc : ∀ p ∈ (U_fp ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) r_g) ×ˢ Metric.ball θ_lim r_θ,
    ∃ γ : ℝ → ℝ × ℝ, ∃ δ > (0 : ℝ),
      0 < p.2 ∧
      γ 0 = (z₀, Real.sqrt (2 * p.2)) ∧
      γ (T_out p) = (z₀, -Real.sqrt (2 * P_out p)) ∧
      (∀ t ∈ Set.Ioo (-δ) (T_out p + δ),
        0 < (γ t).1 ∧ HasDerivAt γ (lienardRHS ((p.1.1, p.1.2, 1), γ t)) t) ∧
      (∀ t ∈ Set.Ioo 0 (T_out p), z₀ < (γ t).1)

private lemma outer_sol_raw {b₀ c₀ s c z₀ : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hz₀_pos : 0 < z₀) (hz₀_lt : z₀ < Real.sqrt (wellPlim b₀ c₀ s c)) :
    let fp₀ := baseFParam b₀ c₀ s c
    let θ_lim := -wellV0 b₀ c₀ s c (z₀ ^ 2) / 2
    let p₀ : (FParam × (ℝ × ℝ × ℝ)) × ℝ := ((fp₀, (0, 0, 0)), θ_lim)
    ∃ (T₀ a_sol b_sol : ℝ) (γ₀ : ℝ → ℝ × ℝ)
      (W₀ : Set ((FParam × (ℝ × ℝ × ℝ)) × ℝ))
      (P_out T_out : (FParam × (ℝ × ℝ × ℝ)) × ℝ → ℝ)
      (γ_fn : (FParam × (ℝ × ℝ × ℝ)) × ℝ → ℝ → ℝ × ℝ),
      0 < T₀ ∧ a_sol < 0 ∧ T₀ < b_sol ∧
      IsOpen W₀ ∧ p₀ ∈ W₀ ∧ 0 < θ_lim ∧
      ContDiffOn ℝ (⊤ : ℕ∞) P_out W₀ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) T_out W₀ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => γ_fn p (T_out p)) W₀ ∧
      ContinuousOn (fun q : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) × ℝ => γ_fn q.1 q.2)
        (W₀ ×ˢ Set.Ioo a_sol b_sol) ∧
      ContinuousOn (fun t => (γ₀ t).1) (Set.Ioo a_sol b_sol) ∧
      γ₀ 0 = (z₀, Real.sqrt (2 * θ_lim)) ∧
      γ₀ T₀ = (z₀, -Real.sqrt (2 * θ_lim)) ∧
      (∀ t ∈ Set.Ioo 0 T₀, z₀ < (γ₀ t).1) ∧
      T_out p₀ = T₀ ∧
      (∀ t ∈ Set.Icc a_sol b_sol, γ_fn p₀ t = γ₀ t) ∧
      (∀ p ∈ W₀,
        0 < p.2 ∧ T_out p ∈ Set.Ioo a_sol b_sol ∧
        P_out p = (γ_fn p (T_out p)).2 ^ 2 / 2 ∧
        (γ_fn p (T_out p)).1 = z₀ ∧
        γ_fn p 0 = (z₀, Real.sqrt (2 * p.2)) ∧
        (∀ t ∈ Set.Ioo a_sol b_sol,
          0 < (γ_fn p t).1 ∧ HasDerivAt (γ_fn p) (lienardRHS ((p.1.1, p.1.2, (1 : ℝ)), γ_fn p t)) t) ∧
        (0 ≤ T_out p → p.1.2 = (0, 0, 0) → P_out p = p.2)) := by
  intro fp₀ θ_lim p₀
  have ⟨hp_pos, hp_lt_z, _, _, _⟩ := well_limit_props hval hs havail
  have hz₀_sq_mem : z₀ ^ 2 ∈ Set.Ioo 0 (wellZlim b₀ c₀ s c) := by
    have hlt_zR : z₀ < Real.sqrt (wellZlim b₀ c₀ s c) :=
      hz₀_lt.trans (Real.sqrt_lt_sqrt hp_pos.le hp_lt_z)
    have hsq : Real.sqrt (wellZlim b₀ c₀ s c) ^ 2 = wellZlim b₀ c₀ s c :=
      Real.sq_sqrt (hp_pos.trans hp_lt_z).le
    exact ⟨sq_pos_of_pos hz₀_pos, hsq ▸ sq_lt_sq' (by linarith [hz₀_pos, hlt_zR]) hlt_zR⟩
  have hθ_pos : 0 < θ_lim := by
    dsimp [θ_lim]
    linarith [wellV0_neg_Ioo' hval hs havail hz₀_sq_mem]
  obtain ⟨T₀, δ₀, γ₀, hT₀_pos, hδ₀_pos, hγ₀_0, hγ₀_T, hγ₀_ode, hγ₀_zgt⟩ :=
    exists_base_outer_arc hval hs havail hz₀_pos hz₀_lt
  let a_sol : ℝ := -(δ₀ / 2)
  let b_sol : ℝ := T₀ + δ₀ / 2
  have ha_sol : a_sol < 0 := neg_lt_zero.2 (half_pos hδ₀_pos)
  have hb_sol : 0 < b_sol := by linarith
  have hT₀_lt_b : T₀ < b_sol := by dsimp [b_sol]; linarith
  have hab_sol : a_sol ≤ b_sol := ha_sol.le.trans hb_sol.le
  let Λ := FParam × (ℝ × ℝ × ℝ) × ℝ
  let U_ode : Set (Λ × (ℝ × ℝ)) := Set.univ ×ˢ {w : ℝ × ℝ | 0 < w.1}
  have hU_ode_open : IsOpen U_ode := isOpen_univ.prod (isOpen_lt continuous_const continuous_fst)
  let lam₀ : Λ := (fp₀, (0, 0, 0), (1 : ℝ))
  let x₀ : ℝ × ℝ := (z₀, Real.sqrt (2 * θ_lim))
  have hf_ode : ContDiffOn ℝ (⊤ : ℕ∞) lienardRHS U_ode :=
    lienardRHS_contDiffOn.mono fun _ h => h.2
  have hγ₀_mem_ode : ∀ t ∈ Set.Icc a_sol b_sol, (lam₀, γ₀ t) ∈ U_ode :=
    fun t ht => ⟨trivial, (hγ₀_ode t ⟨by dsimp [a_sol] at ht; linarith [ht.1, hδ₀_pos],
      by dsimp [b_sol] at ht; linarith [ht.2, hδ₀_pos]⟩).1⟩
  have hγ₀_deriv_ode : ∀ t ∈ Set.Icc a_sol b_sol,
      HasDerivWithinAt γ₀ (lienardRHS (lam₀, γ₀ t)) (Set.Icc a_sol b_sol) t :=
    fun t ht => (hγ₀_ode t ⟨by dsimp [a_sol] at ht; linarith [ht.1, hδ₀_pos],
      by dsimp [b_sol] at ht; linarith [ht.2, hδ₀_pos]⟩).2.hasDerivWithinAt
  obtain ⟨sol⟩ := exists_parametricODESolution ha_sol.le hb_sol.le hU_ode_open hf_ode
    (lam₀ := lam₀) (x₀ := x₀) (u₀ := γ₀) hγ₀_mem_ode hγ₀_0 hγ₀_deriv_ode
  obtain ⟨W_p, hWp_open, hWp_mem, _, hWp_joint⟩ :=
    parametricODESolution_joint_contDiffOn ha_sol hb_sol hU_ode_open hf_ode
      hγ₀_mem_ode hγ₀_0 hγ₀_deriv_ode sol
  have h_ev_all := sol.solMap_mem.and (sol.solMap_zero.and (sol.solMap_derivWithin))
  rw [Metric.eventually_nhds_iff] at h_ev_all
  obtain ⟨r_sol, hr_sol_pos, hr_sol_spec⟩ := h_ev_all
  let Φ : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) × ℝ → ℝ := fun q =>
    (sol.solMap ((q.1.1.1, q.1.1.2, (1 : ℝ)), (z₀, Real.sqrt (2 * q.1.2)))
      (clampIcc a_sol b_sol hab_sol q.2)).1 - z₀
  let W_Φ : Set (((FParam × (ℝ × ℝ × ℝ)) × ℝ) × ℝ) :=
    {q | q.2 ∈ Set.Ioo a_sol b_sol ∧ 0 < q.1.2 ∧
      ((q.1.1.1, q.1.1.2, (1 : ℝ)), (z₀, Real.sqrt (2 * q.1.2))) ∈ W_p}
  have hWΦ_open : IsOpen W_Φ := by
    have h1 : IsOpen {q : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) × ℝ | q.2 ∈ Set.Ioo a_sol b_sol} :=
      isOpen_Ioo.preimage continuous_snd
    have h2 : IsOpen {q : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) × ℝ | 0 < q.1.2} :=
      isOpen_lt continuous_const continuous_fst.snd
    have hcont3 : Continuous (fun q : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) × ℝ =>
        ((q.1.1.1, q.1.1.2, (1 : ℝ)), (z₀, Real.sqrt (2 * q.1.2)))) :=
      (continuous_fst.fst.fst.prodMk (continuous_fst.fst.snd.prodMk continuous_const)).prodMk
        (continuous_const.prodMk (Real.continuous_sqrt.comp (continuous_const.mul continuous_fst.snd)))
    exact h1.inter (h2.inter (hWp_open.preimage hcont3))
  have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ W_Φ := by
    have hmap : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) × ℝ =>
          (q.2, ((q.1.1.1, q.1.1.2, (1 : ℝ)), (z₀, Real.sqrt (2 * q.1.2))))) W_Φ := by
      refine contDiffOn_snd.prodMk ?_
      have hlam : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) × ℝ => (q.1.1.1, q.1.1.2, (1 : ℝ))) W_Φ :=
        contDiffOn_fst.fst.fst.prodMk (contDiffOn_fst.fst.snd.prodMk contDiffOn_const)
      have hsq : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) × ℝ => Real.sqrt (2 * q.1.2)) W_Φ :=
        (contDiffOn_const.mul contDiffOn_fst.snd).sqrt fun _ hq => by linarith [hq.2.1]
      exact hlam.prodMk (contDiffOn_const.prodMk hsq)
    exact (hWp_joint.comp hmap fun _ hq => ⟨hq.1, hq.2.2⟩).fst.sub contDiffOn_const
  have hq₀_mem : (p₀, T₀) ∈ W_Φ := ⟨⟨ha_sol.trans hT₀_pos, hT₀_lt_b⟩, hθ_pos, hWp_mem⟩
  have hΦ_0 : Φ (p₀, T₀) = 0 := by
    have hcl : clampIcc a_sol b_sol hab_sol T₀ = ⟨T₀, ha_sol.le.trans hT₀_pos.le, hT₀_lt_b.le⟩ :=
      Subtype.ext (clampIcc_of_mem hab_sol ⟨ha_sol.le.trans hT₀_pos.le, hT₀_lt_b.le⟩)
    dsimp [Φ, p₀]; rw [hcl, sol.solMap_self ⟨T₀, ha_sol.le.trans hT₀_pos.le, hT₀_lt_b.le⟩, hγ₀_T]; ring
  have hΦ_deriv : deriv (fun τ => Φ (p₀, τ)) T₀ ≠ 0 := by
    have hcon : (fun τ => Φ (p₀, τ)) =ᶠ[𝓝 T₀] fun τ => (γ₀ τ).1 - z₀ := by
      filter_upwards [Ioo_mem_nhds (ha_sol.trans hT₀_pos) hT₀_lt_b] with τ hτ
      have hcl : clampIcc a_sol b_sol hab_sol τ = ⟨τ, hτ.1.le, hτ.2.le⟩ :=
        Subtype.ext (clampIcc_of_mem hab_sol ⟨hτ.1.le, hτ.2.le⟩)
      dsimp [Φ, p₀]; rw [hcl, sol.solMap_self ⟨τ, hτ.1.le, hτ.2.le⟩]
    have hda : HasDerivAt (fun τ => (γ₀ τ).1 - z₀) (-Real.sqrt (2 * θ_lim)) T₀ := by
      have hd0 : HasDerivAt (fun τ => (γ₀ τ).1) (-Real.sqrt (2 * θ_lim)) T₀ := by
        have hd_raw := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ₀ T₀)).comp_hasDerivAt T₀
          (hγ₀_ode T₀ ⟨by linarith, by linarith⟩).2
        change HasDerivAt (fun τ => (γ₀ τ).1) (lienardRHS (lam₀, γ₀ T₀)).1 T₀ at hd_raw
        have heq : (lienardRHS (lam₀, γ₀ T₀)).1 = -Real.sqrt (2 * θ_lim) := by
          rw [hγ₀_T]; rfl
        rwa [heq] at hd_raw
      simpa only [sub_zero] using hd0.fun_sub (hasDerivAt_const T₀ z₀)
    rw [(hda.congr_of_eventuallyEq hcon).deriv]
    exact neg_ne_zero.2 (Real.sqrt_pos.2 (mul_pos two_pos hθ_pos)).ne'
  obtain ⟨U_imp, δ_imp, T_out, hUimp_open, hp₀_imp, _, hT_cd, hT_self, hT_mem, _⟩ :=
    exists_implicitFunction_contDiffOn hWΦ_open hΦ_cd hq₀_mem hΦ_0 hΦ_deriv
  let γ_fn : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) → ℝ → ℝ × ℝ := fun p t =>
    sol.solMap ((p.1.1, p.1.2, (1 : ℝ)), (z₀, Real.sqrt (2 * p.2)))
      (clampIcc a_sol b_sol hab_sol t)
  let P_out : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) → ℝ := fun p => (γ_fn p (T_out p)).2 ^ 2 / 2
  have hγT_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => γ_fn p (T_out p)) U_imp := by
    have hmap : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (FParam × (ℝ × ℝ × ℝ)) × ℝ =>
          (T_out p, ((p.1.1, p.1.2, (1 : ℝ)), (z₀, Real.sqrt (2 * p.2))))) U_imp := by
      refine hT_cd.prodMk ?_
      have hlam : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (FParam × (ℝ × ℝ × ℝ)) × ℝ => (p.1.1, p.1.2, (1 : ℝ))) U_imp :=
        contDiffOn_fst.fst.prodMk (contDiffOn_fst.snd.prodMk contDiffOn_const)
      have hsq : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (FParam × (ℝ × ℝ × ℝ)) × ℝ => Real.sqrt (2 * p.2)) U_imp :=
        (contDiffOn_const.mul contDiffOn_snd).sqrt fun p hp => by linarith [(hT_mem p hp).1.2.1]
      exact hlam.prodMk (contDiffOn_const.prodMk hsq)
    exact hWp_joint.comp hmap fun p hp => ⟨(hT_mem p hp).1.1, (hT_mem p hp).1.2.2⟩
  have hP_cd_imp : ContDiffOn ℝ (⊤ : ℕ∞) P_out U_imp :=
    (hγT_cd.snd.pow 2).div_const 2
  have hcont_γ_all : ContinuousOn (fun q : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) × ℝ => γ_fn q.1 q.2)
      (U_imp ×ˢ Set.Ioo a_sol b_sol) := by
    have hmap : ContinuousOn
        (fun q : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) × ℝ =>
          (q.2, ((q.1.1.1, q.1.1.2, (1 : ℝ)), (z₀, Real.sqrt (2 * q.1.2)))))
        (U_imp ×ˢ Set.Ioo a_sol b_sol) := by
      refine continuousOn_snd.prodMk ?_
      exact (continuous_fst.fst.fst.prodMk (continuous_fst.fst.snd.prodMk continuous_const)).continuousOn.prodMk
        (continuousOn_const.prodMk ((continuous_const.mul continuous_fst.snd).sqrt.continuousOn))
    exact hWp_joint.continuousOn.comp hmap fun q hq => ⟨hq.2, (hT_mem q.1 hq.1).1.2.2⟩
  have hcont_p0 : ContinuousAt (fun p : (FParam × (ℝ × ℝ × ℝ)) × ℝ =>
      ((p.1.1, p.1.2, (1 : ℝ)), (z₀, Real.sqrt (2 * p.2)))) p₀ :=
    (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_const)).continuousAt.prodMk
      (continuousAt_const.prodMk ((continuousAt_const.mul continuousAt_snd).sqrt))
  have hr_sol_nhds : {p : (FParam × (ℝ × ℝ × ℝ)) × ℝ |
      dist ((p.1.1, p.1.2, (1 : ℝ)), (z₀, Real.sqrt (2 * p.2))) (lam₀, x₀) < r_sol} ∈ 𝓝 p₀ :=
    hcont_p0.eventually (Metric.ball_mem_nhds _ hr_sol_pos)
  obtain ⟨r_p, hr_p_pos, hr_p_sub⟩ :=
    Metric.mem_nhds_iff.1 (Filter.inter_mem (hUimp_open.mem_nhds hp₀_imp) hr_sol_nhds)
  let W₀ : Set ((FParam × (ℝ × ℝ × ℝ)) × ℝ) := Metric.ball p₀ r_p
  have hW₀_sub : W₀ ⊆ U_imp := fun _ hp => (hr_p_sub hp).1
  refine ⟨T₀, a_sol, b_sol, γ₀, W₀, P_out, T_out, γ_fn,
    hT₀_pos, ha_sol, hT₀_lt_b, Metric.isOpen_ball, Metric.mem_ball_self hr_p_pos, hθ_pos,
    hP_cd_imp.mono hW₀_sub, hT_cd.mono hW₀_sub, hγT_cd.mono hW₀_sub,
    hcont_γ_all.mono (Set.prod_mono hW₀_sub Subset.rfl),
    (fun t ht => (hγ₀_ode t ⟨by dsimp [a_sol] at ht; linarith [ht.1, hδ₀_pos],
      by dsimp [b_sol] at ht; linarith [ht.2, hδ₀_pos]⟩).2.continuousAt.fst.continuousWithinAt),
    hγ₀_0, hγ₀_T, hγ₀_zgt, hT_self,
    (fun t ht => by
      have hcl : clampIcc a_sol b_sol hab_sol t = ⟨t, ht⟩ := Subtype.ext (clampIcc_of_mem hab_sol ht)
      dsimp [γ_fn, p₀]; rw [hcl, sol.solMap_self ⟨t, ht⟩]),
    fun p hp => ?_⟩
  have hp_imp : p ∈ U_imp := (hr_p_sub hp).1
  have hdist : dist ((p.1.1, p.1.2, (1 : ℝ)), (z₀, Real.sqrt (2 * p.2))) (lam₀, x₀) < r_sol :=
    (hr_p_sub hp).2
  have hsp := hr_sol_spec hdist
  have h0_cc : clampIcc a_sol b_sol hab_sol 0 = ⟨0, ha_sol.le, hb_sol.le⟩ :=
    Subtype.ext (clampIcc_of_mem hab_sol ⟨ha_sol.le, hb_sol.le⟩)
  have hγ0_eq : γ_fn p 0 = (z₀, Real.sqrt (2 * p.2)) := by
    dsimp [γ_fn]; rw [h0_cc, hsp.2.1 ha_sol.le hb_sol.le]
  have hΦg : (γ_fn p (T_out p)).1 - z₀ = 0 := (hT_mem p hp_imp).2.2
  refine ⟨(hT_mem p hp_imp).1.2.1, (hT_mem p hp_imp).1.1, rfl, sub_eq_zero.1 hΦg, hγ0_eq,
    fun t ht => ?_, fun hT_nn hg0 => ?_⟩
  · have ht_cc : t ∈ Set.Icc a_sol b_sol := ⟨ht.1.le, ht.2.le⟩
    have hcl : clampIcc a_sol b_sol hab_sol t = ⟨t, ht_cc⟩ := Subtype.ext (clampIcc_of_mem hab_sol ht_cc)
    refine ⟨?_, ?_⟩
    · dsimp [γ_fn]; rw [hcl]; exact (hsp.1 ⟨t, ht_cc⟩).2
    · simpa [γ_fn, hcl] using (hsp.2.2 hab_sol ⟨t, ht_cc⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · have h_id := lienard_energy_identity (fp := p.1.1) (w := p.1.2) (μ := 1) (T := T_out p) hT_nn
      (sol := γ_fn p)
      (fun t ht => by
        have ht_cc : t ∈ Set.Icc a_sol b_sol := ⟨ha_sol.le.trans ht.1, ht.2.trans (hT_mem p hp_imp).1.1.2.le⟩
        have hcl : clampIcc a_sol b_sol hab_sol t = ⟨t, ht_cc⟩ := Subtype.ext (clampIcc_of_mem hab_sol ht_cc)
        dsimp [γ_fn]; rw [hcl]; exact (hsp.1 ⟨t, ht_cc⟩).2)
      (fun t ht => by
        have ht_oo : t ∈ Set.Ioo a_sol b_sol := ⟨ha_sol.trans_le ht.1, ht.2.trans_lt (hT_mem p hp_imp).1.1.2⟩
        have ht_cc : t ∈ Set.Icc a_sol b_sol := ⟨ht_oo.1.le, ht_oo.2.le⟩
        have hcl : clampIcc a_sol b_sol hab_sol t = ⟨t, ht_cc⟩ := Subtype.ext (clampIcc_of_mem hab_sol ht_cc)
        simpa [γ_fn, hcl] using (hsp.2.2 hab_sol ⟨t, ht_cc⟩).hasDerivAt (Icc_mem_nhds ht_oo.1 ht_oo.2))
      (by rw [hγ0_eq, sub_eq_zero.1 hΦg])
    have hG0 : ∀ t, G_fam (p.1.1 0) p.1.2 1 (γ_fn p t).1 = 0 := fun t => by simp [G_fam, hg0]
    simp only [hG0, zero_mul, intervalIntegral.integral_zero, mul_zero] at h_id
    have hsq : (γ_fn p 0).2 ^ 2 / 2 = p.2 := by
      rw [hγ0_eq, Real.sq_sqrt (by linarith [(hT_mem p hp_imp).1.2.1])]; ring
    dsimp [P_out]; linarith

private lemma outer_sol_nhds {b₀ c₀ s c z₀ : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hz₀_pos : 0 < z₀) (hz₀_lt : z₀ < Real.sqrt (wellPlim b₀ c₀ s c)) :
    let fp₀ := baseFParam b₀ c₀ s c
    let θ_lim := -wellV0 b₀ c₀ s c (z₀ ^ 2) / 2
    ∃ (W_open : Set ((FParam × (ℝ × ℝ × ℝ)) × ℝ))
      (P_out T_out : (FParam × (ℝ × ℝ × ℝ)) × ℝ → ℝ),
      IsOpen W_open ∧ ((fp₀, (0, 0, 0)), θ_lim) ∈ W_open ∧ 0 < θ_lim ∧
      ContDiffOn ℝ (⊤ : ℕ∞) P_out W_open ∧ ContDiffOn ℝ (⊤ : ℕ∞) T_out W_open ∧
      (∀ p ∈ W_open, 0 < P_out p ∧ 0 < T_out p ∧ 1 / 2 ≤ fderiv ℝ P_out p ((0, 0), 1)) ∧
      (∀ p ∈ W_open, p.1.2 = (0, 0, 0) → P_out p = p.2) ∧
      (∀ p ∈ W_open, ∃ γ : ℝ → ℝ × ℝ, ∃ δ > (0 : ℝ),
        0 < p.2 ∧
        γ 0 = (z₀, Real.sqrt (2 * p.2)) ∧
        γ (T_out p) = (z₀, -Real.sqrt (2 * P_out p)) ∧
        (∀ t ∈ Set.Ioo (-δ) (T_out p + δ),
          0 < (γ t).1 ∧ HasDerivAt γ (lienardRHS ((p.1.1, p.1.2, 1), γ t)) t) ∧
        (∀ t ∈ Set.Ioo 0 (T_out p), z₀ < (γ t).1)) := by
  intro fp₀ θ_lim
  let p₀ : (FParam × (ℝ × ℝ × ℝ)) × ℝ := ((fp₀, (0, 0, 0)), θ_lim)
  obtain ⟨T₀, a_sol, b_sol, γ₀, W₀, P_out, T_out, γ_fn,
      hT₀_pos, ha_sol, hT₀_lt_b, hW₀_open, hp₀_W₀, hθ_pos,
      hP_cd, hT_cd, hγT_cd, hcont_γ_all, hcont_γ₀_z, hγ₀_0, hγ₀_T, hγ₀_zgt,
      hT_self, hγ_self, hW₀_prop⟩ := outer_sol_raw hval hs havail hz₀_pos hz₀_lt
  have hev_v0 : ∀ᶠ q : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) × ℝ in 𝓝 (p₀, (0 : ℝ)), 0 < (γ_fn q.1 q.2).2 := by
    have hca : ContinuousAt (fun q : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) × ℝ => (γ_fn q.1 q.2).2) (p₀, 0) :=
      (hcont_γ_all.continuousAt ((hW₀_open.prod isOpen_Ioo).mem_nhds ⟨hp₀_W₀, ⟨ha_sol, hT₀_pos.trans hT₀_lt_b⟩⟩)).snd
    have h0 : 0 < (γ_fn p₀ 0).2 := by
      rw [hγ_self 0 ⟨ha_sol.le, (hT₀_pos.trans hT₀_lt_b).le⟩, hγ₀_0]
      exact Real.sqrt_pos.2 (mul_pos two_pos hθ_pos)
    exact hca.eventually (Ioi_mem_nhds h0)
  rw [Metric.eventually_nhds_iff] at hev_v0
  obtain ⟨r_v0, hr_v0_pos, hr_v0_spec⟩ := hev_v0
  have hev_vT : ∀ᶠ q : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) × ℝ in 𝓝 (p₀, T₀), (γ_fn q.1 q.2).2 < 0 := by
    have hca : ContinuousAt (fun q : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) × ℝ => (γ_fn q.1 q.2).2) (p₀, T₀) :=
      (hcont_γ_all.continuousAt ((hW₀_open.prod isOpen_Ioo).mem_nhds
        ⟨hp₀_W₀, ⟨ha_sol.trans hT₀_pos, hT₀_lt_b⟩⟩)).snd
    have h0 : (γ_fn p₀ T₀).2 < 0 := by
      rw [hγ_self T₀ ⟨(ha_sol.trans hT₀_pos).le, hT₀_lt_b.le⟩, hγ₀_T]
      exact neg_lt_zero.2 (Real.sqrt_pos.2 (mul_pos two_pos hθ_pos))
    exact hca.eventually (Iio_mem_nhds h0)
  rw [Metric.eventually_nhds_iff] at hev_vT
  obtain ⟨r_vT, hr_vT_pos, hr_vT_spec⟩ := hev_vT
  let η : ℝ := min (min (r_v0 / 2) (T₀ / 4)) (-a_sol / 2)
  let η' : ℝ := min (min (r_vT / 2) (T₀ / 4)) ((b_sol - T₀) / 2)
  have hη_pos : 0 < η := lt_min (lt_min (half_pos hr_v0_pos) (div_pos hT₀_pos (by norm_num)))
    (half_pos (neg_pos.2 ha_sol))
  have hη'_pos : 0 < η' := lt_min (lt_min (half_pos hr_vT_pos) (div_pos hT₀_pos (by norm_num)))
    (half_pos (sub_pos.2 hT₀_lt_b))
  have hη_le_T4 : η ≤ T₀ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη'_le_T4 : η' ≤ T₀ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_le_T : η ≤ T₀ - η' := by linarith
  have hcont_γ₀_sub : ContinuousOn (fun t => (γ₀ t).1) (Set.Icc η (T₀ - η')) :=
    hcont_γ₀_z.mono fun t ht => ⟨ha_sol.trans (hη_pos.trans_le ht.1),
      (ht.2.trans_lt (sub_lt_self T₀ hη'_pos)).trans hT₀_lt_b⟩
  obtain ⟨t_mid, ht_mid_mem, ht_mid_is⟩ := isCompact_Icc.exists_isMinOn ⟨η, le_rfl, hη_le_T⟩ hcont_γ₀_sub
  let z_mid : ℝ := (γ₀ t_mid).1
  have hz_mid_gt : z₀ < z_mid := hγ₀_zgt t_mid ⟨hη_pos.trans_le ht_mid_mem.1,
    ht_mid_mem.2.trans_lt (sub_lt_self T₀ hη'_pos)⟩
  obtain ⟨r_p, hr_p_pos, hr_p_sub⟩ := Metric.mem_nhds_iff.1 (hW₀_open.mem_nhds hp₀_W₀)
  let r_box : ℝ := min (min (r_p / 2) (r_v0 / 2)) (r_vT / 2)
  have hr_box_pos : 0 < r_box := lt_min (lt_min (half_pos hr_p_pos) (half_pos hr_v0_pos)) (half_pos hr_vT_pos)
  have hsub_Kmid : Metric.closedBall p₀ r_box ×ˢ Set.Icc η (T₀ - η') ⊆ W₀ ×ˢ Set.Ioo a_sol b_sol := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    refine ⟨hr_p_sub (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hp).trans_lt ?_)),
      ⟨ha_sol.trans (hη_pos.trans_le ht.1), (ht.2.trans_lt (sub_lt_self T₀ hη'_pos)).trans hT₀_lt_b⟩⟩
    exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_p_pos)
  have huc : UniformContinuousOn (fun q : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) × ℝ => (γ_fn q.1 q.2).1)
      (Metric.closedBall p₀ r_box ×ˢ Set.Icc η (T₀ - η')) :=
    ((ProperSpace.isCompact_closedBall p₀ r_box).prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hcont_γ_all.fst.mono hsub_Kmid)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ_u, hδu_pos, hδu_spec⟩ := huc ((z_mid - z₀) / 2) (half_pos (sub_pos.2 hz_mid_gt))
  have hT_cont0 : ContinuousAt T_out p₀ := hT_cd.continuousOn.continuousAt (hW₀_open.mem_nhds hp₀_W₀)
  have hP_fd_cont : ContinuousAt (fun p => fderiv ℝ P_out p ((0, 0), 1)) p₀ := by
    have hfd_on : ContinuousOn (fun p => fderiv ℝ P_out p ((0, 0), 1)) W₀ :=
      (hP_cd.fderiv_of_isOpen hW₀_open (m := (0 : ℕ∞)) (by simp)).continuousOn.clm_apply
        continuousOn_const
    exact hfd_on.continuousAt (hW₀_open.mem_nhds hp₀_W₀)
  have hP_fd0 : fderiv ℝ P_out p₀ ((0, 0), 1) = 1 := by
    have hP_cd0 : ContDiffAt ℝ (⊤ : ℕ∞) P_out p₀ := hP_cd.contDiffAt (hW₀_open.mem_nhds hp₀_W₀)
    let z3 : ℝ × ℝ × ℝ := ((0 : ℝ), (0 : ℝ), (0 : ℝ))
    have hline : HasDerivAt (fun θ : ℝ => ((fp₀, z3), θ)) (((0 : FParam), z3), (1 : ℝ)) θ_lim :=
      (hasDerivAt_const θ_lim (fp₀, z3)).prodMk (hasDerivAt_id θ_lim)
    have hda1 : HasDerivAt (fun θ : ℝ => P_out ((fp₀, z3), θ))
        (fderiv ℝ P_out p₀ ((0, 0), 1)) θ_lim :=
      (hP_cd0.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ_lim hline
    have hcon : (fun θ : ℝ => P_out ((fp₀, z3), θ)) =ᶠ[𝓝 θ_lim] id := by
      have hline_cont : ContinuousAt (fun θ : ℝ => ((fp₀, z3), θ)) θ_lim :=
        (continuous_const.prodMk continuous_id).continuousAt
      have hev_W₀ : ∀ᶠ θ in 𝓝 θ_lim, ((fp₀, z3), θ) ∈ W₀ :=
        hline_cont.eventually (hW₀_open.mem_nhds hp₀_W₀)
      have hev_T : ∀ᶠ θ in 𝓝 θ_lim, 0 < T_out ((fp₀, z3), θ) :=
        (hT_cont0.comp hline_cont).eventually (Ioi_mem_nhds (by change 0 < T_out p₀; rw [hT_self]; exact hT₀_pos))
      filter_upwards [hev_W₀, hev_T] with θ h1 h2
      exact (hW₀_prop _ h1).2.2.2.2.2.2 h2.le rfl
    exact HasDerivAt.unique hda1 ((hasDerivAt_id θ_lim).congr_of_eventuallyEq hcon)
  have hγT_neg_cont : ContinuousAt (fun p => (γ_fn p (T_out p)).2) p₀ :=
    hγT_cd.snd.continuousOn.continuousAt (hW₀_open.mem_nhds hp₀_W₀)
  have hev_W : ∀ᶠ p in 𝓝 p₀,
      p ∈ W₀ ∧
      dist p p₀ < min r_box δ_u ∧
      (η < T_out p ∧ T₀ - η' / 2 < T_out p ∧ T_out p < T₀ + η' / 2) ∧
      (γ_fn p (T_out p)).2 < 0 ∧
      1 / 2 < fderiv ℝ P_out p ((0, 0), 1) := by
    have h1 : ∀ᶠ p in 𝓝 p₀, p ∈ W₀ := hW₀_open.mem_nhds hp₀_W₀
    have h2 : ∀ᶠ p in 𝓝 p₀, dist p p₀ < min r_box δ_u :=
      Metric.ball_mem_nhds p₀ (lt_min hr_box_pos hδu_pos)
    have h3 : ∀ᶠ p in 𝓝 p₀, η < T_out p ∧ T₀ - η' / 2 < T_out p ∧ T_out p < T₀ + η' / 2 := by
      have ha : ∀ᶠ p in 𝓝 p₀, η < T_out p :=
        hT_cont0.eventually (Ioi_mem_nhds (by change η < T_out p₀; rw [hT_self]; linarith [hT₀_pos, hη_le_T4]))
      have hb : ∀ᶠ p in 𝓝 p₀, T₀ - η' / 2 < T_out p :=
        hT_cont0.eventually (Ioi_mem_nhds (by change T₀ - η' / 2 < T_out p₀; rw [hT_self]; linarith [hη'_pos]))
      have hc : ∀ᶠ p in 𝓝 p₀, T_out p < T₀ + η' / 2 :=
        hT_cont0.eventually (Iio_mem_nhds (by change T_out p₀ < T₀ + η' / 2; rw [hT_self]; linarith [hη'_pos]))
      exact ha.and (hb.and hc)
    have h4 : ∀ᶠ p in 𝓝 p₀, (γ_fn p (T_out p)).2 < 0 := by
      have h0 : (γ_fn p₀ (T_out p₀)).2 < 0 := by
        rw [hT_self, hγ_self T₀ ⟨(ha_sol.trans hT₀_pos).le, hT₀_lt_b.le⟩, hγ₀_T]
        exact neg_lt_zero.2 (Real.sqrt_pos.2 (mul_pos two_pos hθ_pos))
      exact hγT_neg_cont.eventually (Iio_mem_nhds h0)
    have h5 : ∀ᶠ p in 𝓝 p₀, 1 / 2 < fderiv ℝ P_out p ((0, 0), 1) :=
      hP_fd_cont.eventually (Ioi_mem_nhds (by dsimp only; rw [hP_fd0]; norm_num))
    exact h1.and (h2.and (h3.and (h4.and h5)))
  rcases mem_nhds_iff.1 hev_W with ⟨W_open, hW_sub, hW_open, hp₀_W⟩
  refine ⟨W_open, P_out, T_out, hW_open, hp₀_W, hθ_pos,
    hP_cd.mono fun p hp => (hW_sub hp).1,
    hT_cd.mono fun p hp => (hW_sub hp).1,
    fun p hp => ?_, fun p hp hg0 => ?_, fun p hp => ?_⟩
  · have ⟨hp_W₀, _, ⟨hT_gt_η, _, _⟩, hV_neg, hfd_gt⟩ := hW_sub hp
    have hP_pos : 0 < P_out p := by
      rw [(hW₀_prop p hp_W₀).2.2.1]; exact div_pos (sq_pos_of_ne_zero hV_neg.ne) (by norm_num)
    exact ⟨hP_pos, hη_pos.trans hT_gt_η, hfd_gt.le⟩
  · have ⟨hp_W₀, _, ⟨hT_gt_η, _, _⟩, _, _⟩ := hW_sub hp
    exact (hW₀_prop p hp_W₀).2.2.2.2.2.2 (hη_pos.trans hT_gt_η).le hg0
  · have ⟨hp_W₀, hdist_p0, ⟨hT_gt_η, hT_lo, hT_hi⟩, hV_neg, _⟩ := hW_sub hp
    have hp_pr := hW₀_prop p hp_W₀
    let δ_arc : ℝ := min (min (-a_sol / 2) ((b_sol - T₀) / 2)) (η' / 2)
    have hδ_arc_pos : 0 < δ_arc :=
      lt_min (lt_min (half_pos (neg_pos.2 ha_sol)) (half_pos (sub_pos.2 hT₀_lt_b))) (half_pos hη'_pos)
    have hδ_a : δ_arc ≤ -a_sol / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_b : δ_arc ≤ (b_sol - T₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hη'_b : η' ≤ (b_sol - T₀) / 2 := min_le_right _ _
    have hsub_ab : ∀ t ∈ Set.Ioo (-δ_arc) (T_out p + δ_arc), t ∈ Set.Ioo a_sol b_sol := fun t ht =>
      ⟨by linarith [ht.1, hδ_a, ha_sol], by linarith [ht.2, hδ_b, hη'_b, hT_hi]⟩
    have hγp_ode : ∀ t ∈ Set.Ioo (-δ_arc) (T_out p + δ_arc),
        0 < (γ_fn p t).1 ∧ HasDerivAt (γ_fn p) (lienardRHS ((p.1.1, p.1.2, (1 : ℝ)), γ_fn p t)) t :=
      fun t ht => hp_pr.2.2.2.2.2.1 t (hsub_ab t ht)
    have hγp_T : γ_fn p (T_out p) = (z₀, -Real.sqrt (2 * P_out p)) := by
      refine Prod.ext hp_pr.2.2.2.1 ?_
      have hsq : -(γ_fn p (T_out p)).2 = Real.sqrt (2 * P_out p) := by
        rw [hp_pr.2.2.1, show (2 : ℝ) * ((γ_fn p (T_out p)).2 ^ 2 / 2) = (γ_fn p (T_out p)).2 ^ 2 by ring,
          ← neg_sq (γ_fn p (T_out p)).2, Real.sqrt_sq (neg_nonneg.2 hV_neg.le)]
      linarith
    refine ⟨γ_fn p, δ_arc, hδ_arc_pos, hp_pr.1, hp_pr.2.2.2.2.1, hγp_T, hγp_ode, fun t ht => ?_⟩
    rcases le_or_gt t η with hle | hgt
    · have hmono : StrictMonoOn (fun s => (γ_fn p s).1) (Set.Icc 0 t) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 t)
          (fun s hs => (hγp_ode s ⟨by linarith [hs.1, hδ_arc_pos],
            by linarith [hs.2, ht.2, hδ_arc_pos]⟩).2.continuousAt.fst.continuousWithinAt)
          fun s hs => by
            rw [interior_Icc] at hs
            have hode := (hγp_ode s ⟨by linarith [hs.1, hδ_arc_pos], by linarith [hs.2, ht.2, hδ_arc_pos]⟩).2
            have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ_fn p s)).comp_hasDerivAt s hode
            change HasDerivAt (fun x => (γ_fn p x).1) (γ_fn p s).2 s at hd
            rw [hd.deriv]
            refine @hr_v0_spec (p, s) ?_
            rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs.1]
            have hp_lt : dist p p₀ < r_v0 := by
              have h1 : dist p p₀ < r_box := hdist_p0.trans_le (min_le_left _ _)
              have h2 : r_box ≤ r_v0 / 2 := (min_le_left _ _).trans (min_le_right _ _)
              linarith [hr_v0_pos]
            have hs_lt : s < r_v0 := by
              have h1 : η ≤ r_v0 / 2 := (min_le_left _ _).trans (min_le_left _ _)
              linarith [hs.2, hle, hr_v0_pos]
            exact max_lt hp_lt hs_lt
      have hlt := hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
      dsimp only at hlt
      rwa [hp_pr.2.2.2.2.1] at hlt
    · rcases le_or_gt t (T₀ - η') with hle_mid | hgt_mid
      · have ht_mid : t ∈ Set.Icc η (T₀ - η') := ⟨hgt.le, hle_mid⟩
        have hdiff : dist (γ_fn p t).1 (γ_fn p₀ t).1 < (z_mid - z₀) / 2 := by
          refine hδu_spec (p, t) ⟨Metric.mem_closedBall.2 (hdist_p0.le.trans (min_le_left _ _)), ht_mid⟩
            (p₀, t) ⟨Metric.mem_closedBall_self hr_box_pos.le, ht_mid⟩ ?_
          rw [Prod.dist_eq, dist_self]
          exact max_lt (hdist_p0.trans_le (min_le_right _ _)) hδu_pos
        have hz₀_ge : z_mid ≤ (γ_fn p₀ t).1 := by
          rw [hγ_self t ⟨(ha_sol.trans (hη_pos.trans_le ht_mid.1)).le,
            ((ht_mid.2.trans_lt (sub_lt_self T₀ hη'_pos)).trans hT₀_lt_b).le⟩]
          exact ht_mid_is ht_mid
        rw [Real.dist_eq] at hdiff
        linarith [abs_lt.1 hdiff]
      · have ht_le_T : t ≤ T_out p := ht.2.le
        have hanti : StrictAntiOn (fun s => (γ_fn p s).1) (Set.Icc t (T_out p)) := by
          have hmono : StrictMonoOn (fun s => -(γ_fn p s).1) (Set.Icc t (T_out p)) :=
            strictMonoOn_of_deriv_pos (convex_Icc t (T_out p))
              (fun s hs => (hγp_ode s ⟨by linarith [hs.1, ht.1, hδ_arc_pos],
                by linarith [hs.2, hδ_arc_pos]⟩).2.continuousAt.fst.neg.continuousWithinAt)
              fun s hs => by
                rw [interior_Icc] at hs
                have hode := (hγp_ode s ⟨by linarith [hs.1, ht.1, hδ_arc_pos], by linarith [hs.2, hδ_arc_pos]⟩).2
                have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ_fn p s)).comp_hasDerivAt s hode
                have hd' : HasDerivAt (fun x => -(γ_fn p x).1) (-(γ_fn p s).2) s := hd.fun_neg
                rw [hd'.deriv]
                have hneg_v := @hr_vT_spec (p, s) (by
                  rw [Prod.dist_eq, Real.dist_eq]
                  have hp_lt : dist p p₀ < r_vT := by
                    have h1 : dist p p₀ < r_box := hdist_p0.trans_le (min_le_left _ _)
                    have h2 : r_box ≤ r_vT / 2 := min_le_right _ _
                    linarith [hr_vT_pos]
                  have hs_lt : |s - T₀| < r_vT := by
                    have h1 : η' ≤ r_vT / 2 := (min_le_left _ _).trans (min_le_left _ _)
                    rw [abs_lt]
                    exact ⟨by linarith [hs.1, hgt_mid, hr_vT_pos], by linarith [hs.2, hT_hi, hr_vT_pos]⟩
                  exact max_lt hp_lt hs_lt)
                linarith
          intro a ha b hb hab
          exact neg_lt_neg_iff.1 (hmono ha hb hab)
        have hlt := hanti ⟨le_rfl, ht_le_T⟩ ⟨ht_le_T, le_rfl⟩ ht.2
        dsimp only at hlt
        rwa [hγp_T] at hlt

private lemma outer_mv_eq_Pouter {fp₀ : FParam} {θ_lim R : ℝ}
    {W_open : Set ((FParam × (ℝ × ℝ × ℝ)) × ℝ)}
    {P_out : (FParam × (ℝ × ℝ × ℝ)) × ℝ → ℝ}
    (hR : 0 < R) (hW_open : IsOpen W_open)
    (hsub : (Metric.ball fp₀ R ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) R) ×ˢ Metric.ball θ_lim R ⊆ W_open)
    (hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) P_out W_open)
    (hP_lo : ∀ p ∈ W_open, 1 / 2 ≤ fderiv ℝ P_out p ((0, 0), 1))
    (hP_cons : ∀ p ∈ W_open, p.1.2 = (0, 0, 0) → P_out p = p.2) :
    let r : ℝ := R / 2
    ∃ C_P > (0 : ℝ),
      ∀ p ∈ (Metric.ball fp₀ r ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) r) ×ˢ Metric.ball θ_lim r,
        let L_out : (FParam × (ℝ × ℝ × ℝ)) × ℝ → ℝ := fun q => Real.log (fderiv ℝ P_out q ((0, 0), 1))
        |L_out p| ≤ C_P * ‖p.1.2‖ ∧ |fderiv ℝ L_out p ((0, 0), 1)| ≤ C_P * ‖p.1.2‖ := by
  intro r
  let K_box : Set ((FParam × (ℝ × ℝ × ℝ)) × ℝ) :=
    (Metric.closedBall fp₀ r ×ˢ Metric.closedBall (0 : ℝ × ℝ × ℝ) r) ×ˢ Metric.closedBall θ_lim r
  have hK_sub : K_box ⊆ W_open := by
    rintro ⟨⟨fp, g⟩, θ⟩ ⟨⟨h1, h2⟩, h3⟩
    exact hsub ⟨⟨(Metric.closedBall_subset_ball (half_lt_self hR)) h1,
      (Metric.closedBall_subset_ball (half_lt_self hR)) h2⟩,
      (Metric.closedBall_subset_ball (half_lt_self hR)) h3⟩
  have hK_comp : IsCompact K_box :=
    ((ProperSpace.isCompact_closedBall fp₀ r).prod
      (ProperSpace.isCompact_closedBall (0 : ℝ × ℝ × ℝ) r)).prod
      (ProperSpace.isCompact_closedBall θ_lim r)
  have hK_conv : Convex ℝ K_box :=
    ((convex_closedBall fp₀ r).prod (convex_closedBall (0 : ℝ × ℝ × ℝ) r)).prod
      (convex_closedBall θ_lim r)
  have hK_ne : K_box.Nonempty :=
    ⟨((fp₀, (0, 0, 0)), θ_lim), ⟨Metric.mem_closedBall_self (half_pos hR).le,
      Metric.mem_closedBall_self (half_pos hR).le⟩, Metric.mem_closedBall_self (half_pos hR).le⟩
  let DP : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) → ℝ := fun q => fderiv ℝ P_out q ((0, 0), 1)
  let L_out : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) → ℝ := fun q => Real.log (DP q)
  let DL_out : ((FParam × (ℝ × ℝ × ℝ)) × ℝ) → ℝ := fun q => fderiv ℝ L_out q ((0, 0), 1)
  have hDP_cd : ContDiffOn ℝ (⊤ : ℕ∞) DP W_open :=
    (hP_cd.fderiv_of_isOpen hW_open (by simp)).clm_apply contDiffOn_const
  have hL_cd : ContDiffOn ℝ (⊤ : ℕ∞) L_out W_open := fun q hq => by
    have hDP_pos : DP q ≠ 0 := by linarith [hP_lo q hq]
    exact (Real.contDiffAt_log.2 hDP_pos).comp q (hDP_cd.contDiffAt (hW_open.mem_nhds hq)) |>.contDiffWithinAt
  have hDL_cd : ContDiffOn ℝ (⊤ : ℕ∞) DL_out W_open :=
    (hL_cd.fderiv_of_isOpen hW_open (by simp)).clm_apply contDiffOn_const
  have hnf1_cont : ContinuousOn (fun q => ‖fderiv ℝ L_out q‖) K_box :=
    ((hL_cd.fderiv_of_isOpen hW_open (m := (0 : ℕ∞)) (by simp)).continuousOn.mono hK_sub).norm
  have hnf2_cont : ContinuousOn (fun q => ‖fderiv ℝ DL_out q‖) K_box :=
    ((hDL_cd.fderiv_of_isOpen hW_open (m := (0 : ℕ∞)) (by simp)).continuousOn.mono hK_sub).norm
  obtain ⟨q₁, _, hq₁⟩ := hK_comp.exists_isMaxOn hK_ne hnf1_cont
  obtain ⟨q₂, _, hq₂⟩ := hK_comp.exists_isMaxOn hK_ne hnf2_cont
  let C_P : ℝ := max (max ‖fderiv ℝ L_out q₁‖ ‖fderiv ℝ DL_out q₂‖) 1
  have hCP_pos : 0 < C_P := by positivity
  refine ⟨C_P, hCP_pos, fun p hp => ?_⟩
  rcases p with ⟨⟨fp, g⟩, θ⟩
  have hfp_big : fp ∈ Metric.ball fp₀ R := (Metric.ball_subset_ball (half_lt_self hR).le) hp.1.1
  have h0_mem : ((fp, (0 : ℝ × ℝ × ℝ)), θ) ∈ K_box :=
    ⟨⟨Metric.ball_subset_closedBall hp.1.1, Metric.mem_closedBall_self (half_pos hR).le⟩,
      Metric.ball_subset_closedBall hp.2⟩
  have hp_mem : ((fp, g), θ) ∈ K_box :=
    ⟨⟨Metric.ball_subset_closedBall hp.1.1, Metric.ball_subset_closedBall hp.1.2⟩,
      Metric.ball_subset_closedBall hp.2⟩
  have hL_zero : ∀ θ' ∈ Metric.ball θ_lim R, L_out ((fp, (0, 0, 0)), θ') = 0 := fun θ' hθ' => by
    have hmemW : ((fp, (0, 0, 0)), θ') ∈ W_open :=
      hsub ⟨⟨hfp_big, Metric.mem_ball_self hR⟩, hθ'⟩
    have hDP_one : DP ((fp, (0, 0, 0)), θ') = 1 := by
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞) P_out ((fp, (0, 0, 0)), θ') :=
        hP_cd.contDiffAt (hW_open.mem_nhds hmemW)
      have hline : HasDerivAt (fun x : ℝ => ((fp, ((0 : ℝ), (0 : ℝ), (0 : ℝ))), x))
          (((0 : FParam), ((0 : ℝ), (0 : ℝ), (0 : ℝ))), (1 : ℝ)) θ' :=
        (hasDerivAt_const θ' (fp, ((0 : ℝ), (0 : ℝ), (0 : ℝ)))).prodMk (hasDerivAt_id θ')
      have hd1 : HasDerivAt (fun x : ℝ => P_out ((fp, ((0 : ℝ), (0 : ℝ), (0 : ℝ))), x))
          (DP ((fp, ((0 : ℝ), (0 : ℝ), (0 : ℝ))), θ')) θ' :=
        (hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ' hline
      have hcon' : (fun x : ℝ => P_out ((fp, ((0 : ℝ), (0 : ℝ), (0 : ℝ))), x)) =ᶠ[𝓝 θ'] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hθ'] with x hx
        exact hP_cons _ (hsub ⟨⟨hfp_big, Metric.mem_ball_self hR⟩, hx⟩) rfl
      exact HasDerivAt.unique hd1 ((hasDerivAt_id θ').congr_of_eventuallyEq hcon')
    dsimp [L_out]; rw [hDP_one, Real.log_one]
  have hθ_big : θ ∈ Metric.ball θ_lim R := (Metric.ball_subset_ball (half_lt_self hR).le) hp.2
  have hL0 : L_out ((fp, (0, 0, 0)), θ) = 0 := hL_zero θ hθ_big
  have hDL0 : DL_out ((fp, (0, 0, 0)), θ) = 0 := by
    have hmemW : ((fp, (0, 0, 0)), θ) ∈ W_open := hK_sub h0_mem
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) L_out ((fp, (0, 0, 0)), θ) :=
      hL_cd.contDiffAt (hW_open.mem_nhds hmemW)
    have hline : HasDerivAt (fun x : ℝ => ((fp, ((0 : ℝ), (0 : ℝ), (0 : ℝ))), x))
        (((0 : FParam), ((0 : ℝ), (0 : ℝ), (0 : ℝ))), (1 : ℝ)) θ :=
      (hasDerivAt_const θ (fp, ((0 : ℝ), (0 : ℝ), (0 : ℝ)))).prodMk (hasDerivAt_id θ)
    have hd1 : HasDerivAt (fun x : ℝ => L_out ((fp, ((0 : ℝ), (0 : ℝ), (0 : ℝ))), x))
        (DL_out ((fp, ((0 : ℝ), (0 : ℝ), (0 : ℝ))), θ)) θ :=
      (hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ hline
    have hcon : (fun x : ℝ => L_out ((fp, ((0 : ℝ), (0 : ℝ), (0 : ℝ))), x)) =ᶠ[𝓝 θ] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hθ_big] with x hx
      exact hL_zero x hx
    exact HasDerivAt.unique hd1 ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq hcon)
  have hmvt1 := hK_conv.norm_image_sub_le_of_norm_fderiv_le
    (fun q hq => (hL_cd.contDiffAt (hW_open.mem_nhds (hK_sub hq))).differentiableAt (by simp))
    (fun q hq => show ‖fderiv ℝ L_out q‖ ≤ C_P from
      (hq₁ hq).trans ((le_max_left _ _).trans (le_max_left _ 1)))
    h0_mem hp_mem
  have hmvt2 := hK_conv.norm_image_sub_le_of_norm_fderiv_le
    (fun q hq => (hDL_cd.contDiffAt (hW_open.mem_nhds (hK_sub hq))).differentiableAt (by simp))
    (fun q hq => show ‖fderiv ℝ DL_out q‖ ≤ C_P from
      (hq₂ hq).trans ((le_max_right _ _).trans (le_max_left _ 1)))
    h0_mem hp_mem
  have hnorm_diff : ‖(((fp, g), θ) - ((fp, (0, 0, 0)), θ) : (FParam × (ℝ × ℝ × ℝ)) × ℝ)‖ = ‖g‖ := by
    rw [Prod.norm_def, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_eq_left (norm_nonneg _),
      max_eq_right (norm_nonneg _)]
    change ‖g - (0 : ℝ × ℝ × ℝ)‖ = ‖g‖
    rw [sub_zero]
  change ‖L_out ((fp, g), θ) - L_out ((fp, (0, 0, 0)), θ)‖ ≤
      C_P * ‖(((fp, g), θ) - ((fp, (0, 0, 0)), θ) : (FParam × (ℝ × ℝ × ℝ)) × ℝ)‖ at hmvt1
  change ‖DL_out ((fp, g), θ) - DL_out ((fp, (0, 0, 0)), θ)‖ ≤
      C_P * ‖(((fp, g), θ) - ((fp, (0, 0, 0)), θ) : (FParam × (ℝ × ℝ × ℝ)) × ℝ)‖ at hmvt2
  rw [hL0, sub_zero, Real.norm_eq_abs, hnorm_diff] at hmvt1
  rw [hDL0, sub_zero, Real.norm_eq_abs, hnorm_diff] at hmvt2
  dsimp only [L_out, DL_out, DP] at hmvt1 hmvt2
  exact ⟨hmvt1, hmvt2⟩

theorem exists_outerPassage {b₀ c₀ s c z₀ : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hz₀_pos : 0 < z₀) (hz₀_lt : z₀ < Real.sqrt (wellPlim b₀ c₀ s c)) :
    Nonempty (OuterPassageData b₀ c₀ s c z₀) := by
  let fp₀ := baseFParam b₀ c₀ s c
  let θ_lim := -wellV0 b₀ c₀ s c (z₀ ^ 2) / 2
  obtain ⟨W_open, P_out, T_out, hW_open, hp₀_W, hθ_pos, hP_cd, hT_cd, hPT_pos_fd, hP_cons, h_arc⟩ :=
    outer_sol_nhds hval hs havail hz₀_pos hz₀_lt
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.mem_nhds_iff.1 (hW_open.mem_nhds hp₀_W)
  have hprod_sub : (Metric.ball fp₀ R ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) R) ×ˢ Metric.ball θ_lim R ⊆ W_open := by
    rintro ⟨⟨fp, g⟩, θ⟩ ⟨⟨h1, h2⟩, h3⟩
    apply hR_sub
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt (max_lt h1 h2) h3
  obtain ⟨C_P, hCP_pos, heq_P⟩ := outer_mv_eq_Pouter hR_pos hW_open hprod_sub hP_cd
    (fun p hp => (hPT_pos_fd p hp).2.2) hP_cons
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have hsmall_sub : (Metric.ball fp₀ r ×ˢ Metric.ball (0 : ℝ × ℝ × ℝ) r) ×ˢ Metric.ball θ_lim r ⊆ W_open :=
    fun p hp => hprod_sub ⟨⟨(Metric.ball_subset_ball (half_lt_self hR_pos).le) hp.1.1,
      (Metric.ball_subset_ball (half_lt_self hR_pos).le) hp.1.2⟩,
      (Metric.ball_subset_ball (half_lt_self hR_pos).le) hp.2⟩
  exact ⟨⟨Metric.ball fp₀ r, r, r, θ_lim, C_P, P_out, T_out,
    Metric.isOpen_ball, convex_ball fp₀ r, Metric.mem_ball_self hr_pos, hr_pos, hr_pos,
    rfl, hθ_pos, hCP_pos,
    hP_cd.mono hsmall_sub, hT_cd.mono hsmall_sub,
    fun p hp => (hPT_pos_fd p (hsmall_sub hp)).1,
    fun p hp => (hPT_pos_fd p (hsmall_sub hp)).2.1,
    fun fp hfp θ hθ => hP_cons ((fp, (0, 0, 0)), θ)
      (hsmall_sub ⟨⟨hfp, Metric.mem_ball_self hr_pos⟩, hθ⟩) rfl,
    fun p hp => (hPT_pos_fd p (hsmall_sub hp)).2.2,
    heq_P,
    fun p hp => h_arc p (hsmall_sub hp)⟩⟩

end OuterPassage

end TwoSaddlePairs


