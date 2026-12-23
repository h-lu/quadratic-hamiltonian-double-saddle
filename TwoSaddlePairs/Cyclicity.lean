module

public import TwoSaddlePairs.PlaneBound

@[expose] public section

/-!
# Cyclicity Two Lower Bound and Cyclicity of the Two-Saddle Loop & Period Annulus

This module proves:
1. `hasCyclicityAtMost_two_of_plane_bound`: the uniform plane bound implies `HasCyclicityAtMost X₀ K 2`;
2. `baseLoop_not_hasCyclicityAtMost_one`: the secant perturbation in `NormalParams` creates two
   distinct hyperbolic limit cycles converging to `baseLoop b₀ c₀` in `ℝ²`, proving
   `¬ HasCyclicityAtMost (baseCubic b₀ c₀).hamField (baseLoop b₀ c₀) 1`;
3. `hamField_hasCyclicity_two`: exact cyclicity `2` of both `L` and `closedPeriodAnnulus H.hamField L`.
-/

noncomputable section

open Filter Topology Set Metric

namespace TwoSaddlePairs

section CyclicityUpper

lemma hasCyclicityAtMost_two_of_plane_bound {X₀ : QuadField} (K : Set (ℝ × ℝ))
    (hbd : ∃ U ∈ 𝓝 X₀, ∀ X ∈ U, totalLimitCycleMultiplicity X ≤ 2) :
    HasCyclicityAtMost X₀ K 2 := by
  obtain ⟨U, hU, hXbd⟩ := hbd
  refine ⟨Set.univ, Filter.univ_mem, U, hU, fun X hX => ?_⟩
  set S := {Γ | IsLimitCycle X Γ ∧ Γ ⊆ Set.univ}
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨s, hs_sub, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf 3
    have hs_lim : ∀ Γ ∈ s, IsLimitCycle X Γ := fun Γ hΓ => (hs_sub hΓ).1
    have hsum_ge : (3 : ℕ∞) ≤ ∑ Γ ∈ s, limitCycleMultiplicity X Γ := by
      have h1 : ∑ _Γ ∈ s, (1 : ℕ∞) ≤ ∑ Γ ∈ s, limitCycleMultiplicity X Γ :=
        Finset.sum_le_sum fun Γ hΓ => one_le_limitCycleMultiplicity (hs_lim Γ hΓ).1
      simpa [hcard] using h1
    have hle2 := (hsum_ge.trans (le_iSup₂_of_le s hs_lim le_rfl)).trans (hXbd X hX)
    exact absurd hle2 (by decide)
  refine ⟨hfin, ?_⟩
  have hcard_le : (hfin.toFinset.card : ℕ∞) ≤ 2 := by
    have h1 : (hfin.toFinset.card : ℕ∞) ≤ ∑ Γ ∈ hfin.toFinset, limitCycleMultiplicity X Γ := by
      have hsum : ∑ _Γ ∈ hfin.toFinset, (1 : ℕ∞) ≤ ∑ Γ ∈ hfin.toFinset, limitCycleMultiplicity X Γ :=
        Finset.sum_le_sum fun Γ hΓ => one_le_limitCycleMultiplicity ((hfin.mem_toFinset.1 hΓ).1.1)
      simpa using hsum
    have htot : ∑ Γ ∈ hfin.toFinset, limitCycleMultiplicity X Γ ≤ totalLimitCycleMultiplicity X :=
      le_iSup₂_of_le hfin.toFinset (fun Γ hΓ => (hfin.mem_toFinset.1 hΓ).1) le_rfl
    exact (h1.trans htot).trans (hXbd X hX)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact Nat.cast_le.1 hcard_le

end CyclicityUpper

section CyclicityLowerHelpers

lemma continuous_normalField : Continuous normalField := by
  have hk : Continuous fun p : NormalParams => p.k := (continuous_apply 0).comp NormalParams.toFinCLE.continuous
  have hρ : Continuous fun p : NormalParams => p.ρ := (continuous_apply 1).comp NormalParams.toFinCLE.continuous
  have hb : Continuous fun p : NormalParams => p.b := (continuous_apply 2).comp NormalParams.toFinCLE.continuous
  have hc : Continuous fun p : NormalParams => p.c := (continuous_apply 3).comp NormalParams.toFinCLE.continuous
  have hd : Continuous fun p : NormalParams => p.d := (continuous_apply 4).comp NormalParams.toFinCLE.continuous
  have hα : Continuous fun p : NormalParams => p.α := (continuous_apply 5).comp NormalParams.toFinCLE.continuous
  have hβ : Continuous fun p : NormalParams => p.β := (continuous_apply 6).comp NormalParams.toFinCLE.continuous
  have hfin : Continuous fun p : NormalParams => QuadField.toFin (normalField p) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact hk.mul hd
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact hk
    · exact continuous_const
    · exact hρ
    · exact hb
    · exact hα
    · exact hc
    · exact hβ
    · exact continuous_const
  have hcomp : normalField = fun p => QuadField.toFinCLE.symm (QuadField.toFin (normalField p)) := rfl
  rw [hcomp]
  exact QuadField.toFinCLE.symm.continuous.comp hfin

private lemma baseLoop_energy_shell {b₀ c₀ : ℝ} (hval : ValidBaseParams b₀ c₀)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W) (hsub : baseLoop b₀ c₀ ⊆ W) :
    ∃ η > (0 : ℝ), ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ baseFirstRoot b₀ c₀ →
      q.2 ^ 2 ≤ baseF b₀ c₀ q.1 → -η < (baseCubic b₀ c₀).eval q → q ∈ W := by
  let x₁ := baseFirstRoot b₀ c₀
  let C_ann : Set (ℝ × ℝ) := { q | 0 ≤ q.1 ∧ q.1 ≤ x₁ ∧ q.2 ^ 2 ≤ baseF b₀ c₀ q.1 }
  have hIcc_comp : IsCompact (Set.Icc 0 x₁) := isCompact_Icc
  obtain ⟨M_F, hM_F⟩ := (hIcc_comp.image (continuous_baseF b₀ c₀)).bddAbove
  let B_y := Real.sqrt (max M_F 0)
  have hC_sub : C_ann ⊆ Set.Icc 0 x₁ ×ˢ Set.Icc (-B_y) B_y := fun q hq => by
    have hq_F : q.2 ^ 2 ≤ max M_F 0 := hq.2.2.trans ((hM_F ⟨q.1, ⟨hq.1, hq.2.1⟩, rfl⟩).trans (le_max_left _ _))
    have hq_sq : q.2 ^ 2 ≤ B_y ^ 2 := by simpa [B_y, Real.sq_sqrt (le_max_right M_F 0)] using hq_F
    have hB_nn : 0 ≤ B_y := Real.sqrt_nonneg _
    have hq_abs : |q.2| ≤ B_y := by
      have h1 := sq_le_sq.1 hq_sq
      rwa [abs_of_nonneg hB_nn] at h1
    exact ⟨⟨hq.1, hq.2.1⟩, abs_le.1 hq_abs⟩
  have hC_closed : IsClosed C_ann := (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le (continuous_snd.pow 2) ((continuous_baseF b₀ c₀).comp continuous_fst)))
  have hC_comp : IsCompact C_ann := (hIcc_comp.prod isCompact_Icc).of_isClosed_subset hC_closed hC_sub
  let K_bad : Set (ℝ × ℝ) := C_ann \ W
  have hK_neg : ∀ q ∈ K_bad, (baseCubic b₀ c₀).eval q < 0 := fun q ⟨hqC, hqnW⟩ => by
    have hle : (baseCubic b₀ c₀).eval q ≤ 0 := by
      rw [baseCubic_eval]; exact mul_nonpos_of_nonneg_of_nonpos hqC.1 (sub_nonpos.2 hqC.2.2)
    refine lt_of_le_of_ne hle fun heq => hqnW (hsub ?_)
    rw [baseCubic_eval] at heq
    rcases mul_eq_zero.1 heq with hx0 | hyF
    · left; refine ⟨hx0, ?_⟩
      have hsq1 : q.2 ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa [hx0, baseF] using hqC.2.2
      have hsq_abs : |q.2| ≤ 1 := by simpa using sq_le_sq.1 hsq1
      exact abs_le.1 hsq_abs
    · right; exact ⟨hqC.1, hqC.2.1, sub_eq_zero.1 hyF⟩
  by_cases hem : K_bad = ∅
  · refine ⟨1, one_pos, fun q h1 h2 h3 _ => ?_⟩
    by_contra hqnW
    have hmem : q ∈ K_bad := ⟨⟨h1, h2, h3⟩, hqnW⟩
    rw [hem] at hmem; exact hmem
  · obtain ⟨q₀, hq₀, hmax⟩ := (hC_comp.diff hW_open).exists_isMaxOn
      (Set.nonempty_iff_ne_empty.2 hem) (baseCubic b₀ c₀).continuous_eval.continuousOn
    refine ⟨-(baseCubic b₀ c₀).eval q₀ / 2, by linarith [hK_neg q₀ hq₀], fun q h1 h2 h3 hgt => ?_⟩
    by_contra hqnW
    have hle : (baseCubic b₀ c₀).eval q ≤ (baseCubic b₀ c₀).eval q₀ := hmax ⟨⟨h1, h2, h3⟩, hqnW⟩
    linarith [hK_neg q₀ hq₀]

private lemma singleOval_pt_decomp {lp : LienardParams} {wr : WellRootData lp}
    {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ) {q : ℝ × ℝ} (hq : q ∈ Γ) :
    ∃ z ∈ Set.Icc so.m so.n, ∃ v : ℝ,
      q = lp.fromLienard (z, v) ∧ (v = so.v_pos z ∨ v = -so.v_neg z) := by
  have hq' : q ∈ Set.range so.γ := so.hγ_range ▸ hq
  obtain ⟨t, rfl⟩ := hq'
  have hTL_pos : 0 < so.T_L := so.ht_max_Ioo.1.trans so.ht_max_Ioo.2
  let τ := t / lp.δ
  let k : ℤ := ⌊τ / so.T_L⌋
  let τ' := τ - (k : ℝ) * so.T_L
  have hτ'_0 : 0 ≤ τ' := by
    have h2 : (k : ℝ) * so.T_L ≤ (τ / so.T_L) * so.T_L :=
      mul_le_mul_of_nonneg_right (Int.floor_le (τ / so.T_L)) hTL_pos.le
    rw [div_mul_cancel₀ _ hTL_pos.ne'] at h2; dsimp [τ']; linarith
  have hτ'_T : τ' < so.T_L := by
    have h2 : (τ / so.T_L) * so.T_L < ((k : ℝ) + 1) * so.T_L :=
      mul_lt_mul_of_pos_right (Int.lt_floor_add_one (τ / so.T_L)) hTL_pos
    rw [div_mul_cancel₀ _ hTL_pos.ne'] at h2; dsimp [τ']; linarith
  have hper_int : ∀ m : ℤ, so.γ (lp.δ * (τ' + (m : ℝ) * so.T_L)) = so.γ (lp.δ * τ') := by
    have hstep : ∀ z : ℤ,
        so.γ (lp.δ * (τ' + ((z + 1 : ℤ) : ℝ) * so.T_L)) = so.γ (lp.δ * (τ' + (z : ℝ) * so.T_L)) := by
      intro z
      rw [show lp.δ * (τ' + ((z + 1 : ℤ) : ℝ) * so.T_L) =
        lp.δ * (τ' + (z : ℝ) * so.T_L) + lp.δ * so.T_L by push_cast; ring, so.hγ_per]
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ a ih => exact (hstep a).trans ih
    | pred a ih =>
      have h1 := hstep (-(a : ℤ) - 1)
      have h2 : ((-(a : ℤ) - 1 + 1 : ℤ) : ℝ) = (-(a : ℤ) : ℝ) := by push_cast; ring
      rw [h2] at h1
      exact h1.symm.trans (by simpa only [Int.cast_neg] using ih)
  have hγ_eq : so.γ t = so.γ (lp.δ * τ') := by
    have ht_eq : t = lp.δ * (τ' + (k : ℝ) * so.T_L) := by dsimp [τ', τ]; field_simp [lp.hδ_pos.ne']; ring
    rw [ht_eq]; exact hper_int k
  have hfrom : so.γ (lp.δ * τ') = lp.fromLienard (so.w τ') := by
    rw [so.hw_def τ', lp.fromLienard_toLienard (so.hγ_side _)]
  rw [hγ_eq, hfrom]
  rcases le_total τ' so.t_max with htop | hbot
  · have hmem : τ' ∈ Set.Icc 0 so.t_max := ⟨hτ'_0, htop⟩
    have hz : (so.w τ').1 ∈ Set.Icc so.m so.n :=
      ⟨by simpa [so.hw0] using so.hz_mono.monotoneOn ⟨le_rfl, so.ht_max_Ioo.1.le⟩ hmem hτ'_0,
       by simpa [so.hwtmax] using so.hz_mono.monotoneOn hmem ⟨so.ht_max_Ioo.1.le, le_rfl⟩ htop⟩
    exact ⟨(so.w τ').1, hz, so.v_pos (so.w τ').1, by rw [← so.hw_graph_top τ' hmem], Or.inl rfl⟩
  · have hmem : τ' ∈ Set.Icc so.t_max so.T_L := ⟨hbot, hτ'_T.le⟩
    have hwTL : so.w so.T_L = (so.m, 0) := by
      have h1 := so.hw_per 0; rw [zero_add] at h1; rw [h1, so.hw0]
    have hz : (so.w τ').1 ∈ Set.Icc so.m so.n :=
      ⟨by simpa [hwTL] using so.hz_anti.antitoneOn hmem ⟨so.ht_max_Ioo.2.le, le_rfl⟩ hτ'_T.le,
       by simpa [so.hwtmax] using so.hz_anti.antitoneOn ⟨le_rfl, so.ht_max_Ioo.2.le⟩ hmem hbot⟩
    exact ⟨(so.w τ').1, hz, -so.v_neg (so.w τ').1, by rw [← so.hw_graph_bot τ' hmem], Or.inr rfl⟩

private lemma singleOval_m_eq_of_same_orbit {lp : LienardParams} {wr₁ wr₂ : WellRootData lp}
    {Γ : Set (ℝ × ℝ)} (so₁ : SingleOval lp wr₁ Γ) (so₂ : SingleOval lp wr₂ Γ) :
    so₁.m = so₂.m := by
  have hle : ∀ {w1 w2 : WellRootData lp} (s1 : SingleOval lp w1 Γ) (s2 : SingleOval lp w2 Γ),
      s2.m ≤ s1.m := fun {w1 w2} s1 s2 => by
    have hmem1 : s1.γ 0 ∈ Γ := s1.hγ_range.symm.subset ⟨0, rfl⟩
    obtain ⟨z, hz, _, hfrom, _⟩ := singleOval_pt_decomp s2 hmem1
    have h1 : (lp.toLienard (s1.γ 0)).1 = s1.m := by
      simpa [mul_zero, s1.hw0] using congrArg Prod.fst (s1.hw_def 0).symm
    have hz_pos : 0 < z := s2.hm_pos.trans_le hz.1
    have h2 : (lp.toLienard (s1.γ 0)).1 = z := by
      rw [hfrom, lp.toLienard_fromLienard hz_pos]
    linarith [hz.1]
  exact le_antisymm (hle so₂ so₁) (hle so₁ so₂)

private lemma singleOval_fromLienard_limit {b₀ c₀ : ℝ}
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (hk : ∀ n, 0 < (p n).k) {z v : ℕ → ℝ} {z_lim v_lim : ℝ}
    (hz_t : Tendsto z atTop (𝓝 z_lim)) (hv_t : Tendsto v atTop (𝓝 v_lim)) (hz_pos : 0 < z_lim) :
    Tendsto (fun n => (wellLienard c₀ 1 (Or.inl rfl) (p n) (hk n)).fromLienard (z n, v n))
      atTop (𝓝 (z_lim ^ 2, v_lim / z_lim)) := by
  have hfin := NormalParams.toFinCLE.continuous.continuousAt.tendsto.comp hp
  have hk_t : Tendsto (fun n => (p n).k) atTop (𝓝 2) := (continuous_apply (0 : Fin 7)).continuousAt.tendsto.comp hfin
  have hd_t : Tendsto (fun n => (p n).d) atTop (𝓝 0) := (continuous_apply (4 : Fin 7)).continuousAt.tendsto.comp hfin
  have hpow : Tendsto (fun n => z n ^ (p n).k) atTop (𝓝 (z_lim ^ (2 : ℝ))) :=
    hz_t.rpow hk_t (Or.inl hz_pos.ne')
  have hpow2 : Tendsto (fun n => z n ^ (p n).k) atTop (𝓝 (z_lim ^ 2)) := by
    rwa [Real.rpow_two] at hpow
  have h1m1 : ∀ n, ¬ ((1 : ℝ) = -1 ∧ c₀ = 0 ∧ (p n).c < 0) := fun _ h => by
    have h1 := h.1; norm_num at h1
  have hx_t : Tendsto (fun n => ((wellLienard c₀ 1 (Or.inl rfl) (p n) (hk n)).fromLienard (z n, v n)).1)
      atTop (𝓝 (z_lim ^ 2)) := by
    refine hpow2.congr fun n => ?_
    simp only [LienardParams.fromLienard, LienardParams.σ, wellLienard, wellDelta, if_neg (h1m1 n)]
    ring
  have hy_t : Tendsto (fun n => ((wellLienard c₀ 1 (Or.inl rfl) (p n) (hk n)).fromLienard (z n, v n)).2)
      atTop (𝓝 (v_lim / z_lim)) := by
    have hD_t : Tendsto (fun n => (wellLienard c₀ 1 (Or.inl rfl) (p n) (hk n)).D) atTop (𝓝 0) := by
      refine hd_t.congr fun n => ?_
      simp only [LienardParams.D, wellLienard, wellDelta, if_neg (h1m1 n)]
      ring
    have hdiv_d : Tendsto (fun n => (wellLienard c₀ 1 (Or.inl rfl) (p n) (hk n)).D / (z n ^ (p n).k))
        atTop (𝓝 (0 / z_lim ^ 2)) := hD_t.div hpow2 (pow_ne_zero 2 hz_pos.ne')
    have hy1 : Tendsto (fun n => v n / z n - (wellLienard c₀ 1 (Or.inl rfl) (p n) (hk n)).D / (z n ^ (p n).k))
        atTop (𝓝 (v_lim / z_lim)) := by
      simpa using (hv_t.div hz_t hz_pos.ne').sub hdiv_d
    refine hy1.congr' (Eventually.of_forall fun n => ?_)
    simp only [LienardParams.fromLienard, wellLienard, wellDelta, if_neg (h1m1 n)]
    ring
  simpa using hx_t.prodMk_nhds hy_t

private lemma singleOval_v_sq_tendsto {b₀ c₀ : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2)
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (hk : ∀ n, 0 < (p n).k) (wr : ∀ n, WellRootData (wellLienard c₀ 1 (Or.inl rfl) (p n) (hk n)))
    {Γ : ℕ → Set (ℝ × ℝ)} (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ 1 (Or.inl rfl) (p n) (hk n)) (wr n) (Γ n))
    {q : ℕ → ℝ × ℝ} (hq_mem : ∀ n, q n ∈ Γ n) :
    let lp := fun n => wellLienard c₀ 1 (Or.inl rfl) (p n) (hk n)
    Tendsto (fun n => ((lp n).toLienard (q n)).2 ^ 2 -
      (wellV0 b₀ c₀ 1 (p n).c ((so n).m ^ 2) - wellV0 b₀ c₀ 1 (p n).c (((lp n).toLienard (q n)).1 ^ 2)))
      atTop (𝓝 0) := by
  dsimp only
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨r, hr, _, _, _, _, _, _, hl_all⟩ := lem_limits hval hc0_eq (Or.inl rfl) (by norm_num) hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hp.eventually (Metric.ball_mem_nhds _ hr))
  refine ⟨N, fun n hn => ?_⟩
  have hnav : ¬ isUnavailableSide b₀ c₀ 1 (p n).c := by rintro ⟨h, _⟩; norm_num at h
  obtain ⟨hk', wr', _, _, _, _, hso'⟩ := hl_all (p n) (hN n hn) hnav
  let lp := wellLienard c₀ 1 (Or.inl rfl) (p n) (hk n)
  let lp' := wellLienard c₀ 1 (Or.inl rfl) (p n) hk'
  have hside' : ∀ pt ∈ Γ n, 0 < lp'.s * pt.1 := fun pt hpt => by simpa [lp', wellLienard] using hside n pt hpt
  obtain ⟨so'⟩ := lp'.exists_single_oval_of_well wr' (hΓ n) hside'
  have hm_eq : (so n).m = so'.m := singleOval_m_eq_of_same_orbit (so n) so'
  obtain ⟨z', hz', v', hfrom', hv'⟩ := singleOval_pt_decomp so' (hq_mem n)
  have hz'_pos : 0 < z' := so'.hm_pos.trans_le hz'.1
  have hto_eq : lp.toLienard (q n) = (z', v') := by
    change lp'.toLienard (q n) = (z', v')
    rw [hfrom', lp'.toLienard_fromLienard hz'_pos]
  have hbd := (hso' (Γ n) (hΓ n) hside' so').2.2.1 z' hz'
  rw [hto_eq, Real.dist_eq, sub_zero, hm_eq]
  rcases hv' with rfl | rfl
  · exact hbd.1
  · simpa [neg_sq] using hbd.2

private lemma freq_subseq {P : ℕ → Prop} (hfreq : ∃ᶠ n in atTop, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  have hf : ∀ N : ℕ, ∃ n ≥ N, P n := Filter.frequently_atTop.1 hfreq
  let φ : ℕ → ℕ := Nat.rec (hf 0).choose (fun _ k => (hf (k + 1)).choose)
  refine ⟨φ, strictMono_nat_of_lt_succ fun k => Nat.lt_of_succ_le (hf (φ k + 1)).choose_spec.1,
    fun k => by cases k with | zero => exact (hf 0).choose_spec.2 | succ k => exact (hf (φ k + 1)).choose_spec.2⟩

private lemma wellV0_cont_pos (b₀ c₀ : ℝ) : Continuous (wellV0 b₀ c₀ 1 c₀) := by
  have hV : wellV0 b₀ c₀ 1 c₀ = fun q => -q * baseF b₀ c₀ q := funext fun q => by
    rw [wellV0, if_neg (fun h => by have h1 := h.1; norm_num at h1)]; dsimp [baseF]; ring
  rw [hV]; unfold baseF; fun_prop

private lemma singleOval_n_le_Zu {b₀ c₀ n_val q_stop k_val : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hc0_eq : c₀ = 0 → b₀ = -2)
    (hk1 : 1 ≤ k_val) (hn_pos : 0 < n_val)
    (hVn_lt2 : wellV0 b₀ c₀ 1 c₀ (n_val ^ 2) < 2)
    (hnk_lt : n_val ^ k_val < q_stop)
    (hlin_qs : 0 < c₀ → b₀ / 2 + c₀ / 3 * (q_stop + baseFirstRoot b₀ c₀) < 0) :
    n_val ≤
      if c₀ < 0 then max 1 ((3 + |b₀ / 2|) / (-c₀ / 3))
      else if c₀ = 0 then 2
      else max 1 (-3 * b₀ / (2 * c₀)) := by
  have hV_eq : ∀ q, wellV0 b₀ c₀ 1 c₀ q = -q * baseF b₀ c₀ q := fun q => by
    rw [wellV0, if_neg (fun h => by have h1 := h.1; norm_num at h1)]; dsimp [baseF]; ring
  rcases hval with hc_neg | ⟨rfl, hb_neg⟩ | ⟨hc_pos, hb_neg, _⟩
  · rw [if_pos hc_neg]
    set x := n_val ^ 2
    have hx_pos : 0 < x := sq_pos_of_pos hn_pos
    have hVx := hVn_lt2
    rw [hV_eq] at hVx
    dsimp [baseF] at hVx
    have hV_exp : (-c₀ / 3) * x ^ 3 - (b₀ / 2) * x ^ 2 - x < 2 := by
      have h1 : -x * (1 + b₀ * x / 2 + c₀ * x ^ 2 / 3) =
          (-c₀ / 3) * x ^ 3 - (b₀ / 2) * x ^ 2 - x := by ring
      linarith
    have hc3 : 0 < -c₀ / 3 := by linarith
    have hx_le : x ≤ max 1 ((3 + |b₀ / 2|) / (-c₀ / 3)) := by
      rcases le_or_gt x 1 with hx1 | hx1
      · exact hx1.trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        have h2 : (-c₀ / 3) * x ^ 3 < 2 + |b₀ / 2| * x ^ 2 + x := by
          have hb_abs : (b₀ / 2) * x ^ 2 ≤ |b₀ / 2| * x ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self (b₀ / 2)) (sq_nonneg x)
          linarith
        have h3 : (-c₀ / 3) * x * x ^ 2 < (3 + |b₀ / 2|) * x ^ 2 := by
          have h1x : 1 ≤ x ^ 2 := by nlinarith
          have hxx : x ≤ x ^ 2 := by nlinarith
          nlinarith
        have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
        have h4 : (-c₀ / 3) * x < 3 + |b₀ / 2| := lt_of_mul_lt_mul_right h3 hx2_pos.le
        exact ((lt_div_iff₀' hc3).2 h4).le
    rcases le_or_gt n_val 1 with hn1 | hn1
    · exact hn1.trans (le_max_left _ _)
    · exact (show n_val ≤ x by dsimp [x]; nlinarith).trans hx_le
  · rw [if_neg (lt_irrefl 0), if_pos rfl]
    have hb0 : b₀ = -2 := hc0_eq rfl
    rw [hV_eq] at hVn_lt2
    dsimp [baseF] at hVn_lt2
    rw [hb0] at hVn_lt2
    have hV_exp : n_val ^ 2 * n_val ^ 2 - n_val ^ 2 < 2 := by
      have h1 : -(n_val ^ 2) * (1 + -2 * (n_val ^ 2) / 2 + 0 * (n_val ^ 2) ^ 2 / 3) =
          n_val ^ 2 * n_val ^ 2 - n_val ^ 2 := by ring
      linarith
    have hn2 : n_val ^ 2 < 2 := by nlinarith [sq_nonneg (n_val ^ 2 - 2)]
    nlinarith
  · rw [if_neg (not_lt.2 hc_pos.le), if_neg (ne_of_gt hc_pos)]
    have hfq := hlin_qs hc_pos
    have hqs_lt : q_stop < -3 * b₀ / (2 * c₀) := by
      have hx₁_pos : 0 < baseFirstRoot b₀ c₀ :=
        baseFirstRoot_pos (Or.inr (Or.inr ⟨hc_pos, hb_neg, by assumption⟩))
      have h1 : (c₀ / 3) * q_stop < -b₀ / 2 := by nlinarith
      exact (lt_div_iff₀' (by positivity : 0 < 2 * c₀)).2 (by linarith)
    rcases le_or_gt n_val 1 with hn1 | hn1
    · exact hn1.trans (le_max_left _ _)
    · have hnr : n_val ≤ n_val ^ k_val := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1.le hk1
      exact (hnr.trans (hnk_lt.le.trans hqs_lt.le)).trans (le_max_right _ _)

private lemma singleOval_z_uniform_bound {b₀ c₀ : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2)
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (hc_const : ∀ n, (p n).c = c₀)
    (hk : ∀ n, 0 < (p n).k) (wr : ∀ n, WellRootData (wellLienard c₀ 1 (Or.inl rfl) (p n) (hk n)))
    {Γ : ℕ → Set (ℝ × ℝ)} (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ 1 (Or.inl rfl) (p n) (hk n)) (wr n) (Γ n)) :
    ∃ Z_u : ℝ, 0 < Z_u ∧ ∀ᶠ n in atTop,
      let lp := wellLienard c₀ 1 (Or.inl rfl) (p n) (hk n)
      (so n).m ≤ Z_u ∧
      ∀ q ∈ Γ n,
        (lp.toLienard q).1 ≤ Z_u ∧
        (0 < c₀ → b₀ / 2 + c₀ / 3 * ((lp.toLienard q).1 ^ (p n).k + baseFirstRoot b₀ c₀) < 0) := by
  obtain ⟨r, hr, _, _, _, _, _, _, hl_all⟩ := lem_limits hval hc0_eq (Or.inl rfl) (by norm_num) one_pos
  have hk_t : Tendsto (fun n => (p n).k) atTop (𝓝 2) :=
    (continuous_apply (0 : Fin 7)).continuousAt.tendsto.comp
      (NormalParams.toFinCLE.continuous.continuousAt.tendsto.comp hp)
  have hev_k : ∀ᶠ n in atTop, (1 : ℝ) ≤ (p n).k := hk_t.eventually (Ici_mem_nhds (by norm_num))
  have hev : ∀ᶠ n in atTop, dist (p n) ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r ∧ (1 : ℝ) ≤ (p n).k :=
    (hp.eventually (Metric.ball_mem_nhds _ hr)).and hev_k
  let Z_u : ℝ :=
    if c₀ < 0 then max 1 ((3 + |b₀ / 2|) / (-c₀ / 3))
    else if c₀ = 0 then 2
    else max 1 (-3 * b₀ / (2 * c₀))
  have hZ_pos : 0 < Z_u := by
    dsimp [Z_u]; split_ifs with hc1 hc2
    · positivity
    · norm_num
    · positivity
  refine ⟨Z_u, hZ_pos, hev.mono fun n ⟨hdist, hk1⟩ => ?_⟩
  have hnav : ¬ isUnavailableSide b₀ c₀ 1 (p n).c := by rintro ⟨h, _⟩; norm_num at h
  obtain ⟨hk', wr', q_stop, hq_gt, hV_stop, _, hso'⟩ := hl_all (p n) hdist hnav
  let lp := wellLienard c₀ 1 (Or.inl rfl) (p n) (hk n)
  let lp' := wellLienard c₀ 1 (Or.inl rfl) (p n) hk'
  have hside' : ∀ pt ∈ Γ n, 0 < lp'.s * pt.1 := fun pt hpt => by simpa [lp', wellLienard] using hside n pt hpt
  obtain ⟨so'⟩ := lp'.exists_single_oval_of_well wr' (hΓ n) hside'
  have hprops := hso' (Γ n) (hΓ n) hside' so'
  have hnk_lt : so'.n ^ lp'.k < q_stop := hprops.1
  have hVm : wellV0 b₀ c₀ 1 c₀ (so'.m ^ 2) ≤ 1 := by simpa [hc_const n] using hprops.2.2.2.1
  have hVdiff : |wellV0 b₀ c₀ 1 c₀ (so'.m ^ 2) - wellV0 b₀ c₀ 1 c₀ (so'.n ^ 2)| < 1 := by
    simpa [hc_const n] using hprops.2.2.2.2.1
  have hVn_lt2 : wellV0 b₀ c₀ 1 c₀ (so'.n ^ 2) < 2 := by linarith [(abs_lt.1 hVdiff).1]
  have hn_pos : 0 < so'.n := so'.hm_pos.trans (so'.hm_lt_e.trans so'.he_lt_n)
  have hx₁_pos : 0 < baseFirstRoot b₀ c₀ := baseFirstRoot_pos hval
  have hV_eq : ∀ q, wellV0 b₀ c₀ 1 c₀ q = -q * baseF b₀ c₀ q := fun q => by
    rw [wellV0, if_neg (fun h => by have h1 := h.1; norm_num at h1)]; dsimp [baseF]; ring
  have hq_gt1 : baseFirstRoot b₀ c₀ < q_stop := by
    rw [wellZlim, if_neg (fun h => by have h1 := h.1; norm_num at h1)] at hq_gt
    simpa [one_mul, hc_const n] using hq_gt
  have hq_pos : 0 < q_stop := hx₁_pos.trans hq_gt1
  have hF_qs_neg : 0 < c₀ → b₀ / 2 + c₀ / 3 * (q_stop + baseFirstRoot b₀ c₀) < 0 := fun _ => by
    have hVs : 0 < wellV0 b₀ c₀ 1 c₀ q_stop := by simpa [hc_const n] using hV_stop
    rw [hV_eq] at hVs
    have hFq : baseF b₀ c₀ q_stop < 0 := by nlinarith
    have hfac : baseF b₀ c₀ q_stop =
        (q_stop - baseFirstRoot b₀ c₀) * (b₀ / 2 + c₀ / 3 * (q_stop + baseFirstRoot b₀ c₀)) := by
      have h0 := baseF_baseFirstRoot hval
      dsimp [baseF] at h0 ⊢; linarith [show (q_stop - baseFirstRoot b₀ c₀) *
        (b₀ / 2 + c₀ / 3 * (q_stop + baseFirstRoot b₀ c₀)) =
        (1 + b₀ * q_stop / 2 + c₀ * q_stop ^ 2 / 3) -
        (1 + b₀ * baseFirstRoot b₀ c₀ / 2 + c₀ * baseFirstRoot b₀ c₀ ^ 2 / 3) by ring]
    nlinarith
  have hn_le_Zu : so'.n ≤ Z_u :=
    singleOval_n_le_Zu hval hc0_eq hk1 hn_pos hVn_lt2 hnk_lt hF_qs_neg
  have hm_eq : (so n).m = so'.m := singleOval_m_eq_of_same_orbit (so n) so'
  refine ⟨hm_eq ▸ (so'.hm_lt_e.trans so'.he_lt_n).le.trans hn_le_Zu, fun q hq => ?_⟩
  obtain ⟨z', hz', v', hfrom', _⟩ := singleOval_pt_decomp so' hq
  have hz'_pos : 0 < z' := so'.hm_pos.trans_le hz'.1
  have hto_eq : (lp.toLienard q).1 = z' := by
    change (lp'.toLienard q).1 = z'
    rw [hfrom', lp'.toLienard_fromLienard hz'_pos]
  rw [hto_eq]
  refine ⟨hz'.2.trans hn_le_Zu, fun hc_pos => ?_⟩
  have hz_le_qs : z' ^ (p n).k < q_stop :=
    (Real.rpow_le_rpow hz'_pos.le hz'.2 hk'.le).trans_lt hnk_lt
  nlinarith [hF_qs_neg hc_pos]

private lemma singleOval_z_lim_le_firstRoot {b₀ c₀ : ℝ} (hval : ValidBaseParams b₀ c₀)
    {z_lim h₀ v_lim : ℝ} (hz_pos : 0 < z_lim)
    (hh0_neg : h₀ < 0) (hv_sq : v_lim ^ 2 = h₀ - wellV0 b₀ c₀ 1 c₀ (z_lim ^ 2))
    (hc_bound : 0 < c₀ → b₀ / 2 + c₀ / 3 * (z_lim ^ 2 + baseFirstRoot b₀ c₀) ≤ 0) :
    z_lim ^ 2 ≤ baseFirstRoot b₀ c₀ := by
  by_contra hgt; push Not at hgt
  set x₁ := baseFirstRoot b₀ c₀
  have hlin : b₀ / 2 + c₀ / 3 * (z_lim ^ 2 + x₁) ≤ 0 := by
    have hval' := hval
    rcases hval' with hc_neg | ⟨rfl, hb_neg⟩ | ⟨hc_pos, _, _⟩
    · have hd := deriv_baseF_baseFirstRoot_neg hval
      rw [deriv_baseF] at hd
      nlinarith
    · linarith
    · exact hc_bound hc_pos
  have hF_le : baseF b₀ c₀ (z_lim ^ 2) ≤ 0 := by
    have hfac : baseF b₀ c₀ (z_lim ^ 2) =
        (z_lim ^ 2 - x₁) * (b₀ / 2 + c₀ / 3 * (z_lim ^ 2 + x₁)) := by
      have h0 := baseF_baseFirstRoot hval
      dsimp [baseF, x₁] at h0 ⊢; linarith [show (z_lim ^ 2 - x₁) *
        (b₀ / 2 + c₀ / 3 * (z_lim ^ 2 + x₁)) =
        (1 + b₀ * (z_lim ^ 2) / 2 + c₀ * (z_lim ^ 2) ^ 2 / 3) -
        (1 + b₀ * x₁ / 2 + c₀ * x₁ ^ 2 / 3) by ring]
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hgt.le) hlin
  have hV_nn : 0 ≤ wellV0 b₀ c₀ 1 c₀ (z_lim ^ 2) := by
    rw [wellV0, if_neg (fun h => by have h1 := h.1; norm_num at h1)]
    have hfac : -(z_lim ^ 2) * baseF (1 * b₀) c₀ (z_lim ^ 2) =
        -(z_lim ^ 2 * baseF b₀ c₀ (z_lim ^ 2)) := by rw [one_mul]; ring
    rw [hfac]
    exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hF_le)
  linarith [sq_nonneg v_lim]

private lemma singleOval_mem_W_eventually {b₀ c₀ : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) {W : Set (ℝ × ℝ)} (hW_open : IsOpen W)
    {η : ℝ} (hshell : ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ baseFirstRoot b₀ c₀ →
      q.2 ^ 2 ≤ baseF b₀ c₀ q.1 → -η < (baseCubic b₀ c₀).eval q → q ∈ W)
    {u₀ ε₀ : ℝ} (hu₀_shell : ∀ v, |v - u₀| ≤ ε₀ →
      wellHctr b₀ c₀ 1 c₀ + v ^ 2 ∈ Set.Ioo (max (wellHctr b₀ c₀ 1 c₀) (-η)) 0)
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (hc_const : ∀ n, (p n).c = c₀)
    (hk : ∀ n, 0 < (p n).k) (wr : ∀ n, WellRootData (wellLienard c₀ 1 (Or.inl rfl) (p n) (hk n)))
    {Γ : ℕ → Set (ℝ × ℝ)} (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ 1 (Or.inl rfl) (p n) (hk n)) (wr n) (Γ n))
    (hv_bd : ∀ n, |(so n).v_pos (so n).e - u₀| < ε₀) :
    ∀ᶠ n in atTop, Γ n ⊆ W := by
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, ∃ q ∈ Γ n, q ∉ W := by
    rw [Filter.not_eventually] at hnot
    exact hnot.mono fun n hn => Set.not_subset.1 hn
  obtain ⟨φ, hφ_mono, hφ_ex⟩ := freq_subseq hfreq
  choose q hq_mem hq_nW using hφ_ex
  let lp_φ := fun k => wellLienard c₀ 1 (Or.inl rfl) (p (φ k)) (hk (φ k))
  let z := fun k => ((lp_φ k).toLienard (q k)).1
  let v := fun k => ((lp_φ k).toLienard (q k)).2
  have hp_φ : Tendsto (fun k => p (φ k)) atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩) :=
    hp.comp hφ_mono.tendsto_atTop
  have hzm_le : ∀ k, (so (φ k)).m ≤ z k := fun k => by
    obtain ⟨z', hz', v', hfrom', _⟩ := singleOval_pt_decomp (so (φ k)) (hq_mem k)
    have hto : (lp_φ k).toLienard (q k) = (z', v') := by
      rw [hfrom', (lp_φ k).toLienard_fromLienard ((so (φ k)).hm_pos.trans_le hz'.1)]
    change ((lp_φ k).toLienard (q k)).1 ≥ (so (φ k)).m
    rw [hto]; exact hz'.1
  have hz_pos_φ : ∀ k, 0 < z k := fun k => (so (φ k)).hm_pos.trans_le (hzm_le k)
  obtain ⟨Z_u, hZ_pos, hZ_ev⟩ := singleOval_z_uniform_bound hval hc0_eq hp_φ
    (fun k => hc_const (φ k)) (fun k => hk (φ k)) (fun k => wr (φ k))
    (fun k => hΓ (φ k)) (fun k => hside (φ k)) (fun k => so (φ k))
  have hv_sq_t := singleOval_v_sq_tendsto hval hc0_eq hp_φ
    (fun k => hk (φ k)) (fun k => wr (φ k)) (fun k => hΓ (φ k))
    (fun k => hside (φ k)) (fun k => so (φ k)) hq_mem
  obtain ⟨M_V, hM_V⟩ := (isCompact_Icc.image (wellV0_cont_pos b₀ c₀).norm).bddAbove
  let V_u : ℝ := Real.sqrt (max (2 * max M_V 0 + 1) 0)
  have hv_ev : ∀ᶠ k in atTop, v k ∈ Set.Icc (-V_u) V_u := by
    refine (hZ_ev.and (hv_sq_t.eventually (Metric.ball_mem_nhds _ one_pos))).mono fun k ⟨⟨hmZ, hqk⟩, hvsq⟩ => ?_
    obtain ⟨hzZ, _⟩ := hqk (q k) (hq_mem k)
    have hVbd : ∀ x ∈ Set.Icc 0 Z_u, |wellV0 b₀ c₀ 1 c₀ (x ^ 2)| ≤ max M_V 0 := fun x hx =>
      (hM_V ⟨x ^ 2, ⟨sq_nonneg _, pow_le_pow_left₀ hx.1 hx.2 2⟩, rfl⟩).trans (le_max_left _ _)
    have hm_le := hVbd (so (φ k)).m ⟨(so (φ k)).hm_pos.le, hmZ⟩
    have hz_le := hVbd (z k) ⟨(hz_pos_φ k).le, hzZ⟩
    have hv_err := Real.dist_eq _ 0 ▸ hvsq
    rw [sub_zero, hc_const (φ k)] at hv_err
    have hv_sq_le : v k ^ 2 ≤ V_u ^ 2 := by
      rw [Real.sq_sqrt (le_max_right _ _)]
      have := (abs_lt.1 hv_err).2
      have h1 := (abs_le.1 hm_le).2
      have h2 := (abs_le.1 hz_le).1
      nlinarith [le_max_left (2 * max M_V 0 + 1) 0]
    have hv_abs := sq_le_sq.1 hv_sq_le
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hv_abs
    exact abs_le.1 hv_abs
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 (hZ_ev.and hv_ev)
  let φ' : ℕ → ℕ := fun k => φ (k + K₀)
  have hK_box : ∀ k, ((so (φ' k)).m, (z (k + K₀), v (k + K₀))) ∈
      Set.Icc 0 Z_u ×ˢ (Set.Icc 0 Z_u ×ˢ Set.Icc (-V_u) V_u) := fun k => by
    obtain ⟨⟨hmZ, hqk⟩, hvmem⟩ := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
    exact ⟨⟨(so (φ' k)).hm_pos.le, hmZ⟩, ⟨⟨(hz_pos_φ _).le, (hqk _ (hq_mem _)).1⟩, hvmem⟩⟩
  have hbox_comp : IsCompact (Set.Icc 0 Z_u ×ˢ (Set.Icc 0 Z_u ×ˢ Set.Icc (-V_u) V_u)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨m_lim, z_lim, v_lim⟩, _, ψ, hψ_mono, hlim_t⟩ := hbox_comp.tendsto_subseq hK_box
  let τ : ℕ → ℕ := fun k => φ' (ψ k)
  have hm_t : Tendsto (fun k => (so (τ k)).m) atTop (𝓝 m_lim) := continuous_fst.tendsto _ |>.comp hlim_t
  have hz_t : Tendsto (fun k => z (ψ k + K₀)) atTop (𝓝 z_lim) :=
    (continuous_fst.comp continuous_snd).tendsto _ |>.comp hlim_t
  have hv_t : Tendsto (fun k => v (ψ k + K₀)) atTop (𝓝 v_lim) :=
    (continuous_snd.comp continuous_snd).tendsto _ |>.comp hlim_t
  have hp_τ : Tendsto (fun k => p (τ k)) atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩) :=
    hp_φ.comp ((Filter.tendsto_add_atTop_nat K₀).comp hψ_mono.tendsto_atTop)
  have hnav_τ : ∀ k, ¬ isUnavailableSide b₀ c₀ 1 (p (τ k)).c := fun _ ⟨h, _⟩ => by norm_num at h
  have hside_τ : ∀ k, ∀ pt ∈ Γ (τ k), 0 < (1 : ℝ) * pt.1 := fun k pt hpt => by
    simpa using hside (τ k) pt hpt
  have hve := singleOval_v_e_tendsto hval hc0_eq (Or.inl rfl) (by norm_num) hp_τ hnav_τ
    (fun k => hk (τ k)) (fun k => hΓ (τ k)) hside_τ (fun k => so (τ k)) hm_t
  have h1m1 : ¬ ((1 : ℝ) = -1 ∧ c₀ = 0) := fun h => by have h1 := h.1; norm_num at h1
  simp only [h1m1, ↓reduceIte] at hve
  set h_lim : ℝ := wellV0 b₀ c₀ 1 c₀ (m_lim ^ 2)
  set v_e_lim : ℝ := Real.sqrt (h_lim - wellHctr b₀ c₀ 1 c₀)
  have hve_diff : |v_e_lim - u₀| ≤ ε₀ := by
    have hcont : Tendsto (fun k => |(so (τ k)).v_pos (so (τ k)).e - u₀|) atTop (𝓝 |v_e_lim - u₀|) :=
      continuous_abs.continuousAt.tendsto.comp (hve.2.2.2.2.1.sub_const u₀)
    exact le_of_tendsto hcont (Eventually.of_forall fun k => (hv_bd (τ k)).le)
  have hhshell := hu₀_shell v_e_lim hve_diff
  have hve_sq : wellHctr b₀ c₀ 1 c₀ + v_e_lim ^ 2 = h_lim := by
    dsimp [v_e_lim]; rw [Real.sq_sqrt (sub_nonneg.2 hve.2.1.1)]; ring
  rw [hve_sq] at hhshell
  have hh_lt0 : h_lim < 0 := hhshell.2
  have hh_gt_eta : -η < h_lim := (le_max_right _ _).trans_lt hhshell.1
  have hm_pos_lim : 0 < m_lim := lt_of_le_of_ne hve.1.1 (Ne.symm fun hm0 => by
    have := hve.2.2.1.2 hm0; exact hh_lt0.ne this)
  have hm_le_z : m_lim ≤ z_lim := le_of_tendsto_of_tendsto hm_t hz_t
    (Eventually.of_forall fun k => hzm_le (ψ k + K₀))
  have hz_pos_lim : 0 < z_lim := hm_pos_lim.trans_le hm_le_z
  have hv_sq_τ : Tendsto (fun k => v (ψ k + K₀) ^ 2 -
      (wellV0 b₀ c₀ 1 c₀ ((so (τ k)).m ^ 2) - wellV0 b₀ c₀ 1 c₀ (z (ψ k + K₀) ^ 2))) atTop (𝓝 0) := by
    have hsub := hv_sq_t.comp ((Filter.tendsto_add_atTop_nat K₀).comp hψ_mono.tendsto_atTop)
    refine hsub.congr fun k => ?_
    dsimp only [Function.comp_def, z, v, τ, φ']
    rw [hc_const (φ (ψ k + K₀))]
  have hv_sq_lim : Tendsto (fun k => v (ψ k + K₀) ^ 2 -
      (wellV0 b₀ c₀ 1 c₀ ((so (τ k)).m ^ 2) - wellV0 b₀ c₀ 1 c₀ (z (ψ k + K₀) ^ 2))) atTop
      (𝓝 (v_lim ^ 2 - (h_lim - wellV0 b₀ c₀ 1 c₀ (z_lim ^ 2)))) :=
    (hv_t.pow 2).sub (((wellV0_cont_pos b₀ c₀).tendsto _ |>.comp (hm_t.pow 2)).sub
      ((wellV0_cont_pos b₀ c₀).tendsto _ |>.comp (hz_t.pow 2)))
  have hv_sq_eq : v_lim ^ 2 = h_lim - wellV0 b₀ c₀ 1 c₀ (z_lim ^ 2) := by
    have := tendsto_nhds_unique hv_sq_τ hv_sq_lim; linarith
  have hc_lim_bd : 0 < c₀ → b₀ / 2 + c₀ / 3 * (z_lim ^ 2 + baseFirstRoot b₀ c₀) ≤ 0 := fun hc_pos => by
    have hpow2 : Tendsto (fun k => z (ψ k + K₀) ^ (p (τ k)).k) atTop (𝓝 (z_lim ^ 2)) := by
      have hk_τ : Tendsto (fun k => (p (τ k)).k) atTop (𝓝 2) :=
        (continuous_apply (0 : Fin 7)).continuousAt.tendsto.comp
          (NormalParams.toFinCLE.continuous.continuousAt.tendsto.comp hp_τ)
      have hrp : Tendsto (fun k => z (ψ k + K₀) ^ (p (τ k)).k) atTop (𝓝 (z_lim ^ (2 : ℝ))) :=
        hz_t.rpow hk_τ (Or.inl hz_pos_lim.ne')
      rwa [Real.rpow_two] at hrp
    have ht_lin : Tendsto (fun k => b₀ / 2 + c₀ / 3 * (z (ψ k + K₀) ^ (p (τ k)).k + baseFirstRoot b₀ c₀))
        atTop (𝓝 (b₀ / 2 + c₀ / 3 * (z_lim ^ 2 + baseFirstRoot b₀ c₀))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (hpow2.add tendsto_const_nhds))
    exact le_of_tendsto ht_lin (Eventually.of_forall fun k =>
      (((hK₀ (ψ k + K₀) (Nat.le_add_left K₀ (ψ k))).1.2 (q (ψ k + K₀)) (hq_mem (ψ k + K₀))).2 hc_pos).le)
  have hz_le_x1 : z_lim ^ 2 ≤ baseFirstRoot b₀ c₀ :=
    singleOval_z_lim_le_firstRoot hval hz_pos_lim hh_lt0 hv_sq_eq hc_lim_bd
  let q_lim : ℝ × ℝ := (z_lim ^ 2, v_lim / z_lim)
  have heval_lim : (baseCubic b₀ c₀).eval q_lim = h_lim := by
    rw [baseCubic_eval]; dsimp [q_lim]
    have hV : wellV0 b₀ c₀ 1 c₀ (z_lim ^ 2) = -(z_lim ^ 2) * baseF b₀ c₀ (z_lim ^ 2) := by
      rw [wellV0, if_neg (fun h => by have h1 := h.1; norm_num at h1)]; dsimp [baseF]; ring
    have h1 : z_lim ^ 2 * ((v_lim / z_lim) ^ 2 - baseF b₀ c₀ (z_lim ^ 2)) =
        v_lim ^ 2 - z_lim ^ 2 * baseF b₀ c₀ (z_lim ^ 2) := by field_simp [hz_pos_lim.ne']
    linarith
  have hF_lim : q_lim.2 ^ 2 ≤ baseF b₀ c₀ q_lim.1 := by
    have : q_lim.1 * (q_lim.2 ^ 2 - baseF b₀ c₀ q_lim.1) ≤ 0 := by
      rw [← baseCubic_eval, heval_lim]; exact hh_lt0.le
    have hq1_pos : 0 < q_lim.1 := sq_pos_of_pos hz_pos_lim
    nlinarith
  have hqlim_W : q_lim ∈ W := hshell q_lim (sq_nonneg _) hz_le_x1 hF_lim (heval_lim ▸ hh_gt_eta)
  have hq_t : Tendsto (fun k => q (ψ k + K₀)) atTop (𝓝 q_lim) := by
    have h1 := singleOval_fromLienard_limit hp_τ (fun k => hk (τ k)) hz_t hv_t hz_pos_lim
    refine h1.congr fun k => ?_
    have hside_k : 0 < (lp_φ (ψ k + K₀)).s * (q (ψ k + K₀)).1 := by
      simpa [lp_φ, wellLienard] using hside (φ (ψ k + K₀)) (q (ψ k + K₀)) (hq_mem (ψ k + K₀))
    exact (lp_φ (ψ k + K₀)).fromLienard_toLienard hside_k
  obtain ⟨k, hkW⟩ := Filter.eventually_atTop.1 (hq_t.eventually (hW_open.mem_nhds hqlim_W))
  exact hq_nW (ψ k + K₀) (hkW k le_rfl)

end CyclicityLowerHelpers

section CyclicityLowerMain

private lemma exists_v_shell_eps {H_ctr η h₁ h₂ : ℝ}
    (hh₁_gt : H_ctr < h₁) (hη₁ : -η < h₁) (hh_lt : h₁ < h₂) (hh₂_lt : h₂ < 0) :
    let u₁ := Real.sqrt (h₁ - H_ctr)
    let u₂ := Real.sqrt (h₂ - H_ctr)
    0 < u₁ ∧ u₁ < u₂ ∧ ∃ ε₀ > (0 : ℝ), ε₀ ≤ (u₂ - u₁) / 3 ∧
      (∀ v, |v - u₁| ≤ ε₀ → H_ctr + v ^ 2 ∈ Set.Ioo (max H_ctr (-η)) 0) ∧
      (∀ v, |v - u₂| ≤ ε₀ → H_ctr + v ^ 2 ∈ Set.Ioo (max H_ctr (-η)) 0) := by
  dsimp only
  set u₁ := Real.sqrt (h₁ - H_ctr)
  set u₂ := Real.sqrt (h₂ - H_ctr)
  have hu₁_pos : 0 < u₁ := Real.sqrt_pos.2 (sub_pos.2 hh₁_gt)
  have hu₁_lt : u₁ < u₂ := Real.sqrt_lt_sqrt (sub_pos.2 hh₁_gt).le (by linarith)
  have hcont : Continuous fun v : ℝ => H_ctr + v ^ 2 := by fun_prop
  have hmem₁ : H_ctr + u₁ ^ 2 ∈ Set.Ioo (max H_ctr (-η)) 0 := by
    rw [Real.sq_sqrt (sub_pos.2 hh₁_gt).le, add_sub_cancel]
    exact ⟨max_lt hh₁_gt hη₁, hh_lt.trans hh₂_lt⟩
  have hmem₂ : H_ctr + u₂ ^ 2 ∈ Set.Ioo (max H_ctr (-η)) 0 := by
    rw [Real.sq_sqrt (by linarith : 0 ≤ h₂ - H_ctr), add_sub_cancel]
    exact ⟨max_lt (hh₁_gt.trans hh_lt) (hη₁.trans hh_lt), hh₂_lt⟩
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.mem_nhds_iff.1
    ((hcont.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hmem₁)))
  obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.mem_nhds_iff.1
    ((hcont.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hmem₂)))
  refine ⟨hu₁_pos, hu₁_lt, min ((u₂ - u₁) / 3) (min (δ₁ / 2) (δ₂ / 2)), by positivity,
    min_le_left _ _, fun v hv => hB₁ ?_, fun v hv => hB₂ ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq]
    exact hv.trans_lt ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁)))
  · rw [Metric.mem_ball, Real.dist_eq]
    exact hv.trans_lt ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂)))

private lemma singleOval_v_e_eq_of_eq {lp : LienardParams} {wr : WellRootData lp}
    {Γ₁ Γ₂ : Set (ℝ × ℝ)} (heq : Γ₁ = Γ₂)
    (so₁ : SingleOval lp wr Γ₁) (so₂ : SingleOval lp wr Γ₂) :
    so₁.v_pos so₁.e = so₂.v_pos so₂.e := by
  subst heq
  have hbr := singleOval_branches_eq so₁ so₂
  have he_eq : so₁.e = so₂.e := so₁.he_eq.trans so₂.he_eq.symm
  rw [← he_eq]
  exact (hbr.2.2 so₁.e ⟨so₁.hm_lt_e.le, so₁.he_lt_n.le⟩).1

theorem baseLoop_not_hasCyclicityAtMost_one {b₀ c₀ : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) :
    ¬ HasCyclicityAtMost (baseCubic b₀ c₀).hamField (baseLoop b₀ c₀) 1 := by
  rintro ⟨V, hV, U, hU, hV_bound⟩
  obtain ⟨W, hW_open, hloop_W, hW_V⟩ := mem_nhdsSet_iff_exists.1 hV
  obtain ⟨η, hη_pos, hshell⟩ := baseLoop_energy_shell hval hW_open hloop_W
  have hnav : ¬ isUnavailableSide b₀ c₀ 1 c₀ := by rintro ⟨h, _⟩; norm_num at h
  have hH_neg : wellHctr b₀ c₀ 1 c₀ < 0 := (well_limit_props hval (Or.inl rfl) hnav).2.2.1
  have H_ctr := wellHctr b₀ c₀ 1 c₀
  let M := max (wellHctr b₀ c₀ 1 c₀) (-η)
  have hM_neg : M < 0 := max_lt hH_neg (neg_neg_of_pos hη_pos)
  let h₁ : ℝ := M / 2
  let h₂ : ℝ := M / 4
  have hh₁ : h₁ ∈ Set.Ioo (wellHctr b₀ c₀ 1 c₀) 0 :=
    ⟨by dsimp [h₁, M]; linarith [le_max_left (wellHctr b₀ c₀ 1 c₀) (-η)], by dsimp [h₁]; linarith⟩
  have hh₂ : h₂ ∈ Set.Ioo (wellHctr b₀ c₀ 1 c₀) 0 :=
    ⟨by dsimp [h₂, M]; linarith [le_max_left (wellHctr b₀ c₀ 1 c₀) (-η)], by dsimp [h₂]; linarith⟩
  have hh_lt : h₁ < h₂ := by dsimp [h₁, h₂]; linarith
  have hη₁ : -η < h₁ := by dsimp [h₁, M]; linarith [le_max_right (wellHctr b₀ c₀ 1 c₀) (-η)]
  obtain ⟨wA, wB, hm₁, hm₂, hd₁, hd₂⟩ :=
    m_lin_secant_two_simple_zeros hval (Or.inl rfl) hnav hh₁ hh₂ hh_lt
  obtain ⟨hu₁_pos, hu₁_lt, ε₀, hε₀_pos, hε₀_le, hsh₁, hsh₂⟩ :=
    exists_v_shell_eps hh₁.1 hη₁ hh_lt hh₂.2
  obtain ⟨U_fp₁, U_w₁, r_μ₁, δ_e₁, hUfp₁, hfp₁, hUw₁, hw₁, hrμ₁, hδe₁, hmult₁⟩ :=
    lem_mult_simple_exists hval (Or.inl rfl) hnav (wA, wB, 1) hh₁ hm₁ hd₁.ne hε₀_pos
  obtain ⟨U_fp₂, U_w₂, r_μ₂, δ_e₂, hUfp₂, hfp₂, hUw₂, hw₂, hrμ₂, hδe₂, hmult₂⟩ :=
    lem_mult_simple_exists hval (Or.inl rfl) hnav (wA, wB, 1) hh₂ hm₂ hd₂.ne' hε₀_pos
  let p_of : ℝ → NormalParams := fun t => ⟨2 - t, 1, b₀, c₀, t, t ^ 2 * wA, t ^ 2 * wB⟩
  have hp_cont : Continuous p_of := NormalParams.continuous_mk_of
    (continuous_const.sub continuous_id) continuous_const continuous_const continuous_const
    continuous_id ((continuous_pow 2).mul continuous_const) ((continuous_pow 2).mul continuous_const)
  let t_raw : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht_tend : Tendsto t_raw atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let p_raw : ℕ → NormalParams := fun n => p_of (t_raw n)
  have hp_raw : Tendsto p_raw atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩) := by
    have h0 : p_of 0 = ⟨2, 1, b₀, c₀, 0, 0, 0⟩ := by simp [p_of]
    have hcomp := hp_cont.continuousAt.tendsto.comp ht_tend
    rw [h0] at hcomp
    exact hcomp
  obtain ⟨r_w, hr_w, _, _, _, hwr_fin⟩ :=
    available_well_root_structure_fin hval (Or.inl rfl) (by norm_num) (by norm_num) one_pos
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hp_raw.eventually (Metric.ball_mem_nhds _ hr_w))
  let p_mid : ℕ → NormalParams := fun n => p_raw (n + N₀)
  have hp_mid : Tendsto p_mid atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩) :=
    hp_raw.comp (Filter.tendsto_add_atTop_nat N₀)
  have hwr_ex : ∀ n, ∃ hk : 0 < (p_mid n).k,
      Nonempty (WellRootData (wellLienard c₀ 1 (Or.inl rfl) (p_mid n) hk)) := fun n => by
    obtain ⟨hk, wr, _⟩ := hwr_fin (p_mid n) (hN₀ (n + N₀) (Nat.le_add_left N₀ n))
    exact ⟨hk, ⟨wr⟩⟩
  let hk_mid : ∀ n, 0 < (p_mid n).k := fun n => (hwr_ex n).choose
  let wr_mid : ∀ n, WellRootData (wellLienard c₀ 1 (Or.inl rfl) (p_mid n) (hk_mid n)) :=
    fun n => (hwr_ex n).choose_spec.some
  have hnav_mid : ∀ n, ¬ isUnavailableSide b₀ c₀ 1 (p_mid n).c := fun _ ⟨h, _⟩ => by norm_num at h
  have hwell_t := wellSeq_FParam_and_e_tendsto hval hc0_eq (Or.inl rfl) (by norm_num)
    hp_mid hnav_mid hk_mid wr_mid
  have h1m1 : ¬ ((1 : ℝ) = -1 ∧ c₀ = 0) := fun h => by have h1 := h.1; norm_num at h1
  simp only [h1m1, ↓reduceIte] at hwell_t
  have hnf_t : Tendsto (fun n => normalField (p_mid n)) atTop (𝓝 (baseCubic b₀ c₀).hamField) := by
    rw [← normalField_base b₀ c₀]
    exact continuous_normalField.continuousAt.tendsto.comp hp_mid
  let μ_mid : ℕ → ℝ := fun n => t_raw (n + N₀) ^ 2
  have hμ_mid_t : Tendsto μ_mid atTop (𝓝 0) := by
    simpa [μ_mid] using (ht_tend.comp (Filter.tendsto_add_atTop_nat N₀)).pow 2
  have hev_cond : ∀ᶠ n in atTop,
      normalField (p_mid n) ∈ U ∧
      lpToFParam (wellLienard c₀ 1 (Or.inl rfl) (p_mid n) (hk_mid n)) ∈ U_fp₁ ∩ U_fp₂ ∧
      μ_mid n ∈ Metric.ball (0 : ℝ) (min r_μ₁ r_μ₂) ∧
      (wr_mid n).p_ν ^ (1 / (wellLienard c₀ 1 (Or.inl rfl) (p_mid n) (hk_mid n)).k) ∈
        Metric.ball (Real.sqrt (wellPlim b₀ c₀ 1 c₀)) (min δ_e₁ δ_e₂) :=
    (hnf_t.eventually hU).and
      ((hwell_t.1.eventually ((hUfp₁.inter hUfp₂).mem_nhds ⟨hfp₁, hfp₂⟩)).and
        ((hμ_mid_t.eventually (Metric.ball_mem_nhds 0 (lt_min hrμ₁ hrμ₂))).and
          (hwell_t.2.eventually (Metric.ball_mem_nhds _ (lt_min hδe₁ hδe₂)))))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hev_cond
  let p' : ℕ → NormalParams := fun n => p_mid (n + N₁)
  let μ' : ℕ → ℝ := fun n => μ_mid (n + N₁)
  let hk' : ∀ n, 0 < (p' n).k := fun n => hk_mid (n + N₁)
  let wr' : ∀ n, WellRootData (wellLienard c₀ 1 (Or.inl rfl) (p' n) (hk' n)) :=
    fun n => wr_mid (n + N₁)
  let lp' : ∀ n, LienardParams := fun n => wellLienard c₀ 1 (Or.inl rfl) (p' n) (hk' n)
  have hbuild : ∀ n,
      (∃ Γ₁, ∃ so₁ : SingleOval (lp' n) (wr' n) Γ₁,
        IsLimitCycle (normalField (p' n)) Γ₁ ∧ (∀ q ∈ Γ₁, 0 < q.1) ∧
        |so₁.v_pos so₁.e - Real.sqrt (h₁ - wellHctr b₀ c₀ 1 c₀)| < ε₀) ∧
      (∃ Γ₂, ∃ so₂ : SingleOval (lp' n) (wr' n) Γ₂,
        IsLimitCycle (normalField (p' n)) Γ₂ ∧ (∀ q ∈ Γ₂, 0 < q.1) ∧
        |so₂.v_pos so₂.e - Real.sqrt (h₂ - wellHctr b₀ c₀ 1 c₀)| < ε₀) := fun n => by
    obtain ⟨_, hfp_n, hμ_n, he_n⟩ := hN₁ (n + N₁) (Nat.le_add_left N₁ n)
    have hμ_ne : μ' n ≠ 0 := by
      dsimp [μ', μ_mid, t_raw]; positivity
    have h1m1' : ¬ ((1 : ℝ) = -1 ∧ c₀ = 0 ∧ c₀ < 0) := fun h => by
      have h1 := h.1; norm_num at h1
    have hA : (lp' n).A = μ' n * wA := by
      simp only [lp', p', p_mid, p_raw, p_of, μ', μ_mid, LienardParams.A, wellLienard, wellDelta,
        if_neg h1m1', one_mul]
    have hB : (lp' n).B = μ' n * wB := by
      simp only [lp', p', p_mid, p_raw, p_of, μ', μ_mid, LienardParams.B, wellLienard, wellDelta,
        if_neg h1m1', one_mul, div_one]
    have hC : (lp' n).C = μ' n * 1 := by
      simp only [lp', p', p_mid, p_raw, p_of, μ', μ_mid, LienardParams.C, LienardParams.D,
        wellLienard, wellDelta, if_neg h1m1']
      ring
    have htoNP : (lp' n).toNormalParams = p' n := by rfl
    obtain ⟨Γ₁, so₁, hLC₁, _, hside₁, hv₁, _⟩ := hmult₁ (lp' n) (wr' n) (wA, wB, 1) (μ' n)
      hfp_n.1 hw₁ (Metric.ball_subset_ball (min_le_left _ _) hμ_n) hμ_ne hA hB hC
      (Metric.ball_subset_ball (min_le_left _ _) he_n)
    obtain ⟨Γ₂, so₂, hLC₂, _, hside₂, hv₂, _⟩ := hmult₂ (lp' n) (wr' n) (wA, wB, 1) (μ' n)
      hfp_n.2 hw₂ (Metric.ball_subset_ball (min_le_right _ _) hμ_n) hμ_ne hA hB hC
      (Metric.ball_subset_ball (min_le_right _ _) he_n)
    rw [htoNP] at hLC₁ hLC₂
    exact ⟨⟨Γ₁, so₁, hLC₁, fun q hq => by simpa [lp', wellLienard] using hside₁ q hq, hv₁⟩,
      ⟨Γ₂, so₂, hLC₂, fun q hq => by simpa [lp', wellLienard] using hside₂ q hq, hv₂⟩⟩
  let Γ₁ : ℕ → Set (ℝ × ℝ) := fun n => (hbuild n).1.choose
  let so₁ : ∀ n, SingleOval (lp' n) (wr' n) (Γ₁ n) := fun n => (hbuild n).1.choose_spec.choose
  let Γ₂ : ℕ → Set (ℝ × ℝ) := fun n => (hbuild n).2.choose
  let so₂ : ∀ n, SingleOval (lp' n) (wr' n) (Γ₂ n) := fun n => (hbuild n).2.choose_spec.choose
  have hp' : Tendsto p' atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩) :=
    hp_mid.comp (Filter.tendsto_add_atTop_nat N₁)
  have hc_const : ∀ n, (p' n).c = c₀ := fun _ => rfl
  have hΓ₁_W : ∀ᶠ n in atTop, Γ₁ n ⊆ W := singleOval_mem_W_eventually hval hc0_eq hW_open hshell hsh₁
    hp' hc_const hk' wr' (fun n => (hbuild n).1.choose_spec.choose_spec.1.1)
    (fun n => (hbuild n).1.choose_spec.choose_spec.2.1) so₁
    (fun n => (hbuild n).1.choose_spec.choose_spec.2.2)
  have hΓ₂_W : ∀ᶠ n in atTop, Γ₂ n ⊆ W := singleOval_mem_W_eventually hval hc0_eq hW_open hshell hsh₂
    hp' hc_const hk' wr' (fun n => (hbuild n).2.choose_spec.choose_spec.1.1)
    (fun n => (hbuild n).2.choose_spec.choose_spec.2.1) so₂
    (fun n => (hbuild n).2.choose_spec.choose_spec.2.2)
  obtain ⟨n, h1W, h2W⟩ := (hΓ₁_W.and hΓ₂_W).exists
  have hX_U : normalField (p' n) ∈ U := (hN₁ (n + N₁) (Nat.le_add_left N₁ n)).1
  have hne : Γ₁ n ≠ Γ₂ n := fun heq => by
    have hv_eq : (so₁ n).v_pos (so₁ n).e = (so₂ n).v_pos (so₂ n).e :=
      singleOval_v_e_eq_of_eq heq (so₁ n) (so₂ n)
    have hb1 : |(so₁ n).v_pos (so₁ n).e - Real.sqrt (h₁ - wellHctr b₀ c₀ 1 c₀)| < ε₀ :=
      (hbuild n).1.choose_spec.choose_spec.2.2
    have hb2 : |(so₂ n).v_pos (so₂ n).e - Real.sqrt (h₂ - wellHctr b₀ c₀ 1 c₀)| < ε₀ :=
      (hbuild n).2.choose_spec.choose_spec.2.2
    have h1 := abs_lt.1 hb1
    have h2 := abs_lt.1 hb2
    linarith [h1.1, h1.2, h2.1, h2.2, hv_eq, hε₀_le]
  have hsub_set : ({Γ₁ n, Γ₂ n} : Set (Set (ℝ × ℝ))) ⊆
      { Γ | IsLimitCycle (normalField (p' n)) Γ ∧ Γ ⊆ V } := by
    intro Γ hΓ_mem
    rcases hΓ_mem with rfl | rfl
    · exact ⟨(hbuild n).1.choose_spec.choose_spec.1, h1W.trans hW_V⟩
    · exact ⟨(hbuild n).2.choose_spec.choose_spec.1, h2W.trans hW_V⟩
  obtain ⟨hfin, hcard_le1⟩ := hV_bound (normalField (p' n)) hX_U
  have h2_le := (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hsub_set hfin)
  exact absurd (h2_le.trans hcard_le1) (by decide)

private lemma hasCyclicityAtMost_one_of_le {X₀ : QuadField} {K : Set (ℝ × ℝ)} {M : ℕ}
    (hM : M ≤ 1) (h : HasCyclicityAtMost X₀ K M) : HasCyclicityAtMost X₀ K 1 := by
  obtain ⟨V, hV, U, hU, hbd⟩ := h
  exact ⟨V, hV, U, hU, fun X hX => ⟨(hbd X hX).1, (hbd X hX).2.trans hM⟩⟩

private lemma hasCyclicityAtMost_mono_set {X₀ : QuadField} {K₁ K₂ : Set (ℝ × ℝ)} {N : ℕ}
    (hsub : K₁ ⊆ K₂) (h : HasCyclicityAtMost X₀ K₂ N) : HasCyclicityAtMost X₀ K₁ N := by
  obtain ⟨V, hV, U, hU, hbd⟩ := h
  exact ⟨V, nhdsSet_mono hsub hV, U, hU, hbd⟩

theorem hamField_hasCyclicity_two (H : CubicPoly) (L : Set (ℝ × ℝ))
    (hL : IsTwoSaddleLoop H.hamField L) :
    HasCyclicity H.hamField L 2 ∧
    HasCyclicity H.hamField (closedPeriodAnnulus H.hamField L) 2 := by
  have hbd := hamField_plane_bound H ⟨L, hL⟩
  have hU_bd : ∃ U ∈ 𝓝 H.hamField, ∀ X ∈ U, totalLimitCycleMultiplicity X ≤ 2 := by
    obtain ⟨U, hU, hX⟩ := hbd
    exact ⟨U, hU, fun X hX_mem => (hX X hX_mem).1⟩
  obtain ⟨A, c_time, b₀, c₀, hc_pos, hval, hc0_eq, hpush, himg⟩ := base_normal_form H L hL
  have hnot_base := baseLoop_not_hasCyclicityAtMost_one hval hc0_eq
  have hnot_L : ¬ HasCyclicityAtMost H.hamField L 1 := by
    rwa [← QuadField.hasCyclicityAtMost_pushforward hc_pos H.hamField L 1, hpush, himg]
  have hnot_ann : ¬ HasCyclicityAtMost H.hamField (closedPeriodAnnulus H.hamField L) 1 := by
    intro hcyc
    have hcyc_push : HasCyclicityAtMost (baseCubic b₀ c₀).hamField
        (closedPeriodAnnulus (baseCubic b₀ c₀).hamField (baseLoop b₀ c₀)) 1 := by
      rw [← hpush, ← himg, QuadField.closedPeriodAnnulus_pushforward hc_pos H.hamField L]
      exact (QuadField.hasCyclicityAtMost_pushforward hc_pos H.hamField (closedPeriodAnnulus H.hamField L) 1).2 hcyc
    rw [closedPeriodAnnulus_baseCubic hval] at hcyc_push
    exact hnot_base (hasCyclicityAtMost_mono_set Set.subset_union_left hcyc_push)
  refine ⟨⟨hasCyclicityAtMost_two_of_plane_bound L hU_bd, fun M hM hcycM =>
    hnot_L (hasCyclicityAtMost_one_of_le (Nat.lt_succ_iff.1 hM) hcycM)⟩,
    ⟨hasCyclicityAtMost_two_of_plane_bound (closedPeriodAnnulus H.hamField L) hU_bd, fun M hM hcycM =>
      hnot_ann (hasCyclicityAtMost_one_of_le (Nat.lt_succ_iff.1 hM) hcycM)⟩⟩

end CyclicityLowerMain

end TwoSaddlePairs
