module

public import TwoSaddlePairs.BoundaryPassageCase2

@[expose] public section

/-!
# Global Plane Bound (`PlaneBound`)

This module proves:
1. Single-well periodic orbit multiplicity bounds (`single_well_at_most_two_periodic`,
   `single_well_BC_nonpos_at_most_one`) and stability sign when `B * C ≤ 0`
   (`single_well_BC_nonpos_stability`).
2. Opposite hyperbolicity and stability for any two nested limit cycles in the same well
   (`nested_pair_opposite_stability`, Cases A, B, C, D1, D2).
3. Global quadratic vector field bound on `ℝ²` near `normalField ⟨2, 1, b₀, c₀, 0, 0, 0⟩`
   (`normalField_plane_bound`) and near `(baseCubic b₀ c₀).hamField` (`hamField_plane_bound`).
-/

namespace TwoSaddlePairs

open Filter Topology Set

section PlaneHelpers

/-! ## 1. Combinatorial, Normalization, and Convergence Helpers -/

lemma finset_mult_ge_two_cases {α : Type*} [DecidableEq α] (S : Finset α) (mult : α → ℕ)
    (hpos : ∀ a ∈ S, 1 ≤ mult a) (hsum : 2 ≤ ∑ a ∈ S, mult a) :
    (∃ a ∈ S, 2 ≤ mult a) ∨ (∃ a ∈ S, ∃ b ∈ S, a ≠ b) := by
  by_cases h1 : ∃ a ∈ S, 2 ≤ mult a
  · exact Or.inl h1
  · right
    have hcard : 2 ≤ S.card := by
      have hle1 : ∀ a ∈ S, mult a ≤ 1 := fun a ha => by
        by_contra hgt
        exact h1 ⟨a, ha, by omega⟩
      calc 2 ≤ ∑ a ∈ S, mult a := hsum
        _ ≤ ∑ _a ∈ S, (1 : ℕ) := Finset.sum_le_sum hle1
        _ = S.card := by simp
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
    exact ⟨a, ha, b, hb, hab⟩

lemma enat_min_toNat_ge {a : ℕ∞} {k : ℕ} (hk : k ≤ 3) (ha : (k : ℕ∞) ≤ a) :
    k ≤ (min (3 : ℕ∞) a).toNat := by
  have hmin : (k : ℕ∞) ≤ min (3 : ℕ∞) a := le_min (Nat.cast_le.2 hk) ha
  have hne : min (3 : ℕ∞) a ≠ ⊤ := ((min_le_left (3 : ℕ∞) a).trans_lt (ENat.natCast_lt_top 3)).ne
  rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hne]
  exact hmin

lemma deriv_div_xi_strictAntiOn {b₀ c₀ s c wA wB : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    let g : ℝ → ℝ := fun h => deriv (mRatio b₀ c₀ s c wA wB 1) h / deriv (wellXi b₀ c₀ s c) h
    StrictAntiOn g (Ico (wellHctr b₀ c₀ s c) 0) := by
  intro g
  have hcont : ContinuousOn g (Ico (wellHctr b₀ c₀ s c) 0) := by
    intro h hh
    have hc := well_prop_curvature hval hs havail hh
    have h_ana : AnalyticAt ℝ (fun t => wB + deriv (wellEta b₀ c₀ s c) t / deriv (wellXi b₀ c₀ s c) t) h :=
      analyticAt_const.add (hc.2.1.deriv.div hc.1.deriv hc.2.2.2.2.1.ne)
    have hev : g =ᶠ[𝓝 h] fun t => wB + deriv (wellEta b₀ c₀ s c) t / deriv (wellXi b₀ c₀ s c) t := by
      filter_upwards [hc.1.eventually_analyticAt, hc.2.1.eventually_analyticAt,
        hc.1.deriv.continuousAt.eventually_ne hc.2.2.2.2.1.ne] with t ht1 ht2 ht3
      have hm_eq : mRatio b₀ c₀ s c wA wB 1 =
          fun τ => wA + wB * wellXi b₀ c₀ s c τ + 1 * wellEta b₀ c₀ s c τ := rfl
      have hd1 : HasDerivAt (fun τ => wA + wB * wellXi b₀ c₀ s c τ + 1 * wellEta b₀ c₀ s c τ)
          (0 + wB * deriv (wellXi b₀ c₀ s c) t + 1 * deriv (wellEta b₀ c₀ s c) t) t :=
        ((hasDerivAt_const t wA).add (ht1.differentiableAt.hasDerivAt.const_mul wB)).add
          (ht2.differentiableAt.hasDerivAt.const_mul 1)
      have hdm : deriv (mRatio b₀ c₀ s c wA wB 1) t =
          wB * deriv (wellXi b₀ c₀ s c) t + deriv (wellEta b₀ c₀ s c) t := by
        rw [hm_eq, hd1.deriv]; ring
      dsimp [g]; rw [hdm]; field_simp [ht3]
    exact (h_ana.continuousAt.congr hev.symm).continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _) hcont fun h hh => ?_
  rw [interior_Ico] at hh
  have hh_ico : h ∈ Ico (wellHctr b₀ c₀ s c) 0 := ⟨hh.1.le, hh.2⟩
  have hc := well_prop_curvature hval hs havail hh_ico
  have hξ_an := hc.1
  have hη_an := hc.2.1
  have hdξ := hc.2.2.2.2.1
  have hdet := hc.2.2.2.2.2.2
  have hev : g =ᶠ[𝓝 h] fun t => wB + deriv (wellEta b₀ c₀ s c) t / deriv (wellXi b₀ c₀ s c) t := by
    filter_upwards [hξ_an.eventually_analyticAt, hη_an.eventually_analyticAt,
      hξ_an.deriv.continuousAt.eventually_ne hdξ.ne] with t ht1 ht2 ht3
    have hm_eq : mRatio b₀ c₀ s c wA wB 1 =
        fun τ => wA + wB * wellXi b₀ c₀ s c τ + 1 * wellEta b₀ c₀ s c τ := rfl
    have hd1 : HasDerivAt (fun τ => wA + wB * wellXi b₀ c₀ s c τ + 1 * wellEta b₀ c₀ s c τ)
        (0 + wB * deriv (wellXi b₀ c₀ s c) t + 1 * deriv (wellEta b₀ c₀ s c) t) t :=
      ((hasDerivAt_const t wA).add (ht1.differentiableAt.hasDerivAt.const_mul wB)).add
        (ht2.differentiableAt.hasDerivAt.const_mul 1)
    have hdm : deriv (mRatio b₀ c₀ s c wA wB 1) t =
        wB * deriv (wellXi b₀ c₀ s c) t + deriv (wellEta b₀ c₀ s c) t := by
      rw [hm_eq, hd1.deriv]; ring
    dsimp [g]; rw [hdm]; field_simp [ht3]
  have hd_ξ1 : HasDerivAt (deriv (wellXi b₀ c₀ s c)) (iteratedDeriv 2 (wellXi b₀ c₀ s c) h) h := by
    rw [show iteratedDeriv 2 (wellXi b₀ c₀ s c) h = deriv (deriv (wellXi b₀ c₀ s c)) h by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact hξ_an.deriv.differentiableAt.hasDerivAt
  have hd_η1 : HasDerivAt (deriv (wellEta b₀ c₀ s c)) (iteratedDeriv 2 (wellEta b₀ c₀ s c) h) h := by
    rw [show iteratedDeriv 2 (wellEta b₀ c₀ s c) h = deriv (deriv (wellEta b₀ c₀ s c)) h by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact hη_an.deriv.differentiableAt.hasDerivAt
  have hd_div := ((hd_η1.div hd_ξ1 hdξ.ne).const_add wB).congr_of_eventuallyEq hev
  rw [hd_div.deriv]
  have hnum : iteratedDeriv 2 (wellEta b₀ c₀ s c) h * deriv (wellXi b₀ c₀ s c) h -
      deriv (wellEta b₀ c₀ s c) h * iteratedDeriv 2 (wellXi b₀ c₀ s c) h < 0 := by linarith
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_ne_zero hdξ.ne)

lemma wellLienard_AC_tendsto_zero {b₀ c₀ s : ℝ} (hs : s = 1 ∨ s = -1)
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (hk : ∀ n, 0 < (p n).k) :
    Tendsto (fun n => (wellLienard c₀ s hs (p n) (hk n)).A) atTop (𝓝 0) ∧
    Tendsto (fun n => (wellLienard c₀ s hs (p n) (hk n)).C) atTop (𝓝 0) := by
  have hfin := NormalParams.toFinCLE.continuous.continuousAt.tendsto.comp hp
  have hk_t : Tendsto (fun n => (p n).k) atTop (𝓝 2) :=
    (continuous_apply (0 : Fin 7)).continuousAt.tendsto.comp hfin
  have hc_t : Tendsto (fun n => (p n).c) atTop (𝓝 c₀) :=
    (continuous_apply (3 : Fin 7)).continuousAt.tendsto.comp hfin
  have hd_t : Tendsto (fun n => (p n).d) atTop (𝓝 0) :=
    (continuous_apply (4 : Fin 7)).continuousAt.tendsto.comp hfin
  have hα_t : Tendsto (fun n => (p n).α) atTop (𝓝 0) :=
    (continuous_apply (5 : Fin 7)).continuousAt.tendsto.comp hfin
  have hδ_bd : ∀ᶠ n in atTop, |(wellLienard c₀ s hs (p n) (hk n)).δ| ≤ Real.sqrt (|c₀| + 1) + 1 := by
    filter_upwards [hc_t.eventually (Metric.ball_mem_nhds c₀ one_pos)] with n hn
    have hpc := abs_lt.1 (by simpa [Metric.mem_ball, Real.dist_eq] using hn)
    have hcn : |(p n).c| ≤ |c₀| + 1 := abs_le.2 ⟨by linarith [neg_le_abs c₀], by linarith [le_abs_self c₀]⟩
    dsimp [wellLienard, wellDelta]
    split_ifs with h
    · have hsq : Real.sqrt (-(p n).c) ≤ Real.sqrt (|c₀| + 1) :=
        Real.sqrt_le_sqrt (by linarith [neg_le_abs (p n).c])
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith
    · norm_num
  constructor
  · rw [Metric.tendsto_atTop]; intro ε hε
    let M := Real.sqrt (|c₀| + 1) + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (hδ_bd.and (hα_t.eventually (Metric.ball_mem_nhds 0 (div_pos hε hM_pos))))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hA_eq : (wellLienard c₀ s hs (p n) (hk n)).A =
        (wellLienard c₀ s hs (p n) (hk n)).δ * (p n).α := rfl
    rw [hA_eq, abs_mul]
    have h2 : |(p n).α| < ε / M := by simpa [Metric.mem_ball, Real.dist_eq] using (hN n hn).2
    calc |(wellLienard c₀ s hs (p n) (hk n)).δ| * |(p n).α|
        ≤ M * |(p n).α| := mul_le_mul_of_nonneg_right (hN n hn).1 (abs_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left h2 hM_pos
      _ = ε := mul_div_cancel₀ _ hM_pos.ne'
  · rw [Metric.tendsto_atTop]; intro ε hε
    let M : ℝ := (Real.sqrt (|c₀| + 1) + 1) ^ 3
    have hM_pos : 0 < M := by positivity
    have h2d : Tendsto (fun n => (2 - (p n).k) * (p n).d) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).sub hk_t).mul hd_t
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (hδ_bd.and (h2d.eventually (Metric.ball_mem_nhds 0 (div_pos hε hM_pos))))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hC_eq : |(wellLienard c₀ s hs (p n) (hk n)).C| =
        |(wellLienard c₀ s hs (p n) (hk n)).δ| ^ 3 * |(2 - (p n).k) * (p n).d| := by
      have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      dsimp [LienardParams.C, LienardParams.D]
      have : (2 - (wellLienard c₀ s hs (p n) (hk n)).k) *
          ((wellLienard c₀ s hs (p n) (hk n)).s * (wellLienard c₀ s hs (p n) (hk n)).δ ^ 3 *
            (wellLienard c₀ s hs (p n) (hk n)).d) =
          s * (wellLienard c₀ s hs (p n) (hk n)).δ ^ 3 * ((2 - (p n).k) * (p n).d) := by
        dsimp [wellLienard]; ring
      rw [this, abs_mul, abs_mul, hs_abs, one_mul, abs_pow]
    rw [hC_eq]
    have h1 : |(wellLienard c₀ s hs (p n) (hk n)).δ| ^ 3 ≤ M :=
      pow_le_pow_left₀ (abs_nonneg _) (hN n hn).1 3
    have h2 : |(2 - (p n).k) * (p n).d| < ε / M := by
      simpa [Metric.mem_ball, Real.dist_eq] using (hN n hn).2
    calc |(wellLienard c₀ s hs (p n) (hk n)).δ| ^ 3 * |(2 - (p n).k) * (p n).d|
        ≤ M * |(2 - (p n).k) * (p n).d| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left h2 hM_pos
      _ = ε := mul_div_cancel₀ _ hM_pos.ne'

lemma normalize_ABC_subseq {b₀ c₀ s : ℝ} (hs : s = 1 ∨ s = -1)
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (hk : ∀ n, 0 < (p n).k)
    (hB0 : Tendsto (fun n => (wellLienard c₀ s hs (p n) (hk n)).B) atTop (𝓝 0))
    (hG_ne : ∀ n, ¬ ((wellLienard c₀ s hs (p n) (hk n)).A = 0 ∧
      (wellLienard c₀ s hs (p n) (hk n)).B = 0 ∧
      (wellLienard c₀ s hs (p n) (hk n)).C = 0)) :
    ∃ (φ : ℕ → ℕ) (μ : ℕ → ℝ) (w : ℕ → ℝ × ℝ × ℝ) (w₀ : ℝ × ℝ × ℝ),
      StrictMono φ ∧ (∀ k, 0 < μ k) ∧ Tendsto μ atTop (𝓝 0) ∧
      (∀ k, w k ∈ Metric.sphere (0 : ℝ × ℝ × ℝ) 1) ∧
      w₀ ∈ Metric.sphere (0 : ℝ × ℝ × ℝ) 1 ∧
      Tendsto w atTop (𝓝 w₀) ∧
      (w₀.1 ≠ 0 ∨ w₀.2.1 ≠ 0 ∨ w₀.2.2 ≠ 0) ∧
      (∀ k, (wellLienard c₀ s hs (p (φ k)) (hk (φ k))).A = μ k * (w k).1) ∧
      (∀ k, (wellLienard c₀ s hs (p (φ k)) (hk (φ k))).B = μ k * (w k).2.1) ∧
      (∀ k, (wellLienard c₀ s hs (p (φ k)) (hk (φ k))).C = μ k * (w k).2.2) := by
  let tw : ℕ → ℝ × (ℝ × ℝ × ℝ) := fun n =>
    let lp := wellLienard c₀ s hs (p n) (hk n)
    truncWeight lp.A lp.B lp.C
  have hmem : ∀ n, (tw n).2 ∈ Metric.sphere (0 : ℝ × ℝ × ℝ) 1 := fun n =>
    (truncWeight_spec _ _ _).2.2.1
  obtain ⟨w₀, hw₀_mem, φ, hφ_mono, hw_tend⟩ :=
    (isCompact_sphere (0 : ℝ × ℝ × ℝ) 1).tendsto_subseq hmem
  obtain ⟨hA0, hC0⟩ := wellLienard_AC_tendsto_zero hs hp hk
  have hv0 : Tendsto (fun n =>
      ((wellLienard c₀ s hs (p n) (hk n)).A,
       (wellLienard c₀ s hs (p n) (hk n)).B,
       (wellLienard c₀ s hs (p n) (hk n)).C)) atTop (𝓝 (0, 0, 0)) :=
    hA0.prodMk_nhds (hB0.prodMk_nhds hC0)
  have hμ_tend : Tendsto (fun k => (tw (φ k)).1) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n =>
        ‖((wellLienard c₀ s hs (p n) (hk n)).A,
          (wellLienard c₀ s hs (p n) (hk n)).B,
          (wellLienard c₀ s hs (p n) (hk n)).C)‖) atTop (𝓝 0) := by
      simpa using hv0.norm
    refine (hnorm.comp hφ_mono.tendsto_atTop).congr fun k => ?_
    dsimp [tw, truncWeight]
    have hne : ((wellLienard c₀ s hs (p (φ k)) (hk (φ k))).A,
        (wellLienard c₀ s hs (p (φ k)) (hk (φ k))).B,
        (wellLienard c₀ s hs (p (φ k)) (hk (φ k))).C) ≠ 0 := by
      intro h0
      apply hG_ne (φ k)
      exact ⟨congrArg Prod.fst h0, congrArg (fun q => q.2.1) h0, congrArg (fun q => q.2.2) h0⟩
    rw [if_neg hne]
  have hw0_ne : w₀.1 ≠ 0 ∨ w₀.2.1 ≠ 0 ∨ w₀.2.2 ≠ 0 := by
    by_contra h0; push Not at h0
    have hw_zero : w₀ = 0 := Prod.ext h0.1 (Prod.ext h0.2.1 h0.2.2)
    rw [Metric.mem_sphere, dist_zero_right, hw_zero, norm_zero] at hw₀_mem
    linarith
  refine ⟨φ, fun k => (tw (φ k)).1, fun k => (tw (φ k)).2, w₀, hφ_mono, fun k => ?_, hμ_tend,
    fun k => hmem (φ k), hw₀_mem, hw_tend, hw0_ne,
    fun k => (truncWeight_spec _ _ _).2.2.2.1,
    fun k => (truncWeight_spec _ _ _).2.2.2.2.1,
    fun k => (truncWeight_spec _ _ _).2.2.2.2.2.1⟩
  have hsp := truncWeight_spec
    (wellLienard c₀ s hs (p (φ k)) (hk (φ k))).A
    (wellLienard c₀ s hs (p (φ k)) (hk (φ k))).B
    (wellLienard c₀ s hs (p (φ k)) (hk (φ k))).C
  exact lt_of_le_of_ne hsp.1 fun h0 => hG_ne (φ k) (hsp.2.1.1 h0.symm)

lemma wellSeq_FParam_and_e_tendsto {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    (wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))) :
    let c_lim : ℝ := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
    Tendsto (fun n => lpToFParam (wellLienard c₀ s hs (p n) (hk n))) atTop
      (𝓝 (baseFParam b₀ c₀ s c_lim)) ∧
    Tendsto (fun n => (wr n).p_ν ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k)) atTop
      (𝓝 (Real.sqrt (wellPlim b₀ c₀ s c_lim))) := by
  dsimp only
  set c_lim : ℝ := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  have hcond : ∀ n, ((s = -1 ∧ c₀ = 0 ∧ (p n).c < 0) ↔ (s = -1 ∧ c₀ = 0 ∧ c_lim < 0)) := fun n => by
    constructor <;> rintro ⟨hs', hc', hlt⟩
    · refine ⟨hs', hc', ?_⟩; simp [c_lim, hs', hc']
    · have hpc : (p n).c < 0 := by
        by_contra hge
        exact havail n ⟨hs', Or.inr ⟨hc', not_lt.1 hge⟩⟩
      exact ⟨hs', hc', hpc⟩
  constructor
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨r, hr, hclose⟩ := lpToFParam_close (b₀ := b₀) (c₀ := c₀) (s := s) (c := c_lim) hc0_eq hs hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hp.eventually (Metric.ball_mem_nhds _ hr))
    exact ⟨N, fun n hn => hclose (p n) (hk n) (hN n hn) (hcond n)⟩
  · have hplim_eq : ∀ n, wellPlim b₀ c₀ s (p n).c = wellPlim b₀ c₀ s c_lim := fun n => by
      by_cases hds : s = -1 ∧ c₀ = 0
      · have h1 := (hcond n).mpr ⟨hds.1, hds.2, by simp [c_lim, hds]⟩
        rw [wellPlim, wellPlim, if_pos h1, if_pos ((hcond n).mp h1)]
      · have h1 : ¬ (s = -1 ∧ c₀ = 0 ∧ (p n).c < 0) := fun h => hds ⟨h.1, h.2.1⟩
        have h2 : ¬ (s = -1 ∧ c₀ = 0 ∧ c_lim < 0) := fun h => hds ⟨h.1, h.2.1⟩
        rw [wellPlim, wellPlim, if_neg h1, if_neg h2]
    have hpν_tend : Tendsto (fun n => (wr n).p_ν) atTop (𝓝 (wellPlim b₀ c₀ s c_lim)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨r, hr, hwr⟩ := available_well_root_structure hval hc0_eq hs hnot_pos hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hp.eventually (Metric.ball_mem_nhds _ hr))
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨hk', wr', hpν', _⟩ := hwr (p n) (hN n hn) (havail n)
      rw [Real.dist_eq, (wellRootData_p_unique (wr n) wr').2, ← hplim_eq n]
      exact hpν'
    have hk_tend : Tendsto (fun n => (1 : ℝ) / (wellLienard c₀ s hs (p n) (hk n)).k) atTop (𝓝 (1 / 2)) := by
      have hk0 : Tendsto (fun n => (p n).k) atTop (𝓝 2) :=
        (continuous_apply (0 : Fin 7)).continuousAt.tendsto.comp
          (NormalParams.toFinCLE.continuous.continuousAt.tendsto.comp hp)
      exact tendsto_const_nhds.div hk0 two_ne_zero
    have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
      rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩
      · exact hnot_pos ⟨rfl, hc⟩
      · simp [c_lim, hc0] at hc_nn; linarith
    have hP_pos : 0 < wellPlim b₀ c₀ s c_lim := (well_limit_props hval hs hnav_clim).1
    have hcont : ContinuousAt (fun q : ℝ × ℝ => q.1 ^ q.2) (wellPlim b₀ c₀ s c_lim, 1 / 2) :=
      ContinuousAt.rpow continuousAt_fst continuousAt_snd (Or.inl hP_pos.ne')
    rw [Real.sqrt_eq_rpow]
    exact hcont.tendsto.comp (hpν_tend.prodMk_nhds hk_tend)

lemma wellV0_strictAntiOn_Icc {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    StrictAntiOn (wellV0 b₀ c₀ s c) (Set.Icc 0 (wellPlim b₀ c₀ s c)) := by
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · have hV : wellV0 b₀ c₀ s c = fun q => -q ^ 2 + q ^ 3 / 3 := funext fun q => if_pos hdist
    have hP : wellPlim b₀ c₀ s c = 2 := if_pos hdist
    rw [hV, hP]
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun q hq => ?_
    rw [interior_Icc] at hq
    have hd : HasDerivAt (fun x : ℝ => -x ^ 2 + x ^ 3 / 3) (-2 * q + q ^ 2) q := by
      convert ((hasDerivAt_pow 2 q).neg).add ((hasDerivAt_pow 3 q).div_const 3) using 1; ring
    rw [hd.deriv]; nlinarith [hq.1, hq.2]
  · have hnot_pos : ¬ (s = -1 ∧ 0 < c₀) := fun h => havail ⟨h.1, Or.inl h.2⟩
    have hnot0 : ¬ (s = -1 ∧ c₀ = 0) := fun ⟨hs', hc0⟩ => by
      by_cases hcn : c < 0
      · exact hdist ⟨hs', hc0, hcn⟩
      · exact havail ⟨hs', Or.inr ⟨hc0, not_lt.1 hcn⟩⟩
    have hv_s := validBaseParams_mul_side hval hs hnot_pos hnot0
    have hV : wellV0 b₀ c₀ s c = fun q => -(q * baseF (s * b₀) c₀ q) :=
      funext fun q => by rw [wellV0, if_neg hdist]; ring
    have hP : wellPlim b₀ c₀ s c = baseCenterX (s * b₀) c₀ := if_neg hdist
    rw [hV, hP]
    exact (x_mul_baseF_strictMonoOn hv_s).neg

private lemma wellV0_continuous (b₀ c₀ s c : ℝ) : Continuous (wellV0 b₀ c₀ s c) := by
  by_cases h : s = -1 ∧ c₀ = 0 ∧ c < 0
  · have : wellV0 b₀ c₀ s c = fun q => -q ^ 2 + q ^ 3 / 3 := funext fun q => if_pos h
    rw [this]; fun_prop
  · have : wellV0 b₀ c₀ s c = fun q => -q * baseF (s * b₀) c₀ q := funext fun q => if_neg h
    rw [this]; unfold baseF; fun_prop

private lemma wellV0_eq_clim {b₀ c₀ s : ℝ} (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {c : ℝ} (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    wellV0 b₀ c₀ s c = wellV0 b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) := by
  set c_lim : ℝ := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  by_cases hds : s = -1 ∧ c₀ = 0
  · have hpc : c < 0 := by
      by_contra hge; exact havail ⟨hds.1, Or.inr ⟨hds.2, not_lt.1 hge⟩⟩
    have hcn : c_lim < 0 := by simp [c_lim, hds]
    ext q; simp [wellV0, hds, hpc, hcn]
  · have h1 : ¬ (s = -1 ∧ c₀ = 0 ∧ c < 0) := fun h => hds ⟨h.1, h.2.1⟩
    have h2 : ¬ (s = -1 ∧ c₀ = 0 ∧ c_lim < 0) := fun h => hds ⟨h.1, h.2.1⟩
    ext q; rw [wellV0, wellV0, if_neg h1, if_neg h2]

lemma singleOval_v_e_tendsto {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n))
    {m_lim : ℝ} (hm_tend : Tendsto (fun n => (so n).m) atTop (𝓝 m_lim)) :
    let c_lim : ℝ := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
    let h_lim : ℝ := wellV0 b₀ c₀ s c_lim (m_lim ^ 2)
    m_lim ∈ Set.Icc 0 (Real.sqrt (wellPlim b₀ c₀ s c_lim)) ∧
    h_lim ∈ Set.Icc (wellHctr b₀ c₀ s c_lim) 0 ∧
    (h_lim = 0 ↔ m_lim = 0) ∧
    (h_lim = wellHctr b₀ c₀ s c_lim ↔ m_lim = Real.sqrt (wellPlim b₀ c₀ s c_lim)) ∧
    Tendsto (fun n => (so n).v_pos (so n).e) atTop (𝓝 (Real.sqrt (h_lim - wellHctr b₀ c₀ s c_lim))) ∧
    Tendsto (fun n => (so n).v_neg (so n).e) atTop (𝓝 (Real.sqrt (h_lim - wellHctr b₀ c₀ s c_lim))) := by
  dsimp only
  set c_lim : ℝ := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  set h_lim : ℝ := wellV0 b₀ c₀ s c_lim (m_lim ^ 2)
  have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩
    · exact hnot_pos ⟨rfl, hc⟩
    · simp [c_lim, hc0] at hc_nn; linarith
  have hP_pos : 0 < wellPlim b₀ c₀ s c_lim := (well_limit_props hval hs hnav_clim).1
  have he_tend : Tendsto (fun n => (so n).e) atTop (𝓝 (Real.sqrt (wellPlim b₀ c₀ s c_lim))) :=
    (wellSeq_FParam_and_e_tendsto hval hc0_eq hs hnot_pos hp havail hk wr).2.congr
      fun n => (so n).he_eq.symm
  have hm_ge : 0 ≤ m_lim := ge_of_tendsto hm_tend (Eventually.of_forall fun n => (so n).hm_pos.le)
  have hm_le : m_lim ≤ Real.sqrt (wellPlim b₀ c₀ s c_lim) :=
    le_of_tendsto_of_tendsto hm_tend he_tend (Eventually.of_forall fun n => (so n).hm_lt_e.le)
  have hsq_mem : m_lim ^ 2 ∈ Set.Icc 0 (wellPlim b₀ c₀ s c_lim) :=
    ⟨sq_nonneg _, (sq_le_sq' (by linarith [Real.sqrt_nonneg (wellPlim b₀ c₀ s c_lim)]) hm_le).trans
      (by rw [Real.sq_sqrt hP_pos.le])⟩
  have hanti := wellV0_strictAntiOn_Icc hval hs hnav_clim
  have hV0 : wellV0 b₀ c₀ s c_lim 0 = 0 := by
    by_cases h : s = -1 ∧ c₀ = 0 ∧ c_lim < 0 <;> simp [wellV0, h]
  have hVP : wellV0 b₀ c₀ s c_lim (wellPlim b₀ c₀ s c_lim) = wellHctr b₀ c₀ s c_lim := rfl
  have hh_mem : h_lim ∈ Set.Icc (wellHctr b₀ c₀ s c_lim) 0 :=
    ⟨hVP ▸ hanti.antitoneOn hsq_mem ⟨hP_pos.le, le_rfl⟩ hsq_mem.2,
     hV0 ▸ hanti.antitoneOn ⟨le_rfl, hP_pos.le⟩ hsq_mem hsq_mem.1⟩
  have hh0_iff : h_lim = 0 ↔ m_lim = 0 := ⟨fun hh0 =>
    sq_eq_zero_iff.1 (hanti.injOn hsq_mem ⟨le_rfl, hP_pos.le⟩ (hh0.trans hV0.symm)),
    fun hm0 => by dsimp [h_lim]; rw [hm0, zero_pow two_ne_zero, hV0]⟩
  have hhctr_iff : h_lim = wellHctr b₀ c₀ s c_lim ↔ m_lim = Real.sqrt (wellPlim b₀ c₀ s c_lim) :=
    ⟨fun hhc => by
      have hsqP := hanti.injOn hsq_mem ⟨hP_pos.le, le_rfl⟩ (hhc.trans hVP.symm)
      rw [← Real.sqrt_sq hm_ge, hsqP],
     fun hmP => by dsimp [h_lim]; rw [hmP, Real.sq_sqrt hP_pos.le, hVP]⟩
  have hsq_tend : ∀ sign_is_pos : Bool,
      Tendsto (fun n => (if sign_is_pos then (so n).v_pos (so n).e else (so n).v_neg (so n).e) ^ 2)
        atTop (𝓝 (h_lim - wellHctr b₀ c₀ s c_lim)) := fun b => by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨r, hr, _, _, _, _, _, _, hlim⟩ := lem_limits hval hc0_eq hs hnot_pos (half_pos hε)
    have he_V : Tendsto (fun n => wellV0 b₀ c₀ s c_lim ((so n).e ^ 2)) atTop
        (𝓝 (wellHctr b₀ c₀ s c_lim)) := by
      have h1 := ((wellV0_continuous b₀ c₀ s c_lim).tendsto (Real.sqrt (wellPlim b₀ c₀ s c_lim) ^ 2)).comp
        (he_tend.pow 2)
      rwa [Real.sq_sqrt hP_pos.le, hVP] at h1
    have hdiff_t : Tendsto (fun n =>
        wellV0 b₀ c₀ s c_lim ((so n).m ^ 2) - wellV0 b₀ c₀ s c_lim ((so n).e ^ 2)) atTop
        (𝓝 (h_lim - wellHctr b₀ c₀ s c_lim)) :=
      (((wellV0_continuous b₀ c₀ s c_lim).tendsto (m_lim ^ 2)).comp (hm_tend.pow 2)).sub he_V
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((hp.eventually (Metric.ball_mem_nhds _ hr)).and
        (hdiff_t.eventually (Metric.ball_mem_nhds _ (half_pos hε))))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hk', wr', q_stop, _, _, _, hprop⟩ := hlim (p n) (hN n hn).1 (havail n)
    obtain ⟨so'⟩ := (wellLienard c₀ s hs (p n) hk').exists_single_oval_of_well wr' (hΓ n) (hside n)
    have hbr := singleOval_branches_eq (so n) so'
    have he_eq' : (so n).e = so'.e := by
      rw [(so n).he_eq, so'.he_eq, (wellRootData_p_unique (wr n) wr').2]
    have hze : so'.e ∈ Set.Icc so'.m so'.n := ⟨so'.hm_lt_e.le, so'.he_lt_n.le⟩
    have hze0 : so'.e ∈ Set.Icc (so n).m (so n).n := ⟨hbr.1 ▸ hze.1, hbr.2.1 ▸ hze.2⟩
    have hbd := (hprop (Γ n) (hΓ n) (hside n) so').2.2.1 so'.e hze
    have hdif_lt : |((if b then (so n).v_pos (so n).e else (so n).v_neg (so n).e) ^ 2) -
        (wellV0 b₀ c₀ s c_lim ((so n).m ^ 2) - wellV0 b₀ c₀ s c_lim ((so n).e ^ 2))| < ε / 2 := by
      rw [hbr.1, he_eq', ← wellV0_eq_clim hnot_pos (havail n)]
      cases b
      · rw [(hbr.2.2 so'.e hze0).2]; exact hbd.2
      · rw [(hbr.2.2 so'.e hze0).1]; exact hbd.1
    have h2 : |wellV0 b₀ c₀ s c_lim ((so n).m ^ 2) - wellV0 b₀ c₀ s c_lim ((so n).e ^ 2) -
        (h_lim - wellHctr b₀ c₀ s c_lim)| < ε / 2 := by
      rw [← Real.dist_eq]
      exact (hN n hn).2
    rw [Real.dist_eq]
    linarith [abs_sub_le ((if b then (so n).v_pos (so n).e else (so n).v_neg (so n).e) ^ 2)
      (wellV0 b₀ c₀ s c_lim ((so n).m ^ 2) - wellV0 b₀ c₀ s c_lim ((so n).e ^ 2))
      (h_lim - wellHctr b₀ c₀ s c_lim)]
  refine ⟨⟨hm_ge, hm_le⟩, hh_mem, hh0_iff, hhctr_iff, ?_, ?_⟩
  · exact (Real.continuous_sqrt.continuousAt.tendsto.comp (hsq_tend true)).congr fun n =>
      Real.sqrt_sq ((so n).hv_Ioo_pos (so n).e ⟨(so n).hm_lt_e, (so n).he_lt_n⟩).1.le
  · exact (Real.continuous_sqrt.continuousAt.tendsto.comp (hsq_tend false)).congr fun n =>
      Real.sqrt_sq ((so n).hv_Ioo_pos (so n).e ⟨(so n).hm_lt_e, (so n).he_lt_n⟩).2.le

private lemma boundary_eta_upper {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n))
    (hso_m0 : Tendsto (fun n => (so n).m) atTop (𝓝 0))
    {c_lim : ℝ} (hc_lim : c_lim = if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s)) :
    let lp := fun n => wellLienard c₀ s hs (p n) (hk n)
    ∃ C_J1 C_J2 : ℝ, 0 ≤ C_J1 ∧ 0 ≤ C_J2 ∧
      ∀ᶠ n in atTop, η_area (lp n) (wr n) (so n) ≤ C_J1 * (so n).m ^ (-1 / 4 : ℝ) + C_J2 := by
  subst hc_lim
  dsimp only
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  set z₀ := wellZ0 b₀ c₀ s
  set lp := fun n => wellLienard c₀ s hs (p n) (hk n)
  have hz₀_pos : 0 < z₀ := wellZ0_pos hval hs hnot_pos
  have hz₀_le1 : z₀ ≤ 1 := (wellZ0_le_quarter b₀ c₀ s).trans (by norm_num)
  obtain ⟨r, hr, b₁, hb₁, m_hi, hm_hi_pos, hm_hi_lt, c_F, C_F, hcF, hCF, hdom_all⟩ :=
    exists_outerDomMem_nhds hval hc0_eq hs hnot_pos (rfl : c_lim = _) op
  have hB0 := eventually_B_tendsto_zero hval hc0_eq hs hnot_pos hp havail hk wr hΓ hside
  have hB_ev : ∀ᶠ n in atTop, |(lp n).B| < b₁ := by
    filter_upwards [hB0.eventually (Metric.ball_mem_nhds 0 hb₁)] with n hn
    simpa [Metric.mem_ball, Real.dist_eq] using hn
  have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩
    · exact hnot_pos ⟨rfl, hc⟩
    · simp [c_lim, hc0] at hc_nn; linarith
  have h_e_gt : ∀ᶠ n in atTop, z₀ < (wr n).p_ν ^ (1 / (lp n).k) := by
    have he := (wellSeq_FParam_and_e_tendsto hval hc0_eq hs hnot_pos hp havail hk wr).2
    have hlt := (wellZ0_lt_sqrt_wellPlim hval hs hnot_pos).trans
      (half_lt_self (Real.sqrt_pos.2 (well_limit_props hval hs hnav_clim).1))
    exact he.eventually (Ioi_mem_nhds hlt)
  obtain ⟨r_lim, hr_lim, C_S, _, _, hCS_pos, _, _, hlim_all⟩ :=
    lem_limits hval hc0_eq hs hnot_pos zero_lt_one
  obtain ⟨hnZ_t, hJ0_t, _, _, _, _⟩ :=
    boundary_area_limits hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hso_m0
  have hJ0_pos : 0 < wellJ_bnd b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) 0 :=
    (wellJ_bnd_tendsto hval hs hnav_clim).1
  have hc_t : Tendsto (fun n => (p n).c) atTop (𝓝 c₀) :=
    (continuous_apply (3 : Fin 7)).continuousAt.tendsto.comp
      (NormalParams.toFinCLE.continuous.continuousAt.tendsto.comp hp)
  have hσ_bd : ∀ᶠ n in atTop, (lp n).σ ≤ |c₀| + 2 := by
    filter_upwards [hc_t.eventually (Metric.ball_mem_nhds c₀ one_pos)] with n hn
    have hpc := abs_lt.1 (by simpa [Metric.mem_ball, Real.dist_eq] using hn)
    have hcn : |(p n).c| ≤ |c₀| + 1 := abs_le.2 ⟨by linarith [neg_le_abs c₀], by linarith [le_abs_self c₀]⟩
    dsimp [lp, wellLienard, LienardParams.σ, wellDelta]
    split_ifs with h
    · rw [Real.sq_sqrt (neg_pos.2 h.2.2).le]; linarith [neg_le_abs (p n).c]
    · linarith [abs_nonneg c₀]
  have hJ0_ev : ∀ᶠ n in atTop,
      wellJ_bnd b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) 0 / 2 < J_area (lp n) (wr n) (so n) 0 :=
    hJ0_t.eventually (Ioi_mem_nhds (half_lt_self hJ0_pos))
  let M_v := C_S * (Real.sqrt (wellZlim b₀ c₀ s c_lim) + 1) * Real.sqrt ((|c₀| + 2) +
    (Real.sqrt (wellZlim b₀ c₀ s c_lim) + 1) ^ (9 / 4 : ℝ) + 1)
  have hM_nn : 0 ≤ M_v := by positivity
  let C_J1 : ℝ := (8 * Real.sqrt (3 * C_F) * Real.sqrt (|c₀| + 3)) / (wellJ_bnd b₀ c₀ s c_lim 0 / 2)
  let C_J2 : ℝ := ((Real.sqrt (wellZlim b₀ c₀ s c_lim) + 1) * z₀ ^ (-9 / 4 : ℝ) * (2 * M_v)) /
    (wellJ_bnd b₀ c₀ s c_lim 0 / 2)
  refine ⟨C_J1, C_J2, by positivity, by positivity, ?_⟩
  have hk_t : Tendsto (fun n => (p n).k) atTop (𝓝 2) :=
    (continuous_apply (0 : Fin 7)).continuousAt.tendsto.comp
      (NormalParams.toFinCLE.continuous.continuousAt.tendsto.comp hp)
  have hn_ev : ∀ᶠ n in atTop, (so n).n ≤ Real.sqrt (wellZlim b₀ c₀ s c_lim) + 1 :=
    (hnZ_t.eventually (Iio_mem_nhds (by linarith))).mono fun _ h => h.le
  filter_upwards [hp.eventually (Metric.ball_mem_nhds _ hr), hp.eventually (Metric.ball_mem_nhds _ hr_lim),
    hB_ev, hso_m0.eventually (Iio_mem_nhds hm_hi_pos), h_e_gt, hσ_bd, hJ0_ev, hn_ev,
    hk_t.eventually (Ioo_mem_nhds (by norm_num : (7 / 4 : ℝ) < 2) (by norm_num : (2 : ℝ) < 9 / 4))] with
    n hnp hnp_l hnB hmh he_gt hσn hJ0n hnn hk_bd
  obtain ⟨ib, _, hCF_eq, _, _, _⟩ := hdom_all (p n) hnp (havail n) (hk n) (wr n) hnB
  obtain ⟨hk', wr', q_stop, _, _, _, hprop⟩ := hlim_all (p n) hnp_l (havail n)
  obtain ⟨so'⟩ := (wellLienard c₀ s hs (p n) hk').exists_single_oval_of_well wr' (hΓ n) (hside n)
  have hbr := singleOval_branches_eq (so n) so'
  have hmv : ∀ z ∈ Set.Icc z₀ (so n).n, (so n).v_pos z ≤ M_v ∧ (so n).v_neg z ≤ M_v := fun z hz => by
    have hz_mem : z ∈ Set.Icc so'.m so'.n := ⟨hbr.1 ▸ (hmh.trans hm_hi_lt).le.trans hz.1, hbr.2.1 ▸ hz.2⟩
    have hbd := (hprop (Γ n) (hΓ n) (hside n) so').2.1 z hz_mem
    have hv_eq := hbr.2.2 z ⟨(hmh.trans hm_hi_lt).le.trans hz.1, hz.2⟩
    have hz_nn : 0 ≤ z := hz₀_pos.le.trans hz.1
    have hz_hi : z ≤ Real.sqrt (wellZlim b₀ c₀ s c_lim) + 1 := hz.2.trans hnn
    have hz_pow : z ^ (p n).k ≤ (Real.sqrt (wellZlim b₀ c₀ s c_lim) + 1) ^ (9 / 4 : ℝ) + 1 := by
      rcases le_or_gt z 1 with hz1 | hz1
      · linarith [Real.rpow_le_one hz_nn hz1 (hk n).le,
          Real.rpow_nonneg (by positivity : 0 ≤ Real.sqrt (wellZlim b₀ c₀ s c_lim) + 1) (9 / 4 : ℝ)]
      · have h1 : z ^ (p n).k ≤ z ^ (9 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1.le hk_bd.2.le
        have h2 : z ^ (9 / 4 : ℝ) ≤ (Real.sqrt (wellZlim b₀ c₀ s c_lim) + 1) ^ (9 / 4 : ℝ) :=
          Real.rpow_le_rpow hz_nn hz_hi (by norm_num)
        linarith
    have hω_bd : Real.sqrt ((lp n).σ + z ^ (lp n).k) ≤ Real.sqrt ((|c₀| + 2) +
        (Real.sqrt (wellZlim b₀ c₀ s c_lim) + 1) ^ (9 / 4 : ℝ) + 1) := by
      dsimp [lp] at hσn ⊢
      have hk_eq : (wellLienard c₀ s hs (p n) (hk n)).k = (p n).k := rfl
      rw [hk_eq]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [hv_eq.1, hv_eq.2]
    exact ⟨hbd.1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hz_hi hCS_pos.le) hω_bd
        (Real.sqrt_nonneg _) (mul_nonneg hCS_pos.le (by positivity))),
      hbd.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hz_hi hCS_pos.le) hω_bd
        (Real.sqrt_nonneg _) (mul_nonneg hCS_pos.le (by positivity)))⟩
  have hz_n : z₀ < (so n).n := (he_gt.trans_eq (so n).he_eq.symm).trans (so n).he_lt_n
  have hJn := J_area_neg1_bound (so n) ib hz₀_le1 (so n).hm_gt_a (hmh.trans hm_hi_lt) hz_n hM_nn hmv
  have hω_le : omega (lp n) z₀ ≤ Real.sqrt (|c₀| + 3) := by
    dsimp [omega, lp] at hσn ⊢
    have hk_eq : (wellLienard c₀ s hs (p n) (hk n)).k = (p n).k := rfl
    rw [hk_eq]
    exact Real.sqrt_le_sqrt (by linarith [hσn, Real.rpow_le_one hz₀_pos.le hz₀_le1 (hk n).le])
  have hsub_le : (so n).n - z₀ ≤ Real.sqrt (wellZlim b₀ c₀ s c_lim) + 1 := by linarith [hz₀_pos]
  have hJn_bd : J_area (lp n) (wr n) (so n) (-1) ≤
      8 * Real.sqrt (3 * C_F) * Real.sqrt (|c₀| + 3) * (so n).m ^ (-1 / 4 : ℝ) +
      (Real.sqrt (wellZlim b₀ c₀ s c_lim) + 1) * z₀ ^ (-9 / 4 : ℝ) * (2 * M_v) := by
    rw [hCF_eq] at hJn
    refine hJn.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hω_le (by positivity)) (Real.rpow_nonneg (so n).hm_pos.le _)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsub_le (Real.rpow_nonneg hz₀_pos.le _)) (by positivity)
  rw [η_area]
  calc J_area (lp n) (wr n) (so n) (-1) / J_area (lp n) (wr n) (so n) 0
      ≤ J_area (lp n) (wr n) (so n) (-1) /
          (wellJ_bnd b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) 0 / 2) :=
        div_le_div_of_nonneg_left (J_area_pos _ _ _ (-1)).le (half_pos hJ0_pos) hJ0n.le
    _ ≤ (8 * Real.sqrt (3 * C_F) * Real.sqrt (|c₀| + 3) * (so n).m ^ (-1 / 4 : ℝ) +
          (Real.sqrt (wellZlim b₀ c₀ s c_lim) + 1) * z₀ ^ (-9 / 4 : ℝ) * (2 * M_v)) /
          (wellJ_bnd b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) 0 / 2) :=
        div_le_div_of_nonneg_right hJn_bd (half_pos hJ0_pos).le
    _ = C_J1 * (so n).m ^ (-1 / 4 : ℝ) + C_J2 := by dsimp [C_J1, C_J2]; ring

lemma boundary_eta_and_T_asymptotics {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n))
    (hso_m0 : Tendsto (fun n => (so n).m) atTop (𝓝 0))
    {c_lim : ℝ} (hc_lim : c_lim = if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s)) :
    let z₀ := wellZ0 b₀ c₀ s
    let lp := fun n => wellLienard c₀ s hs (p n) (hk n)
    (∀ᶠ n in atTop, 0 < T_int (lp n) z₀ (so n).m 0 ∧ 0 < T_int (lp n) z₀ (so n).m (-1) ∧
      0 ≤ T_int (lp n) z₀ (so n).m 1 ∧ T_int (lp n) z₀ (so n).m 1 ≤ T_int (lp n) z₀ (so n).m 0) ∧
    Tendsto (fun n => T_int (lp n) z₀ (so n).m 0 / T_int (lp n) z₀ (so n).m (-1)) atTop (𝓝 0) ∧
    Tendsto (fun n => (1 : ℝ) / T_int (lp n) z₀ (so n).m (-1)) atTop (𝓝 0) ∧
    Tendsto (fun n => η_area (lp n) (wr n) (so n) *
      (T_int (lp n) z₀ (so n).m 0 / T_int (lp n) z₀ (so n).m (-1))) atTop (𝓝 0) ∧
    Tendsto (fun n => (1 + η_area (lp n) (wr n) (so n)) / T_int (lp n) z₀ (so n).m (-1)) atTop (𝓝 0) := by
  subst hc_lim
  dsimp only
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  set z₀ := wellZ0 b₀ c₀ s
  set lp := fun n => wellLienard c₀ s hs (p n) (hk n)
  have hz₀_pos : 0 < z₀ := wellZ0_pos hval hs hnot_pos
  have hz₀_le1 : z₀ ≤ 1 := (wellZ0_le_quarter b₀ c₀ s).trans (by norm_num)
  obtain ⟨r, hr, b₁, hb₁, m_hi, hm_hi_pos, hm_hi_lt, c_F, C_F, hcF, hCF, hdom_all⟩ :=
    exists_outerDomMem_nhds hval hc0_eq hs hnot_pos (rfl : c_lim = _) op
  have hB0 := eventually_B_tendsto_zero hval hc0_eq hs hnot_pos hp havail hk wr hΓ hside
  have hB_ev : ∀ᶠ n in atTop, |(lp n).B| < b₁ := by
    filter_upwards [hB0.eventually (Metric.ball_mem_nhds 0 hb₁)] with n hn
    simpa [Metric.mem_ball, Real.dist_eq] using hn
  have h3m_ev : ∀ᶠ n in atTop, 3 * (so n).m ≤ z₀ :=
    (hso_m0.eventually (Iio_mem_nhds (show (0 : ℝ) < z₀ / 3 by linarith))).mono fun _ h => by linarith
  have hc_t : Tendsto (fun n => (p n).c) atTop (𝓝 c₀) :=
    (continuous_apply (3 : Fin 7)).continuousAt.tendsto.comp
      (NormalParams.toFinCLE.continuous.continuousAt.tendsto.comp hp)
  have hσ_bd : ∀ᶠ n in atTop, (lp n).σ ≤ |c₀| + 2 := by
    filter_upwards [hc_t.eventually (Metric.ball_mem_nhds c₀ one_pos)] with n hn
    have hpc := abs_lt.1 (by simpa [Metric.mem_ball, Real.dist_eq] using hn)
    have hcn : |(p n).c| ≤ |c₀| + 1 := abs_le.2 ⟨by linarith [neg_le_abs c₀], by linarith [le_abs_self c₀]⟩
    dsimp [lp, wellLienard, LienardParams.σ, wellDelta]
    split_ifs with h
    · rw [Real.sq_sqrt (neg_pos.2 h.2.2).le]; linarith [neg_le_abs (p n).c]
    · linarith [abs_nonneg c₀]
  have hT_prop : ∀ᶠ n in atTop,
      (0 < T_int (lp n) z₀ (so n).m 0 ∧ 0 < T_int (lp n) z₀ (so n).m (-1) ∧
       0 ≤ T_int (lp n) z₀ (so n).m 1 ∧ T_int (lp n) z₀ (so n).m 1 ≤ T_int (lp n) z₀ (so n).m 0) := by
    filter_upwards [hp.eventually (Metric.ball_mem_nhds _ hr), hB_ev,
      hso_m0.eventually (Iio_mem_nhds hm_hi_pos), h3m_ev] with n hnp hnB hmh _
    obtain ⟨ib, _, _, _, _, _⟩ := hdom_all (p n) hnp (havail n) (hk n) (wr n) hnB
    have hmz₀ : (so n).m < z₀ := hmh.trans hm_hi_lt
    have hnonneg : ∀ z ∈ Set.Icc (so n).m z₀, 0 ≤ 1 / vPos (lp n) z (so n).m + 1 / vNeg (lp n) z (so n).m :=
      fun z hz => by
        rcases eq_or_lt_of_le hz.1 with rfl | hlt
        · exact add_nonneg (one_div_nonneg.2 (by rw [vPos, vBranch_self_eq_zero]))
            (one_div_nonneg.2 (by rw [vNeg, vBranch_self_eq_zero]))
        · exact add_nonneg (one_div_nonneg.2 (vBranch_pos ib (Or.inl rfl) (so n).hm_gt_a hlt hz.2).le)
            (one_div_nonneg.2 (vBranch_pos ib (Or.inr rfl) (so n).hm_gt_a hlt hz.2).le)
    refine ⟨T_int_pos ib (so n).hm_gt_a hmz₀ 0, T_int_pos ib (so n).hm_gt_a hmz₀ (-1),
      intervalIntegral.integral_nonneg hmz₀.le fun z hz =>
        mul_nonneg (Real.rpow_nonneg ((so n).hm_pos.le.trans hz.1) _) (hnonneg z hz),
      intervalIntegral.integral_mono_on hmz₀.le (T_int_integrable ib (so n).hm_gt_a hmz₀ 1)
        (T_int_integrable ib (so n).hm_gt_a hmz₀ 0) fun z hz => ?_⟩
    have hzk : z ^ ((lp n).k * (1 : ℤ)) ≤ z ^ ((lp n).k * (0 : ℤ)) := by
      rw [Int.cast_one, mul_one, Int.cast_zero, mul_zero, Real.rpow_zero]
      exact Real.rpow_le_one ((so n).hm_pos.le.trans hz.1) (hz.2.trans hz₀_le1) (hk n).le
    exact mul_le_mul_of_nonneg_right hzk (hnonneg z hz)
  let C_rat := 2 ^ (9 / 4 : ℝ) +
    4 * 486 * Real.sqrt (3 * C_F) / Real.sqrt (c_F / 512) * (2 * Real.sqrt (z₀ / 2))
  let C_inv := 486 * Real.sqrt (3 * C_F) * Real.sqrt (|c₀| + 3) / 2
  have hratio_ev : ∀ᶠ n in atTop,
      T_int (lp n) z₀ (so n).m 0 / T_int (lp n) z₀ (so n).m (-1) ≤ C_rat * (so n).m ^ (5 / 4 : ℝ) ∧
      1 / T_int (lp n) z₀ (so n).m (-1) ≤ C_inv * (so n).m ^ (7 / 4 : ℝ) := by
    filter_upwards [hp.eventually (Metric.ball_mem_nhds _ hr), hB_ev,
      hso_m0.eventually (Iio_mem_nhds hm_hi_pos), h3m_ev, hσ_bd] with n hnp hnB hmh h3m hσn
    obtain ⟨ib, hcF_eq, hCF_eq, _, _, _⟩ := hdom_all (p n) hnp (havail n) (hk n) (wr n) hnB
    have hrb := T_int_ratio_bound ib hz₀_le1 (so n).hm_gt_a h3m
    have hω_le : omega (lp n) z₀ ≤ Real.sqrt (|c₀| + 3) := by
      dsimp [omega, lp] at hσn ⊢
      have hk_eq : (wellLienard c₀ s hs (p n) (hk n)).k = (p n).k := rfl
      rw [hk_eq]
      exact Real.sqrt_le_sqrt (by linarith [hσn, Real.rpow_le_one hz₀_pos.le hz₀_le1 (hk n).le])
    rw [hcF_eq, hCF_eq] at hrb
    refine ⟨hrb.1, hrb.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hω_le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) two_pos.le)
      (Real.rpow_nonneg (so n).hm_pos.le _)
  obtain ⟨C_J1, C_J2, hCJ1_nn, hCJ2_nn, heta_ev⟩ :=
    boundary_eta_upper hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hso_m0 rfl op
  have hm_pow_t : ∀ {q : ℝ}, 0 < q → Tendsto (fun n => (so n).m ^ q) atTop (𝓝 0) := fun {q} hq => by
    have hc : ContinuousAt (fun x : ℝ => x ^ q) 0 := (Real.continuous_rpow_const hq.le).continuousAt
    have h0 : ((0 : ℝ) ^ q) = 0 := Real.zero_rpow hq.ne'
    simpa [Function.comp_def, h0] using hc.tendsto.comp hso_m0
  refine ⟨hT_prop,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hm_pow_t (by norm_num : (0 : ℝ) < 5 / 4)).const_mul C_rat)
      (hT_prop.mono fun n hn => div_nonneg hn.1.le hn.2.1.le) (hratio_ev.mono fun n hn => hn.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hm_pow_t (by norm_num : (0 : ℝ) < 7 / 4)).const_mul C_inv)
      (hT_prop.mono fun n hn => one_div_nonneg.2 hn.2.1.le) (hratio_ev.mono fun n hn => hn.2),
    ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((hso_m0.const_mul (C_rat * C_J1)).add
        ((hm_pow_t (by norm_num : (0 : ℝ) < 5 / 4)).const_mul (C_rat * C_J2))))
      (hT_prop.mono fun n hn => mul_nonneg (div_nonneg (J_area_pos _ _ _ (-1)).le
        (J_area_pos _ _ _ 0).le) (div_nonneg hn.1.le hn.2.1.le)) ?_
    filter_upwards [hT_prop, hratio_ev, heta_ev] with n hn hrat heta
    have hmul := mul_le_mul heta hrat.1 (div_nonneg hn.1.le hn.2.1.le)
      (add_nonneg (mul_nonneg hCJ1_nn (Real.rpow_nonneg (so n).hm_pos.le (-1 / 4))) hCJ2_nn)
    have hid : (so n).m ^ (-1 / 4 : ℝ) * (so n).m ^ (5 / 4 : ℝ) = (so n).m := by
      rw [← Real.rpow_add (so n).hm_pos]; norm_num
    refine hmul.trans_eq ?_
    calc (C_J1 * (so n).m ^ (-1 / 4 : ℝ) + C_J2) * (C_rat * (so n).m ^ (5 / 4 : ℝ))
        = C_rat * C_J1 * ((so n).m ^ (-1 / 4 : ℝ) * (so n).m ^ (5 / 4 : ℝ)) +
            C_rat * C_J2 * (so n).m ^ (5 / 4 : ℝ) := by ring
      _ = C_rat * C_J1 * (so n).m + C_rat * C_J2 * (so n).m ^ (5 / 4 : ℝ) := by rw [hid]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (((hm_pow_t (by norm_num : (0 : ℝ) < 3 / 2)).const_mul (C_inv * C_J1)).add
        ((hm_pow_t (by norm_num : (0 : ℝ) < 7 / 4)).const_mul (C_inv * (1 + C_J2)))))
      (hT_prop.mono fun n hn => div_nonneg (add_nonneg zero_le_one
        (div_nonneg (J_area_pos _ _ _ (-1)).le (J_area_pos _ _ _ 0).le)) hn.2.1.le) ?_
    filter_upwards [hT_prop, hratio_ev, heta_ev] with n hn hrat heta
    rw [div_eq_mul_one_div]
    have hmul := mul_le_mul (add_le_add le_rfl heta) hrat.2 (one_div_nonneg.2 hn.2.1.le)
      (add_nonneg zero_le_one (add_nonneg (mul_nonneg hCJ1_nn (Real.rpow_nonneg (so n).hm_pos.le (-1 / 4))) hCJ2_nn))
    have hid : (so n).m ^ (-1 / 4 : ℝ) * (so n).m ^ (7 / 4 : ℝ) = (so n).m ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add (so n).hm_pos]; norm_num
    refine hmul.trans_eq ?_
    calc (1 + (C_J1 * (so n).m ^ (-1 / 4 : ℝ) + C_J2)) * (C_inv * (so n).m ^ (7 / 4 : ℝ))
        = C_inv * C_J1 * ((so n).m ^ (-1 / 4 : ℝ) * (so n).m ^ (7 / 4 : ℝ)) +
            C_inv * (1 + C_J2) * (so n).m ^ (7 / 4 : ℝ) := by ring
      _ = C_inv * C_J1 * (so n).m ^ (3 / 2 : ℝ) + C_inv * (1 + C_J2) * (so n).m ^ (7 / 4 : ℝ) := by rw [hid]

end PlaneHelpers

section SingleWellBounds

/-! ## 2. Single-Well Multiplicity Bounds and `B * C ≤ 0` Stability -/

private lemma freq_subseq_plane {P : ℕ → Prop} (hfreq : ∃ᶠ n in atTop, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  have hf : ∀ N : ℕ, ∃ n ≥ N, P n := Filter.frequently_atTop.1 hfreq
  let φ : ℕ → ℕ := Nat.rec (hf 0).choose (fun _ k => (hf (k + 1)).choose)
  refine ⟨φ, strictMono_nat_of_lt_succ fun k => Nat.lt_of_succ_le (hf (φ k + 1)).choose_spec.1,
    fun k => by cases k with | zero => exact (hf 0).choose_spec.2 | succ k => exact (hf (φ k + 1)).choose_spec.2⟩

private lemma below_group_mult {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    (wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n)))
    {μ : ℕ → ℝ} (hμ_tend : Tendsto μ atTop (𝓝 0)) (hμ_ne : ∀ n, μ n ≠ 0)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w₀))
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2)
    {k : ℕ} (S_bel : Finset (Fin k))
    (Γ : Fin k → ℕ → Set (ℝ × ℝ))
    (hΓ_orb : ∀ i n, IsPeriodicOrbit (normalField (p n)) (Γ i n) ∧ ∀ q ∈ Γ i n, 0 < s * q.1)
    (hΓ_inj : ∀ n i j, i ≠ j → Γ i n ≠ Γ j n)
    (so : ∀ i n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ i n))
    (wt : Fin k → ℕ) (hwt_pos : ∀ i, 1 ≤ wt i) (hwt_le3 : ∀ i, wt i ≤ 3)
    (hwt_mult : ∀ i n, (wt i : ℕ∞) ≤ limitCycleMultiplicity (normalField (p n)) (Γ i n))
    {m_lim : Fin k → ℝ} (hm_tend : ∀ i, Tendsto (fun n => (so i n).m) atTop (𝓝 (m_lim i)))
    (h_bel_lt : ∀ i ∈ S_bel, wellV0 b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) ((m_lim i) ^ 2) < 0)
    {hreq : ℕ} (hk_le3 : hreq ≤ 3) (hsum_bel : hreq ≤ ∑ i ∈ S_bel, wt i) :
    let c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
    ∃ (H : Finset ℝ) (wH : ℝ → ℕ),
      (∀ h ∈ H, h ∈ Set.Ico (wellHctr b₀ c₀ s c_lim) 0) ∧
      (∀ h ∈ H, 1 ≤ wH h ∧ ∀ j < wH h, iteratedDeriv j (mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2) h = 0) ∧
      hreq ≤ ∑ h ∈ H, min 3 (wH h) ∧
      H = S_bel.image fun i => wellV0 b₀ c₀ s c_lim (m_lim i ^ 2) := by
  dsimp only
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩; exact hnot_pos ⟨rfl, hc⟩; simp [c_lim, hc0] at hc_nn; linarith
  have h_all : ∀ i,
      wellV0 b₀ c₀ s c_lim (m_lim i ^ 2) ∈ Set.Icc (wellHctr b₀ c₀ s c_lim) 0 ∧
      Tendsto (fun n => (so i n).v_pos (so i n).e) atTop
        (𝓝 (Real.sqrt (wellV0 b₀ c₀ s c_lim (m_lim i ^ 2) - wellHctr b₀ c₀ s c_lim))) ∧
      Tendsto (fun n => (so i n).v_neg (so i n).e) atTop
        (𝓝 (Real.sqrt (wellV0 b₀ c₀ s c_lim (m_lim i ^ 2) - wellHctr b₀ c₀ s c_lim))) := fun i =>
    let res := singleOval_v_e_tendsto hval hc0_eq hs hnot_pos hp havail hk
      (fun n => (hΓ_orb i n).1) (fun n => (hΓ_orb i n).2) (fun n => so i n) (hm_tend i)
    ⟨res.2.1, res.2.2.2.2.1, res.2.2.2.2.2⟩
  let h_lim : Fin k → ℝ := fun i => wellV0 b₀ c₀ s c_lim (m_lim i ^ 2)
  let H : Finset ℝ := S_bel.image h_lim
  let I_h : ℝ → Finset (Fin k) := fun h₀ => S_bel.filter fun i => h_lim i = h₀
  let wH : ℝ → ℕ := fun h₀ => min 3 (∑ i ∈ I_h h₀, wt i)
  refine ⟨H, wH, fun h₀ hh₀ => ?_, fun h₀ hh₀ => ?_, ?_, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hh₀
    exact ⟨(h_all i).1.1, h_bel_lt i hi⟩
  · obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.mem_image.1 hh₀
    have hI_ne : (I_h h₀).Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨hi₀, hi₀_eq⟩⟩
    have hwH_pos : 1 ≤ wH h₀ := le_min (by norm_num)
      ((hwt_pos i₀).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨hi₀, hi₀_eq⟩)))
    refine ⟨hwH_pos, fun j hj => ?_⟩
    let S_h : ℕ → Finset (Set (ℝ × ℝ)) := fun n => (I_h h₀).image fun i => Γ i n
    let so_h : ∀ n, ∀ G ∈ S_h n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) G :=
      fun n G hG => ((wellLienard c₀ s hs (p n) (hk n)).exists_single_oval_of_well (wr n)
        ((Finset.mem_image.1 hG).choose_spec.2 ▸ (hΓ_orb _ n).1)
        ((Finset.mem_image.1 hG).choose_spec.2 ▸ (hΓ_orb _ n).2)).some
    have hfp_e := wellSeq_FParam_and_e_tendsto hval hc0_eq hs hnot_pos hp havail hk wr
    have hh_ico : h₀ ∈ Set.Ico (wellHctr b₀ c₀ s c_lim) 0 :=
      ⟨hi₀_eq ▸ (h_all i₀).1.1, hi₀_eq ▸ h_bel_lt i₀ hi₀⟩
    have hj_ev : ∀ᶠ n in atTop, wH h₀ ≤ ∑ G ∈ S_h n,
        (min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) G)).toNat :=
      Eventually.of_forall fun n => by
        rw [Finset.sum_image fun a _ b _ hab => by_contra fun hne => hΓ_inj n a b hne hab]
        exact (min_le_right _ _).trans (Finset.sum_le_sum fun i _ =>
          enat_min_toNat_ge (hwt_le3 i) (hwt_mult i n))
    have hmult_h : ∀ n, ∀ G ∈ S_h n, 1 ≤ limitCycleMultiplicity (normalField (p n)) G := fun n G hG => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hG; exact one_le_limitCycleMultiplicity (hΓ_orb i n).1
    have h_so_pos : ∀ ε > 0, ∀ᶠ n in atTop, ∀ G (hG : G ∈ S_h n),
        |(so_h n G hG).v_pos (so_h n G hG).e - Real.sqrt (h₀ - wellHctr b₀ c₀ s c_lim)| < ε := fun ε hε => by
      have hev : ∀ᶠ n in atTop, ∀ i ∈ I_h h₀,
          |(so i n).v_pos (so i n).e - Real.sqrt (h₀ - wellHctr b₀ c₀ s c_lim)| < ε :=
        (Filter.eventually_all.2 fun i => ((h_all i).2.1.eventually
          (Metric.ball_mem_nhds _ hε))).mono fun n hn i hi => by
          have hi_eq : h_lim i = h₀ := (Finset.mem_filter.1 hi).2
          simpa [Metric.mem_ball, Real.dist_eq, h_lim, hi_eq] using hn i
      refine hev.mono fun n hn G hG => ?_
      obtain ⟨i, hi, hGi⟩ := Finset.mem_image.1 hG; subst hGi
      have hbr := singleOval_branches_eq (so_h n (Γ i n) hG) (so i n)
      have he_eq : (so_h n (Γ i n) hG).e = (so i n).e := by
        rw [(so_h n (Γ i n) hG).he_eq, (so i n).he_eq]
      rw [he_eq, (hbr.2.2 (so i n).e ⟨hbr.1 ▸ (so i n).hm_lt_e.le, hbr.2.1 ▸ (so i n).he_lt_n.le⟩).1]; exact hn i hi
    rcases eq_or_lt_of_le hh_ico.1 with h_eq | h_lt
    · have h_so_neg : ∀ ε > 0, ∀ᶠ n in atTop, ∀ G (hG : G ∈ S_h n),
          |(so_h n G hG).v_neg (so_h n G hG).e| < ε := fun ε hε => by
        have hev : ∀ᶠ n in atTop, ∀ i ∈ I_h h₀, |(so i n).v_neg (so i n).e| < ε :=
          (Filter.eventually_all.2 fun i => ((h_all i).2.2.eventually
            (Metric.ball_mem_nhds _ hε))).mono fun n hn i hi => by
            have hi_eq : h_lim i = h₀ := (Finset.mem_filter.1 hi).2
            simpa [Metric.mem_ball, Real.dist_eq, h_lim, hi_eq, ← h_eq] using hn i
        refine hev.mono fun n hn G hG => ?_
        obtain ⟨i, hi, hGi⟩ := Finset.mem_image.1 hG; subst hGi
        have hbr := singleOval_branches_eq (so_h n (Γ i n) hG) (so i n)
        have he_eq : (so_h n (Γ i n) hG).e = (so i n).e := by
          rw [(so_h n (Γ i n) hG).he_eq, (so i n).he_eq]
        rw [he_eq, (hbr.2.2 (so i n).e ⟨hbr.1 ▸ (so i n).hm_lt_e.le, hbr.2.1 ▸ (so i n).he_lt_n.le⟩).2]; exact hn i hi
      have h_so_pos0 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ G (hG : G ∈ S_h n),
          |(so_h n G hG).v_pos (so_h n G hG).e| < ε := fun ε hε =>
        (h_so_pos ε hε).mono fun n hn G hG => by simpa [← h_eq] using hn G hG
      rw [← h_eq]
      exact lem_mult_center hval hs hnav_clim w₀ (fun n => wellLienard c₀ s hs (p n) (hk n)) wr w μ S_h so_h
        hfp_e.1 hw hμ_tend hμ_ne hA hB hC hfp_e.2 h_so_pos0 h_so_neg hmult_h hj_ev j
        (by rw [min_eq_right (show wH h₀ ≤ 3 by dsimp [wH]; exact min_le_left 3 _)]; exact hj)
    · have hu0_pos : 0 < Real.sqrt (h₀ - wellHctr b₀ c₀ s c_lim) := Real.sqrt_pos.2 (sub_pos.2 h_lt)
      have hu0_lt : Real.sqrt (h₀ - wellHctr b₀ c₀ s c_lim) ^ 2 < -wellHctr b₀ c₀ s c_lim := by
        rw [Real.sq_sqrt (sub_nonneg.2 hh_ico.1)]; linarith [hh_ico.2]
      have hctr_eq : wellHctr b₀ c₀ s c_lim + Real.sqrt (h₀ - wellHctr b₀ c₀ s c_lim) ^ 2 = h₀ := by
        rw [Real.sq_sqrt (sub_nonneg.2 hh_ico.1)]; ring
      simpa [hctr_eq] using lem_mult_regular hval hs hnav_clim w₀ hu0_pos hu0_lt
        (fun n => wellLienard c₀ s hs (p n) (hk n)) wr w μ S_h so_h
        hfp_e.1 hw hμ_tend hμ_ne hA hB hC hfp_e.2 h_so_pos hmult_h hj_ev j
        (by rw [min_eq_right (show wH h₀ ≤ 3 by dsimp [wH]; exact min_le_left 3 _)]; exact hj)
  · by_cases hbig : ∃ h₀ ∈ H, hreq ≤ ∑ i ∈ I_h h₀, wt i
    · obtain ⟨h₀, hh₀, hh₀_ge⟩ := hbig
      calc hreq ≤ wH h₀ := le_min hk_le3 hh₀_ge
        _ = min 3 (wH h₀) := (min_eq_right (show wH h₀ ≤ 3 by dsimp [wH]; exact min_le_left 3 _)).symm
        _ ≤ ∑ h ∈ H, min 3 (wH h) := Finset.single_le_sum (f := fun h => min 3 (wH h)) (fun _ _ => Nat.zero_le _) hh₀
    · push Not at hbig
      have h_eq : ∀ h₀ ∈ H, min 3 (wH h₀) = ∑ i ∈ I_h h₀, wt i := fun h₀ hh₀ => by
        have hlt : ∑ i ∈ I_h h₀, wt i < 3 := (hbig h₀ hh₀).trans_le hk_le3
        dsimp [wH]; omega
      rw [Finset.sum_congr rfl h_eq]
      exact hsum_bel.trans_eq (Finset.sum_fiberwise_of_maps_to (f := wt) (g := h_lim)
        fun i hi => Finset.mem_image_of_mem h_lim hi).symm

private lemma extract_convergent_tuple {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    (wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n)))
    (hG_ne : ∀ n, ¬ ((wellLienard c₀ s hs (p n) (hk n)).A = 0 ∧
      (wellLienard c₀ s hs (p n) (hk n)).B = 0 ∧
      (wellLienard c₀ s hs (p n) (hk n)).C = 0))
    {k : ℕ} (hk_ne : 0 < k) (Γ : Fin k → ℕ → Set (ℝ × ℝ))
    (hΓ_orb : ∀ i n, IsPeriodicOrbit (normalField (p n)) (Γ i n) ∧ ∀ q ∈ Γ i n, 0 < s * q.1) :
    let c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
    ∃ (τ : ℕ → ℕ) (μ : ℕ → ℝ) (w : ℕ → ℝ × ℝ × ℝ) (w₀ : ℝ × ℝ × ℝ) (m_lim : Fin k → ℝ),
      StrictMono τ ∧ (∀ n, 0 < μ n) ∧ Tendsto μ atTop (𝓝 0) ∧
      Tendsto w atTop (𝓝 w₀) ∧ (w₀.1 ≠ 0 ∨ w₀.2.1 ≠ 0 ∨ w₀.2.2 ≠ 0) ∧
      (∀ n, (wellLienard c₀ s hs (p (τ n)) (hk (τ n))).A = μ n * (w n).1) ∧
      (∀ n, (wellLienard c₀ s hs (p (τ n)) (hk (τ n))).B = μ n * (w n).2.1) ∧
      (∀ n, (wellLienard c₀ s hs (p (τ n)) (hk (τ n))).C = μ n * (w n).2.2) ∧
      ∀ i : Fin k, ∃ so : ∀ n, SingleOval (wellLienard c₀ s hs (p (τ n)) (hk (τ n))) (wr (τ n)) (Γ i (τ n)),
        Tendsto (fun n => (so n).m) atTop (𝓝 (m_lim i)) ∧
        m_lim i ∈ Set.Icc 0 (Real.sqrt (wellPlim b₀ c₀ s c_lim)) ∧
        wellV0 b₀ c₀ s c_lim (m_lim i ^ 2) ∈ Set.Icc (wellHctr b₀ c₀ s c_lim) 0 ∧
        (wellV0 b₀ c₀ s c_lim (m_lim i ^ 2) = 0 ↔ m_lim i = 0) := by
  dsimp only
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  let i0 : Fin k := ⟨0, hk_ne⟩
  have hB0 : Tendsto (fun n => (wellLienard c₀ s hs (p n) (hk n)).B) atTop (𝓝 0) :=
    eventually_B_tendsto_zero hval hc0_eq hs hnot_pos hp havail hk wr
      (fun n => (hΓ_orb i0 n).1) (fun n => (hΓ_orb i0 n).2)
  obtain ⟨φ, μ, w, w₀, hφ_mono, hμ_pos, hμ_tend, _, _, hw_tend, hw_ne, hA, hB, hC⟩ :=
    normalize_ABC_subseq hs hp hk hB0 hG_ne
  let so' : ∀ i n, SingleOval (wellLienard c₀ s hs (p (φ n)) (hk (φ n))) (wr (φ n)) (Γ i (φ n)) :=
    fun i n => ((wellLienard c₀ s hs (p (φ n)) (hk (φ n))).exists_single_oval_of_well (wr (φ n))
      (hΓ_orb i (φ n)).1 (hΓ_orb i (φ n)).2).some
  have he_tend : Tendsto (fun n => (wr (φ n)).p_ν ^ (1 / (wellLienard c₀ s hs (p (φ n)) (hk (φ n))).k))
      atTop (𝓝 (Real.sqrt (wellPlim b₀ c₀ s c_lim))) :=
    (wellSeq_FParam_and_e_tendsto hval hc0_eq hs hnot_pos (hp.comp hφ_mono.tendsto_atTop)
      (fun n => havail (φ n)) (fun n => hk (φ n)) (fun n => wr (φ n))).2
  obtain ⟨M_hi, hM_hi⟩ : ∃ M_hi : ℝ, ∀ n i, (so' i n).m ≤ M_hi := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (he_tend.eventually (Iio_mem_nhds (lt_add_one (Real.sqrt (wellPlim b₀ c₀ s c_lim)))))
    let B_max := Finset.sup' (Finset.range (N + 1) ×ˢ Finset.univ : Finset (ℕ × Fin k))
      ⟨(0, i0), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_univ _⟩⟩
      fun q => (so' q.2 q.1).m
    refine ⟨max B_max (Real.sqrt (wellPlim b₀ c₀ s c_lim) + 1), fun n i => ?_⟩
    rcases le_or_gt n N with hle | hgt
    · exact (Finset.le_sup' (b := (n, i)) (fun q : ℕ × Fin k => (so' q.2 q.1).m)
        (Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hle), Finset.mem_univ i⟩)).trans
        (le_max_left _ _)
    · exact (((so' i n).hm_lt_e.le.trans_eq (so' i n).he_eq).trans (hN n hgt.le).le).trans
        (le_max_right _ _)
  have hbox_mem : ∀ n, (fun i => (so' i n).m) ∈ Set.pi Set.univ fun (_ : Fin k) => Set.Icc (0 : ℝ) M_hi :=
    fun n i _ => ⟨(so' i n).hm_pos.le, hM_hi n i⟩
  obtain ⟨m_lim, _, ψ, hψ_mono, hm_tend_pi⟩ :=
    (isCompact_univ_pi fun (_ : Fin k) => isCompact_Icc (a := (0 : ℝ)) (b := M_hi)).tendsto_subseq hbox_mem
  refine ⟨φ ∘ ψ, μ ∘ ψ, w ∘ ψ, w₀, m_lim, hφ_mono.comp hψ_mono,
    fun n => hμ_pos (ψ n), hμ_tend.comp hψ_mono.tendsto_atTop,
    hw_tend.comp hψ_mono.tendsto_atTop, hw_ne,
    fun n => hA (ψ n), fun n => hB (ψ n), fun n => hC (ψ n), fun i => ?_⟩
  have hm_t : Tendsto (fun n => (so' i (ψ n)).m) atTop (𝓝 (m_lim i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hm_tend_pi
  have r := singleOval_v_e_tendsto hval hc0_eq hs hnot_pos (hp.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
    (fun n => havail (φ (ψ n))) (fun n => hk (φ (ψ n)))
    (fun n => (hΓ_orb i (φ (ψ n))).1) (fun n => (hΓ_orb i (φ (ψ n))).2) (fun n => so' i (ψ n)) hm_t
  exact ⟨fun n => so' i (ψ n), hm_t, r.1, r.2.1, r.2.2.1⟩

private lemma tuple_bnd2_bel1_contradiction {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    (wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n)))
    {μ : ℕ → ℝ} (hμ_tend : Tendsto μ atTop (𝓝 0)) (hμ_ne : ∀ n, μ n ≠ 0)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w₀))
    (hw_ne : w₀.1 ≠ 0 ∨ w₀.2.1 ≠ 0 ∨ w₀.2.2 ≠ 0)
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2)
    {k : ℕ} (S_bnd : Finset (Fin k)) (i₁ : Fin k)
    (Γ : Fin k → ℕ → Set (ℝ × ℝ))
    (hΓ_orb : ∀ i n, IsPeriodicOrbit (normalField (p n)) (Γ i n) ∧ ∀ q ∈ Γ i n, 0 < s * q.1)
    (hΓ_inj : ∀ n i j, i ≠ j → Γ i n ≠ Γ j n)
    (so : ∀ i n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ i n))
    (wt : Fin k → ℕ) (hwt_pos : ∀ i, 1 ≤ wt i) (hwt_le3 : ∀ i, wt i ≤ 3)
    (hwt_mult : ∀ i n, (wt i : ℕ∞) ≤ limitCycleMultiplicity (normalField (p n)) (Γ i n))
    {m_lim : Fin k → ℝ} (hm_tend : ∀ i, Tendsto (fun n => (so i n).m) atTop (𝓝 (m_lim i)))
    (hm_bnd0 : ∀ i ∈ S_bnd, m_lim i = 0)
    (hi₁_lt : wellV0 b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) (m_lim i₁ ^ 2) < 0)
    (hBnd2 : 2 ≤ ∑ i ∈ S_bnd, wt i) : False := by
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩; exact hnot_pos ⟨rfl, hc⟩; simp [c_lim, hc0] at hc_nn; linarith
  obtain ⟨H1, wH1, hH1_mem, hH1_van, hH1_sum, _⟩ := below_group_mult hval hc0_eq hs hnot_pos
    hp havail hk wr hμ_tend hμ_ne hw hA hB hC {i₁} Γ hΓ_orb hΓ_inj so wt hwt_pos hwt_le3 hwt_mult
    hm_tend (fun i hi => by simp only [Finset.mem_singleton] at hi; exact hi ▸ hi₁_lt)
    (by decide : 1 ≤ 3) (by simp [hwt_pos i₁])
  obtain ⟨h₀, hh₀, _⟩ : ∃ h ∈ H1, True := by
    by_contra hem; push Not at hem
    have hE : H1 = ∅ := Finset.eq_empty_iff_forall_notMem.2 hem
    rw [hE, Finset.sum_empty] at hH1_sum; omega
  have hmRatio0 : mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2 h₀ = 0 := by
    simpa using (hH1_van h₀ hh₀).2 0 (hH1_van h₀ hh₀).1
  have hz₀_lt_P : wellZ0 b₀ c₀ s < Real.sqrt (wellPlim b₀ c₀ s c_lim) :=
    (wellZ0_lt_sqrt_wellPlim hval hs hnot_pos).trans
      (half_lt_self (Real.sqrt_pos.2 (well_limit_props hval hs hnav_clim).1))
  obtain ⟨op⟩ := exists_outerPassage hval hs hnav_clim (wellZ0_pos hval hs hnot_pos) hz₀_lt_P
  obtain ⟨r, hr, b₁, hb₁, m_hi, hm_hi_pos, hm_hi_lt, _, _, _, _, hdom_all⟩ :=
    exists_outerDomMem_nhds hval hc0_eq hs hnot_pos (rfl : c_lim = _) op
  have h_e_gt : ∀ᶠ n in atTop, wellZ0 b₀ c₀ s < (wr n).p_ν ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k) :=
    (wellSeq_FParam_and_e_tendsto hval hc0_eq hs hnot_pos hp havail hk wr).2.eventually
      (Ioi_mem_nhds hz₀_lt_P)
  have hB0 := eventually_B_tendsto_zero hval hc0_eq hs hnot_pos hp havail hk wr
    (fun n => (hΓ_orb i₁ n).1) (fun n => (hΓ_orb i₁ n).2)
  have hB_ev : ∀ᶠ n in atTop, |(wellLienard c₀ s hs (p n) (hk n)).B| < b₁ := by
    filter_upwards [hB0.eventually (Metric.ball_mem_nhds 0 hb₁)] with n hn
    simpa [Metric.mem_ball, Real.dist_eq] using hn
  rcases finset_mult_ge_two_cases S_bnd wt (fun i _ => hwt_pos i) hBnd2 with
    ⟨i₀, hi₀, hwt2⟩ | ⟨i_a, hi_a, i_b, hi_b, hab⟩
  · have hm0 : Tendsto (fun n => (so i₀ n).m) atTop (𝓝 0) := hm_bnd0 i₀ hi₀ ▸ hm_tend i₀
    have hL0 : ∀ᶠ n in atTop, L_crit op (wellLienard c₀ s hs (p n) (hk n)) (so i₀ n).m = 0 := by
      filter_upwards [hp.eventually (Metric.ball_mem_nhds _ hr), hB_ev,
        hm0.eventually (Iio_mem_nhds hm_hi_pos), h_e_gt] with n hnp hnB hmh he_gt
      obtain ⟨ib, _, _, _, _, hdom⟩ := hdom_all (p n) hnp (havail n) (hk n) (wr n) hnB
      have h2m : (2 : ℕ∞) ≤ limitCycleMultiplicity (normalField (p n)) (Γ i₀ n) :=
        (Nat.cast_le.2 hwt2).trans (hwt_mult i₀ n)
      exact (singleOval_delta_bridge op (so i₀ n) ib (so i₀ n).hm_gt_a
        (hmh.trans hm_hi_lt) ((he_gt.trans_eq (so i₀ n).he_eq.symm).trans (so i₀ n).he_lt_n)
        (hdom _ (so i₀ n).hm_gt_a hmh)).2.2.1 h2m
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hm0.eventually (Iio_mem_nhds (wellZ0_pos hval hs hnot_pos)))
    let σ : ℕ → ℕ := fun n => n + N
    have hσ_mono : StrictMono σ := fun _ _ h => Nat.add_lt_add_right h N
    have hlem2 := lem_two hval hc0_eq hs hnot_pos (hp.comp hσ_mono.tendsto_atTop)
      (fun n => havail (σ n)) (fun n => hk (σ n))
      (fun n => (hΓ_orb i₀ (σ n)).1) (fun n => (hΓ_orb i₀ (σ n)).2)
      (fun n => so i₀ (σ n)) (hm0.comp hσ_mono.tendsto_atTop) (rfl : c_lim = _) op
      (fun n => (so i₀ (σ n)).hm_gt_a) (fun n => hN (n + N) (Nat.le_add_left N n))
      (Eventually.of_forall fun _ => le_rfl) (hm0.comp hσ_mono.tendsto_atTop)
      (hσ_mono.tendsto_atTop.eventually hL0) (fun n => hμ_ne (σ n))
      (hw.comp hσ_mono.tendsto_atTop) hw_ne (fun n => hA (σ n)) (fun n => hB (σ n)) (fun n => hC (σ n))
    exact hlem2.2.2.2.2.2.2 h₀ (hH1_mem h₀ hh₀) hmRatio0
  · have hne_m : ∀ n, (so i_a n).m ≠ (so i_b n).m := fun n h =>
      hΓ_inj n i_a i_b hab (singleOval_m_inj (so i_a n) (so i_b n) h)
    have h_ex_lt : (∃ᶠ n in atTop, (so i_a n).m < (so i_b n).m) ∨
        (∃ᶠ n in atTop, (so i_b n).m < (so i_a n).m) := by
      by_cases h : ∃ᶠ n in atTop, (so i_a n).m < (so i_b n).m
      · exact Or.inl h
      · right; rw [Filter.not_frequently] at h
        exact h.frequently.mono fun n hn => lt_of_le_of_ne (not_lt.1 hn) (hne_m n).symm
    have pick_ab : ∀ {i_lo i_hi : Fin k}, m_lim i_lo = 0 → m_lim i_hi = 0 →
        (∃ᶠ n in atTop, (so i_lo n).m < (so i_hi n).m) → False :=
      fun {i_lo i_hi} hml hmh hfreq_lt => by
        obtain ⟨η, hη_mono, hη_lt⟩ := freq_subseq_plane hfreq_lt
        have hlo0 : Tendsto (fun n => (so i_lo (η n)).m) atTop (𝓝 0) :=
          (hml ▸ hm_tend i_lo).comp hη_mono.tendsto_atTop
        have hhi0 : Tendsto (fun n => (so i_hi (η n)).m) atTop (𝓝 0) :=
          (hmh ▸ hm_tend i_hi).comp hη_mono.tendsto_atTop
        have hstar_ex : ∀ᶠ n in atTop, ∃ m_star ∈ Set.Ioo (so i_lo (η n)).m (so i_hi (η n)).m,
            L_crit op (wellLienard c₀ s hs (p (η n)) (hk (η n))) m_star = 0 := by
          filter_upwards [hη_mono.tendsto_atTop.eventually (hp.eventually (Metric.ball_mem_nhds _ hr)),
            hη_mono.tendsto_atTop.eventually hB_ev, hhi0.eventually (Iio_mem_nhds hm_hi_pos),
            hη_mono.tendsto_atTop.eventually h_e_gt] with n hnp hnB hmh' he_gt
          obtain ⟨ib, _, _, _, _, hdom⟩ := hdom_all (p (η n)) hnp (havail (η n)) (hk (η n)) (wr (η n)) hnB
          have hΔ_lo := (singleOval_delta_bridge op (so i_lo (η n)) ib (so i_lo (η n)).hm_gt_a
            (((hη_lt n).trans hmh').trans hm_hi_lt)
            ((he_gt.trans_eq (so i_lo (η n)).he_eq.symm).trans (so i_lo (η n)).he_lt_n)
            (hdom _ (so i_lo (η n)).hm_gt_a ((hη_lt n).trans hmh'))).1
          have hΔ_hi := (singleOval_delta_bridge op (so i_hi (η n)) ib (so i_hi (η n)).hm_gt_a
            (hmh'.trans hm_hi_lt)
            ((he_gt.trans_eq (so i_hi (η n)).he_eq.symm).trans (so i_hi (η n)).he_lt_n)
            (hdom _ (so i_hi (η n)).hm_gt_a hmh')).1
          exact exists_L_crit_zero_between op ib (so i_lo (η n)).hm_gt_a (hη_lt n) (hmh'.trans hm_hi_lt)
            (fun x hx => hdom x ((so i_lo (η n)).hm_gt_a.trans_le hx.1) (hx.2.trans_lt hmh')) hΔ_lo hΔ_hi
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
          (hstar_ex.and (hhi0.eventually (Iio_mem_nhds (wellZ0_pos hval hs hnot_pos))))
        let σ : ℕ → ℕ := fun n => η (n + N)
        have hσ_mono : StrictMono σ := hη_mono.comp fun _ _ h => Nat.add_lt_add_right h N
        let m_star : ℕ → ℝ := fun n => (hN (n + N) (Nat.le_add_left N n)).1.choose
        have hm_st_mem : ∀ n, m_star n ∈ Set.Ioo (so i_lo (σ n)).m (so i_hi (σ n)).m ∧
            L_crit op (wellLienard c₀ s hs (p (σ n)) (hk (σ n))) (m_star n) = 0 :=
          fun n => (hN (n + N) (Nat.le_add_left N n)).1.choose_spec
        have hm_st0 : Tendsto m_star atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le'
            (hlo0.comp (tendsto_add_atTop_nat N))
            (hhi0.comp (tendsto_add_atTop_nat N))
            (Eventually.of_forall fun n => (hm_st_mem n).1.1.le)
            (Eventually.of_forall fun n => (hm_st_mem n).1.2.le)
        have hlem2 := lem_two hval hc0_eq hs hnot_pos (hp.comp hσ_mono.tendsto_atTop)
          (fun n => havail (σ n)) (fun n => hk (σ n))
          (fun n => (hΓ_orb i_hi (σ n)).1) (fun n => (hΓ_orb i_hi (σ n)).2)
          (fun n => so i_hi (σ n)) (hhi0.comp (tendsto_add_atTop_nat N))
          (rfl : c_lim = _) op (fun n => (so i_lo (σ n)).hm_gt_a.trans (hm_st_mem n).1.1)
          (fun n => (hm_st_mem n).1.2.trans (hN (n + N) (Nat.le_add_left N n)).2)
          (Eventually.of_forall fun n => (hm_st_mem n).1.2.le) hm_st0
          (Eventually.of_forall fun n => (hm_st_mem n).2)
          (fun n => hμ_ne (σ n)) (hw.comp hσ_mono.tendsto_atTop) hw_ne
          (fun n => hA (σ n)) (fun n => hB (σ n)) (fun n => hC (σ n))
        exact hlem2.2.2.2.2.2.2 h₀ (hH1_mem h₀ hh₀) hmRatio0
    rcases h_ex_lt with h1 | h2
    · exact pick_ab (hm_bnd0 i_a hi_a) (hm_bnd0 i_b hi_b) h1
    · exact pick_ab (hm_bnd0 i_b hi_b) (hm_bnd0 i_a hi_a) h2

private lemma single_well_tuple_contradiction {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    (wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n)))
    (hG_ne : ∀ n, ¬ ((wellLienard c₀ s hs (p n) (hk n)).A = 0 ∧
      (wellLienard c₀ s hs (p n) (hk n)).B = 0 ∧
      (wellLienard c₀ s hs (p n) (hk n)).C = 0))
    {k : ℕ} (hk_ne : 0 < k) (Γ : Fin k → ℕ → Set (ℝ × ℝ))
    (hΓ_orb : ∀ i n, IsPeriodicOrbit (normalField (p n)) (Γ i n) ∧ ∀ q ∈ Γ i n, 0 < s * q.1)
    (hΓ_inj : ∀ n i j, i ≠ j → Γ i n ≠ Γ j n)
    (wt : Fin k → ℕ) (hwt_pos : ∀ i, 1 ≤ wt i) (hwt_le3 : ∀ i, wt i ≤ 3)
    (hwt_mult : ∀ i n, (wt i : ℕ∞) ≤ limitCycleMultiplicity (normalField (p n)) (Γ i n))
    (hwt_sum : 3 ≤ ∑ i : Fin k, wt i) : False := by
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  obtain ⟨τ, μ, w, w₀, m_lim, hτ_mono, hμ_pos, hμ_tend, hw_tend, hw_ne, hA, hB, hC, h_so⟩ :=
    extract_convergent_tuple hval hc0_eq hs hnot_pos hp havail hk wr hG_ne hk_ne Γ hΓ_orb
  let so : ∀ i n, SingleOval (wellLienard c₀ s hs (p (τ n)) (hk (τ n))) (wr (τ n)) (Γ i (τ n)) :=
    fun i n => (h_so i).choose n
  let h_lim : Fin k → ℝ := fun i => wellV0 b₀ c₀ s c_lim (m_lim i ^ 2)
  let S_bnd := Finset.univ.filter fun i : Fin k => h_lim i = 0
  let S_bel := Finset.univ.filter fun i : Fin k => h_lim i < 0
  have hpart : (∑ i ∈ S_bnd, wt i) + (∑ i ∈ S_bel, wt i) = ∑ i : Fin k, wt i := by
    rw [← Finset.sum_union (Finset.disjoint_filter.2 fun i _ h1 h2 => (h1 ▸ h2).false)]
    refine Finset.sum_congr (Finset.ext fun i => ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩) fun _ _ => rfl
    rcases eq_or_lt_of_le (h_so i).choose_spec.2.2.1.2 with heq | hlt
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
  have hμ_ne : ∀ n, μ n ≠ 0 := fun n => (hμ_pos n).ne'
  have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩; exact hnot_pos ⟨rfl, hc⟩; simp [c_lim, hc0] at hc_nn; linarith
  by_cases hW3 : 3 ≤ ∑ i ∈ S_bnd, wt i
  · let S_n : ℕ → Finset (Set (ℝ × ℝ)) := fun n => S_bnd.image fun i => Γ i (τ n)
    refine no_three_boundary_cycles hval hc0_eq hs hnot_pos (hp.comp hτ_mono.tendsto_atTop)
      (fun n => havail (τ n)) (fun n => hk (τ n)) (wr := fun n => wr (τ n)) S_n ?_ ?_ ?_ hμ_ne hw_tend hw_ne hA hB hC
    · intro n G hG; obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hG; exact hΓ_orb i (τ n)
    · intro n
      rw [Finset.sum_image fun a _ b _ hab => by_contra fun hne => hΓ_inj (τ n) a b hne hab]
      exact (Nat.cast_le.2 hW3).trans (by rw [Nat.cast_sum]; exact Finset.sum_le_sum fun i _ => hwt_mult i (τ n))
    · intro ε hε
      have hm_ev : ∀ᶠ n in atTop, ∀ i ∈ S_bnd, (so i n).m < ε := by
        have hall_sub : ∀ᶠ n in atTop, ∀ i : {x // x ∈ S_bnd}, (so i.1 n).m < ε :=
          Filter.eventually_all.2 fun i =>
            have hm0 : m_lim i.1 = 0 := (h_so i.1).choose_spec.2.2.2.1 (Finset.mem_filter.1 i.2).2
            (by simpa [hm0] using (h_so i.1).choose_spec.1 :
              Tendsto (fun n => (so i.1 n).m) atTop (𝓝 0)).eventually (Iio_mem_nhds hε)
        exact hall_sub.mono fun n hn i hi => hn ⟨i, hi⟩
      refine hm_ev.mono fun n hn G hG soG => ?_
      obtain ⟨i, hi, hGi⟩ := Finset.mem_image.1 hG; subst hGi
      rw [(singleOval_branches_eq soG (so i n)).1]; exact hn i hi
  · by_cases hB3 : 3 ≤ ∑ i ∈ S_bel, wt i
    · obtain ⟨H, wH, hH_mem, hH_van, hH_sum, _⟩ := below_group_mult hval hc0_eq hs hnot_pos
        (hp.comp hτ_mono.tendsto_atTop) (fun n => havail (τ n)) (fun n => hk (τ n))
        (fun n => wr (τ n)) hμ_tend hμ_ne hw_tend hA hB hC S_bel (fun i n => Γ i (τ n))
        (fun i n => hΓ_orb i (τ n)) (fun n => hΓ_inj (τ n)) so wt hwt_pos hwt_le3
        (fun i n => hwt_mult i (τ n)) (fun i => (h_so i).choose_spec.1)
        (fun i hi => (Finset.mem_filter.1 hi).2) (le_refl 3) hB3
      exact absurd (m_lin_at_most_two_zeros hval hs hnav_clim hw_ne H wH hH_mem hH_van) (by omega)
    · have hB2 : 2 ≤ ∑ i ∈ S_bel, wt i ∨ 2 ≤ ∑ i ∈ S_bnd, wt i := by omega
      rcases hB2 with hBel2 | hBnd2
      · have hBnd1 : S_bnd.Nonempty := by
          by_contra hem; rw [Finset.not_nonempty_iff_eq_empty.1 hem, Finset.sum_empty] at hpart; omega
        obtain ⟨i₀, hi₀⟩ := hBnd1
        have hm0 : Tendsto (fun n => (so i₀ n).m) atTop (𝓝 0) :=
          ((h_so i₀).choose_spec.2.2.2.1 (Finset.mem_filter.1 hi₀).2) ▸ (h_so i₀).choose_spec.1
        obtain ⟨H, wH, hH_mem, hH_van, hH_sum, _⟩ := below_group_mult hval hc0_eq hs hnot_pos
          (hp.comp hτ_mono.tendsto_atTop) (fun n => havail (τ n)) (fun n => hk (τ n))
          (fun n => wr (τ n)) hμ_tend hμ_ne hw_tend hA hB hC S_bel (fun i n => Γ i (τ n))
          (fun i n => hΓ_orb i (τ n)) (fun n => hΓ_inj (τ n)) so wt hwt_pos hwt_le3
          (fun i n => hwt_mult i (τ n)) (fun i => (h_so i).choose_spec.1)
          (fun i hi => (Finset.mem_filter.1 hi).2) (by decide : 2 ≤ 3) hBel2
        exact lem_one_two_below hval hc0_eq hs hnot_pos (hp.comp hτ_mono.tendsto_atTop)
          (fun n => havail (τ n)) (fun n => hk (τ n)) (fun n => (hΓ_orb i₀ (τ n)).1)
          (fun n => (hΓ_orb i₀ (τ n)).2) (so i₀) hm0 hμ_ne hw_tend hw_ne hA hB hC
          H wH hH_mem hH_van hH_sum
      · have hBel1 : S_bel.Nonempty := by
          by_contra hem; rw [Finset.not_nonempty_iff_eq_empty.1 hem, Finset.sum_empty] at hpart; omega
        obtain ⟨i₁, hi₁⟩ := hBel1
        exact tuple_bnd2_bel1_contradiction hval hc0_eq hs hnot_pos (hp.comp hτ_mono.tendsto_atTop)
          (fun n => havail (τ n)) (fun n => hk (τ n)) (fun n => wr (τ n)) hμ_tend hμ_ne
          hw_tend hw_ne hA hB hC S_bnd i₁ (fun i n => Γ i (τ n)) (fun i n => hΓ_orb i (τ n))
          (fun n => hΓ_inj (τ n)) so wt hwt_pos hwt_le3 (fun i n => hwt_mult i (τ n))
          (fun i => (h_so i).choose_spec.1)
          (fun i hi => (h_so i).choose_spec.2.2.2.1 (Finset.mem_filter.1 hi).2)
          (Finset.mem_filter.1 hi₁).2 hBnd2

private lemma seq_normalParams_from_not_at_most_two {b₀ c₀ s : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1)
    (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {P_extra : NormalParams → Prop}
    {M : ℕ} (hM : 1 ≤ M) (hM_le : M ≤ 3)
    (hnot : ¬ ∃ r > (0 : ℝ), ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
      ¬ isUnavailableSide b₀ c₀ s p.c → P_extra p →
      ¬ (p.α = 0 ∧ p.β = 0 ∧ (2 - p.k) * p.d = 0) →
      ∀ S : Finset (Set (ℝ × ℝ)),
        (∀ Γ ∈ S, IsPeriodicOrbit (normalField p) Γ ∧ ∀ q ∈ Γ, 0 < s * q.1) →
        ∑ Γ ∈ S, limitCycleMultiplicity (normalField p) Γ ≤ (M - 1 : ℕ)) :
    ∃ (p : ℕ → NormalParams) (S : ℕ → Finset (Set (ℝ × ℝ))) (hk : ∀ n, 0 < (p n).k)
      (wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))),
      Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩) ∧
      (∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) ∧ (∀ n, P_extra (p n)) ∧
      (∀ n, ¬ ((wellLienard c₀ s hs (p n) (hk n)).A = 0 ∧
        (wellLienard c₀ s hs (p n) (hk n)).B = 0 ∧
        (wellLienard c₀ s hs (p n) (hk n)).C = 0)) ∧
      (∀ n, ∀ Γ ∈ S n, IsPeriodicOrbit (normalField (p n)) Γ ∧ ∀ q ∈ Γ, 0 < s * q.1) ∧
      (∀ n, M ≤ ∑ Γ ∈ S n, (min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) Γ)).toNat) := by
  push Not at hnot
  let p₀ : NormalParams := ⟨2, 1, b₀, c₀, 0, 0, 0⟩
  have hseq : ∀ n : ℕ, ∃ p : NormalParams, ∃ S : Finset (Set (ℝ × ℝ)),
      dist p p₀ < 1 / (n + 1 : ℝ) ∧ ¬ isUnavailableSide b₀ c₀ s p.c ∧ P_extra p ∧
      ¬ (p.α = 0 ∧ p.β = 0 ∧ (2 - p.k) * p.d = 0) ∧
      (∀ Γ ∈ S, IsPeriodicOrbit (normalField p) Γ ∧ ∀ q ∈ Γ, 0 < s * q.1) ∧
      (M : ℕ∞) ≤ ∑ Γ ∈ S, limitCycleMultiplicity (normalField p) Γ := fun n => by
    obtain ⟨p, hp, hav, hex, hG, S, hS_orb, hS_lt⟩ := hnot (1 / (n + 1 : ℝ)) (by positivity)
    have hM_en : (M : ℕ∞) ≤ ∑ Γ ∈ S, limitCycleMultiplicity (normalField p) Γ := by
      have : ((M - 1 : ℕ) : ℕ∞) + ((1 : ℕ) : ℕ∞) = (M : ℕ∞) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hM]
      rw [← this, Nat.cast_one]; exact Order.add_one_le_of_lt hS_lt
    exact ⟨p, S, hp, hav, hex, fun ⟨ha, hb, hc⟩ => hG ha hb hc, hS_orb, hM_en⟩
  let p_raw : ℕ → NormalParams := fun n => (hseq n).choose
  let S_raw : ℕ → Finset (Set (ℝ × ℝ)) := fun n => (hseq n).choose_spec.choose
  have hsp : ∀ n, dist (p_raw n) p₀ < 1 / (n + 1 : ℝ) ∧ ¬ isUnavailableSide b₀ c₀ s (p_raw n).c ∧
      P_extra (p_raw n) ∧ ¬ ((p_raw n).α = 0 ∧ (p_raw n).β = 0 ∧ (2 - (p_raw n).k) * (p_raw n).d = 0) ∧
      (∀ Γ ∈ S_raw n, IsPeriodicOrbit (normalField (p_raw n)) Γ ∧ ∀ q ∈ Γ, 0 < s * q.1) ∧
      (M : ℕ∞) ≤ ∑ Γ ∈ S_raw n, limitCycleMultiplicity (normalField (p_raw n)) Γ :=
    fun n => (hseq n).choose_spec.choose_spec
  have hp_raw : Tendsto p_raw atTop (𝓝 p₀) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn => (hsp n).1.trans_le (le_trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hn)) hN.le)⟩
  obtain ⟨r_wr, hr_wr, h_wr⟩ := available_well_root_structure hval hc0_eq hs hnot_pos zero_lt_one
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (hp_raw.eventually (Metric.ball_mem_nhds p₀ hr_wr))
  let p : ℕ → NormalParams := fun n => p_raw (n + N0)
  let S : ℕ → Finset (Set (ℝ × ℝ)) := fun n => S_raw (n + N0)
  have hk_wr : ∀ n, ∃ hk : 0 < (p n).k, Nonempty (WellRootData (wellLienard c₀ s hs (p n) hk)) := fun n => by
    obtain ⟨hk, wr, _⟩ := h_wr (p n) (hN0 (n + N0) (Nat.le_add_left N0 n)) (hsp (n + N0)).2.1
    exact ⟨hk, ⟨wr⟩⟩
  let hk : ∀ n, 0 < (p n).k := fun n => (hk_wr n).choose
  let wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n)) := fun n => (hk_wr n).choose_spec.some
  refine ⟨p, S, hk, wr, hp_raw.comp (tendsto_add_atTop_nat N0),
    fun n => (hsp (n + N0)).2.1, fun n => (hsp (n + N0)).2.2.1, fun n ⟨hA0, hB0, hC0⟩ => ?_,
    fun n => (hsp (n + N0)).2.2.2.2.1,
    fun n => trunc_sum_ge_of_enat_sum (S n) (fun Γ => limitCycleMultiplicity (normalField (p n)) Γ)
      hM_le (hsp (n + N0)).2.2.2.2.2⟩
  let lp := wellLienard c₀ s hs (p n) (hk n)
  apply (hsp (n + N0)).2.2.2.1
  have hα : (p n).α = 0 := (mul_eq_zero.1 hA0).resolve_left lp.hδ_pos.ne'
  have hβ : (p n).β = 0 := (mul_eq_zero.1 ((div_eq_zero_iff.1 hB0).resolve_right lp.hδ_pos.ne')).resolve_left lp.hs_ne
  have h2kd : (2 - (p n).k) * (p n).d = 0 := by
    have hmul : (s * wellDelta c₀ s (p n) ^ 3) * ((2 - (p n).k) * (p n).d) = 0 := by
      have hC0' : (wellLienard c₀ s hs (p n) (hk n)).C = 0 := hC0
      dsimp [wellLienard, LienardParams.C, LienardParams.D] at hC0'
      linarith
    exact (mul_eq_zero.1 hmul).resolve_left (mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num)
      (pow_ne_zero 3 (wellDelta_pos c₀ s (p n)).ne'))
  exact ⟨hα, hβ, h2kd⟩

theorem single_well_at_most_two_periodic {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀)) :
    ∃ r > (0 : ℝ), ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
      ¬ isUnavailableSide b₀ c₀ s p.c →
      ¬ (p.α = 0 ∧ p.β = 0 ∧ (2 - p.k) * p.d = 0) →
      ∀ S : Finset (Set (ℝ × ℝ)),
        (∀ Γ ∈ S, IsPeriodicOrbit (normalField p) Γ ∧ ∀ q ∈ Γ, 0 < s * q.1) →
        ∑ Γ ∈ S, limitCycleMultiplicity (normalField p) Γ ≤ 2 := by
  by_contra hnot
  obtain ⟨p, S, hk, wr, hp_tend, havail, _, hG_ne, hS_orb, hS_sum⟩ :=
    seq_normalParams_from_not_at_most_two hval hc0_eq hs hnot_pos (P_extra := fun _ => True)
      (M := 3) (by omega) (le_refl 3) (by simpa using hnot)
  let mult : ℕ → Set (ℝ × ℝ) → ℕ := fun n Γ =>
    (min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) Γ)).toNat
  have hmult_pos : ∀ n, ∀ Γ ∈ S n, 1 ≤ mult n Γ := fun n Γ hΓ => by
    have h1 := one_le_limitCycleMultiplicity (hS_orb n Γ hΓ).1
    by_contra h0
    have hne : min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) Γ) ≠ ⊤ :=
      ((min_le_left _ _).trans_lt (ENat.natCast_lt_top 3)).ne
    have h0' : mult n Γ = 0 := by omega
    have : min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) Γ) = 0 := by
      dsimp [mult] at h0'; rw [← ENat.natCast_toNat hne, h0']; simp
    exact absurd ((le_min (by norm_num) h1).trans_eq this) (by norm_num)
  have hmult_le : ∀ n Γ {k : ℕ}, k ≤ mult n Γ → (k : ℕ∞) ≤ limitCycleMultiplicity (normalField (p n)) Γ :=
    fun n Γ {k} hle => by
      have hne : min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) Γ) ≠ ⊤ :=
        ((min_le_left _ _).trans_lt (ENat.natCast_lt_top 3)).ne
      have hk1 : (k : ℕ∞) ≤ min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) Γ) := by
        rw [← ENat.natCast_toNat hne]; exact Nat.cast_le.2 hle
      exact hk1.trans (min_le_right _ _)
  let C1 := fun n => ∃ Γ ∈ S n, 3 ≤ mult n Γ
  let C2 := fun n => ∃ Γ₁ ∈ S n, ∃ Γ₂ ∈ S n, Γ₁ ≠ Γ₂ ∧ 2 ≤ mult n Γ₁
  let C3 := fun n => ∃ Γ₁ ∈ S n, ∃ Γ₂ ∈ S n, ∃ Γ₃ ∈ S n, Γ₁ ≠ Γ₂ ∧ Γ₁ ≠ Γ₃ ∧ Γ₂ ≠ Γ₃
  have hcases : ∀ n, C1 n ∨ C2 n ∨ C3 n := fun n =>
    finset_mult_ge_three_cases (S n) (mult n) (hmult_pos n) (hS_sum n)
  by_cases hC1 : ∃ᶠ n in atTop, C1 n
  · obtain ⟨φ, hφ_mono, hφ⟩ := freq_subseq_plane hC1
    exact single_well_tuple_contradiction hval hc0_eq hs hnot_pos (hp_tend.comp hφ_mono.tendsto_atTop)
      (fun m => havail (φ m)) (fun m => hk (φ m)) (fun m => wr (φ m)) (fun m => hG_ne (φ m))
      Nat.one_pos (fun _ m => (hφ m).choose) (fun _ m => hS_orb (φ m) _ (hφ m).choose_spec.1)
      (fun _ i j hij => absurd (Fin.ext (by omega : i.1 = j.1)) hij)
      (fun _ => 3) (fun _ => by omega) (fun _ => le_rfl)
      (fun _ m => hmult_le _ _ (hφ m).choose_spec.2) (by decide)
  · by_cases hC2 : ∃ᶠ n in atTop, C2 n
    · obtain ⟨φ, hφ_mono, hφ⟩ := freq_subseq_plane hC2
      exact single_well_tuple_contradiction hval hc0_eq hs hnot_pos (hp_tend.comp hφ_mono.tendsto_atTop)
        (fun m => havail (φ m)) (fun m => hk (φ m)) (fun m => wr (φ m)) (fun m => hG_ne (φ m))
        (by decide : 0 < 2) (fun i m => if i = 0 then (hφ m).choose else (hφ m).choose_spec.2.choose)
        (fun i m => by fin_cases i; exact hS_orb (φ m) _ (hφ m).choose_spec.1; exact hS_orb (φ m) _ (hφ m).choose_spec.2.choose_spec.1)
        (fun m i j hij => by
          fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, ne_eq, not_true_eq_false] at hij ⊢
          exacts [(hφ m).choose_spec.2.choose_spec.2.1, (hφ m).choose_spec.2.choose_spec.2.1.symm])
        ![2, 1] (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
        (fun i m => by
          fin_cases i
          · exact hmult_le _ _ (hφ m).choose_spec.2.choose_spec.2.2
          · exact one_le_limitCycleMultiplicity (hS_orb (φ m) _ (hφ m).choose_spec.2.choose_spec.1).1)
        (by decide)
    · have hC3 : ∃ᶠ n in atTop, C3 n := by
        rw [Filter.not_frequently] at hC1 hC2
        exact (hC1.and hC2).frequently.mono fun n ⟨h1, h2⟩ => ((hcases n).resolve_left h1).resolve_left h2
      obtain ⟨φ, hφ_mono, hφ⟩ := freq_subseq_plane hC3
      exact single_well_tuple_contradiction hval hc0_eq hs hnot_pos (hp_tend.comp hφ_mono.tendsto_atTop)
        (fun m => havail (φ m)) (fun m => hk (φ m)) (fun m => wr (φ m)) (fun m => hG_ne (φ m))
        (by decide : 0 < 3)
        (fun i m => if i = 0 then (hφ m).choose else if i = 1 then (hφ m).choose_spec.2.choose
          else (hφ m).choose_spec.2.choose_spec.2.choose)
        (fun i m => by
          fin_cases i
          · exact hS_orb (φ m) _ (hφ m).choose_spec.1
          · exact hS_orb (φ m) _ (hφ m).choose_spec.2.choose_spec.1
          · exact hS_orb (φ m) _ (hφ m).choose_spec.2.choose_spec.2.choose_spec.1)
        (fun m i j hij => by
          have h12 := (hφ m).choose_spec.2.choose_spec.2.choose_spec.2.1
          have h13 := (hφ m).choose_spec.2.choose_spec.2.choose_spec.2.2.1
          have h23 := (hφ m).choose_spec.2.choose_spec.2.choose_spec.2.2.2
          fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, ne_eq, not_true_eq_false] at hij ⊢ <;>
            first | exact h12 | exact h13 | exact h23 | exact h12.symm | exact h13.symm | exact h23.symm)
        (fun _ => 1) (fun _ => le_rfl) (fun _ => by omega)
        (fun i m => by
          fin_cases i <;> exact one_le_limitCycleMultiplicity (by
            first
            | exact (hS_orb (φ m) _ (hφ m).choose_spec.1).1
            | exact (hS_orb (φ m) _ (hφ m).choose_spec.2.choose_spec.1).1
            | exact (hS_orb (φ m) _ (hφ m).choose_spec.2.choose_spec.2.choose_spec.1).1))
        (by decide)

private lemma bc_nonpos_tuple_contradiction {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    (wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n)))
    (hBC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B * (wellLienard c₀ s hs (p n) (hk n)).C ≤ 0)
    (hG_ne : ∀ n, ¬ ((wellLienard c₀ s hs (p n) (hk n)).A = 0 ∧
      (wellLienard c₀ s hs (p n) (hk n)).B = 0 ∧
      (wellLienard c₀ s hs (p n) (hk n)).C = 0))
    {k : ℕ} (hk_ne : 0 < k) (Γ : Fin k → ℕ → Set (ℝ × ℝ))
    (hΓ_orb : ∀ i n, IsPeriodicOrbit (normalField (p n)) (Γ i n) ∧ ∀ q ∈ Γ i n, 0 < s * q.1)
    (hΓ_inj : ∀ n i j, i ≠ j → Γ i n ≠ Γ j n)
    (wt : Fin k → ℕ) (hwt_pos : ∀ i, 1 ≤ wt i) (hwt_le3 : ∀ i, wt i ≤ 3)
    (hwt_mult : ∀ i n, (wt i : ℕ∞) ≤ limitCycleMultiplicity (normalField (p n)) (Γ i n))
    (hwt_sum : 2 ≤ ∑ i : Fin k, wt i) : False := by
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  obtain ⟨τ, μ, w, w₀, m_lim, hτ_mono, hμ_pos, hμ_tend, hw_tend, hw_ne, hA, hB, hC, h_so⟩ :=
    extract_convergent_tuple hval hc0_eq hs hnot_pos hp havail hk wr hG_ne hk_ne Γ hΓ_orb
  let so : ∀ i n, SingleOval (wellLienard c₀ s hs (p (τ n)) (hk (τ n))) (wr (τ n)) (Γ i (τ n)) :=
    fun i n => (h_so i).choose n
  let h_lim : Fin k → ℝ := fun i => wellV0 b₀ c₀ s c_lim (m_lim i ^ 2)
  let S_bnd := Finset.univ.filter fun i : Fin k => h_lim i = 0
  let S_bel := Finset.univ.filter fun i : Fin k => h_lim i < 0
  have hpart : (∑ i ∈ S_bnd, wt i) + (∑ i ∈ S_bel, wt i) = ∑ i : Fin k, wt i := by
    rw [← Finset.sum_union (Finset.disjoint_filter.2 fun i _ h1 h2 => (h1 ▸ h2).false)]
    refine Finset.sum_congr (Finset.ext fun i => ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩) fun _ _ => rfl
    rcases eq_or_lt_of_le (h_so i).choose_spec.2.2.1.2 with heq | hlt
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
  have hμ_ne : ∀ n, μ n ≠ 0 := fun n => (hμ_pos n).ne'
  have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩; exact hnot_pos ⟨rfl, hc⟩; simp [c_lim, hc0] at hc_nn; linarith
  have hwBC0 : w₀.2.1 * w₀.2.2 ≤ 0 := by
    have hwn : ∀ n, (w n).2.1 * (w n).2.2 ≤ 0 := fun n => by
      have h1 := hBC (τ n)
      rw [hB n, hC n] at h1
      by_contra hgt
      have hpos : 0 < μ n ^ 2 * ((w n).2.1 * (w n).2.2) := mul_pos (sq_pos_of_ne_zero (hμ_ne n)) (not_le.1 hgt)
      linarith
    have ht1 : Tendsto (fun n => (w n).2.1) atTop (𝓝 w₀.2.1) := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hw_tend
    have ht2 : Tendsto (fun n => (w n).2.2) atTop (𝓝 w₀.2.2) := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hw_tend
    exact le_of_tendsto (ht1.mul ht2) (Eventually.of_forall hwn)
  by_cases hBel1 : S_bel.Nonempty
  · obtain ⟨i₁, hi₁⟩ := hBel1
    obtain ⟨H1, wH1, hH1_mem, hH1_van, hH1_sum, _⟩ := below_group_mult hval hc0_eq hs hnot_pos
      (hp.comp hτ_mono.tendsto_atTop) (fun n => havail (τ n)) (fun n => hk (τ n))
      (fun n => wr (τ n)) hμ_tend hμ_ne hw_tend hA hB hC {i₁} (fun i n => Γ i (τ n))
      (fun i n => hΓ_orb i (τ n)) (fun n => hΓ_inj (τ n)) so wt hwt_pos hwt_le3
      (fun i n => hwt_mult i (τ n)) (fun i => (h_so i).choose_spec.1)
      (fun i hi => by simp only [Finset.mem_singleton] at hi; rw [hi]; exact (Finset.mem_filter.1 hi₁).2)
      (by decide : 1 ≤ 3) (by simp [hwt_pos i₁])
    obtain ⟨h₀, hh₀, _⟩ : ∃ h ∈ H1, True := by
      by_contra hem; push Not at hem
      have hE : H1 = ∅ := Finset.eq_empty_iff_forall_notMem.2 hem
      rw [hE, Finset.sum_empty] at hH1_sum; omega
    have hm0 : mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2 h₀ = 0 := by
      simpa using (hH1_van h₀ hh₀).2 0 (hH1_van h₀ hh₀).1
    have hwBC_ne : w₀.2.1 ≠ 0 ∨ w₀.2.2 ≠ 0 := by
      by_contra h0; push Not at h0
      simp only [mRatio, h0.1, h0.2, zero_mul, add_zero] at hm0
      rcases hw_ne with h | h | h; exact h hm0; exact h h0.1; exact h h0.2
    by_cases hBnd1 : S_bnd.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hBnd1
      have hm0_seq : Tendsto (fun n => (so i₀ n).m) atTop (𝓝 0) :=
        ((h_so i₀).choose_spec.2.2.2.1 (Finset.mem_filter.1 hi₀).2) ▸ (h_so i₀).choose_spec.1
      exact lem_one_BC_nonpos hval hc0_eq hs hnot_pos (hp.comp hτ_mono.tendsto_atTop)
        (fun n => havail (τ n)) (fun n => hk (τ n)) (fun n => (hΓ_orb i₀ (τ n)).1)
        (fun n => (hΓ_orb i₀ (τ n)).2) (so i₀) hm0_seq hμ_ne hw_tend hwBC_ne
        (fun n => hBC (τ n)) hA hB hC (hH1_mem h₀ hh₀) hm0
    · have hBel2 : 2 ≤ ∑ i ∈ S_bel, wt i := by
        rw [Finset.not_nonempty_iff_eq_empty.1 hBnd1, Finset.sum_empty, zero_add] at hpart; omega
      obtain ⟨H, wH, hH_mem, hH_van, hH_sum, _⟩ := below_group_mult hval hc0_eq hs hnot_pos
        (hp.comp hτ_mono.tendsto_atTop) (fun n => havail (τ n)) (fun n => hk (τ n))
        (fun n => wr (τ n)) hμ_tend hμ_ne hw_tend hA hB hC S_bel (fun i n => Γ i (τ n))
        (fun i n => hΓ_orb i (τ n)) (fun n => hΓ_inj (τ n)) so wt hwt_pos hwt_le3
        (fun i n => hwt_mult i (τ n)) (fun i => (h_so i).choose_spec.1)
        (fun i hi => (Finset.mem_filter.1 hi).2) (by decide : 2 ≤ 3) hBel2
      have hmono := m_lin_strict_mono_of_BC_nonpos hval hs hnav_clim (wA := w₀.1) hwBC0 hwBC_ne
      have hcard : H.card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
        have hzx : mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2 x = 0 := (hH_van x hx).2 0 (hH_van x hx).1
        have hzy : mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2 y = 0 := (hH_van y hy).2 0 (hH_van y hy).1
        rcases hmono.2 with hs_m | hs_a
        · exact hs_m.injOn (hH_mem x hx) (hH_mem y hy) (hzx.trans hzy.symm)
        · exact hs_a.injOn (hH_mem x hx) (hH_mem y hy) (hzx.trans hzy.symm)
      have hw1 : ∀ h ∈ H, min 3 (wH h) = 1 := fun h hh => by
        by_contra hne1
        have h2 : 2 ≤ wH h := by have := (hH_van h hh).1; omega
        have hd0 : deriv (mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2) h = 0 := by
          simpa [iteratedDeriv_one] using (hH_van h hh).2 1 (by omega)
        rcases mul_nonpos_iff.1 hwBC0 with ⟨hBp, hCn⟩ | ⟨hBn, hCp⟩
        · linarith [(hmono.1 h (hH_mem h hh)).2 ⟨hBp, hCn⟩]
        · linarith [(hmono.1 h (hH_mem h hh)).1 ⟨hBn, hCp⟩]
      have hsum1 : ∑ h ∈ H, min 3 (wH h) ≤ 1 := by
        rw [Finset.sum_congr rfl hw1, Finset.sum_const, smul_eq_mul, mul_one]; exact hcard
      omega
  · have hBnd2 : 2 ≤ ∑ i ∈ S_bnd, wt i := by
      rw [Finset.not_nonempty_iff_eq_empty.1 hBel1, Finset.sum_empty, add_zero] at hpart; omega
    have hz₀_lt_P : wellZ0 b₀ c₀ s < Real.sqrt (wellPlim b₀ c₀ s c_lim) :=
      (wellZ0_lt_sqrt_wellPlim hval hs hnot_pos).trans
        (half_lt_self (Real.sqrt_pos.2 (well_limit_props hval hs hnav_clim).1))
    obtain ⟨op⟩ := exists_outerPassage hval hs hnav_clim (wellZ0_pos hval hs hnot_pos) hz₀_lt_P
    obtain ⟨r, hr, b₁, hb₁, m_hi, hm_hi_pos, hm_hi_lt, _, _, _, _, hdom_all⟩ :=
      exists_outerDomMem_nhds hval hc0_eq hs hnot_pos (rfl : c_lim = _) op
    have h_e_gt : ∀ᶠ n in atTop, wellZ0 b₀ c₀ s < (wr (τ n)).p_ν ^ (1 / (wellLienard c₀ s hs (p (τ n)) (hk (τ n))).k) :=
      (wellSeq_FParam_and_e_tendsto hval hc0_eq hs hnot_pos (hp.comp hτ_mono.tendsto_atTop)
        (fun n => havail (τ n)) (fun n => hk (τ n)) (fun n => wr (τ n))).2.eventually
        (Ioi_mem_nhds hz₀_lt_P)
    have hB_ev : ∀ᶠ n in atTop, |(wellLienard c₀ s hs (p (τ n)) (hk (τ n))).B| < b₁ := by
      have hB0 := eventually_B_tendsto_zero hval hc0_eq hs hnot_pos (hp.comp hτ_mono.tendsto_atTop)
        (fun n => havail (τ n)) (fun n => hk (τ n)) (fun n => wr (τ n))
        (fun n => (hΓ_orb ⟨0, hk_ne⟩ (τ n)).1) (fun n => (hΓ_orb ⟨0, hk_ne⟩ (τ n)).2)
      filter_upwards [hB0.eventually (Metric.ball_mem_nhds 0 hb₁)] with n hn
      simpa [Metric.mem_ball, Real.dist_eq] using hn
    have get_lem2_BC : ∀ {i_hi : Fin k} (m_seq : ℕ → ℝ)
        (hm_gt : ∀ n, (if (wellLienard c₀ s hs (p (τ n)) (hk (τ n))).d = 0 then 0
          else (wr (τ n)).L ^ (1 / (wellLienard c₀ s hs (p (τ n)) (hk (τ n))).k)) < m_seq n)
        (hm_le : ∀ᶠ n in atTop, m_seq n ≤ (so i_hi n).m) (hm0 : Tendsto m_seq atTop (𝓝 0))
        (hso_m0 : Tendsto (fun n => (so i_hi n).m) atTop (𝓝 0))
        (hL0 : ∀ᶠ n in atTop, L_crit op (wellLienard c₀ s hs (p (τ n)) (hk (τ n))) (m_seq n) = 0),
        False := fun {i_hi} m_seq hm_gt hm_le hm0 hso_m0 hL0 => by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hm0.eventually (Iio_mem_nhds (wellZ0_pos hval hs hnot_pos)))
      let σ : ℕ → ℕ := fun n => n + N
      have hσ_mono : StrictMono σ := fun _ _ h => Nat.add_lt_add_right h N
      have hlem2 := lem_two hval hc0_eq hs hnot_pos ((hp.comp hτ_mono.tendsto_atTop).comp hσ_mono.tendsto_atTop)
        (fun n => havail (τ (σ n))) (fun n => hk (τ (σ n)))
        (fun n => (hΓ_orb i_hi (τ (σ n))).1) (fun n => (hΓ_orb i_hi (τ (σ n))).2)
        (fun n => so i_hi (σ n)) (hso_m0.comp hσ_mono.tendsto_atTop) (rfl : c_lim = _) op
        (fun n => hm_gt (σ n)) (fun n => hN (n + N) (Nat.le_add_left N n))
        (hσ_mono.tendsto_atTop.eventually hm_le) (hm0.comp hσ_mono.tendsto_atTop)
        (hσ_mono.tendsto_atTop.eventually hL0) (fun n => hμ_ne (σ n))
        (hw_tend.comp hσ_mono.tendsto_atTop) hw_ne
        (fun n => hA (σ n)) (fun n => hB (σ n)) (fun n => hC (σ n))
      obtain ⟨n, hn_pos⟩ := hlem2.2.2.2.2.2.1.exists
      exact hn_pos.not_ge (hBC (τ (σ n)))
    rcases finset_mult_ge_two_cases S_bnd wt (fun i _ => hwt_pos i) hBnd2 with
      ⟨i₀, hi₀, hwt2⟩ | ⟨i_a, hi_a, i_b, hi_b, hab⟩
    · have hm0 : Tendsto (fun n => (so i₀ n).m) atTop (𝓝 0) :=
        ((h_so i₀).choose_spec.2.2.2.1 (Finset.mem_filter.1 hi₀).2) ▸ (h_so i₀).choose_spec.1
      have hL0 : ∀ᶠ n in atTop, L_crit op (wellLienard c₀ s hs (p (τ n)) (hk (τ n))) (so i₀ n).m = 0 := by
        filter_upwards [(hp.comp hτ_mono.tendsto_atTop).eventually (Metric.ball_mem_nhds _ hr),
          hB_ev, hm0.eventually (Iio_mem_nhds hm_hi_pos), h_e_gt] with n hnp hnB hmh he_gt
        obtain ⟨ib, _, _, _, _, hdom⟩ := hdom_all (p (τ n)) hnp (havail (τ n)) (hk (τ n)) (wr (τ n)) hnB
        exact (singleOval_delta_bridge op (so i₀ n) ib (so i₀ n).hm_gt_a
          (hmh.trans hm_hi_lt) ((he_gt.trans_eq (so i₀ n).he_eq.symm).trans (so i₀ n).he_lt_n)
          (hdom _ (so i₀ n).hm_gt_a hmh)).2.2.1 ((Nat.cast_le.2 hwt2).trans (hwt_mult i₀ (τ n)))
      exact get_lem2_BC (fun n => (so i₀ n).m) (fun n => (so i₀ n).hm_gt_a)
        (Eventually.of_forall fun _ => le_rfl) hm0 hm0 hL0
    · have hne_m : ∀ n, (so i_a n).m ≠ (so i_b n).m := fun n h =>
        hΓ_inj (τ n) i_a i_b hab (singleOval_m_inj (so i_a n) (so i_b n) h)
      have h_ex_lt : (∃ᶠ n in atTop, (so i_a n).m < (so i_b n).m) ∨
          (∃ᶠ n in atTop, (so i_b n).m < (so i_a n).m) := by
        by_cases h : ∃ᶠ n in atTop, (so i_a n).m < (so i_b n).m
        · exact Or.inl h
        · right; rw [Filter.not_frequently] at h
          exact h.frequently.mono fun n hn => lt_of_le_of_ne (not_lt.1 hn) (hne_m n).symm
      have pick_ab : ∀ {i_lo i_hi : Fin k}, i_lo ∈ S_bnd → i_hi ∈ S_bnd →
          (∃ᶠ n in atTop, (so i_lo n).m < (so i_hi n).m) → False :=
        fun {i_lo i_hi} hlo_b hhi_b hfreq_lt => by
          obtain ⟨η, hη_mono, hη_lt⟩ := freq_subseq_plane hfreq_lt
          have hlo0 : Tendsto (fun n => (so i_lo (η n)).m) atTop (𝓝 0) := by
            have hm_lo0 : m_lim i_lo = 0 := (h_so i_lo).choose_spec.2.2.2.1 (Finset.mem_filter.1 hlo_b).2
            exact (by simpa [hm_lo0] using (h_so i_lo).choose_spec.1 :
              Tendsto (fun n => (so i_lo n).m) atTop (𝓝 0)).comp hη_mono.tendsto_atTop
          have hhi0 : Tendsto (fun n => (so i_hi (η n)).m) atTop (𝓝 0) := by
            have hm_hi0 : m_lim i_hi = 0 := (h_so i_hi).choose_spec.2.2.2.1 (Finset.mem_filter.1 hhi_b).2
            exact (by simpa [hm_hi0] using (h_so i_hi).choose_spec.1 :
              Tendsto (fun n => (so i_hi n).m) atTop (𝓝 0)).comp hη_mono.tendsto_atTop
          have hstar_ex : ∀ᶠ n in atTop, ∃ m_star ∈ Set.Ioo (so i_lo (η n)).m (so i_hi (η n)).m,
              L_crit op (wellLienard c₀ s hs (p (τ (η n))) (hk (τ (η n)))) m_star = 0 := by
            filter_upwards [hη_mono.tendsto_atTop.eventually ((hp.comp hτ_mono.tendsto_atTop).eventually
                (Metric.ball_mem_nhds _ hr)), hη_mono.tendsto_atTop.eventually hB_ev,
              hhi0.eventually (Iio_mem_nhds hm_hi_pos), hη_mono.tendsto_atTop.eventually h_e_gt] with
              n hnp hnB hmh he_gt
            obtain ⟨ib, _, _, _, _, hdom⟩ :=
              hdom_all (p (τ (η n))) hnp (havail (τ (η n))) (hk (τ (η n))) (wr (τ (η n))) hnB
            have hΔ_lo := (singleOval_delta_bridge op (so i_lo (η n)) ib (so i_lo (η n)).hm_gt_a
              (((hη_lt n).trans hmh).trans hm_hi_lt)
              ((he_gt.trans_eq (so i_lo (η n)).he_eq.symm).trans (so i_lo (η n)).he_lt_n)
              (hdom _ (so i_lo (η n)).hm_gt_a ((hη_lt n).trans hmh))).1
            have hΔ_hi := (singleOval_delta_bridge op (so i_hi (η n)) ib (so i_hi (η n)).hm_gt_a
              (hmh.trans hm_hi_lt)
              ((he_gt.trans_eq (so i_hi (η n)).he_eq.symm).trans (so i_hi (η n)).he_lt_n)
              (hdom _ (so i_hi (η n)).hm_gt_a hmh)).1
            exact exists_L_crit_zero_between op ib (so i_lo (η n)).hm_gt_a (hη_lt n) (hmh.trans hm_hi_lt)
              (fun x hx => hdom x ((so i_lo (η n)).hm_gt_a.trans_le hx.1) (hx.2.trans_lt hmh)) hΔ_lo hΔ_hi
          obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
            (hstar_ex.and (hhi0.eventually (Iio_mem_nhds (wellZ0_pos hval hs hnot_pos))))
          let σ : ℕ → ℕ := fun n => η (n + N)
          have hσ_mono : StrictMono σ := hη_mono.comp fun _ _ h => Nat.add_lt_add_right h N
          let m_star : ℕ → ℝ := fun n => (hN (n + N) (Nat.le_add_left N n)).1.choose
          have hm_st_mem : ∀ n, m_star n ∈ Set.Ioo (so i_lo (σ n)).m (so i_hi (σ n)).m ∧
              L_crit op (wellLienard c₀ s hs (p (τ (σ n))) (hk (τ (σ n)))) (m_star n) = 0 :=
            fun n => (hN (n + N) (Nat.le_add_left N n)).1.choose_spec
          have hm_st0 : Tendsto m_star atTop (𝓝 0) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le'
              (hlo0.comp (tendsto_add_atTop_nat N))
              (hhi0.comp (tendsto_add_atTop_nat N))
              (Eventually.of_forall fun n => (hm_st_mem n).1.1.le)
              (Eventually.of_forall fun n => (hm_st_mem n).1.2.le)
          have hlem2 := lem_two hval hc0_eq hs hnot_pos ((hp.comp hτ_mono.tendsto_atTop).comp hσ_mono.tendsto_atTop)
            (fun n => havail (τ (σ n))) (fun n => hk (τ (σ n)))
            (fun n => (hΓ_orb i_hi (τ (σ n))).1) (fun n => (hΓ_orb i_hi (τ (σ n))).2)
            (fun n => so i_hi (σ n)) (hhi0.comp (tendsto_add_atTop_nat N))
            (rfl : c_lim = _) op (fun n => (so i_lo (σ n)).hm_gt_a.trans (hm_st_mem n).1.1)
            (fun n => (hm_st_mem n).1.2.trans (hN (n + N) (Nat.le_add_left N n)).2)
            (Eventually.of_forall fun n => (hm_st_mem n).1.2.le) hm_st0
            (Eventually.of_forall fun n => (hm_st_mem n).2)
            (fun n => hμ_ne (σ n)) (hw_tend.comp hσ_mono.tendsto_atTop) hw_ne
            (fun n => hA (σ n)) (fun n => hB (σ n)) (fun n => hC (σ n))
          obtain ⟨n, hn_pos⟩ := hlem2.2.2.2.2.2.1.exists
          exact hn_pos.not_ge (hBC (τ (σ n)))
      rcases h_ex_lt with h1 | h2
      · exact pick_ab hi_a hi_b h1
      · exact pick_ab hi_b hi_a h2

theorem single_well_BC_nonpos_at_most_one {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀)) :
    ∃ r > (0 : ℝ), ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
      ¬ isUnavailableSide b₀ c₀ s p.c →
      ¬ (p.α = 0 ∧ p.β = 0 ∧ (2 - p.k) * p.d = 0) →
      (s * p.β) * ((2 - p.k) * (s * p.d)) ≤ 0 →
      ∀ S : Finset (Set (ℝ × ℝ)),
        (∀ Γ ∈ S, IsPeriodicOrbit (normalField p) Γ ∧ ∀ q ∈ Γ, 0 < s * q.1) →
        ∑ Γ ∈ S, limitCycleMultiplicity (normalField p) Γ ≤ 1 := by
  by_contra hnot
  obtain ⟨p, S, hk, wr, hp_tend, havail, hBC_raw, hG_ne, hS_orb, hS_sum⟩ :=
    seq_normalParams_from_not_at_most_two hval hc0_eq hs hnot_pos
      (P_extra := fun p => (s * p.β) * ((2 - p.k) * (s * p.d)) ≤ 0)
      (M := 2) (by decide) (by decide)
      (fun ⟨r, hr, hp⟩ => hnot ⟨r, hr, fun p h1 h2 h3 h4 => hp p h1 h2 h4 h3⟩)
  have hBC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B * (wellLienard c₀ s hs (p n) (hk n)).C ≤ 0 := fun n => by
    let lp := wellLienard c₀ s hs (p n) (hk n)
    have hid : lp.B * lp.C = lp.δ ^ 2 * ((s * (p n).β) * ((2 - (p n).k) * (s * (p n).d))) := by
      dsimp [lp, wellLienard, LienardParams.B, LienardParams.C, LienardParams.D]
      have hne : wellDelta c₀ s (p n) ≠ 0 := (wellDelta_pos c₀ s (p n)).ne'
      field_simp [hne]
    rw [hid]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hBC_raw n)
  let mult : ℕ → Set (ℝ × ℝ) → ℕ := fun n Γ =>
    (min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) Γ)).toNat
  have hmult_pos : ∀ n, ∀ Γ ∈ S n, 1 ≤ mult n Γ := fun n Γ hΓ => by
    have h1 := one_le_limitCycleMultiplicity (hS_orb n Γ hΓ).1
    by_contra h0
    have hne : min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) Γ) ≠ ⊤ :=
      ((min_le_left _ _).trans_lt (ENat.natCast_lt_top 3)).ne
    have h0' : mult n Γ = 0 := by omega
    have : min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) Γ) = 0 := by
      dsimp [mult] at h0'; rw [← ENat.natCast_toNat hne, h0']; simp
    exact absurd ((le_min (by norm_num) h1).trans_eq this) (by norm_num)
  have hmult_le : ∀ n Γ {k : ℕ}, k ≤ mult n Γ → (k : ℕ∞) ≤ limitCycleMultiplicity (normalField (p n)) Γ :=
    fun n Γ {k} hle => by
      have hne : min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) Γ) ≠ ⊤ :=
        ((min_le_left _ _).trans_lt (ENat.natCast_lt_top 3)).ne
      have hk1 : (k : ℕ∞) ≤ min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) Γ) := by
        rw [← ENat.natCast_toNat hne]; exact Nat.cast_le.2 hle
      exact hk1.trans (min_le_right _ _)
  let C1 := fun n => ∃ Γ ∈ S n, 2 ≤ mult n Γ
  let C2 := fun n => ∃ Γ₁ ∈ S n, ∃ Γ₂ ∈ S n, Γ₁ ≠ Γ₂
  have hcases : ∀ n, C1 n ∨ C2 n := fun n =>
    finset_mult_ge_two_cases (S n) (mult n) (hmult_pos n) (hS_sum n)
  by_cases hC1 : ∃ᶠ n in atTop, C1 n
  · obtain ⟨φ, hφ_mono, hφ⟩ := freq_subseq_plane hC1
    exact bc_nonpos_tuple_contradiction hval hc0_eq hs hnot_pos (hp_tend.comp hφ_mono.tendsto_atTop)
      (fun m => havail (φ m)) (fun m => hk (φ m)) (fun m => wr (φ m)) (fun m => hBC (φ m))
      (fun m => hG_ne (φ m)) Nat.one_pos (fun _ m => (hφ m).choose)
      (fun _ m => hS_orb (φ m) _ (hφ m).choose_spec.1)
      (fun _ i j hij => absurd (Fin.ext (by omega : i.1 = j.1)) hij)
      (fun _ => 2) (fun _ => by omega) (fun _ => by omega)
      (fun _ m => hmult_le _ _ (hφ m).choose_spec.2) (by decide)
  · have hC2 : ∃ᶠ n in atTop, C2 n := by
      rw [Filter.not_frequently] at hC1; exact hC1.frequently.mono fun n h1 => (hcases n).resolve_left h1
    obtain ⟨φ, hφ_mono, hφ⟩ := freq_subseq_plane hC2
    exact bc_nonpos_tuple_contradiction hval hc0_eq hs hnot_pos (hp_tend.comp hφ_mono.tendsto_atTop)
      (fun m => havail (φ m)) (fun m => hk (φ m)) (fun m => wr (φ m)) (fun m => hBC (φ m))
      (fun m => hG_ne (φ m)) (by decide : 0 < 2)
      (fun i m => if i = 0 then (hφ m).choose else (hφ m).choose_spec.2.choose)
      (fun i m => by fin_cases i; exact hS_orb (φ m) _ (hφ m).choose_spec.1; exact hS_orb (φ m) _ (hφ m).choose_spec.2.choose_spec.1)
      (fun m i j hij => by
        fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, ne_eq, not_true_eq_false] at hij ⊢
        exacts [(hφ m).choose_spec.2.choose_spec.2, (hφ m).choose_spec.2.choose_spec.2.symm])
      (fun _ => 1) (fun _ => le_rfl) (fun _ => by omega)
      (fun i m => by
        fin_cases i <;> exact one_le_limitCycleMultiplicity (by
          first
          | exact (hS_orb (φ m) _ (hφ m).choose_spec.1).1
          | exact (hS_orb (φ m) _ (hφ m).choose_spec.2.choose_spec.1).1))
      (by decide)

private lemma single_well_BC_nonpos_stability_sign {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    (wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n)))
    (hG_ne : ∀ n, ¬ ((wellLienard c₀ s hs (p n) (hk n)).A = 0 ∧
      (wellLienard c₀ s hs (p n) (hk n)).B = 0 ∧
      (wellLienard c₀ s hs (p n) (hk n)).C = 0))
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n) ∧ ∀ q ∈ Γ n, 0 < s * q.1)
    {att : Bool}
    (hsign : ∀ n, if att then 0 ≤ (wellLienard c₀ s hs (p n) (hk n)).B ∧
        (wellLienard c₀ s hs (p n) (hk n)).C ≤ 0
      else (wellLienard c₀ s hs (p n) (hk n)).B ≤ 0 ∧
        0 ≤ (wellLienard c₀ s hs (p n) (hk n)).C)
    (hfail : ∀ n, if att then ¬ IsAttracting (normalField (p n)) (Γ n)
      else ¬ IsRepelling (normalField (p n)) (Γ n)) : False := by
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  obtain ⟨τ, μ, w, w₀, m_lim, hτ_mono, hμ_pos, hμ_tend, hw_tend, hw_ne, hA, hB, hC, h_so⟩ :=
    extract_convergent_tuple hval hc0_eq hs hnot_pos hp havail hk wr hG_ne Nat.one_pos
      (fun _ n => Γ n) (fun _ n => hΓ n)
  let so : ∀ n, SingleOval (wellLienard c₀ s hs (p (τ n)) (hk (τ n))) (wr (τ n)) (Γ (τ n)) :=
    (h_so 0).choose
  have hso_spec := (h_so 0).choose_spec
  have hμ_ne : ∀ n, μ n ≠ 0 := fun n => (hμ_pos n).ne'
  have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩; exact hnot_pos ⟨rfl, hc⟩; simp [c_lim, hc0] at hc_nn; linarith
  have hBC_ev : ∀ n, (wellLienard c₀ s hs (p (τ n)) (hk (τ n))).B *
      (wellLienard c₀ s hs (p (τ n)) (hk (τ n))).C ≤ 0 := fun n => by
    have h := hsign (τ n)
    cases att
    · exact mul_nonpos_of_nonpos_of_nonneg h.1 h.2
    · exact mul_nonpos_of_nonneg_of_nonpos h.1 h.2
  rcases eq_or_lt_of_le hso_spec.2.1.1 with hm0_eq | hm_pos
  · have hm0 : Tendsto (fun n => (so n).m) atTop (𝓝 0) := hm0_eq ▸ hso_spec.1
    have hstab := boundary_stability_sign_of_BC_nonpos hval hc0_eq hs hnot_pos
      (hp.comp hτ_mono.tendsto_atTop) (fun n => havail (τ n)) (fun n => hk (τ n))
      (fun n => (hΓ (τ n)).1) (fun n => (hΓ (τ n)).2) so hm0 hBC_ev (fun n => hG_ne (τ n))
    obtain ⟨n, hn⟩ := hstab.exists
    have hs_n := hsign (τ n)
    have hf_n := hfail (τ n)
    cases att
    · exact hf_n (hn.2 hs_n)
    · exact hf_n (hn.1 hs_n)
  · have hm_ne0 : m_lim 0 ≠ 0 := hm_pos.ne'
    have h_bel : wellV0 b₀ c₀ s c_lim (m_lim 0 ^ 2) < 0 :=
      lt_of_le_of_ne hso_spec.2.2.1.2 fun h0 => hm_ne0 (hso_spec.2.2.2.1 h0)
    obtain ⟨H1, wH1, hH1_mem, hH1_van, hH1_sum, hH1_eq⟩ := below_group_mult hval hc0_eq hs hnot_pos
      (hp.comp hτ_mono.tendsto_atTop) (fun n => havail (τ n)) (fun n => hk (τ n))
      (fun n => wr (τ n)) hμ_tend hμ_ne hw_tend hA hB hC ({0} : Finset (Fin 1))
      (fun _ n => Γ (τ n)) (fun _ n => hΓ (τ n)) (fun _ i j hij => absurd (Fin.ext (by omega)) hij)
      (fun _ => so) (fun _ => 1) (fun _ => le_rfl) (fun _ => by decide)
      (fun _ n => one_le_limitCycleMultiplicity (hΓ (τ n)).1) (fun _ => hso_spec.1)
      (fun i _ => (Fin.eq_zero i).symm ▸ h_bel)
      (by decide : 1 ≤ 3) (by simp)
    obtain ⟨h₀, hh₀, _⟩ : ∃ h ∈ H1, True := by
      by_contra hem; push Not at hem
      have hE : H1 = ∅ := Finset.eq_empty_iff_forall_notMem.2 hem
      rw [hE, Finset.sum_empty] at hH1_sum; omega
    have hm0 : mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2 h₀ = 0 := by
      simpa using (hH1_van h₀ hh₀).2 0 (hH1_van h₀ hh₀).1
    have hwBC0 : w₀.2.1 * w₀.2.2 ≤ 0 := by
      have hwn : ∀ n, (w n).2.1 * (w n).2.2 ≤ 0 := fun n => by
        have h1 := hBC_ev n; rw [hB n, hC n] at h1
        by_contra hgt
        exact absurd h1 (not_le.2 ((mul_pos (sq_pos_of_ne_zero (hμ_ne n)) (not_le.1 hgt)).trans_eq (by ring)))
      exact le_of_tendsto (((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hw_tend).mul
        ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hw_tend)) (Eventually.of_forall hwn)
    have hwBC_ne : w₀.2.1 ≠ 0 ∨ w₀.2.2 ≠ 0 := by
      by_contra h0; push Not at h0
      simp only [mRatio, h0.1, h0.2, zero_mul, add_zero] at hm0
      rcases hw_ne with h | h | h; exact h hm0; exact h h0.1; exact h h0.2
    obtain ⟨U_fp, U_w, r_μ, r_u, δ_e, hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, hδ_e, hsign_bb⟩ :=
      below_boundary_stability_sign_of_BC_nonpos hval hs hnav_clim w₀ hwBC0 hwBC_ne (hH1_mem h₀ hh₀) hm0
    have hve := singleOval_v_e_tendsto hval hc0_eq hs hnot_pos (hp.comp hτ_mono.tendsto_atTop)
      (fun n => havail (τ n)) (fun n => hk (τ n))
      (fun n => (hΓ (τ n)).1) (fun n => (hΓ (τ n)).2) so hso_spec.1
    have hfp_e := wellSeq_FParam_and_e_tendsto hval hc0_eq hs hnot_pos (hp.comp hτ_mono.tendsto_atTop)
      (fun n => havail (τ n)) (fun n => hk (τ n)) (fun n => wr (τ n))
    have hh₀_eq : h₀ = wellV0 b₀ c₀ s c_lim (m_lim 0 ^ 2) := by
      have hh₀' := hh₀
      rw [hH1_eq] at hh₀'
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hh₀'
      rfl
    let u₀ := Real.sqrt (h₀ - wellHctr b₀ c₀ s c_lim)
    have hu_t : Tendsto (fun n => (so n).v_pos (so n).e) atTop (𝓝 u₀) := by
      simpa [u₀, hh₀_eq] using hve.2.2.2.2.1
    have hneg_t : Tendsto (fun n => -(so n).v_neg (so n).e) atTop (𝓝 (-u₀)) := by
      simpa [u₀, hh₀_eq] using hve.2.2.2.2.2.neg
    have h_ev := (hfp_e.1.eventually (hU_fp.mem_nhds hfp₀)).and
      ((hw_tend.eventually (hU_w.mem_nhds hw₀)).and
      ((hμ_tend.eventually (Metric.ball_mem_nhds 0 hr_μ)).and
      ((hfp_e.2.eventually (Metric.ball_mem_nhds _ hδ_e)).and
      ((hu_t.eventually (Metric.ball_mem_nhds u₀ hr_u)).and
      (hneg_t.eventually (Metric.ball_mem_nhds (-u₀) hr_u))))))
    obtain ⟨n, hn_fp, hn_w, hn_μ, hn_e, hn_up, hn_un⟩ := h_ev.exists
    have hneg_cond : u₀ = 0 → -(so n).v_neg (so n).e ∈ Metric.ball 0 r_u := fun hu0 => by
      simpa [hu0] using hn_un
    have hres := hsign_bb (wellLienard c₀ s hs (p (τ n)) (hk (τ n))) (wr (τ n)) (so n) (w n) (μ n)
      hn_fp hn_w hn_μ (hμ_pos n) (hA n) (hB n) (hC n) hn_e hn_up hneg_cond
    have hwB_t : Tendsto (fun n => (w n).2.1) atTop (𝓝 w₀.2.1) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hw_tend
    have hwC_t : Tendsto (fun n => (w n).2.2) atTop (𝓝 w₀.2.2) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hw_tend
    cases att
    · have hwBn : w₀.2.1 ≤ 0 := le_of_tendsto hwB_t (Eventually.of_forall fun k => by
        have hBk := (hsign (τ k)).1; rw [hB k] at hBk
        exact nonpos_of_mul_nonpos_right hBk (hμ_pos k))
      have hwCp : 0 ≤ w₀.2.2 := ge_of_tendsto hwC_t (Eventually.of_forall fun k => by
        have hCk := (hsign (τ k)).2; rw [hC k] at hCk
        exact nonneg_of_mul_nonneg_right hCk (hμ_pos k))
      exact hfail (τ n) (hres.2 ⟨hwBn, hwCp⟩)
    · have hwBp : 0 ≤ w₀.2.1 := ge_of_tendsto hwB_t (Eventually.of_forall fun k => by
        have hBk := (hsign (τ k)).1; rw [hB k] at hBk
        exact nonneg_of_mul_nonneg_right hBk (hμ_pos k))
      have hwCn : w₀.2.2 ≤ 0 := le_of_tendsto hwC_t (Eventually.of_forall fun k => by
        have hCk := (hsign (τ k)).2; rw [hC k] at hCk
        exact nonpos_of_mul_nonpos_right hCk (hμ_pos k))
      exact hfail (τ n) (hres.1 ⟨hwBp, hwCn⟩)

theorem single_well_BC_nonpos_stability {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀)) :
    ∃ r > (0 : ℝ), ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
      ¬ isUnavailableSide b₀ c₀ s p.c →
      ¬ (p.α = 0 ∧ p.β = 0 ∧ (2 - p.k) * p.d = 0) →
      (s * p.β) * ((2 - p.k) * (s * p.d)) ≤ 0 →
      ∀ Γ : Set (ℝ × ℝ), IsPeriodicOrbit (normalField p) Γ → (∀ q ∈ Γ, 0 < s * q.1) →
        (0 ≤ s * p.β ∧ (2 - p.k) * (s * p.d) ≤ 0 → IsAttracting (normalField p) Γ) ∧
        (s * p.β ≤ 0 ∧ 0 ≤ (2 - p.k) * (s * p.d) → IsRepelling (normalField p) Γ) := by
  by_contra hnot
  push Not at hnot
  let p₀ : NormalParams := ⟨2, 1, b₀, c₀, 0, 0, 0⟩
  have hseq : ∀ n : ℕ, ∃ p : NormalParams, ∃ Γ : Set (ℝ × ℝ),
      dist p p₀ < 1 / (n + 1 : ℝ) ∧ ¬ isUnavailableSide b₀ c₀ s p.c ∧
      ¬ (p.α = 0 ∧ p.β = 0 ∧ (2 - p.k) * p.d = 0) ∧
      IsPeriodicOrbit (normalField p) Γ ∧ (∀ q ∈ Γ, 0 < s * q.1) ∧
      ((0 ≤ s * p.β ∧ (2 - p.k) * (s * p.d) ≤ 0 ∧ ¬ IsAttracting (normalField p) Γ) ∨
       (s * p.β ≤ 0 ∧ 0 ≤ (2 - p.k) * (s * p.d) ∧ ¬ IsRepelling (normalField p) Γ)) := fun n => by
    obtain ⟨p, hp, hav, hG, _, Γ, hΓ, hside, hbad⟩ := hnot (1 / (n + 1 : ℝ)) (by positivity)
    refine ⟨p, Γ, hp, hav, fun ⟨ha, hb, hc⟩ => hG ha hb hc, hΓ, hside, ?_⟩
    by_cases h : 0 ≤ s * p.β ∧ (2 - p.k) * (s * p.d) ≤ 0
    · by_cases hA : IsAttracting (normalField p) Γ
      · exact Or.inr (let ⟨h2, hR⟩ := hbad fun _ => hA; ⟨h2.1, h2.2, hR⟩)
      · exact Or.inl ⟨h.1, h.2, hA⟩
    · have ⟨h2, hR⟩ := hbad fun h1 => absurd h1 h
      exact Or.inr ⟨h2.1, h2.2, hR⟩
  let p_raw := fun n => (hseq n).choose
  let Γ_raw := fun n => (hseq n).choose_spec.choose
  have hsp : ∀ n, dist (p_raw n) p₀ < 1 / (n + 1 : ℝ) ∧ ¬ isUnavailableSide b₀ c₀ s (p_raw n).c ∧
      ¬ ((p_raw n).α = 0 ∧ (p_raw n).β = 0 ∧ (2 - (p_raw n).k) * (p_raw n).d = 0) ∧
      IsPeriodicOrbit (normalField (p_raw n)) (Γ_raw n) ∧ (∀ q ∈ Γ_raw n, 0 < s * q.1) ∧
      ((0 ≤ s * (p_raw n).β ∧ (2 - (p_raw n).k) * (s * (p_raw n).d) ≤ 0 ∧ ¬ IsAttracting (normalField (p_raw n)) (Γ_raw n)) ∨
       (s * (p_raw n).β ≤ 0 ∧ 0 ≤ (2 - (p_raw n).k) * (s * (p_raw n).d) ∧ ¬ IsRepelling (normalField (p_raw n)) (Γ_raw n))) :=
    fun n => (hseq n).choose_spec.choose_spec
  have hp_raw : Tendsto p_raw atTop (𝓝 p₀) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn => (hsp n).1.trans_le (le_trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hn)) hN.le)⟩
  obtain ⟨r_wr, hr_wr, h_wr⟩ := available_well_root_structure hval hc0_eq hs hnot_pos zero_lt_one
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (hp_raw.eventually (Metric.ball_mem_nhds p₀ hr_wr))
  let p : ℕ → NormalParams := fun n => p_raw (n + N0)
  let Γ : ℕ → Set (ℝ × ℝ) := fun n => Γ_raw (n + N0)
  have hk_wr : ∀ n, ∃ hk : 0 < (p n).k, Nonempty (WellRootData (wellLienard c₀ s hs (p n) hk)) := fun n => by
    obtain ⟨hk, wr, _⟩ := h_wr (p n) (hN0 (n + N0) (Nat.le_add_left N0 n)) (hsp (n + N0)).2.1
    exact ⟨hk, ⟨wr⟩⟩
  let hk : ∀ n, 0 < (p n).k := fun n => (hk_wr n).choose
  let wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n)) := fun n => (hk_wr n).choose_spec.some
  have hp : Tendsto p atTop (𝓝 p₀) := hp_raw.comp (tendsto_add_atTop_nat N0)
  have hG_ne : ∀ n, ¬ ((wellLienard c₀ s hs (p n) (hk n)).A = 0 ∧
      (wellLienard c₀ s hs (p n) (hk n)).B = 0 ∧ (wellLienard c₀ s hs (p n) (hk n)).C = 0) :=
    fun n ⟨hA0, hB0, hC0⟩ => by
      let lp := wellLienard c₀ s hs (p n) (hk n)
      apply (hsp (n + N0)).2.2.1
      have hα : (p n).α = 0 := (mul_eq_zero.1 hA0).resolve_left lp.hδ_pos.ne'
      have hβ : (p n).β = 0 := (mul_eq_zero.1 ((div_eq_zero_iff.1 hB0).resolve_right lp.hδ_pos.ne')).resolve_left lp.hs_ne
      have h2kd : (2 - (p n).k) * (p n).d = 0 := by
        have hmul : (s * wellDelta c₀ s (p n) ^ 3) * ((2 - (p n).k) * (p n).d) = 0 := by
          have hC0' : (wellLienard c₀ s hs (p n) (hk n)).C = 0 := hC0
          dsimp [wellLienard, LienardParams.C, LienardParams.D] at hC0'
          linarith
        exact (mul_eq_zero.1 hmul).resolve_left (mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num)
          (pow_ne_zero 3 (wellDelta_pos c₀ s (p n)).ne'))
      exact ⟨hα, hβ, h2kd⟩
  let P_att := fun n => 0 ≤ s * (p n).β ∧ (2 - (p n).k) * (s * (p n).d) ≤ 0 ∧ ¬ IsAttracting (normalField (p n)) (Γ n)
  let P_rep := fun n => s * (p n).β ≤ 0 ∧ 0 ≤ (2 - (p n).k) * (s * (p n).d) ∧ ¬ IsRepelling (normalField (p n)) (Γ n)
  have hB_id : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = (s * (p n).β) / (wellLienard c₀ s hs (p n) (hk n)).δ :=
    fun _ => rfl
  have hC_id : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C =
      (wellLienard c₀ s hs (p n) (hk n)).δ ^ 3 * ((2 - (p n).k) * (s * (p n).d)) := fun n => by
    dsimp [wellLienard, LienardParams.C, LienardParams.D]; ring
  by_cases hAtt : ∃ᶠ n in atTop, P_att n
  · obtain ⟨φ, hφ_mono, hφ⟩ := freq_subseq_plane hAtt
    exact single_well_BC_nonpos_stability_sign hval hc0_eq hs hnot_pos
      (hp.comp hφ_mono.tendsto_atTop : Tendsto (fun m => p (φ m)) atTop (𝓝 p₀))
      (fun m => (hsp (φ m + N0)).2.1) (fun m => hk (φ m)) (fun m => wr (φ m)) (fun m => hG_ne (φ m))
      (fun m => ⟨(hsp (φ m + N0)).2.2.2.1, (hsp (φ m + N0)).2.2.2.2.1⟩) (att := true)
      (fun m => ⟨by dsimp only [Function.comp_apply]; rw [hB_id]; exact div_nonneg (hφ m).1 (wellLienard c₀ s hs (p (φ m)) (hk (φ m))).hδ_pos.le,
        by dsimp only [Function.comp_apply]; rw [hC_id]; exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (wellLienard c₀ s hs (p (φ m)) (hk (φ m))).hδ_pos.le 3) (hφ m).2.1⟩)
      (fun m => (hφ m).2.2)
  · have hRep : ∃ᶠ n in atTop, P_rep n := by
      rw [Filter.not_frequently] at hAtt
      exact hAtt.frequently.mono fun n hn => (hsp (n + N0)).2.2.2.2.2.resolve_left hn
    obtain ⟨φ, hφ_mono, hφ⟩ := freq_subseq_plane hRep
    exact single_well_BC_nonpos_stability_sign hval hc0_eq hs hnot_pos
      (hp.comp hφ_mono.tendsto_atTop : Tendsto (fun m => p (φ m)) atTop (𝓝 p₀))
      (fun m => (hsp (φ m + N0)).2.1) (fun m => hk (φ m)) (fun m => wr (φ m)) (fun m => hG_ne (φ m))
      (fun m => ⟨(hsp (φ m + N0)).2.2.2.1, (hsp (φ m + N0)).2.2.2.2.1⟩) (att := false)
      (fun m => ⟨by dsimp only [Function.comp_apply]; rw [hB_id]; exact div_nonpos_of_nonpos_of_nonneg (hφ m).1 (wellLienard c₀ s hs (p (φ m)) (hk (φ m))).hδ_pos.le,
        by dsimp only [Function.comp_apply]; rw [hC_id]; exact mul_nonneg (pow_nonneg (wellLienard c₀ s hs (p (φ m)) (hk (φ m))).hδ_pos.le 3) (hφ m).2.1⟩)
      (fun m => (hφ m).2.2)

end SingleWellBounds

section NestedPairStability

/-! ## 3. Opposite Stability for Two Same-Side Periodic Orbits (`prop:nested` / two-cycle sign) -/

private lemma opposite_stability_of_mul_neg {X : QuadField} {Γ₁ Γ₂ : Set (ℝ × ℝ)}
    (hpos₁ : 0 < floquetMultiplier X Γ₁) (hpos₂ : 0 < floquetMultiplier X Γ₂)
    (hmul : (floquetMultiplier X Γ₁ - 1) * (floquetMultiplier X Γ₂ - 1) < 0) :
    (IsAttracting X Γ₁ ∧ IsRepelling X Γ₂) ∨ (IsRepelling X Γ₁ ∧ IsAttracting X Γ₂) := by
  rcases mul_neg_iff.1 hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; exact ⟨by dsimp [IsRepelling]; linarith, ⟨hpos₂, by linarith⟩⟩
  · left; exact ⟨⟨hpos₁, by linarith⟩, by dsimp [IsRepelling]; linarith⟩

private lemma singleOval_v_pos_eq_of_mem {lp : LienardParams} {wr : WellRootData lp}
    {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ) {u : ℝ} (hu_pos : 0 < u)
    (hmem : lp.fromLienard (so.e, u) ∈ Γ) : so.v_pos so.e = u := by
  have hmem' : lp.fromLienard (so.e, u) ∈ Set.range so.γ := so.hγ_range ▸ hmem
  rcases hmem' with ⟨t_0, ht_0⟩
  have hTL_pos : 0 < so.T_L := lt_trans so.ht_max_Ioo.1 so.ht_max_Ioo.2
  let k_int : ℤ := ⌊(t_0 / lp.δ) / so.T_L⌋
  let τ : ℝ := t_0 / lp.δ - (k_int : ℝ) * so.T_L
  have hτ_mem : τ ∈ Set.Icc 0 so.T_L := by
    have hfl := Int.fract_nonneg ((t_0 / lp.δ) / so.T_L)
    have hfl1 := Int.fract_lt_one ((t_0 / lp.δ) / so.T_L)
    have h_eq : τ = Int.fract ((t_0 / lp.δ) / so.T_L) * so.T_L := by
      rw [Int.fract]; dsimp only [τ, k_int]; field_simp [hTL_pos.ne']
    rw [h_eq]; exact ⟨mul_nonneg hfl hTL_pos.le, mul_le_of_le_one_left hTL_pos.le hfl1.le⟩
  have hper_int : so.γ (lp.δ * τ) = so.γ t_0 := by
    have harg : lp.δ * τ = t_0 + ((-k_int : ℤ) : ℝ) * (lp.δ * so.T_L) := by
      dsimp only [τ]; push_cast; field_simp [lp.hδ_pos.ne']; ring
    rw [harg]; exact (Function.Periodic.int_mul so.hγ_per (-k_int)) t_0
  have hw_τ : so.w τ = (so.e, u) := by
    have he_pos : 0 < so.e := so.hm_pos.trans so.hm_lt_e
    rw [so.hw_def, hper_int, ht_0, lp.toLienard_fromLienard (by simpa using he_pos)]
  by_cases hτ_top : τ ≤ so.t_max
  · have ht_top := so.hw_graph_top τ ⟨hτ_mem.1, hτ_top⟩
    rw [hw_τ] at ht_top
    exact ((congrArg Prod.snd ht_top).trans (by rw [congrArg Prod.fst ht_top])).symm
  · push Not at hτ_top; exfalso
    rcases lt_or_eq_of_le hτ_mem.2 with hτ_lt | hτ_eq
    · have hneg := so.hv_neg_bot τ ⟨hτ_top, hτ_lt⟩; rw [hw_τ] at hneg; linarith
    · have hper0 := so.hw_per 0; rw [zero_add, so.hw0] at hper0
      rw [hτ_eq, hper0] at hw_τ
      linarith [congrArg Prod.snd hw_τ]

private lemma fixedPoint_to_periodicOrbit_on_side {lp : LienardParams} {w : ℝ × ℝ × ℝ} {μ T e_ctr u : ℝ}
    (hA : lp.A = μ * w.1) (hB : lp.B = μ * w.2.1) (hC : lp.C = μ * w.2.2)
    (hT_pos : 0 < T) (he_pos : 0 < e_ctr) (hu_pos : 0 < u)
    {w_sol : ℝ → ℝ × ℝ}
    (hode : ∀ t ∈ Set.Icc 0 T, HasDerivAt w_sol (lienardRHS ((lpToFParam lp, w, μ), w_sol t)) t ∧ 0 < (w_sol t).1)
    (hw0 : w_sol 0 = (e_ctr, u)) (hwT : w_sol T = (e_ctr, u))
    (hcross : ∀ t ∈ Set.Ioo 0 T, (w_sol t).1 = e_ctr → (w_sol t).2 < 0) :
    ∃ Γ : Set (ℝ × ℝ), IsPeriodicOrbit (normalField lp.toNormalParams) Γ ∧
      (∀ q ∈ Γ, 0 < lp.s * q.1) ∧ lp.fromLienard (e_ctr, u) ∈ Γ := by
  let fp := lpToFParam lp
  have hRHS_eq : ∀ y : ℝ × ℝ, lienardRHS ((fp, w, μ), y) = (y.2, lp.F y.1 + lp.G y.1 * y.2) := fun y => by
    have hlp := lpToFParam_eq lp w μ hA hB hC y.1
    change (y.2, F_fam fp y.1 + G_fam (fp 0) w μ y.1 * y.2) = _
    rw [hlp.2.1, hlp.2.2]
  let γ_s : ℝ → ℝ × ℝ := fun t => lp.fromLienard (w_sol (t / lp.δ))
  have hT_norm_pos : 0 < lp.δ * T := mul_pos lp.hδ_pos hT_pos
  let p₀ := lp.fromLienard (e_ctr, 2 * u / 3)
  let n : ℝ × ℝ := (0, 1 / (e_ctr * lp.δ))
  have hn_ne : n ≠ 0 := fun h => absurd (congrArg Prod.snd h).symm
    (ne_of_lt (one_div_pos.2 (mul_pos he_pos lp.hδ_pos)))
  have hp₀_add : ∀ s_u : ℝ, p₀ + s_u • n = lp.fromLienard (e_ctr, 2 * u / 3 + s_u) := fun s_u => by
    ext <;> simp [p₀, n, LienardParams.fromLienard] <;> ring
  have hγ_ode : ∀ t ∈ Set.Icc 0 (lp.δ * T), HasDerivAt γ_s ((normalField lp.toNormalParams).eval (γ_s t)) t :=
    fun t ht => by
      have hτ : t / lp.δ ∈ Set.Icc 0 T :=
        ⟨div_nonneg ht.1 lp.hδ_pos.le, (div_le_iff₀ lp.hδ_pos).2 (by simpa [mul_comm] using ht.2)⟩
      have h1 := hode (t / lp.δ) hτ
      have hd_s : HasDerivAt w_sol
          ((w_sol (t / lp.δ)).2, lp.F (w_sol (t / lp.δ)).1 + lp.G (w_sol (t / lp.δ)).1 * (w_sol (t / lp.δ)).2)
          (t / lp.δ) := by rw [← hRHS_eq]; exact h1.1
      exact lp.hasDerivAt_fromLienard_of_ode h1.2 hd_s
  have hγ_0 : γ_s 0 = p₀ + (u / 3) • n := by
    dsimp [γ_s]; rw [zero_div, hw0, hp₀_add]; congr 2; ring
  have hγ_T : γ_s (lp.δ * T) = p₀ + (u / 3) • n := by
    dsimp [γ_s]; rw [mul_div_cancel_left₀ _ lp.hδ_pos.ne', hwT, hp₀_add]; congr 2; ring
  have hγ_no : ∀ t ∈ Set.Ioo 0 (lp.δ * T),
      γ_s t ∉ (fun s_u => p₀ + s_u • n) '' Set.Ioo (-(u / 2)) (u / 2) := by
    rintro t ht ⟨s_u, hs_mem, heq⟩; dsimp only at heq; rw [hp₀_add s_u] at heq
    have hτ : t / lp.δ ∈ Set.Ioo 0 T :=
      ⟨div_pos ht.1 lp.hδ_pos, (div_lt_iff₀ lp.hδ_pos).2 (by simpa [mul_comm] using ht.2)⟩
    have h_sol_pos : 0 < (w_sol (t / lp.δ)).1 := (hode (t / lp.δ) ⟨hτ.1.le, hτ.2.le⟩).2
    have hto := congrArg lp.toLienard heq
    rw [lp.toLienard_fromLienard (by simpa using he_pos), lp.toLienard_fromLienard (by simpa using h_sol_pos)] at hto
    have h1 : (w_sol (t / lp.δ)).1 = e_ctr := (congrArg Prod.fst hto).symm
    have h2 : (w_sol (t / lp.δ)).2 = 2 * u / 3 + s_u := (congrArg Prod.snd hto).symm
    linarith [hcross (t / lp.δ) hτ h1, hs_mem.1]
  obtain ⟨γ', hΓ_per, hΓ_range, _⟩ := periodicOrbit_of_return_segment hT_norm_pos
    (by linarith) ⟨by linarith, by linarith⟩ hn_ne hγ_ode hγ_0 hγ_T hγ_no
  refine ⟨Set.range γ', hΓ_per, fun q hq => ?_, ?_⟩
  · rw [hΓ_range] at hq; rcases hq with ⟨t, ht, rfl⟩
    have hτ : t / lp.δ ∈ Set.Icc 0 T :=
      ⟨div_nonneg ht.1 lp.hδ_pos.le, (div_le_iff₀ lp.hδ_pos).2 (by simpa [mul_comm] using ht.2)⟩
    have hz_pos : 0 < (w_sol (t / lp.δ)).1 := (hode (t / lp.δ) hτ).2
    dsimp [γ_s, LienardParams.fromLienard]
    have hs2 : lp.s * lp.s = 1 := by rcases lp.hs with h | h <;> rw [h] <;> norm_num
    rw [← mul_div_assoc, ← mul_assoc, hs2, one_mul]
    exact div_pos (Real.rpow_pos_of_pos hz_pos _) lp.hσ_pos
  · rw [hΓ_range]; refine ⟨0, ⟨le_rfl, hT_norm_pos.le⟩, ?_⟩; dsimp [γ_s]; rw [zero_div, hw0]

private lemma pair_seq_two_unique {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hG_ne : ∀ n, ¬ ((p n).α = 0 ∧ (p n).β = 0 ∧ (2 - (p n).k) * (p n).d = 0))
    {Γ₁ Γ₂ : ℕ → Set (ℝ × ℝ)}
    (hΓ₁ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ₁ n) ∧ ∀ q ∈ Γ₁ n, 0 < s * q.1)
    (hΓ₂ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ₂ n) ∧ ∀ q ∈ Γ₂ n, 0 < s * q.1)
    (hne : ∀ n, Γ₁ n ≠ Γ₂ n) :
    ∀ᶠ n in atTop,
      limitCycleMultiplicity (normalField (p n)) (Γ₁ n) = 1 ∧
      limitCycleMultiplicity (normalField (p n)) (Γ₂ n) = 1 ∧
      ∀ Γ₃, IsPeriodicOrbit (normalField (p n)) Γ₃ → (∀ q ∈ Γ₃, 0 < s * q.1) →
        Γ₃ = Γ₁ n ∨ Γ₃ = Γ₂ n := by
  obtain ⟨r₁, hr₁, hmax2⟩ := single_well_at_most_two_periodic hval hc0_eq hs hnot_pos
  filter_upwards [hp.eventually (Metric.ball_mem_nhds _ hr₁)] with n hnp
  have hm1 := one_le_limitCycleMultiplicity (hΓ₁ n).1
  have hm2 := one_le_limitCycleMultiplicity (hΓ₂ n).1
  have hsum12 := hmax2 (p n) hnp (havail n) (hG_ne n) {Γ₁ n, Γ₂ n} fun G hG => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hG
    rcases hG with rfl | rfl; exact hΓ₁ n; exact hΓ₂ n
  rw [Finset.sum_pair (hne n)] at hsum12
  refine ⟨?_, ?_, fun Γ₃ hΓ₃ hside₃ => ?_⟩
  · refine le_antisymm ?_ hm1
    by_contra hlt; push Not at hlt
    have : (3 : ℕ∞) ≤ limitCycleMultiplicity (normalField (p n)) (Γ₁ n) +
        limitCycleMultiplicity (normalField (p n)) (Γ₂ n) :=
      calc (3 : ℕ∞) = 2 + 1 := by norm_num
        _ ≤ limitCycleMultiplicity (normalField (p n)) (Γ₁ n) +
            limitCycleMultiplicity (normalField (p n)) (Γ₂ n) :=
          add_le_add (Order.add_one_le_of_lt hlt) hm2
    exact absurd (this.trans hsum12) (by decide)
  · refine le_antisymm ?_ hm2
    by_contra hlt; push Not at hlt
    have : (3 : ℕ∞) ≤ limitCycleMultiplicity (normalField (p n)) (Γ₁ n) +
        limitCycleMultiplicity (normalField (p n)) (Γ₂ n) :=
      calc (3 : ℕ∞) = 1 + 2 := by norm_num
        _ ≤ limitCycleMultiplicity (normalField (p n)) (Γ₁ n) +
            limitCycleMultiplicity (normalField (p n)) (Γ₂ n) :=
          add_le_add hm1 (Order.add_one_le_of_lt hlt)
    exact absurd (this.trans hsum12) (by decide)
  · by_contra hnor; push Not at hnor
    have hsum3 := hmax2 (p n) hnp (havail n) (hG_ne n) {Γ₃, Γ₁ n, Γ₂ n} fun G hG => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hG
      rcases hG with rfl | rfl | rfl; exact ⟨hΓ₃, hside₃⟩; exact hΓ₁ n; exact hΓ₂ n
    have hn31 : Γ₃ ∉ ({Γ₁ n, Γ₂ n} : Finset (Set (ℝ × ℝ))) := by simp [hnor.1, hnor.2]
    rw [Finset.sum_insert hn31, Finset.sum_pair (hne n)] at hsum3
    have hm3 := one_le_limitCycleMultiplicity hΓ₃
    have hge3 : (3 : ℕ∞) ≤ limitCycleMultiplicity (normalField (p n)) Γ₃ +
        (limitCycleMultiplicity (normalField (p n)) (Γ₁ n) +
          limitCycleMultiplicity (normalField (p n)) (Γ₂ n)) :=
      calc (3 : ℕ∞) = 1 + (1 + 1) := by norm_num
        _ ≤ limitCycleMultiplicity (normalField (p n)) Γ₃ +
            (limitCycleMultiplicity (normalField (p n)) (Γ₁ n) +
              limitCycleMultiplicity (normalField (p n)) (Γ₂ n)) :=
          add_le_add hm3 (add_le_add hm1 hm2)
    exact absurd (hge3.trans hsum3) (by decide)

private lemma deriv_pos_at_roots_between_m {b₀ c₀ s c_lim : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hc0_eq : c₀ = 0 → b₀ = -2)
    (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    (hc_lim : c_lim = if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ₁ Γ₂ : ℕ → Set (ℝ × ℝ)}
    (hΓ₁ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ₁ n) ∧ ∀ q ∈ Γ₁ n, 0 < s * q.1)
    (so₁ : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ₁ n))
    (so₂ : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ₂ n))
    (hm₁0 : Tendsto (fun n => (so₁ n).m) atTop (𝓝 0))
    (hm₂0 : Tendsto (fun n => (so₂ n).m) atTop (𝓝 0))
    {μ : ℕ → ℝ} (hμ_ne : ∀ n, μ n ≠ 0)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w₀)) (hwA : w₀.1 ≠ 0)
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2) :
    ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (so₁ n).m (so₂ n).m,
      L_crit op (wellLienard c₀ s hs (p n) (hk n)) x = 0 →
      0 < (wellLienard c₀ s hs (p n) (hk n)).A *
        deriv (L_crit op (wellLienard c₀ s hs (p n) (hk n))) x := by
  by_contra hnot
  obtain ⟨φ, hφ_mono, hφ⟩ := freq_subseq_plane (Filter.not_eventually.1 hnot)
  have hx_ex : ∀ k, ∃ x ∈ Set.Icc (so₁ (φ k)).m (so₂ (φ k)).m,
      L_crit op (wellLienard c₀ s hs (p (φ k)) (hk (φ k))) x = 0 ∧
      (wellLienard c₀ s hs (p (φ k)) (hk (φ k))).A *
        deriv (L_crit op (wellLienard c₀ s hs (p (φ k)) (hk (φ k)))) x ≤ 0 := fun k => by
    have h := hφ k; push Not at h; exact h
  let x : ℕ → ℝ := fun k => (hx_ex k).choose
  have hx_mem : ∀ k, x k ∈ Set.Icc (so₁ (φ k)).m (so₂ (φ k)).m ∧
      L_crit op (wellLienard c₀ s hs (p (φ k)) (hk (φ k))) (x k) = 0 ∧
      (wellLienard c₀ s hs (p (φ k)) (hk (φ k))).A *
        deriv (L_crit op (wellLienard c₀ s hs (p (φ k)) (hk (φ k)))) (x k) ≤ 0 :=
    fun k => (hx_ex k).choose_spec
  have hx0 : Tendsto x atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hm₁0.comp hφ_mono.tendsto_atTop)
      (hm₂0.comp hφ_mono.tendsto_atTop) (Eventually.of_forall fun k => (hx_mem k).1.1)
      (Eventually.of_forall fun k => (hx_mem k).1.2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hx0.eventually (Iio_mem_nhds (wellZ0_pos hval hs hnot_pos)))
  let σ : ℕ → ℕ := fun n => φ (n + N)
  have hσ_mono : StrictMono σ := hφ_mono.comp (strictMono_id.add_const N)
  have hB0 := eventually_B_tendsto_zero hval hc0_eq hs hnot_pos (hp.comp hσ_mono.tendsto_atTop)
    (fun n => havail (σ n)) (fun n => hk (σ n)) (fun n => wr (σ n))
    (fun n => (hΓ₁ (σ n)).1) (fun n => (hΓ₁ (σ n)).2)
  have hsl := prop_slope hval hc0_eq hs hnot_pos (hp.comp hσ_mono.tendsto_atTop)
    (fun n => havail (σ n)) (fun n => hk (σ n)) (wr := fun n => wr (σ n)) hB0 hc_lim op
    (m := fun n => x (n + N)) (fun n => (so₁ (σ n)).hm_gt_a.trans_le (hx_mem (n + N)).1.1)
    (fun n => hN (n + N) (Nat.le_add_left N n)) (hx0.comp (tendsto_add_atTop_nat N))
    (Eventually.of_forall fun n => (hx_mem (n + N)).2.1) (fun n => hμ_ne (σ n))
    (hw.comp hσ_mono.tendsto_atTop) hwA (fun n => hA (σ n)) (fun n => hB (σ n)) (fun n => hC (σ n))
  obtain ⟨n, hn⟩ := hsl.exists
  exact hn.not_ge (hx_mem (n + N)).2.2

private lemma opposite_sign_of_unique_pos_root_on_Icc {g : ℝ → ℝ} {m₁ m_star m₂ : ℝ}
    (h1 : m₁ < m_star) (h2 : m_star < m₂) (hcont : ContinuousOn g (Set.Icc m₁ m₂))
    (hgm : g m_star = 0)
    (hpos : ∀ x ∈ Set.Icc m₁ m₂, g x = 0 → DifferentiableAt ℝ g x ∧ 0 < deriv g x) :
    g m₁ < 0 ∧ 0 < g m₂ := by
  have hm1_ne : g m₁ ≠ 0 := fun hz =>
    no_two_zeros_of_deriv_pos_at_zeros h1 (hcont.mono (Set.Icc_subset_Icc le_rfl h2.le)) hz hgm
      fun x hx => hpos x ⟨hx.1, hx.2.trans h2.le⟩
  have hm2_ne : g m₂ ≠ 0 := fun hz =>
    no_two_zeros_of_deriv_pos_at_zeros h2 (hcont.mono (Set.Icc_subset_Icc h1.le le_rfl)) hgm hz
      fun x hx => hpos x ⟨h1.le.trans hx.1, hx.2⟩
  obtain ⟨hd, hp_d⟩ := hpos m_star ⟨h1.le, h2.le⟩ hgm
  have hg_left : g m₁ < 0 := by
    by_contra hge; push Not at hge
    have hgt : 0 < g m₁ := lt_of_le_of_ne hge hm1_ne.symm
    have hsl : Tendsto (slope g m_star) (𝓝[<] m_star) (𝓝 (deriv g m_star)) :=
      hd.hasDerivAt.tendsto_slope.mono_left (nhdsWithin_mono _ fun _ (hy : _ < m_star) => ne_of_lt hy)
    have hev : ∀ᶠ y in 𝓝[<] m_star, g y < 0 := by
      filter_upwards [hsl (Ioi_mem_nhds hp_d), self_mem_nhdsWithin] with y hy_sl hy_lt
      have hdiv : 0 < (g y - 0) / (y - m_star) := by simpa [slope_def_field, hgm] using hy_sl
      exact (div_pos_iff.1 hdiv).elim (fun h => absurd h.2 (sub_neg.2 hy_lt).not_gt) (fun h => by linarith [h.1])
    obtain ⟨l, hl_lt, hl_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
    let y : ℝ := (max m₁ l + m_star) / 2
    have hy_mem : y ∈ Set.Ioo l m_star := ⟨by dsimp [y]; linarith [le_max_right m₁ l, max_lt h1 hl_lt],
      by dsimp [y]; linarith [max_lt h1 hl_lt]⟩
    have hy_gt : m₁ < y := by dsimp [y]; linarith [le_max_left m₁ l, max_lt h1 hl_lt]
    have hy_neg : g y < 0 := hl_sub hy_mem
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hy_gt.le
      (hcont.mono (Set.Icc_subset_Icc le_rfl (hy_mem.2.le.trans h2.le))) ⟨hy_neg.le, hgt.le⟩
    exact no_two_zeros_of_deriv_pos_at_zeros (hz.2.trans_lt hy_mem.2)
      (hcont.mono (Set.Icc_subset_Icc (le_trans le_rfl hz.1) h2.le)) hz0 hgm
      fun x hx => hpos x ⟨hz.1.trans hx.1, hx.2.trans h2.le⟩
  have hg_right : 0 < g m₂ := by
    by_contra hle; push Not at hle
    have hlt : g m₂ < 0 := lt_of_le_of_ne hle hm2_ne
    have hsl : Tendsto (slope g m_star) (𝓝[>] m_star) (𝓝 (deriv g m_star)) :=
      hd.hasDerivAt.tendsto_slope.mono_left (nhdsWithin_mono _ fun _ (hy : m_star < _) => ne_of_gt hy)
    have hev : ∀ᶠ y in 𝓝[>] m_star, 0 < g y := by
      filter_upwards [hsl (Ioi_mem_nhds hp_d), self_mem_nhdsWithin] with y hy_sl hy_gt
      have h1' : 0 < slope g m_star y := hy_sl
      rw [slope_def_field, hgm, sub_zero, lt_div_iff₀ (sub_pos.2 hy_gt)] at h1'
      simpa using h1'
    obtain ⟨u, hu_gt, hu_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    let y : ℝ := (m_star + min m₂ u) / 2
    have hy_mem : y ∈ Set.Ioo m_star u := ⟨by dsimp [y]; linarith [lt_min h2 hu_gt],
      by dsimp [y]; linarith [min_le_right m₂ u, lt_min h2 hu_gt]⟩
    have hy_lt : y < m₂ := by dsimp [y]; linarith [min_le_left m₂ u, lt_min h2 hu_gt]
    have hy_pos : 0 < g y := hu_sub hy_mem
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hy_lt.le
      (hcont.mono (Set.Icc_subset_Icc (h1.le.trans hy_mem.1.le) le_rfl)) ⟨hlt.le, hy_pos.le⟩
    exact no_two_zeros_of_deriv_pos_at_zeros (hy_mem.1.trans_le hz.1)
      (hcont.mono (Set.Icc_subset_Icc h1.le (hz.2.trans le_rfl))) hgm hz0
      fun x hx => hpos x ⟨h1.le.trans hx.1, hx.2.trans hz.2⟩
  exact ⟨hg_left, hg_right⟩

private lemma nested_pair_case_A {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {μ : ℕ → ℝ} (hμ_ne : ∀ n, μ n ≠ 0)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w₀)) (hw_ne : w₀.1 ≠ 0 ∨ w₀.2.1 ≠ 0 ∨ w₀.2.2 ≠ 0)
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2)
    {Γ₁ Γ₂ : ℕ → Set (ℝ × ℝ)}
    (hΓ₁ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ₁ n) ∧ ∀ q ∈ Γ₁ n, 0 < s * q.1)
    (hΓ₂ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ₂ n) ∧ ∀ q ∈ Γ₂ n, 0 < s * q.1)
    (so₁ : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ₁ n))
    (so₂ : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ₂ n))
    (hm_lt : ∀ n, (so₁ n).m < (so₂ n).m)
    (hm₁0 : Tendsto (fun n => (so₁ n).m) atTop (𝓝 0))
    (hm₂0 : Tendsto (fun n => (so₂ n).m) atTop (𝓝 0))
    (hfail : ∀ n, ¬ ((IsAttracting (normalField (p n)) (Γ₁ n) ∧ IsRepelling (normalField (p n)) (Γ₂ n)) ∨
      (IsRepelling (normalField (p n)) (Γ₁ n) ∧ IsAttracting (normalField (p n)) (Γ₂ n)))) : False := by
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩; exact hnot_pos ⟨rfl, hc⟩; simp [c_lim, hc0] at hc_nn; linarith
  have hz₀_lt_P : wellZ0 b₀ c₀ s < Real.sqrt (wellPlim b₀ c₀ s c_lim) :=
    (wellZ0_lt_sqrt_wellPlim hval hs hnot_pos).trans
      (half_lt_self (Real.sqrt_pos.2 (well_limit_props hval hs hnav_clim).1))
  obtain ⟨op⟩ := exists_outerPassage hval hs hnav_clim (wellZ0_pos hval hs hnot_pos) hz₀_lt_P
  obtain ⟨r, hr, b₁, hb₁, m_hi, hm_hi_pos, hm_hi_lt, _, _, _, _, hdom_all⟩ :=
    exists_outerDomMem_nhds hval hc0_eq hs hnot_pos (rfl : c_lim = _) op
  have hB0 := eventually_B_tendsto_zero hval hc0_eq hs hnot_pos hp havail hk wr
    (fun n => (hΓ₁ n).1) (fun n => (hΓ₁ n).2)
  have hB_ev : ∀ᶠ n in atTop, |(wellLienard c₀ s hs (p n) (hk n)).B| < b₁ := by
    filter_upwards [hB0.eventually (Metric.ball_mem_nhds 0 hb₁)] with n hn
    simpa [Metric.mem_ball, Real.dist_eq] using hn
  have h_e_gt : ∀ᶠ n in atTop, wellZ0 b₀ c₀ s < (wr n).p_ν ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k) :=
    (wellSeq_FParam_and_e_tendsto hval hc0_eq hs hnot_pos hp havail hk wr).2.eventually (Ioi_mem_nhds hz₀_lt_P)
  have h_mid_ev : ∀ᶠ n in atTop, ∃ m_star ∈ Set.Ioo (so₁ n).m (so₂ n).m,
      L_crit op (wellLienard c₀ s hs (p n) (hk n)) m_star = 0 := by
    filter_upwards [hp.eventually (Metric.ball_mem_nhds _ hr), hB_ev,
      hm₂0.eventually (Iio_mem_nhds hm_hi_pos), h_e_gt] with n hnp hnB hmh he_gt
    obtain ⟨ib, _, _, _, _, hdom⟩ := hdom_all (p n) hnp (havail n) (hk n) (wr n) hnB
    have hΔ₁ := (singleOval_delta_bridge op (so₁ n) ib (so₁ n).hm_gt_a
      (((hm_lt n).trans hmh).trans hm_hi_lt)
      ((he_gt.trans_eq (so₁ n).he_eq.symm).trans (so₁ n).he_lt_n)
      (hdom _ (so₁ n).hm_gt_a ((hm_lt n).trans hmh))).1
    have hΔ₂ := (singleOval_delta_bridge op (so₂ n) ib (so₂ n).hm_gt_a
      (hmh.trans hm_hi_lt)
      ((he_gt.trans_eq (so₂ n).he_eq.symm).trans (so₂ n).he_lt_n)
      (hdom _ (so₂ n).hm_gt_a hmh)).1
    exact exists_L_crit_zero_between op ib (so₁ n).hm_gt_a (hm_lt n) (hmh.trans hm_hi_lt)
      (fun x hx => hdom x ((so₁ n).hm_gt_a.trans_le hx.1) (hx.2.trans_lt hmh)) hΔ₁ hΔ₂
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1
    (h_mid_ev.and (hm₂0.eventually (Iio_mem_nhds (wellZ0_pos hval hs hnot_pos))))
  let σ : ℕ → ℕ := fun n => n + N0
  have hσ_mono : StrictMono σ := strictMono_id.add_const N0
  let m_star : ℕ → ℝ := fun n => (hN0 (n + N0) (Nat.le_add_left N0 n)).1.choose
  have hm_st_spec : ∀ n, m_star n ∈ Set.Ioo (so₁ (σ n)).m (so₂ (σ n)).m ∧
      L_crit op (wellLienard c₀ s hs (p (σ n)) (hk (σ n))) (m_star n) = 0 :=
    fun n => (hN0 (n + N0) (Nat.le_add_left N0 n)).1.choose_spec
  have hm_st0 : Tendsto m_star atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hm₁0.comp (tendsto_add_atTop_nat N0))
      (hm₂0.comp (tendsto_add_atTop_nat N0)) (Eventually.of_forall fun n => (hm_st_spec n).1.1.le)
      (Eventually.of_forall fun n => (hm_st_spec n).1.2.le)
  have hlem2 := lem_two hval hc0_eq hs hnot_pos (hp.comp hσ_mono.tendsto_atTop)
    (fun n => havail (σ n)) (fun n => hk (σ n))
    (fun n => (hΓ₂ (σ n)).1) (fun n => (hΓ₂ (σ n)).2) (fun n => so₂ (σ n))
    (hm₂0.comp (tendsto_add_atTop_nat N0)) (rfl : c_lim = _) op
    (fun n => (so₁ (σ n)).hm_gt_a.trans (hm_st_spec n).1.1)
    (fun n => (hm_st_spec n).1.2.trans (hN0 (n + N0) (Nat.le_add_left N0 n)).2)
    (Eventually.of_forall fun n => (hm_st_spec n).1.2.le) hm_st0
    (Eventually.of_forall fun n => (hm_st_spec n).2)
    (fun n => hμ_ne (σ n)) (hw.comp hσ_mono.tendsto_atTop) hw_ne
    (fun n => hA (σ n)) (fun n => hB (σ n)) (fun n => hC (σ n))
  have hwA_ne : w₀.1 ≠ 0 := hlem2.2.2.1
  have hsl_all := deriv_pos_at_roots_between_m hval hc0_eq hs hnot_pos (rfl : c_lim = _) op
    hp havail hk (wr := wr) hΓ₁ so₁ so₂ hm₁0 hm₂0 hμ_ne hw hwA_ne hA hB hC
  have hwA_ev : ∀ᶠ n in atTop, (wellLienard c₀ s hs (p n) (hk n)).A ≠ 0 := by
    have ht : Tendsto (fun n => (w n).1) atTop (𝓝 w₀.1) := (continuous_fst.tendsto w₀).comp hw
    filter_upwards [ht.eventually (isOpen_ne.mem_nhds hwA_ne)] with n hn
    rw [hA n]; exact mul_ne_zero (hμ_ne n) hn
  have hcomb : ∀ᶠ n in atTop,
      dist (p (σ n)) ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r ∧
      |(wellLienard c₀ s hs (p (σ n)) (hk (σ n))).B| < b₁ ∧
      (so₂ (σ n)).m < m_hi ∧
      wellZ0 b₀ c₀ s < (wr (σ n)).p_ν ^ (1 / (wellLienard c₀ s hs (p (σ n)) (hk (σ n))).k) ∧
      (wellLienard c₀ s hs (p (σ n)) (hk (σ n))).A ≠ 0 ∧
      (∀ x ∈ Set.Icc (so₁ (σ n)).m (so₂ (σ n)).m,
        L_crit op (wellLienard c₀ s hs (p (σ n)) (hk (σ n))) x = 0 →
        0 < (wellLienard c₀ s hs (p (σ n)) (hk (σ n))).A *
          deriv (L_crit op (wellLienard c₀ s hs (p (σ n)) (hk (σ n)))) x) :=
    hσ_mono.tendsto_atTop.eventually ((hp.eventually (Metric.ball_mem_nhds _ hr)).and
      (hB_ev.and ((hm₂0.eventually (Iio_mem_nhds hm_hi_pos)).and (h_e_gt.and (hwA_ev.and hsl_all)))))
  obtain ⟨k, hnp, hnB, hmh, he_gt, hAne, hk_sl⟩ := hcomb.exists
  let n := σ k; let lp := wellLienard c₀ s hs (p n) (hk n)
  obtain ⟨ib, _, _, _, _, hdom⟩ := hdom_all (p n) hnp (havail n) (hk n) (wr n) hnB
  have hfl₁ := (singleOval_delta_bridge op (so₁ n) ib (so₁ n).hm_gt_a
    (((hm_lt n).trans hmh).trans hm_hi_lt) ((he_gt.trans_eq (so₁ n).he_eq.symm).trans (so₁ n).he_lt_n)
    (hdom _ (so₁ n).hm_gt_a ((hm_lt n).trans hmh))).2.1
  have hfl₂ := (singleOval_delta_bridge op (so₂ n) ib (so₂ n).hm_gt_a
    (hmh.trans hm_hi_lt) ((he_gt.trans_eq (so₂ n).he_eq.symm).trans (so₂ n).he_lt_n)
    (hdom _ (so₂ n).hm_gt_a hmh)).2.1
  let g : ℝ → ℝ := fun x => lp.A * L_crit op lp x
  have hg_cd : ∀ x ∈ Set.Icc (so₁ n).m (so₂ n).m, ContDiffAt ℝ (⊤ : ℕ∞) g x := fun x hx =>
    contDiffAt_const.mul (L_crit_contDiffAt op ib ((so₁ n).hm_gt_a.trans_le hx.1)
      ((hx.2.trans_lt hmh).trans hm_hi_lt) (hdom x ((so₁ n).hm_gt_a.trans_le hx.1) (hx.2.trans_lt hmh)))
  have hgs := opposite_sign_of_unique_pos_root_on_Icc (hm_st_spec k).1.1 (hm_st_spec k).1.2
    (fun x hx => (hg_cd x hx).continuousAt.continuousWithinAt)
    (by dsimp [g]; rw [(hm_st_spec k).2, mul_zero]) fun x hx hgx => by
      have hLx0 : L_crit op lp x = 0 := (mul_eq_zero.1 hgx).resolve_left hAne
      have hdL := hk_sl x hx hLx0
      have hcd := L_crit_contDiffAt op ib ((so₁ n).hm_gt_a.trans_le hx.1)
        ((hx.2.trans_lt hmh).trans hm_hi_lt) (hdom x ((so₁ n).hm_gt_a.trans_le hx.1) (hx.2.trans_lt hmh))
      refine ⟨(hg_cd x hx).differentiableAt (by simp), ?_⟩
      rwa [show deriv g x = lp.A * deriv (L_crit op lp) x from
        ((hcd.differentiableAt (by simp)).hasDerivAt.const_mul lp.A).deriv]
  have hL_neg : L_crit op lp (so₁ n).m * L_crit op lp (so₂ n).m < 0 := by
    have hmul : g (so₁ n).m * g (so₂ n).m < 0 := mul_neg_of_neg_of_pos hgs.1 hgs.2
    have hsq : lp.A ^ 2 * (L_crit op lp (so₁ n).m * L_crit op lp (so₂ n).m) < 0 := by
      dsimp [g] at hmul; linarith
    exact neg_of_mul_neg_right hsq (sq_pos_of_ne_zero hAne).le
  have hmul_fl : (floquetMultiplier (normalField (p n)) (Γ₁ n) - 1) *
      (floquetMultiplier (normalField (p n)) (Γ₂ n) - 1) < 0 := by
    have hfl₁' : floquetMultiplier (normalField (p n)) (Γ₁ n) = Real.exp (L_crit op lp (so₁ n).m) := hfl₁
    have hfl₂' : floquetMultiplier (normalField (p n)) (Γ₂ n) = Real.exp (L_crit op lp (so₂ n).m) := hfl₂
    rw [hfl₁', hfl₂']
    rcases mul_neg_iff.1 hL_neg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_neg_of_pos_of_neg (sub_pos.2 (Real.one_lt_exp_iff.2 h1)) (sub_neg.2 (Real.exp_lt_one_iff.2 h2))
    · exact mul_neg_of_neg_of_pos (sub_neg.2 (Real.exp_lt_one_iff.2 h1)) (sub_pos.2 (Real.one_lt_exp_iff.2 h2))
  exact hfail (σ k) (opposite_stability_of_mul_neg (floquetMultiplier_pos (hΓ₁ n).1)
    (floquetMultiplier_pos (hΓ₂ n).1) hmul_fl)

private lemma case_B_L_crit_div_eta_tendsto {b₀ c₀ s c_lim : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hc0_eq : c₀ = 0 → b₀ = -2)
    (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    (hc_lim : c_lim = if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ₁ : ℕ → Set (ℝ × ℝ)}
    (hΓ₁ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ₁ n) ∧ ∀ q ∈ Γ₁ n, 0 < s * q.1)
    (so₁ : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ₁ n))
    (hm₁0 : Tendsto (fun n => (so₁ n).m) atTop (𝓝 0))
    {μ : ℕ → ℝ} (hμ_pos : ∀ n, 0 < μ n)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w₀))
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2) :
    let lp := fun n => wellLienard c₀ s hs (p n) (hk n)
    (∀ᶠ n in atTop, 0 < μ n * (T_int (lp n) (wellZ0 b₀ c₀ s) (so₁ n).m (-1) / η_area (lp n) (wr n) (so₁ n)) ∧
      floquetMultiplier (normalField (p n)) (Γ₁ n) = Real.exp (L_crit op (lp n) (so₁ n).m)) ∧
    Tendsto (fun n => L_crit op (lp n) (so₁ n).m /
        (μ n * (T_int (lp n) (wellZ0 b₀ c₀ s) (so₁ n).m (-1) / η_area (lp n) (wr n) (so₁ n))))
      atTop (𝓝 (-(w₀.1 + w₀.2.1 * wellXiBnd b₀ c₀ s c_lim))) := by
  let z₀ := wellZ0 b₀ c₀ s; let lp := fun n => wellLienard c₀ s hs (p n) (hk n)
  obtain ⟨r, hr, b₁, hb₁, m_hi, hm_hi_pos, hm_hi_lt, _, _, _, _, hdom_all⟩ :=
    exists_outerDomMem_nhds hval hc0_eq hs hnot_pos hc_lim op
  have hB0 := eventually_B_tendsto_zero hval hc0_eq hs hnot_pos hp havail hk wr
    (fun n => (hΓ₁ n).1) (fun n => (hΓ₁ n).2)
  have hB_ev : ∀ᶠ n in atTop, |(lp n).B| < b₁ := by
    filter_upwards [hB0.eventually (Metric.ball_mem_nhds 0 hb₁)] with n hn
    simpa [Metric.mem_ball, Real.dist_eq] using hn
  have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩; exact hnot_pos ⟨rfl, hc⟩; rw [hc_lim] at hc_nn; simp [hc0] at hc_nn; linarith
  have hz₀_lt_P : z₀ < Real.sqrt (wellPlim b₀ c₀ s c_lim) := by
    rw [hc_lim]
    exact (wellZ0_lt_sqrt_wellPlim hval hs hnot_pos).trans
      (half_lt_self (Real.sqrt_pos.2 (well_limit_props hval hs (by rw [← hc_lim]; exact hnav_clim)).1))
  have h_e_gt : ∀ᶠ n in atTop, z₀ < (wr n).p_ν ^ (1 / (lp n).k) := by
    have hz_if : z₀ < Real.sqrt (wellPlim b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)) := by
      rwa [← hc_lim]
    exact (wellSeq_FParam_and_e_tendsto hval hc0_eq hs hnot_pos hp havail hk wr).2.eventually
      (Ioi_mem_nhds hz_if)
  have hasymp := boundary_eta_and_T_asymptotics hval hc0_eq hs hnot_pos hp havail hk
    (fun n => (hΓ₁ n).1) (fun n => (hΓ₁ n).2) so₁ hm₁0 hc_lim op
  have hxi_t : Tendsto (fun n => ξ_area (lp n) (wr n) (so₁ n)) atTop
      (𝓝 (wellXiBnd b₀ c₀ s c_lim)) := by
    rw [hc_lim]
    exact (boundary_area_limits hval hc0_eq hs hnot_pos hp havail hk
      (fun n => (hΓ₁ n).1) (fun n => (hΓ₁ n).2) so₁ hm₁0).2.2.2.1
  have hwA_t : Tendsto (fun n => (w n).1) atTop (𝓝 w₀.1) := (continuous_fst.tendsto w₀).comp hw
  have hwB_t : Tendsto (fun n => (w n).2.1) atTop (𝓝 w₀.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto w₀).comp hw
  have hwC_t : Tendsto (fun n => (w n).2.2) atTop (𝓝 w₀.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto w₀).comp hw
  have hW_bd : ∀ᶠ n in atTop, |(w n).1| + |(w n).2.1| + |(w n).2.2| ≤ |w₀.1| + |w₀.2.1| + |w₀.2.2| + 1 := by
    filter_upwards [hwA_t.eventually (Metric.ball_mem_nhds w₀.1 (by norm_num : (0 : ℝ) < 1 / 3)),
      hwB_t.eventually (Metric.ball_mem_nhds w₀.2.1 (by norm_num : (0 : ℝ) < 1 / 3)),
      hwC_t.eventually (Metric.ball_mem_nhds w₀.2.2 (by norm_num : (0 : ℝ) < 1 / 3))] with n ha hb hc
    rw [Real.dist_eq] at ha hb hc
    linarith [abs_sub_abs_le_abs_sub (w n).1 w₀.1, abs_sub_abs_le_abs_sub (w n).2.1 w₀.2.1,
      abs_sub_abs_le_abs_sub (w n).2.2 w₀.2.2]
  have hη_pos : ∀ n, 0 < η_area (lp n) (wr n) (so₁ n) := fun n =>
    div_pos (J_area_pos _ _ _ (-1)) (J_area_pos _ _ _ 0)
  have hev_dom : ∀ᶠ n in atTop,
      0 < μ n * (T_int (lp n) z₀ (so₁ n).m (-1) / η_area (lp n) (wr n) (so₁ n)) ∧
      floquetMultiplier (normalField (p n)) (Γ₁ n) = Real.exp (L_crit op (lp n) (so₁ n).m) ∧
      |R_1 op (lp n) (so₁ n).m| ≤ op.C_P * (μ n * (|w₀.1| + |w₀.2.1| + |w₀.2.2| + 1)) := by
    filter_upwards [hp.eventually (Metric.ball_mem_nhds _ hr), hB_ev,
      hm₁0.eventually (Iio_mem_nhds hm_hi_pos), h_e_gt, hasymp.1, hW_bd] with n hnp hnB hmh he_gt hT hwbd
    obtain ⟨ib, _, _, _, _, hdom⟩ := hdom_all (p n) hnp (havail n) (hk n) (wr n) hnB
    have hfl := (singleOval_delta_bridge op (so₁ n) ib (so₁ n).hm_gt_a
      (hmh.trans hm_hi_lt) ((he_gt.trans_eq (so₁ n).he_eq.symm).trans (so₁ n).he_lt_n)
      (hdom _ (so₁ n).hm_gt_a hmh)).2.1
    have hR := (op.eq_Pouter _ (hdom _ (so₁ n).hm_gt_a hmh)).1
    have hnorm : ‖((lp n).A, (lp n).B, (lp n).C)‖ ≤ μ n * (|w₀.1| + |w₀.2.1| + |w₀.2.2| + 1) := by
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        hA n, hB n, hC n, abs_mul, abs_mul, abs_mul, abs_of_pos (hμ_pos n)]
      exact max_le (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (w n).2.1, abs_nonneg (w n).2.2]) (hμ_pos n).le)
        (max_le (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (w n).1, abs_nonneg (w n).2.2]) (hμ_pos n).le)
          (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (w n).1, abs_nonneg (w n).2.1]) (hμ_pos n).le))
    exact ⟨mul_pos (hμ_pos n) (div_pos hT.2.1 (hη_pos n)), hfl,
      hR.trans (mul_le_mul_of_nonneg_left hnorm op.hC_P_pos.le)⟩
  refine ⟨hev_dom.mono fun n hn => ⟨hn.1, hn.2.1⟩, ?_⟩
  have hC_sub_eq : ∀ n, (lp n).C = -((lp n).A + (lp n).B * ξ_area (lp n) (wr n) (so₁ n)) / η_area (lp n) (wr n) (so₁ n) := by
    intro n; have hbal := (area_balance (lp n) (wr n) (so₁ n)).2
    rw [eq_div_iff (hη_pos n).ne']; linarith [mul_comm (lp n).C (η_area (lp n) (wr n) (so₁ n))]
  have hid : ∀ᶠ n in atTop,
      L_crit op (lp n) (so₁ n).m / (μ n * (T_int (lp n) z₀ (so₁ n).m (-1) / η_area (lp n) (wr n) (so₁ n))) =
      (w n).1 * (η_area (lp n) (wr n) (so₁ n) * (T_int (lp n) z₀ (so₁ n).m 0 / T_int (lp n) z₀ (so₁ n).m (-1))) +
      (w n).2.1 * (η_area (lp n) (wr n) (so₁ n) * (T_int (lp n) z₀ (so₁ n).m 1 / T_int (lp n) z₀ (so₁ n).m (-1))) -
      ((w n).1 + (w n).2.1 * ξ_area (lp n) (wr n) (so₁ n)) +
      (R_1 op (lp n) (so₁ n).m / (μ n * (T_int (lp n) z₀ (so₁ n).m (-1) / η_area (lp n) (wr n) (so₁ n)))) := by
    filter_upwards [hasymp.1] with n hT
    dsimp only [L_crit, z₀, lp]; rw [hC_sub_eq n, hA n, hB n]
    field_simp [(hμ_pos n).ne', hT.2.1.ne', (hη_pos n).ne']; ring
  have ht1 : Tendsto (fun n => (w n).1 * (η_area (lp n) (wr n) (so₁ n) *
      (T_int (lp n) z₀ (so₁ n).m 0 / T_int (lp n) z₀ (so₁ n).m (-1)))) atTop (𝓝 0) := by
    simpa using hwA_t.mul hasymp.2.2.2.1
  have ht2 : Tendsto (fun n => (w n).2.1 * (η_area (lp n) (wr n) (so₁ n) *
      (T_int (lp n) z₀ (so₁ n).m 1 / T_int (lp n) z₀ (so₁ n).m (-1)))) atTop (𝓝 0) := by
    have hfac : Tendsto (fun n => η_area (lp n) (wr n) (so₁ n) *
        (T_int (lp n) z₀ (so₁ n).m 1 / T_int (lp n) z₀ (so₁ n).m (-1))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hasymp.2.2.2.1
        (hasymp.1.mono fun n hT => mul_nonneg (hη_pos n).le (div_nonneg hT.2.2.1 hT.2.1.le))
        (hasymp.1.mono fun n hT => mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hT.2.2.2 hT.2.1.le) (hη_pos n).le)
    simpa using hwB_t.mul hfac
  have ht3 : Tendsto (fun n => -((w n).1 + (w n).2.1 * ξ_area (lp n) (wr n) (so₁ n))) atTop
      (𝓝 (-(w₀.1 + w₀.2.1 * wellXiBnd b₀ c₀ s c_lim))) :=
    (hwA_t.add (hwB_t.mul hxi_t)).neg
  have ht4 : Tendsto (fun n => R_1 op (lp n) (so₁ n).m /
      (μ n * (T_int (lp n) z₀ (so₁ n).m (-1) / η_area (lp n) (wr n) (so₁ n)))) atTop (𝓝 0) := by
    let W := |w₀.1| + |w₀.2.1| + |w₀.2.2| + 1
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hasymp.2.2.2.2.const_mul (op.C_P * W)) (Eventually.of_forall fun _ => abs_nonneg _) (by
      filter_upwards [hev_dom, hasymp.1] with n hn hT
      dsimp only [Function.comp_def]
      rw [abs_div, abs_of_pos hn.1]
      calc |R_1 op (lp n) (so₁ n).m| / (μ n * (T_int (lp n) z₀ (so₁ n).m (-1) / η_area (lp n) (wr n) (so₁ n)))
          ≤ (op.C_P * (μ n * W)) / (μ n * (T_int (lp n) z₀ (so₁ n).m (-1) / η_area (lp n) (wr n) (so₁ n))) :=
            div_le_div_of_nonneg_right hn.2.2 hn.1.le
        _ = op.C_P * W * (η_area (lp n) (wr n) (so₁ n) / T_int (lp n) z₀ (so₁ n).m (-1)) := by
            field_simp [(hμ_pos n).ne', hT.2.1.ne', (hη_pos n).ne']
        _ ≤ op.C_P * W * ((1 + η_area (lp n) (wr n) (so₁ n)) / T_int (lp n) z₀ (so₁ n).m (-1)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hT.2.1.le)
              (mul_nonneg op.hC_P_pos.le (by positivity)))
  simpa using (((ht1.add ht2).add ht3).add ht4).congr'
    (hid.mono fun n hn => by dsimp only [z₀]; rw [hn, sub_eq_add_neg])

private lemma case_B_L_crit_div_Tm1_tendsto {b₀ c₀ s c_lim : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hc0_eq : c₀ = 0 → b₀ = -2)
    (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    (hc_lim : c_lim = if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ₁ : ℕ → Set (ℝ × ℝ)}
    (hΓ₁ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ₁ n) ∧ ∀ q ∈ Γ₁ n, 0 < s * q.1)
    (so₁ : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ₁ n))
    (hm₁0 : Tendsto (fun n => (so₁ n).m) atTop (𝓝 0))
    {μ : ℕ → ℝ} (hμ_pos : ∀ n, 0 < μ n)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w₀))
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2) :
    let lp := fun n => wellLienard c₀ s hs (p n) (hk n)
    (∀ᶠ n in atTop, 0 < μ n * T_int (lp n) (wellZ0 b₀ c₀ s) (so₁ n).m (-1) ∧
      floquetMultiplier (normalField (p n)) (Γ₁ n) = Real.exp (L_crit op (lp n) (so₁ n).m)) ∧
    Tendsto (fun n => L_crit op (lp n) (so₁ n).m / (μ n * T_int (lp n) (wellZ0 b₀ c₀ s) (so₁ n).m (-1)))
      atTop (𝓝 w₀.2.2) := by
  let z₀ := wellZ0 b₀ c₀ s; let lp := fun n => wellLienard c₀ s hs (p n) (hk n)
  obtain ⟨r, hr, b₁, hb₁, m_hi, hm_hi_pos, hm_hi_lt, _, _, _, _, hdom_all⟩ :=
    exists_outerDomMem_nhds hval hc0_eq hs hnot_pos hc_lim op
  have hB0 := eventually_B_tendsto_zero hval hc0_eq hs hnot_pos hp havail hk wr
    (fun n => (hΓ₁ n).1) (fun n => (hΓ₁ n).2)
  have hB_ev : ∀ᶠ n in atTop, |(lp n).B| < b₁ := by
    filter_upwards [hB0.eventually (Metric.ball_mem_nhds 0 hb₁)] with n hn
    simpa [Metric.mem_ball, Real.dist_eq] using hn
  have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩; exact hnot_pos ⟨rfl, hc⟩; rw [hc_lim] at hc_nn; simp [hc0] at hc_nn; linarith
  have hz₀_lt_P : z₀ < Real.sqrt (wellPlim b₀ c₀ s c_lim) := by
    rw [hc_lim]
    exact (wellZ0_lt_sqrt_wellPlim hval hs hnot_pos).trans
      (half_lt_self (Real.sqrt_pos.2 (well_limit_props hval hs (by rw [← hc_lim]; exact hnav_clim)).1))
  have h_e_gt : ∀ᶠ n in atTop, z₀ < (wr n).p_ν ^ (1 / (lp n).k) := by
    have hz_if : z₀ < Real.sqrt (wellPlim b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)) := by
      rwa [← hc_lim]
    exact (wellSeq_FParam_and_e_tendsto hval hc0_eq hs hnot_pos hp havail hk wr).2.eventually
      (Ioi_mem_nhds hz_if)
  have hasymp := boundary_eta_and_T_asymptotics hval hc0_eq hs hnot_pos hp havail hk
    (fun n => (hΓ₁ n).1) (fun n => (hΓ₁ n).2) so₁ hm₁0 hc_lim op
  have hwA_t : Tendsto (fun n => (w n).1) atTop (𝓝 w₀.1) := (continuous_fst.tendsto w₀).comp hw
  have hwB_t : Tendsto (fun n => (w n).2.1) atTop (𝓝 w₀.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto w₀).comp hw
  have hwC_t : Tendsto (fun n => (w n).2.2) atTop (𝓝 w₀.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto w₀).comp hw
  have hW_bd : ∀ᶠ n in atTop, |(w n).1| + |(w n).2.1| + |(w n).2.2| ≤ |w₀.1| + |w₀.2.1| + |w₀.2.2| + 1 := by
    filter_upwards [hwA_t.eventually (Metric.ball_mem_nhds w₀.1 (by norm_num : (0 : ℝ) < 1 / 3)),
      hwB_t.eventually (Metric.ball_mem_nhds w₀.2.1 (by norm_num : (0 : ℝ) < 1 / 3)),
      hwC_t.eventually (Metric.ball_mem_nhds w₀.2.2 (by norm_num : (0 : ℝ) < 1 / 3))] with n ha hb hc
    rw [Real.dist_eq] at ha hb hc
    linarith [abs_sub_abs_le_abs_sub (w n).1 w₀.1, abs_sub_abs_le_abs_sub (w n).2.1 w₀.2.1,
      abs_sub_abs_le_abs_sub (w n).2.2 w₀.2.2]
  have hev_dom : ∀ᶠ n in atTop,
      0 < μ n * T_int (lp n) z₀ (so₁ n).m (-1) ∧
      floquetMultiplier (normalField (p n)) (Γ₁ n) = Real.exp (L_crit op (lp n) (so₁ n).m) ∧
      |R_1 op (lp n) (so₁ n).m| ≤ op.C_P * (μ n * (|w₀.1| + |w₀.2.1| + |w₀.2.2| + 1)) := by
    filter_upwards [hp.eventually (Metric.ball_mem_nhds _ hr), hB_ev,
      hm₁0.eventually (Iio_mem_nhds hm_hi_pos), h_e_gt, hasymp.1, hW_bd] with n hnp hnB hmh he_gt hT hwbd
    obtain ⟨ib, _, _, _, _, hdom⟩ := hdom_all (p n) hnp (havail n) (hk n) (wr n) hnB
    have hfl := (singleOval_delta_bridge op (so₁ n) ib (so₁ n).hm_gt_a
      (hmh.trans hm_hi_lt) ((he_gt.trans_eq (so₁ n).he_eq.symm).trans (so₁ n).he_lt_n)
      (hdom _ (so₁ n).hm_gt_a hmh)).2.1
    have hR := (op.eq_Pouter _ (hdom _ (so₁ n).hm_gt_a hmh)).1
    have hnorm : ‖((lp n).A, (lp n).B, (lp n).C)‖ ≤ μ n * (|w₀.1| + |w₀.2.1| + |w₀.2.2| + 1) := by
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        hA n, hB n, hC n, abs_mul, abs_mul, abs_mul, abs_of_pos (hμ_pos n)]
      exact max_le (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (w n).2.1, abs_nonneg (w n).2.2]) (hμ_pos n).le)
        (max_le (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (w n).1, abs_nonneg (w n).2.2]) (hμ_pos n).le)
          (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (w n).1, abs_nonneg (w n).2.1]) (hμ_pos n).le))
    exact ⟨mul_pos (hμ_pos n) hT.2.1, hfl, hR.trans (mul_le_mul_of_nonneg_left hnorm op.hC_P_pos.le)⟩
  refine ⟨hev_dom.mono fun n hn => ⟨hn.1, hn.2.1⟩, ?_⟩
  have hid : ∀ᶠ n in atTop,
      L_crit op (lp n) (so₁ n).m / (μ n * T_int (lp n) z₀ (so₁ n).m (-1)) =
      (w n).1 * (T_int (lp n) z₀ (so₁ n).m 0 / T_int (lp n) z₀ (so₁ n).m (-1)) +
      (w n).2.1 * (T_int (lp n) z₀ (so₁ n).m 1 / T_int (lp n) z₀ (so₁ n).m (-1)) +
      (w n).2.2 + R_1 op (lp n) (so₁ n).m / (μ n * T_int (lp n) z₀ (so₁ n).m (-1)) := by
    filter_upwards [hasymp.1] with n hT
    dsimp only [L_crit, z₀, lp]; rw [hA n, hB n, hC n]
    field_simp [(hμ_pos n).ne', hT.2.1.ne']
  have ht1 : Tendsto (fun n => (w n).1 * (T_int (lp n) z₀ (so₁ n).m 0 / T_int (lp n) z₀ (so₁ n).m (-1))) atTop (𝓝 0) := by
    simpa using hwA_t.mul hasymp.2.1
  have ht2 : Tendsto (fun n => (w n).2.1 * (T_int (lp n) z₀ (so₁ n).m 1 / T_int (lp n) z₀ (so₁ n).m (-1))) atTop (𝓝 0) := by
    have hfac : Tendsto (fun n => T_int (lp n) z₀ (so₁ n).m 1 / T_int (lp n) z₀ (so₁ n).m (-1)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hasymp.2.1
        (hasymp.1.mono fun n hT => div_nonneg hT.2.2.1 hT.2.1.le)
        (hasymp.1.mono fun n hT => div_le_div_of_nonneg_right hT.2.2.2 hT.2.1.le)
    simpa using hwB_t.mul hfac
  have ht4 : Tendsto (fun n => R_1 op (lp n) (so₁ n).m / (μ n * T_int (lp n) z₀ (so₁ n).m (-1))) atTop (𝓝 0) := by
    let W := |w₀.1| + |w₀.2.1| + |w₀.2.2| + 1
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hasymp.2.2.1.const_mul (op.C_P * W)) (Eventually.of_forall fun _ => abs_nonneg _) (by
      filter_upwards [hev_dom, hasymp.1] with n hn hT
      dsimp only [Function.comp_def]
      rw [abs_div, abs_of_pos hn.1]
      calc |R_1 op (lp n) (so₁ n).m| / (μ n * T_int (lp n) z₀ (so₁ n).m (-1))
          ≤ (op.C_P * (μ n * W)) / (μ n * T_int (lp n) z₀ (so₁ n).m (-1)) :=
            div_le_div_of_nonneg_right hn.2.2 hn.1.le
        _ = op.C_P * W * (1 / T_int (lp n) z₀ (so₁ n).m (-1)) := by
            field_simp [(hμ_pos n).ne', hT.2.1.ne']
        _ ≤ op.C_P * W * (1 / T_int (lp n) z₀ (so₁ n).m (-1)) := le_rfl
        _ = op.C_P * W * (T_int (lp n) z₀ (so₁ n).m (-1))⁻¹ := by rw [one_div])
  simpa using (((ht1.add ht2).add hwC_t).add ht4).congr' (hid.mono fun n hn => by dsimp only [z₀]; rw [hn])

private lemma mRatio_deriv_neg_of_dist_eta_lower {b₀ c₀ s c_lim : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim)
    (hdist : s = -1 ∧ c₀ = 0 ∧ c_lim < 0)
    {w₀ : ℝ × ℝ × ℝ} (hwC_ne : w₀.2.2 ≠ 0)
    {h₀ : ℝ} (hh₀ : h₀ ∈ Set.Ico (wellHctr b₀ c₀ s c_lim) 0)
    (hm0 : mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2 h₀ = 0)
    (hdm0 : deriv (mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2) h₀ ≠ 0)
    (hη_ge : 4 / 3 ≤ -(w₀.1 + w₀.2.1 * wellXiBnd b₀ c₀ s c_lim) / w₀.2.2) :
    w₀.2.2 * deriv (mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2) h₀ < 0 := by
  let g : ℝ → ℝ := mRatio b₀ c₀ s c_lim (w₀.1 / w₀.2.2) (w₀.2.1 / w₀.2.2) 1
  have hg_eq : ∀ h, g h = mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2 h / w₀.2.2 := fun h => by
    dsimp [g, mRatio]; field_simp [hwC_ne]
  have hgd_eq : ∀ h, deriv g h = deriv (mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2) h / w₀.2.2 := fun h => by
    have heq : g = fun x => (1 / w₀.2.2) * mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2 x := funext fun x => by
      rw [hg_eq]; ring
    rw [heq, deriv_const_mul_field]; ring
  have hg0 : g h₀ = 0 := by rw [hg_eq, hm0, zero_div]
  have hg_lim : Tendsto g (𝓝[<] 0) (𝓝 (4 / 3 - -(w₀.1 + w₀.2.1 * wellXiBnd b₀ c₀ s c_lim) / w₀.2.2)) := by
    have hxi_t := (wellJ_bnd_tendsto hval hs hnav_clim).2.2.2.2.1
    have hη_t := (well_distant_limits hval hs hnav_clim hdist).2.2
    have h1 : Tendsto (fun h => w₀.1 / w₀.2.2 + (w₀.2.1 / w₀.2.2) * wellXi b₀ c₀ s c_lim h +
        (1 : ℝ) * wellEta b₀ c₀ s c_lim h) (𝓝[<] 0)
        (𝓝 (w₀.1 / w₀.2.2 + (w₀.2.1 / w₀.2.2) * wellXiBnd b₀ c₀ s c_lim + 1 * (4 / 3))) :=
      ((tendsto_const_nhds (x := w₀.1 / w₀.2.2)).add ((tendsto_const_nhds (x := w₀.2.1 / w₀.2.2)).mul hxi_t)).add
        ((tendsto_const_nhds (x := (1 : ℝ))).mul hη_t)
    have hlim_eq : w₀.1 / w₀.2.2 + (w₀.2.1 / w₀.2.2) * wellXiBnd b₀ c₀ s c_lim + 1 * (4 / 3) =
        4 / 3 - -(w₀.1 + w₀.2.1 * wellXiBnd b₀ c₀ s c_lim) / w₀.2.2 := by
      field_simp [hwC_ne]; ring
    rw [← hlim_eq]
    exact h1.congr fun h => by dsimp [g, mRatio]
  have hg_neg : deriv g h₀ < 0 := by
    by_contra hge
    have hgp : 0 < deriv g h₀ := lt_of_le_of_ne (not_lt.1 hge) (by rw [hgd_eq]; exact (div_ne_zero hdm0 hwC_ne).symm)
    have hanti := deriv_div_xi_strictAntiOn (wA := w₀.1 / w₀.2.2) (wB := w₀.2.1 / w₀.2.2)
      hval hs hnav_clim
    have hdx0 := (well_prop_curvature hval hs hnav_clim hh₀).2.2.2.2.1
    have hdiv0 : deriv g h₀ / deriv (wellXi b₀ c₀ s c_lim) h₀ < 0 := div_neg_of_pos_of_neg hgp hdx0
    have hderiv_pos : ∀ t ∈ Set.Icc h₀ 0, t < 0 → 0 < deriv g t := fun t ht hlt => by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact hgp
      · have h1 := hanti hh₀ ⟨hh₀.1.trans hgt.le, hlt⟩ hgt
        have hdt := (well_prop_curvature hval hs hnav_clim ⟨hh₀.1.trans hgt.le, hlt⟩).2.2.2.2.1
        exact lt_of_not_ge fun hle => (h1.trans hdiv0).not_ge (div_nonneg_of_nonpos hle hdt.le)
    have hmono : ∀ b ∈ Set.Ioo h₀ 0, StrictMonoOn g (Set.Icc h₀ b) := fun b hb =>
      strictMonoOn_of_deriv_pos (convex_Icc h₀ b)
        (fun t ht => (mRatio_analyticAt hval hs hnav_clim ⟨hh₀.1.trans ht.1, ht.2.trans_lt hb.2⟩).continuousAt.continuousWithinAt)
        fun t ht => by
          rw [interior_Icc] at ht
          exact hderiv_pos t ⟨ht.1.le, ht.2.le.trans hb.2.le⟩ (ht.2.trans hb.2)
    let b₁ : ℝ := h₀ / 2
    have hb₁_mem : b₁ ∈ Set.Ioo h₀ 0 := by dsimp [b₁]; exact ⟨by linarith [hh₀.2], by linarith [hh₀.2]⟩
    have hb₁_pos : 0 < g b₁ := by
      have := (hmono b₁ hb₁_mem) ⟨le_rfl, hb₁_mem.1.le⟩ ⟨hb₁_mem.1.le, le_rfl⟩ hb₁_mem.1
      rwa [hg0] at this
    have h_ev : ∀ᶠ t in 𝓝[<] 0, g b₁ ≤ g t := by
      filter_upwards [Ico_mem_nhdsLT hb₁_mem.2] with t ht
      have ht_mem : t ∈ Set.Ioo h₀ 0 := ⟨hb₁_mem.1.trans_le ht.1, ht.2⟩
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact le_rfl
      · exact ((hmono t ht_mem) ⟨hb₁_mem.1.le, hlt.le⟩ ⟨(hb₁_mem.1.trans hlt).le, le_rfl⟩ hlt).le
    have hlim_pos : 0 < 4 / 3 - -(w₀.1 + w₀.2.1 * wellXiBnd b₀ c₀ s c_lim) / w₀.2.2 :=
      hb₁_pos.trans_le (ge_of_tendsto hg_lim h_ev)
    linarith
  have hmul_div : w₀.2.2 ^ 2 * (deriv (mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2) h₀ / w₀.2.2) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hwC_ne) (by rwa [← hgd_eq])
  convert hmul_div using 1; field_simp [hwC_ne]

private lemma nested_pair_case_B_Cne {b₀ c₀ s c_lim : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    (hc_lim : c_lim = if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)
    (hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim)
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {μ : ℕ → ℝ} (hμ_pos : ∀ n, 0 < μ n)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw_tend : Tendsto w atTop (𝓝 w₀)) (hwC0 : w₀.2.2 ≠ 0)
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2)
    {Γ₁ Γ₂ : ℕ → Set (ℝ × ℝ)}
    (hΓ₁ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ₁ n) ∧ ∀ q ∈ Γ₁ n, 0 < s * q.1)
    (hΓ₂ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ₂ n) ∧ ∀ q ∈ Γ₂ n, 0 < s * q.1)
    (so₁ : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ₁ n))
    (hm₁0 : Tendsto (fun n => (so₁ n).m) atTop (𝓝 0))
    {h₂ : ℝ} (hh₂ : h₂ ∈ Set.Ico (wellHctr b₀ c₀ s c_lim) 0)
    (hm0_2 : mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2 h₂ = 0)
    (hdm0_2 : deriv (mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2) h₂ ≠ 0)
    (hu₂_ev : ∀ᶠ n in atTop, 0 < (floquetMultiplier (normalField (p n)) (Γ₂ n) - 1) *
      (μ n * deriv (mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2) h₂))
    (hfail : ∀ n, ¬ ((IsAttracting (normalField (p n)) (Γ₁ n) ∧ IsRepelling (normalField (p n)) (Γ₂ n)) ∨
      (IsRepelling (normalField (p n)) (Γ₁ n) ∧ IsAttracting (normalField (p n)) (Γ₂ n)))) : False := by
  have hμ_ne : ∀ n, μ n ≠ 0 := fun n => (hμ_pos n).ne'
  have hlim1 := case_B_L_crit_div_Tm1_tendsto hval hc0_eq hs hnot_pos hc_lim op hp havail hk
    hΓ₁ so₁ hm₁0 hμ_pos hw_tend hA hB hC
  have hbal := boundary_area_limits hval hc0_eq hs hnot_pos hp havail hk (fun n => (hΓ₁ n).1)
    (fun n => (hΓ₁ n).2) so₁ hm₁0
  have hwA_t : Tendsto (fun n => (w n).1) atTop (𝓝 w₀.1) := (continuous_fst.tendsto w₀).comp hw_tend
  have hwB_t : Tendsto (fun n => (w n).2.1) atTop (𝓝 w₀.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto w₀).comp hw_tend
  have hwC_t : Tendsto (fun n => (w n).2.2) atTop (𝓝 w₀.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto w₀).comp hw_tend
  set lim_η := -(w₀.1 + w₀.2.1 * wellXiBnd b₀ c₀ s c_lim) / w₀.2.2
  have hxi_t : Tendsto (fun n => ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so₁ n)) atTop
      (𝓝 (wellXiBnd b₀ c₀ s c_lim)) := by
    rw [hc_lim]; exact hbal.2.2.2.1
  have hη_lim_t : Tendsto (fun n => η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so₁ n)) atTop
      (𝓝 lim_η) := by
    have hratio : Tendsto (fun n => -((w n).1 + (w n).2.1 * ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so₁ n)) /
        (w n).2.2) atTop (𝓝 lim_η) :=
      ((hwA_t.add (hwB_t.mul hxi_t)).neg).div hwC_t hwC0
    refine hratio.congr' ?_
    filter_upwards [hwC_t (isOpen_ne.mem_nhds hwC0)] with n hnC
    have hba := (area_balance (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so₁ n)).2
    rw [hA n, hB n, hC n] at hba
    have hba' : (w n).1 + (w n).2.1 * ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so₁ n) +
        (w n).2.2 * η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so₁ n) = 0 :=
      (mul_eq_zero.1 (by linarith [hba] : μ n * _ = 0)).resolve_left (hμ_ne n)
    rw [div_eq_iff hnC]
    linarith [mul_comm (w n).2.2 (η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so₁ n))]
  have hdist : s = -1 ∧ c₀ = 0 := by
    by_contra hnot_d
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((tendsto_atTop.1 (hbal.2.2.2.2.1 hnot_d) (lim_η + 2)).and
        (hη_lim_t.eventually (Iio_mem_nhds (by linarith : lim_η < lim_η + 1))))
    linarith [hN N le_rfl]
  have hc_lim_neg : c_lim < 0 := by simp [hc_lim, hdist]
  have hη_ge : 4 / 3 ≤ lim_η := by
    by_contra hlt; push Not at hlt
    let ε := (4 / 3 - lim_η) / 2
    have hev := (hbal.2.2.2.2.2 hdist ε (by dsimp [ε]; linarith)).and
      (hη_lim_t.eventually (Iio_mem_nhds (by dsimp [ε]; linarith : lim_η < lim_η + ε)))
    obtain ⟨n, hn1, hn2⟩ := hev.exists
    dsimp [ε] at hn1 hn2; linarith
  have hprod_dm : w₀.2.2 * deriv (mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2) h₂ < 0 :=
    mRatio_deriv_neg_of_dist_eta_lower hval hs hnav_clim ⟨hdist.1, hdist.2, hc_lim_neg⟩ hwC0 hh₂ hm0_2 hdm0_2 hη_ge
  rcases lt_or_gt_of_ne hwC0 with hwCn | hwCp
  · obtain ⟨n, ⟨hpos_den, hfl₁⟩, hL_div, hfl₂⟩ := (hlim1.1.and ((hlim1.2.eventually (Iio_mem_nhds hwCn)).and hu₂_ev)).exists
    have hL_neg : L_crit op (wellLienard c₀ s hs (p n) (hk n)) (so₁ n).m < 0 := neg_of_div_neg_left hL_div hpos_den.le
    have hfl₁_neg : floquetMultiplier (normalField (p n)) (Γ₁ n) - 1 < 0 := by
      rw [hfl₁]; exact sub_neg.2 (Real.exp_lt_one_iff.2 hL_neg)
    have hdm_pos : 0 < deriv (mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2) h₂ := pos_of_mul_neg_right hprod_dm hwCn.le
    have hfl₂_pos : 0 < floquetMultiplier (normalField (p n)) (Γ₂ n) - 1 :=
      pos_of_mul_pos_left hfl₂ (mul_pos (hμ_pos n) hdm_pos).le
    exact hfail n (opposite_stability_of_mul_neg (floquetMultiplier_pos (hΓ₁ n).1)
      (floquetMultiplier_pos (hΓ₂ n).1) (mul_neg_of_neg_of_pos hfl₁_neg hfl₂_pos))
  · obtain ⟨n, ⟨hpos_den, hfl₁⟩, hL_div, hfl₂⟩ := (hlim1.1.and ((hlim1.2.eventually (Ioi_mem_nhds hwCp)).and hu₂_ev)).exists
    have hL_pos : 0 < L_crit op (wellLienard c₀ s hs (p n) (hk n)) (so₁ n).m :=
      (div_pos_iff.1 hL_div).elim (fun h => h.1) (fun h => absurd hpos_den (not_lt.2 h.2.le))
    have hfl₁_pos : 0 < floquetMultiplier (normalField (p n)) (Γ₁ n) - 1 := by
      rw [hfl₁]; exact sub_pos.2 (Real.one_lt_exp_iff.2 hL_pos)
    have hdm_neg : deriv (mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2) h₂ < 0 := neg_of_mul_neg_right hprod_dm hwCp.le
    have hfl₂_neg : floquetMultiplier (normalField (p n)) (Γ₂ n) - 1 < 0 :=
      neg_of_mul_pos_left hfl₂ (mul_neg_of_pos_of_neg (hμ_pos n) hdm_neg).le
    exact hfail n (opposite_stability_of_mul_neg (floquetMultiplier_pos (hΓ₁ n).1)
      (floquetMultiplier_pos (hΓ₂ n).1) (mul_neg_of_pos_of_neg hfl₁_pos hfl₂_neg))

private lemma nested_pair_case_B {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {μ : ℕ → ℝ} (hμ_pos : ∀ n, 0 < μ n) (hμ_tend : Tendsto μ atTop (𝓝 0))
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw_tend : Tendsto w atTop (𝓝 w₀))
    (hw_ne : w₀.1 ≠ 0 ∨ w₀.2.1 ≠ 0 ∨ w₀.2.2 ≠ 0)
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2)
    {Γ₁ Γ₂ : ℕ → Set (ℝ × ℝ)}
    (hΓ₁ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ₁ n) ∧ ∀ q ∈ Γ₁ n, 0 < s * q.1)
    (hΓ₂ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ₂ n) ∧ ∀ q ∈ Γ₂ n, 0 < s * q.1)
    (so₁ : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ₁ n))
    (so₂ : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ₂ n))
    (hm₁0 : Tendsto (fun n => (so₁ n).m) atTop (𝓝 0))
    {m₂ : ℝ} (hm₂_t : Tendsto (fun n => (so₂ n).m) atTop (𝓝 m₂)) (hm₂_pos : 0 < m₂)
    (hfail : ∀ n, ¬ ((IsAttracting (normalField (p n)) (Γ₁ n) ∧ IsRepelling (normalField (p n)) (Γ₂ n)) ∨
      (IsRepelling (normalField (p n)) (Γ₁ n) ∧ IsAttracting (normalField (p n)) (Γ₂ n)))) : False := by
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩; exact hnot_pos ⟨rfl, hc⟩; simp [c_lim, hc0] at hc_nn; linarith
  have hve₂ := singleOval_v_e_tendsto hval hc0_eq hs hnot_pos hp havail hk
    (fun n => (hΓ₂ n).1) (fun n => (hΓ₂ n).2) so₂ hm₂_t
  let h₂ : ℝ := wellV0 b₀ c₀ s c_lim (m₂ ^ 2)
  have hh₂_bel : h₂ < 0 := lt_of_le_of_ne hve₂.2.1.2 fun h0 => hm₂_pos.ne' (hve₂.2.2.1.1 h0)
  have hμ_ne : ∀ n, μ n ≠ 0 := fun n => (hμ_pos n).ne'
  obtain ⟨H2, wH2, hH2_mem, hH2_van, hH2_sum, hH2_eq⟩ := below_group_mult hval hc0_eq hs hnot_pos hp havail hk wr
    hμ_tend hμ_ne hw_tend hA hB hC ({0} : Finset (Fin 1)) (fun _ n => Γ₂ n) (fun _ n => hΓ₂ n)
    (fun _ i j hij => absurd (Fin.ext (by omega)) hij) (fun _ => so₂) (fun _ => 1)
    (fun _ => le_rfl) (fun _ => by decide) (fun _ n => one_le_limitCycleMultiplicity (hΓ₂ n).1)
    (fun _ => hm₂_t) (fun _ _ => hh₂_bel)
    (by decide : 1 ≤ 3) (by simp)
  have hh₂_in : h₂ ∈ H2 := by rw [hH2_eq]; exact Finset.mem_image.2 ⟨0, Finset.mem_singleton_self 0, rfl⟩
  have hm0_2 : mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2 h₂ = 0 := by
    simpa using (hH2_van h₂ hh₂_in).2 0 (hH2_van h₂ hh₂_in).1
  have hdm0_2 : deriv (mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2) h₂ ≠ 0 := by
    intro hd0
    let wH2' : ℝ → ℕ := fun _ => 2
    exact lem_one_two_below hval hc0_eq hs hnot_pos hp havail hk (fun n => (hΓ₁ n).1) (fun n => (hΓ₁ n).2)
      so₁ hm₁0 hμ_ne hw_tend hw_ne hA hB hC {h₂} wH2'
      (fun h hh => by simp only [Finset.mem_singleton] at hh; rw [hh]; exact ⟨hve₂.2.1.1, hh₂_bel⟩)
      (fun h hh => by
        simp only [Finset.mem_singleton] at hh; subst hh
        refine ⟨by norm_num, fun j hj => ?_⟩
        rcases j with _ | j
        · simpa [iteratedDeriv_zero] using hm0_2
        · dsimp [wH2'] at hj
          have hj1 : j = 0 := by omega
          subst hj1; simpa [iteratedDeriv_one] using hd0)
      (by simp [wH2'])
  obtain ⟨U_fp, U_w, r_μ, r_u, δ_e, hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, hδ_e, hsign_2⟩ :=
    below_boundary_stability_sign hval hs hnav_clim w₀ ⟨hve₂.2.1.1, hh₂_bel⟩ hm0_2 hdm0_2
  have hfp_e := wellSeq_FParam_and_e_tendsto hval hc0_eq hs hnot_pos hp havail hk wr
  let u₂ := Real.sqrt (h₂ - wellHctr b₀ c₀ s c_lim)
  have hu₂_ev : ∀ᶠ n in atTop,
      0 < (floquetMultiplier (normalField (p n)) (Γ₂ n) - 1) *
        (μ n * deriv (mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2) h₂) := by
    have hev := (hfp_e.1.eventually (hU_fp.mem_nhds hfp₀)).and ((hw_tend.eventually (hU_w.mem_nhds hw₀)).and
      ((hμ_tend.eventually (Metric.ball_mem_nhds 0 hr_μ)).and ((hfp_e.2.eventually (Metric.ball_mem_nhds _ hδ_e)).and
      ((hve₂.2.2.2.2.1.eventually (Metric.ball_mem_nhds u₂ hr_u)).and
      (hve₂.2.2.2.2.2.neg.eventually (Metric.ball_mem_nhds (-u₂) hr_u))))))
    refine hev.mono fun n ⟨hn_fp, hn_w, hn_μ, hn_e, hn_up, hn_un⟩ => ?_
    exact (hsign_2 (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so₂ n) (w n) (μ n)
      hn_fp hn_w hn_μ (hμ_ne n) (hA n) (hB n) (hC n) hn_e hn_up fun hu0 => by
        have hn_un' : -(so₂ n).v_neg (so₂ n).e ∈ Metric.ball (-Real.sqrt (h₂ - wellHctr b₀ c₀ s c_lim)) r_u := hn_un
        rwa [hu0, neg_zero] at hn_un').2
  have hz₀_lt_P : wellZ0 b₀ c₀ s < Real.sqrt (wellPlim b₀ c₀ s c_lim) :=
    (wellZ0_lt_sqrt_wellPlim hval hs hnot_pos).trans
      (half_lt_self (Real.sqrt_pos.2 (well_limit_props hval hs hnav_clim).1))
  obtain ⟨op⟩ := exists_outerPassage hval hs hnav_clim (wellZ0_pos hval hs hnot_pos) hz₀_lt_P
  by_cases hwC0 : w₀.2.2 = 0
  · have hwB_ne : w₀.2.1 ≠ 0 := by
      intro hB0; simp only [mRatio, hB0, hwC0, zero_mul, add_zero] at hm0_2
      rcases hw_ne with h | h | h; exact h hm0_2; exact h hB0; exact h hwC0
    have hlim1 := case_B_L_crit_div_eta_tendsto hval hc0_eq hs hnot_pos (rfl : c_lim = _) op hp havail hk
      hΓ₁ so₁ hm₁0 hμ_pos hw_tend hA hB hC
    have hxi_lt := (wellJ_bnd_tendsto hval hs hnav_clim).2.2.2.2.2 h₂ ⟨hve₂.2.1.1, hh₂_bel⟩
    have hsum_eq : -(w₀.1 + w₀.2.1 * wellXiBnd b₀ c₀ s c_lim) =
        w₀.2.1 * (wellXi b₀ c₀ s c_lim h₂ - wellXiBnd b₀ c₀ s c_lim) := by
      simp only [mRatio, hwC0, zero_mul, add_zero] at hm0_2; linarith
    have hd_eq : deriv (mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2) h₂ =
        w₀.2.1 * deriv (wellXi b₀ c₀ s c_lim) h₂ := by
      rw [deriv_mRatio hval hs hnav_clim ⟨hve₂.2.1.1, hh₂_bel⟩, hwC0, zero_mul, add_zero]
    have hdx_neg := (well_prop_curvature hval hs hnav_clim ⟨hve₂.2.1.1, hh₂_bel⟩).2.2.2.2.1
    rcases lt_or_gt_of_ne hwB_ne with hwBn | hwBp
    · have ht_neg : -(w₀.1 + w₀.2.1 * wellXiBnd b₀ c₀ s c_lim) < 0 := by
        rw [hsum_eq]; exact mul_neg_of_neg_of_pos hwBn (sub_pos.2 hxi_lt)
      obtain ⟨n, ⟨hpos_den, hfl₁⟩, hL_div, hfl₂⟩ := (hlim1.1.and ((hlim1.2.eventually (Iio_mem_nhds ht_neg)).and hu₂_ev)).exists
      have hfl₁_neg : floquetMultiplier (normalField (p n)) (Γ₁ n) - 1 < 0 := by
        rw [hfl₁]; exact sub_neg.2 (Real.exp_lt_one_iff.2 (neg_of_div_neg_left hL_div hpos_den.le))
      have hfl₂_pos : 0 < floquetMultiplier (normalField (p n)) (Γ₂ n) - 1 :=
        pos_of_mul_pos_left hfl₂ (mul_pos (hμ_pos n) (by rw [hd_eq]; exact mul_pos_of_neg_of_neg hwBn hdx_neg)).le
      exact hfail n (opposite_stability_of_mul_neg (floquetMultiplier_pos (hΓ₁ n).1)
        (floquetMultiplier_pos (hΓ₂ n).1) (mul_neg_of_neg_of_pos hfl₁_neg hfl₂_pos))
    · have ht_pos : 0 < -(w₀.1 + w₀.2.1 * wellXiBnd b₀ c₀ s c_lim) := by
        rw [hsum_eq]; exact mul_pos hwBp (sub_pos.2 hxi_lt)
      obtain ⟨n, ⟨hpos_den, hfl₁⟩, hL_div, hfl₂⟩ := (hlim1.1.and ((hlim1.2.eventually (Ioi_mem_nhds ht_pos)).and hu₂_ev)).exists
      have hfl₁_pos : 0 < floquetMultiplier (normalField (p n)) (Γ₁ n) - 1 := by
        rw [hfl₁]; exact sub_pos.2 (Real.one_lt_exp_iff.2
          ((div_pos_iff.1 hL_div).elim (fun h => h.1) (fun h => absurd hpos_den (not_lt.2 h.2.le))))
      have hfl₂_neg : floquetMultiplier (normalField (p n)) (Γ₂ n) - 1 < 0 :=
        neg_of_mul_pos_left hfl₂ (mul_neg_of_pos_of_neg (hμ_pos n) (by rw [hd_eq]; exact mul_neg_of_pos_of_neg hwBp hdx_neg)).le
      exact hfail n (opposite_stability_of_mul_neg (floquetMultiplier_pos (hΓ₁ n).1)
        (floquetMultiplier_pos (hΓ₂ n).1) (mul_neg_of_pos_of_neg hfl₁_pos hfl₂_neg))
  · exact nested_pair_case_B_Cne hval hc0_eq hs hnot_pos (rfl : c_lim = _) hnav_clim op hp havail hk
      hμ_pos hw_tend hwC0 hA hB hC hΓ₁ hΓ₂ so₁ hm₁0 ⟨hve₂.2.1.1, hh₂_bel⟩ hm0_2 hdm0_2 hu₂_ev hfail

private lemma mRatio_two_roots_deriv_mul_neg {b₀ c₀ s c_lim : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim)
    {w₀ : ℝ × ℝ × ℝ} (hw_ne : w₀.1 ≠ 0 ∨ w₀.2.1 ≠ 0 ∨ w₀.2.2 ≠ 0)
    (H : Finset ℝ) (wH : ℝ → ℕ)
    (hH_mem : ∀ h ∈ H, h ∈ Set.Ico (wellHctr b₀ c₀ s c_lim) 0)
    (hH_van : ∀ h ∈ H, 1 ≤ wH h ∧
      ∀ j < wH h, iteratedDeriv j (mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2) h = 0)
    (hH_sum : 2 ≤ ∑ h ∈ H, min 3 (wH h))
    {h₁ h₂ : ℝ} (hh_lt : h₂ < h₁) (hh₁_in : h₁ ∈ H) (hh₂_in : h₂ ∈ H)
    (hH_sub : ∀ y ∈ H, y = h₁ ∨ y = h₂) :
    let f := mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2
    f h₁ = 0 ∧ f h₂ = 0 ∧ deriv f h₁ ≠ 0 ∧ deriv f h₂ ≠ 0 ∧ deriv f h₂ * deriv f h₁ < 0 := by
  dsimp only
  let f : ℝ → ℝ := mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2
  have hf₁ : f h₁ = 0 := by simpa using (hH_van h₁ hh₁_in).2 0 (hH_van h₁ hh₁_in).1
  have hf₂ : f h₂ = 0 := by simpa using (hH_van h₂ hh₂_in).2 0 (hH_van h₂ hh₂_in).1
  have hh₁_m := hH_mem h₁ hh₁_in; have hh₂_m := hH_mem h₂ hh₂_in
  have hno_root : ∀ x ∈ Set.Ioo h₂ h₁, f x ≠ 0 := fun x hx hfx => by
    let H' := insert x H
    let wH' : ℝ → ℕ := fun y => if y ∈ H then wH y else 1
    have hx_nH : x ∉ H := fun hxH => by rcases hH_sub x hxH with rfl | rfl <;> linarith [hx.1, hx.2]
    have hsum3 : 3 ≤ ∑ y ∈ H', min 3 (wH' y) := by
      rw [Finset.sum_insert hx_nH]
      have hwHx : min 3 (wH' x) = 1 := by simp [wH', hx_nH]
      have heq_H : ∑ y ∈ H, min 3 (wH' y) = ∑ y ∈ H, min 3 (wH y) := Finset.sum_congr rfl fun y hy => by simp [wH', hy]
      omega
    have hle2 := m_lin_at_most_two_zeros hval hs hnav_clim hw_ne H' wH'
      (fun y hy => by rcases Finset.mem_insert.1 hy with rfl | hyH; exact ⟨hh₂_m.1.trans hx.1.le, hx.2.trans hh₁_m.2⟩; exact hH_mem y hyH)
      (fun y hy => by
        rcases Finset.mem_insert.1 hy with rfl | hyH
        · refine ⟨by simp [wH', hx_nH], fun j hj => ?_⟩
          have hj0 : j = 0 := by simp [wH', hx_nH] at hj; omega
          rw [hj0]; simpa using hfx
        · simpa [wH', hyH] using hH_van y hyH)
    omega
  have hdf_ne : ∀ {a b : ℝ}, a ∈ H → b ∈ H → a ≠ b → deriv f a ≠ 0 := fun {a b} ha hb hab hd => by
    let wH' : ℝ → ℕ := fun y => if y = a then max 2 (wH y) else wH y
    have hsum3 : 3 ≤ ∑ y ∈ H, min 3 (wH' y) := by
      have hwb : 1 ≤ min 3 (wH' b) := by simp [wH', hab.symm]; have := (hH_van b hb).1; omega
      have hwa : 2 ≤ min 3 (wH' a) := by simp [wH']
      have hle : min 3 (wH' a) + min 3 (wH' b) ≤ ∑ y ∈ H, min 3 (wH' y) := by
        rw [← Finset.add_sum_erase H (fun y => min 3 (wH' y)) ha]
        exact add_le_add le_rfl (Finset.single_le_sum (f := fun y => min 3 (wH' y))
          (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨hab.symm, hb⟩))
      omega
    have hle2 := m_lin_at_most_two_zeros hval hs hnav_clim hw_ne H wH' hH_mem fun y hy => by
      by_cases hya : y = a
      · subst hya; refine ⟨by simp [wH'], fun j hj => ?_⟩
        have hwy1 := (hH_van y hy).1
        rcases lt_or_ge j (wH y) with hj0 | hj1
        · exact (hH_van y hy).2 j hj0
        · have hw_lt : wH y ≤ 1 := by simp [wH'] at hj; omega
          have hj_eq : j = 1 := by simp [wH'] at hj; omega
          subst hj_eq; simpa [iteratedDeriv_one] using hd
      · simpa [wH', hya] using hH_van y hy
    omega
  have hdf₁ := hdf_ne hh₁_in hh₂_in hh_lt.ne'
  have hdf₂ := hdf_ne hh₂_in hh₁_in hh_lt.ne
  let P : ℝ → ℝ := fun x => x + f x
  have hP_cont : ContinuousOn P (Set.Icc h₂ h₁) := fun x hx =>
    (continuousAt_id.add (mRatio_analyticAt hval hs hnav_clim ⟨hh₂_m.1.trans hx.1, hx.2.trans_lt hh₁_m.2⟩).continuousAt).continuousWithinAt
  have hP_d1 : HasDerivAt P (1 + deriv f h₁) h₁ :=
    (hasDerivAt_id h₁).add (mRatio_analyticAt hval hs hnav_clim hh₁_m).differentiableAt.hasDerivAt
  have hP_d2 : HasDerivAt P (1 + deriv f h₂) h₂ :=
    (hasDerivAt_id h₂).add (mRatio_analyticAt hval hs hnav_clim hh₂_m).differentiableAt.hasDerivAt
  have hmul : deriv f h₂ * deriv f h₁ < 0 := by
    simpa [add_sub_cancel_left] using adjacent_hyperbolic_roots_opposite_sign hh_lt hP_cont
      (by simp [P, hf₂]) (by simp [P, hf₁]) (fun x hx hPx => hno_root x hx (by simpa [P] using hPx))
      hP_d2 hP_d1 (by simpa using hdf₂) (by simpa using hdf₁)
  exact ⟨hf₁, hf₂, hdf₁, hdf₂, hmul⟩

private lemma nested_pair_case_C {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {μ : ℕ → ℝ} (hμ_pos : ∀ n, 0 < μ n) (hμ_tend : Tendsto μ atTop (𝓝 0))
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw_tend : Tendsto w atTop (𝓝 w₀))
    (hw_ne : w₀.1 ≠ 0 ∨ w₀.2.1 ≠ 0 ∨ w₀.2.2 ≠ 0)
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2)
    {Γ₁ Γ₂ : ℕ → Set (ℝ × ℝ)}
    (hΓ₁ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ₁ n) ∧ ∀ q ∈ Γ₁ n, 0 < s * q.1)
    (hΓ₂ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ₂ n) ∧ ∀ q ∈ Γ₂ n, 0 < s * q.1)
    (hΓ_ne : ∀ n, Γ₁ n ≠ Γ₂ n)
    (so₁ : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ₁ n))
    (so₂ : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ₂ n))
    {m₁ m₂ : ℝ} (hm₁_t : Tendsto (fun n => (so₁ n).m) atTop (𝓝 m₁))
    (hm₂_t : Tendsto (fun n => (so₂ n).m) atTop (𝓝 m₂))
    (hh_lt : wellV0 b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) (m₂ ^ 2) <
      wellV0 b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) (m₁ ^ 2))
    (hh₁_bel : wellV0 b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) (m₁ ^ 2) < 0)
    (hfail : ∀ n, ¬ ((IsAttracting (normalField (p n)) (Γ₁ n) ∧ IsRepelling (normalField (p n)) (Γ₂ n)) ∨
      (IsRepelling (normalField (p n)) (Γ₁ n) ∧ IsAttracting (normalField (p n)) (Γ₂ n)))) : False := by
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩; exact hnot_pos ⟨rfl, hc⟩; simp [c_lim, hc0] at hc_nn; linarith
  have hve₁ := singleOval_v_e_tendsto hval hc0_eq hs hnot_pos hp havail hk
    (fun n => (hΓ₁ n).1) (fun n => (hΓ₁ n).2) so₁ hm₁_t
  have hve₂ := singleOval_v_e_tendsto hval hc0_eq hs hnot_pos hp havail hk
    (fun n => (hΓ₂ n).1) (fun n => (hΓ₂ n).2) so₂ hm₂_t
  let h₁ := wellV0 b₀ c₀ s c_lim (m₁ ^ 2); let h₂ := wellV0 b₀ c₀ s c_lim (m₂ ^ 2)
  have hμ_ne : ∀ n, μ n ≠ 0 := fun n => (hμ_pos n).ne'
  let Γp : Fin 2 → ℕ → Set (ℝ × ℝ) := fun i n => if i = 0 then Γ₁ n else Γ₂ n
  let sop : ∀ i n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γp i n) := fun i n =>
    match i with | ⟨0, _⟩ => so₁ n | ⟨1, _⟩ => so₂ n
  have hΓp_orb : ∀ i n, IsPeriodicOrbit (normalField (p n)) (Γp i n) ∧ ∀ q ∈ Γp i n, 0 < s * q.1 := fun i n => by
    fin_cases i; exact hΓ₁ n; exact hΓ₂ n
  have hΓp_inj : ∀ n i j, i ≠ j → Γp i n ≠ Γp j n := fun n i j hij => by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; exact hΓ_ne n; exact (hΓ_ne n).symm
  have hmp_t : ∀ i, Tendsto (fun n => (sop i n).m) atTop (𝓝 (if i = 0 then m₁ else m₂)) := fun i => by
    fin_cases i; exact hm₁_t; exact hm₂_t
  obtain ⟨H, wH, hH_mem, hH_van, hH_sum, hH_eq⟩ := below_group_mult hval hc0_eq hs hnot_pos hp havail hk wr
    hμ_tend hμ_ne hw_tend hA hB hC Finset.univ Γp hΓp_orb hΓp_inj sop (fun _ => 1)
    (fun _ => le_rfl) (fun _ => by decide) (fun i n => one_le_limitCycleMultiplicity (hΓp_orb i n).1)
    hmp_t (fun i _ => by fin_cases i; exact hh₁_bel; exact hh_lt.trans hh₁_bel)
    (by decide : 2 ≤ 3) (by simp)
  have hh₁_in : h₁ ∈ H := by rw [hH_eq]; exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, by dsimp [h₁]⟩
  have hh₂_in : h₂ ∈ H := by rw [hH_eq]; exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, by dsimp [h₂]⟩
  have hH_sub : ∀ y ∈ H, y = h₁ ∨ y = h₂ := fun y hy => by
    rw [hH_eq] at hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    fin_cases i
    · left; dsimp [h₁]
    · right; dsimp [h₂]
  obtain ⟨hf₁, hf₂, hdf₁, hdf₂, hmul_df⟩ := mRatio_two_roots_deriv_mul_neg hval hs hnav_clim hw_ne
    H wH hH_mem hH_van hH_sum hh_lt hh₁_in hh₂_in hH_sub
  obtain ⟨U_fp1, U_w1, r_μ1, r_u1, δ_e1, hU_fp1, hfp₀1, hU_w1, hw₀1, hr_μ1, hr_u1, hδ_e1, hs1⟩ :=
    below_boundary_stability_sign hval hs hnav_clim w₀ ⟨hve₁.2.1.1, hh₁_bel⟩ hf₁ hdf₁
  obtain ⟨U_fp2, U_w2, r_μ2, r_u2, δ_e2, hU_fp2, hfp₀2, hU_w2, hw₀2, hr_μ2, hr_u2, hδ_e2, hs2⟩ :=
    below_boundary_stability_sign hval hs hnav_clim w₀ ⟨hve₂.2.1.1, hh_lt.trans hh₁_bel⟩ hf₂ hdf₂
  have hfp_e := wellSeq_FParam_and_e_tendsto hval hc0_eq hs hnot_pos hp havail hk wr
  let u₁ := Real.sqrt (h₁ - wellHctr b₀ c₀ s c_lim); let u₂ := Real.sqrt (h₂ - wellHctr b₀ c₀ s c_lim)
  have hev := (hfp_e.1.eventually ((hU_fp1.inter hU_fp2).mem_nhds ⟨hfp₀1, hfp₀2⟩)).and
    ((hw_tend.eventually ((hU_w1.inter hU_w2).mem_nhds ⟨hw₀1, hw₀2⟩)).and
    ((hμ_tend.eventually (Metric.ball_mem_nhds 0 (lt_min hr_μ1 hr_μ2))).and
    ((hfp_e.2.eventually (Metric.ball_mem_nhds _ (lt_min hδ_e1 hδ_e2))).and
    ((hve₁.2.2.2.2.1.eventually (Metric.ball_mem_nhds u₁ hr_u1)).and
    ((hve₁.2.2.2.2.2.neg.eventually (Metric.ball_mem_nhds (-u₁) hr_u1)).and
    ((hve₂.2.2.2.2.1.eventually (Metric.ball_mem_nhds u₂ hr_u2)).and
    (hve₂.2.2.2.2.2.neg.eventually (Metric.ball_mem_nhds (-u₂) hr_u2))))))))
  obtain ⟨n, hn_fp, hn_w, hn_μ, hn_e, hn_up1, hn_un1, hn_up2, hn_un2⟩ := hev.exists
  have hfl1 := (hs1 (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so₁ n) (w n) (μ n)
    hn_fp.1 hn_w.1 (Metric.ball_subset_ball (min_le_left _ _) hn_μ) (hμ_ne n) (hA n) (hB n) (hC n)
    (Metric.ball_subset_ball (min_le_left _ _) hn_e) hn_up1 fun hu0 => by
      have h' : -(so₁ n).v_neg (so₁ n).e ∈ Metric.ball (-Real.sqrt (h₁ - wellHctr b₀ c₀ s c_lim)) r_u1 := hn_un1
      rwa [hu0, neg_zero] at h').2
  have hfl2 := (hs2 (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so₂ n) (w n) (μ n)
    hn_fp.2 hn_w.2 (Metric.ball_subset_ball (min_le_right _ _) hn_μ) (hμ_ne n) (hA n) (hB n) (hC n)
    (Metric.ball_subset_ball (min_le_right _ _) hn_e) hn_up2 fun hu0 => by
      have h' : -(so₂ n).v_neg (so₂ n).e ∈ Metric.ball (-Real.sqrt (h₂ - wellHctr b₀ c₀ s c_lim)) r_u2 := hn_un2
      rwa [hu0, neg_zero] at h').2
  let f := mRatio b₀ c₀ s c_lim w₀.1 w₀.2.1 w₀.2.2
  have hmul_fl : (floquetMultiplier (normalField (p n)) (Γ₁ n) - 1) *
      (floquetMultiplier (normalField (p n)) (Γ₂ n) - 1) < 0 := by
    have hfl1' : 0 < (floquetMultiplier (normalField (p n)) (Γ₁ n) - 1) * (μ n * deriv f h₁) := hfl1
    have hfl2' : 0 < (floquetMultiplier (normalField (p n)) (Γ₂ n) - 1) * (μ n * deriv f h₂) := hfl2
    have hprod := mul_pos hfl1' hfl2'
    have hfactor : ((floquetMultiplier (normalField (p n)) (Γ₁ n) - 1) *
        (floquetMultiplier (normalField (p n)) (Γ₂ n) - 1)) * ((μ n) ^ 2 * (deriv f h₂ * deriv f h₁)) =
        ((floquetMultiplier (normalField (p n)) (Γ₁ n) - 1) * (μ n * deriv f h₁)) *
        ((floquetMultiplier (normalField (p n)) (Γ₂ n) - 1) * (μ n * deriv f h₂)) := by ring
    rw [← hfactor] at hprod
    exact neg_of_mul_pos_left hprod (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (hμ_ne n)) hmul_df).le
  exact hfail n (opposite_stability_of_mul_neg (floquetMultiplier_pos (hΓ₁ n).1)
    (floquetMultiplier_pos (hΓ₂ n).1) hmul_fl)

private lemma adjacent_fixed_points_opposite {X : QuadField} {Γ₁ Γ₂ : Set (ℝ × ℝ)}
    (hΓ₁ : IsPeriodicOrbit X Γ₁) (hΓ₂ : IsPeriodicOrbit X Γ₂)
    (hm1 : limitCycleMultiplicity X Γ₁ = 1) (hm2 : limitCycleMultiplicity X Γ₂ = 1)
    {P : ℝ → ℝ} {u₀ r_u u₁ u₂ : ℝ} (hu_ne : u₁ ≠ u₂)
    (hcont : ContinuousOn P (Set.Icc (min u₁ u₂) (max u₁ u₂)))
    (hdiff : ∀ u ∈ Metric.ball u₀ r_u, DifferentiableAt ℝ P u)
    (hP1 : P u₁ = u₁) (hP2 : P u₂ = u₂)
    (hno : ∀ u ∈ Set.Ioo (min u₁ u₂) (max u₁ u₂), P u ≠ u)
    (hu1_m : u₁ ∈ Metric.ball u₀ r_u) (hu2_m : u₂ ∈ Metric.ball u₀ r_u)
    (hfl1 : floquetMultiplier X Γ₁ = deriv P u₁) (hfl2 : floquetMultiplier X Γ₂ = deriv P u₂) :
    (IsAttracting X Γ₁ ∧ IsRepelling X Γ₂) ∨ (IsRepelling X Γ₁ ∧ IsAttracting X Γ₂) := by
  have hne1 : deriv P u₁ ≠ 1 := by rw [← hfl1]; exact (isHyperbolic_iff_limitCycleMultiplicity_eq_one hΓ₁).2 hm1
  have hne2 : deriv P u₂ ≠ 1 := by rw [← hfl2]; exact (isHyperbolic_iff_limitCycleMultiplicity_eq_one hΓ₂).2 hm2
  have hmul : (floquetMultiplier X Γ₁ - 1) * (floquetMultiplier X Γ₂ - 1) < 0 := by
    rw [hfl1, hfl2]
    rcases hu_ne.lt_or_gt with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hcont hno
      exact adjacent_hyperbolic_roots_opposite_sign hlt hcont hP1 hP2 hno
        (hdiff u₁ hu1_m).hasDerivAt (hdiff u₂ hu2_m).hasDerivAt hne1 hne2
    · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hcont hno
      rw [mul_comm]
      exact adjacent_hyperbolic_roots_opposite_sign hlt hcont hP2 hP1 hno
        (hdiff u₂ hu2_m).hasDerivAt (hdiff u₁ hu1_m).hasDerivAt hne2 hne1
  exact opposite_stability_of_mul_neg (floquetMultiplier_pos hΓ₁) (floquetMultiplier_pos hΓ₂) hmul

private lemma nested_pair_case_D1 {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    (hG_ne : ∀ n, ¬ ((p n).α = 0 ∧ (p n).β = 0 ∧ (2 - (p n).k) * (p n).d = 0))
    {μ : ℕ → ℝ} (hμ_tend : Tendsto μ atTop (𝓝 0))
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw_tend : Tendsto w atTop (𝓝 w₀))
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2)
    {Γ₁ Γ₂ : ℕ → Set (ℝ × ℝ)}
    (hΓ₁ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ₁ n) ∧ ∀ q ∈ Γ₁ n, 0 < s * q.1)
    (hΓ₂ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ₂ n) ∧ ∀ q ∈ Γ₂ n, 0 < s * q.1)
    (hΓ_ne : ∀ n, Γ₁ n ≠ Γ₂ n)
    (so₁ : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ₁ n))
    (so₂ : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ₂ n))
    {m₁ m₂ : ℝ} (hm₁_t : Tendsto (fun n => (so₁ n).m) atTop (𝓝 m₁))
    (hm₂_t : Tendsto (fun n => (so₂ n).m) atTop (𝓝 m₂))
    (hh_eq : wellV0 b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) (m₂ ^ 2) =
      wellV0 b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) (m₁ ^ 2))
    (hh_gt : wellHctr b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) <
      wellV0 b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) (m₁ ^ 2))
    (hh_lt : wellV0 b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) (m₁ ^ 2) < 0)
    (hfail : ∀ n, ¬ ((IsAttracting (normalField (p n)) (Γ₁ n) ∧ IsRepelling (normalField (p n)) (Γ₂ n)) ∨
      (IsRepelling (normalField (p n)) (Γ₁ n) ∧ IsAttracting (normalField (p n)) (Γ₂ n)))) : False := by
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩; exact hnot_pos ⟨rfl, hc⟩; simp [c_lim, hc0] at hc_nn; linarith
  let h₀ := wellV0 b₀ c₀ s c_lim (m₁ ^ 2); let u₀ := Real.sqrt (h₀ - wellHctr b₀ c₀ s c_lim)
  have hu₀_pos : 0 < u₀ := Real.sqrt_pos.2 (sub_pos.2 hh_gt)
  have hu₀_lt : u₀ ^ 2 < -wellHctr b₀ c₀ s c_lim := by rw [Real.sq_sqrt (sub_nonneg.2 hh_gt.le)]; linarith
  obtain ⟨U_fp, U_w, r_μ, r_u, δ_e, T₀, e_ctr, P_reg, T_reg, Q_reg, solMap,
      hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, hδ_e, _, _, _, he_prop,
      hP_cd, hT_cd, _, _, _, hu_pos, hPQ, _, hode_all⟩ := exists_Q_reg hval hs hnav_clim w₀ hu₀_pos hu₀_lt
  have hve₁ := singleOval_v_e_tendsto hval hc0_eq hs hnot_pos hp havail hk
    (fun n => (hΓ₁ n).1) (fun n => (hΓ₁ n).2) so₁ hm₁_t
  have hve₂ := singleOval_v_e_tendsto hval hc0_eq hs hnot_pos hp havail hk
    (fun n => (hΓ₂ n).1) (fun n => (hΓ₂ n).2) so₂ hm₂_t
  have hfp_e := wellSeq_FParam_and_e_tendsto hval hc0_eq hs hnot_pos hp havail hk wr
  have hev := (hfp_e.1.eventually (hU_fp.mem_nhds hfp₀)).and ((hw_tend.eventually (hU_w.mem_nhds hw₀)).and
    ((hμ_tend.eventually (Metric.ball_mem_nhds 0 hr_μ)).and ((hfp_e.2.eventually (Metric.ball_mem_nhds _ hδ_e)).and
    ((hve₁.2.2.2.2.1.eventually (Metric.ball_mem_nhds u₀ hr_u)).and
    (((by simpa [hh_eq, h₀, u₀, c_lim] using hve₂.2.2.2.2.1 : Tendsto _ atTop (𝓝 u₀)).eventually
      (Metric.ball_mem_nhds u₀ hr_u)).and
      (pair_seq_two_unique hval hc0_eq hs hnot_pos hp havail hG_ne hΓ₁ hΓ₂ hΓ_ne))))))
  obtain ⟨n, hn_fp, hn_w, hn_μ, hn_e, hn_u1, hn_u2, hm1_eq, hm2_eq, hunq⟩ := hev.exists
  let lp := wellLienard c₀ s hs (p n) (hk n)
  let u₁ := (so₁ n).v_pos (so₁ n).e; let u₂ := (so₂ n).v_pos (so₂ n).e
  have hn_μ_b : μ n ∈ Metric.ball (0 : ℝ) r_μ := hn_μ
  have hu1_b : u₁ ∈ Metric.ball u₀ r_u := hn_u1
  have hu2_b : u₂ ∈ Metric.ball u₀ r_u := hn_u2
  have hu_ne : u₁ ≠ u₂ := fun heq => hΓ_ne n
    (singleOval_v_pos_e_inj (so₁ n) (so₂ n) (by rw [(so₁ n).he_eq, (so₂ n).he_eq]) heq)
  have hl1 := regReturn_singleOval_link he_prop hP_cd hT_cd hPQ hu_pos hode_all lp (wr n) (so₁ n)
    hn_fp hn_w hn_μ_b (hA n) (hB n) (hC n) (by rwa [(so₁ n).he_eq]) hu1_b
  have hl2 := regReturn_singleOval_link he_prop hP_cd hT_cd hPQ hu_pos hode_all lp (wr n) (so₂ n)
    hn_fp hn_w hn_μ_b (hA n) (hB n) (hC n) (by rwa [(so₂ n).he_eq]) hu2_b
  have hicc_ball : ∀ u ∈ Set.Icc (min u₁ u₂) (max u₁ u₂), u ∈ Metric.ball u₀ r_u := fun u hu => by
    have ha_b : min u₁ u₂ ∈ Metric.ball u₀ r_u := by rcases min_choice u₁ u₂ with h | h <;> rw [h]; exact hu1_b; exact hu2_b
    have hb_b : max u₁ u₂ ∈ Metric.ball u₀ r_u := by rcases max_choice u₁ u₂ with h | h <;> rw [h]; exact hu1_b; exact hu2_b
    rw [Metric.mem_ball, Real.dist_eq] at ha_b hb_b ⊢
    exact abs_lt.2 ⟨by linarith [(abs_lt.1 ha_b).1, hu.1], by linarith [(abs_lt.1 hb_b).2, hu.2]⟩
  let P : ℝ → ℝ := fun u => P_reg ((lpToFParam lp, w n), μ n, u)
  have hP_diff : ∀ u ∈ Metric.ball u₀ r_u, DifferentiableAt ℝ P u := fun u hu =>
    ((hP_cd.contDiffAt (((hU_fp.prod hU_w).prod (Metric.isOpen_ball.prod Metric.isOpen_ball)).mem_nhds
      ⟨⟨hn_fp, hn_w⟩, hn_μ_b, hu⟩)).comp u
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by simp)
  have hP_no : ∀ u ∈ Set.Ioo (min u₁ u₂) (max u₁ u₂), P u ≠ u := fun u hu hPu => by
    have hub := hicc_ball u ⟨hu.1.le, hu.2.le⟩
    obtain ⟨hT_p, _, _, hode, _, hw0, hwT, hcross⟩ := hode_all _ hn_fp _ hn_w _ hn_μ_b u hub
    obtain ⟨Γ₃, hΓ₃, hside₃, hmem₃⟩ := fixedPoint_to_periodicOrbit_on_side (hA n) (hB n) (hC n) hT_p
      (he_prop _ hn_fp).2.1 (hu_pos u hub).1 hode hw0
      (hwT.trans (congrArg (e_ctr (lpToFParam lp), ·) hPu)) hcross
    rcases hunq Γ₃ hΓ₃ hside₃ with rfl | rfl
    · have hu_eq1 : u₁ = u := singleOval_v_pos_eq_of_mem (so₁ n) (hu_pos u hub).1 (by rw [hl1.1]; exact hmem₃)
      rcases le_total u₁ u₂ with h | h
      · exact absurd hu.1 (by rw [min_eq_left h, hu_eq1]; exact lt_irrefl _)
      · exact absurd hu.2 (by rw [max_eq_left h, hu_eq1]; exact lt_irrefl _)
    · have hu_eq2 : u₂ = u := singleOval_v_pos_eq_of_mem (so₂ n) (hu_pos u hub).1 (by rw [hl2.1]; exact hmem₃)
      rcases le_total u₁ u₂ with h | h
      · exact absurd hu.2 (by rw [max_eq_right h, hu_eq2]; exact lt_irrefl _)
      · exact absurd hu.1 (by rw [min_eq_right h, hu_eq2]; exact lt_irrefl _)
  have hfl1 : floquetMultiplier (normalField (p n)) (Γ₁ n) = deriv P u₁ := by
    obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hu1_b)
    obtain ⟨δ'', _, hret⟩ := hl1.2.2.2.2 hδ' fun u hu => hsub (by
      change u ∈ Metric.ball ((so₁ n).v_pos (so₁ n).e) δ'
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hret' : IsFirstReturnMap (normalField (p n)) (Γ₁ n) _ _ _ _ _ δ'' := hret
    rw [floquetMultiplier_eq_deriv hret']
    exact (by simpa using ((by simpa using (hP_diff u₁ hu1_b).hasDerivAt : HasDerivAt P (deriv P (u₁ + 0)) (u₁ + 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add u₁)).sub_const u₁ : HasDerivAt (fun s_u => P (u₁ + s_u) - u₁) (deriv P u₁) 0).deriv
  have hfl2 : floquetMultiplier (normalField (p n)) (Γ₂ n) = deriv P u₂ := by
    obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hu2_b)
    obtain ⟨δ'', _, hret⟩ := hl2.2.2.2.2 hδ' fun u hu => hsub (by
      change u ∈ Metric.ball ((so₂ n).v_pos (so₂ n).e) δ'
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hret' : IsFirstReturnMap (normalField (p n)) (Γ₂ n) _ _ _ _ _ δ'' := hret
    rw [floquetMultiplier_eq_deriv hret']
    exact (by simpa using ((by simpa using (hP_diff u₂ hu2_b).hasDerivAt : HasDerivAt P (deriv P (u₂ + 0)) (u₂ + 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add u₂)).sub_const u₂ : HasDerivAt (fun s_u => P (u₂ + s_u) - u₂) (deriv P u₂) 0).deriv
  exact hfail n (adjacent_fixed_points_opposite (hΓ₁ n).1 (hΓ₂ n).1 hm1_eq hm2_eq hu_ne
    (hP_cd.continuousOn.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      fun u hu => ⟨⟨hn_fp, hn_w⟩, hn_μ_b, hicc_ball u hu⟩)
    hP_diff hl1.2.2.1 hl2.2.2.1 hP_no hu1_b hu2_b hfl1 hfl2)

private lemma nested_pair_case_D2 {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    (hG_ne : ∀ n, ¬ ((p n).α = 0 ∧ (p n).β = 0 ∧ (2 - (p n).k) * (p n).d = 0))
    {μ : ℕ → ℝ} (hμ_tend : Tendsto μ atTop (𝓝 0))
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw_tend : Tendsto w atTop (𝓝 w₀))
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2)
    {Γ₁ Γ₂ : ℕ → Set (ℝ × ℝ)}
    (hΓ₁ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ₁ n) ∧ ∀ q ∈ Γ₁ n, 0 < s * q.1)
    (hΓ₂ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ₂ n) ∧ ∀ q ∈ Γ₂ n, 0 < s * q.1)
    (hΓ_ne : ∀ n, Γ₁ n ≠ Γ₂ n)
    (so₁ : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ₁ n))
    (so₂ : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ₂ n))
    {m₁ m₂ : ℝ} (hm₁_t : Tendsto (fun n => (so₁ n).m) atTop (𝓝 m₁))
    (hm₂_t : Tendsto (fun n => (so₂ n).m) atTop (𝓝 m₂))
    (hh₁_eq : wellV0 b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) (m₁ ^ 2) =
      wellHctr b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀))
    (hh₂_eq : wellV0 b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) (m₂ ^ 2) =
      wellHctr b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀))
    (hfail : ∀ n, ¬ ((IsAttracting (normalField (p n)) (Γ₁ n) ∧ IsRepelling (normalField (p n)) (Γ₂ n)) ∨
      (IsRepelling (normalField (p n)) (Γ₁ n) ∧ IsAttracting (normalField (p n)) (Γ₂ n)))) : False := by
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩; exact hnot_pos ⟨rfl, hc⟩; simp [c_lim, hc0] at hc_nn; linarith
  obtain ⟨U_fp, U_w, r_μ, r_u, δ_e, e_ctr, P_ctr, T_ctr, Q_ctr,
      hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, hδ_e, _, _, he_prop,
      hP_cd, hT_cd, _, _, _, hPQ, hsmall, _, hode_all⟩ := exists_Q_ctr_bounded hval hs hnav_clim w₀
  have hve₁ := singleOval_v_e_tendsto hval hc0_eq hs hnot_pos hp havail hk
    (fun n => (hΓ₁ n).1) (fun n => (hΓ₁ n).2) so₁ hm₁_t
  have hve₂ := singleOval_v_e_tendsto hval hc0_eq hs hnot_pos hp havail hk
    (fun n => (hΓ₂ n).1) (fun n => (hΓ₂ n).2) so₂ hm₂_t
  have hu₁_t : Tendsto (fun n => (so₁ n).v_pos (so₁ n).e) atTop (𝓝 0) := by simpa [hh₁_eq, c_lim] using hve₁.2.2.2.2.1
  have hu₂_t : Tendsto (fun n => (so₂ n).v_pos (so₂ n).e) atTop (𝓝 0) := by simpa [hh₂_eq, c_lim] using hve₂.2.2.2.2.1
  have hfp_e := wellSeq_FParam_and_e_tendsto hval hc0_eq hs hnot_pos hp havail hk wr
  have hev := (hfp_e.1.eventually (hU_fp.mem_nhds hfp₀)).and ((hw_tend.eventually (hU_w.mem_nhds hw₀)).and
    ((hμ_tend.eventually (Metric.ball_mem_nhds 0 hr_μ)).and ((hfp_e.2.eventually (Metric.ball_mem_nhds _ hδ_e)).and
    ((hu₁_t.eventually (Metric.ball_mem_nhds 0 hr_u)).and ((hu₂_t.eventually (Metric.ball_mem_nhds 0 hr_u)).and
      (pair_seq_two_unique hval hc0_eq hs hnot_pos hp havail hG_ne hΓ₁ hΓ₂ hΓ_ne))))))
  obtain ⟨n, hn_fp, hn_w, hn_μ, hn_e, hn_u1, hn_u2, hm1_eq, hm2_eq, hunq⟩ := hev.exists
  let lp := wellLienard c₀ s hs (p n) (hk n)
  let u₁ := (so₁ n).v_pos (so₁ n).e; let u₂ := (so₂ n).v_pos (so₂ n).e
  have hn_μ_b : μ n ∈ Metric.ball (0 : ℝ) r_μ := hn_μ
  have hu1_b : u₁ ∈ Metric.ball (0 : ℝ) r_u := hn_u1
  have hu2_b : u₂ ∈ Metric.ball (0 : ℝ) r_u := hn_u2
  have hu1_pos : 0 < u₁ := ((so₁ n).hv_Ioo_pos _ ⟨(so₁ n).hm_lt_e, (so₁ n).he_lt_n⟩).1
  have hu2_pos : 0 < u₂ := ((so₂ n).hv_Ioo_pos _ ⟨(so₂ n).hm_lt_e, (so₂ n).he_lt_n⟩).1
  have hu_ne : u₁ ≠ u₂ := fun heq => hΓ_ne n
    (singleOval_v_pos_e_inj (so₁ n) (so₂ n) (by rw [(so₁ n).he_eq, (so₂ n).he_eq]) heq)
  have hl1 := ctrReturn_singleOval_link he_prop hP_cd hT_cd hPQ hode_all lp (wr n) (so₁ n)
    hn_fp hn_w hn_μ_b (hA n) (hB n) (hC n) (by rwa [(so₁ n).he_eq]) (Or.inl rfl) hu1_b
    ((hsmall _ hn_fp _ hn_w _ hn_μ_b _ hu1_b).trans (by norm_num))
  have hl2 := ctrReturn_singleOval_link he_prop hP_cd hT_cd hPQ hode_all lp (wr n) (so₂ n)
    hn_fp hn_w hn_μ_b (hA n) (hB n) (hC n) (by rwa [(so₂ n).he_eq]) (Or.inl rfl) hu2_b
    ((hsmall _ hn_fp _ hn_w _ hn_μ_b _ hu2_b).trans (by norm_num))
  have hicc_ball : ∀ u ∈ Set.Icc (min u₁ u₂) (max u₁ u₂), u ∈ Metric.ball (0 : ℝ) r_u := fun u hu => by
    have hu1_b' := hu1_b
    have hu2_b' := hu2_b
    rw [Metric.mem_ball, Real.dist_eq] at hu1_b' hu2_b' ⊢
    exact abs_lt.2 ⟨by linarith [hu.1, le_min hu1_pos.le hu2_pos.le, hr_u], by
      rcases max_choice u₁ u₂ with hmax | hmax
      · linarith [hu.2, hmax, (abs_lt.1 hu1_b').2]
      · linarith [hu.2, hmax, (abs_lt.1 hu2_b').2]⟩
  let P : ℝ → ℝ := fun u => P_ctr ((lpToFParam lp, w n), μ n, u)
  have hP_diff : ∀ u ∈ Metric.ball (0 : ℝ) r_u, DifferentiableAt ℝ P u := fun u hu =>
    ((hP_cd.contDiffAt (((hU_fp.prod hU_w).prod (Metric.isOpen_ball.prod Metric.isOpen_ball)).mem_nhds
      ⟨⟨hn_fp, hn_w⟩, hn_μ_b, hu⟩)).comp u
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by simp)
  have hP_no : ∀ u ∈ Set.Ioo (min u₁ u₂) (max u₁ u₂), P u ≠ u := fun u hu hPu => by
    have hu_pos : 0 < u := (lt_min hu1_pos hu2_pos).trans hu.1
    have hub := hicc_ball u ⟨hu.1.le, hu.2.le⟩
    obtain ⟨w_sol, hT_p, hode, hw0, hwT, hcross⟩ := hode_all _ hn_fp _ hn_w _ hn_μ_b u hub
    obtain ⟨Γ₃, hΓ₃, hside₃, hmem₃⟩ := fixedPoint_to_periodicOrbit_on_side (hA n) (hB n) (hC n) hT_p
      (he_prop _ hn_fp).2.1 hu_pos hode hw0 (hwT.trans (congrArg (e_ctr (lpToFParam lp), ·) hPu))
      fun t ht h1 => neg_of_mul_neg_right (hcross hu_pos.ne' t ht h1) hu_pos.le
    rcases hunq Γ₃ hΓ₃ hside₃ with rfl | rfl
    · have hu_eq1 : u₁ = u := singleOval_v_pos_eq_of_mem (so₁ n) hu_pos (by rw [hl1.1]; exact hmem₃)
      rcases le_total u₁ u₂ with h | h
      · exact absurd hu.1 (by rw [min_eq_left h, hu_eq1]; exact lt_irrefl _)
      · exact absurd hu.2 (by rw [max_eq_left h, hu_eq1]; exact lt_irrefl _)
    · have hu_eq2 : u₂ = u := singleOval_v_pos_eq_of_mem (so₂ n) hu_pos (by rw [hl2.1]; exact hmem₃)
      rcases le_total u₁ u₂ with h | h
      · exact absurd hu.2 (by rw [max_eq_right h, hu_eq2]; exact lt_irrefl _)
      · exact absurd hu.1 (by rw [min_eq_right h, hu_eq2]; exact lt_irrefl _)
  have hfl1 : floquetMultiplier (normalField (p n)) (Γ₁ n) = deriv P u₁ := by
    obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hu1_b)
    obtain ⟨δ'', _, hret⟩ := hl1.2.2.2.2 hδ' fun u hu => hsub (by
      change u ∈ Metric.ball ((so₁ n).v_pos (so₁ n).e) δ'
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hret' : IsFirstReturnMap (normalField (p n)) (Γ₁ n) _ _ _ _ _ δ'' := hret
    rw [floquetMultiplier_eq_deriv hret']
    exact (by simpa using ((by simpa using (hP_diff u₁ hu1_b).hasDerivAt : HasDerivAt P (deriv P (u₁ + 0)) (u₁ + 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add u₁)).sub_const u₁ : HasDerivAt (fun s_u => P (u₁ + s_u) - u₁) (deriv P u₁) 0).deriv
  have hfl2 : floquetMultiplier (normalField (p n)) (Γ₂ n) = deriv P u₂ := by
    obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hu2_b)
    obtain ⟨δ'', _, hret⟩ := hl2.2.2.2.2 hδ' fun u hu => hsub (by
      change u ∈ Metric.ball ((so₂ n).v_pos (so₂ n).e) δ'
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hret' : IsFirstReturnMap (normalField (p n)) (Γ₂ n) _ _ _ _ _ δ'' := hret
    rw [floquetMultiplier_eq_deriv hret']
    exact (by simpa using ((by simpa using (hP_diff u₂ hu2_b).hasDerivAt : HasDerivAt P (deriv P (u₂ + 0)) (u₂ + 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add u₂)).sub_const u₂ : HasDerivAt (fun s_u => P (u₂ + s_u) - u₂) (deriv P u₂) 0).deriv
  exact hfail n (adjacent_fixed_points_opposite (hΓ₁ n).1 (hΓ₂ n).1 hm1_eq hm2_eq hu_ne
    (hP_cd.continuousOn.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      fun u hu => ⟨⟨hn_fp, hn_w⟩, hn_μ_b, hicc_ball u hu⟩)
    hP_diff hl1.2.2.1 hl2.2.2.1 hP_no hu1_b hu2_b hfl1 hfl2)

theorem nested_pair_opposite_stability {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀)) :
    ∃ r > (0 : ℝ), ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
      ¬ isUnavailableSide b₀ c₀ s p.c →
      ¬ (p.α = 0 ∧ p.β = 0 ∧ (2 - p.k) * p.d = 0) →
      ∀ Γ₁ Γ₂ : Set (ℝ × ℝ), IsPeriodicOrbit (normalField p) Γ₁ → IsPeriodicOrbit (normalField p) Γ₂ →
        Γ₁ ≠ Γ₂ → (∀ q ∈ Γ₁, 0 < s * q.1) → (∀ q ∈ Γ₂, 0 < s * q.1) →
        (IsAttracting (normalField p) Γ₁ ∧ IsRepelling (normalField p) Γ₂) ∨
        (IsRepelling (normalField p) Γ₁ ∧ IsAttracting (normalField p) Γ₂) := by
  by_contra hnot; push Not at hnot
  let p₀ : NormalParams := ⟨2, 1, b₀, c₀, 0, 0, 0⟩
  have hseq : ∀ n : ℕ, ∃ p : NormalParams, ∃ Γ₁ Γ₂ : Set (ℝ × ℝ),
      dist p p₀ < 1 / (n + 1 : ℝ) ∧ ¬ isUnavailableSide b₀ c₀ s p.c ∧
      ¬ (p.α = 0 ∧ p.β = 0 ∧ (2 - p.k) * p.d = 0) ∧
      IsPeriodicOrbit (normalField p) Γ₁ ∧ IsPeriodicOrbit (normalField p) Γ₂ ∧ Γ₁ ≠ Γ₂ ∧
      (∀ q ∈ Γ₁, 0 < s * q.1) ∧ (∀ q ∈ Γ₂, 0 < s * q.1) ∧
      ¬ ((IsAttracting (normalField p) Γ₁ ∧ IsRepelling (normalField p) Γ₂) ∨
        (IsRepelling (normalField p) Γ₁ ∧ IsAttracting (normalField p) Γ₂)) := fun n => by
    obtain ⟨p, hp, hav, hG, Γ₁, Γ₂, hΓ₁, hΓ₂, hne, hs1, hs2, hbad⟩ := hnot (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨p, Γ₁, Γ₂, hp, hav, fun ⟨ha, hb, hc⟩ => hG ha hb hc, hΓ₁, hΓ₂, hne, hs1, hs2,
      fun h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hbad.1 h1 h2; exact hbad.2 h1 h2⟩
  let p_raw := fun n => (hseq n).choose
  let Γ₁_raw := fun n => (hseq n).choose_spec.choose
  let Γ₂_raw := fun n => (hseq n).choose_spec.choose_spec.choose
  have hsp := fun n => (hseq n).choose_spec.choose_spec.choose_spec
  have hp_raw : Tendsto p_raw atTop (𝓝 p₀) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn => (hsp n).1.trans_le (le_trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hn)) hN.le)⟩
  obtain ⟨r_wr, hr_wr, h_wr⟩ := available_well_root_structure hval hc0_eq hs hnot_pos zero_lt_one
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (hp_raw.eventually (Metric.ball_mem_nhds p₀ hr_wr))
  let p := fun n => p_raw (n + N0); let Γa := fun n => Γ₁_raw (n + N0); let Γb := fun n => Γ₂_raw (n + N0)
  have hk_wr : ∀ n, ∃ hk : 0 < (p n).k, Nonempty (WellRootData (wellLienard c₀ s hs (p n) hk)) := fun n => by
    obtain ⟨hk, wr, _⟩ := h_wr (p n) (hN0 (n + N0) (Nat.le_add_left N0 n)) (hsp (n + N0)).2.1
    exact ⟨hk, ⟨wr⟩⟩
  let hk : ∀ n, 0 < (p n).k := fun n => (hk_wr n).choose
  let wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n)) := fun n => (hk_wr n).choose_spec.some
  have hG_ne : ∀ n, ¬ ((wellLienard c₀ s hs (p n) (hk n)).A = 0 ∧
      (wellLienard c₀ s hs (p n) (hk n)).B = 0 ∧ (wellLienard c₀ s hs (p n) (hk n)).C = 0) :=
    fun n ⟨hA0, hB0, hC0⟩ => by
      let lp := wellLienard c₀ s hs (p n) (hk n); apply (hsp (n + N0)).2.2.1
      have hmul : (s * wellDelta c₀ s (p n) ^ 3) * ((2 - (p n).k) * (p n).d) = 0 := by
        have hC0' : lp.C = 0 := hC0; dsimp [lp, wellLienard, LienardParams.C, LienardParams.D] at hC0'; linarith
      exact ⟨(mul_eq_zero.1 hA0).resolve_left lp.hδ_pos.ne',
        (mul_eq_zero.1 ((div_eq_zero_iff.1 hB0).resolve_right lp.hδ_pos.ne')).resolve_left lp.hs_ne,
        (mul_eq_zero.1 hmul).resolve_left (mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num)
          (pow_ne_zero 3 (wellDelta_pos c₀ s (p n)).ne'))⟩
  let Γp : Fin 2 → ℕ → Set (ℝ × ℝ) := fun i n => if i = 0 then Γa n else Γb n
  obtain ⟨τ, μ, w, w₀, m_lim, hτ_mono, hμ_pos, hμ_tend, hw_tend, hw_ne, hA, hB, hC, h_so⟩ :=
    extract_convergent_tuple hval hc0_eq hs hnot_pos (hp_raw.comp (tendsto_add_atTop_nat N0))
      (fun n => (hsp (n + N0)).2.1) hk wr hG_ne (by decide : 0 < 2) Γp fun i n => by
      fin_cases i; exact ⟨(hsp (n + N0)).2.2.2.1, (hsp (n + N0)).2.2.2.2.2.2.1⟩
      exact ⟨(hsp (n + N0)).2.2.2.2.1, (hsp (n + N0)).2.2.2.2.2.2.2.1⟩
  let so0 := (h_so 0).choose; let so1 := (h_so 1).choose
  have hne_m : ∀ n, (so0 n).m ≠ (so1 n).m := fun n hm => (hsp (τ n + N0)).2.2.2.2.2.1
    (singleOval_m_inj (so0 n) (so1 n) hm)
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩; exact hnot_pos ⟨rfl, hc⟩; simp [c_lim, hc0] at hc_nn; linarith
  have dispatch : ∀ {Γ₁ Γ₂ : ℕ → Set (ℝ × ℝ)}
      (hΓ₁ : ∀ n, IsPeriodicOrbit (normalField (p (τ n))) (Γ₁ n) ∧ ∀ q ∈ Γ₁ n, 0 < s * q.1)
      (hΓ₂ : ∀ n, IsPeriodicOrbit (normalField (p (τ n))) (Γ₂ n) ∧ ∀ q ∈ Γ₂ n, 0 < s * q.1)
      (hΓ_ne : ∀ n, Γ₁ n ≠ Γ₂ n)
      (so₁ : ∀ n, SingleOval (wellLienard c₀ s hs (p (τ n)) (hk (τ n))) (wr (τ n)) (Γ₁ n))
      (so₂ : ∀ n, SingleOval (wellLienard c₀ s hs (p (τ n)) (hk (τ n))) (wr (τ n)) (Γ₂ n))
      {m₁ m₂ : ℝ}, Tendsto (fun n => (so₁ n).m) atTop (𝓝 m₁) → Tendsto (fun n => (so₂ n).m) atTop (𝓝 m₂) →
      m₁ ∈ Set.Icc 0 (Real.sqrt (wellPlim b₀ c₀ s c_lim)) →
      m₂ ∈ Set.Icc 0 (Real.sqrt (wellPlim b₀ c₀ s c_lim)) →
      (wellV0 b₀ c₀ s c_lim (m₁ ^ 2) ∈ Set.Icc (wellHctr b₀ c₀ s c_lim) 0) →
      (wellV0 b₀ c₀ s c_lim (m₂ ^ 2) ∈ Set.Icc (wellHctr b₀ c₀ s c_lim) 0) →
      (wellV0 b₀ c₀ s c_lim (m₁ ^ 2) = 0 ↔ m₁ = 0) →
      (wellV0 b₀ c₀ s c_lim (m₂ ^ 2) = 0 ↔ m₂ = 0) →
      (∃ᶠ n in atTop, (so₁ n).m < (so₂ n).m) →
      (∀ n, ¬ ((IsAttracting (normalField (p (τ n))) (Γ₁ n) ∧ IsRepelling (normalField (p (τ n))) (Γ₂ n)) ∨
        (IsRepelling (normalField (p (τ n))) (Γ₁ n) ∧ IsAttracting (normalField (p (τ n))) (Γ₂ n)))) →
      False := fun {Γ₁ Γ₂} hΓ₁ hΓ₂ hΓ_ne so₁ so₂ {m₁ m₂} hm₁_t hm₂_t hm₁_icc hm₂_icc hh₁_icc hh₂_icc hh₁_0 hh₂_0 hfreq hfl => by
    obtain ⟨η, hη_mono, hη_lt⟩ := freq_subseq_plane hfreq
    let q := fun k => τ (η k)
    have hq_mono : StrictMono q := hτ_mono.comp hη_mono
    have hm_le : m₁ ≤ m₂ := le_of_tendsto_of_tendsto (hm₁_t.comp hη_mono.tendsto_atTop)
      (hm₂_t.comp hη_mono.tendsto_atTop) (Eventually.of_forall fun k => (hη_lt k).le)
    have hP_pos := (well_limit_props hval hs hnav_clim).1
    have hsq1 : m₁ ^ 2 ∈ Set.Icc 0 (wellPlim b₀ c₀ s c_lim) :=
      ⟨sq_nonneg _, (sq_le_sq' (by linarith [hm₁_icc.1, Real.sqrt_nonneg (wellPlim b₀ c₀ s c_lim)]) hm₁_icc.2).trans
        (by rw [Real.sq_sqrt hP_pos.le])⟩
    have hsq2 : m₂ ^ 2 ∈ Set.Icc 0 (wellPlim b₀ c₀ s c_lim) :=
      ⟨sq_nonneg _, (sq_le_sq' (by linarith [hm₂_icc.1, Real.sqrt_nonneg (wellPlim b₀ c₀ s c_lim)]) hm₂_icc.2).trans
        (by rw [Real.sq_sqrt hP_pos.le])⟩
    have hh_le : wellV0 b₀ c₀ s c_lim (m₂ ^ 2) ≤ wellV0 b₀ c₀ s c_lim (m₁ ^ 2) :=
      (wellV0_strictAntiOn_Icc hval hs hnav_clim).antitoneOn hsq1 hsq2
        (sq_le_sq' (by linarith [hm₁_icc.1]) hm_le)
    have hp_q := (hp_raw.comp (tendsto_add_atTop_nat N0)).comp hq_mono.tendsto_atTop
    have hμ_q := hμ_tend.comp hη_mono.tendsto_atTop; have hw_q := hw_tend.comp hη_mono.tendsto_atTop
    rcases eq_or_lt_of_le hm₁_icc.1 with rfl | hm₁_pos
    · rcases eq_or_lt_of_le hm₂_icc.1 with rfl | hm₂_pos
      · exact nested_pair_case_A hval hc0_eq hs hnot_pos hp_q (fun k => (hsp (q k + N0)).2.1)
          (fun k => hk (q k)) (fun k => (hμ_pos (η k)).ne') hw_q hw_ne
          (fun k => hA (η k)) (fun k => hB (η k)) (fun k => hC (η k))
          (fun k => hΓ₁ (η k)) (fun k => hΓ₂ (η k)) (fun k => so₁ (η k)) (fun k => so₂ (η k))
          hη_lt (hm₁_t.comp hη_mono.tendsto_atTop) (hm₂_t.comp hη_mono.tendsto_atTop) fun k => hfl (η k)
      · exact nested_pair_case_B hval hc0_eq hs hnot_pos hp_q (fun k => (hsp (q k + N0)).2.1)
          (fun k => hk (q k)) (fun k => hμ_pos (η k)) hμ_q hw_q hw_ne
          (fun k => hA (η k)) (fun k => hB (η k)) (fun k => hC (η k))
          (fun k => hΓ₁ (η k)) (fun k => hΓ₂ (η k)) (fun k => so₁ (η k)) (fun k => so₂ (η k))
          (hm₁_t.comp hη_mono.tendsto_atTop) (hm₂_t.comp hη_mono.tendsto_atTop) hm₂_pos fun k => hfl (η k)
    · have hh₁_bel : wellV0 b₀ c₀ s c_lim (m₁ ^ 2) < 0 := lt_of_le_of_ne hh₁_icc.2 fun h0 => hm₁_pos.ne' (hh₁_0.1 h0)
      rcases lt_or_eq_of_le hh_le with hh_lt | hh_eq
      · exact nested_pair_case_C hval hc0_eq hs hnot_pos hp_q (fun k => (hsp (q k + N0)).2.1)
          (fun k => hk (q k)) (fun k => hμ_pos (η k)) hμ_q hw_q hw_ne
          (fun k => hA (η k)) (fun k => hB (η k)) (fun k => hC (η k))
          (fun k => hΓ₁ (η k)) (fun k => hΓ₂ (η k)) (fun k => hΓ_ne (η k))
          (fun k => so₁ (η k)) (fun k => so₂ (η k))
          (hm₁_t.comp hη_mono.tendsto_atTop) (hm₂_t.comp hη_mono.tendsto_atTop)
          hh_lt hh₁_bel fun k => hfl (η k)
      · rcases lt_or_eq_of_le hh₁_icc.1 with hh_gt | hh_ctr
        · exact nested_pair_case_D1 hval hc0_eq hs hnot_pos hp_q (fun k => (hsp (q k + N0)).2.1)
            (fun k => hk (q k)) (fun k => (hsp (q k + N0)).2.2.1) hμ_q hw_q
            (fun k => hA (η k)) (fun k => hB (η k)) (fun k => hC (η k))
            (fun k => hΓ₁ (η k)) (fun k => hΓ₂ (η k)) (fun k => hΓ_ne (η k))
            (fun k => so₁ (η k)) (fun k => so₂ (η k))
            (hm₁_t.comp hη_mono.tendsto_atTop) (hm₂_t.comp hη_mono.tendsto_atTop)
            (by simpa [c_lim] using hh_eq) (by simpa [c_lim] using hh_gt)
            (by simpa [c_lim] using hh₁_bel) fun k => hfl (η k)
        · exact nested_pair_case_D2 hval hc0_eq hs hnot_pos hp_q (fun k => (hsp (q k + N0)).2.1)
            (fun k => hk (q k)) (fun k => (hsp (q k + N0)).2.2.1) hμ_q hw_q
            (fun k => hA (η k)) (fun k => hB (η k)) (fun k => hC (η k))
            (fun k => hΓ₁ (η k)) (fun k => hΓ₂ (η k)) (fun k => hΓ_ne (η k))
            (fun k => so₁ (η k)) (fun k => so₂ (η k))
            (hm₁_t.comp hη_mono.tendsto_atTop) (hm₂_t.comp hη_mono.tendsto_atTop)
            (by simpa [c_lim] using hh_ctr.symm) (by simpa [c_lim] using hh_eq.trans hh_ctr.symm)
            fun k => hfl (η k)
  by_cases h01 : ∃ᶠ n in atTop, (so0 n).m < (so1 n).m
  · exact dispatch (fun n => ⟨(hsp (τ n + N0)).2.2.2.1, (hsp (τ n + N0)).2.2.2.2.2.2.1⟩)
      (fun n => ⟨(hsp (τ n + N0)).2.2.2.2.1, (hsp (τ n + N0)).2.2.2.2.2.2.2.1⟩)
      (fun n => (hsp (τ n + N0)).2.2.2.2.2.1) so0 so1
      (h_so 0).choose_spec.1 (h_so 1).choose_spec.1
      (h_so 0).choose_spec.2.1 (h_so 1).choose_spec.2.1
      (h_so 0).choose_spec.2.2.1 (h_so 1).choose_spec.2.2.1
      (h_so 0).choose_spec.2.2.2 (h_so 1).choose_spec.2.2.2 h01
      fun n => (hsp (τ n + N0)).2.2.2.2.2.2.2.2
  · rw [Filter.not_frequently] at h01
    have h10 : ∃ᶠ n in atTop, (so1 n).m < (so0 n).m :=
      h01.frequently.mono fun n hn => lt_of_le_of_ne (not_lt.1 hn) (hne_m n).symm
    exact dispatch (fun n => ⟨(hsp (τ n + N0)).2.2.2.2.1, (hsp (τ n + N0)).2.2.2.2.2.2.2.1⟩)
      (fun n => ⟨(hsp (τ n + N0)).2.2.2.1, (hsp (τ n + N0)).2.2.2.2.2.2.1⟩)
      (fun n => (hsp (τ n + N0)).2.2.2.2.2.1.symm) so1 so0
      (h_so 1).choose_spec.1 (h_so 0).choose_spec.1
      (h_so 1).choose_spec.2.1 (h_so 0).choose_spec.2.1
      (h_so 1).choose_spec.2.2.1 (h_so 0).choose_spec.2.2.1
      (h_so 1).choose_spec.2.2.2 (h_so 0).choose_spec.2.2.2 h10
      fun n h => (hsp (τ n + N0)).2.2.2.2.2.2.2.2
        (h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩))

end NestedPairStability

section PlaneBoundMain

/-! ## 4. Global Plane Bound `normalField_plane_bound` and `hamField_plane_bound` -/

private lemma normalField_k_pos_of_dist_lt_one {b₀ c₀ : ℝ} {p : NormalParams}
    (hp : dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < 1) : 0 < p.k := by
  have h1 : ‖NormalParams.toFin (p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩) 0‖ ≤
      ‖NormalParams.toFin (p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩)‖ := norm_le_pi_norm _ 0
  have h2 : |p.k - 2| = ‖NormalParams.toFin (p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩) 0‖ := by
    rw [map_sub, Pi.sub_apply, Real.norm_eq_abs]; rfl
  have h3 : ‖NormalParams.toFin (p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩)‖ = dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ :=
    (dist_eq_norm p _).symm
  have hk_lt : |p.k - 2| < 1 := by linarith [h1, h2, h3, hp]
  linarith [(abs_lt.1 hk_lt).1]

private lemma normalField_no_limitCycle_of_G_zero {b₀ c₀ : ℝ} {p : NormalParams}
    (hk : 0 < p.k) (hG : p.α = 0 ∧ p.β = 0 ∧ (2 - p.k) * p.d = 0)
    {Γ : Set (ℝ × ℝ)} : ¬ IsLimitCycle (normalField p) Γ := by
  intro hΓ
  have hcheck : ∀ {s : ℝ} (hs : s = 1 ∨ s = -1), (∀ q ∈ Γ, 0 < s * q.1) → False := fun {s} hs hside => by
    let lp := wellLienard c₀ s hs p hk
    have hA : lp.A = 0 := by simp [lp, wellLienard, LienardParams.A, hG.1]
    have hB : lp.B = 0 := by simp [lp, wellLienard, LienardParams.B, hG.2.1]
    have hC : lp.C = 0 := by
      change (2 - p.k) * (s * lp.δ ^ 3 * p.d) = 0
      linear_combination s * lp.δ ^ 3 * hG.2.2
    exact not_isLimitCycle_of_ABC_zero lp hA hB hC hside hΓ
  rcases normalField_orbit_side hk hΓ.1 with hs1 | hsm1
  · exact hcheck (Or.inl rfl) fun q hq => by simpa using hs1 q hq
  · exact hcheck (Or.inr rfl) fun q hq => by linarith [hsm1 q hq]

private lemma two_sided_pair_stability_and_bound {b₀ c₀ : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hc0_eq : c₀ = 0 → b₀ = -2) (hc0_nonpos : c₀ ≤ 0) :
    ∃ r > (0 : ℝ), ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
      ¬ isUnavailableSide b₀ c₀ (-1) p.c →
      ¬ (p.α = 0 ∧ p.β = 0 ∧ (2 - p.k) * p.d = 0) →
      (∃ Γ₁, IsPeriodicOrbit (normalField p) Γ₁ ∧ ∀ q ∈ Γ₁, 0 < q.1) →
      (∃ Γ₂, IsPeriodicOrbit (normalField p) Γ₂ ∧ ∀ q ∈ Γ₂, q.1 < 0) →
      (∀ S : Finset (Set (ℝ × ℝ)), (∀ Γ ∈ S, IsPeriodicOrbit (normalField p) Γ) →
        ∑ Γ ∈ S, limitCycleMultiplicity (normalField p) Γ ≤ 2) ∧
      (∀ Γ₁ Γ₂, IsPeriodicOrbit (normalField p) Γ₁ → (∀ q ∈ Γ₁, 0 < q.1) →
        IsPeriodicOrbit (normalField p) Γ₂ → (∀ q ∈ Γ₂, q.1 < 0) →
        (IsAttracting (normalField p) Γ₁ ∧ IsRepelling (normalField p) Γ₂) ∨
        (IsRepelling (normalField p) Γ₁ ∧ IsAttracting (normalField p) Γ₂)) := by
  have hnp1 : ¬ ((1 : ℝ) = -1 ∧ 0 < c₀) := by norm_num
  have hnpm1 : ¬ ((-1 : ℝ) = -1 ∧ 0 < c₀) := fun h => not_lt_of_ge hc0_nonpos h.2
  obtain ⟨r_l1, hr_l1, _, _, _, _, _, _, hl1⟩ := lem_limits hval hc0_eq (Or.inl rfl) hnp1 one_pos
  obtain ⟨r_lm1, hr_lm1, _, _, _, _, _, _, hlm1⟩ := lem_limits hval hc0_eq (Or.inr rfl) hnpm1 one_pos
  obtain ⟨r_b1, hr_b1, hb1⟩ := single_well_BC_nonpos_at_most_one hval hc0_eq (Or.inl rfl) hnp1
  obtain ⟨r_bm1, hr_bm1, hbm1⟩ := single_well_BC_nonpos_at_most_one hval hc0_eq (Or.inr rfl) hnpm1
  obtain ⟨r_s1, hr_s1, hs1⟩ := single_well_BC_nonpos_stability hval hc0_eq (Or.inl rfl) hnp1
  obtain ⟨r_sm1, hr_sm1, hsm1⟩ := single_well_BC_nonpos_stability hval hc0_eq (Or.inr rfl) hnpm1
  let r := min 1 (min (min r_l1 r_lm1) (min (min r_b1 r_bm1) (min r_s1 r_sm1)))
  have hr : 0 < r := lt_min one_pos (lt_min (lt_min hr_l1 hr_lm1) (lt_min (lt_min hr_b1 hr_bm1) (lt_min hr_s1 hr_sm1)))
  refine ⟨r, hr, fun p hp hav_m1 hG ⟨Γa, hΓa, hside_a⟩ ⟨Γb, hΓb, hside_b⟩ => ?_⟩
  have hnav1 : ¬ isUnavailableSide b₀ c₀ 1 p.c := by rintro ⟨h, _⟩; norm_num at h
  obtain ⟨hk1, wr₁, _⟩ := hl1 p (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _ |>.trans (min_le_left _ _)))) hnav1
  obtain ⟨hkm1, wr₂, _⟩ := hlm1 p (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _ |>.trans (min_le_right _ _)))) hav_m1
  obtain ⟨hβ_ne, hβd⟩ := two_sided_condition hk1 hG (lp₁ := wellLienard c₀ 1 (Or.inl rfl) p hk1)
    (lp₂ := wellLienard c₀ (-1) (Or.inr rfl) p hkm1) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ wr₁ wr₂ hΓa hside_a hΓb hside_b
  have hBC1 : (1 * p.β) * ((2 - p.k) * (1 * p.d)) ≤ 0 := by simpa using hβd.le
  have hBCm1 : ((-1 : ℝ) * p.β) * ((2 - p.k) * ((-1 : ℝ) * p.d)) ≤ 0 := by linarith [hβd]
  have hp_b1 := hp.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _ |>.trans (min_le_left _ _))))
  have hp_bm1 := hp.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _ |>.trans (min_le_right _ _))))
  have hp_s1 := hp.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _ |>.trans (min_le_left _ _))))
  have hp_sm1 := hp.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _ |>.trans (min_le_right _ _))))
  constructor
  · intro S hS
    classical
    let S_pos := S.filter (fun Γ => ∀ q ∈ Γ, 0 < q.1)
    let S_neg := S.filter (fun Γ => ¬ (∀ q ∈ Γ, 0 < q.1))
    have hsum_pos := hb1 p hp_b1 hnav1 hG hBC1 S_pos fun Γ hΓ => by
      have hm := Finset.mem_filter.1 hΓ
      exact ⟨hS Γ hm.1, fun q hq => by simpa using hm.2 q hq⟩
    have hsum_neg := hbm1 p hp_bm1 hav_m1 hG hBCm1 S_neg fun Γ hΓ => by
      have hm := Finset.mem_filter.1 hΓ
      have hlt := (normalField_orbit_side hk1 (hS Γ hm.1)).resolve_left hm.2
      exact ⟨hS Γ hm.1, fun q hq => by linarith [hlt q hq]⟩
    have hpart := Finset.sum_filter_add_sum_filter_not S (fun Γ => ∀ q ∈ Γ, 0 < q.1)
      (fun Γ => limitCycleMultiplicity (normalField p) Γ)
    calc ∑ Γ ∈ S, limitCycleMultiplicity (normalField p) Γ
        = ∑ Γ ∈ S_pos, limitCycleMultiplicity (normalField p) Γ +
            ∑ Γ ∈ S_neg, limitCycleMultiplicity (normalField p) Γ := hpart.symm
      _ ≤ 1 + 1 := add_le_add hsum_pos hsum_neg
      _ = 2 := by norm_num
  · intro Γ₁ Γ₂ hΓ₁ h1 hΓ₂ h2
    have h1' : ∀ q ∈ Γ₁, 0 < (1 : ℝ) * q.1 := fun q hq => by simpa using h1 q hq
    have h2' : ∀ q ∈ Γ₂, 0 < (-1 : ℝ) * q.1 := fun q hq => by linarith [h2 q hq]
    have hs₁ := hs1 p hp_s1 hnav1 hG hBC1 Γ₁ hΓ₁ h1'
    have hs₂ := hsm1 p hp_sm1 hav_m1 hG hBCm1 Γ₂ hΓ₂ h2'
    rcases lt_or_gt_of_ne hβ_ne with hβ_neg | hβ_pos
    · have hd_pos : 0 < (2 - p.k) * p.d := pos_of_mul_neg_right hβd hβ_neg.le
      right; exact ⟨hs₁.2 ⟨by linarith, by linarith⟩, hs₂.1 ⟨by linarith, by linarith⟩⟩
    · have hd_neg : (2 - p.k) * p.d < 0 := neg_of_mul_neg_right hβd hβ_pos.le
      left; exact ⟨hs₁.1 ⟨by linarith, by linarith⟩, hs₂.2 ⟨by linarith, by linarith⟩⟩

private lemma normalField_plane_bound_at {b₀ c₀ : ℝ} {p : NormalParams} (hk : 0 < p.k)
    (hno_unavail : isUnavailableSide b₀ c₀ (-1) p.c → ∀ Γ, IsPeriodicOrbit (normalField p) Γ → ¬ (∀ q ∈ Γ, q.1 < 0))
    (hone_pos : ¬ (p.α = 0 ∧ p.β = 0 ∧ (2 - p.k) * p.d = 0) → ∀ S : Finset (Set (ℝ × ℝ)),
      (∀ Γ ∈ S, IsPeriodicOrbit (normalField p) Γ ∧ ∀ q ∈ Γ, 0 < q.1) →
      ∑ Γ ∈ S, limitCycleMultiplicity (normalField p) Γ ≤ 2)
    (hone_neg : ¬ isUnavailableSide b₀ c₀ (-1) p.c → ¬ (p.α = 0 ∧ p.β = 0 ∧ (2 - p.k) * p.d = 0) →
      ∀ S : Finset (Set (ℝ × ℝ)), (∀ Γ ∈ S, IsPeriodicOrbit (normalField p) Γ ∧ ∀ q ∈ Γ, q.1 < 0) →
      ∑ Γ ∈ S, limitCycleMultiplicity (normalField p) Γ ≤ 2)
    (hsame_pos : ¬ (p.α = 0 ∧ p.β = 0 ∧ (2 - p.k) * p.d = 0) → ∀ Γ₁ Γ₂,
      IsPeriodicOrbit (normalField p) Γ₁ → IsPeriodicOrbit (normalField p) Γ₂ → Γ₁ ≠ Γ₂ →
      (∀ q ∈ Γ₁, 0 < q.1) → (∀ q ∈ Γ₂, 0 < q.1) →
      (IsAttracting (normalField p) Γ₁ ∧ IsRepelling (normalField p) Γ₂) ∨
      (IsRepelling (normalField p) Γ₁ ∧ IsAttracting (normalField p) Γ₂))
    (hsame_neg : ¬ isUnavailableSide b₀ c₀ (-1) p.c → ¬ (p.α = 0 ∧ p.β = 0 ∧ (2 - p.k) * p.d = 0) → ∀ Γ₁ Γ₂,
      IsPeriodicOrbit (normalField p) Γ₁ → IsPeriodicOrbit (normalField p) Γ₂ → Γ₁ ≠ Γ₂ →
      (∀ q ∈ Γ₁, q.1 < 0) → (∀ q ∈ Γ₂, q.1 < 0) →
      (IsAttracting (normalField p) Γ₁ ∧ IsRepelling (normalField p) Γ₂) ∨
      (IsRepelling (normalField p) Γ₁ ∧ IsAttracting (normalField p) Γ₂))
    (htwo : ¬ isUnavailableSide b₀ c₀ (-1) p.c → ¬ (p.α = 0 ∧ p.β = 0 ∧ (2 - p.k) * p.d = 0) →
      (∃ Γ₁, IsPeriodicOrbit (normalField p) Γ₁ ∧ ∀ q ∈ Γ₁, 0 < q.1) →
      (∃ Γ₂, IsPeriodicOrbit (normalField p) Γ₂ ∧ ∀ q ∈ Γ₂, q.1 < 0) →
      (∀ S : Finset (Set (ℝ × ℝ)), (∀ Γ ∈ S, IsPeriodicOrbit (normalField p) Γ) →
        ∑ Γ ∈ S, limitCycleMultiplicity (normalField p) Γ ≤ 2) ∧
      (∀ Γ₁ Γ₂, IsPeriodicOrbit (normalField p) Γ₁ → (∀ q ∈ Γ₁, 0 < q.1) →
        IsPeriodicOrbit (normalField p) Γ₂ → (∀ q ∈ Γ₂, q.1 < 0) →
        (IsAttracting (normalField p) Γ₁ ∧ IsRepelling (normalField p) Γ₂) ∨
        (IsRepelling (normalField p) Γ₁ ∧ IsAttracting (normalField p) Γ₂))) :
    totalLimitCycleMultiplicity (normalField p) ≤ 2 ∧
    ∀ Γ₁ Γ₂, IsLimitCycle (normalField p) Γ₁ → IsLimitCycle (normalField p) Γ₂ → Γ₁ ≠ Γ₂ →
      IsHyperbolic (normalField p) Γ₁ ∧ IsHyperbolic (normalField p) Γ₂ ∧
      ((IsAttracting (normalField p) Γ₁ ∧ IsRepelling (normalField p) Γ₂) ∨
       (IsRepelling (normalField p) Γ₁ ∧ IsAttracting (normalField p) Γ₂)) := by
  by_cases hG : p.α = 0 ∧ p.β = 0 ∧ (2 - p.k) * p.d = 0
  · refine ⟨iSup₂_le fun S hS => ?_, fun Γ₁ _ hΓ₁ => absurd hΓ₁ (normalField_no_limitCycle_of_G_zero (b₀ := b₀) (c₀ := c₀) hk hG)⟩
    have hE : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun Γ hΓ =>
      normalField_no_limitCycle_of_G_zero (b₀ := b₀) (c₀ := c₀) hk hG (hS Γ hΓ)
    simp [hE]
  · constructor
    · refine iSup₂_le fun S hS => ?_
      by_cases hall_pos : ∀ Γ ∈ S, ∀ q ∈ Γ, 0 < q.1
      · exact hone_pos hG S fun Γ hΓ => ⟨(hS Γ hΓ).1, hall_pos Γ hΓ⟩
      · push Not at hall_pos
        obtain ⟨Γ₂, hΓ₂, hnot2⟩ := hall_pos
        have hside₂ : ∀ q ∈ Γ₂, q.1 < 0 := (normalField_orbit_side hk (hS Γ₂ hΓ₂).1).resolve_left
          fun hall => by rcases hnot2 with ⟨q, hq, hle⟩; exact hle.not_gt (hall q hq)
        have hnav : ¬ isUnavailableSide b₀ c₀ (-1) p.c := fun hav => hno_unavail hav Γ₂ (hS Γ₂ hΓ₂).1 hside₂
        by_cases hall_neg : ∀ Γ ∈ S, ∀ q ∈ Γ, q.1 < 0
        · exact hone_neg hnav hG S fun Γ hΓ => ⟨(hS Γ hΓ).1, hall_neg Γ hΓ⟩
        · push Not at hall_neg
          obtain ⟨Γ₁, hΓ₁, hnot1⟩ := hall_neg
          have hside₁ : ∀ q ∈ Γ₁, 0 < q.1 := (normalField_orbit_side hk (hS Γ₁ hΓ₁).1).resolve_right
            fun hall => by rcases hnot1 with ⟨q, hq, hle⟩; exact hle.not_gt (hall q hq)
          exact (htwo hnav hG ⟨Γ₁, (hS Γ₁ hΓ₁).1, hside₁⟩ ⟨Γ₂, (hS Γ₂ hΓ₂).1, hside₂⟩).1 S
            fun Γ hΓ => (hS Γ hΓ).1
    · intro Γ₁ Γ₂ hΓ₁ hΓ₂ hne
      have hopp : (IsAttracting (normalField p) Γ₁ ∧ IsRepelling (normalField p) Γ₂) ∨
          (IsRepelling (normalField p) Γ₁ ∧ IsAttracting (normalField p) Γ₂) := by
        rcases normalField_orbit_side hk hΓ₁.1 with h1 | h1 <;> rcases normalField_orbit_side hk hΓ₂.1 with h2 | h2
        · exact hsame_pos hG Γ₁ Γ₂ hΓ₁.1 hΓ₂.1 hne h1 h2
        · have hnav : ¬ isUnavailableSide b₀ c₀ (-1) p.c := fun hav => hno_unavail hav Γ₂ hΓ₂.1 h2
          exact (htwo hnav hG ⟨Γ₁, hΓ₁.1, h1⟩ ⟨Γ₂, hΓ₂.1, h2⟩).2 Γ₁ Γ₂ hΓ₁.1 h1 hΓ₂.1 h2
        · have hnav : ¬ isUnavailableSide b₀ c₀ (-1) p.c := fun hav => hno_unavail hav Γ₁ hΓ₁.1 h1
          exact ((htwo hnav hG ⟨Γ₂, hΓ₂.1, h2⟩ ⟨Γ₁, hΓ₁.1, h1⟩).2 Γ₂ Γ₁ hΓ₂.1 h2 hΓ₁.1 h1).elim
            (fun ⟨ha, hr⟩ => Or.inr ⟨hr, ha⟩) (fun ⟨hr, ha⟩ => Or.inl ⟨ha, hr⟩)
        · have hnav : ¬ isUnavailableSide b₀ c₀ (-1) p.c := fun hav => hno_unavail hav Γ₁ hΓ₁.1 h1
          exact hsame_neg hnav hG Γ₁ Γ₂ hΓ₁.1 hΓ₂.1 hne h1 h2
      rcases hopp with ⟨ha, hr⟩ | ⟨hr, ha⟩
      · exact ⟨ha.2.ne, hr.ne', Or.inl ⟨ha, hr⟩⟩
      · exact ⟨hr.ne', ha.2.ne, Or.inr ⟨hr, ha⟩⟩

theorem normalField_plane_bound {b₀ c₀ : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hc0_eq : c₀ = 0 → b₀ = -2) :
    ∃ r > (0 : ℝ), ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
      totalLimitCycleMultiplicity (normalField p) ≤ 2 ∧
      ∀ Γ₁ Γ₂, IsLimitCycle (normalField p) Γ₁ → IsLimitCycle (normalField p) Γ₂ → Γ₁ ≠ Γ₂ →
        IsHyperbolic (normalField p) Γ₁ ∧ IsHyperbolic (normalField p) Γ₂ ∧
        ((IsAttracting (normalField p) Γ₁ ∧ IsRepelling (normalField p) Γ₂) ∨
         (IsRepelling (normalField p) Γ₁ ∧ IsAttracting (normalField p) Γ₂)) := by
  have hnp1 : ¬ ((1 : ℝ) = -1 ∧ 0 < c₀) := by norm_num
  obtain ⟨r_u, hr_u, hun⟩ := unavailable_side_no_periodicOrbit b₀ c₀ hval hc0_eq
  obtain ⟨r_1, hr_1, hb1⟩ := single_well_at_most_two_periodic hval hc0_eq (Or.inl rfl) hnp1
  obtain ⟨r_n1, hr_n1, hn1⟩ := nested_pair_opposite_stability hval hc0_eq (Or.inl rfl) hnp1
  by_cases hc0_pos : 0 < c₀
  · let r := min 1 (min r_u (min r_1 r_n1))
    refine ⟨r, lt_min one_pos (lt_min hr_u (lt_min hr_1 hr_n1)), fun p hp => ?_⟩
    have hk := normalField_k_pos_of_dist_lt_one (hp.trans_le (min_le_left _ _))
    have hnav1 : ¬ isUnavailableSide b₀ c₀ 1 p.c := by rintro ⟨h, _⟩; norm_num at h
    have havm1 : isUnavailableSide b₀ c₀ (-1) p.c := ⟨rfl, Or.inl hc0_pos⟩
    refine normalField_plane_bound_at (b₀ := b₀) (c₀ := c₀) hk
      (fun _ => hun p (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (Or.inl hc0_pos))
      (fun hG S hS => hb1 p (hp.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hnav1 hG S
        fun Γ hΓ => ⟨(hS Γ hΓ).1, fun q hq => by simpa using (hS Γ hΓ).2 q hq⟩)
      (fun hnav => absurd havm1 hnav)
      (fun hG Γ₁ Γ₂ h1 h2 hne hs1 hs2 => hn1 p (hp.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hnav1 hG
        Γ₁ Γ₂ h1 h2 hne (fun q hq => by simpa using hs1 q hq) (fun q hq => by simpa using hs2 q hq))
      (fun hnav => absurd havm1 hnav) (fun hnav => absurd havm1 hnav)
  · have hc0_np : c₀ ≤ 0 := not_lt.1 hc0_pos
    have hnpm1 : ¬ ((-1 : ℝ) = -1 ∧ 0 < c₀) := fun h => hc0_pos h.2
    obtain ⟨r_m1, hr_m1, hbm1⟩ := single_well_at_most_two_periodic hval hc0_eq (Or.inr rfl) hnpm1
    obtain ⟨r_nm1, hr_nm1, hnm1⟩ := nested_pair_opposite_stability hval hc0_eq (Or.inr rfl) hnpm1
    obtain ⟨r_t, hr_t, htwo⟩ := two_sided_pair_stability_and_bound hval hc0_eq hc0_np
    let r := min (min 1 (min r_u (min r_1 r_n1))) (min r_m1 (min r_nm1 r_t))
    have hr : 0 < r := lt_min (lt_min one_pos (lt_min hr_u (lt_min hr_1 hr_n1))) (lt_min hr_m1 (lt_min hr_nm1 hr_t))
    refine ⟨r, hr, fun p hp => ?_⟩
    have hp1 := hp.trans_le (min_le_left _ _); have hp2 := hp.trans_le (min_le_right _ _)
    have hk := normalField_k_pos_of_dist_lt_one (hp1.trans_le (min_le_left _ _))
    have hnav1 : ¬ isUnavailableSide b₀ c₀ 1 p.c := by rintro ⟨h, _⟩; norm_num at h
    refine normalField_plane_bound_at (b₀ := b₀) (c₀ := c₀) hk
      (fun hav => hun p (hp1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (by rcases hav with ⟨_, h⟩; exact h))
      (fun hG S hS => hb1 p (hp1.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hnav1 hG S
        fun Γ hΓ => ⟨(hS Γ hΓ).1, fun q hq => by simpa using (hS Γ hΓ).2 q hq⟩)
      (fun hnav hG S hS => hbm1 p (hp2.trans_le (min_le_left _ _)) hnav hG S
        fun Γ hΓ => ⟨(hS Γ hΓ).1, fun q hq => by linarith [(hS Γ hΓ).2 q hq]⟩)
      (fun hG Γ₁ Γ₂ h1 h2 hne hs1 hs2 => hn1 p (hp1.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hnav1 hG
        Γ₁ Γ₂ h1 h2 hne (fun q hq => by simpa using hs1 q hq) (fun q hq => by simpa using hs2 q hq))
      (fun hnav hG Γ₁ Γ₂ h1 h2 hne hs1 hs2 => hnm1 p (hp2.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hnav hG
        Γ₁ Γ₂ h1 h2 hne (fun q hq => by linarith [hs1 q hq]) (fun q hq => by linarith [hs2 q hq]))
      (htwo p (hp2.trans_le ((min_le_right _ _).trans (min_le_right _ _))))

theorem hamField_plane_bound (H : CubicPoly) (hK : ∃ K₀, IsTwoSaddleLoop H.hamField K₀) :
    ∃ U ∈ 𝓝 H.hamField, ∀ X ∈ U,
      totalLimitCycleMultiplicity X ≤ 2 ∧
      ∀ Γ₁ Γ₂, IsLimitCycle X Γ₁ → IsLimitCycle X Γ₂ → Γ₁ ≠ Γ₂ →
        IsHyperbolic X Γ₁ ∧ IsHyperbolic X Γ₂ ∧
        ((IsAttracting X Γ₁ ∧ IsRepelling X Γ₂) ∨
         (IsRepelling X Γ₁ ∧ IsAttracting X Γ₂)) := by
  obtain ⟨K₀, hK₀⟩ := hK
  obtain ⟨A₀, c₀_t, b₀, c₀, hc₀_t, hval, hc0_eq, hpush0, _⟩ := base_normal_form H K₀ hK₀
  obtain ⟨U₁, hU₁, A₁, c_t₁, P₁, hP_cont, _, _, _, hP₀, _, _, hnf⟩ := nearby_normal_form b₀ c₀
  obtain ⟨r, hr, hbound⟩ := normalField_plane_bound hval hc0_eq
  let hQ₀ := QuadField.pushforwardHomeomorph A₀ c₀_t hc₀_t.ne'
  let U' := U₁ ∩ P₁ ⁻¹' Metric.ball ⟨2, 1, b₀, c₀, 0, 0, 0⟩ r
  have hU' : U' ∈ 𝓝 (baseCubic b₀ c₀).hamField := Filter.inter_mem hU₁
    (hP_cont.continuousAt.preimage_mem_nhds (by rw [hP₀]; exact Metric.ball_mem_nhds _ hr))
  refine ⟨hQ₀ ⁻¹' U', by rw [← hpush0] at hU'; exact hQ₀.continuous.continuousAt.preimage_mem_nhds hU', fun X hX => ?_⟩
  let Y := X.pushforward A₀ c₀_t
  obtain ⟨hc₁_pos, hY_nf⟩ := hnf Y hX.1
  obtain ⟨htot, hpair⟩ := hbound (P₁ Y) hX.2
  refine ⟨?_, fun Γ₁ Γ₂ hΓ₁ hΓ₂ hne => ?_⟩
  · rwa [← QuadField.totalLimitCycleMultiplicity_pushforward hc₀_t X,
      ← QuadField.totalLimitCycleMultiplicity_pushforward hc₁_pos Y, hY_nf]
  · let Γ₁' := A₁ Y '' (A₀ '' Γ₁); let Γ₂' := A₁ Y '' (A₀ '' Γ₂)
    have hΓ₁' : IsLimitCycle (normalField (P₁ Y)) Γ₁' :=
      hY_nf ▸ (QuadField.isLimitCycle_pushforward hc₁_pos).2 ((QuadField.isLimitCycle_pushforward hc₀_t).2 hΓ₁)
    have hΓ₂' : IsLimitCycle (normalField (P₁ Y)) Γ₂' :=
      hY_nf ▸ (QuadField.isLimitCycle_pushforward hc₁_pos).2 ((QuadField.isLimitCycle_pushforward hc₀_t).2 hΓ₂)
    have hne' : Γ₁' ≠ Γ₂' := fun heq => hne (by
      ext q; constructor <;> intro hq
      · obtain ⟨_, ⟨q', hq', rfl⟩, h2⟩ := (heq ▸ (⟨A₀ q, ⟨q, hq, rfl⟩, rfl⟩ : A₁ Y (A₀ q) ∈ Γ₁') : A₁ Y (A₀ q) ∈ Γ₂')
        rwa [A₀.injective ((A₁ Y).injective h2)] at hq'
      · obtain ⟨_, ⟨q', hq', rfl⟩, h2⟩ := (heq.symm ▸ (⟨A₀ q, ⟨q, hq, rfl⟩, rfl⟩ : A₁ Y (A₀ q) ∈ Γ₂') : A₁ Y (A₀ q) ∈ Γ₁')
        rwa [A₀.injective ((A₁ Y).injective h2)] at hq')
    obtain ⟨hh1, hh2, hstab⟩ := hpair Γ₁' Γ₂' hΓ₁' hΓ₂' hne'
    have htr : ∀ {Γ}, (IsHyperbolic (normalField (P₁ Y)) (A₁ Y '' (A₀ '' Γ)) → IsHyperbolic X Γ) ∧
        (IsAttracting (normalField (P₁ Y)) (A₁ Y '' (A₀ '' Γ)) → IsAttracting X Γ) ∧
        (IsRepelling (normalField (P₁ Y)) (A₁ Y '' (A₀ '' Γ)) → IsRepelling X Γ) := fun {Γ} =>
      ⟨fun h => (QuadField.isHyperbolic_pushforward hc₀_t X Γ).1
          ((QuadField.isHyperbolic_pushforward hc₁_pos Y (A₀ '' Γ)).1 (hY_nf ▸ h)),
       fun h => (QuadField.isAttracting_pushforward hc₀_t X Γ).1
          ((QuadField.isAttracting_pushforward hc₁_pos Y (A₀ '' Γ)).1 (hY_nf ▸ h)),
       fun h => (QuadField.isRepelling_pushforward hc₀_t X Γ).1
          ((QuadField.isRepelling_pushforward hc₁_pos Y (A₀ '' Γ)).1 (hY_nf ▸ h))⟩
    exact ⟨htr.1 hh1, htr.1 hh2, hstab.elim (fun ⟨ha, hr⟩ => Or.inl ⟨htr.2.1 ha, htr.2.2 hr⟩)
      (fun ⟨hr, ha⟩ => Or.inr ⟨htr.2.2 hr, htr.2.1 ha⟩)⟩

end PlaneBoundMain

end TwoSaddlePairs
