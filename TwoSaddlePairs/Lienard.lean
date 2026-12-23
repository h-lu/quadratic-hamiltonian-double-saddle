module

public import TwoSaddlePairs.Defs
public import TwoSaddlePairs.Flow
public import TwoSaddlePairs.Poincare
public import TwoSaddlePairs.NormalForm
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Separating Line, Liénard Coordinates, Energy Balance, and Localization

This module formalizes Sections 2.2–2.3 of *Pairs of limit cycles near quadratic
Hamiltonian two-saddle loops*:
- Section 1: Separating line `x = 0` (`normalField p` with `p.k > 0` admits no
  periodic orbit intersecting `{x = 0}`), so every periodic orbit lies strictly in
  `{x > 0}` (`s = 1`) or strictly in `{x < 0}` (`s = -1`).
- Section 2: Liénard scaling coordinates `eq:scales`–`eq:lienard` (`LienardParams`,
  `toLienard`, `fromLienard`, smooth `ContDiffOn ℝ (⊤ : ℕ∞)` equivalence, ODE
  equivalence, divergence-to-`∫ G` identity, and return-map conjugacy).
- Section 3: Non-isolation when `G ≡ 0` (`A = B = C = 0`) via time-reversibility
  of `(z', v') = (v, F(z))` and `not_isLimitCycle_of_eventually_eq_id`.
- Section 4: Roots of `U` (`eq:rootpoly`, `eq:small`, `eq:L`), single-oval
  decomposition (`m < e < n`, upper/lower graphs `v₊, v₋ > 0`), energy equations
  `eq:energy`–`eq:balance`, two-sided condition `eq:twosides`, `B → 0`, and
  Lemma 2.1 (`lem:limits`, including the distant-well escape criterion).
-/

namespace TwoSaddlePairs

open scoped Topology Interval
open Filter Set

abbrev NormalParams.normalField (p : NormalParams) : QuadField :=
  TwoSaddlePairs.normalField p

private lemma NormalParams.norm_components_le (p : NormalParams) :
    |p.k| ≤ ‖p‖ ∧ |p.ρ| ≤ ‖p‖ ∧ |p.b| ≤ ‖p‖ ∧ |p.c| ≤ ‖p‖ ∧
    |p.d| ≤ ‖p‖ ∧ |p.α| ≤ ‖p‖ ∧ |p.β| ≤ ‖p‖ := by
  have h : ∀ i : Fin 7, |NormalParams.toFin p i| ≤ ‖p‖ := fun i =>
    norm_le_pi_norm (NormalParams.toFin p) i
  exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩

@[simp] lemma NormalParams.sub_k (p q : NormalParams) : (p - q).k = p.k - q.k := rfl
@[simp] lemma NormalParams.sub_ρ (p q : NormalParams) : (p - q).ρ = p.ρ - q.ρ := rfl
@[simp] lemma NormalParams.sub_b (p q : NormalParams) : (p - q).b = p.b - q.b := rfl
@[simp] lemma NormalParams.sub_c (p q : NormalParams) : (p - q).c = p.c - q.c := rfl
@[simp] lemma NormalParams.sub_d (p q : NormalParams) : (p - q).d = p.d - q.d := rfl
@[simp] lemma NormalParams.sub_α (p q : NormalParams) : (p - q).α = p.α - q.α := rfl
@[simp] lemma NormalParams.sub_β (p q : NormalParams) : (p - q).β = p.β - q.β := rfl

/-! ## Section 1: Separating line `x = 0` -/

/-- No non-constant periodic solution of a 1D autonomous ODE on `{x = 0}` exists
(`p.k * p.d = 0`). -/
private lemma not_periodic_on_x_zero {p : NormalParams}
    {γ : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (hode : ∀ t, HasDerivAt γ ((normalField p).eval (γ t)) t)
    (hper : ∀ t, γ (t + T) = γ t) (hne : ∃ t, γ t ≠ γ 0)
    (hx0 : ∀ t, (γ t).1 = 0) : False := by
  have hcont_y : Continuous fun t => (γ t).2 :=
    continuous_snd.comp (continuous_iff_continuousAt.2 fun t => (hode t).continuousAt)
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hT.le⟩ hcont_y.continuousOn
  have hy_per : ∀ t, (γ (t + T)).2 = (γ t).2 := fun t => by rw [hper t]
  have hy_all : ∀ t, (γ t).2 ≤ (γ t_max).2 := by
    intro t
    obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ico hT t 0
    have hper_y : Function.Periodic (fun s => (γ s).2) T := hy_per
    have heq : (γ (t + k • T)).2 = (γ t).2 := by simpa using hper_y.zsmul k t
    rw [← heq]
    exact ht_max ⟨hk.1, by linarith [hk.2]⟩
  have hd_y : HasDerivAt (fun t => (γ t).2) (((normalField p).eval (γ t_max)).2) t_max :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t_max (hode t_max)
  have hmax_isLocal : IsLocalMax (fun t => (γ t).2) t_max :=
    Filter.Eventually.of_forall hy_all
  have hd0 : ((normalField p).eval (γ t_max)).2 = 0 :=
    hmax_isLocal.hasDerivAt_eq_zero hd_y
  have heval0 : (normalField p).eval (0, (γ t_max).2) = (0, 0) := by
    ext
    · have hdx := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t_max (hode t_max))
      have h0 : HasDerivAt (fun t => (γ t).1) 0 t_max := by
        simpa [hx0] using hasDerivAt_const t_max (0 : ℝ)
      have heq1 := hdx.unique h0
      rw [normalField_eval] at heq1 ⊢
      simpa [hx0 t_max] using heq1
    · simpa [hx0 t_max] using hd0
  have hconst_sol : ∀ t, γ t = ((0 : ℝ), (γ t_max).2) := fun t =>
    quadField_ode_unique_univ (γ₂ := fun _ : ℝ => ((0 : ℝ), (γ t_max).2)) (t₀ := t_max) hode
      (fun r => (hasDerivAt_const r ((0 : ℝ), (γ t_max).2)).congr_deriv (by ext <;> simp [heval0]))
      (Prod.ext (hx0 t_max) rfl) t
  obtain ⟨t, ht⟩ := hne
  exact ht (by rw [hconst_sol t, hconst_sol 0])

/-- If `p.k > 0`, every periodic orbit of `normalField p` lies strictly in `{x > 0}`
or strictly in `{x < 0}`. -/
lemma normalField_orbit_side {p : NormalParams} (hk : 0 < p.k) {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPeriodicOrbit (normalField p) Γ) :
    (∀ q ∈ Γ, 0 < q.1) ∨ (∀ q ∈ Γ, q.1 < 0) := by
  rcases hΓ with ⟨γ, T, hT, hode, hper, rfl, hne⟩
  let u : ℝ → ℝ := fun t => (γ t).1
  have hu_deriv : ∀ t, HasDerivAt u (p.k * (u t * (γ t).2 + p.d)) t := fun t => by
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hode t)).congr_deriv
      (by simp [normalField_eval, u])
  have hu_cont : Continuous u := continuous_iff_continuousAt.2 fun t => (hu_deriv t).continuousAt
  have hu_per : ∀ t, u (t + T) = u t := fun t => by dsimp [u]; rw [hper t]
  have hno_zero : ∀ t, u t ≠ 0 := by
    intro t₀ hut₀
    by_cases hd0 : p.d = 0
    · -- Integrating factor gives `u t = 0` for all `t`, contradicting `not_periodic_on_x_zero`
      have h_all : ∀ t, u t = 0 := by
        intro t
        have hcont_ky : Continuous fun r => p.k * (γ r).2 :=
          continuous_const.mul (continuous_snd.comp (continuous_iff_continuousAt.2 fun r => (hode r).continuousAt))
        let F : ℝ → ℝ := fun r => u r * Real.exp (-∫ s in t₀..r, p.k * (γ s).2)
        have hF_deriv : ∀ r, HasDerivAt F 0 r := fun r => by
          have hint : HasDerivAt (fun x => -∫ s in t₀..x, p.k * (γ s).2) (-(p.k * (γ r).2)) r :=
            (intervalIntegral.integral_hasDerivAt_right
              (hcont_ky.intervalIntegrable t₀ r)
              (hcont_ky.stronglyMeasurableAtFilter _ _)
              hcont_ky.continuousAt).neg
          have hexp : HasDerivAt (fun x => Real.exp (-∫ s in t₀..x, p.k * (γ s).2))
              (Real.exp (-∫ s in t₀..r, p.k * (γ s).2) * -(p.k * (γ r).2)) r :=
            hint.exp
          have hu_r : HasDerivAt u (p.k * (γ r).2 * u r) r := by
            convert hu_deriv r using 1
            rw [hd0, add_zero]; ring
          convert (hu_r.mul hexp) using 1
          ring
        have hF_const : F t = F t₀ :=
          is_const_of_deriv_eq_zero (fun r => (hF_deriv r).differentiableAt)
            (fun r => (hF_deriv r).deriv) t t₀
        have hFt₀ : F t₀ = 0 := by simp [F, hut₀]
        rw [hFt₀] at hF_const
        exact (mul_eq_zero.1 hF_const).resolve_right (Real.exp_pos _).ne'
      exact not_periodic_on_x_zero hT hode hper hne h_all
    · -- When `p.d ≠ 0`, `u'(z) = p.k * p.d` has fixed nonzero sign at every root `z` of `u`.
      have hdu_at_zero : ∀ z, u z = 0 → HasDerivAt u (p.k * p.d) z := fun z hz => by
        simpa [hz, zero_mul, zero_add] using hu_deriv z
      have hkd_ne : p.k * p.d ≠ 0 := mul_ne_zero hk.ne' hd0
      have h_all_same : (∀ t, 0 ≤ u t) ∨ (∀ t, u t ≤ 0) := by
        by_contra hboth
        push Not at hboth
        obtain ⟨⟨t_neg, ht_neg⟩, ⟨t_pos, ht_pos⟩⟩ := hboth
        -- Consider `p.k * p.d > 0` vs `p.k * p.d < 0`
        have hhit_zero_pos : ∀ z₀, u z₀ = 0 → 0 < p.k * p.d → False := fun z₀ hz₀ hpos => by
          have hz_deriv := hdu_at_zero z₀ hz₀
          have hright : ∀ᶠ t in 𝓝[>] z₀, 0 < u t := by
            have htend : Tendsto (fun t => (t - z₀)⁻¹ * u t) (𝓝[≠] z₀) (𝓝 (p.k * p.d)) :=
              (hasDerivAt_iff_tendsto_slope.1 hz_deriv).congr (fun t => by simp [slope, smul_eq_mul, hz₀])
            have h1 := (htend.mono_left (nhdsWithin_mono z₀ fun _ (hx : _ ∈ Set.Ioi z₀) => ne_of_gt hx))
              (Ioi_mem_nhds hpos)
            filter_upwards [h1, self_mem_nhdsWithin] with t ht (htgt : z₀ < t)
            have hpos_inv : 0 < (t - z₀)⁻¹ := inv_pos.2 (sub_pos.2 htgt)
            exact pos_of_mul_pos_right ht hpos_inv.le
          have hleft : ∀ᶠ t in 𝓝[<] (z₀ + T), u t < 0 := by
            have hzT : u (z₀ + T) = 0 := by rw [hu_per, hz₀]
            have hzT_deriv := hdu_at_zero (z₀ + T) hzT
            have htend : Tendsto (fun t => (t - (z₀ + T))⁻¹ * u t) (𝓝[≠] (z₀ + T)) (𝓝 (p.k * p.d)) :=
              (hasDerivAt_iff_tendsto_slope.1 hzT_deriv).congr (fun t => by simp [slope, smul_eq_mul, hzT])
            have h1 := (htend.mono_left (nhdsWithin_mono (z₀ + T) fun _ (hx : _ ∈ Set.Iio (z₀ + T)) => ne_of_lt hx))
              (Ioi_mem_nhds hpos)
            filter_upwards [h1, self_mem_nhdsWithin] with t ht (htlt : t < z₀ + T)
            have hneg_sub : t - (z₀ + T) < 0 := sub_neg.2 htlt
            have hneg_mul : (t - (z₀ + T)) * ((t - (z₀ + T))⁻¹ * u t) < 0 :=
              mul_neg_of_neg_of_pos hneg_sub ht
            rwa [mul_inv_cancel_left₀ hneg_sub.ne] at hneg_mul
          obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.1 hright
          obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.1 hleft
          let α : ℝ := z₀ + min (δ₁ / 2) (T / 3)
          let β : ℝ := z₀ + T - min (δ₂ / 2) (T / 3)
          have h3pos : (0 : ℝ) < 3 := by norm_num
          have hα_pos : 0 < u α := by
            have hα_sub : 0 < α - z₀ := by dsimp [α]; ring_nf; positivity
            have h_ball : α ∈ Metric.ball z₀ δ₁ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_pos hα_sub]
              dsimp [α]
              have hlt1 : min (δ₁ / 2) (T / 3) < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
              linarith
            have h_ioi : α ∈ Set.Ioi z₀ := by
              rw [Set.mem_Ioi]; dsimp [α]; linarith [lt_min (half_pos hδ₁_pos) (div_pos hT h3pos)]
            exact hδ₁ ⟨h_ball, h_ioi⟩
          have hβ_neg : u β < 0 := by
            have hβ_sub : β - (z₀ + T) < 0 := by
              dsimp [β]; linarith [lt_min (half_pos hδ₂_pos) (div_pos hT h3pos)]
            have h_ball : β ∈ Metric.ball (z₀ + T) δ₂ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg hβ_sub]
              dsimp [β]
              have hlt2 : min (δ₂ / 2) (T / 3) < δ₂ := (min_le_left _ _).trans_lt (half_lt_self hδ₂_pos)
              linarith
            have h_iio : β ∈ Set.Iio (z₀ + T) := by
              rw [Set.mem_Iio]; dsimp [β]; linarith [lt_min (half_pos hδ₂_pos) (div_pos hT h3pos)]
            exact hδ₂ ⟨h_ball, h_iio⟩
          have hαβ : α ≤ β := by
            dsimp [α, β]; linarith [min_le_right (δ₁ / 2) (T / 3), min_le_right (δ₂ / 2) (T / 3)]
          obtain ⟨z_iv, hz_iv, hz_iv0⟩ := intermediate_value_Icc' hαβ hu_cont.continuousOn ⟨hβ_neg.le, hα_pos.le⟩
          let Z : Set ℝ := Set.Icc α β ∩ {t | u t = 0}
          have hZ_closed : IsClosed Z := isClosed_Icc.inter (isClosed_singleton.preimage hu_cont)
          have hZ_ne : Z.Nonempty := ⟨z_iv, hz_iv, hz_iv0⟩
          have hZ_bdd : BddBelow Z := ⟨α, fun _ hx => hx.1.1⟩
          let z₁ : ℝ := sInf Z
          have hz₁_mem : z₁ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
          have hz₁_0 : u z₁ = 0 := hz₁_mem.2
          have hz₁_gt : α < z₁ := lt_of_le_of_ne hz₁_mem.1.1 (fun heq => by rw [← heq] at hz₁_0; linarith)
          have hpos_Ico : ∀ t ∈ Set.Ico α z₁, 0 < u t := by
            intro t ht
            by_contra hle
            push Not at hle
            obtain ⟨zc, hzc, hzc0⟩ := intermediate_value_Icc' ht.1 hu_cont.continuousOn ⟨hle, hα_pos.le⟩
            have hzc_Z : zc ∈ Z := ⟨⟨hzc.1, hzc.2.trans (ht.2.le.trans hz₁_mem.1.2)⟩, hzc0⟩
            linarith [csInf_le hZ_bdd hzc_Z, hzc.2, ht.2]
          have hz₁_deriv := hdu_at_zero z₁ hz₁_0
          have htend1 : Tendsto (fun t => (t - z₁)⁻¹ * u t) (𝓝[<] z₁) (𝓝 (p.k * p.d)) :=
            ((hasDerivAt_iff_tendsto_slope.1 hz₁_deriv).mono_left
              (nhdsWithin_mono z₁ fun _ (hx : _ ∈ Set.Iio z₁) => ne_of_lt hx)).congr
              (fun t => by simp [slope, smul_eq_mul, hz₁_0])
          have hle0 : p.k * p.d ≤ 0 := by
            refine le_of_tendsto htend1 ?_
            filter_upwards [Ico_mem_nhdsLT hz₁_gt] with t ht
            have hneg_sub : t - z₁ < 0 := sub_neg.2 ht.2
            exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hneg_sub.le) (hpos_Ico t ht).le
          linarith
        have hhit_zero_neg : ∀ z₀, u z₀ = 0 → p.k * p.d < 0 → False := fun z₀ hz₀ hneg => by
          have hz_deriv := hdu_at_zero z₀ hz₀
          have hright : ∀ᶠ t in 𝓝[>] z₀, u t < 0 := by
            have htend : Tendsto (fun t => (t - z₀)⁻¹ * u t) (𝓝[≠] z₀) (𝓝 (p.k * p.d)) :=
              (hasDerivAt_iff_tendsto_slope.1 hz_deriv).congr (fun t => by simp [slope, smul_eq_mul, hz₀])
            have h1 := (htend.mono_left (nhdsWithin_mono z₀ fun _ (hx : _ ∈ Set.Ioi z₀) => ne_of_gt hx))
              (Iio_mem_nhds hneg)
            filter_upwards [h1, self_mem_nhdsWithin] with t ht (htgt : z₀ < t)
            have hneg_mul : (t - z₀) * ((t - z₀)⁻¹ * u t) < 0 :=
              mul_neg_of_pos_of_neg (sub_pos.2 htgt) ht
            rwa [mul_inv_cancel_left₀ (sub_pos.2 htgt).ne'] at hneg_mul
          have hleft : ∀ᶠ t in 𝓝[<] (z₀ + T), 0 < u t := by
            have hzT : u (z₀ + T) = 0 := by rw [hu_per, hz₀]
            have hzT_deriv := hdu_at_zero (z₀ + T) hzT
            have htend : Tendsto (fun t => (t - (z₀ + T))⁻¹ * u t) (𝓝[≠] (z₀ + T)) (𝓝 (p.k * p.d)) :=
              (hasDerivAt_iff_tendsto_slope.1 hzT_deriv).congr (fun t => by simp [slope, smul_eq_mul, hzT])
            have h1 := (htend.mono_left (nhdsWithin_mono (z₀ + T) fun _ (hx : _ ∈ Set.Iio (z₀ + T)) => ne_of_lt hx))
              (Iio_mem_nhds hneg)
            filter_upwards [h1, self_mem_nhdsWithin] with t ht (htlt : t < z₀ + T)
            have hpos_mul : 0 < (t - (z₀ + T)) * ((t - (z₀ + T))⁻¹ * u t) :=
              mul_pos_of_neg_of_neg (sub_neg.2 htlt) ht
            rwa [mul_inv_cancel_left₀ (sub_neg.2 htlt).ne] at hpos_mul
          obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.1 hright
          obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.1 hleft
          let α : ℝ := z₀ + min (δ₁ / 2) (T / 3)
          let β : ℝ := z₀ + T - min (δ₂ / 2) (T / 3)
          have h3pos : (0 : ℝ) < 3 := by norm_num
          have hα_neg : u α < 0 := by
            have hα_sub : 0 < α - z₀ := by dsimp [α]; ring_nf; positivity
            have h_ball : α ∈ Metric.ball z₀ δ₁ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_pos hα_sub]
              dsimp [α]
              have hlt1 : min (δ₁ / 2) (T / 3) < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
              linarith
            have h_ioi : α ∈ Set.Ioi z₀ := by
              rw [Set.mem_Ioi]; dsimp [α]; linarith [lt_min (half_pos hδ₁_pos) (div_pos hT h3pos)]
            exact hδ₁ ⟨h_ball, h_ioi⟩
          have hβ_pos : 0 < u β := by
            have hβ_sub : β - (z₀ + T) < 0 := by
              dsimp [β]; linarith [lt_min (half_pos hδ₂_pos) (div_pos hT h3pos)]
            have h_ball : β ∈ Metric.ball (z₀ + T) δ₂ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg hβ_sub]
              dsimp [β]
              have hlt2 : min (δ₂ / 2) (T / 3) < δ₂ := (min_le_left _ _).trans_lt (half_lt_self hδ₂_pos)
              linarith
            have h_iio : β ∈ Set.Iio (z₀ + T) := by
              rw [Set.mem_Iio]; dsimp [β]; linarith [lt_min (half_pos hδ₂_pos) (div_pos hT h3pos)]
            exact hδ₂ ⟨h_ball, h_iio⟩
          have hαβ : α ≤ β := by
            dsimp [α, β]; linarith [min_le_right (δ₁ / 2) (T / 3), min_le_right (δ₂ / 2) (T / 3)]
          obtain ⟨z_iv, hz_iv, hz_iv0⟩ := intermediate_value_Icc hαβ hu_cont.continuousOn ⟨hα_neg.le, hβ_pos.le⟩
          let Z : Set ℝ := Set.Icc α β ∩ {t | u t = 0}
          have hZ_closed : IsClosed Z := isClosed_Icc.inter (isClosed_singleton.preimage hu_cont)
          have hZ_ne : Z.Nonempty := ⟨z_iv, hz_iv, hz_iv0⟩
          have hZ_bdd : BddBelow Z := ⟨α, fun _ hx => hx.1.1⟩
          let z₁ : ℝ := sInf Z
          have hz₁_mem : z₁ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
          have hz₁_0 : u z₁ = 0 := hz₁_mem.2
          have hz₁_gt : α < z₁ := lt_of_le_of_ne hz₁_mem.1.1 (fun heq => by rw [← heq] at hz₁_0; linarith)
          have hneg_Ico : ∀ t ∈ Set.Ico α z₁, u t < 0 := by
            intro t ht
            by_contra hge
            push Not at hge
            obtain ⟨zc, hzc, hzc0⟩ := intermediate_value_Icc ht.1 hu_cont.continuousOn ⟨hα_neg.le, hge⟩
            have hzc_Z : zc ∈ Z := ⟨⟨hzc.1, hzc.2.trans (ht.2.le.trans hz₁_mem.1.2)⟩, hzc0⟩
            linarith [csInf_le hZ_bdd hzc_Z, hzc.2, ht.2]
          have hz₁_deriv := hdu_at_zero z₁ hz₁_0
          have htend1 : Tendsto (fun t => (t - z₁)⁻¹ * u t) (𝓝[<] z₁) (𝓝 (p.k * p.d)) :=
            ((hasDerivAt_iff_tendsto_slope.1 hz₁_deriv).mono_left
              (nhdsWithin_mono z₁ fun _ (hx : _ ∈ Set.Iio z₁) => ne_of_lt hx)).congr
              (fun t => by simp [slope, smul_eq_mul, hz₁_0])
          have hge0 : 0 ≤ p.k * p.d := by
            refine ge_of_tendsto htend1 ?_
            filter_upwards [Ico_mem_nhdsLT hz₁_gt] with t ht
            have hneg_sub : t - z₁ < 0 := sub_neg.2 ht.2
            exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 hneg_sub.le) (hneg_Ico t ht).le
          linarith
        rcases lt_or_gt_of_ne hkd_ne with hneg | hpos
        · exact hhit_zero_neg t₀ hut₀ hneg
        · exact hhit_zero_pos t₀ hut₀ hpos
      -- Now if `∀ t, 0 ≤ u t`, `u(t₀) = 0` is a global minimum so `u'(t₀) = 0`, contradicting `hkd_ne`!
      rcases h_all_same with hge | hle
      · have hmin : IsLocalMin u t₀ := Filter.Eventually.of_forall fun t => by rw [hut₀]; exact hge t
        have hder0 : p.k * p.d = 0 := hmin.hasDerivAt_eq_zero (hdu_at_zero t₀ hut₀)
        exact hkd_ne hder0
      · have hmax : IsLocalMax u t₀ := Filter.Eventually.of_forall fun t => by rw [hut₀]; exact hle t
        have hder0 : p.k * p.d = 0 := hmax.hasDerivAt_eq_zero (hdu_at_zero t₀ hut₀)
        exact hkd_ne hder0
  -- Since `u` is continuous on connected `ℝ` and never `0`, `u` has constant strict sign!
  rcases lt_or_gt_of_ne (hno_zero 0) with hneg0 | hpos0
  · right
    rintro _ ⟨t, rfl⟩
    by_contra hge
    push Not at hge
    rcases le_total 0 t with ht0 | ht0
    · obtain ⟨z, _, hz0⟩ := intermediate_value_Icc ht0 hu_cont.continuousOn ⟨hneg0.le, hge⟩
      exact hno_zero z hz0
    · obtain ⟨z, _, hz0⟩ := intermediate_value_Icc' ht0 hu_cont.continuousOn ⟨hneg0.le, hge⟩
      exact hno_zero z hz0
  · left
    rintro _ ⟨t, rfl⟩
    by_contra hle
    push Not at hle
    rcases le_total 0 t with ht0 | ht0
    · obtain ⟨z, _, hz0⟩ := intermediate_value_Icc' ht0 hu_cont.continuousOn ⟨hle, hpos0.le⟩
      exact hno_zero z hz0
    · obtain ⟨z, _, hz0⟩ := intermediate_value_Icc ht0 hu_cont.continuousOn ⟨hle, hpos0.le⟩
      exact hno_zero z hz0

/-! ## Section 2: Liénard scaling coordinates (`eq:scales`, `eq:params`, `eq:lienard`) -/

/-- Parameters of the Liénard scaling `eq:scales`–`eq:params` on side `s ∈ {1, -1}`
with scale `σ = δ² > 0`. -/
structure LienardParams where
  k : ℝ
  s : ℝ
  δ : ℝ
  ρ : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  α : ℝ
  β : ℝ
  hk_pos : 0 < k
  hs : s = 1 ∨ s = -1
  hδ_pos : 0 < δ

namespace LienardParams

/-- Underlying `NormalParams`. -/
def toNormalParams (lp : LienardParams) : NormalParams :=
  ⟨lp.k, lp.ρ, lp.b, lp.c, lp.d, lp.α, lp.β⟩

/-- Spatial scale `σ = δ²`. -/
def σ (lp : LienardParams) : ℝ := lp.δ ^ 2

lemma hσ_pos (lp : LienardParams) : 0 < lp.σ := sq_pos_of_pos lp.hδ_pos

lemma hs_sq (lp : LienardParams) : lp.s ^ 2 = 1 := by
  rcases lp.hs with h | h <;> simp [h]

lemma hs_ne (lp : LienardParams) : lp.s ≠ 0 := by
  rcases lp.hs with h | h <;> simp [h]

/-- Derived constants from `eq:params`. -/
def D (lp : LienardParams) : ℝ := lp.s * lp.δ ^ 3 * lp.d
def R (lp : LienardParams) : ℝ := lp.ρ - lp.β * lp.d
def b_s (lp : LienardParams) : ℝ := lp.s * lp.b
noncomputable def c_s (lp : LienardParams) : ℝ := lp.c / lp.σ
def A (lp : LienardParams) : ℝ := lp.δ * lp.α
noncomputable def B (lp : LienardParams) : ℝ := lp.s * lp.β / lp.δ
def C (lp : LienardParams) : ℝ := (2 - lp.k) * lp.D
def γ_coeff (lp : LienardParams) : ℝ := (2 - lp.k) * lp.d

/-- Potential derivative factor `U(q) = σ R + b_s q + c_s q² - A D / q - D² / q²`. -/
noncomputable def U (lp : LienardParams) (q : ℝ) : ℝ :=
  lp.σ * lp.R + lp.b_s * q + lp.c_s * q ^ 2 - lp.A * lp.D / q - lp.D ^ 2 / q ^ 2

/-- Liénard restoring term `F(z) = z * U(z^k)` (`z > 0`). -/
noncomputable def F (lp : LienardParams) (z : ℝ) : ℝ :=
  z * lp.U (z ^ lp.k)

/-- Liénard damping coefficient `G(z) = A + B * z^k + C / z^k` (`z > 0`). -/
noncomputable def G (lp : LienardParams) (z : ℝ) : ℝ :=
  lp.A + lp.B * z ^ lp.k + lp.C / z ^ lp.k

/-- Coordinate diffeomorphism `(x, y) ↦ (z, v)` from `{s x > 0}` onto `{z > 0}` (`eq:scales`). -/
noncomputable def toLienard (lp : LienardParams) (p : ℝ × ℝ) : ℝ × ℝ :=
  let q := lp.s * lp.σ * p.1
  let z := q ^ (1 / lp.k)
  let Y := lp.δ * p.2
  (z, z * (Y + lp.D / q))

/-- Inverse diffeomorphism `(z, v) ↦ (x, y)` from `{z > 0}` onto `{s x > 0}` (`eq:scales`). -/
noncomputable def fromLienard (lp : LienardParams) (w : ℝ × ℝ) : ℝ × ℝ :=
  let q := w.1 ^ lp.k
  let x := lp.s * q / lp.σ
  let y := (w.2 / w.1 - lp.D / q) / lp.δ
  (x, y)

lemma fromLienard_toLienard (lp : LienardParams) {p : ℝ × ℝ} (hp : 0 < lp.s * p.1) :
    lp.fromLienard (lp.toLienard p) = p := by
  have hq_pos : 0 < lp.s * lp.σ * p.1 := by
    have : lp.s * lp.σ * p.1 = lp.σ * (lp.s * p.1) := by ring
    rw [this]; exact mul_pos lp.hσ_pos hp
  have hz_pos : 0 < (lp.s * lp.σ * p.1) ^ (1 / lp.k) := Real.rpow_pos_of_pos hq_pos _
  have hz_pow : ((lp.s * lp.σ * p.1) ^ (1 / lp.k)) ^ lp.k = lp.s * lp.σ * p.1 := by
    rw [← Real.rpow_mul hq_pos.le, one_div_mul_cancel lp.hk_pos.ne', Real.rpow_one]
  dsimp [fromLienard, toLienard]
  rw [hz_pow]
  ext
  · have : lp.s ^ 2 = 1 := lp.hs_sq
    field_simp [lp.hσ_pos.ne']
    rw [this, one_mul]
  · field_simp [hz_pos.ne', hq_pos.ne', lp.hδ_pos.ne']
    ring

lemma toLienard_fromLienard (lp : LienardParams) {w : ℝ × ℝ} (hw : 0 < w.1) :
    lp.toLienard (lp.fromLienard w) = w := by
  have hq_pos : 0 < w.1 ^ lp.k := Real.rpow_pos_of_pos hw _
  have hq_eq : lp.s * lp.σ * (lp.s * w.1 ^ lp.k / lp.σ) = w.1 ^ lp.k := by
    have : lp.s ^ 2 = 1 := lp.hs_sq
    field_simp [lp.hσ_pos.ne']
    nlinarith [this]
  have hz_eq : (w.1 ^ lp.k) ^ (1 / lp.k) = w.1 := by
    rw [← Real.rpow_mul hw.le, mul_one_div_cancel lp.hk_pos.ne', Real.rpow_one]
  dsimp [toLienard, fromLienard]
  rw [hq_eq, hz_eq]
  ext
  · rfl
  · field_simp [lp.hδ_pos.ne', hw.ne', hq_pos.ne']
    ring

lemma fromLienard_mem_side (lp : LienardParams) {w : ℝ × ℝ} (hw : 0 < w.1) :
    0 < lp.s * (lp.fromLienard w).1 := by
  dsimp [fromLienard]
  have hq_pos : 0 < w.1 ^ lp.k := Real.rpow_pos_of_pos hw _
  have h_eq : lp.s * (lp.s * w.1 ^ lp.k / lp.σ) = w.1 ^ lp.k / lp.σ := by
    have := lp.hs_sq
    field_simp [lp.hσ_pos.ne']
    nlinarith [this]
  rw [h_eq]
  exact div_pos hq_pos lp.hσ_pos

lemma toLienard_pos (lp : LienardParams) {p : ℝ × ℝ} (hp : 0 < lp.s * p.1) :
    0 < (lp.toLienard p).1 := by
  dsimp [toLienard]
  have hq_pos : 0 < lp.s * lp.σ * p.1 := by
    rw [show lp.s * lp.σ * p.1 = lp.σ * (lp.s * p.1) by ring]
    exact mul_pos lp.hσ_pos hp
  exact Real.rpow_pos_of_pos hq_pos _

lemma contDiffOn_toLienard (lp : LienardParams) :
    ContDiffOn ℝ (⊤ : ℕ∞) lp.toLienard {p : ℝ × ℝ | 0 < lp.s * p.1} := by
  rw [isOpen_lt continuous_const (continuous_const.mul continuous_fst) |>.contDiffOn_iff]
  rintro ⟨x, y⟩ hx
  have hq_pos : 0 < lp.s * lp.σ * x := by
    rw [show lp.s * lp.σ * x = lp.σ * (lp.s * x) by ring]
    exact mul_pos lp.hσ_pos hx
  have hq_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => lp.s * lp.σ * p.1) (x, y) := by fun_prop
  have hz_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (lp.s * lp.σ * p.1) ^ (1 / lp.k)) (x, y) := by
    have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ => r ^ (1 / lp.k)) (lp.s * lp.σ * x) :=
      Real.contDiffAt_rpow_const_of_ne hq_pos.ne'
    exact hr.comp (x, y) hq_cd
  have hinv_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => lp.D / (lp.s * lp.σ * p.1)) (x, y) :=
    contDiffAt_const.div hq_cd hq_pos.ne'
  have hv_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (lp.s * lp.σ * p.1) ^ (1 / lp.k) * (lp.δ * p.2 + lp.D / (lp.s * lp.σ * p.1)))
      (x, y) :=
    hz_cd.mul ((contDiffAt_const.mul contDiffAt_snd).add hinv_cd)
  exact hz_cd.prodMk hv_cd

lemma contDiffOn_fromLienard (lp : LienardParams) :
    ContDiffOn ℝ (⊤ : ℕ∞) lp.fromLienard {w : ℝ × ℝ | 0 < w.1} := by
  rw [(isOpen_lt continuous_const continuous_fst).contDiffOn_iff]
  rintro ⟨z, v⟩ (hz : 0 < z)
  have hq_pos : 0 < z ^ lp.k := Real.rpow_pos_of_pos hz _
  have hq_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => w.1 ^ lp.k) (z, v) :=
    (Real.contDiffAt_rpow_const_of_ne hz.ne').comp (z, v) contDiffAt_fst
  have hx_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => lp.s * w.1 ^ lp.k / lp.σ) (z, v) :=
    (contDiffAt_const.mul hq_cd).div_const _
  have hy_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => (w.2 / w.1 - lp.D / w.1 ^ lp.k) / lp.δ) (z, v) :=
    ((contDiffAt_snd.div contDiffAt_fst hz.ne').sub (contDiffAt_const.div hq_cd hq_pos.ne')).div_const _
  exact hx_cd.prodMk hy_cd

/-- Smoothness of `F` and `G` on `(0, ∞)`. -/
lemma contDiffOn_F_G (lp : LienardParams) :
    ContDiffOn ℝ (⊤ : ℕ∞) lp.F (Set.Ioi 0) ∧ ContDiffOn ℝ (⊤ : ℕ∞) lp.G (Set.Ioi 0) := by
  constructor
  · rw [isOpen_Ioi.contDiffOn_iff]
    intro z hz
    have hq_pos : 0 < z ^ lp.k := Real.rpow_pos_of_pos hz _
    have hq_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ => z ^ lp.k) z :=
      Real.contDiffAt_rpow_const_of_ne hz.ne'
    have hU_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ => lp.U (z ^ lp.k)) z :=
      ((((contDiffAt_const.add (contDiffAt_const.mul hq_cd)).add
        (contDiffAt_const.mul (hq_cd.pow 2))).sub (contDiffAt_const.div hq_cd hq_pos.ne')).sub
        (contDiffAt_const.div (hq_cd.pow 2) (pow_ne_zero 2 hq_pos.ne')))
    exact contDiffAt_id.mul hU_cd
  · rw [isOpen_Ioi.contDiffOn_iff]
    intro z hz
    have hq_pos : 0 < z ^ lp.k := Real.rpow_pos_of_pos hz _
    have hq_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ => z ^ lp.k) z :=
      Real.contDiffAt_rpow_const_of_ne hz.ne'
    exact (contDiffAt_const.add (contDiffAt_const.mul hq_cd)).add
      (contDiffAt_const.div hq_cd hq_pos.ne')

/-- Differential of `toLienard` maps `(normalField lp.toNormalParams).eval p`
multiplied by `δ` to `(v, F z + G z * v)` (`eq:scales`–`eq:lienard`). -/
lemma hasDerivAt_toLienard_of_ode (lp : LienardParams) {γ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (hs : 0 < lp.s * (γ (lp.δ * t₀)).1)
    (hode : HasDerivAt γ (lp.toNormalParams.normalField.eval (γ (lp.δ * t₀))) (lp.δ * t₀)) :
    let w := fun τ : ℝ => lp.toLienard (γ (lp.δ * τ))
    HasDerivAt w ((w t₀).2, lp.F (w t₀).1 + lp.G (w t₀).1 * (w t₀).2) t₀ := by
  intro w
  let x : ℝ → ℝ := fun τ => (γ (lp.δ * τ)).1
  let y : ℝ → ℝ := fun τ => (γ (lp.δ * τ)).2
  let q : ℝ → ℝ := fun τ => lp.s * lp.σ * x τ
  let Y : ℝ → ℝ := fun τ => lp.δ * y τ
  have hγ_scaled : HasDerivAt (fun τ => γ (lp.δ * τ))
      (lp.δ • (normalField lp.toNormalParams).eval (γ (lp.δ * t₀))) t₀ := by
    have hm : HasDerivAt (fun τ => lp.δ * τ) lp.δ t₀ := by
      simpa using (hasDerivAt_id t₀).const_mul lp.δ
    exact ((hode.scomp t₀ hm).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv rfl
  have hx_d : HasDerivAt x (lp.δ * (lp.k * (x t₀ * y t₀ + lp.d))) t₀ := by
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ hγ_scaled).congr_deriv
      (by simp [x, y, toNormalParams, normalField_eval, smul_eq_mul])
  have hy_d : HasDerivAt y
      (lp.δ * (lp.ρ + lp.b * x t₀ + lp.c * (x t₀) ^ 2 +
        (lp.α + lp.β * x t₀) * y t₀ - (y t₀) ^ 2)) t₀ := by
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ hγ_scaled).congr_deriv
      (by simp [x, y, toNormalParams, normalField_eval, smul_eq_mul])
  have hq_pos : 0 < q t₀ := by
    dsimp [q, x]
    rw [show lp.s * lp.σ * (γ (lp.δ * t₀)).1 = lp.σ * (lp.s * (γ (lp.δ * t₀)).1) by ring]
    exact mul_pos lp.hσ_pos hs
  have hq_d : HasDerivAt q (lp.k * (q t₀ * Y t₀ + lp.D)) t₀ := by
    convert (hx_d.const_mul (lp.s * lp.σ)) using 1
    dsimp [q, x, Y, y, D, σ]
    ring
  have hY_d : HasDerivAt Y
      (lp.σ * lp.ρ + lp.b_s * q t₀ + lp.c_s * (q t₀) ^ 2 +
        (lp.A + lp.B * q t₀) * Y t₀ - (Y t₀) ^ 2) t₀ := by
    convert (hy_d.const_mul lp.δ) using 1
    have hs2 : lp.s ^ 2 = 1 := lp.hs_sq
    dsimp [q, x, Y, y, σ, b_s, c_s, A, B]
    field_simp [lp.hσ_pos.ne', lp.hδ_pos.ne']
    rw [hs2]; ring
  have hz_d : HasDerivAt (fun τ => (q τ) ^ (1 / lp.k)) ((w t₀).2) t₀ := by
    have hrp := (Real.hasDerivAt_rpow_const (p := 1 / lp.k) (Or.inl hq_pos.ne')).comp t₀ hq_d
    have hzm1 : (q t₀) ^ (1 / lp.k - 1) = (q t₀) ^ (1 / lp.k) / q t₀ := by
      rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_neg hq_pos.le, Real.rpow_one, ← div_eq_mul_inv]
    refine hrp.congr_deriv ?_
    rw [hzm1]
    set z_q : ℝ := (q t₀) ^ (1 / lp.k)
    have hcalc : (1 / lp.k * (z_q / q t₀)) * (lp.k * (q t₀ * Y t₀ + lp.D)) =
        z_q * (Y t₀ + lp.D / q t₀) := by
      field_simp [hq_pos.ne', lp.hk_pos.ne']
    exact hcalc
  have hDinv_d : HasDerivAt (fun τ => lp.D / q τ)
      (-(lp.D * (lp.k * (q t₀ * Y t₀ + lp.D)) / (q t₀) ^ 2)) t₀ := by
    have := (hasDerivAt_const t₀ lp.D).div hq_d hq_pos.ne'
    convert this using 1
    ring
  have hv_d : HasDerivAt (fun τ => (q τ) ^ (1 / lp.k) * (Y τ + lp.D / q τ))
      (lp.F (w t₀).1 + lp.G (w t₀).1 * (w t₀).2) t₀ := by
    refine (hz_d.mul (hY_d.add hDinv_d)).congr_deriv ?_
    set z := (w t₀).1
    set v := (w t₀).2
    have hz_def : z = (q t₀) ^ (1 / lp.k) := rfl
    have hv_def : v = z * (Y t₀ + lp.D / q t₀) := rfl
    have hz_pos : 0 < z := Real.rpow_pos_of_pos hq_pos _
    have hzk : z ^ lp.k = q t₀ := by
      rw [hz_def, ← Real.rpow_mul hq_pos.le, one_div_mul_cancel lp.hk_pos.ne', Real.rpow_one]
    have hq_eq : q t₀ = z ^ lp.k := hzk.symm
    have hY_eq : Y t₀ = v / z - lp.D / z ^ lp.k := by
      rw [hv_def, ← hq_eq]; field_simp [hz_pos.ne']; ring
    have hadd_eq : (Y + fun τ => lp.D / q τ) t₀ = v / z := by
      simp only [Pi.add_apply, hY_eq, hq_eq]; ring
    rw [← hz_def, hadd_eq, hY_eq, hq_eq]
    dsimp [F, G, U, R, A, B, C, D, b_s, c_s, σ]
    field_simp [hz_pos.ne', lp.hδ_pos.ne']
    rcases lp.hs with hs1 | hs1 <;> (rw [hs1]; ring)
  exact hz_d.prodMk hv_d

/-- Converse ODE equivalence: `fromLienard w(t / δ)` solves `normalField lp.toNormalParams`. -/
lemma hasDerivAt_fromLienard_of_ode (lp : LienardParams) {w : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (hw_pos : 0 < (w (t₀ / lp.δ)).1)
    (hw_d : HasDerivAt w ((w (t₀ / lp.δ)).2, lp.F (w (t₀ / lp.δ)).1 + lp.G (w (t₀ / lp.δ)).1 * (w (t₀ / lp.δ)).2)
      (t₀ / lp.δ)) :
    HasDerivAt (fun t => lp.fromLienard (w (t / lp.δ)))
      (lp.toNormalParams.normalField.eval (lp.fromLienard (w (t₀ / lp.δ)))) t₀ := by
  let τ₀ := t₀ / lp.δ
  let q_t : ℝ → ℝ := fun τ => (w τ).1 ^ lp.k
  have hz_d : HasDerivAt (fun τ => (w τ).1) (w τ₀).2 τ₀ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ₀ hw_d
  have hv_d : HasDerivAt (fun τ => (w τ).2) (lp.F (w τ₀).1 + lp.G (w τ₀).1 * (w τ₀).2) τ₀ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ₀ hw_d
  have hq_pos : 0 < (w τ₀).1 ^ lp.k := Real.rpow_pos_of_pos hw_pos _
  have hq_d : HasDerivAt (fun τ => (w τ).1 ^ lp.k) (lp.k * (w τ₀).1 ^ (lp.k - 1) * (w τ₀).2) τ₀ := by
    have h := hz_d.rpow_const (p := lp.k) (Or.inl hw_pos.ne')
    convert h using 1; ring
  have hx_τ : HasDerivAt (fun τ => lp.s * q_t τ / lp.σ)
      (lp.s * (lp.k * (w τ₀).1 ^ (lp.k - 1) * (w τ₀).2) / lp.σ) τ₀ :=
    (hq_d.const_mul lp.s).div_const lp.σ
  have hy_τ : HasDerivAt (fun τ => ((w τ).2 / (w τ).1 - lp.D / q_t τ) / lp.δ)
      ((( (lp.F (w τ₀).1 + lp.G (w τ₀).1 * (w τ₀).2) * (w τ₀).1 - (w τ₀).2 * (w τ₀).2 ) / (w τ₀).1 ^ 2 -
        (-lp.D * (lp.k * (w τ₀).1 ^ (lp.k - 1) * (w τ₀).2) / (q_t τ₀) ^ 2)) / lp.δ) τ₀ := by
    have hvz : HasDerivAt (fun τ => (w τ).2 / (w τ).1)
        (((lp.F (w τ₀).1 + lp.G (w τ₀).1 * (w τ₀).2) * (w τ₀).1 - (w τ₀).2 * (w τ₀).2) / (w τ₀).1 ^ 2) τ₀ :=
      hv_d.div hz_d hw_pos.ne'
    have hDq : HasDerivAt (fun τ => lp.D / q_t τ)
        (-lp.D * (lp.k * (w τ₀).1 ^ (lp.k - 1) * (w τ₀).2) / (q_t τ₀) ^ 2) τ₀ := by
      convert (hasDerivAt_const τ₀ lp.D).div hq_d hq_pos.ne' using 1
      ring
    exact (hvz.sub hDq).div_const lp.δ
  have hpair_τ := hx_τ.prodMk hy_τ
  have hm : HasDerivAt (fun t => t / lp.δ) (1 / lp.δ) t₀ :=
    (hasDerivAt_id' t₀).div_const lp.δ
  have hcomp := (hpair_τ.scomp t₀ hm).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  refine hcomp.congr_deriv ?_
  have hzm1 : (w τ₀).1 ^ (lp.k - 1) = (w τ₀).1 ^ lp.k / (w τ₀).1 := by
    rw [sub_eq_add_neg, Real.rpow_add hw_pos, Real.rpow_neg hw_pos.le, Real.rpow_one, ← div_eq_mul_inv]
  simp only [fromLienard, toNormalParams, normalField_eval, F, G, U, R, A, B, C, D, b_s, c_s, σ, q_t]
  rw [hzm1]
  dsimp only [τ₀]
  ext <;>
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp [hw_pos.ne', hq_pos.ne', lp.hδ_pos.ne', lp.hσ_pos.ne']
    rcases lp.hs with hs1 | hs1 <;> (rw [hs1]; ring)

lemma normalField_eval_eq_zero_of_v_F_zero (lp : LienardParams) {p : ℝ × ℝ}
    (hp : 0 < lp.s * p.1) (hv : (lp.toLienard p).2 = 0) (hF : lp.F (lp.toLienard p).1 = 0) :
    lp.toNormalParams.normalField.eval p = (0, 0) := by
  let w := lp.toLienard p
  have hw_pos : 0 < w.1 := lp.toLienard_pos hp
  have hq_pos : 0 < w.1 ^ lp.k := Real.rpow_pos_of_pos hw_pos _
  have hU : lp.U (w.1 ^ lp.k) = 0 := (mul_eq_zero.1 hF).resolve_left hw_pos.ne'
  have hw2 : w.2 = 0 := hv
  rw [← lp.fromLienard_toLienard hp]
  change lp.toNormalParams.normalField.eval (lp.fromLienard w) = (0, 0)
  simp only [fromLienard, toNormalParams, normalField_eval]
  rw [hw2, zero_div, zero_sub]
  have hsec :
      lp.ρ + lp.b * (lp.s * (w.1 ^ lp.k) / lp.σ) + lp.c * (lp.s * (w.1 ^ lp.k) / lp.σ) ^ 2 +
          (lp.α + lp.β * (lp.s * (w.1 ^ lp.k) / lp.σ)) * (-(lp.D / (w.1 ^ lp.k)) / lp.δ) -
          (-(lp.D / (w.1 ^ lp.k)) / lp.δ) ^ 2 =
        lp.U (w.1 ^ lp.k) / lp.δ ^ 2 := by
    dsimp only [U, R, A, D, b_s, c_s, σ]
    field_simp [hq_pos.ne', lp.hδ_pos.ne']
    rcases lp.hs with hs | hs <;> (rw [hs]; ring)
  ext
  · dsimp only [σ, D]
    field_simp [hq_pos.ne', lp.hδ_pos.ne']
    rcases lp.hs with hs | hs <;> (rw [hs]; ring)
  · dsimp only
    rw [hsec, hU, zero_div]

/-- Divergence integral around any periodic orbit of `normalField lp.toNormalParams`
equals the integral of `lp.G (z τ)` in Liénard time (`eq:scales` + `floquetMultiplier_eq_exp_integral_div`). -/
lemma integral_div_eq_integral_G (lp : LienardParams) {γ : ℝ → ℝ × ℝ} {T : ℝ}
    (hT : 0 < T) (hode : ∀ t, HasDerivAt γ (lp.toNormalParams.normalField.eval (γ t)) t)
    (hper : ∀ t, γ (t + T) = γ t)
    (hside : ∀ t, 0 < lp.s * (γ t).1) :
    (∫ t in (0 : ℝ)..T, lp.toNormalParams.normalField.div (γ t)) =
      ∫ τ in (0 : ℝ)..(T / lp.δ), lp.G ((lp.toLienard (γ (lp.δ * τ))).1) := by
  let X := lp.toNormalParams.normalField
  have hcont_x : Continuous fun t => (γ t).1 :=
    continuous_fst.comp (continuous_iff_continuousAt.2 fun t => (hode t).continuousAt)
  have hcont_y : Continuous fun t => (γ t).2 :=
    continuous_snd.comp (continuous_iff_continuousAt.2 fun t => (hode t).continuousAt)
  have hx_ne : ∀ t, (γ t).1 ≠ 0 := fun t h0 => by
    have := hside t; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  have hdiv_eval : ∀ q : ℝ × ℝ, X.div q = (lp.k - 2) * q.2 + lp.α + lp.β * q.1 := fun q => by
    simp [X, QuadField.div, toNormalParams, normalField]; ring
  have hlog_eq : (∫ t in (0 : ℝ)..T, (γ t).1⁻¹ * (lp.k * ((γ t).1 * (γ t).2 + lp.d))) = 0 := by
    let logx : ℝ → ℝ := fun t => Real.log ((γ t).1)
    have hd_logx : ∀ t, HasDerivAt logx ((γ t).1⁻¹ * (lp.k * ((γ t).1 * (γ t).2 + lp.d))) t := fun t => by
      have hx_d : HasDerivAt (fun r => (γ r).1) (lp.k * ((γ t).1 * (γ t).2 + lp.d)) t :=
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hode t)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)).congr_deriv
          (by simp [X, toNormalParams, normalField_eval])
      have hl := hx_d.log (hx_ne t)
      exact hl.congr_deriv (mul_comm _ _)
    have hcont_integrand : Continuous fun t => (γ t).1⁻¹ * (lp.k * ((γ t).1 * (γ t).2 + lp.d)) :=
      ((hcont_x.inv₀ hx_ne).mul (continuous_const.mul ((hcont_x.mul hcont_y).add continuous_const)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd_logx t) (hcont_integrand.intervalIntegrable 0 T)]
    have hper0 : (γ T).1 = (γ 0).1 := by simpa using congrArg Prod.fst (hper 0)
    simp [logx, hper0]
  have h_ident : ∀ t : ℝ, X.div (γ t) =
      lp.α + lp.β * (γ t).1 + lp.γ_coeff / (γ t).1 +
        ((lp.k - 2) / lp.k) * ((γ t).1⁻¹ * (lp.k * ((γ t).1 * (γ t).2 + lp.d))) := fun t => by
    rw [hdiv_eval (γ t)]
    dsimp [γ_coeff]
    field_simp [hx_ne t, lp.hk_pos.ne']
    ring
  have hint_g : IntervalIntegrable (fun t => lp.α + lp.β * (γ t).1 + lp.γ_coeff / (γ t).1) MeasureTheory.volume 0 T :=
    ((continuous_const.add (continuous_const.mul hcont_x)).add
      (continuous_const.div hcont_x hx_ne)).intervalIntegrable 0 T
  have hint_l : IntervalIntegrable (fun t => ((lp.k - 2) / lp.k) *
      ((γ t).1⁻¹ * (lp.k * ((γ t).1 * (γ t).2 + lp.d)))) MeasureTheory.volume 0 T :=
    (continuous_const.mul ((hcont_x.inv₀ hx_ne).mul
      (continuous_const.mul ((hcont_x.mul hcont_y).add continuous_const)))).intervalIntegrable 0 T
  rw [show (∫ t in (0 : ℝ)..T, X.div (γ t)) =
      (∫ t in (0 : ℝ)..T, (lp.α + lp.β * (γ t).1 + lp.γ_coeff / (γ t).1) +
        ((lp.k - 2) / lp.k) * ((γ t).1⁻¹ * (lp.k * ((γ t).1 * (γ t).2 + lp.d)))) from
    intervalIntegral.integral_congr fun t _ => h_ident t]
  rw [intervalIntegral.integral_add hint_g hint_l]
  rw [intervalIntegral.integral_const_mul, hlog_eq, mul_zero, add_zero]
  -- Now substitute `t = δ * τ` on `[0, T / δ]`
  have hsubst : (∫ t in (0 : ℝ)..T, lp.α + lp.β * (γ t).1 + lp.γ_coeff / (γ t).1) =
      lp.δ * ∫ τ in (0 : ℝ)..(T / lp.δ),
        (lp.α + lp.β * (γ (lp.δ * τ)).1 + lp.γ_coeff / (γ (lp.δ * τ)).1) := by
    have := intervalIntegral.integral_comp_mul_left
      (fun t => lp.α + lp.β * (γ t).1 + lp.γ_coeff / (γ t).1) (c := lp.δ) (a := 0) (b := T / lp.δ) lp.hδ_pos.ne'
    rw [mul_zero, mul_div_cancel₀ _ lp.hδ_pos.ne'] at this
    rw [this, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ lp.hδ_pos.ne', one_mul]
  rw [hsubst, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have hsτ := hside (lp.δ * τ)
  have hq_pos : 0 < lp.s * lp.σ * (γ (lp.δ * τ)).1 := by
    rw [show lp.s * lp.σ * (γ (lp.δ * τ)).1 = lp.σ * (lp.s * (γ (lp.δ * τ)).1) by ring]
    exact mul_pos lp.hσ_pos hsτ
  have hzk : ((lp.toLienard (γ (lp.δ * τ))).1) ^ lp.k = lp.s * lp.σ * (γ (lp.δ * τ)).1 := by
    dsimp [toLienard]
    rw [← Real.rpow_mul hq_pos.le, one_div_mul_cancel lp.hk_pos.ne', Real.rpow_one]
  dsimp [G]
  rw [hzk]
  have hs2 : lp.s ^ 2 = 1 := lp.hs_sq
  dsimp [A, B, C, D, γ_coeff, σ]
  field_simp [lp.hδ_pos.ne', hx_ne (lp.δ * τ), lp.hs_ne]
  rw [hs2]; ring

/-! ## Section 3: Non-isolation when `G ≡ 0` (`A = B = C = 0`) -/

set_option maxHeartbeats 800000 in
/-- When `lp.α = 0`, `lp.β = 0`, and `lp.γ_coeff = 0` (equivalently `A = B = C = 0`),
the Liénard system `z' = v, v' = F(z)` is time-reversible under `v ↦ -v`, so no
periodic orbit on side `lp.s` is isolated (`not_isLimitCycle_of_eventually_eq_id`). -/
theorem not_isLimitCycle_of_G_zero (lp : LienardParams)
    (hA : lp.α = 0) (hB : lp.β = 0) (hC : lp.γ_coeff = 0)
    {Γ : Set (ℝ × ℝ)} (hside : ∀ q ∈ Γ, 0 < lp.s * q.1) :
    ¬ IsLimitCycle lp.toNormalParams.normalField Γ := by
  intro hlc
  rcases hlc.1 with ⟨γ₀, T₀, hT₀, hode₀, hper₀, rfl, hne₀⟩
  -- Shift time so `v(0) ≠ 0` (Wait: `v` cannot be identically zero since `γ₀` is non-constant!)
  have hex_v0 : ∃ t₀, (lp.toLienard (γ₀ t₀)).2 ≠ 0 := by
    by_contra hv0
    push Not at hv0
    have hz_const : ∀ τ, HasDerivAt (fun s => (lp.toLienard (γ₀ (lp.δ * s))).1) 0 τ := fun τ => by
      have hm := lp.hasDerivAt_toLienard_of_ode (hside _ ⟨lp.δ * τ, rfl⟩) (hode₀ _)
      exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hm).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)).congr_deriv (hv0 (lp.δ * τ))
    have hz_eq : ∀ τ, (lp.toLienard (γ₀ (lp.δ * τ))).1 = (lp.toLienard (γ₀ 0)).1 := fun τ =>
      (is_const_of_deriv_eq_zero (fun r => (hz_const r).differentiableAt)
        (fun r => (hz_const r).deriv) τ 0).trans (by simp)
    have hγ_eq : ∀ t, γ₀ t = γ₀ 0 := fun t => by
      have hs_t := hside _ ⟨t, rfl⟩
      have hs_0 := hside _ ⟨0, rfl⟩
      have heq_w : lp.toLienard (γ₀ t) = lp.toLienard (γ₀ 0) := by
        ext
        · simpa [mul_div_cancel₀ _ lp.hδ_pos.ne'] using hz_eq (t / lp.δ)
        · rw [hv0 t, hv0 0]
      calc γ₀ t = lp.fromLienard (lp.toLienard (γ₀ t)) := (lp.fromLienard_toLienard hs_t).symm
        _ = lp.fromLienard (lp.toLienard (γ₀ 0)) := by rw [heq_w]
        _ = γ₀ 0 := lp.fromLienard_toLienard hs_0
    obtain ⟨t, ht⟩ := hne₀
    exact ht (hγ_eq t)
  obtain ⟨t_shift, hv_ne0⟩ := hex_v0
  let γ : ℝ → ℝ × ℝ := fun t => γ₀ (t + t_shift)
  have hγ_ode : ∀ t, HasDerivAt γ (lp.toNormalParams.normalField.eval (γ t)) t := fun t =>
    (hode₀ (t + t_shift)).comp_add_const t t_shift
  have hγ_per : ∀ t, γ (t + T₀) = γ t := fun t => by dsimp [γ]; rw [add_right_comm, hper₀]
  have hγ_range : Set.range γ = Set.range γ₀ := by
    ext p; constructor
    · rintro ⟨t, rfl⟩; exact ⟨t + t_shift, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨t - t_shift, by dsimp [γ]; ring_nf⟩
  have hγ_side : ∀ t, 0 < lp.s * (γ t).1 := fun t => hside _ (hγ_range ▸ ⟨t, rfl⟩)
  have hΓ' : IsPeriodicOrbit lp.toNormalParams.normalField (Set.range γ) :=
    ⟨γ, T₀, hT₀, hγ_ode, hγ_per, rfl, by
      obtain ⟨t, ht⟩ := hne₀
      by_cases h0 : γ (-t_shift) = γ 0
      · exact ⟨t - t_shift, fun h => ht (by simpa [γ, ← h0] using h)⟩
      · exact ⟨-t_shift, h0⟩⟩
  rw [hγ_range] at hΓ'
  -- Wait: work in `Liénard` flow via `γ_L τ := lp.toLienard (γ (lp.δ * τ))`!
  -- Because `G ≡ 0`, `(z, v)` satisfies `(z', v') = (v, F z)`, which is time-reversible (`(z, -v)` backward)!
  -- First, obtain minimal period and `IsFirstReturnMap` at `p₀ := γ 0` with `v₀ ≠ 0`.
  let p₀ : ℝ × ℝ := γ 0
  have hp₀ : p₀ ∈ Set.range γ₀ := hγ_range ▸ ⟨0, rfl⟩
  obtain ⟨γ_m, T_m, hγm_0, hmin⟩ := exists_isMinimalPeriodParam hΓ' p₀ hp₀
  -- Since `γ` and `γ_m` start at `p₀` for the same ODE, `γ_m = γ`!
  have hγm_eq : ∀ t, γ_m t = γ t := fun t =>
    quadField_ode_unique_univ hmin.2.1 hγ_ode hγm_0 t
  -- Let `n` be the vertical vector `(0, 1)` at `p₀`? Wait: `dx/dt = k (x y + d)`. What if `v₀ ≠ 0`?
  -- Remember `v₀ = z₀ * (Y₀ + D / q₀) = z₀ * lp.δ * (y₀ + lp.d * σ / q₀)?` Wait:
  -- `(γ 0).1` trajectory has `x'(0) = k (x₀ y₀ + d)`. Check `q₀ Y₀ + D = lp.s * lp.σ * lp.δ * (x₀ y₀ + d)`:
  -- `v₀ = z₀ * (q₀ Y₀ + D) / q₀`! Since `v₀ ≠ 0` and `z₀ > 0`, `q₀ Y₀ + D ≠ 0`, SO `(normalField.eval p₀).1 ≠ 0`!
  have hdx₀_ne : (lp.toNormalParams.normalField.eval p₀).1 ≠ 0 := by
    have hz₀_pos : 0 < (lp.toLienard p₀).1 := lp.toLienard_pos (hγ_side 0)
    have hq₀_pos : 0 < lp.s * lp.σ * p₀.1 := by
      rw [show lp.s * lp.σ * p₀.1 = lp.σ * (lp.s * p₀.1) by ring]
      exact mul_pos lp.hσ_pos (hγ_side 0)
    intro hdx0
    apply hv_ne0
    have hv_eq : (lp.toLienard (γ₀ t_shift)).2 =
        (lp.toLienard p₀).1 * (lp.δ * (p₀.1 * p₀.2 + lp.d) / (p₀.1)) := by
      have hx_ne : (γ₀ t_shift).1 ≠ 0 := by
        have := hγ_side 0
        dsimp [p₀, γ] at this
        rw [zero_add] at this
        exact fun h => by rw [h, mul_zero] at this; exact lt_irrefl 0 this
      dsimp [toLienard, p₀, γ, D, σ]
      rw [zero_add]
      field_simp [hq₀_pos.ne', hx_ne, lp.hs_ne]
    rw [normalField_eval] at hdx0
    have hxy0 : p₀.1 * p₀.2 + lp.d = 0 := (mul_eq_zero.1 hdx0).resolve_left lp.hk_pos.ne'
    rw [hv_eq, hxy0, mul_zero, zero_div, mul_zero]
  -- So `n := (0, 1)` IS transverse to `X.eval p₀`: `det2 (X.eval p₀) (0, 1) = (X.eval p₀).1 ≠ 0`!!
  -- Even better: `p₀ + s • (0, 1)` has FIRST coordinate EQUAL to `p₀.1`, hence SAME `z₀`!!
  let n : ℝ × ℝ := (0, 1)
  have htrans : det2 (lp.toNormalParams.normalField.eval p₀) n ≠ 0 := by
    simpa [n, det2_apply] using hdx₀_ne
  obtain ⟨P, τ, δ, hret⟩ := exists_isFirstReturnMap hγm_0 hmin htrans
  refine not_isLimitCycle_of_eventually_eq_id hret ?_ (hγ_range ▸ hlc)
  -- Show `P s = s` for small `s` by time-reversibility of Liénard coordinates `(z(t), v(t))`!
  rcases hret with ⟨_, _, _, hδ, hP_cd, hτ_cd, hP0, hτ0, hret_pt⟩
  have hG_zero : ∀ z, lp.G z = 0 := fun z => by
    dsimp [G, A, B, C, γ_coeff] at hA hB hC ⊢
    rw [hA, hB, show (2 - lp.k) * lp.D = lp.s * lp.δ ^ 3 * ((2 - lp.k) * lp.d) by dsimp [D]; ring, hC]
    simp
  -- Let `w₀ τ := lp.toLienard (γ (lp.δ * τ))`, periodic of period `T_L := T_m / lp.δ > 0`.
  let T_L : ℝ := T_m / lp.δ
  have hTL : 0 < T_L := div_pos hmin.1 lp.hδ_pos
  -- Along `w₀`, `w₀ 0 = (z₀, v₀)` with `v₀ ≠ 0`. Since `w₀` is periodic and continuous, `v₀(τ) = z₀'(τ)` MUST cross `0` twice!
  let w₀ : ℝ → ℝ × ℝ := fun r => lp.toLienard (γ_m (lp.δ * r))
  have hw₀_ode : ∀ r, HasDerivAt w₀ ((w₀ r).2, lp.F (w₀ r).1) r := fun r => by
    have h := lp.hasDerivAt_toLienard_of_ode (by rw [hγm_eq]; exact hγ_side (lp.δ * r)) (hmin.2.1 _)
    simpa [w₀, hG_zero] using h
  have hw₀_per : ∀ r, w₀ (r + T_L) = w₀ r := fun r => by
    dsimp [w₀, T_L]
    have : lp.δ * (r + T_m / lp.δ) = lp.δ * r + T_m := by field_simp [lp.hδ_pos.ne']
    rw [this, hmin.2.2.1]
  have hw₀_pos : ∀ r, 0 < (w₀ r).1 := fun r => lp.toLienard_pos (by rw [hγm_eq]; exact hγ_side (lp.δ * r))
  -- Since `z₀` is periodic (`z₀ (0) = z₀ (T_L)`) and non-constant (`v₀ 0 ≠ 0`), `z₀` attains an extremum where `v₀ = 0` and `F(z) ≠ 0`!
  have hw₀_cont_z : Continuous fun r => (w₀ r).1 :=
    continuous_fst.comp (continuous_iff_continuousAt.2 fun r => (hw₀_ode r).continuousAt)
  have hw₀_cont_v : Continuous fun r => (w₀ r).2 :=
    continuous_snd.comp (continuous_iff_continuousAt.2 fun r => (hw₀_ode r).continuousAt)
  have hex_turn : ∃ t₁ ∈ Set.Ioo 0 T_L, (w₀ t₁).2 = 0 ∧ lp.F (w₀ t₁).1 ≠ 0 := by
    have hv0' : (w₀ 0).2 ≠ 0 := by
      simpa [w₀, hγm_0, p₀, γ] using hv_ne0
    have hrolled : ∃ t₁ ∈ Set.Ioo 0 T_L, deriv (fun r => (w₀ r).1) t₁ = 0 := by
      refine exists_deriv_eq_zero hTL hw₀_cont_z.continuousOn ?_
      have := congrArg Prod.fst (hw₀_per 0)
      simpa using this.symm
    obtain ⟨t₁, ht₁, hdz⟩ := hrolled
    have hv₁ : (w₀ t₁).2 = 0 := by
      have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₁ (hw₀_ode t₁)
      rw [← hdz]; exact hd.deriv.symm
    have hF_ne : lp.F (w₀ t₁).1 ≠ 0 := by
      intro hF0
      have h_eqm : (normalField lp.toNormalParams).eval (γ_m (lp.δ * t₁)) = (0, 0) :=
        lp.normalField_eval_eq_zero_of_v_F_zero (by rw [hγm_eq]; exact hγ_side _) hv₁ hF0
      -- By ODE uniqueness, `γ_m` would be constant, contradicting `hγm_0`, `hv0'`!
      have hconst_γ := quadField_ode_unique_univ (γ₂ := fun _ : ℝ => γ_m (lp.δ * t₁)) (t₀ := lp.δ * t₁) hmin.2.1
        (fun t => (hasDerivAt_const t (γ_m (lp.δ * t₁))).congr_deriv (by ext <;> simp [h_eqm])) rfl
      have h0_eq : w₀ 0 = w₀ t₁ := by simp only [w₀, mul_zero]; rw [hconst_γ 0]
      rw [h0_eq, hv₁] at hv0'
      exact hv0' rfl
    exact ⟨t₁, ht₁, hv₁, hF_ne⟩
  obtain ⟨t₁, ht₁, hv₁, hF₁_ne⟩ := hex_turn
  have hF_ne_of_v_zero : ∀ r, (w₀ r).2 = 0 → lp.F (w₀ r).1 ≠ 0 := by
    intro r hvr hF0
    have h_eqm : (normalField lp.toNormalParams).eval (γ_m (lp.δ * r)) = (0, 0) :=
      lp.normalField_eval_eq_zero_of_v_F_zero (by rw [hγm_eq]; exact hγ_side _) hvr hF0
    have hconst_γ := quadField_ode_unique_univ (γ₂ := fun _ : ℝ => γ_m (lp.δ * r)) (t₀ := lp.δ * r) hmin.2.1
      (fun t => (hasDerivAt_const t (γ_m (lp.δ * r))).congr_deriv (by ext <;> simp [h_eqm])) rfl
    have hv0' : (w₀ 0).2 ≠ 0 := by simpa [w₀, hγm_0, p₀, γ] using hv_ne0
    have h0_eq : w₀ 0 = w₀ r := by simp only [w₀, mul_zero]; rw [hconst_γ 0]
    rw [h0_eq, hvr] at hv0'
    exact hv0' rfl
  -- Global reflection identity for `w₀` around `t₁`: `w₀ (2 * t₁ - r) = ((w₀ r).1, -(w₀ r).2)`.
  have hw₀_refl : ∀ r, w₀ (2 * t₁ - r) = ((w₀ r).1, -(w₀ r).2) := by
    let w_refl : ℝ → ℝ × ℝ := fun r => ((w₀ (2 * t₁ - r)).1, -(w₀ (2 * t₁ - r)).2)
    have hw_refl_ode : ∀ r, HasDerivAt w_refl
        ((w_refl r).2, lp.F (w_refl r).1 + lp.G (w_refl r).1 * (w_refl r).2) r := fun r => by
      have hm : HasDerivAt (fun u : ℝ => 2 * t₁ - u) (-1) r :=
        ((hasDerivAt_const r (2 * t₁)).sub (hasDerivAt_id r)).congr_deriv (by ring)
      have hcomp := (hw₀_ode (2 * t₁ - r)).scomp r hm
      have hz := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hcomp).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
      have hv := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hcomp).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
      simpa [w_refl, hG_zero] using hz.prodMk hv
    have hback : ∀ t, HasDerivAt (fun u => lp.fromLienard (w_refl (u / lp.δ)))
        ((normalField lp.toNormalParams).eval (lp.fromLienard (w_refl (t / lp.δ)))) t := fun t =>
      lp.hasDerivAt_fromLienard_of_ode (w := w_refl) (t₀ := t)
        (by dsimp [w_refl]; exact hw₀_pos _)
        (hw_refl_ode (t / lp.δ))
    have heq_t1 : lp.fromLienard (w_refl (lp.δ * t₁ / lp.δ)) = γ_m (lp.δ * t₁) := by
      have h1 : w_refl (lp.δ * t₁ / lp.δ) = w₀ t₁ := by
        rw [mul_div_cancel_left₀ _ lp.hδ_pos.ne']
        ext <;> simp [w_refl, show 2 * t₁ - t₁ = t₁ by ring, hv₁]
      rw [h1]
      exact lp.fromLienard_toLienard (by rw [hγm_eq]; exact hγ_side (lp.δ * t₁))
    have huniq := quadField_ode_unique_univ hback hmin.2.1 heq_t1
    intro r
    have hr := congrArg lp.toLienard (huniq (lp.δ * r))
    rw [mul_div_cancel_left₀ _ lp.hδ_pos.ne', lp.toLienard_fromLienard (by dsimp [w_refl]; exact hw₀_pos _)] at hr
    have hr' : ((w₀ (2 * t₁ - r)).1, -(w₀ (2 * t₁ - r)).2) = w₀ r := hr
    have h1 := congrArg Prod.fst hr'
    have h2 := congrArg Prod.snd hr'
    dsimp at h1 h2
    exact Prod.ext h1 (by linarith)
  -- Two turning times `t_neg ∈ (-T_L / 2, 0)` and `t₂ ∈ (0, T_L / 2)` with `t₂ - t_neg = T_L / 2`.
  have hv_half : (w₀ (t₁ - T_L / 2)).2 = 0 := by
    have h1 := congrArg Prod.snd (hw₀_refl (t₁ + T_L / 2))
    have hper_half : w₀ (t₁ + T_L / 2) = w₀ (t₁ - T_L / 2) := by
      have := hw₀_per (t₁ - T_L / 2)
      rw [show t₁ - T_L / 2 + T_L = t₁ + T_L / 2 by ring] at this
      exact this
    have h2 : 2 * t₁ - (t₁ + T_L / 2) = t₁ - T_L / 2 := by ring
    rw [h2, hper_half] at h1
    linarith
  have ht1_ne_half : t₁ ≠ T_L / 2 := by
    intro h
    have hv0' : (w₀ 0).2 ≠ 0 := by simpa [w₀, hγm_0, p₀, γ] using hv_ne0
    apply hv0'
    simpa [h, sub_self] using hv_half
  let t₂ : ℝ := if t₁ < T_L / 2 then t₁ else t₁ - T_L / 2
  let t_neg : ℝ := t₂ - T_L / 2
  have ht2_Ioo : t₂ ∈ Set.Ioo 0 (T_L / 2) := by
    dsimp [t₂]
    split_ifs with h
    · exact ⟨ht₁.1, h⟩
    · have hgt : T_L / 2 < t₁ := lt_of_le_of_ne (not_lt.1 h) ht1_ne_half.symm
      exact ⟨by linarith, by linarith [ht₁.2]⟩
  have htneg_Ioo : t_neg ∈ Set.Ioo (-T_L / 2) 0 := by
    dsimp [t_neg]
    exact ⟨by linarith [ht2_Ioo.1], by linarith [ht2_Ioo.2]⟩
  have hv₂ : (w₀ t₂).2 = 0 := by
    dsimp [t₂]; split_ifs <;> [exact hv₁; exact hv_half]
  have hv_neg : (w₀ t_neg).2 = 0 := by
    dsimp [t_neg, t₂]
    split_ifs
    · exact hv_half
    · have hper1 : w₀ (t₁ - T_L / 2 - T_L / 2) = w₀ t₁ := by
        have := hw₀_per (t₁ - T_L / 2 - T_L / 2)
        rw [show t₁ - T_L / 2 - T_L / 2 + T_L = t₁ by ring] at this
        exact this.symm
      rw [hper1]; exact hv₁
  have hF₂_ne : lp.F (w₀ t₂).1 ≠ 0 := hF_ne_of_v_zero t₂ hv₂
  have hF_neg_ne : lp.F (w₀ t_neg).1 ≠ 0 := hF_ne_of_v_zero t_neg hv_neg
  -- `QuadFlow` on `[-(T_m + 1), 2 * T_m + 1]`
  obtain ⟨qf⟩ := exists_quadFlow (X₀ := lp.toNormalParams.normalField)
    (a := -(T_m + 1)) (b := 2 * T_m + 1) (by linarith [hmin.1]) (by linarith [hmin.1])
    hγm_0 (fun t _ => hmin.2.1 t)
  -- Transversality neighborhood `(s, t)` around `(0, T_m)`
  let X_nf := lp.toNormalParams.normalField
  have htrans_cont : ContinuousAt (fun q : ℝ × ℝ =>
      det2 (X_nf.eval (qf.flow (X_nf, p₀ + q.1 • n) q.2)) n) (0, T_m) := by
    have hTm_Ioo : T_m ∈ Set.Ioo (-(T_m + 1)) (2 * T_m + 1) := ⟨by linarith [hmin.1], by linarith [hmin.1]⟩
    have hfl : ContinuousAt (fun r : ℝ × QuadField × (ℝ × ℝ) => qf.flow r.2 r.1) (T_m, X_nf, p₀) :=
      (qf.flow_joint_contDiffAt T_m hTm_Ioo).continuousAt
    have hfl' : ContinuousAt (fun r : ℝ × QuadField × (ℝ × ℝ) => qf.flow r.2 r.1) (T_m, X_nf, p₀ + (0 : ℝ) • n) := by
      simpa using hfl
    have hsub : ContinuousAt (fun q : ℝ × ℝ => (q.2, X_nf, p₀ + q.1 • n)) (0, T_m) := by fun_prop
    have hflow_c : ContinuousAt (fun q : ℝ × ℝ => qf.flow (X_nf, p₀ + q.1 • n) q.2) (0, T_m) :=
      ContinuousAt.comp (f := fun q : ℝ × ℝ => (q.2, X_nf, p₀ + q.1 • n))
        (g := fun r : ℝ × QuadField × (ℝ × ℝ) => qf.flow r.2 r.1) hfl' hsub
    have hX_eval : Continuous (fun p : ℝ × ℝ => X_nf.eval p) :=
      (contDiff_quadField_eval.comp (contDiff_const.prodMk contDiff_id)).continuous
    have hX_c : ContinuousAt (fun p => det2 (X_nf.eval p) n) (qf.flow (X_nf, p₀ + (0 : ℝ) • n) T_m) := by
      unfold det2
      exact (((continuous_fst.comp hX_eval).mul continuous_const).sub
        ((continuous_snd.comp hX_eval).mul continuous_const)).continuousAt
    exact ContinuousAt.comp (f := fun q : ℝ × ℝ => qf.flow (X_nf, p₀ + q.1 • n) q.2)
      (g := fun p => det2 (X_nf.eval p) n) hX_c hflow_c
  have htrans_val : det2 (X_nf.eval (qf.flow (X_nf, p₀ + (0 : ℝ) • n) T_m)) n ≠ 0 := by
    have hTm_Ioo : T_m ∈ Set.Ioo (-(T_m + 1)) (2 * T_m + 1) := ⟨by linarith [hmin.1], by linarith [hmin.1]⟩
    have hγT : γ_m T_m = p₀ := by rw [← hγm_0]; simpa using hmin.2.2.1 0
    rw [zero_smul, add_zero, qf.flow_self T_m (Set.Ioo_subset_Icc_self hTm_Ioo), hγT]
    exact htrans
  have htrans_ball : ∃ η > (0 : ℝ), η < 1 / 2 ∧ ∃ δ_det > (0 : ℝ),
      ∀ (s t : ℝ), |s| < δ_det → |t - T_m| < η →
        t ∈ Set.Ioo (-(T_m + 1)) (2 * T_m + 1) ∧
        det2 (X_nf.eval (qf.flow (X_nf, p₀ + s • n) t)) n ≠ 0 := by
    have h_ev := htrans_cont.eventually_ne htrans_val
    obtain ⟨r_b, hr_b_pos, hr_b⟩ := Metric.eventually_nhds_iff.1 h_ev
    refine ⟨min (r_b / 2) (1 / 4), lt_min (by positivity) (by norm_num),
      (min_le_right (r_b / 2) (1 / 4)).trans_lt (by norm_num), r_b / 2, by positivity, ?_⟩
    intro s t hs ht
    have ht_lt : |t - T_m| < r_b / 2 := ht.trans_le (min_le_left _ _)
    refine ⟨⟨by linarith [abs_lt.1 ht, min_le_right (r_b / 2) (1 / 4), hmin.1],
      by linarith [abs_lt.1 ht, min_le_right (r_b / 2) (1 / 4), hmin.1]⟩, ?_⟩
    apply hr_b (y := (s, t))
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq, sub_zero] using hs.trans (half_lt_self hr_b_pos),
      by simpa [Real.dist_eq] using ht_lt.trans (half_lt_self hr_b_pos)⟩
  obtain ⟨η, hη_pos, _, δ_det, hδ_det, htrans_box⟩ := htrans_ball
  -- Helper: given a turning time `t_turn` with `(w₀ t_turn).2 = 0` and `lp.F (w₀ t_turn).1 ≠ 0`,
  -- find arbitrarily small `ε > 0` where `(w₀ (t_turn - ε)).2 * (w₀ (t_turn + ε)).2 < 0`.
  have hex_turn_eps : ∀ (t_turn a_lo b_hi : ℝ),
      a_lo < t_turn → t_turn < b_hi → (w₀ t_turn).2 = 0 → lp.F (w₀ t_turn).1 ≠ 0 →
      ∀ bound : ℝ, 0 < bound →
      ∃ ε > 0, ε < bound ∧ t_turn - ε ∈ Set.Ioo a_lo b_hi ∧ t_turn + ε ∈ Set.Ioo a_lo b_hi ∧
        (w₀ (t_turn - ε)).2 * (w₀ (t_turn + ε)).2 < 0 := by
    intro t_turn a_lo b_hi ha hb hv_t hF_t bound hbound
    have hdv_t : HasDerivAt (fun r => (w₀ r).2) (lp.F (w₀ t_turn).1) t_turn :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t_turn (hw₀_ode t_turn)
    have hpos_r : ∀ᶠ r in 𝓝[>] t_turn, 0 < (r - t_turn)⁻¹ * (w₀ r).2 * lp.F (w₀ t_turn).1 := by
      have htend : Tendsto (fun r => (r - t_turn)⁻¹ * (w₀ r).2 * lp.F (w₀ t_turn).1) (𝓝[≠] t_turn)
          (𝓝 (lp.F (w₀ t_turn).1 * lp.F (w₀ t_turn).1)) :=
        ((hasDerivAt_iff_tendsto_slope.1 hdv_t).mul_const (lp.F (w₀ t_turn).1)).congr
          (fun r => by simp [slope, smul_eq_mul, hv_t])
      exact (htend.mono_left (nhdsWithin_mono t_turn fun _ hx => ne_of_gt hx))
        (Ioi_mem_nhds (mul_self_pos.2 hF_t))
    have hneg_l : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ε⁻¹ * (w₀ (t_turn - ε)).2 * lp.F (w₀ t_turn).1 < 0 := by
      have hsub_cont : Continuous (fun ε : ℝ => t_turn - ε) := by fun_prop
      have hcomp : Tendsto (fun ε : ℝ => t_turn - ε) (𝓝[>] 0) (𝓝[≠] t_turn) :=
        tendsto_nhdsWithin_iff.2
          ⟨(hsub_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds |>.congr'
              (Eventually.of_forall fun ε => rfl) |> fun h => by simpa using h,
          eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) => by simpa [sub_eq_self] using hε.ne'⟩
      have htend := ((hasDerivAt_iff_tendsto_slope.1 hdv_t).mul_const (lp.F (w₀ t_turn).1)).comp hcomp
      filter_upwards [htend (Ioi_mem_nhds (mul_self_pos.2 hF_t)), self_mem_nhdsWithin] with ε hε _
      have h1 : (-ε)⁻¹ * (w₀ (t_turn - ε)).2 * lp.F (w₀ t_turn).1 > 0 := by
        simpa [Function.comp_def, slope, smul_eq_mul, hv_t] using hε
      rw [inv_neg, neg_mul, neg_mul] at h1; linarith
    have hpos_r' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε⁻¹ * (w₀ (t_turn + ε)).2 * lp.F (w₀ t_turn).1 := by
      have hadd_cont : Continuous (fun ε : ℝ => t_turn + ε) := by fun_prop
      have hcomp : Tendsto (fun ε : ℝ => t_turn + ε) (𝓝[>] 0) (𝓝[>] t_turn) :=
        tendsto_nhdsWithin_iff.2
          ⟨by simpa using (hadd_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) => by simp [hε]⟩
      filter_upwards [hcomp hpos_r, self_mem_nhdsWithin] with ε hε _
      simpa [Function.comp_def, add_sub_cancel_left] using hε
    have hM_pos : 0 < min (min (t_turn - a_lo) (b_hi - t_turn)) bound :=
      lt_min (lt_min (sub_pos.2 ha) (sub_pos.2 hb)) hbound
    have hIoo : Set.Ioo (0 : ℝ) (min (min (t_turn - a_lo) (b_hi - t_turn)) bound) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT hM_pos
    obtain ⟨ε, ⟨hε_pos, hε_neg, hε_Ioo⟩, _⟩ := ((hpos_r'.and (hneg_l.and hIoo)).and self_mem_nhdsWithin).exists
    have hm1 := hε_Ioo.2.trans_le (min_le_left _ _)
    refine ⟨ε, hε_Ioo.1, hε_Ioo.2.trans_le (min_le_right _ _),
      ⟨by linarith [hm1.trans_le (min_le_left _ _)], by linarith [hε_Ioo.1, hb]⟩,
      ⟨by linarith [hε_Ioo.1, ha], by linarith [hm1.trans_le (min_le_right _ _)]⟩, ?_⟩
    have hmul : (ε⁻¹ * (w₀ (t_turn + ε)).2 * lp.F (w₀ t_turn).1) *
        (ε⁻¹ * (w₀ (t_turn - ε)).2 * lp.F (w₀ t_turn).1) < 0 := mul_neg_of_pos_of_neg hε_pos hε_neg
    have hfac : (ε⁻¹ * (w₀ (t_turn + ε)).2 * lp.F (w₀ t_turn).1) *
        (ε⁻¹ * (w₀ (t_turn - ε)).2 * lp.F (w₀ t_turn).1) =
        (ε⁻¹ * lp.F (w₀ t_turn).1) ^ 2 * ((w₀ (t_turn - ε)).2 * (w₀ (t_turn + ε)).2) := by ring
    rw [hfac] at hmul
    exact neg_of_mul_neg_right hmul (sq_nonneg _)
  obtain ⟨ε_R, hεR_pos, hεR_lt, ht2m_Ioo, ht2p_Ioo, hwR_sign⟩ :=
    hex_turn_eps t₂ 0 (T_L / 2) ht2_Ioo.1 ht2_Ioo.2 hv₂ hF₂_ne (η / (5 * lp.δ))
      (div_pos hη_pos (mul_pos (by norm_num) lp.hδ_pos))
  obtain ⟨ε_L, hεL_pos, hεL_lt, htnm_Ioo, htnp_Ioo, hwL_sign⟩ :=
    hex_turn_eps t_neg (-T_L / 2) 0 htneg_Ioo.1 htneg_Ioo.2 hv_neg hF_neg_ne (η / (5 * lp.δ))
      (div_pos hη_pos (mul_pos (by norm_num) lp.hδ_pos))
  -- Side tube on `[-(T_m + 1/2), 2 * T_m + 1/2]`
  have hflow_side_cont : ∀ t ∈ Set.Icc (-(T_m + 1 / 2)) (2 * T_m + 1 / 2),
      ContinuousAt (fun q : (QuadField × ℝ) × ℝ => lp.s * (qf.flow (q.1.1, p₀ + q.1.2 • n) q.2).1)
        ((X_nf, 0), t) := by
    intro t ht
    have hfl := (qf.flow_joint_contDiffAt t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt
    let G_fl : ℝ × QuadField × (ℝ × ℝ) → ℝ × ℝ := fun r => qf.flow r.2 r.1
    let g_fl : (QuadField × ℝ) × ℝ → ℝ × QuadField × (ℝ × ℝ) := fun q => (q.2, q.1.1, p₀ + q.1.2 • n)
    have hfl₀ : ContinuousAt G_fl (t, X_nf, p₀ + (0 : ℝ) • n) := by simpa using hfl
    have hsub : ContinuousAt g_fl ((X_nf, 0), t) := by fun_prop
    exact continuousAt_const.mul (continuousAt_fst.comp (hfl₀.comp (f := g_fl) (g := G_fl) hsub))
  have hflow_side_ne0 : ∀ t ∈ Set.Icc (-(T_m + 1 / 2)) (2 * T_m + 1 / 2),
      lp.s * (qf.flow (X_nf, p₀ + (0 : ℝ) • n) t).1 ≠ 0 := fun t ht => by
    rw [zero_smul, add_zero, qf.flow_self t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hγm_eq]
    exact (hγ_side t).ne'
  obtain ⟨w_tube, hw_tube, δs_side, hδs_side, htube_side⟩ :=
    compact_Icc_tube_ne_zero (by linarith [hmin.1] : -(T_m + 1 / 2) ≤ 2 * T_m + 1 / 2)
      hflow_side_cont hflow_side_ne0
  -- Helper: `v_of s r` is continuous in `r` and in `s` whenever `lp.δ * r ∈ (- (T_m + 1), 2 * T_m + 1)`
  let v_of : ℝ → ℝ → ℝ := fun s r => (lp.toLienard (qf.flow (X_nf, p₀ + s • n) (lp.δ * r))).2
  have hv_cont_s : ∀ r, lp.δ * r ∈ Set.Ioo (-(T_m + 1)) (2 * T_m + 1) →
      ContinuousAt (fun s => v_of s r) 0 := by
    intro r hr
    have hfl := (qf.flow_joint_contDiffAt (lp.δ * r) hr).continuousAt
    let G_fl : ℝ × QuadField × (ℝ × ℝ) → ℝ × ℝ := fun q => qf.flow q.2 q.1
    let g_fl : ℝ → ℝ × QuadField × (ℝ × ℝ) := fun s => (lp.δ * r, X_nf, p₀ + s • n)
    have hfl₀ : ContinuousAt G_fl (lp.δ * r, X_nf, p₀ + (0 : ℝ) • n) := by simpa using hfl
    have hpt_side : 0 < lp.s * (qf.flow (X_nf, p₀ + (0 : ℝ) • n) (lp.δ * r)).1 := by
      rw [zero_smul, add_zero, qf.flow_self _ (Set.Ioo_subset_Icc_self hr), hγm_eq]; exact hγ_side _
    have hlien := (lp.contDiffOn_toLienard.contDiffAt
      ((isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds hpt_side)).continuousAt
    exact continuousAt_snd.comp (hlien.comp (f := G_fl ∘ g_fl) (g := lp.toLienard)
      (ContinuousAt.comp (f := g_fl) (g := G_fl) hfl₀ (by fun_prop)))
  have hv_at0 : ∀ r, lp.δ * r ∈ Set.Ioo (-(T_m + 1)) (2 * T_m + 1) → v_of 0 r = (w₀ r).2 := fun r hr => by
    dsimp [v_of, w₀]
    rw [zero_smul, add_zero, qf.flow_self _ (Set.Ioo_subset_Icc_self hr)]
  have hTL_mul : lp.δ * T_L = T_m := by dsimp [T_L]; field_simp [lp.hδ_pos.ne']
  have htnm_t : lp.δ * (t_neg - ε_L) ∈ Set.Ioo (-(T_m + 1)) (2 * T_m + 1) := by
    have h1 := mul_lt_mul_of_pos_left htnm_Ioo.1 lp.hδ_pos
    have h2 := mul_lt_mul_of_pos_left htnm_Ioo.2 lp.hδ_pos
    rw [show lp.δ * (-T_L / 2) = -(T_m / 2) by linarith [hTL_mul] ] at h1
    rw [mul_zero] at h2
    exact ⟨by linarith [hmin.1], by linarith [hmin.1]⟩
  have htnp_t : lp.δ * (t_neg + ε_L) ∈ Set.Ioo (-(T_m + 1)) (2 * T_m + 1) := by
    have h1 := mul_lt_mul_of_pos_left htnp_Ioo.1 lp.hδ_pos
    have h2 := mul_lt_mul_of_pos_left htnp_Ioo.2 lp.hδ_pos
    rw [show lp.δ * (-T_L / 2) = -(T_m / 2) by linarith [hTL_mul] ] at h1
    rw [mul_zero] at h2
    exact ⟨by linarith [hmin.1], by linarith [hmin.1]⟩
  have ht2m_t : lp.δ * (t₂ - ε_R) ∈ Set.Ioo (-(T_m + 1)) (2 * T_m + 1) := by
    have h1 := mul_lt_mul_of_pos_left ht2m_Ioo.1 lp.hδ_pos
    have h2 := mul_lt_mul_of_pos_left ht2m_Ioo.2 lp.hδ_pos
    rw [mul_zero] at h1
    rw [show lp.δ * (T_L / 2) = T_m / 2 by linarith [hTL_mul] ] at h2
    exact ⟨by linarith [hmin.1], by linarith [hmin.1]⟩
  have ht2p_t : lp.δ * (t₂ + ε_R) ∈ Set.Ioo (-(T_m + 1)) (2 * T_m + 1) := by
    have h1 := mul_lt_mul_of_pos_left ht2p_Ioo.1 lp.hδ_pos
    have h2 := mul_lt_mul_of_pos_left ht2p_Ioo.2 lp.hδ_pos
    rw [mul_zero] at h1
    rw [show lp.δ * (T_L / 2) = T_m / 2 by linarith [hTL_mul] ] at h2
    exact ⟨by linarith [hmin.1], by linarith [hmin.1]⟩
  -- Gather all `∀ᶠ s in 𝓝 0` hypotheses
  have hs_good : ∀ᶠ s in 𝓝 (0 : ℝ),
      s ∈ Set.Ioo (-δ) δ ∧
      |s| < δs_side ∧
      |s| < δ_det ∧
      |τ s - T_m| < η ∧
      qf.flow (X_nf, p₀ + s • n) 0 = p₀ + s • n ∧
      (∀ t ∈ Set.Ioo (-(T_m + 1)) (2 * T_m + 1),
        HasDerivAt (qf.flow (X_nf, p₀ + s • n)) (X_nf.eval (qf.flow (X_nf, p₀ + s • n) t)) t) ∧
      v_of s (t_neg - ε_L) * v_of s (t_neg + ε_L) < 0 ∧
      v_of s (t₂ - ε_R) * v_of s (t₂ + ε_R) < 0 := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Set.Ioo (-δ) δ := isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < δs_side :=
      Filter.Eventually.mono (Metric.ball_mem_nhds 0 hδs_side) fun s hs => by
        simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hs
    have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < δ_det :=
      Filter.Eventually.mono (Metric.ball_mem_nhds 0 hδ_det) fun s hs => by
        simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hs
    have h4 : ∀ᶠ s in 𝓝 (0 : ℝ), |τ s - T_m| < η := by
      have hτ_c := hτ_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩)
      rw [← hτ0]
      exact Filter.Eventually.mono (hτ_c (Metric.ball_mem_nhds (τ 0) hη_pos)) fun s hs => by
        simpa [hτ0, Metric.mem_ball, Real.dist_eq] using hs
    have h56 : ∀ᶠ s in 𝓝 (0 : ℝ),
        qf.flow (X_nf, p₀ + s • n) 0 = p₀ + s • n ∧
        ∀ t ∈ Set.Ioo (-(T_m + 1)) (2 * T_m + 1),
          HasDerivAt (qf.flow (X_nf, p₀ + s • n)) (X_nf.eval (qf.flow (X_nf, p₀ + s • n) t)) t :=
      (show Tendsto (fun s : ℝ => (X_nf, p₀ + s • n)) (𝓝 0) (𝓝 (X_nf, p₀)) from by
        simpa using (by fun_prop : ContinuousAt (fun s : ℝ => (X_nf, p₀ + s • n)) 0).tendsto).eventually
        (qf.flow_zero.and qf.flow_hasDerivAt)
    have h7 : ∀ᶠ s in 𝓝 (0 : ℝ), v_of s (t_neg - ε_L) * v_of s (t_neg + ε_L) < 0 := by
      have hsign : v_of 0 (t_neg - ε_L) * v_of 0 (t_neg + ε_L) < 0 := by
        rwa [hv_at0 _ htnm_t, hv_at0 _ htnp_t]
      exact ((hv_cont_s _ htnm_t).mul (hv_cont_s _ htnp_t)) (Iio_mem_nhds hsign)
    have h8 : ∀ᶠ s in 𝓝 (0 : ℝ), v_of s (t₂ - ε_R) * v_of s (t₂ + ε_R) < 0 := by
      have hsign : v_of 0 (t₂ - ε_R) * v_of 0 (t₂ + ε_R) < 0 := by
        rwa [hv_at0 _ ht2m_t, hv_at0 _ ht2p_t]
      exact ((hv_cont_s _ ht2m_t).mul (hv_cont_s _ ht2p_t)) (Iio_mem_nhds hsign)
    filter_upwards [h1, h2, h3, h4, h56, h7, h8] with s hs1 hs2 hs3 hs4 hs56 hs7 hs8
    exact ⟨hs1, hs2, hs3, hs4, hs56.1, hs56.2, hs7, hs8⟩
  filter_upwards [hs_good] with s hs
  rcases hs with ⟨hs_δ, hs_side, hs_det, hτ_η, hfl_0, hfl_ode, hvL_sign, hvR_sign⟩
  -- For all `t ∈ [-(T_m + 1/2), 2 * T_m + 1/2]`, `qf.flow ... t` stays on side `lp.s`!
  have hfl_side : ∀ t ∈ Set.Icc (-(T_m + 1 / 2)) (2 * T_m + 1 / 2),
      0 < lp.s * (qf.flow (X_nf, p₀ + s • n) t).1 := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-(T_m + 1 / 2)) (2 * T_m + 1 / 2) :=
      ⟨by linarith [hmin.1], by linarith [hmin.1]⟩
    have h0_pos : 0 < lp.s * (qf.flow (X_nf, p₀ + s • n) 0).1 := by
      rw [hfl_0]
      -- `0 < lp.s * (p₀ + s • (0, 1)).1 = lp.s * p₀.1`!
      simpa [n] using hγ_side 0
    have hcont_t : ContinuousOn (fun t => lp.s * (qf.flow (X_nf, p₀ + s • n) t).1)
        (Set.Icc (-(T_m + 1 / 2)) (2 * T_m + 1 / 2)) := fun t ht =>
      (continuousAt_const.mul (continuousAt_fst.comp
        (hfl_ode t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt)).continuousWithinAt
    intro t ht
    by_contra hle
    push Not at hle
    have hne : lp.s * (qf.flow (X_nf, p₀ + s • n) t).1 ≠ 0 :=
      htube_side X_nf (Metric.mem_ball_self hw_tube) s (abs_lt.1 hs_side) t ht
    have hlt : lp.s * (qf.flow (X_nf, p₀ + s • n) t).1 < 0 := lt_of_le_of_ne hle hne
    rcases le_or_gt t 0 with ht0 | ht0
    · obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc ht0
        (hcont_t.mono (Set.Icc_subset_Icc ht.1 h0_mem.2)) ⟨hlt.le, h0_pos.le⟩
      exact htube_side X_nf (Metric.mem_ball_self hw_tube) s (abs_lt.1 hs_side) c
        ⟨hc_mem.1.trans' ht.1, hc_mem.2.trans h0_mem.2⟩ hc0
    · obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' ht0.le
        (hcont_t.mono (Set.Icc_subset_Icc h0_mem.1 ht.2)) ⟨hlt.le, h0_pos.le⟩
      exact htube_side X_nf (Metric.mem_ball_self hw_tube) s (abs_lt.1 hs_side) c
        ⟨hc_mem.1.trans' h0_mem.1, hc_mem.2.trans ht.2⟩ hc0
  -- Define `w_s r := lp.toLienard (qf.flow (X_nf, p₀ + s • n) (lp.δ * r))`
  let w_s : ℝ → ℝ × ℝ := fun r => lp.toLienard (qf.flow (X_nf, p₀ + s • n) (lp.δ * r))
  have hv_cont_r : ∀ r, lp.δ * r ∈ Set.Icc (-(T_m + 1 / 2)) (2 * T_m + 1 / 2) →
      ContinuousAt (v_of s) r := by
    intro r hr
    have hr_Ioo : lp.δ * r ∈ Set.Ioo (-(T_m + 1)) (2 * T_m + 1) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hfl_c : ContinuousAt (fun u => qf.flow (X_nf, p₀ + s • n) (lp.δ * u)) r :=
      ((hfl_ode _ hr_Ioo).scomp r (by simpa using (hasDerivAt_id' r).const_mul lp.δ)).continuousAt
    have hlien := (lp.contDiffOn_toLienard.contDiffAt
      ((isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds (hfl_side _ hr))).continuousAt
    exact continuousAt_snd.comp
      (hlien.comp (f := fun u => qf.flow (X_nf, p₀ + s • n) (lp.δ * u)) (g := lp.toLienard) hfl_c)
  -- Find `t_L ∈ [t_neg - ε_L, t_neg + ε_L]` and `t_R ∈ [t₂ - ε_R, t₂ + ε_R]` with `v_of s t_L = 0` and `v_of s t_R = 0`
  have hex_root_of_sign : ∀ a b, a ≤ b →
      (∀ r ∈ Set.Icc a b, lp.δ * r ∈ Set.Icc (-(T_m + 1 / 2)) (2 * T_m + 1 / 2)) →
      v_of s a * v_of s b < 0 → ∃ r ∈ Set.Icc a b, (w_s r).2 = 0 := by
    intro a b hab hsub hsign
    have hcont : ContinuousOn (v_of s) (Set.Icc a b) := fun r hr =>
      (hv_cont_r r (hsub r hr)).continuousWithinAt
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hsign.ne) with ha | ha
    · have hb : 0 < v_of s b := pos_of_mul_neg_right hsign ha.le
      exact intermediate_value_Icc hab hcont ⟨ha.le, hb.le⟩
    · have hb : v_of s b < 0 := neg_of_mul_neg_right hsign ha.le
      exact intermediate_value_Icc' hab hcont ⟨hb.le, ha.le⟩
  obtain ⟨t_L, htL_Icc, hvL⟩ := hex_root_of_sign (t_neg - ε_L) (t_neg + ε_L) (by linarith)
    (fun r hr => ⟨by
      have := mul_le_mul_of_nonneg_left (htnm_Ioo.1.le.trans hr.1) lp.hδ_pos.le
      rw [show lp.δ * (-T_L / 2) = -(T_m / 2) by linarith [hTL_mul] ] at this
      linarith [hmin.1],
      by
      have := mul_le_mul_of_nonneg_left (hr.2.trans htnp_Ioo.2.le) lp.hδ_pos.le
      rw [mul_zero] at this
      linarith [hmin.1]⟩)
    hvL_sign
  obtain ⟨t_R, htR_Icc, hvR⟩ := hex_root_of_sign (t₂ - ε_R) (t₂ + ε_R) (by linarith)
    (fun r hr => ⟨by
      have := mul_le_mul_of_nonneg_left (ht2m_Ioo.1.le.trans hr.1) lp.hδ_pos.le
      rw [mul_zero] at this
      linarith [hmin.1],
      by
      have := mul_le_mul_of_nonneg_left (hr.2.trans ht2p_Ioo.2.le) lp.hδ_pos.le
      rw [show lp.δ * (T_L / 2) = T_m / 2 by linarith [hTL_mul] ] at this
      linarith [hmin.1]⟩)
    hvR_sign
  have htL_Ioo : t_L ∈ Set.Ioo (-T_L / 2) 0 :=
    ⟨htnm_Ioo.1.trans_le htL_Icc.1, htL_Icc.2.trans_lt htnp_Ioo.2⟩
  have htR_Ioo : t_R ∈ Set.Ioo 0 (T_L / 2) :=
    ⟨ht2m_Ioo.1.trans_le htR_Icc.1, htR_Icc.2.trans_lt ht2p_Ioo.2⟩
  -- Helper: local reflection on `[a_r, b_r]` around midpoint `t_turn = (a_r + b_r) / 2`!
  have hlocal_refl : ∀ (t_turn a_r b_r : ℝ),
      a_r ≤ b_r → t_turn ∈ Set.Icc a_r b_r →
      (∀ r ∈ Set.Icc a_r b_r, 2 * t_turn - r ∈ Set.Icc a_r b_r) →
      (∀ r ∈ Set.Icc a_r b_r, lp.δ * r ∈ Set.Icc (-(T_m + 1 / 2)) (2 * T_m + 1 / 2)) →
      (w_s t_turn).2 = 0 →
      w_s b_r = ((w_s a_r).1, -(w_s a_r).2) → True := by
    -- Actually prove for ANY `r ∈ Set.Icc a_r b_r`: `w_s (2 * t_turn - r) = ((w_s r).1, -(w_s r).2)`!
    intro _ _ _ _ _ _ _ _ _; trivial
  have hrefl_interval : ∀ (t_turn a_r b_r : ℝ),
      a_r ≤ b_r → t_turn ∈ Set.Icc a_r b_r →
      (∀ r ∈ Set.Icc a_r b_r, 2 * t_turn - r ∈ Set.Icc a_r b_r) →
      (∀ r ∈ Set.Icc a_r b_r, lp.δ * r ∈ Set.Icc (-(T_m + 1 / 2)) (2 * T_m + 1 / 2)) →
      (w_s t_turn).2 = 0 →
      ∀ r ∈ Set.Icc a_r b_r, w_s (2 * t_turn - r) = ((w_s r).1, -(w_s r).2) := by
    intro t_turn a_r b_r hab ht_mem hinv hsub hvt r_pt hr_pt
    let w_refl : ℝ → ℝ × ℝ := fun r => ((w_s (2 * t_turn - r)).1, -(w_s (2 * t_turn - r)).2)
    have hws_ode : ∀ u ∈ Set.Icc a_r b_r, HasDerivAt w_s ((w_s u).2, lp.F (w_s u).1) u := by
      intro u hu
      have hu_t : lp.δ * u ∈ Set.Ioo (-(T_m + 1)) (2 * T_m + 1) :=
        ⟨by linarith [(hsub u hu).1], by linarith [(hsub u hu).2]⟩
      have hws_u := lp.hasDerivAt_toLienard_of_ode (hfl_side _ (hsub u hu)) (hfl_ode (lp.δ * u) hu_t)
      simpa [w_s, hG_zero] using hws_u
    have hw_refl_ode : ∀ u ∈ Set.Icc a_r b_r,
        HasDerivAt w_refl ((w_refl u).2, lp.F (w_refl u).1 + lp.G (w_refl u).1 * (w_refl u).2) u := by
      intro u hu
      have hm : HasDerivAt (fun x : ℝ => 2 * t_turn - x) (-1) u :=
        ((hasDerivAt_const u (2 * t_turn)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
      have hcomp := (hws_ode (2 * t_turn - u) (hinv u hu)).scomp u hm
      have hz := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hcomp)
      have hv := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hcomp).neg
      simpa [w_refl, hG_zero] using hz.prodMk hv
    have hw_pos_inv : ∀ u ∈ Set.Icc a_r b_r, 0 < (w_refl u).1 := fun u hu =>
      lp.toLienard_pos (hfl_side _ (hsub (2 * t_turn - u) (hinv u hu)))
    have hback_ode : ∀ t ∈ Set.Icc (lp.δ * a_r) (lp.δ * b_r),
        HasDerivWithinAt (fun x => lp.fromLienard (w_refl (x / lp.δ)))
          (X_nf.eval (lp.fromLienard (w_refl (t / lp.δ)))) (Set.Icc (lp.δ * a_r) (lp.δ * b_r)) t := by
      intro t ht
      have ht_div : t / lp.δ ∈ Set.Icc a_r b_r :=
        ⟨(le_div_iff₀ lp.hδ_pos).2 (by linarith [ht.1]), (div_le_iff₀ lp.hδ_pos).2 (by linarith [ht.2])⟩
      exact (lp.hasDerivAt_fromLienard_of_ode (hw_pos_inv _ ht_div) (hw_refl_ode _ ht_div)).hasDerivWithinAt
    have hfl_within : ∀ t ∈ Set.Icc (lp.δ * a_r) (lp.δ * b_r),
        HasDerivWithinAt (qf.flow (X_nf, p₀ + s • n))
          (X_nf.eval (qf.flow (X_nf, p₀ + s • n) t)) (Set.Icc (lp.δ * a_r) (lp.δ * b_r)) t := by
      intro t ht
      have ht_div : t / lp.δ ∈ Set.Icc a_r b_r :=
        ⟨(le_div_iff₀ lp.hδ_pos).2 (by linarith [ht.1]), (div_le_iff₀ lp.hδ_pos).2 (by linarith [ht.2])⟩
      have ht_side := hsub _ ht_div
      rw [mul_div_cancel₀ _ lp.hδ_pos.ne'] at ht_side
      exact (hfl_ode t ⟨by linarith [ht_side.1], by linarith [ht_side.2]⟩).hasDerivWithinAt
    have ht_turn_Icc : lp.δ * t_turn ∈ Set.Icc (lp.δ * a_r) (lp.δ * b_r) :=
      ⟨mul_le_mul_of_nonneg_left ht_mem.1 lp.hδ_pos.le, mul_le_mul_of_nonneg_left ht_mem.2 lp.hδ_pos.le⟩
    have heq_t : lp.fromLienard (w_refl (lp.δ * t_turn / lp.δ)) = qf.flow (X_nf, p₀ + s • n) (lp.δ * t_turn) := by
      have h1 : w_refl (lp.δ * t_turn / lp.δ) = w_s t_turn := by
        rw [mul_div_cancel_left₀ _ lp.hδ_pos.ne']
        ext <;> simp [w_refl, show 2 * t_turn - t_turn = t_turn by ring, hvt]
      rw [h1]
      exact lp.fromLienard_toLienard (hfl_side _ (hsub t_turn ht_mem))
    have huniq := quadField_ode_unique isPreconnected_Icc ht_turn_Icc hback_ode hfl_within heq_t
    have hr_t : lp.δ * r_pt ∈ Set.Icc (lp.δ * a_r) (lp.δ * b_r) :=
      ⟨mul_le_mul_of_nonneg_left hr_pt.1 lp.hδ_pos.le, mul_le_mul_of_nonneg_left hr_pt.2 lp.hδ_pos.le⟩
    have hr := congrArg lp.toLienard (huniq (lp.δ * r_pt) hr_t)
    rw [mul_div_cancel_left₀ _ lp.hδ_pos.ne', lp.toLienard_fromLienard (hw_pos_inv r_pt hr_pt)] at hr
    have hr' : w_refl r_pt = w_s r_pt := hr
    exact Prod.ext
      (by have h1 := congrArg Prod.fst hr'; dsimp [w_refl] at h1; exact h1)
      (by have h2 := congrArg Prod.snd hr'; dsimp [w_refl] at h2; linarith)
  -- First reflection on `[2 * t_L, 0]` around `t_L`
  have hsub_L : ∀ r ∈ Set.Icc (2 * t_L) 0, lp.δ * r ∈ Set.Icc (-(T_m + 1 / 2)) (2 * T_m + 1 / 2) := by
    intro r hr
    have h1 : -T_L < 2 * t_L := by linarith [htL_Ioo.1]
    have h2 : lp.δ * (-T_L) < lp.δ * r := mul_lt_mul_of_pos_left (h1.trans_le hr.1) lp.hδ_pos
    rw [mul_neg, hTL_mul] at h2
    have h3 : lp.δ * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos lp.hδ_pos.le hr.2
    exact ⟨by linarith, by linarith [hmin.1]⟩
  have hwL_0 : w_s (2 * t_L) = ((w_s 0).1, -(w_s 0).2) := by
    have := hrefl_interval t_L (2 * t_L) 0 (by linarith [htL_Ioo.2])
      ⟨by linarith [htL_Ioo.2], htL_Ioo.2.le⟩
      (fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      hsub_L hvL 0 ⟨by linarith [htL_Ioo.2], le_rfl⟩
    simpa using this
  -- Second reflection on `[2 * t_L, 2 * t_R - 2 * t_L]` around `t_R`
  have hsub_R : ∀ r ∈ Set.Icc (2 * t_L) (2 * t_R - 2 * t_L),
      lp.δ * r ∈ Set.Icc (-(T_m + 1 / 2)) (2 * T_m + 1 / 2) := by
    intro r hr
    have h1 : -T_L < 2 * t_L := by linarith [htL_Ioo.1]
    have h2 : lp.δ * (-T_L) < lp.δ * r := mul_lt_mul_of_pos_left (h1.trans_le hr.1) lp.hδ_pos
    rw [mul_neg, hTL_mul] at h2
    have h3 : 2 * t_R - 2 * t_L < 2 * T_L := by linarith [htR_Ioo.2, htL_Ioo.1]
    have h4 : lp.δ * r < lp.δ * (2 * T_L) := mul_lt_mul_of_pos_left (hr.2.trans_lt h3) lp.hδ_pos
    rw [show lp.δ * (2 * T_L) = 2 * T_m by linarith [hTL_mul] ] at h4
    exact ⟨by linarith, by linarith⟩
  have hwR_ret : w_s (2 * t_R - 2 * t_L) = w_s 0 := by
    have h1 := hrefl_interval t_R (2 * t_L) (2 * t_R - 2 * t_L)
      (by linarith [htL_Ioo.2, htR_Ioo.1])
      ⟨by linarith [htL_Ioo.2, htR_Ioo.1], by linarith [htL_Ioo.2, htR_Ioo.1]⟩
      (fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      hsub_R hvR (2 * t_L) ⟨le_rfl, by linarith [htL_Ioo.2, htR_Ioo.1]⟩
    have h2 : 2 * t_R - 2 * t_L = 2 * t_R - 2 * t_L := rfl
    rw [hwL_0] at h1
    simpa [neg_neg] using h1
  -- Lift back via `fromLienard`: `qf.flow (X_nf, p₀ + s • n) T_s = p₀ + s • n`!
  let T_s : ℝ := lp.δ * (2 * t_R - 2 * t_L)
  have hTs_mem : T_s ∈ Set.Icc (-(T_m + 1 / 2)) (2 * T_m + 1 / 2) :=
    hsub_R (2 * t_R - 2 * t_L) ⟨by linarith [htL_Ioo.2, htR_Ioo.1], le_rfl⟩
  have h0_mem : lp.δ * (0 : ℝ) ∈ Set.Icc (-(T_m + 1 / 2)) (2 * T_m + 1 / 2) := by
    rw [mul_zero]; exact ⟨by linarith [hmin.1], by linarith [hmin.1]⟩
  have hfl_Ts : qf.flow (X_nf, p₀ + s • n) T_s = p₀ + s • n := by
    have h_fl_eq : qf.flow (X_nf, p₀ + s • n) T_s = lp.fromLienard (w_s (2 * t_R - 2 * t_L)) :=
      (lp.fromLienard_toLienard (hfl_side _ hTs_mem)).symm
    have h_fl_0 : qf.flow (X_nf, p₀ + s • n) 0 = lp.fromLienard (w_s 0) := by
      dsimp [w_s]; rw [mul_zero]
      exact (lp.fromLienard_toLienard (hfl_side 0 (by simpa using h0_mem))).symm
    rw [h_fl_eq, hwR_ret, ← h_fl_0, hfl_0]
  -- Both `T_s` and `τ s` lie in `(T_m - η, T_m + η)`
  have hTs_η : |T_s - T_m| < η := by
    have h2 : T_s - T_m = 2 * (t_R - t₂) * lp.δ - 2 * (t_L - t_neg) * lp.δ := by
      dsimp [T_s, t_neg]; rw [← hTL_mul]; ring
    rw [h2]
    have htR_abs : |t_R - t₂| ≤ ε_R := abs_le.2 ⟨by linarith [htR_Icc.1], by linarith [htR_Icc.2]⟩
    have htL_abs : |t_L - t_neg| ≤ ε_L := abs_le.2 ⟨by linarith [htL_Icc.1], by linarith [htL_Icc.2]⟩
    have hR1 : 2 * |t_R - t₂| * lp.δ ≤ 2 * ε_R * lp.δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htR_abs (by norm_num)) lp.hδ_pos.le
    have hL1 : 2 * |t_L - t_neg| * lp.δ ≤ 2 * ε_L * lp.δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htL_abs (by norm_num)) lp.hδ_pos.le
    have hR2 : 2 * ε_R * lp.δ < 2 * (η / (5 * lp.δ)) * lp.δ :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hεR_lt (by norm_num)) lp.hδ_pos
    have hL2 : 2 * ε_L * lp.δ < 2 * (η / (5 * lp.δ)) * lp.δ :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hεL_lt (by norm_num)) lp.hδ_pos
    have h5 : 2 * (η / (5 * lp.δ)) * lp.δ + 2 * (η / (5 * lp.δ)) * lp.δ = 4 / 5 * η := by
      field_simp [lp.hδ_pos.ne']; ring
    calc |2 * (t_R - t₂) * lp.δ - 2 * (t_L - t_neg) * lp.δ|
      _ ≤ |2 * (t_R - t₂) * lp.δ| + |2 * (t_L - t_neg) * lp.δ| := abs_sub _ _
      _ = 2 * |t_R - t₂| * lp.δ + 2 * |t_L - t_neg| * lp.δ := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos lp.hδ_pos]
      _ < 4 / 5 * η := by linarith
      _ < η := by linarith
  -- Match `hret_pt s hs_δ` with `qf.flow (X_nf, p₀ + s • n)` on `[0, τ s]`
  obtain ⟨γ_s, hγs_ode, hγs_0, hγs_ret, hτs_pos, _⟩ := hret_pt s hs_δ
  have hτs_mem : τ s ∈ Set.Ioo (-(T_m + 1)) (2 * T_m + 1) :=
    (htrans_box s (τ s) hs_det hτ_η).1
  have hγs_eq_flow : γ_s (τ s) = qf.flow (X_nf, p₀ + s • n) (τ s) := by
    refine quadField_ode_unique isPreconnected_Icc (left_mem_Icc.2 hτs_pos.le)
      (fun t ht => (hγs_ode t ht).hasDerivWithinAt)
      (fun t ht => (hfl_ode t ⟨by linarith [ht.1, hmin.1],
        ht.2.trans_lt hτs_mem.2⟩).hasDerivWithinAt)
      (by rw [hγs_0, hfl_0]) (τ s) (right_mem_Icc.2 hτs_pos.le)
  have hfl_τs : qf.flow (X_nf, p₀ + s • n) (τ s) = p₀ + P s • n := by
    rw [← hγs_eq_flow, hγs_ret]
  -- Rolle's theorem on `Ψ t := det2 (qf.flow (X_nf, p₀ + s • n) t - p₀) n` proves `τ s = T_s`!
  let Ψ : ℝ → ℝ := fun t => det2 (qf.flow (X_nf, p₀ + s • n) t - p₀) n
  have hΨ_Ts : Ψ T_s = 0 := by
    dsimp [Ψ]; rw [hfl_Ts]; simp [det2]; ring
  have hΨ_τs : Ψ (τ s) = 0 := by
    dsimp [Ψ]; rw [hfl_τs]; simp [det2]; ring
  have hΨ_deriv : ∀ t, |t - T_m| < η →
      HasDerivAt Ψ (det2 (X_nf.eval (qf.flow (X_nf, p₀ + s • n) t)) n) t := fun t ht => by
    have hfl_t := hfl_ode t (htrans_box s t hs_det ht).1
    exact hasDerivAt_det2_sub hfl_t
  have hτ_eq_T : τ s = T_s := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcont : ContinuousOn Ψ (Set.Icc (τ s) T_s) := fun t ht => by
        have ht_η : |t - T_m| < η := abs_lt.2
          ⟨by linarith [ht.1, (abs_lt.1 hτ_η).1], by linarith [ht.2, (abs_lt.1 hTs_η).2]⟩
        exact (hΨ_deriv t ht_η).continuousAt.continuousWithinAt
      obtain ⟨c, hc_mem, hc0⟩ := exists_deriv_eq_zero hlt hcont (by rw [hΨ_τs, hΨ_Ts])
      have hc_η : |c - T_m| < η := abs_lt.2
        ⟨by linarith [hc_mem.1, (abs_lt.1 hτ_η).1], by linarith [hc_mem.2, (abs_lt.1 hTs_η).2]⟩
      have hcd := (hΨ_deriv c hc_η).deriv
      exact (htrans_box s c hs_det hc_η).2 (by rw [← hcd, hc0])
    · have hcont : ContinuousOn Ψ (Set.Icc T_s (τ s)) := fun t ht => by
        have ht_η : |t - T_m| < η := abs_lt.2
          ⟨by linarith [ht.1, (abs_lt.1 hTs_η).1], by linarith [ht.2, (abs_lt.1 hτ_η).2]⟩
        exact (hΨ_deriv t ht_η).continuousAt.continuousWithinAt
      obtain ⟨c, hc_mem, hc0⟩ := exists_deriv_eq_zero hgt hcont (by rw [hΨ_Ts, hΨ_τs])
      have hc_η : |c - T_m| < η := abs_lt.2
        ⟨by linarith [hc_mem.1, (abs_lt.1 hTs_η).1], by linarith [hc_mem.2, (abs_lt.1 hτ_η).2]⟩
      have hcd := (hΨ_deriv c hc_η).deriv
      exact (htrans_box s c hs_det hc_η).2 (by rw [← hcd, hc0])
  -- Conclude `p₀ + P s • n = p₀ + s • n`, hence `P s = s`!
  have hsmul : p₀ + P s • n = p₀ + s • n := by
    rw [← hfl_τs, hτ_eq_T, hfl_Ts]
  have hPs_sub : (P s - s) • n = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel hsmul
  have hn_ne : n ≠ 0 := by simp [n]
  exact sub_eq_zero.1 ((smul_eq_zero.1 hPs_sub).resolve_right hn_ne)

/-! ## Section 4: Roots of `U`, Single-Oval Decomposition, Energy Balance, and `lem:limits` -/

/-- Root polynomial identity `eq:rootpoly`: for `q = σ * X` (`X > 0`),
`X² * U(σ X) = σ * (c X⁴ + s b X³ + R X² - s α d X - d²)`. -/
lemma U_eq_quartic (lp : LienardParams) {X : ℝ} (hX : 0 < X) :
    X ^ 2 * lp.U (lp.σ * X) =
      lp.σ * (lp.c * X ^ 4 + lp.s * lp.b * X ^ 3 + lp.R * X ^ 2 -
        lp.s * lp.α * lp.d * X - lp.d ^ 2) := by
  dsimp [U, σ, R, b_s, c_s, A, D]
  have hs2 : lp.s ^ 2 = 1 := lp.hs_sq
  have hδ2 : lp.δ ^ 2 ≠ 0 := (sq_pos_of_pos lp.hδ_pos).ne'
  field_simp [hX.ne', hδ2]
  rw [hs2]; ring

/-- Small-root rescaling `eq:small`: for `d ≠ 0` and `u > 0`, with `X = |d| * u`,
`(u² * |d|²) * U(σ |d| u) = σ d² (R u² + b_s |d| u³ + c d² u⁴ - s (d / |d|) α u - 1)`. -/
lemma U_small_scaling (lp : LienardParams) (hd : lp.d ≠ 0) {u : ℝ} (hu : 0 < u) :
    u ^ 2 * lp.U (lp.σ * (|lp.d| * u)) =
      lp.σ * (lp.R * u ^ 2 + lp.b_s * |lp.d| * u ^ 3 + lp.c * lp.d ^ 2 * u ^ 4 -
        lp.s * (lp.d / |lp.d|) * lp.α * u - 1) := by
  have hX : 0 < |lp.d| * u := mul_pos (abs_pos.2 hd) hu
  have hq := U_eq_quartic lp hX
  have hd2 : lp.d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have h_abs2 : |lp.d| ^ 2 = lp.d ^ 2 := sq_abs lp.d
  have h_abs4 : |lp.d| ^ 4 = lp.d ^ 4 := by
    calc |lp.d| ^ 4 = (|lp.d| ^ 2) ^ 2 := by ring
      _ = (lp.d ^ 2) ^ 2 := by rw [h_abs2]
      _ = lp.d ^ 4 := by ring
  have h_dd : lp.d * |lp.d| = (lp.d / |lp.d|) * lp.d ^ 2 := by
    field_simp [(abs_pos.2 hd).ne']
    rw [h_abs2]
  calc u ^ 2 * lp.U (lp.σ * (|lp.d| * u))
      = ((|lp.d| * u) ^ 2 * lp.U (lp.σ * (|lp.d| * u))) / lp.d ^ 2 := by
          field_simp [hd2]; rw [h_abs2]; ring
    _ = lp.σ * (lp.c * (|lp.d| * u) ^ 4 + lp.s * lp.b * (|lp.d| * u) ^ 3 +
          lp.R * (|lp.d| * u) ^ 2 - lp.s * lp.α * lp.d * (|lp.d| * u) - lp.d ^ 2) / lp.d ^ 2 := by
          rw [hq]
    _ = lp.σ * (lp.R * u ^ 2 + lp.b_s * |lp.d| * u ^ 3 + lp.c * lp.d ^ 2 * u ^ 4 -
          lp.s * (lp.d / |lp.d|) * lp.α * u - 1) := by
          dsimp [b_s]
          have h_abs3 : |lp.d| ^ 3 = lp.d ^ 2 * |lp.d| := by rw [pow_succ, h_abs2]
          rw [mul_pow, mul_pow, mul_pow, h_abs4, h_abs3, h_abs2]
          field_simp [hd2, (abs_pos.2 hd).ne']
          rcases le_or_gt 0 lp.d with hd_nonneg | hd_neg
          · rw [abs_of_nonneg hd_nonneg]
            field_simp [hd2, hd]
            ring
          · rw [abs_of_neg hd_neg]
            field_simp [hd2, hd]
            ring

/-- Quartic polynomial associated to `eq:rootpoly` in `X = q / σ`. -/
noncomputable def quarticU (lp : LienardParams) : Polynomial ℝ :=
  Polynomial.C lp.c * Polynomial.X ^ 4 +
  Polynomial.C (lp.s * lp.b) * Polynomial.X ^ 3 +
  Polynomial.C lp.R * Polynomial.X ^ 2 -
  Polynomial.C (lp.s * lp.α * lp.d) * Polynomial.X -
  Polynomial.C (lp.d ^ 2)

lemma quarticU_eval (lp : LienardParams) (X : ℝ) :
    (quarticU lp).eval X =
      lp.c * X ^ 4 + lp.s * lp.b * X ^ 3 + lp.R * X ^ 2 - lp.s * lp.α * lp.d * X - lp.d ^ 2 := by
  simp [quarticU]

lemma quarticU_natDegree_le (lp : LienardParams) : (quarticU lp).natDegree ≤ 4 := by
  unfold quarticU
  compute_degree!

lemma quarticU_ne_zero (lp : LienardParams) (hc : lp.c ≠ 0) : quarticU lp ≠ 0 := by
  intro h
  have h4 := congrArg (fun p : Polynomial ℝ => p.coeff 4) h
  simp only [quarticU, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h4
  norm_num at h4
  exact hc h4

lemma card_roots_le_of_natDegree_le {f : Polynomial ℝ} (hf : f ≠ 0) {S : Finset ℝ}
    (hS : ∀ x ∈ S, f.IsRoot x) : S.card ≤ f.natDegree := by
  have hsub : S.val ⊆ f.roots := fun x hx => (Polynomial.mem_roots hf).2 (hS x (Finset.mem_def.1 hx))
  have hle : S.val ≤ f.roots := (Multiset.le_iff_subset S.nodup).2 hsub
  exact (Multiset.card_le_card hle).trans (Polynomial.card_roots' f)

/-- Small simple root `L` of `U` (`eq:L`): when `d = 0`, `L = 0`; when `d ≠ 0` and
the perturbation parameters satisfy mild bounds, there is a unique root `L ∈ (σ |d| / 2, 2 σ |d|)`
with `U < 0` on `(0, L)` and `0 < U` on `(L, 2 σ |d|]`. -/
lemma exists_small_root_L (lp : LienardParams)
    (hR : |lp.R - 1| ≤ 1 / 8)
    (hb : |lp.b_s * (|lp.d|)| ≤ 1 / 64)
    (hc : |lp.c * lp.d ^ 2| ≤ 1 / 128)
    (hα : |lp.α| ≤ 1 / 16) :
    ∃ L : ℝ,
      (lp.d = 0 → L = 0) ∧
      (lp.d ≠ 0 → lp.σ * |lp.d| / 2 < L ∧ L < 2 * lp.σ * |lp.d| ∧ lp.U L = 0) ∧
      (∀ q ∈ Set.Ioo 0 L, lp.U q < 0) ∧
      (∀ q ∈ Set.Ioc L (2 * lp.σ * |lp.d|), 0 < lp.U q) := by
  by_cases hd : lp.d = 0
  · refine ⟨0, fun _ => rfl, fun h => absurd hd h, fun _ hq => by linarith [hq.1, hq.2],
      fun q hq => by simp [hd] at hq⟩
  · have hσ := lp.hσ_pos
    have hd_pos : 0 < |lp.d| := abs_pos.2 hd
    let sgn_d : ℝ := lp.d / |lp.d|
    have hsgn_abs : |lp.s * sgn_d| = 1 := by
      rw [abs_mul, abs_div, abs_of_pos hd_pos, div_self hd_pos.ne', mul_one]
      rcases lp.hs with h | h <;> simp [h]
    let P_u : ℝ → ℝ := fun u =>
      lp.R * u ^ 2 + lp.b_s * |lp.d| * u ^ 3 + lp.c * lp.d ^ 2 * u ^ 4 -
        lp.s * sgn_d * lp.α * u - 1
    have hP_link : ∀ u > 0, u ^ 2 * lp.U (lp.σ * (|lp.d| * u)) = lp.σ * P_u u := fun u hu =>
      lp.U_small_scaling hd hu
    have hPu_cont : Continuous P_u := by dsimp [P_u]; fun_prop
    have hPu_deriv : ∀ u, HasDerivAt P_u
        (2 * lp.R * u + 3 * (lp.b_s * |lp.d|) * u ^ 2 + 4 * (lp.c * lp.d ^ 2) * u ^ 3 -
          lp.s * sgn_d * lp.α) u := fun u => by
      dsimp [P_u]
      have h1 := ((hasDerivAt_pow 2 u).const_mul lp.R).add
        ((hasDerivAt_pow 3 u).const_mul (lp.b_s * |lp.d|))
      have h2 := h1.add ((hasDerivAt_pow 4 u).const_mul (lp.c * lp.d ^ 2))
      have h3 := (h2.sub ((hasDerivAt_id u).const_mul (lp.s * sgn_d * lp.α))).sub (hasDerivAt_const u (1 : ℝ))
      refine h3.congr_deriv ?_
      ring
    have hPu_mono : StrictMonoOn P_u (Set.Icc (1 / 2) 2) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hPu_cont.continuousOn fun u hu => ?_
      rw [interior_Icc] at hu
      rw [(hPu_deriv u).deriv]
      have hR_lo : 7 / 8 ≤ lp.R := by linarith [(abs_le.1 hR).1]
      have hb_lo : -(1 / 64) ≤ lp.b_s * |lp.d| := (abs_le.1 hb).1
      have hc_lo : -(1 / 128) ≤ lp.c * lp.d ^ 2 := (abs_le.1 hc).1
      have hα_hi : |lp.s * sgn_d * lp.α| ≤ 1 / 16 := by
        rw [abs_mul, hsgn_abs, one_mul]; exact hα
      have hu2_le : u ^ 2 ≤ 4 := by nlinarith [hu.1, hu.2]
      have hu3_le : u ^ 3 ≤ 8 := by nlinarith [hu.1, hu.2, hu2_le]
      have ht1 : 7 / 8 ≤ 2 * lp.R * u := by nlinarith [hu.1]
      have ht2 : -(3 / 16) ≤ 3 * (lp.b_s * |lp.d|) * u ^ 2 := by
        nlinarith [sq_nonneg u]
      have ht3 : -(1 / 4) ≤ 4 * (lp.c * lp.d ^ 2) * u ^ 3 := by
        have hu3_nonneg : 0 ≤ u ^ 3 := pow_nonneg (by linarith [hu.1]) 3
        nlinarith
      have ht4 : -(1 / 16) ≤ -(lp.s * sgn_d * lp.α) := by linarith [(abs_le.1 hα_hi).2]
      linarith
    have hPu_neg_half : ∀ u ∈ Set.Ioc (0 : ℝ) (1 / 2), P_u u < 0 := by
      intro u hu
      have hR_hi : lp.R ≤ 9 / 8 := by linarith [(abs_le.1 hR).2]
      have hb_hi : lp.b_s * |lp.d| ≤ 1 / 64 := (abs_le.1 hb).2
      have hc_hi : lp.c * lp.d ^ 2 ≤ 1 / 128 := (abs_le.1 hc).2
      have hα_hi : -(lp.s * sgn_d * lp.α) ≤ 1 / 16 := by
        have h1 : |lp.s * sgn_d * lp.α| ≤ 1 / 16 := by rw [abs_mul, hsgn_abs, one_mul]; exact hα
        linarith [(abs_le.1 h1).1]
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith [hu.1, hu.2]
      have hu3 : u ^ 3 ≤ 1 / 8 := by nlinarith [hu.1, hu.2, hu2]
      have hu4 : u ^ 4 ≤ 1 / 16 := by nlinarith [hu.1, hu.2, hu3]
      have t1 : lp.R * u ^ 2 ≤ 9 / 32 := by nlinarith [sq_nonneg u]
      have t2 : lp.b_s * |lp.d| * u ^ 3 ≤ 1 / 512 := by nlinarith [pow_nonneg hu.1.le 3]
      have t3 : lp.c * lp.d ^ 2 * u ^ 4 ≤ 1 / 2048 := by nlinarith [pow_nonneg hu.1.le 4]
      have t4 : -(lp.s * sgn_d * lp.α) * u ≤ 1 / 32 := by nlinarith [hu.1, hu.2]
      dsimp [P_u]
      linarith
    have hPu_pos_two : 0 < P_u 2 := by
      have hR_lo : 7 / 8 ≤ lp.R := by linarith [(abs_le.1 hR).1]
      have hb_lo : -(1 / 64) ≤ lp.b_s * |lp.d| := (abs_le.1 hb).1
      have hc_lo : -(1 / 128) ≤ lp.c * lp.d ^ 2 := (abs_le.1 hc).1
      have hα_lo : -(1 / 16) ≤ -(lp.s * sgn_d * lp.α) := by
        have h1 : |lp.s * sgn_d * lp.α| ≤ 1 / 16 := by rw [abs_mul, hsgn_abs, one_mul]; exact hα
        linarith [(abs_le.1 h1).2]
      dsimp [P_u]
      linarith
    obtain ⟨u_L, huL_Icc, huL_zero⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 2)
      hPu_cont.continuousOn ⟨(hPu_neg_half (1 / 2) ⟨by norm_num, le_rfl⟩).le, hPu_pos_two.le⟩
    have huL_Ioo : u_L ∈ Set.Ioo (1 / 2) 2 := by
      refine ⟨lt_of_le_of_ne huL_Icc.1 ?_, lt_of_le_of_ne huL_Icc.2 ?_⟩
      · intro h; rw [← h] at huL_zero
        exact (hPu_neg_half (1 / 2) ⟨by norm_num, le_rfl⟩).ne huL_zero
      · intro h; rw [h] at huL_zero
        exact hPu_pos_two.ne' huL_zero
    let L : ℝ := lp.σ * (|lp.d| * u_L)
    refine ⟨L, fun h => absurd h hd, fun _ => ?_, ?_, ?_⟩
    · refine ⟨by dsimp [L]; nlinarith [mul_pos hσ hd_pos, huL_Ioo.1],
        by dsimp [L]; nlinarith [mul_pos hσ hd_pos, huL_Ioo.2], ?_⟩
      have huL_pos : 0 < u_L := by linarith [huL_Ioo.1]
      have h1 := hP_link u_L huL_pos
      rw [huL_zero, mul_zero] at h1
      dsimp [L]
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 huL_pos.ne')
    · intro q hq
      let u : ℝ := q / (lp.σ * |lp.d|)
      have hu_pos : 0 < u := div_pos hq.1 (mul_pos hσ hd_pos)
      have hq_eq : q = lp.σ * (|lp.d| * u) := by
        dsimp [u]; field_simp [hσ.ne', hd_pos.ne']
      have hu_lt : u < u_L := by
        have h1 : lp.σ * (|lp.d| * u) < lp.σ * (|lp.d| * u_L) := by simpa [hq_eq, L] using hq.2
        exact (mul_lt_mul_iff_of_pos_left hd_pos).1 ((mul_lt_mul_iff_of_pos_left hσ).1 h1)
      have hPu_neg : P_u u < 0 := by
        rcases le_or_gt u (1 / 2) with hle | hgt
        · exact hPu_neg_half u ⟨hu_pos, hle⟩
        · rw [← huL_zero]
          exact hPu_mono ⟨hgt.le, by linarith [hu_lt, huL_Ioo.2]⟩ huL_Icc hu_lt
      have h1 := hP_link u hu_pos
      rw [← hq_eq] at h1
      have hmul_neg : u ^ 2 * lp.U q < 0 := by rw [h1]; exact mul_neg_of_pos_of_neg hσ hPu_neg
      nlinarith [sq_pos_of_pos hu_pos]
    · intro q hq
      let u : ℝ := q / (lp.σ * |lp.d|)
      have hq_eq' : q = lp.σ * (|lp.d| * u) := by
        dsimp [u]; field_simp [hσ.ne', hd_pos.ne']
      have hu_gt : u_L < u := by
        have h1 : lp.σ * (|lp.d| * u_L) < lp.σ * (|lp.d| * u) := by
          simpa [L, hq_eq'] using hq.1
        exact (mul_lt_mul_iff_of_pos_left hd_pos).1 ((mul_lt_mul_iff_of_pos_left hσ).1 h1)
      have hu_le : u ≤ 2 := by
        have hq_le : lp.σ * (|lp.d| * u) ≤ lp.σ * (|lp.d| * 2) := by
          have : q ≤ 2 * lp.σ * |lp.d| := hq.2
          simpa [hq_eq'] using (show q ≤ lp.σ * (|lp.d| * 2) by linarith)
        exact (mul_le_mul_iff_of_pos_left hd_pos).1 ((mul_le_mul_iff_of_pos_left hσ).1 hq_le)
      have hu_pos : 0 < u := lt_trans (by linarith [huL_Ioo.1]) hu_gt
      have hPu_pos : 0 < P_u u := by
        rw [← huL_zero]
        exact hPu_mono huL_Icc ⟨by linarith [huL_Ioo.1, hu_gt], hu_le⟩ hu_gt
      have h1 := hP_link u hu_pos
      rw [← hq_eq'] at h1
      nlinarith [mul_pos hσ hPu_pos, sq_pos_of_pos hu_pos]

/-- Consequences `eq:smallAC` for `q ≥ L` when `lp.σ * |lp.d| / 2 ≤ L` (if `d ≠ 0`). -/
lemma smallAC_bounds (lp : LienardParams) {L q : ℝ}
    (hL_lo : lp.d ≠ 0 → lp.σ * |lp.d| / 2 ≤ L)
    (hq_ge : L ≤ q) (hq_pos : 0 < q) :
    |lp.D| / q ≤ 2 * lp.δ ∧
    |lp.C| / q ≤ 2 * lp.δ * |2 - lp.k| ∧
    |lp.A| + |lp.C| / q ≤ lp.δ * (|lp.α| + 2 * |2 - lp.k|) ∧
    |lp.A * lp.D| / q + lp.D ^ 2 / q ^ 2 ≤ lp.σ * (2 * |lp.α| + 4) := by
  have hs_abs : |lp.s| = 1 := by
    rcases lp.hs with h | h <;> simp [h]
  have hD_abs : |lp.D| = lp.σ * lp.δ * |lp.d| := by
    dsimp [D, σ]
    rw [abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos (pow_pos lp.hδ_pos 3)]
    ring
  have hD_q : |lp.D| / q ≤ 2 * lp.δ := by
    by_cases hd : lp.d = 0
    · simp [hD_abs, hd, lp.hδ_pos.le]
    · have h1 := (hL_lo hd).trans hq_ge
      have h2 : lp.σ * |lp.d| ≤ 2 * q := by linarith
      rw [hD_abs, show lp.σ * lp.δ * |lp.d| / q = lp.δ * (lp.σ * |lp.d| / q) by ring]
      have h3 : lp.σ * |lp.d| / q ≤ 2 := (div_le_iff₀ hq_pos).2 h2
      nlinarith [lp.hδ_pos]
  have hC_q : |lp.C| / q ≤ 2 * lp.δ * |2 - lp.k| := by
    dsimp [C]
    rw [abs_mul, mul_div_assoc]
    calc |2 - lp.k| * (|lp.D| / q) ≤ |2 - lp.k| * (2 * lp.δ) :=
          mul_le_mul_of_nonneg_left hD_q (abs_nonneg _)
      _ = 2 * lp.δ * |2 - lp.k| := by ring
  have hAC : |lp.A| + |lp.C| / q ≤ lp.δ * (|lp.α| + 2 * |2 - lp.k|) := by
    have hA_abs : |lp.A| = lp.δ * |lp.α| := by dsimp [A]; rw [abs_mul, abs_of_pos lp.hδ_pos]
    linarith [hA_abs, hC_q]
  have hAD_D2 : |lp.A * lp.D| / q + lp.D ^ 2 / q ^ 2 ≤ lp.σ * (2 * |lp.α| + 4) := by
    have hA_abs : |lp.A| = lp.δ * |lp.α| := by dsimp [A]; rw [abs_mul, abs_of_pos lp.hδ_pos]
    have h1 : |lp.A * lp.D| / q ≤ 2 * lp.σ * |lp.α| := by
      rw [abs_mul, hA_abs, mul_div_assoc]
      calc lp.δ * |lp.α| * (|lp.D| / q) ≤ lp.δ * |lp.α| * (2 * lp.δ) :=
            mul_le_mul_of_nonneg_left hD_q (mul_nonneg lp.hδ_pos.le (abs_nonneg _))
        _ = 2 * lp.σ * |lp.α| := by dsimp [σ]; ring
    have h2 : lp.D ^ 2 / q ^ 2 ≤ 4 * lp.σ := by
      have hsq : (|lp.D| / q) ^ 2 ≤ (2 * lp.δ) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hq_pos.le) hD_q 2
      rw [div_pow, sq_abs] at hsq
      have h2d : (2 * lp.δ) ^ 2 = 4 * lp.σ := by dsimp [σ]; ring
      linarith [hsq, h2d]
    linarith
  exact ⟨hD_q, hC_q, hAC, hAD_D2⟩

end LienardParams

/-! ### Well Scale Choice, Unavailable Side Non-existence, and Available Well Root Structure -/

/-- Side `s = -1` is unavailable (has no well) when `c₀ > 0` or (`c₀ = 0 ∧ c ≥ 0`). -/
def isUnavailableSide (b₀ c₀ s c : ℝ) : Prop :=
  s = -1 ∧ (0 < c₀ ∨ (c₀ = 0 ∧ 0 ≤ c))

/-- Scale `δ` for side `s` and parameter `p`: `√(-p.c)` in the distant well (`s = -1, c₀ = 0, p.c < 0`), `1` otherwise. -/
noncomputable def wellDelta (c₀ s : ℝ) (p : NormalParams) : ℝ :=
  if s = -1 ∧ c₀ = 0 ∧ p.c < 0 then Real.sqrt (-p.c) else 1

lemma wellDelta_pos (c₀ s : ℝ) (p : NormalParams) : 0 < wellDelta c₀ s p := by
  dsimp [wellDelta]
  split_ifs with h
  · exact Real.sqrt_pos.2 (neg_pos.2 h.2.2)
  · exact one_pos

/-- Canonical `LienardParams` associated to `(c₀, s, p)` using `wellDelta`. -/
noncomputable def wellLienard (c₀ s : ℝ) (hs : s = 1 ∨ s = -1) (p : NormalParams) (hk : 0 < p.k) :
    LienardParams :=
  { k := p.k
    ρ := p.ρ
    b := p.b
    c := p.c
    d := p.d
    α := p.α
    β := p.β
    s := s
    hs := hs
    hk_pos := hk
    δ := wellDelta c₀ s p
    hδ_pos := wellDelta_pos c₀ s p }

lemma wellLienard_sigma_fin {c₀ s : ℝ} {hs : s = 1 ∨ s = -1} {p : NormalParams} {hk : 0 < p.k}
    (h : ¬ (s = -1 ∧ c₀ = 0 ∧ p.c < 0)) :
    (wellLienard c₀ s hs p hk).σ = 1 := by
  simp [LienardParams.σ, wellLienard, wellDelta, h]

lemma wellLienard_sigma_dist {c₀ s : ℝ} {hs : s = 1 ∨ s = -1} {p : NormalParams} {hk : 0 < p.k}
    (h : s = -1 ∧ c₀ = 0 ∧ p.c < 0) :
    (wellLienard c₀ s hs p hk).σ = -p.c := by
  simp [LienardParams.σ, wellLienard, wellDelta, h, Real.sq_sqrt (neg_pos.2 h.2.2).le]

/-- Root-interval structure of `lp.U` on an available well (`L < p_ν < r_ν`). -/
structure WellRootData (lp : LienardParams) where
  L : ℝ
  p_ν : ℝ
  r_ν : WithTop ℝ
  hL_nonneg : 0 ≤ L
  hL_eq0_iff : lp.d = 0 ↔ L = 0
  hp_gt : L < p_ν
  hr_gt : (p_ν : WithTop ℝ) < r_ν
  hL_lo : lp.d ≠ 0 → lp.σ * |lp.d| / 2 < L
  hL_hi : lp.d ≠ 0 → L < 2 * lp.σ * |lp.d|
  hU_neg_left : ∀ q ∈ Set.Ioo 0 L, lp.U q < 0
  hU_pos_mid : ∀ q ∈ Set.Ioo L p_ν, 0 < lp.U q
  hU_neg_right : ∀ q : ℝ, p_ν < q → (q : WithTop ℝ) < r_ν → lp.U q < 0
  hU_pos_far : ∀ q : ℝ, r_ν < (q : WithTop ℝ) → 0 < lp.U q
  hUp : lp.U p_ν = 0
  hUL : lp.d ≠ 0 → lp.U L = 0

/-- Every non-constant periodic orbit of `normalField lp.toNormalParams` on side `lp.s`
has turning values `m < e < n` with `0 < F(m)` and `F(n) < 0`. -/
lemma LienardParams.periodicOrbit_F_turns (lp : LienardParams) {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPeriodicOrbit lp.toNormalParams.normalField Γ)
    (hside : ∀ q ∈ Γ, 0 < lp.s * q.1) :
    ∃ (γ : ℝ → ℝ × ℝ) (T_L m n : ℝ),
      0 < m ∧ m < n ∧ 0 < T_L ∧
      (∀ τ, HasDerivAt (fun r => lp.toLienard (γ (lp.δ * r)))
        ((lp.toLienard (γ (lp.δ * τ))).2,
          lp.F (lp.toLienard (γ (lp.δ * τ))).1 + lp.G (lp.toLienard (γ (lp.δ * τ))).1 * (lp.toLienard (γ (lp.δ * τ))).2) τ) ∧
      (∀ r, lp.toLienard (γ (lp.δ * (r + T_L))) = lp.toLienard (γ (lp.δ * r))) ∧
      Γ = Set.range γ ∧
      (lp.toLienard (γ 0)) = (m, 0) ∧
      (∀ r, m ≤ (lp.toLienard (γ (lp.δ * r))).1 ∧ (lp.toLienard (γ (lp.δ * r))).1 ≤ n) ∧
      (∃ t_max ∈ Set.Ioo 0 T_L, lp.toLienard (γ (lp.δ * t_max)) = (n, 0)) ∧
      (∀ T' > 0, (∀ r, lp.toLienard (γ (lp.δ * (r + T'))) = lp.toLienard (γ (lp.δ * r))) → T_L ≤ T') ∧
      0 < lp.F m ∧ lp.F n < 0 := by
  obtain ⟨γ₀, T₀, p_start, _, hγ₀_0, hmin⟩ : ∃ (γ₀ : ℝ → ℝ × ℝ) (T₀ : ℝ) (p₀ : ℝ × ℝ),
      p₀ ∈ Γ ∧ γ₀ 0 = p₀ ∧ IsMinimalPeriodParam (normalField lp.toNormalParams) Γ γ₀ T₀ := by
    rcases hΓ with ⟨g, T, hT, hode, hper, rfl, hne⟩
    obtain ⟨γ₀, T₀, h0, hm⟩ := exists_isMinimalPeriodParam ⟨g, T, hT, hode, hper, rfl, hne⟩ (g 0) ⟨0, rfl⟩
    exact ⟨γ₀, T₀, g 0, ⟨0, rfl⟩, h0, hm⟩
  let T_L₀ : ℝ := T₀ / lp.δ
  have hTL₀ : 0 < T_L₀ := div_pos hmin.1 lp.hδ_pos
  let w₀ : ℝ → ℝ × ℝ := fun r => lp.toLienard (γ₀ (lp.δ * r))
  have hw₀_cont : Continuous fun r => (w₀ r).1 :=
    continuous_fst.comp (continuous_iff_continuousAt.2 fun r =>
      (lp.hasDerivAt_toLienard_of_ode (hside _ (hmin.2.2.2.1 ▸ ⟨lp.δ * r, rfl⟩)) (hmin.2.1 _)).continuousAt)
  obtain ⟨r_min, hr_min_mem, hr_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hTL₀.le⟩ hw₀_cont.continuousOn
  obtain ⟨r_max, hr_max_mem, hr_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hTL₀.le⟩ hw₀_cont.continuousOn
  have hw₀_per : ∀ r, w₀ (r + T_L₀) = w₀ r := fun r => by
    dsimp [w₀, T_L₀]
    rw [show lp.δ * (r + T₀ / lp.δ) = lp.δ * r + T₀ by field_simp [lp.hδ_pos.ne'], hmin.2.2.1]
  have hper_z : Function.Periodic (fun r => (w₀ r).1) T_L₀ := fun r => congrArg Prod.fst (hw₀_per r)
  have hm_all : ∀ r, (w₀ r_min).1 ≤ (w₀ r).1 := fun r => by
    obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ico hTL₀ r 0
    have heq : (w₀ (r + k • T_L₀)).1 = (w₀ r).1 := hper_z.zsmul k r
    rw [← heq]; exact hr_min ⟨hk.1, by linarith [hk.2]⟩
  have hn_all : ∀ r, (w₀ r).1 ≤ (w₀ r_max).1 := fun r => by
    obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ico hTL₀ r 0
    have heq : (w₀ (r + k • T_L₀)).1 = (w₀ r).1 := hper_z.zsmul k r
    rw [← heq]; exact hr_max ⟨hk.1, by linarith [hk.2]⟩
  let m : ℝ := (w₀ r_min).1
  let n : ℝ := (w₀ r_max).1
  have hm_pos : 0 < m := lp.toLienard_pos (hside _ (hmin.2.2.2.1 ▸ ⟨lp.δ * r_min, rfl⟩))
  -- Shift `γ` to start at `r_min`
  let γ : ℝ → ℝ × ℝ := fun t => γ₀ (t + lp.δ * r_min)
  let w : ℝ → ℝ × ℝ := fun r => lp.toLienard (γ (lp.δ * r))
  have hw_eq : ∀ r, w r = w₀ (r + r_min) := fun r => by
    dsimp [w, w₀, γ]; ring_nf
  have hγ_ode : ∀ t, HasDerivAt γ (lp.toNormalParams.normalField.eval (γ t)) t := fun t =>
    (hmin.2.1 (t + lp.δ * r_min)).comp_add_const t (lp.δ * r_min)
  have hγ_range : Γ = Set.range γ := by
    rw [hmin.2.2.2.1]
    ext p; constructor
    · rintro ⟨t, rfl⟩; exact ⟨t - lp.δ * r_min, by dsimp [γ]; ring_nf⟩
    · rintro ⟨t, rfl⟩; exact ⟨t + lp.δ * r_min, rfl⟩
  have hw_ode : ∀ τ, HasDerivAt w ((w τ).2, lp.F (w τ).1 + lp.G (w τ).1 * (w τ).2) τ := fun τ =>
    lp.hasDerivAt_toLienard_of_ode (hside _ (hγ_range ▸ ⟨lp.δ * τ, rfl⟩)) (hγ_ode _)
  have hmin_v0 : (w₀ r_min).2 = 0 := by
    have hd : HasDerivAt (fun τ => (w₀ τ).1) (w₀ r_min).2 r_min :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r_min
        (lp.hasDerivAt_toLienard_of_ode (hside _ (hmin.2.2.2.1 ▸ ⟨lp.δ * r_min, rfl⟩)) (hmin.2.1 _))).congr_deriv rfl
    exact IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall hm_all) hd
  have hmax_v0 : (w₀ r_max).2 = 0 := by
    have hd : HasDerivAt (fun τ => (w₀ τ).1) (w₀ r_max).2 r_max :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r_max
        (lp.hasDerivAt_toLienard_of_ode (hside _ (hmin.2.2.2.1 ▸ ⟨lp.δ * r_max, rfl⟩)) (hmin.2.1 _))).congr_deriv rfl
    exact IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hn_all) hd
  have hmn : m < n := by
    by_contra hle
    have hmn_eq : m = n := le_antisymm (hn_all r_min) (not_lt.1 hle)
    have hz_const : ∀ r, (w₀ r).1 = m := fun r => le_antisymm (hmn_eq ▸ hn_all r) (hm_all r)
    have hv_zero : ∀ r, (w₀ r).2 = 0 := fun r => by
      have hd : HasDerivAt (fun τ => (w₀ τ).1) (w₀ r).2 r :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r
          (lp.hasDerivAt_toLienard_of_ode (hside _ (hmin.2.2.2.1 ▸ ⟨lp.δ * r, rfl⟩)) (hmin.2.1 _))).congr_deriv rfl
      have hd0 : HasDerivAt (fun x => (w₀ x).1) 0 r :=
        (hasDerivAt_const r m).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => hz_const x)
      exact hd.unique hd0
    have hγ_const : ∀ t, γ₀ t = γ₀ 0 := fun t => by
      have h1 : lp.toLienard (γ₀ t) = lp.toLienard (γ₀ 0) := by
        ext
        · simpa [w₀, mul_div_cancel₀ _ lp.hδ_pos.ne'] using
            (hz_const (t / lp.δ)).trans (hz_const 0).symm
        · simpa [w₀, mul_div_cancel₀ _ lp.hδ_pos.ne'] using
            (hv_zero (t / lp.δ)).trans (hv_zero 0).symm
      calc γ₀ t = lp.fromLienard (lp.toLienard (γ₀ t)) :=
            (lp.fromLienard_toLienard (hside _ (hmin.2.2.2.1 ▸ ⟨t, rfl⟩))).symm
        _ = lp.fromLienard (lp.toLienard (γ₀ 0)) := by rw [h1]
        _ = γ₀ 0 := lp.fromLienard_toLienard (hside _ (hmin.2.2.2.1 ▸ ⟨0, rfl⟩))
    obtain ⟨t, ht⟩ := hmin.2.2.2.2.1
    exact ht (hγ_const t)
  -- `w r_max' = (n, 0)` for `r_max'` shifted into `(0, T_L₀)`
  obtain ⟨k_sh, hk_sh, _⟩ := existsUnique_add_zsmul_mem_Ico hTL₀ (r_max - r_min) 0
  let t_max := (r_max - r_min) + k_sh • T_L₀
  have ht_max_Ico : t_max ∈ Set.Ico 0 T_L₀ := ⟨hk_sh.1, by linarith [hk_sh.2]⟩
  have hw_tmax : w t_max = (n, 0) := by
    rw [hw_eq]
    have hper_k : Function.Periodic w₀ T_L₀ := hw₀_per
    calc w₀ (t_max + r_min) = w₀ ((r_max - r_min + r_min) + k_sh • T_L₀) := by
          dsimp [t_max]; ring_nf
      _ = w₀ r_max := by simpa using hper_k.zsmul k_sh r_max
      _ = (n, 0) := Prod.ext rfl hmax_v0
  have ht_max_Ioo : t_max ∈ Set.Ioo 0 T_L₀ := by
    refine ⟨lt_of_le_of_ne ht_max_Ico.1 ?_, ht_max_Ico.2⟩
    intro h0
    have h0_eq : w 0 = (m, 0) := by rw [hw_eq, zero_add]; exact Prod.ext rfl hmin_v0
    rw [← h0] at hw_tmax
    have hmn_eq := congrArg Prod.fst (h0_eq.symm.trans hw_tmax)
    exact hmn.ne hmn_eq
  have hF_ne_of_v0 : ∀ r, (w r).2 = 0 → lp.F (w r).1 ≠ 0 := by
    intro r hvr hF0
    have h_eqm : lp.toNormalParams.normalField.eval (γ (lp.δ * r)) = (0, 0) :=
      lp.normalField_eval_eq_zero_of_v_F_zero (hside _ (hγ_range ▸ ⟨lp.δ * r, rfl⟩)) hvr hF0
    have hconst_γ := quadField_ode_unique_univ (γ₂ := fun _ : ℝ => γ (lp.δ * r)) (t₀ := lp.δ * r) hγ_ode
      (fun t => (hasDerivAt_const t (γ (lp.δ * r))).congr_deriv (by ext <;> simp [h_eqm])) rfl
    have heq_m_n : m = n := by
      have hm0 : (w 0).1 = m := by rw [hw_eq, zero_add]
      have hn0 : (w t_max).1 = n := by rw [hw_tmax]
      rw [← hm0, ← hn0]; dsimp [w]; rw [hconst_γ (lp.δ * t_max), hconst_γ (lp.δ * 0)]
    exact hmn.ne heq_m_n
  have hw0 : w 0 = (m, 0) := by
    rw [hw_eq, zero_add]; exact Prod.ext rfl hmin_v0
  have hm_d2 : 0 ≤ lp.F m := by
    -- Second derivative of `z` at local min `0`
    have hz_d : ∀ τ, HasDerivAt (fun r => (w r).1) (w τ).2 τ := fun τ =>
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hw_ode τ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    have hv_d : HasDerivAt (fun τ => (w τ).2) (lp.F m) 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hw_ode 0)).congr_deriv
        (by dsimp; rw [hw0]; simp)
    -- If `lp.F m < 0`, then `(w τ).2 < 0` on `(0, ε)` so `(w τ).1 < m`, contradicting `hm_all`!
    by_contra hlt
    push Not at hlt
    have hneg : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (w τ).2 < 0 := by
      have htend : Tendsto (fun τ => τ⁻¹ * (w τ).2) (𝓝[>] 0) (𝓝 (lp.F m)) :=
        ((hasDerivAt_iff_tendsto_slope.1 hv_d).mono_left
          (nhdsWithin_mono 0 fun _ (hx : _ ∈ Set.Ioi 0) => ne_of_gt hx)).congr
          (fun τ => by simp [slope, smul_eq_mul, hw0])
      filter_upwards [htend (Iio_mem_nhds hlt), self_mem_nhdsWithin] with τ hτ (hτ_pos : 0 < τ)
      have : τ⁻¹ * (w τ).2 < 0 := hτ
      exact neg_of_mul_neg_right this (inv_pos.2 hτ_pos).le
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.1 hneg
    have hdecr : StrictAntiOn (fun τ => (w τ).1) (Set.Icc 0 ε) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (continuous_iff_continuousAt.2 fun r => (hz_d r).continuousAt).continuousOn fun τ hτ => ?_
      rw [interior_Icc] at hτ
      rw [(hz_d τ).deriv]
      exact hε ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ.1]; exact hτ.2, hτ.1⟩
    have hlt_m : (w (ε / 2)).1 < m := by
      have hsub := hdecr (left_mem_Icc.2 hε_pos.le) ⟨by linarith, by linarith⟩ (by linarith : (0 : ℝ) < ε / 2)
      dsimp at hsub; rw [hw0] at hsub; exact hsub
    exact hlt_m.not_ge (by rw [hw_eq]; exact hm_all _)
  have hn_d2 : lp.F n ≤ 0 := by
    have hz_d : ∀ τ, HasDerivAt (fun r => (w r).1) (w τ).2 τ := fun τ =>
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (hw_ode τ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    have hv_d : HasDerivAt (fun τ => (w τ).2) (lp.F n) t_max :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t_max (hw_ode t_max)).congr_deriv
        (by dsimp; rw [hw_tmax]; simp)
    by_contra hgt
    push Not at hgt
    have hpos : ∀ᶠ τ in 𝓝[>] t_max, 0 < (w τ).2 := by
      have htend : Tendsto (fun τ => (τ - t_max)⁻¹ * (w τ).2) (𝓝[>] t_max) (𝓝 (lp.F n)) :=
        ((hasDerivAt_iff_tendsto_slope.1 hv_d).mono_left
          (nhdsWithin_mono t_max fun _ (hx : _ ∈ Set.Ioi t_max) => ne_of_gt hx)).congr
          (fun τ => by simp [slope, smul_eq_mul, hw_tmax])
      filter_upwards [htend (Ioi_mem_nhds hgt), self_mem_nhdsWithin] with τ hτ (hτ_gt : t_max < τ)
      have : 0 < (τ - t_max)⁻¹ * (w τ).2 := hτ
      exact pos_of_mul_pos_right this (inv_pos.2 (sub_pos.2 hτ_gt)).le
    obtain ⟨δ_n, hδ_n_pos, hδ_n⟩ := Metric.mem_nhdsWithin_iff.1 hpos
    have hincr : StrictMonoOn (fun τ => (w τ).1) (Set.Icc t_max (t_max + δ_n / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuous_iff_continuousAt.2 fun r => (hz_d r).continuousAt).continuousOn fun τ hτ => ?_
      rw [interior_Icc] at hτ
      rw [(hz_d τ).deriv]
      exact hδ_n ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hτ.1)]; linarith [hτ.2], hτ.1⟩
    have hgt_n : n < (w (t_max + δ_n / 4)).1 := by
      have hpt1 : t_max ∈ Set.Icc t_max (t_max + δ_n / 2) := left_mem_Icc.2 (by linarith)
      have hpt2 : t_max + δ_n / 4 ∈ Set.Icc t_max (t_max + δ_n / 2) := ⟨by linarith, by linarith⟩
      have hsub := hincr hpt1 hpt2 (by linarith)
      dsimp at hsub; rw [hw_tmax] at hsub; exact hsub
    exact hgt_n.not_ge (by rw [hw_eq]; exact hn_all _)
  have hFm_pos : 0 < lp.F m := lt_of_le_of_ne hm_d2 (Ne.symm fun h => hF_ne_of_v0 0 (by rw [hw0]) (by rw [hw0]; exact h))
  have hFn_neg : lp.F n < 0 := lt_of_le_of_ne hn_d2 (fun h => hF_ne_of_v0 t_max (by rw [hw_tmax]) (by rw [hw_tmax]; exact h))
  refine ⟨γ, T_L₀, m, n, hm_pos, hmn, hTL₀, hw_ode,
    (fun r => by show w (r + T_L₀) = w r; rw [hw_eq, hw_eq, add_right_comm, hw₀_per]),
    hγ_range, (by simpa [w] using hw0),
    fun r => ⟨by simpa [w, hw_eq] using hm_all _, by simpa [w, hw_eq] using hn_all _⟩,
    ⟨t_max, ht_max_Ioo, by simpa [w] using hw_tmax⟩, ?_, hFm_pos, hFn_neg⟩
  intro T' hT' hper_T'
  have hγ_per_T' : ∀ t, γ₀ (t + lp.δ * T') = γ₀ t := fun t => by
    have h1 := hper_T' (t / lp.δ - r_min)
    have hpt1 := congrArg lp.fromLienard h1
    have heq_a : lp.δ * ((t / lp.δ - r_min) + T') + lp.δ * r_min = t + lp.δ * T' := by
      field_simp [lp.hδ_pos.ne']; ring
    have heq_b : lp.δ * (t / lp.δ - r_min) + lp.δ * r_min = t := by
      field_simp [lp.hδ_pos.ne']; ring
    have hfl_a : lp.fromLienard (lp.toLienard (γ (lp.δ * ((t / lp.δ - r_min) + T')))) =
        γ (lp.δ * ((t / lp.δ - r_min) + T')) :=
      lp.fromLienard_toLienard (hside _ (hγ_range ▸ ⟨_, rfl⟩))
    have hfl_b : lp.fromLienard (lp.toLienard (γ (lp.δ * (t / lp.δ - r_min)))) =
        γ (lp.δ * (t / lp.δ - r_min)) :=
      lp.fromLienard_toLienard (hside _ (hγ_range ▸ ⟨_, rfl⟩))
    rw [hfl_a, hfl_b] at hpt1
    dsimp [γ] at hpt1
    rwa [heq_a, heq_b] at hpt1
  have hle := hmin.2.2.2.2.2 (lp.δ * T') (mul_pos lp.hδ_pos hT') hγ_per_T'
  dsimp [T_L₀]
  exact (div_le_iff₀ lp.hδ_pos).2 (by linarith)

/-- Unavailable side `s = -1` (when `0 < c₀`, or `c₀ = 0 ∧ 0 ≤ p.c`) has `U > 0` past `L` and
consequently admits NO periodic orbits in a neighborhood of `⟨2, 1, b₀, c₀, 0, 0, 0⟩`. -/
theorem unavailable_side_no_periodicOrbit (b₀ c₀ : ℝ) (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) :
    ∃ r > (0 : ℝ), ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
      (0 < c₀ ∨ (c₀ = 0 ∧ 0 ≤ p.c)) →
      ∀ Γ, IsPeriodicOrbit (normalField p) Γ → ¬ (∀ q ∈ Γ, q.1 < 0) := by
  let b_min : ℝ := if 0 < c₀ then min (-b₀ / 2) 1 else 1
  have hb_min : 0 < b_min := by
    dsimp [b_min]
    split_ifs with hc
    · rcases hval with hlt | ⟨h0, _⟩ | ⟨_, hb_neg, _⟩
      · linarith
      · linarith
      · exact lt_min (by linarith) one_pos
    · exact one_pos
  let scale : ℝ := |b₀| + |c₀| + 1
  have hscale : 1 ≤ scale := by dsimp [scale]; linarith [abs_nonneg b₀, abs_nonneg c₀]
  let r : ℝ := min (1 / (128 * scale)) (min (b_min / 4) (if 0 < c₀ then c₀ / 4 else 1))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by split_ifs with h <;> linarith))
  refine ⟨r, hr, fun p hp hcond Γ hΓ hside => ?_⟩
  have hcomp := NormalParams.norm_components_le (p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩)
  have hdist : ‖p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩‖ < r := by simpa [dist_eq_norm] using hp
  have hk_lt : |p.k - 2| < r := (hcomp.1).trans_lt hdist
  have hρ_lt : |p.ρ - 1| < r := (hcomp.2.1).trans_lt hdist
  have hb_lt : |p.b - b₀| < r := (hcomp.2.2.1).trans_lt hdist
  have hc_lt : |p.c - c₀| < r := (hcomp.2.2.2.1).trans_lt hdist
  have hd_lt : |p.d| < r := by simpa using (hcomp.2.2.2.2.1).trans_lt hdist
  have hα_lt : |p.α| < r := by simpa using (hcomp.2.2.2.2.2.1).trans_lt hdist
  have hβ_lt : |p.β| < r := by simpa using (hcomp.2.2.2.2.2.2).trans_lt hdist
  have hr_sc : r ≤ 1 / (128 * scale) := min_le_left _ _
  have hr1 : r ≤ 1 / 128 := hr_sc.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  have hr2 : r ≤ b_min / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hk_pos : 0 < p.k := by linarith [(abs_lt.1 hk_lt).1, hr1]
  have h_not_dist : ¬ ((-1 : ℝ) = -1 ∧ c₀ = 0 ∧ p.c < 0) := by
    rintro ⟨_, h0, hcneg⟩
    rcases hcond with hgt | ⟨_, hge⟩
    · exact hgt.ne' h0
    · exact hge.not_gt hcneg
  let lp : LienardParams := wellLienard c₀ (-1) (Or.inr rfl) p hk_pos
  have hσ1 : lp.σ = 1 := wellLienard_sigma_fin h_not_dist
  have hR_bound : |lp.R - 1| ≤ 1 / 8 := by
    have hR_eq : lp.R - 1 = (p.ρ - 1) - p.β * p.d := by dsimp [LienardParams.R, lp, wellLienard]; ring
    rw [hR_eq]
    have hbd : |p.β * p.d| ≤ r ^ 2 := by rw [abs_mul]; nlinarith [hβ_lt, hd_lt, abs_nonneg p.β, abs_nonneg p.d]
    have h1 : |p.ρ - 1 - p.β * p.d| ≤ |p.ρ - 1| + |p.β * p.d| := abs_sub _ _
    nlinarith [hρ_lt, hbd, hr1]
  have hb_s_bd : |lp.b_s * (|lp.d|)| ≤ 1 / 64 := by
    have hb_bd : |lp.b_s| ≤ scale := by
      dsimp [LienardParams.b_s, lp, wellLienard]
      rw [neg_one_mul, abs_neg]
      calc |p.b| ≤ |b₀| + |p.b - b₀| := by simpa using abs_add_le b₀ (p.b - b₀)
        _ ≤ |b₀| + 1 := by linarith [hb_lt, hr1]
        _ ≤ scale := by dsimp [scale]; linarith [abs_nonneg c₀]
    rw [abs_mul, abs_abs]
    calc |lp.b_s| * |p.d| ≤ scale * (1 / (128 * scale)) :=
          mul_le_mul hb_bd (hd_lt.le.trans hr_sc) (abs_nonneg _) (by positivity)
      _ = 1 / 128 := by field_simp [show scale ≠ 0 by linarith]
      _ ≤ 1 / 64 := by norm_num
  have hc_d2_bd : |lp.c * lp.d ^ 2| ≤ 1 / 128 := by
    have hc_bd : |p.c| ≤ scale := by
      calc |p.c| ≤ |c₀| + |p.c - c₀| := by simpa using abs_add_le c₀ (p.c - c₀)
        _ ≤ |c₀| + 1 := by linarith [hc_lt, hr1]
        _ ≤ scale := by dsimp [scale]; linarith [abs_nonneg b₀]
    rw [abs_mul, abs_pow]
    have hd2 : |p.d| ^ 2 ≤ 1 / (128 * scale) := by
      have h1 : |p.d| ≤ 1 / (128 * scale) := hd_lt.le.trans hr_sc
      have h2 : |p.d| ≤ 1 := h1.trans (div_le_one_of_le₀ (by linarith) (by positivity))
      nlinarith [abs_nonneg p.d]
    change |p.c| * |p.d| ^ 2 ≤ 1 / 128
    calc |p.c| * |p.d| ^ 2 ≤ scale * (1 / (128 * scale)) :=
          mul_le_mul hc_bd hd2 (sq_nonneg _) (by positivity)
      _ = 1 / 128 := by field_simp [show scale ≠ 0 by linarith]
  have hα_bd : |lp.α| ≤ 1 / 16 := hα_lt.le.trans (hr1.trans (by norm_num))
  obtain ⟨L, hL_0, hL_n0, hU_neg, hU_pos_loc⟩ :=
    lp.exists_small_root_L hR_bound hb_s_bd hc_d2_bd hα_bd
  -- Also `-p.b > 0` and `0 ≤ p.c`!
  have hnegb_pos : 0 < -p.b := by
    rcases hcond with hc0_pos | ⟨hc0_0, _⟩
    · have hb_neg_lim : b₀ < 0 := by
        rcases hval with hlt | ⟨h0, _⟩ | ⟨_, hb, _⟩ <;> linarith
      have hb_min_le : b_min ≤ -b₀ / 2 := by dsimp [b_min]; rw [if_pos hc0_pos]; exact min_le_left _ _
      have : p.b - b₀ < -b₀ / 4 := (abs_lt.1 hb_lt).2.trans_le (by linarith)
      linarith
    · rw [hc0_eq hc0_0] at hb_lt
      linarith [(abs_lt.1 hb_lt).2, hr1]
  have hc_pos : 0 ≤ p.c := by
    rcases hcond with hc0_pos | ⟨_, hge⟩
    · have hr3 : r ≤ c₀ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (by rw [if_pos hc0_pos]))
      linarith [(abs_lt.1 hc_lt).1]
    · exact hge
  -- Therefore `0 < lp.U q` for ALL `L < q`!
  have hU_pos_all : ∀ q > L, 0 < lp.U q := by
    intro q hq
    rcases le_or_gt q (2 * lp.σ * |lp.d|) with hle | hgt
    · exact hU_pos_loc q ⟨hq, hle⟩
    · have hq_pos : 0 < q := by
        have : 0 ≤ 2 * lp.σ * |lp.d| := by positivity
        linarith
      have hq_ge : 2 * |lp.d| < q := by rwa [hσ1, mul_one] at hgt
      have hquart := lp.U_eq_quartic hq_pos
      rw [hσ1, one_mul] at hquart
      have hR_lo : 7 / 8 ≤ lp.R := by linarith [(abs_le.1 hR_bound).1]
      have hquad1 : 0 ≤ lp.R / 2 * q ^ 2 + lp.α * lp.d * q - lp.d ^ 2 := by
        have h_abs : |lp.d| * q ≤ q ^ 2 / 2 :=
          calc |lp.d| * q ≤ (q / 2) * q := mul_le_mul_of_nonneg_right (by linarith) hq_pos.le
            _ = q ^ 2 / 2 := by ring
        have h1 : -(q ^ 2 / 32) ≤ lp.α * lp.d * q := by
          have h_le1 : -(lp.α * lp.d * q) ≤ |lp.α| * |lp.d| * q := by
            calc -(lp.α * lp.d * q) ≤ |lp.α * lp.d * q| := neg_le_abs _
              _ = |lp.α| * |lp.d| * |q| := by rw [abs_mul, abs_mul]
              _ = |lp.α| * |lp.d| * q := by rw [abs_of_pos hq_pos]
          have h_le2 : |lp.α| * |lp.d| * q ≤ (1 / 16) * (|lp.d| * q) := by
            have h0 : |lp.α| * |lp.d| ≤ (1 / 16) * |lp.d| := mul_le_mul_of_nonneg_right hα_bd (abs_nonneg _)
            calc |lp.α| * |lp.d| * q ≤ ((1 / 16) * |lp.d|) * q := mul_le_mul_of_nonneg_right h0 hq_pos.le
              _ = (1 / 16) * (|lp.d| * q) := by ring
          linarith
        have h2 : lp.d ^ 2 ≤ q ^ 2 / 4 :=
          calc lp.d ^ 2 = |lp.d| * |lp.d| := by rw [← sq_abs lp.d, sq]
            _ ≤ (q / 2) * (q / 2) := mul_le_mul (by linarith) (by linarith) (abs_nonneg _) (by positivity)
            _ = q ^ 2 / 4 := by ring
        have hR_q2 : (7 / 16) * q ^ 2 ≤ lp.R / 2 * q ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg q)
        linarith [sq_nonneg q]
      have hquad2 : 0 < lp.c * q ^ 2 + (-p.b) * q + lp.R / 2 := by
        have hcq : 0 ≤ lp.c * q ^ 2 := mul_nonneg hc_pos (sq_nonneg q)
        have hbq : 0 ≤ (-p.b) * q := mul_nonneg hnegb_pos.le hq_pos.le
        linarith
      have hfac : lp.c * q ^ 4 + (-1) * p.b * q ^ 3 + lp.R * q ^ 2 - (-1) * lp.α * lp.d * q - lp.d ^ 2 =
          (lp.R / 2 * q ^ 2 + lp.α * lp.d * q - lp.d ^ 2) +
          q ^ 2 * (lp.c * q ^ 2 + (-p.b) * q + lp.R / 2) := by
        ring
      have hq2U_pos : 0 < q ^ 2 * lp.U q := by
        rw [hquart, one_mul]
        have hs1 : lp.s = -1 := rfl
        have hb1 : lp.b = p.b := rfl
        rw [hs1, hb1, hfac]
        have hprod : 0 < q ^ 2 * (lp.c * q ^ 2 + (-p.b) * q + lp.R / 2) :=
          mul_pos (sq_pos_of_pos hq_pos) hquad2
        linarith
      exact pos_of_mul_pos_right hq2U_pos (sq_nonneg q)
  have hside_s : ∀ q ∈ Γ, 0 < lp.s * q.1 := fun q hq => by
    dsimp [lp, wellLienard]; linarith [hside q hq]
  obtain ⟨_, _, m, n, hm_pos, hmn, _, _, _, _, _, _, _, _, hFm_pos, hFn_neg⟩ :=
    lp.periodicOrbit_F_turns hΓ hside_s
  have hm_U : 0 < lp.U (m ^ lp.k) := pos_of_mul_pos_right (by simpa [LienardParams.F] using hFm_pos) hm_pos.le
  have hn_U : lp.U (n ^ lp.k) < 0 := neg_of_mul_neg_right (by simpa [LienardParams.F] using hFn_neg)
    (by linarith : (0 : ℝ) ≤ n)
  have hm_pow_gt : L < m ^ lp.k := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact (hU_neg _ ⟨Real.rpow_pos_of_pos hm_pos _, hlt⟩).not_gt hm_U
    · by_cases hd0 : lp.d = 0
      · have hL0 := hL_0 hd0
        rw [hL0] at heq
        exact (Real.rpow_pos_of_pos hm_pos lp.k).ne' heq
      · exact (hL_n0 hd0).2.2.not_gt (heq ▸ hm_U)
  have hn_pow_gt : L < n ^ lp.k := hm_pow_gt.trans (Real.rpow_lt_rpow hm_pos.le hmn lp.hk_pos)
  exact hn_U.not_gt (hU_pos_all _ hn_pow_gt)

/-! ### Limiting Potential `V₀`, Center `p_lim`, Saddle `ζ_lim`, and `WellRootData` -/

/-- Limiting potential `V₀` in the finite well (`s = 1`, or `s = -1 ∧ c₀ < 0`) vs distant well (`s = -1, c₀ = 0, c < 0`). -/
noncomputable def wellV0 (b₀ c₀ s c : ℝ) (q : ℝ) : ℝ :=
  if s = -1 ∧ c₀ = 0 ∧ c < 0 then -q ^ 2 + q ^ 3 / 3 else -q * baseF (s * b₀) c₀ q

/-- Limiting center coordinate `p_lim` (`p` in `eq:pot`). -/
noncomputable def wellPlim (b₀ c₀ s c : ℝ) : ℝ :=
  if s = -1 ∧ c₀ = 0 ∧ c < 0 then 2 else baseCenterX (s * b₀) c₀

/-- Limiting saddle zero `ζ_lim` (`ζ` in `eq:pot`). -/
noncomputable def wellZlim (b₀ c₀ s c : ℝ) : ℝ :=
  if s = -1 ∧ c₀ = 0 ∧ c < 0 then 3 else baseFirstRoot (s * b₀) c₀

lemma validBaseParams_mul_side {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ (s = -1 ∧ 0 < c₀)) (hnot0 : ¬ (s = -1 ∧ c₀ = 0)) :
    ValidBaseParams (s * b₀) c₀ := by
  rcases hs with rfl | rfl
  · simpa using hval
  · rcases hval with hc_neg | ⟨hc0, _⟩ | ⟨hc_pos, _⟩
    · exact Or.inl hc_neg
    · exact absurd ⟨rfl, hc0⟩ hnot0
    · exact absurd ⟨rfl, hc_pos⟩ havail

/-- Well-definedness and basic monotonicity of `wellV0`, `wellPlim`, `wellZlim`. -/
lemma well_limit_props {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    0 < wellPlim b₀ c₀ s c ∧
    wellPlim b₀ c₀ s c < wellZlim b₀ c₀ s c ∧
    wellV0 b₀ c₀ s c (wellPlim b₀ c₀ s c) < 0 ∧
    wellV0 b₀ c₀ s c (wellZlim b₀ c₀ s c) = 0 ∧
    (∃ q_stop : ℝ, wellZlim b₀ c₀ s c < q_stop ∧ 0 < wellV0 b₀ c₀ s c q_stop ∧
      (∀ q ∈ Set.Icc (wellPlim b₀ c₀ s c) q_stop,
        0 ≤ -deriv (wellV0 b₀ c₀ s c) q → q = wellPlim b₀ c₀ s c)) := by
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · refine ⟨by simp [wellPlim, hdist], by simp [wellPlim, wellZlim, hdist]; norm_num,
      by simp [wellV0, wellPlim, hdist]; norm_num,
      by simp [wellV0, wellZlim, hdist]; norm_num,
      7 / 2, by simp [wellZlim, hdist]; norm_num,
      by simp [wellV0, hdist]; norm_num, ?_⟩
    intro q hq hder
    have hV_deriv : HasDerivAt (wellV0 b₀ c₀ s c) (-2 * q + q ^ 2) q := by
      have : wellV0 b₀ c₀ s c = fun x => -x ^ 2 + x ^ 3 / 3 := funext fun x => if_pos hdist
      rw [this]
      have h1 := (hasDerivAt_pow 2 q).neg
      have h2 := (hasDerivAt_pow 3 q).div_const 3
      convert h1.add h2 using 1; ring
    rw [hV_deriv.deriv] at hder
    simp [wellPlim, hdist] at hq ⊢
    nlinarith [hq.1, hq.2]
  · have hnot_pos : ¬ (s = -1 ∧ 0 < c₀) := fun h => havail ⟨h.1, Or.inl h.2⟩
    have hnot0 : ¬ (s = -1 ∧ c₀ = 0) := by
      rintro ⟨rfl, rfl⟩
      rcases lt_or_ge c 0 with hlt | hge
      · exact hdist ⟨rfl, rfl, hlt⟩
      · exact havail ⟨rfl, Or.inr ⟨rfl, hge⟩⟩
    have hv_s := validBaseParams_mul_side hval hs hnot_pos hnot0
    have hp_pos := baseCenterX_pos hv_s
    have hp_lt_ζ := baseCenterX_lt_baseFirstRoot hv_s
    have hV_eq : wellV0 b₀ c₀ s c = fun q => -q * baseF (s * b₀) c₀ q :=
      funext fun q => if_neg hdist
    have hp_eq : wellPlim b₀ c₀ s c = baseCenterX (s * b₀) c₀ := if_neg hdist
    have hζ_eq : wellZlim b₀ c₀ s c = baseFirstRoot (s * b₀) c₀ := if_neg hdist
    have hV_deriv : ∀ q, HasDerivAt (wellV0 b₀ c₀ s c) (-(1 + (s * b₀) * q + c₀ * q ^ 2)) q := fun q => by
      rw [hV_eq, show (fun x => -x * baseF (s * b₀) c₀ x) = fun x => -(x * baseF (s * b₀) c₀ x) from
        funext fun _ => by ring]
      convert (hasDerivAt_x_mul_baseF (s * b₀) c₀ q).neg using 1
    refine ⟨hp_eq ▸ hp_pos, hp_eq ▸ hζ_eq ▸ hp_lt_ζ, ?_, ?_, ?_⟩
    · rw [hV_eq, hp_eq]
      have hpos := baseCenterVal_pos hv_s
      dsimp [baseCenterVal] at hpos; dsimp only; linarith
    · rw [hV_eq, hζ_eq]; dsimp only; rw [baseF_baseFirstRoot hv_s, mul_zero]
    · by_cases hc_pos : 0 < c₀
      · have hs1 : s = 1 := hs.resolve_right (fun h => hnot_pos ⟨h, hc_pos⟩)
        subst hs1
        simp only [one_mul] at hv_s hp_pos hp_lt_ζ hV_eq hp_eq hζ_eq hV_deriv ⊢
        have hb_neg : b₀ < 0 := by
          rcases hv_s with hlt | ⟨h0, _⟩ | ⟨_, hb, _⟩ <;> linarith
        have hdisc : 0 < b₀ ^ 2 - 4 * c₀ := by
          rcases hv_s with hlt | ⟨h0, _⟩ | ⟨_, _, h16⟩
          · linarith
          · linarith
          · nlinarith
        let r_lim : ℝ := (-b₀ + Real.sqrt (b₀ ^ 2 - 4 * c₀)) / (2 * c₀)
        have hr_quad : 1 + b₀ * r_lim + c₀ * r_lim ^ 2 = 0 := by
          have hsq : Real.sqrt (b₀ ^ 2 - 4 * c₀) ^ 2 = b₀ ^ 2 - 4 * c₀ := Real.sq_sqrt hdisc.le
          dsimp [r_lim]; field_simp [hc_pos.ne']; linarith
        have hζ_pos := baseFirstRoot_pos hv_s
        have hζ_der_neg : 1 + b₀ * baseFirstRoot b₀ c₀ + c₀ * baseFirstRoot b₀ c₀ ^ 2 < 0 := by
          have h1 : baseFirstRoot b₀ c₀ * deriv (baseF b₀ c₀) (baseFirstRoot b₀ c₀) =
              1 + b₀ * baseFirstRoot b₀ c₀ + c₀ * baseFirstRoot b₀ c₀ ^ 2 := by
            have hz := baseF_baseFirstRoot hv_s
            rw [deriv_baseF]; dsimp [baseF] at hz ⊢; linarith
          rw [← h1]
          exact mul_neg_of_pos_of_neg hζ_pos (deriv_baseF_baseFirstRoot_neg hv_s)
        have hr_gt_ζ : baseFirstRoot b₀ c₀ < r_lim := by
          have hp_r : baseCenterX b₀ c₀ < r_lim := by
            have hp_def : baseCenterX b₀ c₀ = (b₀ + Real.sqrt (b₀ ^ 2 - 4 * c₀)) / (-2 * c₀) := by
              unfold baseCenterX; rw [if_neg hc_pos.ne']
            rw [hp_def]
            have h1 : (b₀ + Real.sqrt (b₀ ^ 2 - 4 * c₀)) / (-2 * c₀) =
                (-b₀ - Real.sqrt (b₀ ^ 2 - 4 * c₀)) / (2 * c₀) := by field_simp [hc_pos.ne']; ring
            rw [h1, div_lt_div_iff_of_pos_right (by positivity)]
            linarith [Real.sqrt_pos.2 hdisc]
          by_contra hle
          push Not at hle
          -- On `[baseCenterX, r_lim]`, `1 + b₀ q + c₀ q^2 = c₀ (q - p_lim)(q - r_lim) ≤ 0`!
          --Wait: at `q = ζ`, if `r_lim ≤ ζ`: since `ζ > p_lim`, `r_lim ≤ ζ` means `1 + b₀ ζ + c₀ ζ^2 ≥ 0`!
          have hfac : 1 + b₀ * baseFirstRoot b₀ c₀ + c₀ * baseFirstRoot b₀ c₀ ^ 2 =
              c₀ * (baseFirstRoot b₀ c₀ - baseCenterX b₀ c₀) * (baseFirstRoot b₀ c₀ - r_lim) := by
            have hp_eq0 := baseCenterX_eq hv_s
            have hp_sum : baseCenterX b₀ c₀ + r_lim = -b₀ / c₀ := by
              have hp_def : baseCenterX b₀ c₀ = (-b₀ - Real.sqrt (b₀ ^ 2 - 4 * c₀)) / (2 * c₀) := by
                unfold baseCenterX; rw [if_neg hc_pos.ne']; field_simp [hc_pos.ne']; ring
              rw [hp_def]; dsimp [r_lim]; field_simp [hc_pos.ne']; ring
            have hp_prod : baseCenterX b₀ c₀ * r_lim = 1 / c₀ := by
              have hp_def : baseCenterX b₀ c₀ = (-b₀ - Real.sqrt (b₀ ^ 2 - 4 * c₀)) / (2 * c₀) := by
                unfold baseCenterX; rw [if_neg hc_pos.ne']; field_simp [hc_pos.ne']; ring
              rw [hp_def]; dsimp [r_lim]
              have hsq : Real.sqrt (b₀ ^ 2 - 4 * c₀) ^ 2 = b₀ ^ 2 - 4 * c₀ := Real.sq_sqrt hdisc.le
              field_simp [hc_pos.ne']; linarith
            calc 1 + b₀ * baseFirstRoot b₀ c₀ + c₀ * baseFirstRoot b₀ c₀ ^ 2
                = c₀ * (baseFirstRoot b₀ c₀ ^ 2 - (-b₀ / c₀) * baseFirstRoot b₀ c₀ + (1 / c₀)) := by
                    field_simp [hc_pos.ne']; ring
              _ = c₀ * (baseFirstRoot b₀ c₀ - baseCenterX b₀ c₀) * (baseFirstRoot b₀ c₀ - r_lim) := by
                    rw [← hp_sum, ← hp_prod]; ring
          have hnonneg : 0 ≤ c₀ * (baseFirstRoot b₀ c₀ - baseCenterX b₀ c₀) * (baseFirstRoot b₀ c₀ - r_lim) :=
            mul_nonneg (mul_nonneg hc_pos.le (sub_nonneg.2 hp_lt_ζ.le)) (sub_nonneg.2 hle)
          linarith
        let q_stop : ℝ := (baseFirstRoot b₀ c₀ + r_lim) / 2
        have hq_stop_gt : baseFirstRoot b₀ c₀ < q_stop := by dsimp [q_stop]; linarith
        have hq_stop_lt : q_stop < r_lim := by dsimp [q_stop]; linarith
        have hq_neg_on : ∀ q ∈ Set.Ioo (baseCenterX b₀ c₀) r_lim, 1 + b₀ * q + c₀ * q ^ 2 < 0 := by
          intro q hq
          have hp_sum : baseCenterX b₀ c₀ + r_lim = -b₀ / c₀ := by
            have hp_def : baseCenterX b₀ c₀ = (-b₀ - Real.sqrt (b₀ ^ 2 - 4 * c₀)) / (2 * c₀) := by
              unfold baseCenterX; rw [if_neg hc_pos.ne']; field_simp [hc_pos.ne']; ring
            rw [hp_def]; dsimp [r_lim]; field_simp [hc_pos.ne']; ring
          have hp_prod : baseCenterX b₀ c₀ * r_lim = 1 / c₀ := by
            have hp_def : baseCenterX b₀ c₀ = (-b₀ - Real.sqrt (b₀ ^ 2 - 4 * c₀)) / (2 * c₀) := by
              unfold baseCenterX; rw [if_neg hc_pos.ne']; field_simp [hc_pos.ne']; ring
            rw [hp_def]; dsimp [r_lim]
            have hsq : Real.sqrt (b₀ ^ 2 - 4 * c₀) ^ 2 = b₀ ^ 2 - 4 * c₀ := Real.sq_sqrt hdisc.le
            field_simp [hc_pos.ne']; linarith
          have hfac : 1 + b₀ * q + c₀ * q ^ 2 = c₀ * (q - baseCenterX b₀ c₀) * (q - r_lim) := by
            calc 1 + b₀ * q + c₀ * q ^ 2
                = c₀ * (q ^ 2 - (-b₀ / c₀) * q + (1 / c₀)) := by field_simp [hc_pos.ne']; ring
              _ = c₀ * (q - baseCenterX b₀ c₀) * (q - r_lim) := by rw [← hp_sum, ← hp_prod]; ring
          rw [hfac]
          exact mul_neg_of_pos_of_neg (mul_pos hc_pos (sub_pos.2 hq.1)) (sub_neg.2 hq.2)
        have hV_incr : StrictMonoOn (wellV0 b₀ c₀ 1 c) (Set.Icc (baseFirstRoot b₀ c₀) q_stop) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by rw [hV_eq]; unfold baseF; fun_prop) fun q hq => ?_
          rw [interior_Icc] at hq
          rw [(hV_deriv q).deriv]
          exact neg_pos.2 (hq_neg_on q ⟨hp_lt_ζ.trans hq.1, hq.2.trans hq_stop_lt⟩)
        have hV_pos : 0 < wellV0 b₀ c₀ 1 c q_stop := by
          have hz0 : wellV0 b₀ c₀ 1 c (baseFirstRoot b₀ c₀) = 0 := by
            rw [hV_eq]; simp [baseF_baseFirstRoot hv_s]
          rw [← hz0]
          exact hV_incr (left_mem_Icc.2 hq_stop_gt.le) (right_mem_Icc.2 hq_stop_gt.le) hq_stop_gt
        refine ⟨q_stop, hζ_eq ▸ hq_stop_gt, hV_pos, fun q hq hder => ?_⟩
        rw [hp_eq] at hq ⊢
        by_contra hne
        have hgt : baseCenterX b₀ c₀ < q := lt_of_le_of_ne hq.1 (Ne.symm hne)
        have hlt_r : q < r_lim := hq.2.trans_lt hq_stop_lt
        rw [(hV_deriv q).deriv, neg_neg] at hder
        exact not_lt_of_ge hder (hq_neg_on q ⟨hgt, hlt_r⟩)
      · have hc_le : c₀ ≤ 0 := not_lt.1 hc_pos
        let q_stop : ℝ := wellZlim b₀ c₀ s c + 1
        have hq_stop_gt : wellZlim b₀ c₀ s c < q_stop := by dsimp [q_stop]; linarith
        have hneg_all : ∀ q > wellPlim b₀ c₀ s c, 1 + (s * b₀) * q + c₀ * q ^ 2 < 0 := by
          intro q hq
          rw [hp_eq] at hq
          have hp_eq0 := baseCenterX_eq hv_s
          rcases eq_or_lt_of_le hc_le with rfl | hc_neg
          · have hb_neg : s * b₀ < 0 := by
              rcases hv_s with hlt | ⟨_, hb⟩ | ⟨hgt, _⟩ <;> [linarith; exact hb; linarith]
            nlinarith [hq, hp_eq0]
          · have hq_sub : 0 < q - baseCenterX (s * b₀) c₀ := sub_pos.2 hq
            -- Factor `(1 + s b₀ q + c₀ q^2) - (1 + s b₀ p + c₀ p^2) = (q - p)(s b₀ + c₀ (q + p))`
            have hfac : 1 + (s * b₀) * q + c₀ * q ^ 2 =
                (q - baseCenterX (s * b₀) c₀) * ((s * b₀) + c₀ * (q + baseCenterX (s * b₀) c₀)) := by
              linarith [hp_eq0, show (q - baseCenterX (s * b₀) c₀) * ((s * b₀) + c₀ * (q + baseCenterX (s * b₀) c₀)) =
                (s * b₀ * q + c₀ * q ^ 2) - (s * b₀ * baseCenterX (s * b₀) c₀ + c₀ * baseCenterX (s * b₀) c₀ ^ 2) by ring]
            have hsum_neg : (s * b₀) + 2 * c₀ * baseCenterX (s * b₀) c₀ < 0 := by
              have hdef : baseCenterX (s * b₀) c₀ =
                  ((s * b₀) + Real.sqrt ((s * b₀) ^ 2 - 4 * c₀)) / (-2 * c₀) := by
                unfold baseCenterX; rw [if_neg hc_neg.ne]
              rw [hdef]
              have hsum_eq : 2 * c₀ * (((s * b₀) + Real.sqrt ((s * b₀) ^ 2 - 4 * c₀)) / (-2 * c₀)) =
                  -((s * b₀) + Real.sqrt ((s * b₀) ^ 2 - 4 * c₀)) := by
                rw [show 2 * c₀ * (((s * b₀) + Real.sqrt ((s * b₀) ^ 2 - 4 * c₀)) / (-2 * c₀)) =
                    (2 * c₀ / (-2 * c₀)) * ((s * b₀) + Real.sqrt ((s * b₀) ^ 2 - 4 * c₀)) by ring,
                  show 2 * c₀ / (-2 * c₀) = -1 by
                    rw [show (-2 * c₀ : ℝ) = -(2 * c₀) by ring, div_neg,
                      div_self (mul_ne_zero two_ne_zero hc_neg.ne)] ]
                ring
              rw [hsum_eq]
              have hD : 0 < (s * b₀) ^ 2 - 4 * c₀ := by
                have := sq_nonneg (s * b₀); linarith
              linarith [Real.sqrt_pos.2 hD]
            have h2 : (s * b₀) + c₀ * (q + baseCenterX (s * b₀) c₀) < 0 := by nlinarith [hq, hc_neg]
            rw [hfac]
            exact mul_neg_of_pos_of_neg hq_sub h2
        have hV_incr : StrictMonoOn (wellV0 b₀ c₀ s c) (Set.Icc (wellZlim b₀ c₀ s c) q_stop) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by rw [hV_eq]; unfold baseF; fun_prop) fun q hq => ?_
          rw [interior_Icc] at hq
          rw [(hV_deriv q).deriv]
          rw [hζ_eq] at hq
          exact neg_pos.2 (hneg_all q (by rw [hp_eq]; exact hp_lt_ζ.trans hq.1))
        have hV_pos : 0 < wellV0 b₀ c₀ s c q_stop := by
          have hz0 : wellV0 b₀ c₀ s c (wellZlim b₀ c₀ s c) = 0 := by
            rw [hV_eq, hζ_eq]; dsimp only; rw [baseF_baseFirstRoot hv_s, mul_zero]
          rw [← hz0]
          exact hV_incr (left_mem_Icc.2 hq_stop_gt.le) (right_mem_Icc.2 hq_stop_gt.le) hq_stop_gt
        refine ⟨q_stop, hq_stop_gt, hV_pos, fun q hq hder => ?_⟩
        by_contra hne
        have hgt : wellPlim b₀ c₀ s c < q := lt_of_le_of_ne hq.1 (Ne.symm hne)
        rw [(hV_deriv q).deriv, neg_neg] at hder
        exact not_lt_of_ge hder (hneg_all q hgt)

private lemma continuousOn_lpU_Icc (lp : LienardParams) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn lp.U (Set.Icc a b) := by
  intro q hq
  have hq_ne : q ≠ 0 := (ha.trans_le hq.1).ne'
  exact ((((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add
    (continuousAt_const.mul (continuousAt_id.pow 2))).sub
    (continuousAt_const.div continuousAt_id hq_ne)).sub
    (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hq_ne))).continuousWithinAt

/-- `WellRootData` in the distant well (`s = -1`, `c₀ = 0`, `b₀ = -2`, `p.c < 0`). -/
lemma available_well_root_structure_dist {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ p : NormalParams, dist p ⟨2, 1, -2, 0, 0, 0, 0⟩ < r →
      p.c < 0 → ∃ hk : 0 < p.k,
        let lp := wellLienard 0 (-1) (Or.inr rfl) p hk
        ∃ wr : WellRootData lp, |wr.p_ν - 2| < ε ∧ wr.r_ν = ⊤ ∧
          ((7 / 2 : ℝ) : WithTop ℝ) < wr.r_ν := by
  let ε' := min ε (1 / 4)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  let r := min (1 / 256) (ε' / 32)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  refine ⟨r, hr, fun p hp hcp => ?_⟩
  have hcomp := NormalParams.norm_components_le (p - ⟨2, 1, -2, 0, 0, 0, 0⟩)
  have hdist : ‖p - ⟨2, 1, -2, 0, 0, 0, 0⟩‖ < r := by simpa [dist_eq_norm] using hp
  have hk_lt : |p.k - 2| < r := (hcomp.1).trans_lt hdist
  have hρ_lt : |p.ρ - 1| < r := (hcomp.2.1).trans_lt hdist
  have hb_lt : |p.b - (-2)| < r := (hcomp.2.2.1).trans_lt hdist
  have hc_lt : |p.c - 0| < r := (hcomp.2.2.2.1).trans_lt hdist
  have hd_lt : |p.d| < r := by simpa using (hcomp.2.2.2.2.1).trans_lt hdist
  have hα_lt : |p.α| < r := by simpa using (hcomp.2.2.2.2.2.1).trans_lt hdist
  have hβ_lt : |p.β| < r := by simpa using (hcomp.2.2.2.2.2.2).trans_lt hdist
  have hr1 : r ≤ 1 / 256 := min_le_left _ _
  have hr2 : r ≤ ε' / 32 := min_le_right _ _
  have hε'4 : ε' ≤ 1 / 4 := min_le_right _ _
  have hk_pos : 0 < p.k := by linarith [(abs_lt.1 hk_lt).1, hr1]
  refine ⟨hk_pos, ?_⟩
  let lp := wellLienard 0 (-1) (Or.inr rfl) p hk_pos
  have hdist_cond : (-1 : ℝ) = -1 ∧ (0 : ℝ) = 0 ∧ p.c < 0 := ⟨rfl, rfl, hcp⟩
  have hσ_eq : lp.σ = -p.c := wellLienard_sigma_dist hdist_cond
  have hσ_lt : lp.σ < r := by
    rw [hσ_eq]
    have : |p.c| < r := by simpa using hc_lt
    linarith [abs_of_neg hcp]
  have hR_bound : |lp.R - 1| ≤ 1 / 8 := by
    have : lp.R - 1 = (p.ρ - 1) - p.β * p.d := by
      change (p.ρ - p.β * p.d) - 1 = (p.ρ - 1) - p.β * p.d; ring
    rw [this]
    have hbd : |p.β * p.d| ≤ r ^ 2 := by
      rw [abs_mul]
      exact mul_le_mul hβ_lt.le hd_lt.le (abs_nonneg _) hr.le |>.trans_eq (sq r).symm
    have := abs_sub (p.ρ - 1) (p.β * p.d)
    have hr_sq : r ^ 2 ≤ r := by
      calc r ^ 2 = r * r := sq r
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right (hr1.trans (by norm_num)) hr.le
        _ = r := one_mul r
    linarith only [this, hρ_lt, hbd, hr_sq, hr1]
  have hb_s_bounds : |lp.b_s - 2| < r := by
    have hb_eq : lp.b_s = -p.b := by change (-1 : ℝ) * p.b = -p.b; ring
    rw [hb_eq, show -p.b - 2 = -(p.b - (-2)) by ring, abs_neg]
    exact hb_lt
  have hb_s_bd : |lp.b_s * (|lp.d|)| ≤ 1 / 64 := by
    have h1 : |lp.b_s| ≤ 3 := by
      calc |lp.b_s| ≤ 2 + |lp.b_s - 2| := by simpa using abs_add_le 2 (lp.b_s - 2)
        _ ≤ 3 := by linarith [hb_s_bounds, hr1]
    rw [abs_mul, abs_abs]
    change |lp.b_s| * |p.d| ≤ 1 / 64
    calc |lp.b_s| * |p.d| ≤ 3 * r := mul_le_mul h1 hd_lt.le (abs_nonneg _) (by norm_num)
      _ ≤ 3 * (1 / 256) := by linarith [hr1]
      _ ≤ 1 / 64 := by norm_num
  have hc_d2_bd : |lp.c * lp.d ^ 2| ≤ 1 / 128 := by
    have hc1 : |p.c| ≤ 1 := by simpa using hc_lt.le.trans (hr1.trans (by norm_num))
    rw [abs_mul, abs_pow]
    change |p.c| * |p.d| ^ 2 ≤ 1 / 128
    have hd1 : |p.d| ≤ 1 := hd_lt.le.trans (hr1.trans (by norm_num))
    have hd2 : |p.d| ^ 2 ≤ r := by
      calc |p.d| ^ 2 = |p.d| * |p.d| := sq _
        _ ≤ 1 * r := mul_le_mul hd1 hd_lt.le (abs_nonneg _) zero_le_one
        _ = r := one_mul r
    calc |p.c| * |p.d| ^ 2 ≤ 1 * r := mul_le_mul hc1 hd2 (sq_nonneg _) zero_le_one
      _ ≤ 1 / 128 := by linarith [hr1]
  have hα_bd : |lp.α| ≤ 1 / 16 := hα_lt.le.trans (hr1.trans (by norm_num))
  obtain ⟨L, hL_0, hL_n0, hU_neg, hU_pos_loc⟩ :=
    lp.exists_small_root_L hR_bound hb_s_bd hc_d2_bd hα_bd
  have hL_lo : lp.d ≠ 0 → lp.σ * |lp.d| / 2 ≤ L := fun hd => (hL_n0 hd).1.le
  -- Check `0 < lp.U q` on `(L, 1]`
  have hU_pos_01 : ∀ q ∈ Set.Ioc L 1, 0 < lp.U q := by
    intro q hq
    rcases le_or_gt q (2 * lp.σ * |lp.d|) with hle | hgt
    · exact hU_pos_loc q ⟨hq.1, hle⟩
    · have hq_pos : 0 < q := lt_of_le_of_lt (mul_nonneg (mul_nonneg (by norm_num) lp.hσ_pos.le) (abs_nonneg _)) hgt
      let X : ℝ := q / lp.σ
      have hX_pos : 0 < X := div_pos hq_pos lp.hσ_pos
      have hX_gt : 2 * |lp.d| < X := (lt_div_iff₀ lp.hσ_pos).2 (by linarith)
      have hquart := lp.U_eq_quartic hX_pos
      rw [show lp.σ * X = q by dsimp [X]; field_simp [lp.hσ_pos.ne'] ] at hquart
      have hR_lo : 7 / 8 ≤ lp.R := by linarith [(abs_le.1 hR_bound).1]
      have hquad1 : 0 ≤ lp.R / 2 * X ^ 2 + lp.α * lp.d * X - lp.d ^ 2 := by
        have h_abs : |lp.d| * X ≤ X ^ 2 / 2 :=
          calc |lp.d| * X ≤ (X / 2) * X := mul_le_mul_of_nonneg_right (by linarith) hX_pos.le
            _ = X ^ 2 / 2 := by ring
        have h1 : -(X ^ 2 / 32) ≤ lp.α * lp.d * X := by
          have h_le1 : -(lp.α * lp.d * X) ≤ |lp.α| * |lp.d| * X := by
            calc -(lp.α * lp.d * X) ≤ |lp.α * lp.d * X| := neg_le_abs _
              _ = |lp.α| * |lp.d| * |X| := by rw [abs_mul, abs_mul]
              _ = |lp.α| * |lp.d| * X := by rw [abs_of_pos hX_pos]
          have h_le2 : |lp.α| * |lp.d| * X ≤ (1 / 16) * (|lp.d| * X) := by
            have h0 : |lp.α| * |lp.d| ≤ (1 / 16) * |lp.d| := mul_le_mul_of_nonneg_right hα_bd (abs_nonneg _)
            calc |lp.α| * |lp.d| * X ≤ ((1 / 16) * |lp.d|) * X := mul_le_mul_of_nonneg_right h0 hX_pos.le
              _ = (1 / 16) * (|lp.d| * X) := by ring
          linarith
        have h2 : lp.d ^ 2 ≤ X ^ 2 / 4 :=
          calc lp.d ^ 2 = |lp.d| * |lp.d| := by rw [← sq_abs lp.d, sq]
            _ ≤ (X / 2) * (X / 2) := mul_le_mul (by linarith) (by linarith) (abs_nonneg _) (by positivity)
            _ = X ^ 2 / 4 := by ring
        have hR_X2 : (7 / 16) * X ^ 2 ≤ lp.R / 2 * X ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg X)
        linarith [sq_nonneg X]
      have hquad2 : 0 < lp.R / 2 + ((-p.b) - q) * X := by
        have hbp : 0 ≤ (-p.b) - q := by
          have hb_eq : lp.b_s = -p.b := by change (-1 : ℝ) * p.b = -p.b; ring
          have := (abs_lt.1 hb_s_bounds).1
          rw [hb_eq] at this
          linarith only [this, hq.2, hr1]
        have hmul : 0 ≤ ((-p.b) - q) * X := mul_nonneg hbp hX_pos.le
        linarith only [hR_lo, hmul]
      have hfac : lp.c * X ^ 4 + lp.s * lp.b * X ^ 3 + lp.R * X ^ 2 - lp.s * lp.α * lp.d * X - lp.d ^ 2 =
          (lp.R / 2 * X ^ 2 + lp.α * lp.d * X - lp.d ^ 2) +
          X ^ 2 * (lp.R / 2 + (-p.b - q) * X) := by
        have hcX2 : lp.c * X ^ 2 = -q * X := by
          dsimp [X]; rw [hσ_eq]; change p.c * (q / -p.c) ^ 2 = -q * (q / -p.c); field_simp [hcp.ne']
        have hs1 : lp.s = -1 := rfl
        have hs2 : lp.s * lp.b = -p.b := by rw [hs1]; change (-1 : ℝ) * p.b = -p.b; ring
        have hs3 : lp.s * lp.α * lp.d = -lp.α * lp.d := by rw [hs1]; ring
        linear_combination X ^ 2 * hcX2 + X ^ 3 * hs2 - X * hs3
      have hX2U : 0 < X ^ 2 * lp.U q := by
        rw [hquart, hfac]
        have hprod : 0 < X ^ 2 * (lp.R / 2 + (-p.b - q) * X) :=
          mul_pos (sq_pos_of_pos hX_pos) hquad2
        exact mul_pos lp.hσ_pos (by linarith)
      exact pos_of_mul_pos_right hX2U (sq_nonneg X)
  have hL_lt1 : L < 1 := by
    by_cases hd0 : lp.d = 0
    · rw [hL_0 hd0]; exact one_pos
    · have := (hL_n0 hd0).2.1
      have h1 : 2 * lp.σ * |lp.d| < 1 := by
        have hd1 : |lp.d| ≤ 1 := hd_lt.le.trans (hr1.trans (by norm_num))
        calc 2 * lp.σ * |lp.d| ≤ 2 * lp.σ * 1 := mul_le_mul_of_nonneg_left hd1 (mul_nonneg (by norm_num) lp.hσ_pos.le)
          _ ≤ 2 * r * 1 := by linarith
          _ ≤ 2 * (1 / 256) * 1 := by linarith [hr1]
          _ < 1 := by norm_num
      linarith
  -- Error bound on `[1, ∞)` for singular + `σ R` terms
  have herr_ge1 : ∀ q ≥ (1 : ℝ), |lp.σ * lp.R - lp.A * lp.D / q - lp.D ^ 2 / q ^ 2| < 8 * r := by
    intro q hq
    have hq_geL : L ≤ q := hL_lt1.le.trans hq
    have hsac := lp.smallAC_bounds hL_lo hq_geL (by linarith)
    have h1 : |lp.σ * lp.R| ≤ 2 * r := by
      rw [abs_mul, abs_of_pos lp.hσ_pos]
      have hR_le : |lp.R| ≤ 2 := by
        calc |lp.R| ≤ 1 + |lp.R - 1| := by simpa using abs_add_le 1 (lp.R - 1)
          _ ≤ 2 := by linarith [hR_bound]
      calc lp.σ * |lp.R| ≤ r * 2 := mul_le_mul hσ_lt.le hR_le (abs_nonneg _) hr.le
        _ = 2 * r := by ring
    have h2 : |lp.A * lp.D| / q + lp.D ^ 2 / q ^ 2 < 5 * r := by
      have := hsac.2.2.2
      have hα_le : 2 * |lp.α| + 4 ≤ 5 := by linarith [hα_bd]
      calc |lp.A * lp.D| / q + lp.D ^ 2 / q ^ 2
          ≤ lp.σ * (2 * |lp.α| + 4) := this
        _ ≤ lp.σ * 5 := mul_le_mul_of_nonneg_left hα_le lp.hσ_pos.le
        _ < r * 5 := mul_lt_mul_of_pos_right hσ_lt (by norm_num)
        _ = 5 * r := by ring
    calc |lp.σ * lp.R - lp.A * lp.D / q - lp.D ^ 2 / q ^ 2|
        ≤ |lp.σ * lp.R| + (|lp.A * lp.D / q| + |lp.D ^ 2 / q ^ 2|) := by
          have := abs_sub (lp.σ * lp.R) (lp.A * lp.D / q + lp.D ^ 2 / q ^ 2)
          have htri := abs_add_le (lp.A * lp.D / q) (lp.D ^ 2 / q ^ 2)
          rw [show lp.σ * lp.R - lp.A * lp.D / q - lp.D ^ 2 / q ^ 2 =
            lp.σ * lp.R - (lp.A * lp.D / q + lp.D ^ 2 / q ^ 2) by ring]
          linarith
      _ = |lp.σ * lp.R| + (|lp.A * lp.D| / q + lp.D ^ 2 / q ^ 2) := by
          rw [abs_div, abs_div, abs_of_pos (by linarith : 0 < q), abs_of_nonneg (sq_nonneg lp.D),
            abs_of_pos (sq_pos_of_pos (by linarith : 0 < q))]
      _ < 8 * r := by linarith
  have hU_eq_split : ∀ q > 0, lp.U q = (lp.b_s * q - q ^ 2) + (lp.σ * lp.R - lp.A * lp.D / q - lp.D ^ 2 / q ^ 2) := by
    intro q _
    dsimp only [LienardParams.U]
    have hc_s1 : lp.c_s = -1 := by
      dsimp only [LienardParams.c_s]; rw [hσ_eq]; change p.c / (-p.c) = -1
      rw [div_neg, div_self hcp.ne]
    rw [hc_s1]; ring
  let p_lo : ℝ := 2 - ε'
  let p_hi : ℝ := 2 + ε'
  have hp_lo_gt1 : 1 < p_lo := by dsimp [p_lo]; linarith
  have hU_pos_1_plo : ∀ q ∈ Set.Icc 1 p_lo, 0 < lp.U q := by
    intro q hq
    rw [hU_eq_split q (by linarith [hq.1])]
    have herr := herr_ge1 q hq.1
    have hbq : lp.b_s - q ≥ ε' - r := by linarith [(abs_lt.1 hb_s_bounds).1, hq.2]
    have hquad : lp.b_s * q - q ^ 2 ≥ ε' - r := by
      calc lp.b_s * q - q ^ 2 = q * (lp.b_s - q) := by ring
        _ ≥ 1 * (ε' - r) := mul_le_mul hq.1 hbq (by linarith [hr2]) (by linarith [hq.1])
        _ = ε' - r := one_mul _
    linarith [(abs_lt.1 herr).1]
  have hU_neg_phi_35 : ∀ q ∈ Set.Icc p_hi (7 / 2), lp.U q < 0 := by
    intro q hq
    rw [hU_eq_split q (by linarith [hq.1])]
    have herr := herr_ge1 q (by linarith [hq.1])
    have hbq : lp.b_s - q ≤ -(ε' - r) := by linarith [(abs_lt.1 hb_s_bounds).2, hq.1]
    have hquad : lp.b_s * q - q ^ 2 ≤ -(2 * (ε' - r)) := by
      have hprod : q * (ε' - r) ≥ 2 * (ε' - r) :=
        mul_le_mul_of_nonneg_right (by dsimp [p_hi] at hq; linarith [hq.1]) (by linarith [hr2])
      calc lp.b_s * q - q ^ 2 = -(q * (q - lp.b_s)) := by ring
        _ ≤ -(q * (ε' - r)) := by
          exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [hbq]) (by linarith [hq.1]))
        _ ≤ -(2 * (ε' - r)) := by linarith
    linarith [(abs_lt.1 herr).2]
  have hU_neg_far : ∀ q ≥ (7 / 2 : ℝ), lp.U q < 0 := by
    intro q hq
    rw [hU_eq_split q (by linarith)]
    have herr := herr_ge1 q (by linarith)
    have hbq : lp.b_s - q ≤ -1 := by linarith [(abs_lt.1 hb_s_bounds).2, hr1]
    have hquad : lp.b_s * q - q ^ 2 ≤ -3 := by
      have hq1 : 1 ≤ q - lp.b_s := by linarith
      have hprod : q * 1 ≤ q * (q - lp.b_s) := mul_le_mul_of_nonneg_left hq1 (by linarith)
      calc lp.b_s * q - q ^ 2 = -(q * (q - lp.b_s)) := by ring
        _ ≤ -(q * 1) := neg_le_neg hprod
        _ ≤ -3 := by linarith
    linarith [(abs_lt.1 herr).2, hr1]
  -- On `[p_lo, p_hi]`, `U` is strictly decreasing (`U' < 0`)
  have hU_cont : ContinuousOn lp.U (Set.Icc p_lo p_hi) := continuousOn_lpU_Icc lp (by linarith)
  have hU_deriv : ∀ q ∈ Set.Ioo p_lo p_hi,
      HasDerivAt lp.U (lp.b_s - 2 * q + lp.A * lp.D / q ^ 2 + 2 * lp.D ^ 2 / q ^ 3) q := by
    intro q hq
    have hq_ne : q ≠ 0 := by linarith [hp_lo_gt1, hq.1]
    have hc_s1 : lp.c_s = -1 := by
      dsimp only [LienardParams.c_s]; rw [hσ_eq]; change p.c / (-p.c) = -1
      rw [div_neg, div_self hcp.ne]
    have hfn : lp.U = fun x => lp.σ * lp.R + lp.b_s * x + (-1) * x ^ 2 - lp.A * lp.D / x - lp.D ^ 2 / x ^ 2 :=
      funext fun x => by dsimp only [LienardParams.U]; rw [hc_s1]
    rw [hfn]
    have h1 : HasDerivAt (fun x => lp.σ * lp.R + lp.b_s * x + (-1 : ℝ) * x ^ 2) (lp.b_s - 2 * q) q := by
      have ha := (hasDerivAt_const q (lp.σ * lp.R)).add ((hasDerivAt_id q).const_mul lp.b_s)
      have hb : HasDerivAt (fun x : ℝ => (-1 : ℝ) * x ^ 2) (-2 * q) q :=
        ((hasDerivAt_pow 2 q).const_mul (-1)).congr_deriv (by norm_num)
      exact (ha.add hb).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => lp.A * lp.D / x) (-(lp.A * lp.D) / q ^ 2) q :=
      ((hasDerivAt_const q (lp.A * lp.D)).div (hasDerivAt_id' q) hq_ne).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x => lp.D ^ 2 / x ^ 2) (-2 * lp.D ^ 2 * q / (q ^ 2) ^ 2) q := by
      convert (hasDerivAt_const q (lp.D ^ 2)).div (hasDerivAt_pow 2 q) (pow_ne_zero 2 hq_ne) using 1
      ring
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    field_simp [hq_ne]; ring
  have hU_anti : StrictAntiOn lp.U (Set.Icc p_lo p_hi) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hU_cont fun q hq => ?_
    rw [interior_Icc] at hq
    dsimp only [p_lo, p_hi] at hq
    rw [(hU_deriv q hq).deriv]
    have hq_ge1 : 1 ≤ q := (hp_lo_gt1.trans hq.1).le
    have hsac := lp.smallAC_bounds hL_lo (hL_lt1.le.trans hq_ge1) (by linarith)
    have hAD_D2 : lp.A * lp.D / q ^ 2 + 2 * lp.D ^ 2 / q ^ 3 ≤ 2 * (|lp.A * lp.D| / q + lp.D ^ 2 / q ^ 2) := by
      have hq_le_q2 : q ≤ q ^ 2 := by
        calc q = q * 1 := (mul_one q).symm
          _ ≤ q * q := mul_le_mul_of_nonneg_left hq_ge1 (by linarith)
          _ = q ^ 2 := (sq q).symm
      have hq2_le_q3 : q ^ 2 ≤ q ^ 3 := by
        calc q ^ 2 = q ^ 2 * 1 := (mul_one _).symm
          _ ≤ q ^ 2 * q := mul_le_mul_of_nonneg_left hq_ge1 (sq_nonneg q)
          _ = q ^ 3 := by ring
      have h1 : lp.A * lp.D / q ^ 2 ≤ |lp.A * lp.D| / q :=
        (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg q)).trans
          (div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) hq_le_q2)
      have h2 : lp.D ^ 2 / q ^ 3 ≤ lp.D ^ 2 / q ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg lp.D) (sq_pos_of_pos (by linarith)) hq2_le_q3
      have h2' : 2 * lp.D ^ 2 / q ^ 3 ≤ 2 * (lp.D ^ 2 / q ^ 2) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
      have h1_nn : 0 ≤ |lp.A * lp.D| / q := by positivity
      calc lp.A * lp.D / q ^ 2 + 2 * lp.D ^ 2 / q ^ 3
          ≤ |lp.A * lp.D| / q + 2 * (lp.D ^ 2 / q ^ 2) := by linarith only [h1, h2']
        _ ≤ 2 * (|lp.A * lp.D| / q + lp.D ^ 2 / q ^ 2) := by linarith only [h1_nn]
    have h5r : |lp.A * lp.D| / q + lp.D ^ 2 / q ^ 2 ≤ 5 * r := by
      have hα_le : 2 * |lp.α| + 4 ≤ 5 := by linarith [hα_bd]
      calc |lp.A * lp.D| / q + lp.D ^ 2 / q ^ 2 ≤ lp.σ * (2 * |lp.α| + 4) := hsac.2.2.2
        _ ≤ r * 5 := mul_le_mul hσ_lt.le hα_le (by positivity) hr.le
        _ = 5 * r := by ring
    have hlin : lp.b_s - 2 * q ≤ 2 + r - 2 * (2 - ε') := by linarith only [(abs_lt.1 hb_s_bounds).2, hq.1]
    have hε'1 : ε' ≤ 1 / 4 := min_le_right _ _
    linarith only [hlin, hAD_D2, h5r, hr1, hε'1]
  obtain ⟨p_ν, hp_Icc, hUp⟩ := intermediate_value_Icc' (by dsimp only [p_lo, p_hi]; linarith only [hε']) hU_cont
    ⟨(hU_neg_phi_35 p_hi ⟨le_rfl, by dsimp only [p_hi]; linarith only [hε'4]⟩).le,
     (hU_pos_1_plo p_lo ⟨hp_lo_gt1.le, le_rfl⟩).le⟩
  have hp_Ioo : p_ν ∈ Set.Ioo p_lo p_hi := ⟨lt_of_le_of_ne hp_Icc.1 (fun h =>
      (hU_pos_1_plo p_lo ⟨hp_lo_gt1.le, le_rfl⟩).ne' (h ▸ hUp)),
    lt_of_le_of_ne hp_Icc.2 (fun h =>
    ((hU_neg_phi_35 p_hi ⟨le_rfl, by dsimp only [p_hi]; linarith only [hε'4]⟩).ne (h ▸ hUp)))⟩
  refine ⟨⟨L, p_ν, ⊤, ?_, ⟨hL_0, fun hL0 => by
    by_contra hd; have := (hL_n0 hd).1; linarith [mul_pos lp.hσ_pos (abs_pos.2 hd)]⟩,
    ?_, WithTop.coe_lt_top _, fun hd => (hL_n0 hd).1, fun hd => (hL_n0 hd).2.1, hU_neg, ?_, ?_, ?_, hUp, fun hd => (hL_n0 hd).2.2⟩,
    ?_, rfl, WithTop.coe_lt_top _⟩
  · by_cases hd0 : lp.d = 0
    · rw [hL_0 hd0]
    · have hpos := mul_pos lp.hσ_pos (abs_pos.2 hd0); linarith [(hL_n0 hd0).1]
  · linarith [hL_lt1, hp_lo_gt1, hp_Ioo.1]
  · intro q hq
    rcases le_or_gt q 1 with hle | hgt
    · exact hU_pos_01 q ⟨hq.1, hle⟩
    · rcases le_or_gt q p_lo with hle2 | hgt2
      · exact hU_pos_1_plo q ⟨hgt.le, hle2⟩
      · exact lt_of_eq_of_lt hUp.symm (hU_anti ⟨hgt2.le, hq.2.le.trans hp_Ioo.2.le⟩ hp_Icc hq.2)
  · intro q hq _
    rcases le_or_gt q p_hi with hle | hgt
    · exact lt_of_lt_of_eq (hU_anti hp_Icc ⟨hp_Ioo.1.le.trans hq.le, hle⟩ hq) hUp
    · rcases le_or_gt q (7 / 2) with hle2 | hgt2
      · exact hU_neg_phi_35 q ⟨hgt.le, hle2⟩
      · exact hU_neg_far q hgt2.le
  · intro q hq; exact absurd hq not_top_lt
  · rw [abs_lt]; constructor <;> linarith [hp_Ioo.1, hp_Ioo.2, show ε' ≤ ε from min_le_left _ _]

private lemma available_well_root_fin_anti (lp : LienardParams) {b₀ c₀ s p_lim q_mid q_stop d_p ε' r scale denom m_err p_b p_c p_d : ℝ}
    (hs_lp : lp.s = s) (hb_lp : lp.b = p_b) (hc_lp : lp.c = p_c) (hd_lp : lp.d = p_d)
    (hσ1 : lp.σ = 1) (hδ1 : lp.δ = 1) (hs_abs : |lp.s| = 1)
    (hb_lt : |p_b - b₀| < r) (hc_lt : |p_c - c₀| < r) (hα_lt : |lp.α| < r) (hd_lt : |p_d| < r)
    (hr : 0 < r) (hr1 : r ≤ 1 / 128) (hr_qmid : r ≤ q_mid / 4) (hr_err : r ≤ m_err / denom)
    (hq_mid_pos : 0 < q_mid) (hscale : 1 ≤ scale) (hm_err_dp : m_err ≤ d_p / 8)
    (hdp_pos : 0 < d_p) (hdp_eq : d_p = -(s * b₀ + 2 * c₀ * p_lim))
    (hp_lo_pos : 0 < p_lim - ε') (hε_dp : ε' ≤ d_p / (8 * (|c₀| + 1))) (hq_mid_le_plo : q_mid ≤ (p_lim - ε') / 2)
    (hp_hi_lt : p_lim + ε' < q_stop) (hdenom : 1 ≤ denom)
    (hdenom_ge : 2 * (q_stop + 1) + 3 / q_mid ^ 2 ≤ denom) :
    StrictAntiOn lp.U (Set.Icc (p_lim - ε') (p_lim + ε')) := by
  have hU_cont_p : ContinuousOn lp.U (Set.Icc (p_lim - ε') (p_lim + ε')) := continuousOn_lpU_Icc lp hp_lo_pos
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hU_cont_p fun q hq => ?_
  rw [interior_Icc] at hq
  have hq_pos : 0 < q := hp_lo_pos.trans hq.1
  have hq_mid_le : q_mid ≤ q := (hq_mid_le_plo.trans (by linarith only [hp_lo_pos])).trans hq.1.le
  have hd_U : HasDerivAt lp.U (lp.b_s + 2 * lp.c_s * q + lp.A * lp.D / q ^ 2 + 2 * lp.D ^ 2 / q ^ 3) q := by
    have hfn : lp.U = fun x => lp.σ * lp.R + lp.b_s * x + lp.c_s * x ^ 2 - lp.A * lp.D / x - lp.D ^ 2 / x ^ 2 := rfl
    rw [hfn]
    have h1 : HasDerivAt (fun x => lp.σ * lp.R + lp.b_s * x + lp.c_s * x ^ 2) (lp.b_s + 2 * lp.c_s * q) q := by
      have ha := (hasDerivAt_const q (lp.σ * lp.R)).add ((hasDerivAt_id q).const_mul lp.b_s)
      have hb : HasDerivAt (fun x : ℝ => lp.c_s * x ^ 2) (2 * lp.c_s * q) q :=
        ((hasDerivAt_pow 2 q).const_mul lp.c_s).congr_deriv (by ring)
      exact (ha.add hb).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => lp.A * lp.D / x) (-(lp.A * lp.D) / q ^ 2) q :=
      ((hasDerivAt_const q (lp.A * lp.D)).div (hasDerivAt_id' q) hq_pos.ne').congr_deriv (by ring)
    have h3 : HasDerivAt (fun x => lp.D ^ 2 / x ^ 2) (-2 * lp.D ^ 2 * q / (q ^ 2) ^ 2) q := by
      convert (hasDerivAt_const q (lp.D ^ 2)).div (hasDerivAt_pow 2 q) (pow_ne_zero 2 hq_pos.ne') using 1
      ring
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    field_simp [hq_pos.ne']; ring
  rw [hd_U.deriv]
  have h1 : s * b₀ + 2 * c₀ * q ≤ -d_p / 2 := by
    have hq_ε : |q - p_lim| ≤ ε' :=
      abs_sub_le_iff.2 ⟨by linarith only [hq.2], by linarith only [hq.1]⟩
    have h2c : 2 * c₀ * (q - p_lim) ≤ 2 * |c₀| * ε' := by
      calc 2 * c₀ * (q - p_lim) ≤ |2 * c₀ * (q - p_lim)| := le_abs_self _
        _ = 2 * |c₀| * |q - p_lim| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * |c₀| * ε' := mul_le_mul_of_nonneg_left hq_ε (by positivity)
    have h2ce : 2 * |c₀| * ε' ≤ d_p / 4 := by
      have h_c0 : |c₀| ≤ |c₀| + 1 := by linarith
      have hc0_ne : |c₀| + 1 ≠ 0 := by positivity
      have h_den : 2 * |c₀| * (d_p / (8 * (|c₀| + 1))) ≤ d_p / 4 := by
        calc 2 * |c₀| * (d_p / (8 * (|c₀| + 1)))
            = (|c₀| / (|c₀| + 1)) * (d_p / 4) := by field_simp [hc0_ne]; ring
          _ ≤ 1 * (d_p / 4) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 h_c0) (by positivity)
          _ = d_p / 4 := one_mul _
      exact (mul_le_mul_of_nonneg_left hε_dp (by positivity)).trans h_den
    have hlin_s : s * b₀ + 2 * c₀ * q = (s * b₀ + 2 * c₀ * p_lim) + 2 * c₀ * (q - p_lim) := by ring
    linarith only [h2c, h2ce, hdp_eq, hlin_s, hdp_pos]
  have h2 : lp.b_s + 2 * lp.c_s * q - (s * b₀ + 2 * c₀ * q) ≤ 2 * r * (q_stop + 1) := by
    have hc_eq : lp.c_s = lp.c := by dsimp only [LienardParams.c_s]; rw [hσ1, div_one]
    rw [hc_eq]
    have h1a : lp.s * (p_b - b₀) ≤ r := by
      calc lp.s * (p_b - b₀) ≤ |lp.s * (p_b - b₀)| := le_abs_self _
        _ = |lp.s| * |p_b - b₀| := abs_mul _ _
        _ ≤ r := by rw [hs_abs, one_mul]; exact hb_lt.le
    have h1b : 2 * (lp.c - c₀) * q ≤ 2 * r * q_stop := by
      have hq_le : q ≤ q_stop := (hq.2.trans hp_hi_lt).le
      have h1' : 2 * (lp.c - c₀) * q ≤ 2 * |lp.c - c₀| * q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) hq_pos.le
      have h2' : 2 * |lp.c - c₀| * q ≤ 2 * r * q_stop := by
        rw [hc_lp]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hc_lt.le (by norm_num)) hq_le hq_pos.le (by positivity)
      exact h1'.trans h2'
    have hsub_eq : lp.b_s + 2 * lp.c * q - (s * b₀ + 2 * c₀ * q) = lp.s * (p_b - b₀) + 2 * (lp.c - c₀) * q := by
      have hlb : lp.b_s = lp.s * lp.b := rfl
      rw [hlb, hb_lp, hs_lp]; ring
    have hr2 : r ≤ 2 * r := by linarith only [hr]
    rw [hsub_eq]; linarith only [h1a, h1b, hr2]
  have h3 : lp.A * lp.D / q ^ 2 + 2 * lp.D ^ 2 / q ^ 3 ≤ 3 * (r / q_mid ^ 2) := by
    have hAD : lp.A * lp.D = lp.s * lp.α * lp.d := by
      dsimp only [LienardParams.A, LienardParams.D]; rw [hδ1]; ring
    have hD2 : lp.D ^ 2 = lp.d ^ 2 := by
      dsimp only [LienardParams.D]; rw [hδ1]
      calc (lp.s * 1 ^ 3 * lp.d) ^ 2 = lp.s ^ 2 * lp.d ^ 2 := by ring
        _ = 1 * lp.d ^ 2 := by rw [lp.hs_sq]
        _ = lp.d ^ 2 := one_mul _
    rw [hAD, hD2]
    have ha1 : lp.s * lp.α * lp.d / q ^ 2 ≤ r / q_mid ^ 2 := by
      have hnum : lp.s * lp.α * lp.d ≤ r := by
        calc lp.s * lp.α * lp.d ≤ |lp.s * lp.α * lp.d| := le_abs_self _
          _ = |lp.s| * |lp.α| * |lp.d| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * r * 1 := by
              rw [hs_abs, one_mul, hd_lp]
              have hα_1r : |lp.α| ≤ 1 * r := by linarith only [hα_lt]
              exact mul_le_mul hα_1r (hd_lt.le.trans (hr1.trans (by norm_num))) (abs_nonneg _) (by positivity)
          _ = r := by ring
      exact (div_le_div_of_nonneg_right hnum (sq_pos_of_pos hq_pos).le).trans
        (div_le_div_of_nonneg_left hr.le (sq_pos_of_pos hq_mid_pos)
          (pow_le_pow_left₀ hq_mid_pos.le hq_mid_le 2))
    have ha2 : 2 * lp.d ^ 2 / q ^ 3 ≤ 2 * (r / q_mid ^ 2) := by
      have hd_qmid : |lp.d| < q_mid / 4 := by rw [hd_lp]; exact hd_lt.trans_le hr_qmid
      have hd_lt_r : |lp.d| < r := by rw [hd_lp]; exact hd_lt
      have hd2_r : lp.d ^ 2 ≤ q_mid * r / 4 := by
        rw [← sq_abs lp.d]
        calc |lp.d| ^ 2 = |lp.d| * |lp.d| := sq _
          _ ≤ (q_mid / 4) * r := mul_le_mul hd_qmid.le hd_lt_r.le (abs_nonneg _) (by positivity)
          _ = q_mid * r / 4 := by ring
      have hq3_ge : q_mid ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ hq_mid_pos.le hq_mid_le 3
      calc 2 * lp.d ^ 2 / q ^ 3 ≤ 2 * (q_mid * r / 4) / q ^ 3 :=
            div_le_div_of_nonneg_right (by linarith only [hd2_r]) (pow_pos hq_pos 3).le
        _ ≤ 2 * (q_mid * r / 4) / q_mid ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hq_mid_pos 3) hq3_ge
        _ = (1 / 2) * (r / q_mid ^ 2) := by field_simp [hq_mid_pos.ne']; ring
        _ ≤ 2 * (r / q_mid ^ 2) := by linarith only [show 0 ≤ r / q_mid ^ 2 by positivity]
    linarith only [ha1, ha2]
  have hsum_err : 2 * r * (q_stop + 1) + 3 * (r / q_mid ^ 2) ≤ m_err := by
    calc 2 * r * (q_stop + 1) + 3 * (r / q_mid ^ 2)
        = r * (2 * (q_stop + 1) + 3 / q_mid ^ 2) := by ring
      _ ≤ r * denom := mul_le_mul_of_nonneg_left hdenom_ge hr.le
      _ ≤ m_err := (le_div_iff₀ (by linarith only [hdenom])).1 hr_err
  linarith only [h1, h2, h3, hsum_err, hm_err_dp, hdp_pos]

private lemma lp_U_eventually_pos_of_c_pos (lp : LienardParams)
    (hσ1 : lp.σ = 1) (hc_pos : 0 < lp.c) {q₀ : ℝ} (hq0 : 0 < q₀) :
    ∃ M > q₀, 0 < lp.U M := by
  let B_b : ℝ := |lp.s * lp.b| + |lp.R| + |lp.A * lp.D| + lp.D ^ 2 + 1
  let M : ℝ := max (q₀ + 1) (B_b / lp.c + 1)
  have hM_gt : q₀ < M := lt_of_lt_of_le (by linarith only [hq0]) (le_max_left _ _)
  have hM_ge1 : 1 ≤ M := le_trans (by linarith only [hq0] : (1 : ℝ) ≤ q₀ + 1) (le_max_left _ _)
  have hcM : B_b + lp.c ≤ lp.c * M := by
    have h1 : B_b / lp.c + 1 ≤ M := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
    rw [mul_add, mul_div_cancel₀ _ hc_pos.ne', mul_one] at h2
    exact h2
  have hc_eq : lp.c_s = lp.c := by dsimp [LienardParams.c_s]; rw [hσ1, div_one]
  have hU_eq : lp.U M = lp.c * M ^ 2 + lp.s * lp.b * M + lp.σ * lp.R - lp.A * lp.D / M - lp.D ^ 2 / M ^ 2 := by
    dsimp [LienardParams.U, LienardParams.b_s]; rw [hc_eq]; ring
  have hB_b_eq : B_b = |lp.s * lp.b| + |lp.R| + |lp.A * lp.D| + lp.D ^ 2 + 1 := rfl
  have hcM2 : B_b * M ≤ lp.c * M ^ 2 := by
    calc B_b * M ≤ (B_b + lp.c) * M := mul_le_mul_of_nonneg_right (by linarith only [hc_pos]) (by linarith only [hM_ge1])
      _ ≤ (lp.c * M) * M := mul_le_mul_of_nonneg_right hcM (by linarith only [hM_ge1])
      _ = lp.c * M ^ 2 := by ring
  have ht1 : -(lp.s * lp.b * M) ≤ |lp.s * lp.b| * M := by
    calc -(lp.s * lp.b * M) ≤ |lp.s * lp.b * M| := neg_le_abs _
      _ = |lp.s * lp.b| * M := by rw [abs_mul, abs_of_pos (by linarith only [hM_ge1] : 0 < M)]
  have ht2 : -(lp.σ * lp.R) ≤ |lp.R| * M := by
    rw [hσ1, one_mul]
    exact (neg_le_abs lp.R).trans (le_mul_of_one_le_right (abs_nonneg _) hM_ge1)
  have ht3 : lp.A * lp.D / M ≤ |lp.A * lp.D| * M := by
    calc lp.A * lp.D / M ≤ |lp.A * lp.D| / M := div_le_div_of_nonneg_right (le_abs_self _) (by linarith only [hM_ge1])
      _ ≤ |lp.A * lp.D| := div_le_self (abs_nonneg _) hM_ge1
      _ ≤ |lp.A * lp.D| * M := le_mul_of_one_le_right (abs_nonneg _) hM_ge1
  have ht4 : lp.D ^ 2 / M ^ 2 ≤ lp.D ^ 2 * M := by
    have hM2_ge1 : 1 ≤ M ^ 2 := one_le_pow₀ hM_ge1
    exact (div_le_self (sq_nonneg _) hM2_ge1).trans (le_mul_of_one_le_right (sq_nonneg _) hM_ge1)
  refine ⟨M, hM_gt, ?_⟩
  rw [hU_eq]
  have hsum : B_b * M = |lp.s * lp.b| * M + |lp.R| * M + |lp.A * lp.D| * M + lp.D ^ 2 * M + M := by
    rw [hB_b_eq]; ring
  linarith only [hcM2, ht1, ht2, ht3, ht4, hsum, hM_ge1]

private lemma available_well_root_fin_tail_nonpos {b₀ c₀ s : ℝ} {lp : LienardParams}
    (hls : lp.s = s) (hσ1 : lp.σ = 1) (hs_abs : |lp.s| = 1) (hc_nonpos : lp.c ≤ 0)
    {p_lim q_stop m_hi m_err denom c_lim r d_p L p_ν ε : ℝ}
    (hp_lt_qstop : p_lim < q_stop) (hq_stop_pos : 0 < q_stop)
    (hdenom : 1 ≤ denom) (hdenom_lb : 1 + 2 * q_stop ≤ denom)
    (hr : 0 < r) (hr_err : r ≤ m_err / denom) (hr_clim : r ≤ c_lim)
    (hc_lim_eq : c_lim = if c₀ = 0 then 1 else |c₀| / 2)
    (hb_lt : |lp.b - b₀| < r) (hc_lt : |lp.c - c₀| < r)
    (hd_p_eq : d_p = -(s * b₀ + 2 * c₀ * p_lim))
    (hm_err_dp : m_err ≤ d_p / 8) (hm_err_hi : m_err ≤ m_hi / 2) (hm_hi_pos : 0 < m_hi)
    (hU₀_qstop : 1 + (s * b₀) * q_stop + c₀ * q_stop ^ 2 ≤ -m_hi)
    (hU_approx_qs : lp.U q_stop - (1 + (s * b₀) * q_stop + c₀ * q_stop ^ 2) ≤ m_err)
    (h_sing_qstop : ∀ q ≥ q_stop, |lp.A * lp.D / q + lp.D ^ 2 / q ^ 2| ≤ m_hi / 16)
    (hL_nonneg : 0 ≤ L) (hL_eq0 : lp.d = 0 ↔ L = 0) (hp_gt_L : L < p_ν)
    (hL_lo : lp.d ≠ 0 → lp.σ * |lp.d| / 2 < L)
    (hL_hi : lp.d ≠ 0 → L < 2 * lp.σ * |lp.d|)
    (hU_neg : ∀ q ∈ Set.Ioo 0 L, lp.U q < 0)
    (hU_pos_mid : ∀ q ∈ Set.Ioo L p_ν, 0 < lp.U q)
    (hU_neg_to_qstop : ∀ q ∈ Set.Ioc p_ν q_stop, lp.U q < 0)
    (hUp : lp.U p_ν = 0) (hUL_n0 : lp.d ≠ 0 → lp.U L = 0)
    (hpν_ε : |p_ν - wellPlim b₀ c₀ s c₀| < ε) :
    ∃ wr : WellRootData lp, |wr.p_ν - wellPlim b₀ c₀ s c₀| < ε ∧ (q_stop : WithTop ℝ) < wr.r_ν := by
  have hc0_le : c₀ ≤ 0 := by
    by_contra hc_pos
    push Not at hc_pos
    have hclim : c_lim = c₀ / 2 := by rw [hc_lim_eq, if_neg hc_pos.ne', abs_of_pos hc_pos]
    have : r ≤ c₀ / 2 := hr_clim.trans_eq hclim
    linarith only [(abs_lt.1 hc_lt).1, this, hc_nonpos, hc_pos]
  have hlin_neg : lp.s * lp.b + 2 * lp.c * q_stop ≤ 0 := by
    have hdiff_s : |lp.s * (lp.b - b₀)| ≤ r := by rw [abs_mul, hs_abs, one_mul]; exact hb_lt.le
    have h1 : lp.s * lp.b = s * b₀ + lp.s * (lp.b - b₀) := by rw [hls]; ring
    rcases eq_or_lt_of_le hc0_le with rfl | hc0_neg
    · have hdp_eq : d_p = -(s * b₀) := by rw [hd_p_eq]; ring
      have hr_dp : r ≤ d_p / 8 := by
        have hrr : r ≤ r * denom := le_mul_of_one_le_right hr.le hdenom
        linarith only [hrr, hm_err_dp, (le_div_iff₀ (by linarith only [hdenom])).1 hr_err]
      have h2c : 2 * lp.c * q_stop ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc_nonpos]) hq_stop_pos.le
      linarith only [(abs_le.1 hdiff_s).2, h2c, h1, hdp_eq, hr_dp, hr]
    · have hdp_lt : s * b₀ + 2 * c₀ * q_stop ≤ -d_p := by
        have h2c : 2 * c₀ * (q_stop - p_lim) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc0_neg]) (sub_pos.2 hp_lt_qstop).le
        have hdiff_eq : s * b₀ + 2 * c₀ * q_stop = -d_p + 2 * c₀ * (q_stop - p_lim) := by
          rw [hd_p_eq]; ring
        linarith only [h2c, hdiff_eq]
      have h2c : 2 * (lp.c - c₀) * q_stop ≤ 2 * r * q_stop :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc_lt.le) zero_le_two) hq_stop_pos.le
      have h2r : r + 2 * r * q_stop ≤ d_p / 8 := by
        calc r + 2 * r * q_stop = r * (1 + 2 * q_stop) := by ring
          _ ≤ r * denom := mul_le_mul_of_nonneg_left hdenom_lb hr.le
          _ ≤ m_err := (le_div_iff₀ (by linarith only [hdenom])).1 hr_err
          _ ≤ d_p / 8 := hm_err_dp
      have h2 : lp.s * lp.b + 2 * lp.c * q_stop =
          (s * b₀ + 2 * c₀ * q_stop) + lp.s * (lp.b - b₀) + 2 * (lp.c - c₀) * q_stop := by
        rw [hls]; ring
      have h2rq : 0 ≤ 2 * r * q_stop := by positivity
      linarith only [h2, hdp_lt, h2c, h2r, (abs_le.1 hdiff_s).2, hr, h2rq]
  have hU_neg_ge_qstop : ∀ q ≥ q_stop, lp.U q < 0 := by
    intro q hq
    have hpoly_qstop : lp.σ * lp.R + lp.b_s * q_stop + lp.c_s * q_stop ^ 2 ≤ -m_hi / 2 + m_hi / 16 := by
      have hqs_sing := (abs_le.1 (h_sing_qstop q_stop le_rfl)).2
      have hU_eq_poly : lp.σ * lp.R + lp.b_s * q_stop + lp.c_s * q_stop ^ 2 =
          lp.U q_stop + (lp.A * lp.D / q_stop + lp.D ^ 2 / q_stop ^ 2) := by
        dsimp [LienardParams.U]; ring
      linarith only [hU_approx_qs, hU₀_qstop, hm_err_hi, hqs_sing, hU_eq_poly]
    have hpoly_q : lp.σ * lp.R + lp.b_s * q + lp.c_s * q ^ 2 ≤
        lp.σ * lp.R + lp.b_s * q_stop + lp.c_s * q_stop ^ 2 := by
      have hc_eq : lp.c_s = lp.c := by dsimp [LienardParams.c_s]; rw [hσ1, div_one]
      have hb_eq : lp.b_s = lp.s * lp.b := rfl
      rw [hc_eq, hb_eq]
      have hfac : (lp.σ * lp.R + lp.s * lp.b * q + lp.c * q ^ 2) -
          (lp.σ * lp.R + lp.s * lp.b * q_stop + lp.c * q_stop ^ 2) =
          (q - q_stop) * (lp.s * lp.b + lp.c * (q + q_stop)) := by ring
      have hneg_sec : lp.s * lp.b + lp.c * (q + q_stop) ≤ 0 := by
        have hcq : lp.c * (q - q_stop) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc_nonpos (sub_nonneg.2 hq)
        linarith only [hlin_neg, hcq]
      linarith only [hfac, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hq) hneg_sec]
    have hsing := (abs_le.1 (h_sing_qstop q hq)).1
    have hU_split : lp.U q = (lp.σ * lp.R + lp.b_s * q + lp.c_s * q ^ 2) -
        (lp.A * lp.D / q + lp.D ^ 2 / q ^ 2) := by dsimp [LienardParams.U]; ring
    linarith only [hpoly_qstop, hpoly_q, hsing, hU_split, hm_hi_pos]
  exact ⟨⟨L, p_ν, ⊤, hL_nonneg, hL_eq0, hp_gt_L, WithTop.coe_lt_top _, hL_lo, hL_hi,
    hU_neg, hU_pos_mid, fun q hqp _ => by
      rcases le_or_gt q q_stop with hqs | hqs
      · exact hU_neg_to_qstop q ⟨hqp, hqs⟩
      · exact hU_neg_ge_qstop q hqs.le,
    fun q hq => absurd hq not_top_lt, hUp, hUL_n0⟩,
    hpν_ε, WithTop.coe_lt_top _⟩

private lemma available_well_root_fin_tail_pos {b₀ c₀ s : ℝ} {lp : LienardParams}
    (hσ1 : lp.σ = 1) (hs_abs : |lp.s| = 1) (hc_pos : 0 < lp.c)
    (hR_bound : |lp.R - 1| ≤ 1 / 8) (hb_s_bd : |lp.b_s * (|lp.d|)| ≤ 1 / 64)
    (hc_d2_bd : |lp.c * lp.d ^ 2| ≤ 1 / 128) (hα_bd : |lp.α| ≤ 1 / 16)
    {q_stop L p_ν ε : ℝ} (hq_stop_pos : 0 < q_stop) (hp_lt_qstop : p_ν < q_stop)
    (hL_nonneg : 0 ≤ L) (hL_eq0 : lp.d = 0 ↔ L = 0) (hp_gt_L : L < p_ν)
    (hL_lo : lp.d ≠ 0 → lp.σ * |lp.d| / 2 < L) (hL_hi : lp.d ≠ 0 → L < 2 * lp.σ * |lp.d|)
    (hU_neg : ∀ q ∈ Set.Ioo 0 L, lp.U q < 0) (hU_pos_mid : ∀ q ∈ Set.Ioo L p_ν, 0 < lp.U q)
    (hU_neg_to_qstop : ∀ q ∈ Set.Ioc p_ν q_stop, lp.U q < 0)
    (hUp : lp.U p_ν = 0) (hUL_n0 : lp.d ≠ 0 → lp.U L = 0)
    (hpν_ε : |p_ν - wellPlim b₀ c₀ s c₀| < ε) :
    ∃ wr : WellRootData lp, |wr.p_ν - wellPlim b₀ c₀ s c₀| < ε ∧ (q_stop : WithTop ℝ) < wr.r_ν := by
  obtain ⟨M_far, hM_gt, hU_M⟩ := lp_U_eventually_pos_of_c_pos lp hσ1 hc_pos hq_stop_pos
  let S_far : Set ℝ := { q : ℝ | q_stop < q ∧ 0 ≤ lp.U q }
  have hS_ne : S_far.Nonempty := ⟨M_far, hM_gt, hU_M.le⟩
  have hS_bdd : BddBelow S_far := ⟨q_stop, fun _ hq => hq.1.le⟩
  let r_ν_val : ℝ := sInf S_far
  have hU_cont_all : ContinuousOn lp.U (Set.Ici q_stop) := by
    have hpos : ∀ q ∈ Set.Ici q_stop, q ≠ 0 := fun q hq => (hq_stop_pos.trans_le hq).ne'
    have hfn : lp.U = fun q => lp.σ * lp.R + lp.b_s * q + lp.c_s * q ^ 2 - lp.A * lp.D / q - lp.D ^ 2 / q ^ 2 := rfl
    rw [hfn]
    exact ((((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
      (continuousOn_const.mul (continuousOn_pow 2))).sub
      (continuousOn_const.div continuousOn_id hpos)).sub
      (continuousOn_const.div (continuousOn_pow 2) fun q hq => pow_ne_zero 2 (hpos q hq)))
  have hU_qs_neg : lp.U q_stop < 0 := hU_neg_to_qstop q_stop ⟨hp_lt_qstop, le_rfl⟩
  have hr_gt_qstop : q_stop < r_ν_val := by
    have hnhds : ∀ᶠ q in 𝓝[≥] q_stop, lp.U q < 0 :=
      (hU_cont_all q_stop (Set.mem_Ici.2 le_rfl)).tendsto (Iio_mem_nhds hU_qs_neg)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ_r, hδ_r_pos, hδ_r⟩ := hnhds
    have hle : q_stop + δ_r / 2 ≤ r_ν_val := le_csInf hS_ne fun q hq => by
      by_contra hlt
      push Not at hlt
      have hdist : dist q q_stop < δ_r := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hq.1.le)]; linarith only [hlt, hδ_r_pos]
      exact (hδ_r hdist hq.1.le).not_ge hq.2
    linarith only [hle, hδ_r_pos]
  have hUr : lp.U r_ν_val = 0 := by
    have hcont_at : ContinuousAt lp.U r_ν_val := hU_cont_all.continuousAt (Ici_mem_nhds hr_gt_qstop)
    refine le_antisymm ?_ ?_
    · by_contra hgt
      push Not at hgt
      obtain ⟨δ_r, hδ_r_pos, hδ_r⟩ := Metric.eventually_nhds_iff.1 (hcont_at.tendsto (Ioi_mem_nhds hgt))
      let q_test := max ((q_stop + r_ν_val) / 2) (r_ν_val - δ_r / 2)
      have hq_test_lt : q_test < r_ν_val := max_lt (by linarith only [hr_gt_qstop]) (by linarith only [hδ_r_pos])
      have hq_test_gt : q_stop < q_test := lt_of_lt_of_le (by linarith only [hr_gt_qstop]) (le_max_left _ _)
      have hq_test_dist : dist q_test r_ν_val < δ_r := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hq_test_lt), neg_sub]
        linarith only [le_max_right ((q_stop + r_ν_val) / 2) (r_ν_val - δ_r / 2), hδ_r_pos]
      exact hq_test_lt.not_ge (csInf_le hS_bdd ⟨hq_test_gt, (hδ_r hq_test_dist).le⟩)
    · by_contra hlt
      push Not at hlt
      obtain ⟨δ_r, hδ_r_pos, hδ_r⟩ := Metric.eventually_nhds_iff.1 (hcont_at.tendsto (Iio_mem_nhds hlt))
      obtain ⟨q, hq_mem, hq_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith only [hδ_r_pos] : r_ν_val < r_ν_val + δ_r)
      have hr_le_q : r_ν_val ≤ q := csInf_le hS_bdd hq_mem
      have hq_dist : dist q r_ν_val < δ_r := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr_le_q)]; linarith only [hq_lt]
      exact (hδ_r hq_dist).not_ge hq_mem.2
  have hU_neg_qstop_r : ∀ q ∈ Set.Icc q_stop r_ν_val, q < r_ν_val → lp.U q < 0 := fun q hq hq_lt => by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hq.1 with rfl | hgt
    · exact hU_qs_neg.not_ge hge
    · exact hq_lt.not_ge (csInf_le hS_bdd ⟨hgt, hge⟩)
  have hU_pos_far : ∀ q : ℝ, (r_ν_val : WithTop ℝ) < (q : WithTop ℝ) → 0 < lp.U q := by
    intro q hq_top
    have hq_gt : r_ν_val < q := WithTop.coe_lt_coe.1 hq_top
    have hq_pos : 0 < q := (hq_stop_pos.trans hr_gt_qstop).trans hq_gt
    by_contra hle
    push Not at hle
    obtain ⟨q_root, hq_root_ge, hUq_root⟩ : ∃ q_root ≥ q, lp.U q_root = 0 := by
      rcases eq_or_lt_of_le hle with h0 | hlt
      · exact ⟨q, le_rfl, h0⟩
      · obtain ⟨M₂, hM₂_gt, hU_M₂⟩ := lp_U_eventually_pos_of_c_pos lp hσ1 hc_pos hq_pos
        have hcont_seg : ContinuousOn lp.U (Set.Icc q M₂) :=
          hU_cont_all.mono (fun _ hx => (hr_gt_qstop.le.trans hq_gt.le).trans hx.1)
        obtain ⟨q_r, hqr_mem, hqr0⟩ := intermediate_value_Icc hM₂_gt.le hcont_seg ⟨hlt.le, hU_M₂.le⟩
        exact ⟨q_r, hqr_mem.1, hqr0⟩
    have hqr_gt : r_ν_val < q_root := hq_gt.trans_le hq_root_ge
    have h_isRoot : ∀ x > 0, lp.U x = 0 → (LienardParams.quarticU lp).IsRoot x := fun x hx hUx => by
      rw [Polynomial.IsRoot, LienardParams.quarticU_eval]
      have hq := lp.U_eq_quartic hx
      rw [hσ1, one_mul, hUx, mul_zero] at hq
      simpa using hq.symm
    by_cases hd0 : lp.d = 0
    · let Q₂ : Polynomial ℝ := Polynomial.C lp.c * Polynomial.X ^ 2 +
        Polynomial.C (lp.s * lp.b) * Polynomial.X + Polynomial.C lp.R
      have hQ₂_ne : Q₂ ≠ 0 := fun h => by
        have h2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) h
        simp [Q₂] at h2; exact hc_pos.ne' h2
      have hQ₂_deg : Q₂.natDegree ≤ 2 := by unfold Q₂; compute_degree!
      have hQ₂_root : ∀ x > 0, lp.U x = 0 → Q₂.IsRoot x := fun x hx hUx => by
        have h1 : lp.U x = Q₂.eval x := by
          dsimp [Q₂, LienardParams.U, LienardParams.b_s, LienardParams.c_s, LienardParams.A, LienardParams.D]
          rw [hσ1, one_mul, div_one, hd0]; simp; ring
        rwa [Polynomial.IsRoot, ← h1]
      have hp_pos' : 0 < p_ν := hL_nonneg.trans_lt hp_gt_L
      have hr_pos' : 0 < r_ν_val := hq_stop_pos.trans hr_gt_qstop
      have hq_pos' : 0 < q_root := hr_pos'.trans hqr_gt
      have hp_lt_r : p_ν < r_ν_val := hp_lt_qstop.trans hr_gt_qstop
      let S : Finset ℝ := {p_ν, r_ν_val, q_root}
      have hS_card : S.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hqr_gt.ne]
        · simp [hp_lt_r.ne, (hp_lt_r.trans hqr_gt).ne]
      have hS_roots : ∀ x ∈ S, Q₂.IsRoot x := fun x hx => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · rw [h]; exact hQ₂_root p_ν hp_pos' hUp
        · rw [h]; exact hQ₂_root r_ν_val hr_pos' hUr
        · rw [h]; exact hQ₂_root q_root hq_pos' hUq_root
      have hle := LienardParams.card_roots_le_of_natDegree_le hQ₂_ne hS_roots
      omega
    · have hd2_pos : 0 < lp.d ^ 2 := sq_pos_of_ne_zero hd0
      have hQ_0 : (LienardParams.quarticU lp).eval 0 < 0 := by
        rw [LienardParams.quarticU_eval]; simp; exact hd2_pos
      have hQ_neg2d : 0 < (LienardParams.quarticU lp).eval (-2 * |lp.d|) := by
        rw [LienardParams.quarticU_eval]
        have hR_lo : 7 / 8 ≤ lp.R := by linarith only [(abs_le.1 hR_bound).1]
        have t1 : -(1 / 8) * lp.d ^ 2 ≤ lp.c * (-2 * |lp.d|) ^ 4 := by
          have h4 : (-2 * |lp.d|) ^ 4 = 16 * lp.d ^ 2 * lp.d ^ 2 := by
            rw [mul_pow, show (-2 : ℝ) ^ 4 = 16 by norm_num, show |lp.d| ^ 4 = (|lp.d| ^ 2) ^ 2 by ring, sq_abs]; ring
          rw [h4, show lp.c * (16 * lp.d ^ 2 * lp.d ^ 2) = 16 * (lp.c * lp.d ^ 2) * lp.d ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.1 hc_d2_bd).1]) hd2_pos.le
        have t2 : -(1 / 8) * lp.d ^ 2 ≤ lp.s * lp.b * (-2 * |lp.d|) ^ 3 := by
          have h3 : (-2 * |lp.d|) ^ 3 = -8 * |lp.d| * lp.d ^ 2 := by
            rw [mul_pow, show (-2 : ℝ) ^ 3 = -8 by norm_num, pow_succ, sq_abs]; ring
          rw [h3, show lp.s * lp.b * (-8 * |lp.d| * lp.d ^ 2) = -8 * (lp.b_s * |lp.d|) * lp.d ^ 2 by
            dsimp [LienardParams.b_s]; ring]
          exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.1 hb_s_bd).2]) hd2_pos.le
        have t3 : (7 / 2) * lp.d ^ 2 ≤ lp.R * (-2 * |lp.d|) ^ 2 := by
          rw [mul_pow, show (-2 : ℝ) ^ 2 = 4 by norm_num, sq_abs, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith only [hR_lo] : (7 / 2 : ℝ) ≤ lp.R * 4) hd2_pos.le
        have t4 : -(1 / 8) * lp.d ^ 2 ≤ -(lp.s * lp.α * lp.d * (-2 * |lp.d|)) := by
          have h_abs : |lp.s * lp.α * lp.d * (-2 * |lp.d|)| ≤ (1 / 8) * lp.d ^ 2 := by
            rw [abs_mul, abs_mul, abs_mul, hs_abs, one_mul, abs_mul, abs_neg,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_abs]
            calc |lp.α| * |lp.d| * (2 * |lp.d|) = 2 * |lp.α| * |lp.d| ^ 2 := by ring
              _ ≤ 2 * (1 / 16) * lp.d ^ 2 := by rw [sq_abs]; exact mul_le_mul_of_nonneg_right (by linarith only [hα_bd]) hd2_pos.le
              _ = (1 / 8) * lp.d ^ 2 := by ring
          linarith only [(abs_le.1 h_abs).2]
        linarith only [t1, t2, t3, t4, hd2_pos]
      have hQ_cont : Continuous (fun x => (LienardParams.quarticU lp).eval x) := by
        simp_rw [LienardParams.quarticU_eval]; fun_prop
      obtain ⟨X_neg, hXn_Icc, hXn_0⟩ := intermediate_value_Icc' (by linarith only [abs_nonneg lp.d] : -2 * |lp.d| ≤ 0)
        hQ_cont.continuousOn ⟨hQ_0.le, hQ_neg2d.le⟩
      have hXn_lt0 : X_neg < 0 := lt_of_le_of_ne hXn_Icc.2 fun h => hQ_0.ne (h ▸ hXn_0)
      have hL_pos' : 0 < L := lt_of_le_of_lt (by positivity) (hL_lo hd0)
      have hr_pos' : 0 < r_ν_val := hq_stop_pos.trans hr_gt_qstop
      have hp_lt_r : p_ν < r_ν_val := hp_lt_qstop.trans hr_gt_qstop
      let S : Finset ℝ := {X_neg, L, p_ν, r_ν_val, q_root}
      have hS_card : S.card = 5 := by
        have hXL : X_neg < L := hXn_lt0.trans hL_pos'
        have hXp : X_neg < p_ν := hXL.trans hp_gt_L
        have hXr : X_neg < r_ν_val := hXp.trans hp_lt_r
        have hXq : X_neg < q_root := hXr.trans hqr_gt
        have hLr : L < r_ν_val := hp_gt_L.trans hp_lt_r
        have hLq : L < q_root := hLr.trans hqr_gt
        have hpq : p_ν < q_root := hp_lt_r.trans hqr_gt
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hqr_gt.ne]
        · simp [hp_lt_r.ne, hpq.ne]
        · simp [hp_gt_L.ne, hLr.ne, hLq.ne]
        · simp [hXL.ne, hXp.ne, hXr.ne, hXq.ne]
      have hS_roots : ∀ x ∈ S, (LienardParams.quarticU lp).IsRoot x := fun x hx => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h | h | h
        · rw [h]; exact hXn_0
        · rw [h]; exact h_isRoot L hL_pos' (hUL_n0 hd0)
        · rw [h]; exact h_isRoot p_ν (hL_pos'.trans hp_gt_L) hUp
        · rw [h]; exact h_isRoot r_ν_val hr_pos' hUr
        · rw [h]; exact h_isRoot q_root (hr_pos'.trans hqr_gt) hUq_root
      have hle := (LienardParams.card_roots_le_of_natDegree_le
        (LienardParams.quarticU_ne_zero lp hc_pos.ne') hS_roots).trans (LienardParams.quarticU_natDegree_le lp)
      omega
  exact ⟨⟨L, p_ν, r_ν_val, hL_nonneg, hL_eq0, hp_gt_L, WithTop.coe_lt_coe.2 (hp_lt_qstop.trans hr_gt_qstop),
    hL_lo, hL_hi, hU_neg, hU_pos_mid, fun q hqp hqr => by
      rcases le_or_gt q q_stop with hqs | hqs
      · exact hU_neg_to_qstop q ⟨hqp, hqs⟩
      · exact hU_neg_qstop_r q ⟨hqs.le, (WithTop.coe_lt_coe.1 hqr).le⟩ (WithTop.coe_lt_coe.1 hqr),
    hU_pos_far, hUp, hUL_n0⟩,
    hpν_ε, WithTop.coe_lt_coe.2 hr_gt_qstop⟩

/-- `WellRootData` in a finite well (`s = 1`, or `s = -1 ∧ c₀ < 0`). -/
lemma available_well_root_structure_fin {b₀ c₀ s : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (hfin : ¬ (s = -1 ∧ c₀ = 0)) (havail : ¬ (s = -1 ∧ 0 < c₀))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∃ q_stop : ℝ,
      wellZlim b₀ c₀ s c₀ < q_stop ∧ 0 < wellV0 b₀ c₀ s c₀ q_stop ∧
      ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
        ∃ hk : 0 < p.k,
          let lp := wellLienard c₀ s hs p hk
          ∃ wr : WellRootData lp, |wr.p_ν - wellPlim b₀ c₀ s c₀| < ε ∧
            (q_stop : WithTop ℝ) < wr.r_ν := by
  have havail_full : ¬ isUnavailableSide b₀ c₀ s c₀ := by
    rintro ⟨rfl, h1 | ⟨h2, _⟩⟩
    · exact havail ⟨rfl, h1⟩
    · exact hfin ⟨rfl, h2⟩
  have bv := validBaseParams_mul_side hval hs havail hfin
  have hnot_dist : ¬ (s = -1 ∧ c₀ = 0 ∧ c₀ < 0) := fun h => hfin ⟨h.1, h.2.1⟩
  obtain ⟨hp_pos, hp_lt_ζ, _, _, q_stop, hq_stop_gt, hV_stop_pos, hV_der_neg_prop⟩ :=
    well_limit_props hval hs havail_full
  have hp_eq : wellPlim b₀ c₀ s c₀ = baseCenterX (s * b₀) c₀ := if_neg hnot_dist
  have hζ_eq : wellZlim b₀ c₀ s c₀ = baseFirstRoot (s * b₀) c₀ := if_neg hnot_dist
  let p_lim := wellPlim b₀ c₀ s c₀
  let ζ_lim := wellZlim b₀ c₀ s c₀
  let U₀ : ℝ → ℝ := fun q => 1 + (s * b₀) * q + c₀ * q ^ 2
  have hU₀_cont : Continuous U₀ := by dsimp [U₀]; fun_prop
  have hU₀_p : U₀ p_lim = 0 := by
    dsimp [U₀, p_lim]; rw [hp_eq]; exact baseCenterX_eq bv
  have hU₀'_p_neg : s * b₀ + 2 * c₀ * p_lim < 0 := by
    rw [show p_lim = baseCenterX (s * b₀) c₀ from hp_eq]
    rcases eq_or_ne c₀ 0 with hc0 | hc0
    · rcases bv with hlt | ⟨_, hb⟩ | ⟨hgt, _⟩
      · exact absurd hc0 hlt.ne
      · simpa [hc0] using hb
      · exact absurd hc0 hgt.ne'
    · have hD : 0 < (s * b₀) ^ 2 - 4 * c₀ := by
        rcases bv with hlt | ⟨h0, _⟩ | ⟨_, _, h16⟩
        · have := sq_nonneg (s * b₀); linarith
        · exact absurd h0 hc0
        · nlinarith
      have hdef : baseCenterX (s * b₀) c₀ =
          ((s * b₀) + Real.sqrt ((s * b₀) ^ 2 - 4 * c₀)) / (-2 * c₀) := by
        unfold baseCenterX; rw [if_neg hc0]
      rw [hdef]
      have h1 : s * b₀ + 2 * c₀ * (((s * b₀) + Real.sqrt ((s * b₀) ^ 2 - 4 * c₀)) / (-2 * c₀)) =
          -Real.sqrt ((s * b₀) ^ 2 - 4 * c₀) := by field_simp [hc0]; ring
      rw [h1]
      exact neg_lt_zero.2 (Real.sqrt_pos.2 hD)
  have hU₀_pos_left : ∀ q ∈ Set.Ico 0 p_lim, 0 < U₀ q := by
    intro q hq
    rcases eq_or_lt_of_le hq.1 with rfl | _
    · simp [U₀]
    · have hsub : 0 < p_lim - q := sub_pos.2 hq.2
      have hfac : U₀ q = (p_lim - q) * (-(s * b₀) - c₀ * (q + p_lim)) := by
        dsimp [U₀] at hU₀_p ⊢; linear_combination hU₀_p
      have hlin : 0 < -(s * b₀) - c₀ * (q + p_lim) := by
        rcases le_or_gt c₀ 0 with hc_le | hc_pos
        · have hlin2 : (-(s * b₀) - c₀ * (q + p_lim)) * p_lim = 1 - c₀ * q * p_lim := by
            dsimp [U₀] at hU₀_p; linear_combination -hU₀_p
          have hpos_rhs : 0 < 1 - c₀ * q * p_lim := by
            have hnonneg : 0 ≤ (-c₀) * q * p_lim :=
              mul_nonneg (mul_nonneg (neg_nonneg.2 hc_le) hq.1) hp_pos.le
            linarith
          nlinarith [hp_pos]
        · have : 0 < -(s * b₀) - 2 * c₀ * p_lim := by linarith
          nlinarith [hq.2, hc_pos]
      rw [hfac]; exact mul_pos hsub hlin
  have hU₀_neg_right : ∀ q ∈ Set.Ioc p_lim q_stop, U₀ q < 0 := by
    intro q hq
    by_contra hge
    push Not at hge
    have hV_deriv : HasDerivAt (wellV0 b₀ c₀ s c₀) (-U₀ q) q := by
      have : wellV0 b₀ c₀ s c₀ = fun x => -(x * baseF (s * b₀) c₀ x) := funext fun x => by
        rw [wellV0, if_neg hnot_dist]; ring
      rw [this]
      convert (hasDerivAt_x_mul_baseF (s * b₀) c₀ q).neg using 1
    have heq := hV_der_neg_prop q ⟨hq.1.le, hq.2⟩ (by rw [hV_deriv.deriv, neg_neg]; exact hge)
    exact hq.1.ne' heq
  -- Shrink `ε'` so `[p_lim - ε', p_lim + ε'] ⊂ (0, q_stop)` and `s * b₀ + 2 * c₀ * q < -( |U₀'_p| / 2 )` there
  let d_p := -(s * b₀ + 2 * c₀ * p_lim)
  have hd_p : 0 < d_p := neg_pos.2 hU₀'_p_neg
  let ε' := min ε (min (p_lim / 4) (min ((q_stop - p_lim) / 4) (d_p / (8 * (|c₀| + 1)))))
  have hε' : 0 < ε' := lt_min hε (lt_min (by positivity) (lt_min (by linarith [hp_lt_ζ, hq_stop_gt]) (by positivity)))
  let p_lo := p_lim - ε'
  let p_hi := p_lim + ε'
  have hp_lo_pos : 0 < p_lo := by dsimp [p_lo]; linarith [show ε' ≤ p_lim / 4 from (min_le_right _ _).trans (min_le_left _ _)]
  have hp_hi_lt : p_hi < q_stop := by
    dsimp [p_hi]
    linarith [show ε' ≤ (q_stop - p_lim) / 4 from (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      hp_lt_ζ, hq_stop_gt]
  let scale : ℝ := |b₀| + |c₀| + 1
  have hscale : 1 ≤ scale := by dsimp [scale]; linarith [abs_nonneg b₀, abs_nonneg c₀]
  let q_mid : ℝ := min (p_lo / 2) (1 / (8 * scale))
  have hq_mid_pos : 0 < q_mid := lt_min (by positivity) (by positivity)
  -- Compact extreme values of `U₀` on `[q_mid, p_lo]` and `[p_hi, q_stop]`
  obtain ⟨q₁, hq₁_mem, hq₁_min⟩ := (isCompact_Icc (a := q_mid) (b := p_lo)).exists_isMinOn
    ⟨q_mid, left_mem_Icc.2 (by linarith [show q_mid ≤ p_lo / 2 from min_le_left _ _, hp_lo_pos])⟩
    hU₀_cont.continuousOn
  let m_lo := U₀ q₁
  have hm_lo_pos : 0 < m_lo :=
    hU₀_pos_left q₁ ⟨by linarith [hq₁_mem.1],
      by linarith [hq₁_mem.2, min_le_left (p_lo / 2) (1 / (8 * scale))]⟩
  obtain ⟨q₂, hq₂_mem, hq₂_max⟩ := (isCompact_Icc (a := p_hi) (b := q_stop)).exists_isMaxOn
    ⟨q_stop, right_mem_Icc.2 hp_hi_lt.le⟩ hU₀_cont.continuousOn
  let m_hi := -(U₀ q₂)
  have hm_hi_pos : 0 < m_hi := neg_pos.2 (hU₀_neg_right q₂ ⟨by linarith [hq₂_mem.1], hq₂_mem.2⟩)
  let m_err := min (m_lo / 2) (min (m_hi / 2) (d_p / 8))
  have hm_err : 0 < m_err := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let denom : ℝ := 128 * scale * (q_stop + 1) ^ 2 + 16 / q_mid ^ 2
  have hdenom : 1 ≤ denom := by
    have : 0 ≤ 128 * scale * (q_stop + 1) ^ 2 := by positivity
    have hq_le1 : q_mid ≤ 1 / 8 := (min_le_right _ _).trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    have hq2_le : q_mid ^ 2 ≤ 1 := by nlinarith
    have : 16 ≤ 16 / q_mid ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hq_mid_pos)]; linarith
    linarith
  let c_lim : ℝ := if c₀ = 0 then 1 else |c₀| / 2
  have hc_lim : 0 < c_lim := by dsimp [c_lim]; split_ifs with h <;> simp [h, abs_pos]
  let r := min (q_mid / 4) (min (m_err / denom) (min (c_lim) (1 / (128 * scale))))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity) (lt_min hc_lim (by positivity)))
  refine ⟨r, hr, q_stop, hq_stop_gt, hV_stop_pos, fun p hp => ?_⟩
  have hcomp := NormalParams.norm_components_le (p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩)
  have hdist : ‖p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩‖ < r := by simpa [dist_eq_norm] using hp
  have hk_lt : |p.k - 2| < r := (hcomp.1).trans_lt hdist
  have hρ_lt : |p.ρ - 1| < r := (hcomp.2.1).trans_lt hdist
  have hb_lt : |p.b - b₀| < r := (hcomp.2.2.1).trans_lt hdist
  have hc_lt : |p.c - c₀| < r := (hcomp.2.2.2.1).trans_lt hdist
  have hd_lt : |p.d| < r := by simpa using (hcomp.2.2.2.2.1).trans_lt hdist
  have hα_lt : |p.α| < r := by simpa using (hcomp.2.2.2.2.2.1).trans_lt hdist
  have hβ_lt : |p.β| < r := by simpa using (hcomp.2.2.2.2.2.2).trans_lt hdist
  have hr_qmid : r ≤ q_mid / 4 := min_le_left _ _
  have hr_err : r ≤ m_err / denom := (min_le_right _ _).trans (min_le_left _ _)
  have hr_clim : r ≤ c_lim := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_sc : r ≤ 1 / (128 * scale) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr1 : r ≤ 1 / 128 := hr_sc.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  have hk_pos : 0 < p.k := by linarith [(abs_lt.1 hk_lt).1, hr1]
  refine ⟨hk_pos, ?_⟩
  let lp := wellLienard c₀ s hs p hk_pos
  have hls : lp.s = s := rfl
  have hlb : lp.b = p.b := rfl
  have hlc : lp.c = p.c := rfl
  have hld : lp.d = p.d := rfl
  have hnot_dist_p : ¬ (s = -1 ∧ c₀ = 0 ∧ p.c < 0) := fun h => hfin ⟨h.1, h.2.1⟩
  have hσ1 : lp.σ = 1 := wellLienard_sigma_fin hnot_dist_p
  have hδ1 : lp.δ = 1 := by
    have hδ_eq : lp.δ = wellDelta c₀ s p := rfl
    rw [hδ_eq]; dsimp only [wellDelta]; rw [if_neg hnot_dist_p]
  have hs_abs : |lp.s| = 1 := by rw [hls]; rcases hs with h1 | h1 <;> simp [h1]
  have hR_m1 : |lp.R - 1| ≤ 2 * r := by
    have hR_eq : lp.R - 1 = (p.ρ - 1) - p.β * p.d := by
      change (p.ρ - p.β * p.d) - 1 = (p.ρ - 1) - p.β * p.d; ring
    rw [hR_eq]
    have hbd : |p.β * p.d| ≤ r := by
      rw [abs_mul]
      calc |p.β| * |p.d| ≤ r * r := mul_le_mul hβ_lt.le hd_lt.le (abs_nonneg _) hr.le
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right (by linarith only [hr1]) hr.le
        _ = r := one_mul r
    exact (abs_sub _ _).trans (by linarith only [hρ_lt, hbd])
  have hR_bound : |lp.R - 1| ≤ 1 / 8 := hR_m1.trans (by linarith only [hr1])
  have hb_s_bd : |lp.b_s * (|lp.d|)| ≤ 1 / 64 := by
    have hb_bd : |lp.b_s| ≤ scale := by
      have hbs_eq : lp.b_s = lp.s * p.b := rfl
      rw [hbs_eq, abs_mul, hs_abs, one_mul]
      calc |p.b| ≤ |b₀| + |p.b - b₀| := by simpa using abs_add_le b₀ (p.b - b₀)
        _ ≤ |b₀| + 1 := by linarith only [hb_lt, hr1]
        _ ≤ scale := by dsimp [scale]; linarith only [abs_nonneg c₀]
    rw [abs_mul, abs_abs, hld]
    have hsc_ne : scale ≠ 0 := by linarith only [hscale]
    calc |lp.b_s| * |p.d| ≤ scale * (1 / (128 * scale)) :=
          mul_le_mul hb_bd (hd_lt.le.trans hr_sc) (abs_nonneg _) (by positivity)
      _ = 1 / 128 := by field_simp [hsc_ne]
      _ ≤ 1 / 64 := by norm_num
  have hc_d2_bd : |lp.c * lp.d ^ 2| ≤ 1 / 128 := by
    have hc_bd : |lp.c| ≤ scale := by
      rw [hlc]
      calc |p.c| ≤ |c₀| + |p.c - c₀| := by simpa using abs_add_le c₀ (p.c - c₀)
        _ ≤ |c₀| + 1 := by linarith only [hc_lt, hr1]
        _ ≤ scale := by dsimp [scale]; linarith only [abs_nonneg b₀]
    rw [abs_mul, abs_pow, hld]
    have hd1 : |p.d| ≤ 1 := hd_lt.le.trans (hr1.trans (by norm_num))
    have hd2 : |p.d| ^ 2 ≤ 1 / (128 * scale) := by
      calc |p.d| ^ 2 = |p.d| * |p.d| := sq _
        _ ≤ 1 * |p.d| := mul_le_mul_of_nonneg_right hd1 (abs_nonneg _)
        _ = |p.d| := one_mul _
        _ ≤ 1 / (128 * scale) := hd_lt.le.trans hr_sc
    have hsc_ne : scale ≠ 0 := by linarith only [hscale]
    calc |lp.c| * |p.d| ^ 2 ≤ scale * (1 / (128 * scale)) :=
          mul_le_mul hc_bd hd2 (sq_nonneg _) (by positivity)
      _ = 1 / 128 := by field_simp [hsc_ne]
  have hα_bd : |lp.α| ≤ 1 / 16 := hα_lt.le.trans (hr1.trans (by norm_num))
  obtain ⟨L, hL_0, hL_n0, hU_neg, hU_pos_loc⟩ :=
    lp.exists_small_root_L hR_bound hb_s_bd hc_d2_bd hα_bd
  have hL_lt_qmid : L < q_mid := by
    by_cases hd0 : lp.d = 0
    · rw [hL_0 hd0]; exact hq_mid_pos
    · have := (hL_n0 hd0).2.1
      rw [hσ1, mul_one, hld] at this
      linarith only [this, hd_lt, hr_qmid, hq_mid_pos]
  -- Positivity on `(L, q_mid]`
  have hU_pos_qmid : ∀ q ∈ Set.Ioc L q_mid, 0 < lp.U q := by
    intro q hq
    rcases le_or_gt q (2 * lp.σ * |lp.d|) with hle | hgt
    · exact hU_pos_loc q ⟨hq.1, hle⟩
    · have hq_pos : 0 < q := lt_of_le_of_lt (mul_nonneg (mul_nonneg (by norm_num) lp.hσ_pos.le) (abs_nonneg _)) hgt
      have hq_ge : 2 * |lp.d| < q := by rwa [hσ1, mul_one] at hgt
      have hquart := lp.U_eq_quartic hq_pos
      rw [hσ1, one_mul] at hquart
      have hR_lo : 7 / 8 ≤ lp.R := by linarith [(abs_le.1 hR_bound).1]
      have hquad1 : 0 ≤ lp.R / 2 * q ^ 2 - lp.s * lp.α * lp.d * q - lp.d ^ 2 := by
        have h_abs : |lp.d| * q ≤ q ^ 2 / 2 := by
          calc |lp.d| * q ≤ (q / 2) * q := mul_le_mul_of_nonneg_right (by linarith [hq_ge]) hq_pos.le
            _ = q ^ 2 / 2 := by ring
        have h1 : -(q ^ 2 / 32) ≤ -(lp.s * lp.α * lp.d * q) := by
          have h_le1 : lp.s * lp.α * lp.d * q ≤ |lp.s| * |lp.α| * |lp.d| * q := by
            calc lp.s * lp.α * lp.d * q ≤ |lp.s * lp.α * lp.d * q| := le_abs_self _
              _ = |lp.s| * |lp.α| * |lp.d| * |q| := by rw [abs_mul, abs_mul, abs_mul]
              _ = |lp.s| * |lp.α| * |lp.d| * q := by rw [abs_of_pos hq_pos]
          rw [hs_abs, one_mul] at h_le1
          have h_le2 : |lp.α| * |lp.d| * q ≤ (1 / 16) * (|lp.d| * q) := by
            have h0 : |lp.α| * |lp.d| ≤ (1 / 16) * |lp.d| := mul_le_mul_of_nonneg_right hα_bd (abs_nonneg _)
            calc |lp.α| * |lp.d| * q ≤ ((1 / 16) * |lp.d|) * q := mul_le_mul_of_nonneg_right h0 hq_pos.le
              _ = (1 / 16) * (|lp.d| * q) := by ring
          linarith
        have h2 : lp.d ^ 2 ≤ q ^ 2 / 4 := by
          calc lp.d ^ 2 = |lp.d| * |lp.d| := by rw [← sq_abs lp.d, sq]
            _ ≤ (q / 2) * (q / 2) := mul_le_mul (by linarith) (by linarith) (abs_nonneg _) (by positivity)
            _ = q ^ 2 / 4 := by ring
        have hR_q2 : (7 / 16) * q ^ 2 ≤ lp.R / 2 * q ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg q)
        linarith [sq_nonneg q]
      have hquad2 : 0 < lp.R / 2 + lp.s * lp.b * q + lp.c * q ^ 2 := by
        have hq_sc : q ≤ 1 / (8 * scale) := hq.2.trans (min_le_right _ _)
        have hq_1 : q ≤ 1 := hq_sc.trans (div_le_self zero_le_one (by linarith))
        have hb_le : |lp.s * lp.b| ≤ scale := by
          rw [abs_mul, hs_abs, one_mul]
          calc |p.b| ≤ |b₀| + |p.b - b₀| := by simpa using abs_add_le b₀ (p.b - b₀)
            _ ≤ |b₀| + 1 := by linarith [hb_lt, hr1]
            _ ≤ scale := by dsimp [scale]; linarith [abs_nonneg c₀]
        have hc_le : |lp.c| ≤ scale := by
          calc |p.c| ≤ |c₀| + |p.c - c₀| := by simpa using abs_add_le c₀ (p.c - c₀)
            _ ≤ |c₀| + 1 := by linarith [hc_lt, hr1]
            _ ≤ scale := by dsimp [scale]; linarith [abs_nonneg b₀]
        have t1 : -((lp.s * lp.b) * q) ≤ scale * (1 / (8 * scale)) := by
          calc -((lp.s * lp.b) * q) ≤ |lp.s * lp.b * q| := neg_le_abs _
            _ = |lp.s * lp.b| * q := by rw [abs_mul, abs_of_pos hq_pos]
            _ ≤ scale * (1 / (8 * scale)) := mul_le_mul hb_le hq_sc hq_pos.le (by positivity)
        have t2 : -(lp.c * q ^ 2) ≤ scale * (1 / (8 * scale)) := by
          have hq2_sc : q ^ 2 ≤ 1 / (8 * scale) :=
            calc q ^ 2 = q * q := sq q
              _ ≤ 1 * (1 / (8 * scale)) := mul_le_mul hq_1 hq_sc hq_pos.le zero_le_one
              _ = 1 / (8 * scale) := one_mul _
          calc -(lp.c * q ^ 2) ≤ |lp.c * q ^ 2| := neg_le_abs _
            _ = |lp.c| * q ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg q)]
            _ ≤ scale * (1 / (8 * scale)) := mul_le_mul hc_le hq2_sc (sq_nonneg q) (by positivity)
        have h_18 : scale * (1 / (8 * scale)) = 1 / 8 := by
          have hsc_ne : scale ≠ 0 := by linarith only [hscale]
          field_simp [hsc_ne]
        linarith only [t1, t2, hR_lo, h_18]
      have hfac : lp.c * q ^ 4 + lp.s * lp.b * q ^ 3 + lp.R * q ^ 2 - lp.s * lp.α * lp.d * q - lp.d ^ 2 =
          (lp.R / 2 * q ^ 2 - lp.s * lp.α * lp.d * q - lp.d ^ 2) +
          q ^ 2 * (lp.R / 2 + lp.s * lp.b * q + lp.c * q ^ 2) := by ring
      rw [hfac] at hquart
      have hq2U : 0 < q ^ 2 * lp.U q := by
        rw [hquart, one_mul]
        have hprod : 0 < q ^ 2 * (lp.R / 2 + lp.s * lp.b * q + lp.c * q ^ 2) :=
          mul_pos (sq_pos_of_pos hq_pos) hquad2
        linarith only [hquad1, hprod]
      exact pos_of_mul_pos_right hq2U (sq_nonneg q)
  -- Uniform error bound `|lp.U q - U₀ q| ≤ m_err` on `[q_mid, q_stop]`
  have hU_approx : ∀ q ∈ Set.Icc q_mid q_stop, |lp.U q - U₀ q| ≤ m_err := by
    intro q hq
    have hq_pos : 0 < q := hq_mid_pos.trans_le hq.1
    have hdiff : lp.U q - U₀ q =
        (lp.R - 1) + lp.s * (lp.b - b₀) * q + (lp.c - c₀) * q ^ 2 -
        lp.A * lp.D / q - lp.D ^ 2 / q ^ 2 := by
      dsimp only [LienardParams.U, LienardParams.b_s, LienardParams.c_s, U₀]
      have hs_eq : lp.s = s := rfl
      rw [hσ1, one_mul, div_one, hs_eq]; ring
    have t1 : |lp.R - 1| ≤ 2 * r := hR_m1
    have t2 : |lp.s * (lp.b - b₀) * q| ≤ r * q_stop := by
      rw [abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos hq_pos]
      exact mul_le_mul hb_lt.le hq.2 hq_pos.le hr.le
    have t3 : |(lp.c - c₀) * q ^ 2| ≤ r * q_stop ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg q)]
      exact mul_le_mul hc_lt.le (pow_le_pow_left₀ hq_pos.le hq.2 2) (sq_nonneg q) hr.le
    have t4 : |lp.A * lp.D / q| ≤ r / q_mid := by
      have hAD : lp.A * lp.D = lp.s * lp.α * lp.d := by
        dsimp [LienardParams.A, LienardParams.D]; rw [hδ1]; ring
      rw [hAD, abs_div, abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos hq_pos]
      have hnum : |lp.α| * |lp.d| ≤ r := by
        have hd1 : |lp.d| ≤ 1 := hd_lt.le.trans (hr1.trans (by norm_num))
        calc |lp.α| * |lp.d| ≤ r * 1 := mul_le_mul hα_lt.le hd1 (abs_nonneg _) hr.le
          _ = r := mul_one r
      exact (div_le_div_of_nonneg_right hnum hq_pos.le).trans
        (div_le_div_of_nonneg_left hr.le hq_mid_pos hq.1)
    have t5 : |lp.D ^ 2 / q ^ 2| ≤ r / q_mid ^ 2 := by
      have hD2 : lp.D ^ 2 = lp.d ^ 2 := by
        dsimp [LienardParams.D]; rw [hδ1]; ring_nf; rw [lp.hs_sq]; ring
      rw [hD2, abs_div, abs_of_nonneg (sq_nonneg lp.d), abs_of_pos (sq_pos_of_pos hq_pos)]
      have hd2 : lp.d ^ 2 ≤ r := by
        have hd1 : |lp.d| ≤ 1 := hd_lt.le.trans (hr1.trans (by norm_num))
        calc lp.d ^ 2 = |lp.d| * |lp.d| := by rw [← sq_abs lp.d, sq]
          _ ≤ 1 * r := mul_le_mul hd1 hd_lt.le (abs_nonneg _) zero_le_one
          _ = r := one_mul r
      exact (div_le_div_of_nonneg_right hd2 (sq_nonneg q)).trans
        (div_le_div_of_nonneg_left hr.le (sq_pos_of_pos hq_mid_pos)
          (pow_le_pow_left₀ hq_mid_pos.le hq.1 2))
    have htri : |lp.U q - U₀ q| ≤ |lp.R - 1| + |lp.s * (lp.b - b₀) * q| +
        |(lp.c - c₀) * q ^ 2| + |lp.A * lp.D / q| + |lp.D ^ 2 / q ^ 2| := by
      rw [hdiff]
      have a1 := abs_sub ((lp.R - 1) + lp.s * (lp.b - b₀) * q + (lp.c - c₀) * q ^ 2 - lp.A * lp.D / q) (lp.D ^ 2 / q ^ 2)
      have a2 := abs_sub ((lp.R - 1) + lp.s * (lp.b - b₀) * q + (lp.c - c₀) * q ^ 2) (lp.A * lp.D / q)
      have a3 := abs_add_le ((lp.R - 1) + lp.s * (lp.b - b₀) * q) ((lp.c - c₀) * q ^ 2)
      have a4 := abs_add_le (lp.R - 1) (lp.s * (lp.b - b₀) * q)
      linarith only [a1, a2, a3, a4]
    have hsum : 2 * r + r * q_stop + r * q_stop ^ 2 + r / q_mid + r / q_mid ^ 2 ≤ r * denom := by
      have hq_le1 : q_mid ≤ 1 / 8 :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hscale]))
      have hq_inv : 1 / q_mid ≤ 1 / q_mid ^ 2 := by
        rw [div_le_div_iff₀ hq_mid_pos (sq_pos_of_pos hq_mid_pos)]
        have hq2_le : q_mid ^ 2 ≤ q_mid := by
          rw [sq]
          simpa using mul_le_mul_of_nonneg_right (hq_le1.trans (by norm_num : (1 / 8 : ℝ) ≤ 1)) hq_mid_pos.le
        linarith only [hq2_le]
      have hsum_coef : 2 + q_stop + q_stop ^ 2 + 1 / q_mid + 1 / q_mid ^ 2 ≤ denom := by
        have hqs_pos : 0 ≤ q_stop := by linarith only [hp_pos, hp_lt_ζ, hq_stop_gt]
        have h1 : 2 + q_stop + q_stop ^ 2 ≤ 128 * scale * (q_stop + 1) ^ 2 := by
          have hq1 : 2 + q_stop + q_stop ^ 2 ≤ 2 * (q_stop + 1) ^ 2 := by
            have := sq_nonneg q_stop; linarith only [this, hqs_pos]
          have hq2 : 2 * (q_stop + 1) ^ 2 ≤ 128 * (q_stop + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
          have hq3 : 128 * (q_stop + 1) ^ 2 ≤ 128 * scale * (q_stop + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith only [hscale]) (sq_nonneg _)
          linarith only [hq1, hq2, hq3]
        have hq_inv_nn : 0 ≤ 1 / q_mid ^ 2 := by positivity
        have h16_eq : 16 / q_mid ^ 2 = 16 * (1 / q_mid ^ 2) := by ring
        have hden_eq : denom = 128 * scale * (q_stop + 1) ^ 2 + 16 / q_mid ^ 2 := rfl
        linarith only [h1, hq_inv, hq_inv_nn, h16_eq, hden_eq]
      calc 2 * r + r * q_stop + r * q_stop ^ 2 + r / q_mid + r / q_mid ^ 2
          = r * (2 + q_stop + q_stop ^ 2 + 1 / q_mid + 1 / q_mid ^ 2) := by ring
        _ ≤ r * denom := mul_le_mul_of_nonneg_left hsum_coef hr.le
    have herr_rhs : r * denom ≤ m_err := (le_div_iff₀ (by positivity)).1 hr_err
    linarith only [htri, t1, t2, t3, t4, t5, hsum, herr_rhs]
  have hm_err_lo : m_err ≤ m_lo / 2 := min_le_left _ _
  have hm_err_hi : m_err ≤ m_hi / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm_err_dp : m_err ≤ d_p / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hU_pos_qmid_plo : ∀ q ∈ Set.Icc q_mid p_lo, 0 < lp.U q := by
    intro q hq
    have hm1 : m_lo ≤ U₀ q := hq₁_min hq
    have hp_le : p_lo ≤ p_hi := by linarith only [hε', show p_lo = p_lim - ε' from rfl, show p_hi = p_lim + ε' from rfl]
    have herr := (abs_le.1 (hU_approx q ⟨hq.1, hq.2.trans (hp_le.trans hp_hi_lt.le)⟩)).1
    linarith only [hm1, hm_err_lo, herr, hm_lo_pos]
  have hU_neg_phi_qstop : ∀ q ∈ Set.Icc p_hi q_stop, lp.U q < 0 := by
    intro q hq
    have hm2 : U₀ q ≤ -m_hi := by
      have hq₂ : U₀ q ≤ U₀ q₂ := hq₂_max hq
      have hm_eq : m_hi = -U₀ q₂ := rfl
      linarith only [hq₂, hm_eq]
    have hqm_le_lo : q_mid ≤ p_lo / 2 := min_le_left _ _
    have hp_le : p_lo ≤ p_hi := by linarith only [hε', show p_lo = p_lim - ε' from rfl, show p_hi = p_lim + ε' from rfl]
    have herr := (abs_le.1 (hU_approx q ⟨by linarith only [hqm_le_lo, hp_lo_pos, hp_le, hq.1], hq.2⟩)).2
    linarith only [hm2, hm_err_hi, herr, hm_hi_pos]
  -- Strictly decreasing on `[p_lo, p_hi]`
  have hU_cont_p : ContinuousOn lp.U (Set.Icc p_lo p_hi) := continuousOn_lpU_Icc lp hp_lo_pos
  have hqs_nn : 0 ≤ q_stop := by linarith only [hp_pos, hp_lt_ζ, hq_stop_gt]
  have hdenom_ge : 2 * (q_stop + 1) + 3 / q_mid ^ 2 ≤ denom := by
    dsimp [denom]
    have hq1 : q_stop + 1 ≤ (q_stop + 1) ^ 2 := by
      have := sq_nonneg q_stop; linarith only [this, hqs_nn]
    have h1 : 2 * (q_stop + 1) ≤ 128 * scale * (q_stop + 1) ^ 2 :=
      (by linarith only [hq1, hqs_nn] : 2 * (q_stop + 1) ≤ 128 * (q_stop + 1) ^ 2).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hscale]) (sq_nonneg _))
    have h2 : 3 / q_mid ^ 2 ≤ 16 / q_mid ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg q_mid)
    linarith only [h1, h2]
  have hU_anti : StrictAntiOn lp.U (Set.Icc p_lo p_hi) :=
    available_well_root_fin_anti lp hls hlb hlc hld hσ1 hδ1 hs_abs hb_lt hc_lt hα_lt hd_lt
      hr hr1 hr_qmid hr_err hq_mid_pos hscale hm_err_dp hd_p rfl hp_lo_pos
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      (min_le_left _ _) hp_hi_lt hdenom hdenom_ge
  obtain ⟨p_ν, hp_Icc, hUp⟩ := intermediate_value_Icc' (by dsimp [p_lo, p_hi]; linarith only [hε']) hU_cont_p
    ⟨(hU_neg_phi_qstop p_hi ⟨le_rfl, hp_hi_lt.le⟩).le,
     (hU_pos_qmid_plo p_lo ⟨(min_le_left _ _).trans (by linarith only [hp_lo_pos]), le_rfl⟩).le⟩
  have hp_Ioo : p_ν ∈ Set.Ioo p_lo p_hi := ⟨lt_of_le_of_ne hp_Icc.1 (fun h =>
      (hU_pos_qmid_plo p_lo ⟨(min_le_left _ _).trans (by linarith only [hp_lo_pos]), le_rfl⟩).ne' (h ▸ hUp)),
    lt_of_le_of_ne hp_Icc.2 (fun h =>
      (hU_neg_phi_qstop p_hi ⟨le_rfl, hp_hi_lt.le⟩).ne (h ▸ hUp))⟩
  have hU_pos_mid : ∀ q ∈ Set.Ioo L p_ν, 0 < lp.U q := fun q hq => by
    rcases le_or_gt q q_mid with h1 | h1
    · exact hU_pos_qmid q ⟨hq.1, h1⟩
    · rcases le_or_gt q p_lo with h2 | h2
      · exact hU_pos_qmid_plo q ⟨h1.le, h2⟩
      · rw [← hUp]
        exact hU_anti ⟨h2.le, hq.2.le.trans hp_Ioo.2.le⟩ hp_Icc hq.2
  have hU_neg_to_qstop : ∀ q ∈ Set.Ioc p_ν q_stop, lp.U q < 0 := fun q hq => by
    rcases le_or_gt q p_hi with h1 | h1
    · rw [← hUp]
      exact hU_anti hp_Icc ⟨hp_Ioo.1.le.trans hq.1.le, h1⟩ hq.1
    · exact hU_neg_phi_qstop q ⟨h1.le, hq.2⟩
  have hq_stop_pos : 0 < q_stop := hp_pos.trans (hp_lt_ζ.trans hq_stop_gt)
  have hpν_ε : |p_ν - wellPlim b₀ c₀ s c₀| < ε := by
    have hlo : p_lo = wellPlim b₀ c₀ s c₀ - ε' := rfl
    have hhi : p_hi = wellPlim b₀ c₀ s c₀ + ε' := rfl
    have hε'_le : ε' ≤ ε := min_le_left _ _
    rw [abs_lt]; constructor <;> linarith only [hp_Ioo.1, hp_Ioo.2, hlo, hhi, hε'_le]
  have hL_nonneg : 0 ≤ L := by
    by_cases hd0 : lp.d = 0
    · rw [hL_0 hd0]
    · have h1 := (hL_n0 hd0).1
      have hpos : 0 < lp.σ * |lp.d| / 2 := div_pos (mul_pos lp.hσ_pos (abs_pos.2 hd0)) zero_lt_two
      linarith only [h1, hpos]
  have hL_eq0 : lp.d = 0 ↔ L = 0 := ⟨hL_0, fun hL0 => by
    by_contra hd0
    have h1 := (hL_n0 hd0).1
    have hpos : 0 < lp.σ * |lp.d| / 2 := div_pos (mul_pos lp.hσ_pos (abs_pos.2 hd0)) zero_lt_two
    linarith only [h1, hL0, hpos]⟩
  have hp_gt_L : L < p_ν := by
    have h1 : q_mid ≤ p_lo := (min_le_left _ _).trans (by linarith only [hp_lo_pos])
    linarith only [hL_lt_qmid, h1, hp_Ioo.1]
  have hL_lo : lp.d ≠ 0 → lp.σ * |lp.d| / 2 < L := fun hd => (hL_n0 hd).1
  have hL_hi : lp.d ≠ 0 → L < 2 * lp.σ * |lp.d| := fun hd => (hL_n0 hd).2.1
  have h_sing_qstop : ∀ q ≥ q_stop, |lp.A * lp.D / q + lp.D ^ 2 / q ^ 2| ≤ m_hi / 16 := by
    intro q hq
    have hq_ge_qmid : q_mid ≤ q := by
      have h1 : q_mid ≤ p_lo := (min_le_left _ _).trans (by linarith only [hp_lo_pos])
      have h2 : p_lo ≤ p_hi := by dsimp [p_lo, p_hi]; linarith only [hε']
      linarith only [h1, h2, hp_hi_lt, hq]
    have hq_pos : 0 < q := hq_stop_pos.trans_le hq
    have hAD : lp.A * lp.D = lp.s * lp.α * lp.d := by dsimp [LienardParams.A, LienardParams.D]; rw [hδ1]; ring
    have hD2 : lp.D ^ 2 = lp.d ^ 2 := by dsimp [LienardParams.D]; rw [hδ1]; ring_nf; rw [lp.hs_sq]; ring
    have hd1 : |lp.d| ≤ 1 := hd_lt.le.trans (hr1.trans (by norm_num))
    have t1 : |lp.A * lp.D / q| ≤ r / q_mid := by
      rw [hAD, abs_div, abs_mul, abs_mul, hs_abs, one_mul, abs_of_pos hq_pos]
      have hnum : |lp.α| * |lp.d| ≤ r := by
        calc |lp.α| * |lp.d| ≤ r * 1 := mul_le_mul hα_lt.le hd1 (abs_nonneg _) hr.le
          _ = r := mul_one r
      exact (div_le_div_of_nonneg_right hnum hq_pos.le).trans
        (div_le_div_of_nonneg_left hr.le hq_mid_pos hq_ge_qmid)
    have t2 : |lp.D ^ 2 / q ^ 2| ≤ r / q_mid ^ 2 := by
      rw [hD2, abs_div, abs_of_nonneg (sq_nonneg lp.d), abs_of_pos (sq_pos_of_pos hq_pos)]
      have hd2 : lp.d ^ 2 ≤ r := by
        calc lp.d ^ 2 = |lp.d| * |lp.d| := by rw [← sq_abs lp.d, sq]
          _ ≤ 1 * r := mul_le_mul hd1 hd_lt.le (abs_nonneg _) zero_le_one
          _ = r := one_mul r
      exact (div_le_div_of_nonneg_right hd2 (sq_nonneg q)).trans
        (div_le_div_of_nonneg_left hr.le (sq_pos_of_pos hq_mid_pos)
          (pow_le_pow_left₀ hq_mid_pos.le hq_ge_qmid 2))
    have hq_le1 : q_mid ≤ 1 / 8 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hscale]))
    have hq_inv : 1 / q_mid ≤ 1 / q_mid ^ 2 := by
      rw [div_le_div_iff₀ hq_mid_pos (sq_pos_of_pos hq_mid_pos)]
      have hq2_le : q_mid ^ 2 ≤ q_mid := by
        rw [sq]
        simpa using mul_le_mul_of_nonneg_right (hq_le1.trans (by norm_num : (1 / 8 : ℝ) ≤ 1)) hq_mid_pos.le
      linarith only [hq2_le]
    have hsum_coef : 8 * (1 / q_mid + 1 / q_mid ^ 2) ≤ denom := by
      have hden_eq : denom = 128 * scale * (q_stop + 1) ^ 2 + 16 / q_mid ^ 2 := rfl
      have hnn : 0 ≤ 128 * scale * (q_stop + 1) ^ 2 := by positivity
      have hq_inv_nn : 0 ≤ 1 / q_mid ^ 2 := by positivity
      have h16_eq : 16 / q_mid ^ 2 = 16 * (1 / q_mid ^ 2) := by ring
      linarith only [hden_eq, hnn, hq_inv, hq_inv_nn, h16_eq]
    have h8 : 8 * (r * (1 / q_mid + 1 / q_mid ^ 2)) ≤ m_err := by
      calc 8 * (r * (1 / q_mid + 1 / q_mid ^ 2)) = r * (8 * (1 / q_mid + 1 / q_mid ^ 2)) := by ring
        _ ≤ r * denom := mul_le_mul_of_nonneg_left hsum_coef hr.le
        _ ≤ m_err := (le_div_iff₀ (by linarith only [hdenom])).1 hr_err
    have htri := (abs_add_le (lp.A * lp.D / q) (lp.D ^ 2 / q ^ 2)).trans (add_le_add t1 t2)
    have hfact : r / q_mid + r / q_mid ^ 2 = r * (1 / q_mid + 1 / q_mid ^ 2) := by ring
    linarith only [htri, hfact, h8, hm_err_hi]
  have hp_lt_qstop : p_ν < q_stop := by
    have h1 : p_hi = p_lim + ε' := rfl
    linarith only [hp_Ioo.2, hp_hi_lt]
  by_cases hc_nonpos : lp.c ≤ 0
  · have hdenom_lb : 1 + 2 * q_stop ≤ denom := by
      have hden_eq : denom = 128 * scale * (q_stop + 1) ^ 2 + 16 / q_mid ^ 2 := rfl
      have hq2 : 1 + 2 * q_stop ≤ 2 * (q_stop + 1) ^ 2 := by
        have := sq_nonneg q_stop; linarith only [this, hq_stop_pos]
      have hqs2 : 2 * (q_stop + 1) ^ 2 ≤ 128 * scale * (q_stop + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hscale]) (sq_nonneg _)
      have hnn : 0 ≤ 16 / q_mid ^ 2 := by positivity
      linarith only [hden_eq, hq2, hqs2, hnn]
    have hU₀_qs : 1 + (s * b₀) * q_stop + c₀ * q_stop ^ 2 ≤ -m_hi := by
      have hq2 : U₀ q_stop ≤ U₀ q₂ := hq₂_max ⟨hp_hi_lt.le, le_rfl⟩
      have hm_eq : m_hi = -U₀ q₂ := rfl
      change U₀ q_stop ≤ -m_hi
      linarith only [hq2, hm_eq]
    have hqs_approx : lp.U q_stop - (1 + (s * b₀) * q_stop + c₀ * q_stop ^ 2) ≤ m_err := by
      have hp_lo_le_hi : p_lo ≤ p_hi := by dsimp [p_lo, p_hi]; linarith only [hε']
      have h1 : q_mid ≤ q_stop :=
        (min_le_left _ _).trans (by linarith only [hp_lo_pos, hp_hi_lt, hp_lo_le_hi])
      exact (abs_le.1 (hU_approx q_stop ⟨h1, le_rfl⟩)).2
    exact available_well_root_fin_tail_nonpos hls hσ1 hs_abs hc_nonpos (hp_lt_ζ.trans hq_stop_gt)
      hq_stop_pos hdenom hdenom_lb hr hr_err hr_clim rfl hb_lt hc_lt rfl hm_err_dp hm_err_hi
      hm_hi_pos hU₀_qs hqs_approx h_sing_qstop hL_nonneg hL_eq0 hp_gt_L hL_lo hL_hi hU_neg
      hU_pos_mid hU_neg_to_qstop hUp (fun hd => (hL_n0 hd).2.2) hpν_ε
  · exact available_well_root_fin_tail_pos hσ1 hs_abs (lt_of_not_ge hc_nonpos) hR_bound hb_s_bd
      hc_d2_bd hα_bd hq_stop_pos hp_lt_qstop hL_nonneg hL_eq0 hp_gt_L hL_lo hL_hi hU_neg
      hU_pos_mid hU_neg_to_qstop hUp (fun hd => (hL_n0 hd).2.2) hpν_ε

/-- Unified well-root structure on any available side (`¬ isUnavailableSide b₀ c₀ s p.c`). -/
theorem available_well_root_structure {b₀ c₀ s : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1)
    (hnot_pos : ¬ (s = -1 ∧ 0 < c₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
      ¬ isUnavailableSide b₀ c₀ s p.c →
      ∃ hk : 0 < p.k,
        let lp := wellLienard c₀ s hs p hk
        ∃ wr : WellRootData lp,
          |wr.p_ν - wellPlim b₀ c₀ s p.c| < ε ∧
          (∃ q_stop : ℝ, wellZlim b₀ c₀ s p.c < q_stop ∧ 0 < wellV0 b₀ c₀ s p.c q_stop ∧
            (q_stop : WithTop ℝ) < wr.r_ν) := by
  by_cases hdist_side : s = -1 ∧ c₀ = 0
  · obtain ⟨r, hr, hdist⟩ := available_well_root_structure_dist hε
    refine ⟨r, hr, fun p hp havail => ?_⟩
    rcases hdist_side with ⟨rfl, rfl⟩
    have hcp : p.c < 0 := by
      by_contra hge
      exact havail ⟨rfl, Or.inr ⟨rfl, not_lt.1 hge⟩⟩
    have hb0 : b₀ = -2 := hc0_eq rfl
    subst hb0
    obtain ⟨hk, wr, hpν, hrtop, h72⟩ := hdist p hp hcp
    refine ⟨hk, wr, by simpa [wellPlim, hcp] using hpν, 7 / 2,
      by simp [wellZlim, hcp]; norm_num, by simp [wellV0, hcp]; norm_num, h72⟩
  · obtain ⟨r, hr, q_stop, hq_gt, hV_pos, hfin⟩ :=
      available_well_root_structure_fin hval hs hdist_side hnot_pos hε
    refine ⟨r, hr, fun p hp _ => ?_⟩
    obtain ⟨hk, wr, hpν, hqr⟩ := hfin p hp
    have hnd : ¬ (s = -1 ∧ c₀ = 0 ∧ p.c < 0) := fun h => hdist_side ⟨h.1, h.2.1⟩
    have hnd0 : ¬ (s = -1 ∧ c₀ = 0 ∧ c₀ < 0) := fun h => hdist_side ⟨h.1, h.2.1⟩
    refine ⟨hk, wr, by simpa [wellPlim, hnd, hnd0] using hpν, q_stop,
      by simpa [wellZlim, hnd, hnd0] using hq_gt,
      by simpa [wellV0, hnd, hnd0] using hV_pos, hqr⟩

/-! ### Single-Oval Decomposition, Energy Integrals, Two-Sided Condition, `B → 0`, and `lem:limits` -/

/-- Complete single-oval decomposition of a periodic orbit `Γ` in a well with `WellRootData`. -/
structure SingleOval (lp : LienardParams) (wr : WellRootData lp) (Γ : Set (ℝ × ℝ)) where
  m : ℝ
  n : ℝ
  e : ℝ
  T_L : ℝ
  t_max : ℝ
  γ : ℝ → ℝ × ℝ
  w : ℝ → ℝ × ℝ
  v_pos : ℝ → ℝ
  v_neg : ℝ → ℝ
  hw_def : ∀ τ, w τ = lp.toLienard (γ (lp.δ * τ))
  hm_pos : 0 < m
  hm_lt_e : m < e
  he_lt_n : e < n
  he_eq : e = wr.p_ν ^ (1 / lp.k)
  hmk_gt_L : wr.L < m ^ lp.k
  hnk_lt_r : ((n ^ lp.k : ℝ) : WithTop ℝ) < wr.r_ν
  ht_max_Ioo : t_max ∈ Set.Ioo 0 T_L
  hw0 : w 0 = (m, 0)
  hwtmax : w t_max = (n, 0)
  hw_ode : ∀ τ, HasDerivAt w ((w τ).2, lp.F (w τ).1 + lp.G (w τ).1 * (w τ).2) τ
  hw_per : ∀ τ, w (τ + T_L) = w τ
  hw_minper : ∀ T' > 0, (∀ τ, w (τ + T') = w τ) → T_L ≤ T'
  hw_pos : ∀ τ, 0 < (w τ).1
  hγ_range : Γ = Set.range γ
  hγ_side : ∀ t, 0 < lp.s * (γ t).1
  hγ_ode : ∀ t, HasDerivAt γ (lp.toNormalParams.normalField.eval (γ t)) t
  hγ_per : ∀ t, γ (t + lp.δ * T_L) = γ t
  hz_mono : StrictMonoOn (fun τ => (w τ).1) (Set.Icc 0 t_max)
  hz_anti : StrictAntiOn (fun τ => (w τ).1) (Set.Icc t_max T_L)
  hv_pos_top : ∀ τ ∈ Set.Ioo 0 t_max, 0 < (w τ).2
  hv_neg_bot : ∀ τ ∈ Set.Ioo t_max T_L, (w τ).2 < 0
  hv_pos_cont : ContinuousOn v_pos (Set.Icc m n)
  hv_neg_cont : ContinuousOn v_neg (Set.Icc m n)
  hv_Ioo_pos : ∀ z ∈ Set.Ioo m n, 0 < v_pos z ∧ 0 < v_neg z
  hv_zero : v_pos m = 0 ∧ v_pos n = 0 ∧ v_neg m = 0 ∧ v_neg n = 0
  hw_graph_top : ∀ τ ∈ Set.Icc 0 t_max, w τ = ((w τ).1, v_pos (w τ).1)
  hw_graph_bot : ∀ τ ∈ Set.Icc t_max T_L, w τ = ((w τ).1, -v_neg (w τ).1)
  hv_deriv : ∀ z ∈ Set.Ioo m n,
    HasDerivAt v_pos (lp.F z / v_pos z + lp.G z) z ∧
    HasDerivAt v_neg (lp.F z / v_neg z - lp.G z) z

/-- Construct `SingleOval lp wr Γ` from any periodic orbit on side `lp.s` without Jordan Curve Theorem. -/
theorem LienardParams.exists_single_oval_of_well (lp : LienardParams) (wr : WellRootData lp)
    {Γ : Set (ℝ × ℝ)} (hΓ : IsPeriodicOrbit lp.toNormalParams.normalField Γ)
    (hside : ∀ q ∈ Γ, 0 < lp.s * q.1) :
    Nonempty (SingleOval lp wr Γ) := by
  obtain ⟨γ, T_L, m, n, hm_pos, hmn, hTL, hw_ode, hw_per, hγ_range, hw0, hw_all,
    ⟨t_max₀, ht_max₀_Ioo, hw_tmax₀⟩, hminper, hFm_pos, hFn_neg⟩ := lp.periodicOrbit_F_turns hΓ hside
  let w : ℝ → ℝ × ℝ := fun r => lp.toLienard (γ (lp.δ * r))
  have hm_U : 0 < lp.U (m ^ lp.k) := pos_of_mul_pos_right (by simpa [LienardParams.F] using hFm_pos) hm_pos.le
  have hn_U : lp.U (n ^ lp.k) < 0 := neg_of_mul_neg_right (by simpa [LienardParams.F] using hFn_neg) (hm_pos.trans hmn).le
  have hmk_pos : 0 < m ^ lp.k := Real.rpow_pos_of_pos hm_pos _
  have hmk_lt_nk : m ^ lp.k < n ^ lp.k := Real.rpow_lt_rpow hm_pos.le hmn lp.hk_pos
  have hmk_gt_L : wr.L < m ^ lp.k := by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact (wr.hU_neg_left _ ⟨hmk_pos, hlt⟩).not_gt hm_U
    · by_cases hd0 : lp.d = 0
      · rw [(wr.hL_eq0_iff.1 hd0)] at heq; exact hmk_pos.ne' heq
      · exact (wr.hUL hd0).not_gt (heq ▸ hm_U)
  have hnk_lt_r : ((n ^ lp.k : ℝ) : WithTop ℝ) < wr.r_ν := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · obtain ⟨r_val, hr_eq⟩ : ∃ r_val : ℝ, wr.r_ν = r_val := by
        cases h_r : wr.r_ν with
        | top => rw [h_r] at heq; exact absurd heq.symm WithTop.coe_ne_top
        | coe val => exact ⟨val, rfl⟩
      rw [hr_eq] at heq
      have hUr : lp.U r_val = 0 := by
        have hcont : ContinuousAt lp.U r_val := by
          have hr_pos : 0 < r_val := by
            have := wr.hL_nonneg.trans_lt wr.hp_gt
            have := WithTop.coe_lt_coe.1 (hr_eq ▸ wr.hr_gt)
            linarith
          unfold LienardParams.U
          exact (((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add
            (continuousAt_const.mul (continuousAt_id.pow 2))).sub
            (continuousAt_const.div continuousAt_id hr_pos.ne')).sub
            (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hr_pos.ne'))
        -- By left/right limit from `hU_neg_right` and `hU_pos_far`, `lp.U r_val = 0`!
        have hp_lt_r : wr.p_ν < r_val := WithTop.coe_lt_coe.1 (hr_eq ▸ wr.hr_gt)
        have hl : lp.U r_val ≤ 0 := le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
          (Filter.Eventually.mono (Ioo_mem_nhdsLT hp_lt_r) fun x hx =>
            (wr.hU_neg_right x hx.1 (by rw [hr_eq, WithTop.coe_lt_coe]; exact hx.2)).le)
        have hr_lim : 0 ≤ lp.U r_val := ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
          (Filter.Eventually.mono (Ioo_mem_nhdsGT (by linarith : r_val < r_val + 1)) fun x hx =>
            (wr.hU_pos_far x (by rw [hr_eq, WithTop.coe_lt_coe]; exact hx.1)).le)
        exact le_antisymm hl hr_lim
      have hn_eq : n ^ lp.k = r_val := WithTop.coe_injective heq.symm
      rw [hn_eq, hUr] at hn_U; exact lt_irrefl 0 hn_U
    · exact (wr.hU_pos_far (n ^ lp.k) hgt).not_gt hn_U
  have hmk_lt_p : m ^ lp.k < wr.p_ν := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [← heq, wr.hUp] at hm_U; exact lt_irrefl 0 hm_U
    · have hmk_r : ((m ^ lp.k : ℝ) : WithTop ℝ) < wr.r_ν := (WithTop.coe_lt_coe.2 hmk_lt_nk).trans hnk_lt_r
      exact (wr.hU_neg_right _ hgt hmk_r).not_gt hm_U
  have hnk_gt_p : wr.p_ν < n ^ lp.k := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, wr.hUp] at hn_U; exact lt_irrefl 0 hn_U
    · exact (wr.hU_pos_mid _ ⟨hmk_gt_L.trans hmk_lt_nk, hlt⟩).not_gt hn_U
  let e : ℝ := wr.p_ν ^ (1 / lp.k)
  have he_pos : 0 < e := Real.rpow_pos_of_pos (wr.hL_nonneg.trans_lt wr.hp_gt) _
  have hek : e ^ lp.k = wr.p_ν := by
    dsimp [e]; rw [← Real.rpow_mul (wr.hL_nonneg.trans_lt wr.hp_gt).le,
      one_div_mul_cancel lp.hk_pos.ne', Real.rpow_one]
  have hm_lt_e : m < e := by
    by_contra hle; push Not at hle
    exact hmk_lt_p.not_ge (hek ▸ Real.rpow_le_rpow he_pos.le hle lp.hk_pos.le)
  have he_lt_n : e < n := by
    by_contra hle; push Not at hle
    exact hnk_gt_p.not_ge (hek ▸ Real.rpow_le_rpow (hm_pos.trans hmn).le hle lp.hk_pos.le)
  have hF_pos_left : ∀ z ∈ Set.Ico m e, 0 < lp.F z := fun z hz => by
    have hz_pos : 0 < z := hm_pos.trans_le hz.1
    have hzk_gt : wr.L < z ^ lp.k := hmk_gt_L.trans_le (Real.rpow_le_rpow hm_pos.le hz.1 lp.hk_pos.le)
    have hzk_lt : z ^ lp.k < wr.p_ν := hek ▸ Real.rpow_lt_rpow hz_pos.le hz.2 lp.hk_pos
    exact mul_pos hz_pos (wr.hU_pos_mid _ ⟨hzk_gt, hzk_lt⟩)
  have hF_neg_right : ∀ z ∈ Set.Ioc e n, lp.F z < 0 := fun z hz => by
    have hz_pos : 0 < z := he_pos.trans hz.1
    have hzk_gt : wr.p_ν < z ^ lp.k := hek ▸ Real.rpow_lt_rpow he_pos.le hz.1 lp.hk_pos
    have hzk_lt : ((z ^ lp.k : ℝ) : WithTop ℝ) < wr.r_ν :=
      lt_of_le_of_lt (WithTop.coe_le_coe.2 (Real.rpow_le_rpow hz_pos.le hz.2 lp.hk_pos.le)) hnk_lt_r
    exact mul_neg_of_pos_of_neg hz_pos (wr.hU_neg_right _ hzk_gt hzk_lt)
  have hγ_ode : ∀ t, HasDerivAt γ (lp.toNormalParams.normalField.eval (γ t)) t := by
    -- Reconstruct from `hw_ode` via `fromLienard`
    intro t
    have hside_t : 0 < lp.s * (γ t).1 := hside _ (hγ_range ▸ ⟨t, rfl⟩)
    have h1 := lp.hasDerivAt_fromLienard_of_ode (w := w) (t₀ := t)
      (by dsimp [w]; rw [mul_div_cancel₀ _ lp.hδ_pos.ne']; exact lp.toLienard_pos hside_t)
      (hw_ode _)
    have hcongr : (fun x => lp.fromLienard (w (x / lp.δ))) = γ := funext fun x => by
      dsimp [w]; rw [mul_div_cancel₀ _ lp.hδ_pos.ne']
      exact lp.fromLienard_toLienard (hside _ (hγ_range ▸ ⟨x, rfl⟩))
    rw [hcongr, congrFun hcongr t] at h1
    exact h1
  have hγ_per : ∀ t, γ (t + lp.δ * T_L) = γ t := fun t => by
    have h1 := hw_per (t / lp.δ)
    have h2 : t / lp.δ + T_L = (t + lp.δ * T_L) / lp.δ := by field_simp [lp.hδ_pos.ne']
    rw [h2] at h1
    have h3 := congrArg lp.fromLienard h1
    try dsimp [w] at h3
    rw [mul_div_cancel₀ _ lp.hδ_pos.ne', mul_div_cancel₀ _ lp.hδ_pos.ne',
      lp.fromLienard_toLienard (hside _ (hγ_range ▸ ⟨_, rfl⟩)),
      lp.fromLienard_toLienard (hside _ (hγ_range ▸ ⟨_, rfl⟩))] at h3
    exact h3
  have hw_pos : ∀ r, 0 < (w r).1 := fun r => lp.toLienard_pos (hside _ (hγ_range ▸ ⟨lp.δ * r, rfl⟩))
  have hw_cont : Continuous w := continuous_iff_continuousAt.2 fun r => (hw_ode r).continuousAt
  have hz_cont : Continuous fun r => (w r).1 := continuous_fst.comp hw_cont
  have hv_cont : Continuous fun r => (w r).2 := continuous_snd.comp hw_cont
  -- Helper: minimal-period uniqueness for `w`
  have hw_inj : ∀ r₁ r₂, 0 ≤ r₁ → r₁ < r₂ → r₂ < T_L → w r₁ ≠ w r₂ := by
    intro r₁ r₂ hr₁ hlt hr₂ heq
    have h1 := congrArg lp.fromLienard heq
    dsimp [w] at h1
    rw [lp.fromLienard_toLienard (hside _ (hγ_range ▸ ⟨_, rfl⟩)),
        lp.fromLienard_toLienard (hside _ (hγ_range ▸ ⟨_, rfl⟩))] at h1
    have hshift : ∀ t, γ (t + lp.δ * (r₂ - r₁)) = γ t := by
      have hsh : ∀ u, γ (u + lp.δ * r₂) = γ (u + lp.δ * r₁) := fun u =>
        quadField_ode_unique_univ (t₀ := 0)
          (fun x => (hγ_ode _).comp_add_const x (lp.δ * r₂))
          (fun x => (hγ_ode _).comp_add_const x (lp.δ * r₁))
          (by simpa using h1.symm) u
      intro t
      simpa [show t - lp.δ * r₁ + lp.δ * r₂ = t + lp.δ * (r₂ - r₁) by ring, sub_add_cancel] using
        hsh (t - lp.δ * r₁)
    have hw_sh : ∀ τ, w (τ + (r₂ - r₁)) = w τ := fun τ => by
      dsimp [w]; rw [mul_add]; exact congrArg lp.toLienard (hshift _)
    have hle := hminper (r₂ - r₁) (sub_pos.2 hlt) hw_sh
    linarith
  -- Step 1: First positive turning time `t_top := sInf { τ | 0 < τ ∧ (w τ).2 = 0 }`
  have h_top_pos_loc : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < (w τ).2 := by
    have hv0_d : HasDerivAt (fun r => (w r).2) (lp.F m) 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hw_ode 0)).congr_deriv
        (by simp [hw0])
    have htend : Tendsto (fun τ => τ⁻¹ * (w τ).2) (𝓝[>] 0) (𝓝 (lp.F m)) :=
      ((hasDerivAt_iff_tendsto_slope.1 hv0_d).mono_left
        (nhdsWithin_mono 0 fun _ (hx : _ ∈ Set.Ioi 0) => ne_of_gt hx)).congr
        (fun τ => by simp [slope, smul_eq_mul, w, hw0])
    filter_upwards [htend (Ioi_mem_nhds hFm_pos), self_mem_nhdsWithin] with τ hτ hτ_pos
    exact pos_of_mul_pos_right hτ (inv_pos.2 hτ_pos).le
  obtain ⟨δ_top, hδ_top_pos, hδ_top_ball⟩ := Metric.mem_nhdsWithin_iff.1 h_top_pos_loc
  have hδ_top : ∀ τ, 0 < τ → τ < δ_top → 0 < (w τ).2 := fun τ h1 h2 =>
    hδ_top_ball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h1]; exact h2, h1⟩
  let S_top : Set ℝ := { τ : ℝ | δ_top ≤ τ ∧ (w τ).2 = 0 }
  have hS_top_ne : S_top.Nonempty := ⟨t_max₀, by
    by_contra hlt
    exact (hδ_top t_max₀ ht_max₀_Ioo.1 (not_le.1 fun h => hlt ⟨h, by dsimp [w]; rw [hw_tmax₀]⟩)).ne'
      (by dsimp [w]; rw [hw_tmax₀])⟩
  have hS_top_bdd : BddBelow S_top := ⟨δ_top, fun _ hx => hx.1⟩
  have hS_top_cl : IsClosed S_top := isClosed_Ici.inter (isClosed_eq hv_cont continuous_const)
  let t_top : ℝ := sInf S_top
  have ht_top_mem : t_top ∈ S_top := hS_top_cl.csInf_mem hS_top_ne hS_top_bdd
  have ht_top_pos : 0 < t_top := hδ_top_pos.trans_le ht_top_mem.1
  have ht_top_le : t_top ≤ t_max₀ := csInf_le hS_top_bdd ⟨by
    by_contra hlt; exact (hδ_top t_max₀ ht_max₀_Ioo.1 (not_le.1 hlt)).ne' (by dsimp [w]; rw [hw_tmax₀]), by dsimp [w]; rw [hw_tmax₀]⟩
  have ht_top_lt_TL : t_top < T_L := ht_top_le.trans_lt ht_max₀_Ioo.2
  have hv_top_zero : (w t_top).2 = 0 := ht_top_mem.2
  have hv_pos_top : ∀ τ ∈ Set.Ioo 0 t_top, 0 < (w τ).2 := by
    intro τ hτ
    rcases lt_or_ge τ δ_top with h1 | h1
    · exact hδ_top τ hτ.1 h1
    · by_contra hle; push Not at hle
      obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' (show δ_top / 2 ≤ τ by linarith)
        hv_cont.continuousOn ⟨hle, (hδ_top (δ_top / 2) (by positivity) (by linarith)).le⟩
      have hc_ge : δ_top ≤ c := by
        by_contra hlt
        exact (hδ_top c (by linarith [hc_mem.1]) (not_le.1 hlt)).ne' hc0
      exact (hc_mem.2.trans_lt hτ.2).not_ge (csInf_le hS_top_bdd ⟨hc_ge, hc0⟩)
  let n_top : ℝ := (w t_top).1
  have hm_lt_ntop : m < n_top := by
    have hmono : StrictMonoOn (fun r => (w r).1) (Set.Icc 0 t_top) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hz_cont.continuousOn fun r hr => ?_
      rw [interior_Icc] at hr
      have hd : HasDerivAt (fun x => (w x).1) (w r).2 r :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r (hw_ode r)
      rw [hd.deriv]; exact hv_pos_top r hr
    simpa [w, mul_zero, hw0, n_top] using hmono (left_mem_Icc.2 ht_top_pos.le) (right_mem_Icc.2 ht_top_pos.le) ht_top_pos
  have hn_top_le_n : n_top ≤ n := (hw_all t_top).2
  have hFn_top_neg : lp.F n_top < 0 := by
    -- At `t_top`, `(w r).2` crosses from `> 0` to `0`, so derivative `lp.F n_top ≤ 0` and `≠ 0`.
    have hF_le : lp.F n_top ≤ 0 := by
      have hvd : HasDerivAt (fun r => (w r).2) (lp.F n_top) t_top :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t_top (hw_ode t_top)).congr_deriv
          (by change lp.F (w t_top).1 + lp.G (w t_top).1 * (w t_top).2 = lp.F n_top
              rw [hv_top_zero]; ring)
      by_contra hgt; push Not at hgt
      have hneg_loc : ∀ᶠ τ in 𝓝[<] t_top, (w τ).2 < 0 := by
        have htend : Tendsto (fun τ => (τ - t_top)⁻¹ * (w τ).2) (𝓝[<] t_top) (𝓝 (lp.F n_top)) :=
          ((hasDerivAt_iff_tendsto_slope.1 hvd).mono_left
            (nhdsWithin_mono t_top fun _ hx => ne_of_lt hx)).congr
            (fun τ => by simp [slope, smul_eq_mul, hv_top_zero])
        filter_upwards [htend (Ioi_mem_nhds hgt), self_mem_nhdsWithin] with τ hτ hτ_lt
        have h1 : 0 < (τ - t_top)⁻¹ * (w τ).2 := hτ
        have hinv : (τ - t_top)⁻¹ < 0 := inv_neg''.2 (sub_neg.2 hτ_lt)
        exact neg_of_mul_pos_right h1 hinv.le
      obtain ⟨τ₀, hτ₀_mem, hτ₀_neg⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT ht_top_pos) hneg_loc).exists
      exact (hv_pos_top τ₀ hτ₀_mem).not_gt hτ₀_neg
    have hF_ne : lp.F n_top ≠ 0 := by
      intro hF0
      have h_eqm : lp.toNormalParams.normalField.eval (γ (lp.δ * t_top)) = (0, 0) :=
        lp.normalField_eval_eq_zero_of_v_F_zero (hside _ (hγ_range ▸ ⟨_, rfl⟩)) hv_top_zero hF0
      have hconst_γ := quadField_ode_unique_univ (γ₂ := fun _ : ℝ => γ (lp.δ * t_top)) hγ_ode
        (fun t => (hasDerivAt_const t (γ (lp.δ * t_top))).congr_deriv (by ext <;> simp [h_eqm])) rfl
      have heq : (w 0).1 = (w t_top).1 := by dsimp [w]; rw [hconst_γ (lp.δ * t_top), hconst_γ (lp.δ * 0)]
      exact hm_lt_ntop.ne (by simpa [w, mul_zero, hw0, n_top] using heq)
    exact lt_of_le_of_ne hF_le hF_ne
  -- Step 2: First turning time `t_bot > t_top` where `v = 0` (`m_bot := (w t_bot).1 ∈ [m, e)`)
  have h_bot_neg_loc : ∀ᶠ τ in 𝓝[>] t_top, (w τ).2 < 0 := by
    have hv_d : HasDerivAt (fun r => (w r).2) (lp.F n_top) t_top :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t_top (hw_ode t_top)).congr_deriv
        (by change lp.F (w t_top).1 + lp.G (w t_top).1 * (w t_top).2 = lp.F n_top
            rw [hv_top_zero]; ring)
    have htend : Tendsto (fun τ => (τ - t_top)⁻¹ * (w τ).2) (𝓝[>] t_top) (𝓝 (lp.F n_top)) :=
      ((hasDerivAt_iff_tendsto_slope.1 hv_d).mono_left
        (nhdsWithin_mono t_top fun _ hx => ne_of_gt hx)).congr
        (fun τ => by simp [slope, smul_eq_mul, hv_top_zero])
    filter_upwards [htend (Iio_mem_nhds hFn_top_neg), self_mem_nhdsWithin] with τ hτ hτ_gt
    exact neg_of_mul_neg_right hτ (inv_pos.2 (sub_pos.2 hτ_gt)).le
  obtain ⟨δ_bot, hδ_bot_pos, hδ_bot_ball⟩ := Metric.mem_nhdsWithin_iff.1 h_bot_neg_loc
  let b_bot : ℝ := t_top + δ_bot
  have hb_bot_gt : t_top < b_bot := lt_add_of_pos_right t_top hδ_bot_pos
  have hb_bot : ∀ τ, t_top < τ → τ < b_bot → (w τ).2 < 0 := fun τ h1 h2 =>
    hδ_bot_ball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 h1)]; linarith, h1⟩
  have hb_bot' : t_top < min b_bot T_L := lt_min hb_bot_gt ht_top_lt_TL
  let t_cut := min b_bot T_L
  let S_bot : Set ℝ := { τ : ℝ | t_cut ≤ τ ∧ (w τ).2 = 0 }
  have hS_bot_ne : S_bot.Nonempty := ⟨T_L, min_le_right _ _, by simpa [hw0] using congrArg Prod.snd (hw_per 0)⟩
  have hS_bot_bdd : BddBelow S_bot := ⟨t_cut, fun _ hx => hx.1⟩
  have hS_bot_cl : IsClosed S_bot := isClosed_Ici.inter (isClosed_eq hv_cont continuous_const)
  let t_bot : ℝ := sInf S_bot
  have ht_bot_mem : t_bot ∈ S_bot := hS_bot_cl.csInf_mem hS_bot_ne hS_bot_bdd
  have ht_bot_gt : t_top < t_bot := hb_bot'.trans_le ht_bot_mem.1
  have ht_bot_le : t_bot ≤ T_L := csInf_le hS_bot_bdd ⟨min_le_right _ _, by simpa [w, hw0] using congrArg Prod.snd (hw_per 0)⟩
  have hv_bot_zero : (w t_bot).2 = 0 := ht_bot_mem.2
  have hv_neg_bot : ∀ τ ∈ Set.Ioo t_top t_bot, (w τ).2 < 0 := by
    intro τ hτ
    rcases lt_or_ge τ t_cut with h1 | h1
    · exact hb_bot τ hτ.1 (h1.trans_le (min_le_left _ _))
    · by_contra hge; push Not at hge
      let τ_l := (t_top + t_cut) / 2
      have hτl_neg : (w τ_l).2 < 0 := by
        have htcut_gt : t_top < t_cut := hb_bot'
        have hτl_eq : τ_l = (t_top + t_cut) / 2 := rfl
        have htcut_le : t_cut ≤ b_bot := min_le_left _ _
        exact hb_bot τ_l (by linarith [hτl_eq, htcut_gt]) (by linarith [hτl_eq, htcut_gt, htcut_le])
      obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc (show τ_l ≤ τ by dsimp [τ_l]; linarith)
        hv_cont.continuousOn ⟨hτl_neg.le, hge⟩
      have hc_ge : t_cut ≤ c := by
        by_contra hlt
        have htcut_gt : t_top < t_cut := hb_bot'
        have hτl_eq : τ_l = (t_top + t_cut) / 2 := rfl
        exact (hb_bot c (by linarith [hτl_eq, htcut_gt, hc_mem.1]) ((not_le.1 hlt).trans_le (min_le_left _ _))).ne hc0
      exact (hc_mem.2.trans_lt hτ.2).not_ge (csInf_le hS_bot_bdd ⟨hc_ge, hc0⟩)
  let m_bot : ℝ := (w t_bot).1
  have hm_bot_lt_ntop : m_bot < n_top := by
    have hanti : StrictAntiOn (fun r => (w r).1) (Set.Icc t_top t_bot) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hz_cont.continuousOn fun r hr => ?_
      rw [interior_Icc] at hr
      have hd : HasDerivAt (fun x => (w x).1) (w r).2 r :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r (hw_ode r)
      rw [hd.deriv]; exact hv_neg_bot r hr
    simpa [m_bot, n_top] using hanti (left_mem_Icc.2 ht_bot_gt.le) (right_mem_Icc.2 ht_bot_gt.le) ht_bot_gt
  have hm_le_mbot : m ≤ m_bot := (hw_all t_bot).1
  -- Step 3: Define inverse branches `v₁` on `[m, n_top]` and `v₂` on `[m_bot, n_top]`
  have hz_mono1 : StrictMonoOn (fun r => (w r).1) (Set.Icc 0 t_top) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hz_cont.continuousOn fun r hr => ?_
    rw [interior_Icc] at hr
    have hd : HasDerivAt (fun x => (w x).1) (w r).2 r :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r (hw_ode r)
    rw [hd.deriv]; exact hv_pos_top r hr
  have hz_anti2 : StrictAntiOn (fun r => (w r).1) (Set.Icc t_top t_bot) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hz_cont.continuousOn fun r hr => ?_
    rw [interior_Icc] at hr
    have hd : HasDerivAt (fun x => (w x).1) (w r).2 r :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r (hw_ode r)
    rw [hd.deriv]; exact hv_neg_bot r hr
  -- Existence and continuity of `τ₁ : [m, n_top] → [0, t_top]` and `τ₂ : [m_bot, n_top] → [t_top, t_bot]`
  have hex_τ₁ : ∀ z ∈ Set.Icc m n_top, ∃! r ∈ Set.Icc 0 t_top, (w r).1 = z := by
    intro z hz
    obtain ⟨r, hr, hrz⟩ := intermediate_value_Icc ht_top_pos.le hz_cont.continuousOn
      (by simpa [w, mul_zero, hw0, n_top] using hz)
    refine ⟨r, ⟨hr, hrz⟩, fun r' ⟨hr', hrz'⟩ => hz_mono1.injOn hr' hr (hrz'.trans hrz.symm)⟩
  have hex_τ₂ : ∀ z ∈ Set.Icc m_bot n_top, ∃! r ∈ Set.Icc t_top t_bot, (w r).1 = z := by
    intro z hz
    obtain ⟨r, hr, hrz⟩ := intermediate_value_Icc' ht_bot_gt.le hz_cont.continuousOn
      (by simpa [m_bot, n_top] using hz)
    refine ⟨r, ⟨hr, hrz⟩, fun r' ⟨hr', hrz'⟩ => hz_anti2.injOn hr' hr (hrz'.trans hrz.symm)⟩
  let τ₁ : ℝ → ℝ := fun z => if h : z ∈ Set.Icc m n_top then Classical.choose (hex_τ₁ z h) else 0
  let τ₂ : ℝ → ℝ := fun z => if h : z ∈ Set.Icc m_bot n_top then Classical.choose (hex_τ₂ z h) else t_top
  have hτ₁_spec : ∀ z (h : z ∈ Set.Icc m n_top), τ₁ z ∈ Set.Icc 0 t_top ∧ (w (τ₁ z)).1 = z := fun z h => by
    dsimp [τ₁]; rw [dif_pos h]; exact (Classical.choose_spec (hex_τ₁ z h)).1
  have hτ₁_uniq : ∀ z (h : z ∈ Set.Icc m n_top) r, r ∈ Set.Icc 0 t_top → (w r).1 = z → r = τ₁ z := fun z h r hr hrz => by
    dsimp [τ₁]; rw [dif_pos h]; exact (Classical.choose_spec (hex_τ₁ z h)).2 r ⟨hr, hrz⟩
  have hτ₂_spec : ∀ z (h : z ∈ Set.Icc m_bot n_top), τ₂ z ∈ Set.Icc t_top t_bot ∧ (w (τ₂ z)).1 = z := fun z h => by
    dsimp [τ₂]; rw [dif_pos h]; exact (Classical.choose_spec (hex_τ₂ z h)).1
  have hτ₂_uniq : ∀ z (h : z ∈ Set.Icc m_bot n_top) r, r ∈ Set.Icc t_top t_bot → (w r).1 = z → r = τ₂ z := fun z h r hr hrz => by
    dsimp [τ₂]; rw [dif_pos h]; exact (Classical.choose_spec (hex_τ₂ z h)).2 r ⟨hr, hrz⟩
  have hτ₁_cont : ContinuousOn τ₁ (Set.Icc m n_top) := by
    intro z₀ hz₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let r₀ := τ₁ z₀
    have hr₀ := (hτ₁_spec z₀ hz₀).1
    have hzd : ∀ r ∈ Set.Icc 0 t_top, (w r).1 ∈ Set.Icc m n_top := fun r hr =>
      ⟨by simpa [w, mul_zero, hw0] using hz_mono1.monotoneOn (left_mem_Icc.2 ht_top_pos.le) hr hr.1,
       by simpa [n_top] using hz_mono1.monotoneOn hr (right_mem_Icc.2 ht_top_pos.le) hr.2⟩
    let r_lo := max 0 (r₀ - ε / 2)
    let r_hi := min t_top (r₀ + ε / 2)
    have h_lo_mem : r_lo ∈ Set.Icc 0 t_top := ⟨le_max_left _ _, max_le ht_top_pos.le (by linarith [hr₀.2])⟩
    have h_hi_mem : r_hi ∈ Set.Icc 0 t_top := ⟨le_min ht_top_pos.le (by linarith [hr₀.1]), min_le_left _ _⟩
    let δ_l : ℝ := if 0 < r₀ then z₀ - (w r_lo).1 else 1
    let δ_r : ℝ := if r₀ < t_top then (w r_hi).1 - z₀ else 1
    have hδ_l : 0 < δ_l := by
      dsimp [δ_l]; split_ifs with h
      · have : r_lo < r₀ := max_lt h (by linarith)
        rw [← (hτ₁_spec z₀ hz₀).2]; exact sub_pos.2 (hz_mono1 h_lo_mem hr₀ this)
      · exact one_pos
    have hδ_r : 0 < δ_r := by
      dsimp [δ_r]; split_ifs with h
      · have : r₀ < r_hi := lt_min h (by linarith)
        rw [← (hτ₁_spec z₀ hz₀).2]; exact sub_pos.2 (hz_mono1 hr₀ h_hi_mem this)
      · exact one_pos
    refine ⟨min δ_l δ_r, lt_min hδ_l hδ_r, fun z hz hdz => ?_⟩
    rw [Real.dist_eq, lt_min_iff] at hdz
    have hdz_l := abs_lt.1 hdz.1
    have hdz_r := abs_lt.1 hdz.2
    have hr_spec := hτ₁_spec z hz
    have hlo_lt : r₀ - ε < τ₁ z := by
      by_cases h0 : 0 < r₀
      · have hδl_eq : δ_l = z₀ - (w r_lo).1 := if_pos h0
        have hz_gt : (w r_lo).1 < z := by linarith [hdz_l.1]
        have hr_gt : r_lo < τ₁ z := (hz_mono1.lt_iff_lt h_lo_mem hr_spec.1).1 (by simpa [hr_spec.2] using hz_gt)
        have : r₀ - ε < r_lo := by linarith [le_max_right 0 (r₀ - ε / 2)]
        linarith
      · have hr0 : r₀ = 0 := le_antisymm (not_lt.1 h0) hr₀.1
        linarith [hr_spec.1.1]
    have hhi_lt : τ₁ z < r₀ + ε := by
      by_cases ht : r₀ < t_top
      · have hδr_eq : δ_r = (w r_hi).1 - z₀ := if_pos ht
        have hz_lt : z < (w r_hi).1 := by linarith [hdz_r.2]
        have hr_lt : τ₁ z < r_hi := (hz_mono1.lt_iff_lt hr_spec.1 h_hi_mem).1 (by simpa [hr_spec.2] using hz_lt)
        have : r_hi < r₀ + ε := by linarith [min_le_right t_top (r₀ + ε / 2)]
        linarith
      · have hrt : r₀ = t_top := le_antisymm hr₀.2 (not_lt.1 ht)
        linarith [hr_spec.1.2]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hτ₂_cont : ContinuousOn τ₂ (Set.Icc m_bot n_top) := by
    intro z₀ hz₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let r₀ := τ₂ z₀
    have hr₀ := (hτ₂_spec z₀ hz₀).1
    let r_lo := max t_top (r₀ - ε / 2)
    let r_hi := min t_bot (r₀ + ε / 2)
    have h_lo_mem : r_lo ∈ Set.Icc t_top t_bot := ⟨le_max_left _ _, max_le ht_bot_gt.le (by linarith [hr₀.2])⟩
    have h_hi_mem : r_hi ∈ Set.Icc t_top t_bot := ⟨le_min ht_bot_gt.le (by linarith [hr₀.1]), min_le_left _ _⟩
    let δ_r : ℝ := if t_top < r₀ then (w r_lo).1 - z₀ else 1
    let δ_l : ℝ := if r₀ < t_bot then z₀ - (w r_hi).1 else 1
    have hδ_r : 0 < δ_r := by
      dsimp [δ_r]; split_ifs with h
      · have : r_lo < r₀ := max_lt h (by linarith)
        rw [← (hτ₂_spec z₀ hz₀).2]; exact sub_pos.2 (hz_anti2 h_lo_mem hr₀ this)
      · exact one_pos
    have hδ_l : 0 < δ_l := by
      dsimp [δ_l]; split_ifs with h
      · have : r₀ < r_hi := lt_min h (by linarith)
        rw [← (hτ₂_spec z₀ hz₀).2]; exact sub_pos.2 (hz_anti2 hr₀ h_hi_mem this)
      · exact one_pos
    refine ⟨min δ_l δ_r, lt_min hδ_l hδ_r, fun z hz hdz => ?_⟩
    rw [Real.dist_eq, lt_min_iff] at hdz
    have hdz_l := abs_lt.1 hdz.1
    have hdz_r := abs_lt.1 hdz.2
    have hr_spec := hτ₂_spec z hz
    have hlo_lt : r₀ - ε < τ₂ z := by
      by_cases ht : t_top < r₀
      · have hδr_eq : δ_r = (w r_lo).1 - z₀ := if_pos ht
        have hz_lt : z < (w r_lo).1 := by linarith [hdz_r.2]
        have hr_gt : r_lo < τ₂ z := by
          by_contra hle; push Not at hle
          have := hz_anti2.antitoneOn hr_spec.1 h_lo_mem hle
          rw [hr_spec.2] at this; exact hz_lt.not_ge this
        have : r₀ - ε < r_lo := by linarith [le_max_right t_top (r₀ - ε / 2)]
        linarith
      · have hrt : r₀ = t_top := le_antisymm (not_lt.1 ht) hr₀.1
        linarith [hr_spec.1.1]
    have hhi_lt : τ₂ z < r₀ + ε := by
      by_cases hb : r₀ < t_bot
      · have hδl_eq : δ_l = z₀ - (w r_hi).1 := if_pos hb
        have hz_gt : (w r_hi).1 < z := by linarith [hdz_l.1]
        have hr_lt : τ₂ z < r_hi := by
          by_contra hle; push Not at hle
          have := hz_anti2.antitoneOn h_hi_mem hr_spec.1 hle
          rw [hr_spec.2] at this; exact hz_gt.not_ge this
        have : r_hi < r₀ + ε := by linarith [min_le_right t_bot (r₀ + ε / 2)]
        linarith
      · have hrb : r₀ = t_bot := le_antisymm hr₀.2 (not_lt.1 hb)
        linarith [hr_spec.1.2]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  let v₁ : ℝ → ℝ := fun z => (w (τ₁ z)).2
  let v₂ : ℝ → ℝ := fun z => -(w (τ₂ z)).2
  have hv₁_cont : ContinuousOn v₁ (Set.Icc m n_top) := hv_cont.comp_continuousOn hτ₁_cont
  have hv₂_cont : ContinuousOn v₂ (Set.Icc m_bot n_top) := (hv_cont.comp_continuousOn hτ₂_cont).neg
  have hv₁_pos_Ioo : ∀ z ∈ Set.Ioo m n_top, 0 < v₁ z := fun z hz => by
    have hspec := hτ₁_spec z ⟨hz.1.le, hz.2.le⟩
    have hr_gt0 : 0 < τ₁ z := lt_of_le_of_ne hspec.1.1 fun h => by
      have := hspec.2; rw [← h] at this; exact hz.1.ne' (by simpa [w, hw0] using this.symm)
    have hr_lt : τ₁ z < t_top := lt_of_le_of_ne hspec.1.2 fun h => by
      have := hspec.2; rw [h] at this; exact hz.2.ne (this ▸ rfl)
    exact hv_pos_top (τ₁ z) ⟨hr_gt0, hr_lt⟩
  have hv₂_pos_Ioo : ∀ z ∈ Set.Ioo m_bot n_top, 0 < v₂ z := fun z hz => by
    have hspec := hτ₂_spec z ⟨hz.1.le, hz.2.le⟩
    have hr_gt : t_top < τ₂ z := lt_of_le_of_ne hspec.1.1 fun h => by
      have := hspec.2; rw [← h] at this; exact hz.2.ne (this ▸ rfl)
    have hr_lt : τ₂ z < t_bot := lt_of_le_of_ne hspec.1.2 fun h => by
      have := hspec.2; rw [h] at this; exact hz.1.ne' (by simpa [m_bot] using this.symm)
    exact neg_pos.2 (hv_neg_bot (τ₂ z) ⟨hr_gt, hr_lt⟩)
  have hv₁_ntop : v₁ n_top = 0 := by
    have h1 : t_top = τ₁ n_top := hτ₁_uniq n_top (right_mem_Icc.2 hm_lt_ntop.le) t_top
      (right_mem_Icc.2 ht_top_pos.le) rfl
    dsimp [v₁]; rw [← h1, hv_top_zero]
  have hv₂_ntop : v₂ n_top = 0 := by
    have h1 : t_top = τ₂ n_top := hτ₂_uniq n_top (right_mem_Icc.2 hm_bot_lt_ntop.le) t_top
      (left_mem_Icc.2 ht_bot_gt.le) rfl
    dsimp [v₂]; rw [← h1, hv_top_zero, neg_zero]
  have hv₂_mbot : v₂ m_bot = 0 := by
    have h1 : t_bot = τ₂ m_bot := hτ₂_uniq m_bot (left_mem_Icc.2 hm_bot_lt_ntop.le) t_bot
      (right_mem_Icc.2 ht_bot_gt.le) rfl
    dsimp [v₂]; rw [← h1, hv_bot_zero, neg_zero]
  -- Step 4: Prove `m_bot = m` AND `t_bot = T_L` by trapping inside `R`!
  have hm_bot_eq : m_bot = m ∧ t_bot = T_L := by
    have h_mbot_eq_m : m_bot = m := by
      by_contra hne
      have hgt_m : m < m_bot := lt_of_le_of_ne hm_le_mbot (Ne.symm hne)
      have hlt_TL : t_bot < T_L := by
        refine lt_of_le_of_ne ht_bot_le fun h => ?_
        have : m_bot = m := by
          dsimp [m_bot, w]; rw [h, show T_L = 0 + T_L by ring, hw_per 0]; simpa using congrArg Prod.fst hw0
        exact hgt_m.ne' this
      have hmbot_Ioo : m_bot ∈ Set.Ioo m n_top := ⟨hgt_m, hm_bot_lt_ntop⟩
      have hv₁_mbot_pos : 0 < v₁ m_bot := hv₁_pos_Ioo m_bot hmbot_Ioo
      -- Immediately after `t_bot`, `(w τ).2 > 0` (since `w t_bot = (m_bot, 0)` and `m_bot < e` ⇒ `F(m_bot) > 0`!)
      have hFmbot_pos : 0 < lp.F m_bot := by
        --Wait: why `m_bot < e`? Same local min / derivative sign at `t_bot`: `v` goes from `< 0` on `(t_top, t_bot)` to `0` at `t_bot`, so `v'(t_bot) = F(m_bot) ≥ 0` and `≠ 0`!
        have hF_le_ge : 0 ≤ lp.F m_bot := by
          have hvd : HasDerivAt (fun r => (w r).2) (lp.F m_bot) t_bot :=
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t_bot (hw_ode t_bot)).congr_deriv
              (by change lp.F (w t_bot).1 + lp.G (w t_bot).1 * (w t_bot).2 = lp.F m_bot
                  rw [hv_bot_zero]; ring)
          by_contra hlt; push Not at hlt
          have hpos_loc : ∀ᶠ τ in 𝓝[<] t_bot, 0 < (w τ).2 := by
            have htend : Tendsto (fun τ => (τ - t_bot)⁻¹ * (w τ).2) (𝓝[<] t_bot) (𝓝 (lp.F m_bot)) :=
              ((hasDerivAt_iff_tendsto_slope.1 hvd).mono_left
                (nhdsWithin_mono t_bot fun _ hx => ne_of_lt hx)).congr
                (fun τ => by simp [slope, smul_eq_mul, hv_bot_zero])
            filter_upwards [htend (Iio_mem_nhds hlt), self_mem_nhdsWithin] with τ hτ hτ_lt
            have hinv : (τ - t_bot)⁻¹ < 0 := inv_neg''.2 (sub_neg.2 hτ_lt)
            exact pos_of_mul_neg_right hτ hinv.le
          obtain ⟨τ₀, hτ₀_mem, hτ₀_pos⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT ht_bot_gt) hpos_loc).exists
          exact (hv_neg_bot τ₀ hτ₀_mem).not_gt hτ₀_pos
        have hF_ne : lp.F m_bot ≠ 0 := by
          intro hF0
          have h_eqm : lp.toNormalParams.normalField.eval (γ (lp.δ * t_bot)) = (0, 0) :=
            lp.normalField_eval_eq_zero_of_v_F_zero (hside _ (hγ_range ▸ ⟨_, rfl⟩)) hv_bot_zero hF0
          have hconst_γ := quadField_ode_unique_univ (γ₂ := fun _ : ℝ => γ (lp.δ * t_bot)) hγ_ode
            (fun t => (hasDerivAt_const t (γ (lp.δ * t_bot))).congr_deriv (by ext <;> simp [h_eqm])) rfl
          have heq : (w t_top).1 = (w t_bot).1 := by dsimp [w]; rw [hconst_γ (lp.δ * t_top), hconst_γ (lp.δ * t_bot)]
          exact hm_bot_lt_ntop.ne' (by simpa [n_top, m_bot] using heq)
        exact lt_of_le_of_ne hF_le_ge hF_ne.symm
      -- Since `F(m_bot) > 0`, for small `τ ∈ (t_bot, T_L)`: `(w τ).2 > 0`, `(w τ).1 > m_bot`, `(w τ).1 < n_top`, and `(w τ).2 < v₁ (w τ).1`!
      have h_enter : ∀ᶠ τ in 𝓝[>] t_bot,
          τ < T_L ∧ m_bot < (w τ).1 ∧ (w τ).1 < n_top ∧ -v₂ (w τ).1 < (w τ).2 ∧ (w τ).2 < v₁ (w τ).1 := by
        have h1 : ∀ᶠ τ in 𝓝[>] t_bot, τ < T_L :=
          nhdsWithin_le_nhds (Iio_mem_nhds hlt_TL)
        have hv_pos_after : ∀ᶠ τ in 𝓝[>] t_bot, 0 < (w τ).2 := by
          have hvd : HasDerivAt (fun r => (w r).2) (lp.F m_bot) t_bot :=
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t_bot (hw_ode t_bot)).congr_deriv
              (by change lp.F (w t_bot).1 + lp.G (w t_bot).1 * (w t_bot).2 = lp.F m_bot
                  rw [hv_bot_zero]; ring)
          have htend : Tendsto (fun τ => (τ - t_bot)⁻¹ * (w τ).2) (𝓝[>] t_bot) (𝓝 (lp.F m_bot)) :=
            ((hasDerivAt_iff_tendsto_slope.1 hvd).mono_left
              (nhdsWithin_mono t_bot fun _ hx => ne_of_gt hx)).congr
              (fun τ => by simp [slope, smul_eq_mul, hv_bot_zero])
          filter_upwards [htend (Ioi_mem_nhds hFmbot_pos), self_mem_nhdsWithin] with τ hτ hτ_gt
          exact pos_of_mul_pos_right hτ (inv_pos.2 (sub_pos.2 hτ_gt)).le
        have h_small_z : ∀ᶠ τ in 𝓝[>] t_bot, (w τ).1 < n_top :=
          nhdsWithin_le_nhds ((hz_cont.continuousAt (x := t_bot)) (Iio_mem_nhds (by simpa [m_bot] using hm_bot_lt_ntop)))
        have h_z_gt : ∀ᶠ τ in 𝓝[>] t_bot, m_bot < (w τ).1 := by
          obtain ⟨δ_e, hδ_e_pos, hδ_e_ball⟩ := Metric.mem_nhdsWithin_iff.1 hv_pos_after
          have hδ_e : ∀ τ, t_bot < τ → τ < t_bot + δ_e → 0 < (w τ).2 := fun τ h1 h2 =>
            hδ_e_ball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 h1)]; linarith, h1⟩
          filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t_bot hδ_e_pos)] with τ hτ
          have hmono_loc : StrictMonoOn (fun r => (w r).1) (Set.Icc t_bot τ) := by
            refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hz_cont.continuousOn fun r hr => ?_
            rw [interior_Icc] at hr
            have hd : HasDerivAt (fun x => (w x).1) (w r).2 r :=
              (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r (hw_ode r)
            rw [hd.deriv]
            exact hδ_e r hr.1 (hr.2.trans hτ.2)
          simpa [m_bot] using hmono_loc (left_mem_Icc.2 hτ.1.le) (right_mem_Icc.2 hτ.1.le) hτ.1
        have h_v_lt : ∀ᶠ τ in 𝓝[>] t_bot, (w τ).2 < v₁ (w τ).1 := by
          have hv₁_at : ContinuousWithinAt (fun τ => v₁ (w τ).1) (Set.Ici t_bot) t_bot := by
            have hv₁_contAt : ContinuousAt v₁ m_bot :=
              hv₁_cont.continuousAt (Icc_mem_nhds hmbot_Ioo.1 hmbot_Ioo.2)
            exact (hv₁_contAt.comp (hz_cont.continuousAt (x := t_bot))).continuousWithinAt
          have h_sub_cont : ContinuousWithinAt (fun τ => v₁ (w τ).1 - (w τ).2) (Set.Ioi t_bot) t_bot :=
            ((hv₁_at.mono Set.Ioi_subset_Ici_self).sub (hv_cont.continuousAt (x := t_bot)).continuousWithinAt)
          have hval0 : 0 < v₁ (w t_bot).1 - (w t_bot).2 := by
            rw [hv_bot_zero, sub_zero]; exact hv₁_mbot_pos
          filter_upwards [h_sub_cont (Ioi_mem_nhds hval0)] with τ hτ
          have hτ' : 0 < v₁ (w τ).1 - (w τ).2 := hτ
          linarith
        filter_upwards [h1, hv_pos_after, h_small_z, h_z_gt, h_v_lt] with τ ht hvp hzn hzm hv1
        have hnegv2 : -v₂ (w τ).1 ≤ 0 := by
          -- `-v₂ z = (w (τ₂ z)).2 ≤ 0` for `z ∈ [m_bot, n_top]`!
          have hz_mem : (w τ).1 ∈ Set.Icc m_bot n_top := ⟨hzm.le, hzn.le⟩
          have hz_Ioo : (w τ).1 ∈ Set.Ioo m_bot n_top := ⟨hzm, hzn⟩
          have := hv₂_pos_Ioo _ hz_Ioo
          linarith
        exact ⟨ht, hzm, hzn, hnegv2.trans_lt hvp, hv1⟩
      obtain ⟨δ_in, hδ_in_pos, hδ_in_ball⟩ := Metric.mem_nhdsWithin_iff.1 h_enter
      let τ_in := t_bot + min (δ_in / 2) ((T_L - t_bot) / 2)
      have hτin_gt : t_bot < τ_in := by
        dsimp [τ_in]; linarith [lt_min (half_pos hδ_in_pos) (half_pos (sub_pos.2 hlt_TL))]
      have hτin := hδ_in_ball ⟨Metric.mem_ball.2 (by
        have hd : dist τ_in t_bot = τ_in - t_bot := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hτin_gt)]
        have hm_le : min (δ_in / 2) ((T_L - t_bot) / 2) ≤ δ_in / 2 := min_le_left _ _
        exact lt_of_eq_of_lt hd (by dsimp only [τ_in]; linarith only [hm_le, hδ_in_pos])), hτin_gt⟩
      let S_exit : Set ℝ := { τ : ℝ | τ_in ≤ τ ∧ τ ≤ T_L ∧
        ¬ (m_bot < (w τ).1 ∧ (w τ).1 < n_top ∧ -v₂ (w τ).1 < (w τ).2 ∧ (w τ).2 < v₁ (w τ).1) }
      have hwTL_eq : (w T_L).1 = m := by
        have h0p := congrArg Prod.fst (hw_per 0)
        rw [zero_add] at h0p
        change (lp.toLienard (γ (lp.δ * T_L))).1 = m
        rw [h0p]; simpa [w] using congrArg Prod.fst hw0
      have hS_exit_ne : S_exit.Nonempty := ⟨T_L, hτin.1.le, le_rfl, fun h => by linarith [h.1, hgt_m, hwTL_eq]⟩
      have hS_exit_bdd : BddBelow S_exit := ⟨τ_in, fun _ hx => hx.1⟩
      -- Prove `S_exit` is closed! Notice on `{τ | m_bot ≤ (w τ).1 ≤ n_top}`, the condition is closed; better yet, take `sInf` of
      -- `S_exit' := { τ | τ_in ≤ τ ∧ τ ≤ T_L ∧ ((w τ).1 ≤ m_bot ∨ n_top ≤ (w τ).1 ∨ (w τ).2 ≤ -v₂ (w τ).1 ∨ v₁ (w τ).1 ≤ (w τ).2) }`?
      -- Wait: to use `IsClosed.csInf_mem` without `v₁` defined outside `[m, n_top]`, extend `v₁, v₂` continuously to `ℝ` via clamping or `Set.Icc`!
      -- Even simpler: prove directly by continuity at `t_* := sInf S_exit`: for every `τ ∈ [τ_in, t_*)`, `w τ` IS in `int(R)`!
      let t_star : ℝ := sInf S_exit
      have htstar_ge : τ_in ≤ t_star := le_csInf hS_exit_ne fun _ hx => hx.1
      have htstar_le : t_star ≤ T_L := csInf_le hS_exit_bdd ⟨hτin.1.le, le_rfl, fun h => by linarith [h.1, hgt_m, hwTL_eq]⟩
      have htstar_gt_bot : t_bot < t_star := hτin_gt.trans_le htstar_ge
      have h_inside_before : ∀ τ ∈ Set.Ico τ_in t_star,
          m_bot < (w τ).1 ∧ (w τ).1 < n_top ∧ -v₂ (w τ).1 < (w τ).2 ∧ (w τ).2 < v₁ (w τ).1 := fun τ hτ => by
        by_contra hnot
        exact hτ.2.not_ge (csInf_le hS_exit_bdd ⟨hτ.1, hτ.2.le.trans htstar_le, hnot⟩)
      have hz_tstar_mem : (w t_star).1 ∈ Set.Icc m_bot n_top := by
        -- By continuity of `z` from the left (if `τ_in < t_star`) or directly at `τ_in` (if `t_star = τ_in`, impossible by `hτin`!)
        rcases eq_or_lt_of_le htstar_ge with h_eq | hlt_star
        · rw [← h_eq]; exact ⟨hτin.2.1.le, hτin.2.2.1.le⟩
        · have hl1 : m_bot ≤ (w t_star).1 :=
            ge_of_tendsto (hz_cont.continuousAt (x := t_star) |>.tendsto.mono_left nhdsWithin_le_nhds)
              (Filter.Eventually.mono (Ioo_mem_nhdsLT hlt_star) fun τ hτ => (h_inside_before τ ⟨hτ.1.le, hτ.2⟩).1.le)
          have hl2 : (w t_star).1 ≤ n_top :=
            le_of_tendsto (hz_cont.continuousAt (x := t_star) |>.tendsto.mono_left nhdsWithin_le_nhds)
              (Filter.Eventually.mono (Ioo_mem_nhdsLT hlt_star) fun τ hτ => (h_inside_before τ ⟨hτ.1.le, hτ.2⟩).2.1.le)
          exact ⟨hl1, hl2⟩
      have htstar_fail : ¬ (m_bot < (w t_star).1 ∧ (w t_star).1 < n_top ∧
          -v₂ (w t_star).1 < (w t_star).2 ∧ (w t_star).2 < v₁ (w t_star).1) := by
        intro hok
        -- By openness around `w t_star`, `(t_star - δ, t_star + δ)` also satisfies `hok`, contradicting `t_star = sInf S_exit`!
        have hz_nhds : ∀ᶠ τ in 𝓝 t_star, m_bot < (w τ).1 ∧ (w τ).1 < n_top :=
          ((hz_cont.continuousAt (x := t_star)) (Ioo_mem_nhds hok.1 hok.2.1))
        have hv₁_at : ContinuousAt (fun τ => v₁ (w τ).1 - (w τ).2) t_star := by
          have hv₁_c : ContinuousAt v₁ (w t_star).1 :=
            hv₁_cont.continuousAt (Icc_mem_nhds (hgt_m.trans hok.1) hok.2.1)
          exact (hv₁_c.comp (f := fun r => (w r).1) (g := v₁) (hz_cont.continuousAt (x := t_star))).sub
            (hv_cont.continuousAt (x := t_star))
        have hv₂_at : ContinuousAt (fun τ => (w τ).2 + v₂ (w τ).1) t_star := by
          have hv₂_c : ContinuousAt v₂ (w t_star).1 :=
            hv₂_cont.continuousAt (Icc_mem_nhds hok.1 hok.2.1)
          exact (hv_cont.continuousAt (x := t_star)).add
            (hv₂_c.comp (f := fun r => (w r).1) (g := v₂) (hz_cont.continuousAt (x := t_star)))
        have h_all_ok : ∀ᶠ τ in 𝓝 t_star,
            m_bot < (w τ).1 ∧ (w τ).1 < n_top ∧ -v₂ (w τ).1 < (w τ).2 ∧ (w τ).2 < v₁ (w τ).1 := by
          filter_upwards [hz_nhds,
            hv₁_at (Ioi_mem_nhds (sub_pos.2 hok.2.2.2 : 0 < v₁ (w t_star).1 - (w t_star).2)),
            hv₂_at (Ioi_mem_nhds (by linarith [hok.2.2.1] : 0 < (w t_star).2 + v₂ (w t_star).1))] with τ hz h1 h2
          have h1' : 0 < v₁ (w τ).1 - (w τ).2 := h1
          have h2' : 0 < (w τ).2 + v₂ (w τ).1 := h2
          exact ⟨hz.1, hz.2, by linarith, by linarith⟩
        obtain ⟨δ_o, hδ_o_pos, hδ_o⟩ := Metric.eventually_nhds_iff.1 h_all_ok
        have htstar_lt_TL : t_star < T_L := lt_of_le_of_ne htstar_le fun h => by
          have : (w t_star).1 = m := by rw [h, hwTL_eq]
          linarith [hok.1, hgt_m]
        obtain ⟨τ_bad, hτbad_mem, hτbad_lt⟩ := exists_lt_of_csInf_lt hS_exit_ne
          (lt_min (by linarith) htstar_lt_TL : t_star < min (t_star + δ_o) T_L)
        have hτbad_dist : dist τ_bad t_star < δ_o := by
          have := csInf_le hS_exit_bdd hτbad_mem
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 this)]
          linarith [hτbad_lt.trans_le (min_le_left _ _)]
        exact hτbad_mem.2.2 (hδ_o hτbad_dist)
      have hτin_lt_star : τ_in < t_star := lt_of_le_of_ne htstar_ge fun h =>
        htstar_fail (h ▸ ⟨hτin.2.1, hτin.2.2.1, hτin.2.2.2.1, hτin.2.2.2.2⟩)
      have hv_bounds_tstar : -v₂ (w t_star).1 ≤ (w t_star).2 ∧ (w t_star).2 ≤ v₁ (w t_star).1 := by
        let cl₁ : ℝ → ℝ := fun τ => max m (min n_top (w τ).1)
        let cl₂ : ℝ → ℝ := fun τ => max m_bot (min n_top (w τ).1)
        have hcl₁_cont : Continuous (fun τ => v₁ (cl₁ τ) - (w τ).2) :=
          (hv₁_cont.comp_continuous (continuous_const.max (continuous_const.min hz_cont)) fun τ =>
            ⟨le_max_left _ _, max_le hm_lt_ntop.le (min_le_left _ _)⟩).sub hv_cont
        have hcl₂_cont : Continuous (fun τ => (w τ).2 + v₂ (cl₂ τ)) :=
          hv_cont.add (hv₂_cont.comp_continuous (continuous_const.max (continuous_const.min hz_cont)) fun τ =>
            ⟨le_max_left _ _, max_le hm_bot_lt_ntop.le (min_le_left _ _)⟩)
        have hcl₁_eq : cl₁ t_star = (w t_star).1 := by
          dsimp [cl₁]; rw [min_eq_right hz_tstar_mem.2, max_eq_right (hm_le_mbot.trans hz_tstar_mem.1)]
        have hcl₂_eq : cl₂ t_star = (w t_star).1 := by
          dsimp [cl₂]; rw [min_eq_right hz_tstar_mem.2, max_eq_right hz_tstar_mem.1]
        have h1 : 0 ≤ v₁ (cl₁ t_star) - (w t_star).2 := by
          refine ge_of_tendsto
            (hcl₁_cont.continuousAt (x := t_star) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio t_star))) ?_
          filter_upwards [Ioo_mem_nhdsLT hτin_lt_star] with τ hτ
          have hin := h_inside_before τ ⟨hτ.1.le, hτ.2⟩
          have heq : cl₁ τ = (w τ).1 := by
            dsimp [cl₁]; rw [min_eq_right hin.2.1.le, max_eq_right (hm_le_mbot.trans hin.1.le)]
          rw [heq]; linarith [hin.2.2.2]
        have h2 : 0 ≤ (w t_star).2 + v₂ (cl₂ t_star) := by
          refine ge_of_tendsto
            (hcl₂_cont.continuousAt (x := t_star) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio t_star))) ?_
          filter_upwards [Ioo_mem_nhdsLT hτin_lt_star] with τ hτ
          have hin := h_inside_before τ ⟨hτ.1.le, hτ.2⟩
          have heq : cl₂ τ = (w τ).1 := by
            dsimp [cl₂]; rw [min_eq_right hin.2.1.le, max_eq_right hin.1.le]
          rw [heq]; linarith [hin.2.2.1]
        rw [hcl₁_eq] at h1; rw [hcl₂_eq] at h2
        exact ⟨by linarith, by linarith⟩
      -- Case-split on which boundary of `R` `w t_star` hits!
      rcases eq_or_lt_of_le hz_tstar_mem.2 with hn_eq | hlt_n
      · -- Hits `(n_top, 0) = w t_top`!
        have hv_eq0 : (w t_star).2 = 0 := by
          have := hv_bounds_tstar
          rw [hn_eq, hv₁_ntop, hv₂_ntop, neg_zero] at this
          exact le_antisymm this.2 this.1
        have hweq : w t_star = w t_top := Prod.ext hn_eq (hv_eq0.trans hv_top_zero.symm)
        have htstar_lt_TL : t_star < T_L := lt_of_le_of_ne htstar_le fun h => by
          have : (w t_star).1 = m := by rw [h, hwTL_eq]
          linarith [hn_eq, hm_lt_ntop]
        exact absurd hweq.symm (hw_inj t_top t_star ht_top_pos.le (ht_bot_gt.trans htstar_gt_bot) htstar_lt_TL)
      · rcases eq_or_lt_of_le hv_bounds_tstar.2 with hv₁_eq | hv₁_lt
        · -- Hits top arc `(z, v₁ z) = w (τ₁ z)`!
          let r' := τ₁ (w t_star).1
          have hr'_spec := hτ₁_spec (w t_star).1 ⟨hm_le_mbot.trans hz_tstar_mem.1, hlt_n.le⟩
          have hweq : w t_star = w r' := Prod.ext hr'_spec.2.symm hv₁_eq
          have hr'_lt : r' < t_star := hr'_spec.1.2.trans_lt (ht_bot_gt.trans htstar_gt_bot)
          have htstar_lt_TL : t_star < T_L := lt_of_le_of_ne htstar_le fun h => by
            have hz_m : (w t_star).1 = m := by rw [h, hwTL_eq]
            linarith [hz_m, hz_tstar_mem.1, hgt_m]
          exact absurd hweq.symm (hw_inj r' t_star hr'_spec.1.1 hr'_lt htstar_lt_TL)
        · rcases eq_or_lt_of_le hv_bounds_tstar.1 with hv₂_eq | hv₂_lt
          · -- Hits bottom arc `(z, -v₂ z) = w (τ₂ z)`!
            let r' := τ₂ (w t_star).1
            have hr'_spec := hτ₂_spec (w t_star).1 ⟨hz_tstar_mem.1, hlt_n.le⟩
            have hweq : w t_star = w r' := Prod.ext hr'_spec.2.symm (by dsimp [v₂] at hv₂_eq; linarith)
            have hr'_lt : r' < t_star := hr'_spec.1.2.trans_lt htstar_gt_bot
            have htstar_lt_TL : t_star < T_L := lt_of_le_of_ne htstar_le fun h => by
              have hz_m : (w t_star).1 = m := by rw [h, hwTL_eq]
              linarith [hz_m, hz_tstar_mem.1, hgt_m]
            exact absurd hweq.symm (hw_inj r' t_star (ht_top_pos.le.trans hr'_spec.1.1) hr'_lt htstar_lt_TL)
          · -- Hits vertical left boundary `z = m_bot` with `-v₂(m_bot) = 0 < v(t_star) < v₁(m_bot)`!
            have hmbot_eq : (w t_star).1 = m_bot := le_antisymm
              (by_contra fun hgt => htstar_fail ⟨not_le.1 hgt, hlt_n, hv₂_lt, hv₁_lt⟩) hz_tstar_mem.1
            have hv_pos_star : 0 < (w t_star).2 := by
              have := hv₂_lt; rw [hmbot_eq, hv₂_mbot, neg_zero] at this; exact this
            have hzd : HasDerivAt (fun τ => (w τ).1) (w t_star).2 t_star :=
              (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t_star (hw_ode t_star)
            have hlt_left : ∀ᶠ τ in 𝓝[<] t_star, (w τ).1 < m_bot := by
              have htend : Tendsto (fun τ => (τ - t_star)⁻¹ * ((w τ).1 - m_bot)) (𝓝[<] t_star) (𝓝 (w t_star).2) :=
                ((hasDerivAt_iff_tendsto_slope.1 hzd).mono_left
                  (nhdsWithin_mono t_star fun _ hx => ne_of_lt hx)).congr
                  (fun τ => by simp [slope, smul_eq_mul, hmbot_eq])
              filter_upwards [htend (Ioi_mem_nhds hv_pos_star), self_mem_nhdsWithin] with τ hτ hτ_lt
              have hinv : (τ - t_star)⁻¹ < 0 := inv_neg''.2 (sub_neg.2 hτ_lt)
              have hneg : (w τ).1 - m_bot < 0 := neg_of_mul_pos_right hτ hinv.le
              linarith
            obtain ⟨τ₀, hτ₀_mem, hτ₀_lt⟩ :=
              (Filter.Eventually.and (Ioo_mem_nhdsLT hτin_lt_star) hlt_left).exists
            exact hτ₀_lt.not_ge (h_inside_before τ₀ ⟨hτ₀_mem.1.le, hτ₀_mem.2⟩).1.le
    refine ⟨h_mbot_eq_m, ?_⟩
    by_contra hne
    have hlt : t_bot < T_L := lt_of_le_of_ne ht_bot_le hne
    have hw0' : w 0 = (m, 0) := by simpa [w] using hw0
    have heq0 : w t_bot = w 0 := Prod.ext
      (by simpa [m_bot, hw0'] using h_mbot_eq_m) (by rw [hv_bot_zero, hw0'])
    exact hw_inj 0 t_bot le_rfl (ht_top_pos.trans ht_bot_gt) hlt heq0.symm
  have ht_bot_eq : t_bot = T_L := hm_bot_eq.2
  have hm_bot_eq_m : m_bot = m := hm_bot_eq.1
  have hn_top_eq_n : n_top = n := by
    have hmax : ∀ τ ∈ Set.Icc 0 T_L, (w τ).1 ≤ n_top := fun τ hτ => by
      rcases le_or_gt τ t_top with h1 | h1
      · exact hz_mono1.monotoneOn ⟨hτ.1, h1⟩ (right_mem_Icc.2 ht_top_pos.le) h1
      · have h2 : τ ∈ Set.Icc t_top t_bot := ⟨h1.le, ht_bot_eq ▸ hτ.2⟩
        simpa [n_top] using hz_anti2.antitoneOn (left_mem_Icc.2 ht_bot_gt.le) h2 h1.le
    have hnt_ge : n ≤ n_top := by
      have := hmax t_max₀ ⟨ht_max₀_Ioo.1.le, ht_max₀_Ioo.2.le⟩
      dsimp [w] at this; rw [hw_tmax₀] at this; exact this
    exact le_antisymm hn_top_le_n hnt_ge
  have hw0' : w 0 = (m, 0) := by simpa [w] using hw0
  have hv₁_m : v₁ m = 0 := by
    have h1 : 0 = τ₁ m := hτ₁_uniq m (left_mem_Icc.2 hm_lt_ntop.le) 0 (left_mem_Icc.2 ht_top_pos.le)
      (by rw [hw0'])
    dsimp [v₁]; rw [← h1, hw0']
  have hv₂_m : v₂ m = 0 := by rw [← hm_bot_eq_m]; exact hv₂_mbot
  have hv₁_n : v₁ n = 0 := by rw [← hn_top_eq_n]; exact hv₁_ntop
  have hv₂_n : v₂ n = 0 := by rw [← hn_top_eq_n]; exact hv₂_ntop
  -- Derivatives of `v₁, v₂` on `(m, n)` via `HasDerivAt.of_local_left_inverse`
  have hv_deriv : ∀ z ∈ Set.Ioo m n,
      HasDerivAt v₁ (lp.F z / v₁ z + lp.G z) z ∧ HasDerivAt v₂ (lp.F z / v₂ z - lp.G z) z := by
    intro z hz
    have hz' : z ∈ Set.Ioo m n_top := by rwa [hn_top_eq_n]
    have hz_mbot : z ∈ Set.Ioo m_bot n_top := by rwa [hm_bot_eq_m]
    -- `τ₁` inverse derivative at `z`
    have hspec₁ := hτ₁_spec z ⟨hz'.1.le, hz'.2.le⟩
    have hr₁_Ioo : τ₁ z ∈ Set.Ioo 0 t_top := ⟨lt_of_le_of_ne hspec₁.1.1 (fun h => by
      have := hspec₁.2; rw [← h, hw0'] at this; exact hz'.1.ne' (by simpa using this.symm)),
      lt_of_le_of_ne hspec₁.1.2 (fun h => by
        have := hspec₁.2; rw [h] at this; exact hz'.2.ne (by simpa [n_top] using this.symm))⟩
    have hzd₁ : HasDerivAt (fun r => (w r).1) (v₁ z) (τ₁ z) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (τ₁ z) (hw_ode (τ₁ z))).congr_deriv rfl
    have hv₁_ne : v₁ z ≠ 0 := (hv₁_pos_Ioo z hz').ne'
    have hτ₁_tend : Tendsto τ₁ (𝓝 z) (𝓝 (τ₁ z)) :=
      hτ₁_cont.continuousAt (Icc_mem_nhds hz'.1 hz'.2)
    have hτ₁_inv : ∀ᶠ y in 𝓝 z, (w (τ₁ y)).1 = y := by
      filter_upwards [Ioo_mem_nhds hz'.1 hz'.2] with y hy
      exact (hτ₁_spec y ⟨hy.1.le, hy.2.le⟩).2
    have hτ₁_deriv : HasDerivAt τ₁ (v₁ z)⁻¹ z :=
      HasDerivAt.of_local_left_inverse hτ₁_tend hzd₁ hv₁_ne hτ₁_inv
    have hvd₁ : HasDerivAt (fun r => (w r).2) (lp.F z + lp.G z * v₁ z) (τ₁ z) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (τ₁ z) (hw_ode (τ₁ z))).congr_deriv
        (by dsimp [v₁]; rw [hspec₁.2])
    have hv₁_deriv : HasDerivAt v₁ (lp.F z / v₁ z + lp.G z) z := by
      have hc := hvd₁.comp z hτ₁_deriv
      refine hc.congr_deriv ?_
      rw [add_mul, mul_assoc, mul_inv_cancel₀ hv₁_ne, mul_one, ← div_eq_mul_inv]
    -- `τ₂` inverse derivative at `z`
    have hspec₂ := hτ₂_spec z ⟨hz_mbot.1.le, hz_mbot.2.le⟩
    have hr₂_Ioo : τ₂ z ∈ Set.Ioo t_top t_bot := ⟨lt_of_le_of_ne hspec₂.1.1 (fun h => by
      have := hspec₂.2; rw [← h] at this; exact hz_mbot.2.ne (by simpa [n_top] using this.symm)),
      lt_of_le_of_ne hspec₂.1.2 (fun h => by
        have := hspec₂.2; rw [h] at this; exact hz_mbot.1.ne' (by simpa [m_bot] using this.symm))⟩
    have hzd₂ : HasDerivAt (fun r => (w r).1) (-v₂ z) (τ₂ z) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (τ₂ z) (hw_ode (τ₂ z))).congr_deriv
        (by dsimp [v₂]; ring)
    have hv₂_ne : v₂ z ≠ 0 := (hv₂_pos_Ioo z hz_mbot).ne'
    have hτ₂_tend : Tendsto τ₂ (𝓝 z) (𝓝 (τ₂ z)) :=
      hτ₂_cont.continuousAt (Icc_mem_nhds hz_mbot.1 hz_mbot.2)
    have hτ₂_inv : ∀ᶠ y in 𝓝 z, (w (τ₂ y)).1 = y := by
      filter_upwards [Ioo_mem_nhds hz_mbot.1 hz_mbot.2] with y hy
      exact (hτ₂_spec y ⟨hy.1.le, hy.2.le⟩).2
    have hτ₂_deriv : HasDerivAt τ₂ (-v₂ z)⁻¹ z :=
      HasDerivAt.of_local_left_inverse hτ₂_tend hzd₂ (neg_ne_zero.2 hv₂_ne) hτ₂_inv
    have hvd₂ : HasDerivAt (fun r => -(w r).2) (-(lp.F z + lp.G z * (-v₂ z))) (τ₂ z) :=
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (τ₂ z) (hw_ode (τ₂ z))).neg).congr_deriv
        (by dsimp [v₂]; rw [hspec₂.2]; ring)
    have hv₂_deriv : HasDerivAt v₂ (lp.F z / v₂ z - lp.G z) z := by
      have hc := hvd₂.comp z hτ₂_deriv
      refine hc.congr_deriv ?_
      field_simp [hv₂_ne]; ring
    exact ⟨hv₁_deriv, hv₂_deriv⟩
  -- Assemble `SingleOval`
  refine ⟨⟨m, n, e, T_L, t_top, γ, w, v₁, v₂, fun _ => rfl, hm_pos, hm_lt_e, he_lt_n, rfl,
    hmk_gt_L, hnk_lt_r, ⟨ht_top_pos, ht_top_lt_TL⟩, hw0', Prod.ext hn_top_eq_n hv_top_zero,
    hw_ode, hw_per, hminper, hw_pos, hγ_range, fun t => hside _ (hγ_range ▸ ⟨t, rfl⟩),
    hγ_ode, hγ_per, hz_mono1, ht_bot_eq ▸ hz_anti2, hv_pos_top, ht_bot_eq ▸ hv_neg_bot,
    (by rwa [← hn_top_eq_n]), (by rwa [← hm_bot_eq_m, ← hn_top_eq_n]),
    fun z hz => ⟨hv₁_pos_Ioo z (hn_top_eq_n ▸ hz), hv₂_pos_Ioo z (hm_bot_eq_m ▸ hn_top_eq_n ▸ hz)⟩,
    ⟨hv₁_m, hv₁_n, hv₂_m, hv₂_n⟩,
    fun τ hτ => by
      have hz_mem : (w τ).1 ∈ Set.Icc m n_top := ⟨by simpa [hw0'] using hz_mono1.monotoneOn (left_mem_Icc.2 ht_top_pos.le) hτ hτ.1,
        by simpa [n_top] using hz_mono1.monotoneOn hτ (right_mem_Icc.2 ht_top_pos.le) hτ.2⟩
      have huniq : τ = τ₁ (w τ).1 := hτ₁_uniq _ hz_mem τ hτ rfl
      exact Prod.ext rfl (by dsimp [v₁]; rw [← huniq]),
    fun τ hτ => by
      have hτ' : τ ∈ Set.Icc t_top t_bot := ht_bot_eq.symm ▸ hτ
      have hz_mem : (w τ).1 ∈ Set.Icc m_bot n_top := ⟨by simpa [m_bot] using hz_anti2.antitoneOn hτ' (right_mem_Icc.2 ht_bot_gt.le) hτ'.2,
        by simpa [n_top] using hz_anti2.antitoneOn (left_mem_Icc.2 ht_bot_gt.le) hτ' hτ'.1⟩
      have huniq : τ = τ₂ (w τ).1 := hτ₂_uniq _ hz_mem τ hτ' rfl
      exact Prod.ext rfl (by dsimp [v₂]; rw [← huniq, neg_neg]),
    hv_deriv⟩⟩

namespace SingleOval

variable {lp : LienardParams} {wr : WellRootData lp} {Γ : Set (ℝ × ℝ)}

lemma F_G_continuousOn (so : SingleOval lp wr Γ) :
    ContinuousOn lp.F (Set.Icc so.m so.n) ∧ ContinuousOn lp.G (Set.Icc so.m so.n) := by
  have hsub : Set.Icc so.m so.n ⊆ Set.Ioi 0 := fun _ hz => so.hm_pos.trans_le hz.1
  exact ⟨(lp.contDiffOn_F_G.1.continuousOn).mono hsub, (lp.contDiffOn_F_G.2.continuousOn).mono hsub⟩

/-- Energy integral `eq:energy` along upper branch `v_pos`. -/
lemma energy_integral_pos (so : SingleOval lp wr Γ) {z₀ z₁ : ℝ}
    (hz₀ : so.m ≤ z₀) (hle : z₀ ≤ z₁) (hz₁ : z₁ ≤ so.n) :
    so.v_pos z₁ ^ 2 / 2 - so.v_pos z₀ ^ 2 / 2 =
      ∫ z in z₀..z₁, (lp.F z + lp.G z * so.v_pos z) := by
  have hcont_f : ContinuousOn (fun z => so.v_pos z ^ 2 / 2) (Set.Icc z₀ z₁) :=
    ((so.hv_pos_cont.pow 2).div_const 2).mono (Set.Icc_subset_Icc hz₀ hz₁)
  have hcont_g : ContinuousOn (fun z => lp.F z + lp.G z * so.v_pos z) (Set.Icc z₀ z₁) :=
    ((so.F_G_continuousOn.1.add (so.F_G_continuousOn.2.mul so.hv_pos_cont))).mono
      (Set.Icc_subset_Icc hz₀ hz₁)
  have hd : ∀ z ∈ Set.Ioo z₀ z₁, HasDerivAt (fun x => so.v_pos x ^ 2 / 2)
      (lp.F z + lp.G z * so.v_pos z) z := fun z hz => by
    have hz_Ioo : z ∈ Set.Ioo so.m so.n := ⟨hz₀.trans_lt hz.1, hz.2.trans_le hz₁⟩
    have hv := (so.hv_deriv z hz_Ioo).1
    have hv_ne : so.v_pos z ≠ 0 := (so.hv_Ioo_pos z hz_Ioo).1.ne'
    have h2 : HasDerivAt (fun x => so.v_pos x ^ 2 / 2)
        (2 * so.v_pos z ^ 1 * (lp.F z / so.v_pos z + lp.G z) / 2) z :=
      ((hv.pow 2).div_const 2)
    convert h2 using 1; field_simp [hv_ne]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont_f hd
    (hcont_g.intervalIntegrable_of_Icc hle)).symm

/-- Energy integral `eq:energy` along lower branch `v_neg`. -/
lemma energy_integral_neg (so : SingleOval lp wr Γ) {z₀ z₁ : ℝ}
    (hz₀ : so.m ≤ z₀) (hle : z₀ ≤ z₁) (hz₁ : z₁ ≤ so.n) :
    so.v_neg z₁ ^ 2 / 2 - so.v_neg z₀ ^ 2 / 2 =
      ∫ z in z₀..z₁, (lp.F z - lp.G z * so.v_neg z) := by
  have hcont_f : ContinuousOn (fun z => so.v_neg z ^ 2 / 2) (Set.Icc z₀ z₁) :=
    ((so.hv_neg_cont.pow 2).div_const 2).mono (Set.Icc_subset_Icc hz₀ hz₁)
  have hcont_g : ContinuousOn (fun z => lp.F z - lp.G z * so.v_neg z) (Set.Icc z₀ z₁) :=
    ((so.F_G_continuousOn.1.sub (so.F_G_continuousOn.2.mul so.hv_neg_cont))).mono
      (Set.Icc_subset_Icc hz₀ hz₁)
  have hd : ∀ z ∈ Set.Ioo z₀ z₁, HasDerivAt (fun x => so.v_neg x ^ 2 / 2)
      (lp.F z - lp.G z * so.v_neg z) z := fun z hz => by
    have hz_Ioo : z ∈ Set.Ioo so.m so.n := ⟨hz₀.trans_lt hz.1, hz.2.trans_le hz₁⟩
    have hv := (so.hv_deriv z hz_Ioo).2
    have hv_ne : so.v_neg z ≠ 0 := (so.hv_Ioo_pos z hz_Ioo).2.ne'
    have h2 : HasDerivAt (fun x => so.v_neg x ^ 2 / 2)
        (2 * so.v_neg z ^ 1 * (lp.F z / so.v_neg z - lp.G z) / 2) z :=
      ((hv.pow 2).div_const 2)
    convert h2 using 1; field_simp [hv_ne]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont_f hd
    (hcont_g.intervalIntegrable_of_Icc hle)).symm

/-- Energy balance `eq:balance`: `∫_m^n G(z) (v_+(z) + v_-(z)) dz = 0`. -/
lemma energy_balance (so : SingleOval lp wr Γ) :
    ∫ z in so.m..so.n, lp.G z * (so.v_pos z + so.v_neg z) = 0 := by
  have hmn : so.m ≤ so.n := (so.hm_lt_e.trans so.he_lt_n).le
  have h1 := so.energy_integral_pos le_rfl hmn le_rfl
  have h2 := so.energy_integral_neg le_rfl hmn le_rfl
  have hi1 : IntervalIntegrable (fun z => lp.F z + lp.G z * so.v_pos z) MeasureTheory.volume so.m so.n :=
    (so.F_G_continuousOn.1.add (so.F_G_continuousOn.2.mul so.hv_pos_cont)).intervalIntegrable_of_Icc hmn
  have hi2 : IntervalIntegrable (fun z => lp.F z - lp.G z * so.v_neg z) MeasureTheory.volume so.m so.n :=
    (so.F_G_continuousOn.1.sub (so.F_G_continuousOn.2.mul so.hv_neg_cont)).intervalIntegrable_of_Icc hmn
  have hdiff := congrArg₂ (· - ·) h1 h2
  rw [so.hv_zero.1, so.hv_zero.2.1, so.hv_zero.2.2.1, so.hv_zero.2.2.2] at hdiff
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_self] at hdiff
  rw [← intervalIntegral.integral_sub hi1 hi2] at hdiff
  have hcongr : (fun z => (lp.F z + lp.G z * so.v_pos z) - (lp.F z - lp.G z * so.v_neg z)) =
      fun z => lp.G z * (so.v_pos z + so.v_neg z) := funext fun z => by ring
  rw [hcongr] at hdiff
  exact hdiff.symm

/-- `G(z)` vanishes somewhere on `(m, n)` whenever `G ≢ 0`. -/
lemma exists_G_eq_zero (so : SingleOval lp wr Γ)
    (hG_ne : ¬ (lp.A = 0 ∧ lp.B = 0 ∧ lp.C = 0)) :
    ∃ z ∈ Set.Ioo so.m so.n, lp.G z = 0 := by
  by_contra hnone
  push Not at hnone
  have hcont_G : ContinuousOn lp.G (Set.Icc so.m so.n) := so.F_G_continuousOn.2
  have h_all_pos_or_neg : (∀ z ∈ Set.Ioo so.m so.n, 0 < lp.G z) ∨ (∀ z ∈ Set.Ioo so.m so.n, lp.G z < 0) := by
    let z_mid := so.e
    have hz_mid : z_mid ∈ Set.Ioo so.m so.n := ⟨so.hm_lt_e, so.he_lt_n⟩
    rcases lt_or_gt_of_ne (hnone z_mid hz_mid) with hneg | hpos
    · right; intro z hz
      by_contra hge; push Not at hge
      rcases le_or_gt z z_mid with hle | hgt
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hle
          (hcont_G.mono (Set.Icc_subset_Icc hz.1.le hz_mid.2.le)) ⟨hneg.le, hge⟩
        exact hnone c ⟨hz.1.trans_le hc.1, hc.2.trans_lt hz_mid.2⟩ hc0
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hgt.le
          (hcont_G.mono (Set.Icc_subset_Icc hz_mid.1.le hz.2.le)) ⟨hneg.le, hge⟩
        exact hnone c ⟨hz_mid.1.trans_le hc.1, hc.2.trans_lt hz.2⟩ hc0
    · left; intro z hz
      by_contra hle; push Not at hle
      rcases le_or_gt z z_mid with hle' | hgt
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hle'
          (hcont_G.mono (Set.Icc_subset_Icc hz.1.le hz_mid.2.le)) ⟨hle, hpos.le⟩
        exact hnone c ⟨hz.1.trans_le hc.1, hc.2.trans_lt hz_mid.2⟩ hc0
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hgt.le
          (hcont_G.mono (Set.Icc_subset_Icc hz_mid.1.le hz.2.le)) ⟨hle, hpos.le⟩
        exact hnone c ⟨hz_mid.1.trans_le hc.1, hc.2.trans_lt hz.2⟩ hc0
  have hbal := so.energy_balance
  have hmn : so.m < so.n := so.hm_lt_e.trans so.he_lt_n
  have hint_cont : ContinuousOn (fun z => lp.G z * (so.v_pos z + so.v_neg z)) (Set.Icc so.m so.n) :=
    hcont_G.mul (so.hv_pos_cont.add so.hv_neg_cont)
  rcases h_all_pos_or_neg with hpos | hneg
  · have hz_mid_pos : 0 < lp.G so.e * (so.v_pos so.e + so.v_neg so.e) := by
      have hv := so.hv_Ioo_pos so.e ⟨so.hm_lt_e, so.he_lt_n⟩
      exact mul_pos (hpos so.e ⟨so.hm_lt_e, so.he_lt_n⟩) (add_pos hv.1 hv.2)
    have h_int_pos : 0 < ∫ z in so.m..so.n, lp.G z * (so.v_pos z + so.v_neg z) :=
      intervalIntegral.integral_pos hmn hint_cont
        (fun z hz => by
          rcases eq_or_lt_of_le hz.2 with rfl | h2
          · simp [so.hv_zero.2.1, so.hv_zero.2.2.2]
          · have hv := so.hv_Ioo_pos z ⟨hz.1, h2⟩
            exact mul_nonneg (hpos z ⟨hz.1, h2⟩).le (add_pos hv.1 hv.2).le)
        ⟨so.e, ⟨so.hm_lt_e.le, so.he_lt_n.le⟩, hz_mid_pos⟩
    linarith
  · have hz_mid_pos : 0 < (-lp.G so.e) * (so.v_pos so.e + so.v_neg so.e) := by
      have hv := so.hv_Ioo_pos so.e ⟨so.hm_lt_e, so.he_lt_n⟩
      exact mul_pos (neg_pos.2 (hneg so.e ⟨so.hm_lt_e, so.he_lt_n⟩)) (add_pos hv.1 hv.2)
    have h_int_pos : 0 < ∫ z in so.m..so.n, (-lp.G z) * (so.v_pos z + so.v_neg z) :=
      intervalIntegral.integral_pos hmn (hcont_G.neg.mul (so.hv_pos_cont.add so.hv_neg_cont))
        (fun z hz => by
          rcases eq_or_lt_of_le hz.2 with rfl | h2
          · simp [so.hv_zero.2.1, so.hv_zero.2.2.2]
          · have hv := so.hv_Ioo_pos z ⟨hz.1, h2⟩
            exact mul_nonneg (neg_pos.2 (hneg z ⟨hz.1, h2⟩)).le (add_pos hv.1 hv.2).le)
        ⟨so.e, ⟨so.hm_lt_e.le, so.he_lt_n.le⟩, hz_mid_pos⟩
    have hneg_bal : ∫ z in so.m..so.n, (-lp.G z) * (so.v_pos z + so.v_neg z) = 0 := by
      simpa [neg_mul, intervalIntegral.integral_neg] using congrArg Neg.neg hbal
    linarith

lemma div_integral_eq_time_integral_G (so : SingleOval lp wr Γ) :
    ∫ t in 0..(lp.δ * so.T_L), lp.toNormalParams.normalField.div (so.γ t) =
      ∫ τ in 0..so.T_L, lp.G (so.w τ).1 := by
  have h1 := lp.integral_div_eq_integral_G (mul_pos lp.hδ_pos (so.ht_max_Ioo.1.trans so.ht_max_Ioo.2))
    so.hγ_ode so.hγ_per so.hγ_side
  simpa [mul_div_cancel_left₀ _ lp.hδ_pos.ne', so.hw_def] using h1

/-- Subinterval change-of-variables along upper branch `v_pos`. -/
lemma time_integral_top_sub (so : SingleOval lp wr Γ) {τ_a τ_b : ℝ}
    (ha : 0 < τ_a) (hab : τ_a ≤ τ_b) (hb : τ_b < so.t_max)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc so.m so.n)) :
    ∫ τ in τ_a..τ_b, φ (so.w τ).1 =
      ∫ z in (so.w τ_a).1..(so.w τ_b).1, φ z / so.v_pos z := by
  let z_a := (so.w τ_a).1
  let z_b := (so.w τ_b).1
  have hza_gt : so.m < z_a := by
    have := so.hz_mono (left_mem_Icc.2 (so.ht_max_Ioo.1.le)) ⟨ha.le, (hab.trans_lt hb).le⟩ ha
    simpa [so.hw0, z_a] using this
  have hzb_lt : z_b < so.n := by
    have := so.hz_mono ⟨(ha.le.trans hab), hb.le⟩ (right_mem_Icc.2 so.ht_max_Ioo.1.le) hb
    simpa [so.hwtmax, z_b] using this
  have hzab : z_a ≤ z_b := so.hz_mono.monotoneOn ⟨ha.le, (hab.trans_lt hb).le⟩ ⟨ha.le.trans hab, hb.le⟩ hab
  have hcont_g : ContinuousOn (fun z => φ z / so.v_pos z) (Set.Icc z_a z_b) := by
    refine (hφ.mono (Set.Icc_subset_Icc hza_gt.le hzb_lt.le)).div
      (so.hv_pos_cont.mono (Set.Icc_subset_Icc hza_gt.le hzb_lt.le)) fun z hz => ?_
    exact (so.hv_Ioo_pos z ⟨hza_gt.trans_le hz.1, hz.2.trans_lt hzb_lt⟩).1.ne'
  let Φ : ℝ → ℝ := fun τ => ∫ z in z_a..(so.w τ).1, φ z / so.v_pos z
  have hΦ_deriv : ∀ τ ∈ Set.Icc τ_a τ_b, HasDerivAt Φ (φ (so.w τ).1) τ := by
    intro τ hτ
    have hzτ_mem : (so.w τ).1 ∈ Set.Icc z_a z_b :=
      ⟨so.hz_mono.monotoneOn ⟨ha.le, (hab.trans_lt hb).le⟩ ⟨ha.le.trans hτ.1, hτ.2.trans_lt hb |>.le⟩ hτ.1,
       so.hz_mono.monotoneOn ⟨ha.le.trans hτ.1, hτ.2.trans_lt hb |>.le⟩ ⟨ha.le.trans hab, hb.le⟩ hτ.2⟩
    have hzτ_Ioo : (so.w τ).1 ∈ Set.Ioo so.m so.n := ⟨hza_gt.trans_le hzτ_mem.1, hzτ_mem.2.trans_lt hzb_lt⟩
    have hcont_at : ContinuousAt (fun z => φ z / so.v_pos z) (so.w τ).1 := by
      have hm1 : Set.Icc so.m so.n ∈ 𝓝 (so.w τ).1 := Icc_mem_nhds hzτ_Ioo.1 hzτ_Ioo.2
      exact (hφ.continuousAt hm1).div (so.hv_pos_cont.continuousAt hm1) (so.hv_Ioo_pos _ hzτ_Ioo).1.ne'
    have h_int_ab : IntervalIntegrable (fun z => φ z / so.v_pos z) MeasureTheory.volume z_a (so.w τ).1 :=
      (hcont_g.mono (Set.Icc_subset_Icc le_rfl hzτ_mem.2)).intervalIntegrable_of_Icc hzτ_mem.1
    have h_int_F := intervalIntegral.integral_hasDerivAt_right h_int_ab
      (((hφ.mono Set.Ioo_subset_Icc_self).div (so.hv_pos_cont.mono Set.Ioo_subset_Icc_self)
        fun z hz => (so.hv_Ioo_pos z hz).1.ne').stronglyMeasurableAtFilter isOpen_Ioo (so.w τ).1 hzτ_Ioo)
      hcont_at
    have hzd : HasDerivAt (fun r => (so.w r).1) (so.w τ).2 τ :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (so.hw_ode τ)).congr_deriv rfl
    have hc := h_int_F.comp τ hzd
    have hgr := congrArg Prod.snd (so.hw_graph_top τ ⟨ha.le.trans hτ.1, hτ.2.trans hb.le⟩)
    dsimp only at hgr
    have hv_ne : so.v_pos (so.w τ).1 ≠ 0 := (so.hv_Ioo_pos _ hzτ_Ioo).1.ne'
    exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
      (by rw [hgr]; field_simp [hv_ne])
  have hΦ_cont : ContinuousOn Φ (Set.Icc τ_a τ_b) := fun τ hτ =>
    (hΦ_deriv τ hτ).continuousAt.continuousWithinAt
  have hφ_int : IntervalIntegrable (fun τ => φ (so.w τ).1) MeasureTheory.volume τ_a τ_b := by
    have h_map : MapsTo (fun r => (so.w r).1) (Set.Icc τ_a τ_b) (Set.Icc so.m so.n) := fun r hr => by
      have h1 := so.hz_mono.monotoneOn (left_mem_Icc.2 so.ht_max_Ioo.1.le) ⟨ha.le.trans hr.1, (hr.2.trans_lt hb).le⟩ (ha.le.trans hr.1)
      have h2 := so.hz_mono.monotoneOn ⟨ha.le.trans hr.1, (hr.2.trans_lt hb).le⟩ (right_mem_Icc.2 so.ht_max_Ioo.1.le) (hr.2.trans hb.le)
      exact ⟨by simpa [so.hw0] using h1, by simpa [so.hwtmax] using h2⟩
    have hw_fst_cont : Continuous fun r => (so.w r).1 :=
      continuous_fst.comp (continuous_iff_continuousAt.2 fun r => (so.hw_ode r).continuousAt)
    exact (hφ.comp hw_fst_cont.continuousOn h_map).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hΦ_cont
    (fun τ hτ => hΦ_deriv τ ⟨hτ.1.le, hτ.2.le⟩) hφ_int
  have h_end : Φ τ_b - Φ τ_a = ∫ z in z_a..z_b, φ z / so.v_pos z := by
    dsimp [Φ, z_a, z_b]; simp
  linarith [hftc, h_end]

/-- Subinterval change-of-variables along lower branch `v_neg`. -/
lemma time_integral_bot_sub (so : SingleOval lp wr Γ) {τ_a τ_b : ℝ}
    (ha : so.t_max < τ_a) (hab : τ_a ≤ τ_b) (hb : τ_b < so.T_L)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc so.m so.n)) :
    ∫ τ in τ_a..τ_b, φ (so.w τ).1 =
      ∫ z in (so.w τ_b).1..(so.w τ_a).1, φ z / so.v_neg z := by
  let z_b := (so.w τ_b).1
  let z_a := (so.w τ_a).1
  have hzb_gt : so.m < z_b := by
    have := so.hz_anti ⟨(ha.le.trans hab), hb.le⟩ (right_mem_Icc.2 so.ht_max_Ioo.2.le) hb
    have hwTL : so.w so.T_L = (so.m, 0) := by simpa [so.hw0] using so.hw_per 0
    simpa [hwTL, z_b] using this
  have hza_lt : z_a < so.n := by
    have := so.hz_anti (left_mem_Icc.2 so.ht_max_Ioo.2.le) ⟨ha.le, (hab.trans_lt hb).le⟩ ha
    simpa [so.hwtmax, z_a] using this
  have hzba : z_b ≤ z_a := so.hz_anti.antitoneOn ⟨ha.le, (hab.trans_lt hb).le⟩ ⟨ha.le.trans hab, hb.le⟩ hab
  have hcont_g : ContinuousOn (fun z => φ z / so.v_neg z) (Set.Icc z_b z_a) := by
    refine (hφ.mono (Set.Icc_subset_Icc hzb_gt.le hza_lt.le)).div
      (so.hv_neg_cont.mono (Set.Icc_subset_Icc hzb_gt.le hza_lt.le)) fun z hz => ?_
    exact (so.hv_Ioo_pos z ⟨hzb_gt.trans_le hz.1, hz.2.trans_lt hza_lt⟩).2.ne'
  let Φ : ℝ → ℝ := fun τ => -(∫ z in z_b..(so.w τ).1, φ z / so.v_neg z)
  have hΦ_deriv : ∀ τ ∈ Set.Icc τ_a τ_b, HasDerivAt Φ (φ (so.w τ).1) τ := by
    intro τ hτ
    have hzτ_mem : (so.w τ).1 ∈ Set.Icc z_b z_a :=
      ⟨so.hz_anti.antitoneOn ⟨ha.le.trans hτ.1, hτ.2.trans hb.le⟩ ⟨ha.le.trans hab, hb.le⟩ hτ.2,
       so.hz_anti.antitoneOn ⟨ha.le, (hab.trans_lt hb).le⟩ ⟨ha.le.trans hτ.1, hτ.2.trans hb.le⟩ hτ.1⟩
    have hzτ_Ioo : (so.w τ).1 ∈ Set.Ioo so.m so.n := ⟨hzb_gt.trans_le hzτ_mem.1, hzτ_mem.2.trans_lt hza_lt⟩
    have hcont_at : ContinuousAt (fun z => φ z / so.v_neg z) (so.w τ).1 := by
      have hm1 : Set.Icc so.m so.n ∈ 𝓝 (so.w τ).1 := Icc_mem_nhds hzτ_Ioo.1 hzτ_Ioo.2
      exact (hφ.continuousAt hm1).div (so.hv_neg_cont.continuousAt hm1) (so.hv_Ioo_pos _ hzτ_Ioo).2.ne'
    have h_int_b : IntervalIntegrable (fun z => φ z / so.v_neg z) MeasureTheory.volume z_b (so.w τ).1 :=
      (hcont_g.mono (Set.Icc_subset_Icc le_rfl hzτ_mem.2)).intervalIntegrable_of_Icc hzτ_mem.1
    have h_int_F := intervalIntegral.integral_hasDerivAt_right h_int_b
      (((hφ.mono Set.Ioo_subset_Icc_self).div (so.hv_neg_cont.mono Set.Ioo_subset_Icc_self)
        fun z hz => (so.hv_Ioo_pos z hz).2.ne').stronglyMeasurableAtFilter isOpen_Ioo (so.w τ).1 hzτ_Ioo)
      hcont_at
    have hzd : HasDerivAt (fun r => (so.w r).1) (so.w τ).2 τ :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ (so.hw_ode τ)).congr_deriv rfl
    have hc := (h_int_F.comp τ hzd).neg
    have hgr := congrArg Prod.snd (so.hw_graph_bot τ ⟨ha.le.trans hτ.1, hτ.2.trans hb.le⟩)
    dsimp only at hgr
    have hv_ne : so.v_neg (so.w τ).1 ≠ 0 := (so.hv_Ioo_pos _ hzτ_Ioo).2.ne'
    exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
      (by rw [hgr]; field_simp [hv_ne])
  have hΦ_cont : ContinuousOn Φ (Set.Icc τ_a τ_b) := fun τ hτ =>
    (hΦ_deriv τ hτ).continuousAt.continuousWithinAt
  have hφ_int : IntervalIntegrable (fun τ => φ (so.w τ).1) MeasureTheory.volume τ_a τ_b := by
    have hhwTL : so.w so.T_L = (so.m, 0) := by simpa [so.hw0] using so.hw_per 0
    have h_map : MapsTo (fun r => (so.w r).1) (Set.Icc τ_a τ_b) (Set.Icc so.m so.n) := fun r hr => by
      have h1 := so.hz_anti.antitoneOn ⟨ha.le.trans hr.1, hr.2.trans hb.le⟩ (right_mem_Icc.2 so.ht_max_Ioo.2.le) (hr.2.trans hb.le)
      have h2 := so.hz_anti.antitoneOn (left_mem_Icc.2 so.ht_max_Ioo.2.le) ⟨ha.le.trans hr.1, hr.2.trans hb.le⟩ (ha.le.trans hr.1)
      exact ⟨by simpa [hhwTL] using h1, by simpa [so.hwtmax] using h2⟩
    have hw_fst_cont : Continuous fun r => (so.w r).1 :=
      continuous_fst.comp (continuous_iff_continuousAt.2 fun r => (so.hw_ode r).continuousAt)
    exact (hφ.comp hw_fst_cont.continuousOn h_map).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hΦ_cont
    (fun τ hτ => hΦ_deriv τ ⟨hτ.1.le, hτ.2.le⟩) hφ_int
  have h_end : Φ τ_b - Φ τ_a = ∫ z in z_b..z_a, φ z / so.v_neg z := by
    dsimp [Φ, z_b, z_a]; simp
  linarith [hftc, h_end]

end SingleOval

/-- Two-sided condition `eq:twosides`: if `G ≢ 0` and periodic orbits exist on both sides
(`x > 0` and `x < 0`), then `β ≠ 0` and `β * ((2 - k) * d) < 0`. -/
theorem two_sided_condition {p : NormalParams} (hk : 0 < p.k)
    (hG : ¬ (p.α = 0 ∧ p.β = 0 ∧ (2 - p.k) * p.d = 0))
    {lp₁ lp₂ : LienardParams}
    (hlp₁ : lp₁.toNormalParams = p ∧ lp₁.s = 1)
    (hlp₂ : lp₂.toNormalParams = p ∧ lp₂.s = -1)
    (wr₁ : WellRootData lp₁) (wr₂ : WellRootData lp₂)
    {Γ₁ Γ₂ : Set (ℝ × ℝ)}
    (hΓ₁ : IsPeriodicOrbit (normalField p) Γ₁) (hside₁ : ∀ q ∈ Γ₁, 0 < q.1)
    (hΓ₂ : IsPeriodicOrbit (normalField p) Γ₂) (hside₂ : ∀ q ∈ Γ₂, q.1 < 0) :
    p.β ≠ 0 ∧ p.β * ((2 - p.k) * p.d) < 0 := by
  obtain ⟨so₁⟩ := lp₁.exists_single_oval_of_well wr₁ (hlp₁.1 ▸ hΓ₁) fun q hq => by
    rw [hlp₁.2, one_mul]; exact hside₁ q hq
  obtain ⟨so₂⟩ := lp₂.exists_single_oval_of_well wr₂ (hlp₂.1 ▸ hΓ₂) fun q hq => by
    rw [hlp₂.2]; linarith [hside₂ q hq]
  have hk1 : lp₁.k = p.k := congrArg NormalParams.k hlp₁.1
  have hα1 : lp₁.α = p.α := congrArg NormalParams.α hlp₁.1
  have hβ1 : lp₁.β = p.β := congrArg NormalParams.β hlp₁.1
  have hd1 : lp₁.d = p.d := congrArg NormalParams.d hlp₁.1
  have hk2 : lp₂.k = p.k := congrArg NormalParams.k hlp₂.1
  have hα2 : lp₂.α = p.α := congrArg NormalParams.α hlp₂.1
  have hβ2 : lp₂.β = p.β := congrArg NormalParams.β hlp₂.1
  have hd2 : lp₂.d = p.d := congrArg NormalParams.d hlp₂.1
  have hG₁_ne : ¬ (lp₁.A = 0 ∧ lp₁.B = 0 ∧ lp₁.C = 0) := by
    rintro ⟨hA, hB, hC⟩
    apply hG
    have hα : p.α = 0 := by
      have := (mul_eq_zero.1 hA).resolve_left lp₁.hδ_pos.ne'; rwa [hα1] at this
    have hβ : p.β = 0 := by
      dsimp [LienardParams.B] at hB
      have h1 := (div_eq_zero_iff.1 hB).resolve_right lp₁.hδ_pos.ne'
      have h2 := (mul_eq_zero.1 h1).resolve_left (by rw [hlp₁.2]; exact one_ne_zero)
      rwa [hβ1] at h2
    have hd : (2 - p.k) * p.d = 0 := by
      dsimp [LienardParams.C, LienardParams.D] at hC
      have h1 : lp₁.s * lp₁.δ ^ 3 ≠ 0 := mul_ne_zero lp₁.hs_ne (pow_ne_zero 3 lp₁.hδ_pos.ne')
      have : (2 - lp₁.k) * lp₁.d = 0 := by
        have hmul : (lp₁.s * lp₁.δ ^ 3) * ((2 - lp₁.k) * lp₁.d) = 0 := by linarith
        exact (mul_eq_zero.1 hmul).resolve_left h1
      rwa [hk1, hd1] at this
    exact ⟨hα, hβ, hd⟩
  have hG₂_ne : ¬ (lp₂.A = 0 ∧ lp₂.B = 0 ∧ lp₂.C = 0) := by
    rintro ⟨hA, hB, hC⟩
    apply hG
    have hα : p.α = 0 := by
      have := (mul_eq_zero.1 hA).resolve_left lp₂.hδ_pos.ne'; rwa [hα2] at this
    have hβ : p.β = 0 := by
      dsimp [LienardParams.B] at hB
      have h1 := (div_eq_zero_iff.1 hB).resolve_right lp₂.hδ_pos.ne'
      have h2 := (mul_eq_zero.1 h1).resolve_left (by rw [hlp₂.2]; norm_num)
      rwa [hβ2] at h2
    have hd : (2 - p.k) * p.d = 0 := by
      dsimp [LienardParams.C, LienardParams.D] at hC
      have h1 : lp₂.s * lp₂.δ ^ 3 ≠ 0 := mul_ne_zero lp₂.hs_ne (pow_ne_zero 3 lp₂.hδ_pos.ne')
      have : (2 - lp₂.k) * lp₂.d = 0 := by
        have hmul : (lp₂.s * lp₂.δ ^ 3) * ((2 - lp₂.k) * lp₂.d) = 0 := by linarith
        exact (mul_eq_zero.1 hmul).resolve_left h1
      rwa [hk2, hd2] at this
    exact ⟨hα, hβ, hd⟩
  obtain ⟨z₁, hz₁_Ioo, hGz₁⟩ := so₁.exists_G_eq_zero hG₁_ne
  obtain ⟨z₂, hz₂_Ioo, hGz₂⟩ := so₂.exists_G_eq_zero hG₂_ne
  have hz₁_pos : 0 < z₁ := so₁.hm_pos.trans hz₁_Ioo.1
  have hz₂_pos : 0 < z₂ := so₂.hm_pos.trans hz₂_Ioo.1
  let x₁ : ℝ := z₁ ^ lp₁.k / lp₁.σ
  let x₂ : ℝ := -(z₂ ^ lp₂.k / lp₂.σ)
  have hx₁_pos : 0 < x₁ := div_pos (Real.rpow_pos_of_pos hz₁_pos _) lp₁.hσ_pos
  have hx₂_neg : x₂ < 0 := neg_lt_zero.2 (div_pos (Real.rpow_pos_of_pos hz₂_pos _) lp₂.hσ_pos)
  let γ_d : ℝ := (2 - p.k) * p.d
  have hroot₁ : p.β * x₁ ^ 2 + p.α * x₁ + γ_d = 0 := by
    have hq₁ : z₁ ^ lp₁.k = lp₁.σ * x₁ := by dsimp [x₁]; field_simp [lp₁.hσ_pos.ne']
    have hG_eq : lp₁.G z₁ = lp₁.δ * (p.α + p.β * x₁ + γ_d / x₁) := by
      dsimp [LienardParams.G, LienardParams.A, LienardParams.B, LienardParams.C, LienardParams.D, LienardParams.σ, γ_d]
      rw [hq₁, show lp₁.σ = lp₁.δ ^ 2 from rfl, hα1, hβ1, hk1, hd1, hlp₁.2]
      field_simp [lp₁.hδ_pos.ne', hx₁_pos.ne']
    rw [hGz₁] at hG_eq
    have h0 := (mul_eq_zero.1 hG_eq.symm).resolve_left lp₁.hδ_pos.ne'
    have h1 := congrArg (· * x₁) h0
    field_simp [hx₁_pos.ne'] at h1
    linarith
  have hroot₂ : p.β * x₂ ^ 2 + p.α * x₂ + γ_d = 0 := by
    have hq₂ : z₂ ^ lp₂.k = -lp₂.σ * x₂ := by dsimp [x₂]; field_simp [lp₂.hσ_pos.ne']
    have hG_eq : lp₂.G z₂ = lp₂.δ * (p.α + p.β * x₂ + γ_d / x₂) := by
      dsimp [LienardParams.G, LienardParams.A, LienardParams.B, LienardParams.C, LienardParams.D, LienardParams.σ, γ_d]
      rw [hq₂, show lp₂.σ = lp₂.δ ^ 2 from rfl, hα2, hβ2, hk2, hd2, hlp₂.2]
      field_simp [lp₂.hδ_pos.ne', hx₂_neg.ne]
    rw [hGz₂] at hG_eq
    have h0 := (mul_eq_zero.1 hG_eq.symm).resolve_left lp₂.hδ_pos.ne'
    have h1 := congrArg (· * x₂) h0
    field_simp [hx₂_neg.ne] at h1
    linarith
  have hdiff : (x₁ - x₂) * (p.β * (x₁ + x₂) + p.α) = 0 := by linarith [hroot₁, hroot₂]
  have hα_eq : p.α = -p.β * (x₁ + x₂) := by
    have := (mul_eq_zero.1 hdiff).resolve_left (sub_pos.2 (hx₂_neg.trans hx₁_pos)).ne'
    linarith
  have hγ_eq : γ_d = p.β * (x₁ * x₂) := by rw [hα_eq] at hroot₁; linarith
  have hβ_ne : p.β ≠ 0 := fun hβ0 => by
    apply hG
    refine ⟨?_, hβ0, ?_⟩ <;> simp [hα_eq, hγ_eq, γ_d, hβ0]
  refine ⟨hβ_ne, ?_⟩
  rw [show p.β * γ_d = p.β ^ 2 * (x₁ * x₂) by rw [hγ_eq]; ring]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hβ_ne) (mul_neg_of_pos_of_neg hx₁_pos hx₂_neg)

private lemma distant_well_z34_sub_zhalf {k : ℝ} (hk1 : 7 / 4 ≤ k) (hk2 : k ≤ 9 / 4) :
    1 / 9 ≤ (3 / 4 : ℝ) ^ (1 / k) - (1 / 2 : ℝ) ^ (1 / k) ∧
    1 / 12 ≤ 1 - (3 / 4 : ℝ) ^ (1 / k) := by
  have hk : 0 < k := by linarith only [hk1]
  have hk_inv : 4 / 9 ≤ 1 / k := by rw [le_div_iff₀ hk]; linarith only [hk2]
  have h1 : 1 / 9 ≤ (3 / 4 : ℝ) ^ (1 / k) - (1 / 2 : ℝ) ^ (1 / k) := by
    have hftc : (3 / 4 : ℝ) ^ (1 / k) - (1 / 2 : ℝ) ^ (1 / k) =
        ∫ u in (1 / 2 : ℝ)..(3 / 4), (1 / k) * u ^ (1 / k - 1) := by
      have hd : ∀ u ∈ Set.uIcc (1 / 2 : ℝ) (3 / 4),
          HasDerivAt (fun x : ℝ => x ^ (1 / k)) ((1 / k) * u ^ (1 / k - 1)) u := fun u hu => by
        rw [Set.uIcc_of_le (by norm_num)] at hu
        exact Real.hasDerivAt_rpow_const (Or.inl (by linarith only [hu.1]))
      have hcont : ContinuousOn (fun u : ℝ => (1 / k) * u ^ (1 / k - 1)) (Set.Icc (1 / 2) (3 / 4)) :=
        continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (by linarith only [hu.1]))
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc (by norm_num))).symm
    rw [hftc]
    have hmono : ∀ u ∈ Set.Icc (1 / 2 : ℝ) (3 / 4), 1 / 9 * 4 ≤ (1 / k) * u ^ (1 / k - 1) := by
      intro u hu
      have hexp : 1 / k - 1 ≤ 0 := by
        have : 1 / k ≤ 1 := div_le_one_of_le₀ (by linarith only [hk1]) hk.le
        linarith only [this]
      have hu1 : 1 ≤ u ^ (1 / k - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        (by linarith only [hu.1]) (by linarith only [hu.2]) hexp
      calc 1 / 9 * 4 = (4 / 9) * 1 := by norm_num
        _ ≤ (1 / k) * u ^ (1 / k - 1) := mul_le_mul hk_inv hu1 zero_le_one (by positivity)
    have hcont : ContinuousOn (fun u : ℝ => (1 / k) * u ^ (1 / k - 1)) (Set.Icc (1 / 2) (3 / 4)) :=
      continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (by linarith only [hu.1]))
    calc (1 / 9 : ℝ) = ∫ _ in (1 / 2 : ℝ)..(3 / 4), (1 / 9 * 4 : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
      _ ≤ ∫ u in (1 / 2 : ℝ)..(3 / 4), (1 / k) * u ^ (1 / k - 1) :=
        intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
          (hcont.intervalIntegrable_of_Icc (by norm_num)) hmono
  have h2 : 1 / 12 ≤ 1 - (3 / 4 : ℝ) ^ (1 / k) := by
    have h13 : (1 / 3 : ℝ) ≤ 1 / k := by linarith only [hk_inv]
    have hz1 : (3 / 4 : ℝ) ^ (1 / k) ≤ (3 / 4 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h13
    have hz2 : (3 / 4 : ℝ) ^ (1 / 3 : ℝ) ≤ 11 / 12 := by
      have hpow : ((3 / 4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ (11 / 12 : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      by_contra hgt
      push Not at hgt
      have h3 : (11 / 12 : ℝ) ^ 3 < ((3 / 4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith only [hpow, h3]
    linarith only [hz1, hz2]
  exact ⟨h1, h2⟩

private lemma distant_well_hv_sum_ge {p : NormalParams} {hk : 0 < p.k}
    (wr : WellRootData (wellLienard 0 (-1) (Or.inr rfl) p hk))
    {Γ : Set (ℝ × ℝ)} (so : SingleOval (wellLienard 0 (-1) (Or.inr rfl) p hk) wr Γ)
    {b_cap j_B z_half z_34 : ℝ}
    (hb_cap : 0 < b_cap) (hjB_eq : j_B = if 0 < (wellLienard 0 (-1) (Or.inr rfl) p hk).B then 1 else -1)
    (hm_lt_half : so.m < z_half) (hzh_le_34 : z_half ≤ z_34) (h1_lt_e : 1 < so.e) (h1_lt_n : 1 < so.n)
    (h34_sub_half : 1 / 9 ≤ z_34 - z_half)
    (hjG_ge_half : ∀ z ∈ Set.Icc z_half 1, b_cap / 3 ≤ j_B * (wellLienard 0 (-1) (Or.inr rfl) p hk).G z) :
    ∀ z ∈ Set.Icc z_34 1, b_cap / 27 ≤ so.v_pos z + so.v_neg z := by
  let lp := wellLienard 0 (-1) (Or.inr rfl) p hk
  have hb_cap_pos : 0 < b_cap / 3 := by positivity
  intro z hz
  have hzh_le_z : z_half ≤ z := hzh_le_34.trans hz.1
  have hsub_mn : ∀ u ∈ Set.Icc z_half z, u ∈ Set.Ioo so.m so.n := fun u hu =>
    ⟨hm_lt_half.trans_le hu.1, (hu.2.trans hz.2).trans_lt h1_lt_n⟩
  have hsub_e : ∀ u ∈ Set.Icc z_half z, 0 ≤ lp.F u := fun u hu => by
    have hu_pos : 0 < u := so.hm_pos.trans (hsub_mn u hu).1
    have hu_lt_e : u < so.e := (hu.2.trans hz.2).trans_lt h1_lt_e
    have huk_gt : wr.L < u ^ lp.k := so.hmk_gt_L.trans (Real.rpow_lt_rpow so.hm_pos.le (hsub_mn u hu).1 hk)
    have huk_lt : u ^ lp.k < wr.p_ν := by
      have hk_eq : lp.k = p.k := rfl
      have hpow := Real.rpow_lt_rpow hu_pos.le hu_lt_e hk
      rw [so.he_eq, ← Real.rpow_mul (wr.hL_nonneg.trans_lt wr.hp_gt).le] at hpow
      rwa [hk_eq, one_div_mul_cancel hk.ne', Real.rpow_one] at hpow
    exact (mul_pos hu_pos (wr.hU_pos_mid _ ⟨huk_gt, huk_lt⟩)).le
  by_cases hB_sgn : 0 < lp.B
  · have hjB1 : j_B = 1 := hjB_eq.trans (if_pos hB_sgn)
    have hG_ge : ∀ u ∈ Set.Icc z_half z, b_cap / 3 ≤ lp.G u := fun u hu => by
      simpa [hjB1, one_mul] using hjG_ge_half u ⟨hu.1, hu.2.trans hz.2⟩
    have h_ftc : (z - z_half) * (b_cap / 3) ≤ so.v_pos z - so.v_pos z_half := by
      have hcont_d : ContinuousOn (fun u => lp.F u / so.v_pos u + lp.G u) (Set.Icc z_half z) := by
        have h1 : ContinuousOn lp.F (Set.Icc z_half z) :=
          so.F_G_continuousOn.1.mono fun u hu => ⟨(hsub_mn u hu).1.le, (hsub_mn u hu).2.le⟩
        have h2 : ContinuousOn so.v_pos (Set.Icc z_half z) :=
          so.hv_pos_cont.mono fun u hu => ⟨(hsub_mn u hu).1.le, (hsub_mn u hu).2.le⟩
        have h3 : ContinuousOn lp.G (Set.Icc z_half z) :=
          so.F_G_continuousOn.2.mono fun u hu => ⟨(hsub_mn u hu).1.le, (hsub_mn u hu).2.le⟩
        exact (h1.div h2 fun u hu => (so.hv_Ioo_pos u (hsub_mn u hu)).1.ne').add h3
      have hv_c : ContinuousOn so.v_pos (Set.Icc z_half z) :=
        so.hv_pos_cont.mono fun u hu => ⟨(hsub_mn u hu).1.le, (hsub_mn u hu).2.le⟩
      have h_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hzh_le_z hv_c
        (fun u hu => (so.hv_deriv u (hsub_mn u ⟨hu.1.le, hu.2.le⟩)).1)
        (hcont_d.intervalIntegrable_of_Icc hzh_le_z)
      rw [← h_eq]
      have hmono : ∀ u ∈ Set.Icc z_half z, b_cap / 3 ≤ lp.F u / so.v_pos u + lp.G u := fun u hu => by
        have hF := hsub_e u hu
        have hv := (so.hv_Ioo_pos u (hsub_mn u hu)).1
        have hdiv : 0 ≤ lp.F u / so.v_pos u := div_nonneg hF hv.le
        linarith only [hG_ge u hu, hdiv]
      calc (z - z_half) * (b_cap / 3)
          = ∫ _ in z_half..z, (b_cap / 3) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ ∫ u in z_half..z, (lp.F u / so.v_pos u + lp.G u) :=
            intervalIntegral.integral_mono_on hzh_le_z intervalIntegrable_const
              (hcont_d.intervalIntegrable_of_Icc hzh_le_z) hmono
    have hv_zh_nn : 0 ≤ so.v_pos z_half := (so.hv_Ioo_pos z_half (hsub_mn z_half ⟨le_rfl, hzh_le_z⟩)).1.le
    have hv_n_nn : 0 ≤ so.v_neg z := (so.hv_Ioo_pos z (hsub_mn z ⟨hzh_le_z, le_rfl⟩)).2.le
    have h1 : b_cap / 27 ≤ (z - z_half) * (b_cap / 3) := by
      have hsub1 : (1 / 9 : ℝ) ≤ z - z_half := by linarith only [hz.1, h34_sub_half]
      calc b_cap / 27 = (1 / 9) * (b_cap / 3) := by ring
        _ ≤ (z - z_half) * (b_cap / 3) := mul_le_mul_of_nonneg_right hsub1 hb_cap_pos.le
    linarith only [h_ftc, hv_zh_nn, hv_n_nn, h1]
  · have hjB1 : j_B = -1 := hjB_eq.trans (if_neg hB_sgn)
    have hG_le : ∀ u ∈ Set.Icc z_half z, b_cap / 3 ≤ -lp.G u := fun u hu => by
      simpa [hjB1, neg_one_mul] using hjG_ge_half u ⟨hu.1, hu.2.trans hz.2⟩
    have h_ftc : (z - z_half) * (b_cap / 3) ≤ so.v_neg z - so.v_neg z_half := by
      have hcont_d : ContinuousOn (fun u => lp.F u / so.v_neg u - lp.G u) (Set.Icc z_half z) := by
        have h1 : ContinuousOn lp.F (Set.Icc z_half z) :=
          so.F_G_continuousOn.1.mono fun u hu => ⟨(hsub_mn u hu).1.le, (hsub_mn u hu).2.le⟩
        have h2 : ContinuousOn so.v_neg (Set.Icc z_half z) :=
          so.hv_neg_cont.mono fun u hu => ⟨(hsub_mn u hu).1.le, (hsub_mn u hu).2.le⟩
        have h3 : ContinuousOn lp.G (Set.Icc z_half z) :=
          so.F_G_continuousOn.2.mono fun u hu => ⟨(hsub_mn u hu).1.le, (hsub_mn u hu).2.le⟩
        exact (h1.div h2 fun u hu => (so.hv_Ioo_pos u (hsub_mn u hu)).2.ne').sub h3
      have hv_c : ContinuousOn so.v_neg (Set.Icc z_half z) :=
        so.hv_neg_cont.mono fun u hu => ⟨(hsub_mn u hu).1.le, (hsub_mn u hu).2.le⟩
      have h_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hzh_le_z hv_c
        (fun u hu => (so.hv_deriv u (hsub_mn u ⟨hu.1.le, hu.2.le⟩)).2)
        (hcont_d.intervalIntegrable_of_Icc hzh_le_z)
      rw [← h_eq]
      have hmono : ∀ u ∈ Set.Icc z_half z, b_cap / 3 ≤ lp.F u / so.v_neg u - lp.G u := fun u hu => by
        have hF := hsub_e u hu
        have hv := (so.hv_Ioo_pos u (hsub_mn u hu)).2
        have hdiv : 0 ≤ lp.F u / so.v_neg u := div_nonneg hF hv.le
        linarith only [hG_le u hu, hdiv]
      calc (z - z_half) * (b_cap / 3)
          = ∫ _ in z_half..z, (b_cap / 3) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ ∫ u in z_half..z, (lp.F u / so.v_neg u - lp.G u) :=
            intervalIntegral.integral_mono_on hzh_le_z intervalIntegrable_const
              (hcont_d.intervalIntegrable_of_Icc hzh_le_z) hmono
    have hv_zh_nn : 0 ≤ so.v_neg z_half := (so.hv_Ioo_pos z_half (hsub_mn z_half ⟨le_rfl, hzh_le_z⟩)).2.le
    have hv_p_nn : 0 ≤ so.v_pos z := (so.hv_Ioo_pos z (hsub_mn z ⟨hzh_le_z, le_rfl⟩)).1.le
    have h1 : b_cap / 27 ≤ (z - z_half) * (b_cap / 3) := by
      have hsub1 : (1 / 9 : ℝ) ≤ z - z_half := by linarith only [hz.1, h34_sub_half]
      calc b_cap / 27 = (1 / 9) * (b_cap / 3) := by ring
        _ ≤ (z - z_half) * (b_cap / 3) := mul_le_mul_of_nonneg_right hsub1 hb_cap_pos.le
    linarith only [h_ftc, hv_zh_nn, hv_p_nn, h1]

private lemma distant_well_cut_int_bound {p : NormalParams} {hk : 0 < p.k}
    (wr : WellRootData (wellLienard 0 (-1) (Or.inr rfl) p hk))
    {Γ : Set (ℝ × ℝ)} (so : SingleOval (wellLienard 0 (-1) (Or.inr rfl) p hk) wr Γ)
    {r j_B e_δ z_cut : ℝ}
    (hcp : p.c < 0) (hσ_eq : (wellLienard 0 (-1) (Or.inr rfl) p hk).σ = -p.c)
    (hσ_lt : (wellLienard 0 (-1) (Or.inr rfl) p hk).σ < r) (hr : 0 < r) (hr1 : r ≤ 1 / 64)
    (hR_bound : |(wellLienard 0 (-1) (Or.inr rfl) p hk).R - 1| ≤ 1 / 8)
    (hbs_bounds : |(wellLienard 0 (-1) (Or.inr rfl) p hk).b_s - 2| < r)
    (hα_bd : |(wellLienard 0 (-1) (Or.inr rfl) p hk).α| ≤ 1 / 16)
    (hjB_abs : |j_B| = 1) (hB_pos : 0 < |(wellLienard 0 (-1) (Or.inr rfl) p hk).B|)
    (heδ_eq : e_δ = (wellLienard 0 (-1) (Or.inr rfl) p hk).δ *
      (|(wellLienard 0 (-1) (Or.inr rfl) p hk).α| + 2 * |2 - (wellLienard 0 (-1) (Or.inr rfl) p hk).k|))
    (heδ_pos : 0 ≤ e_δ) (heδ_1100 : e_δ ≤ 1 / 100)
    (hz_cut_eq : z_cut = (e_δ / |(wellLienard 0 (-1) (Or.inr rfl) p hk).B|) ^ (1 / (wellLienard 0 (-1) (Or.inr rfl) p hk).k))
    (hq_cut_le : e_δ / |(wellLienard 0 (-1) (Or.inr rfl) p hk).B| ≤ 1 / 6)
    (hm_le_zcut : so.m ≤ z_cut)
    (hzcut_le_half : z_cut ≤ (1 / 2 : ℝ) ^ (1 / (wellLienard 0 (-1) (Or.inr rfl) p hk).k))
    (hhalf_lt_1 : (1 / 2 : ℝ) ^ (1 / (wellLienard 0 (-1) (Or.inr rfl) p hk).k) < 1)
    (hzcut_lt_n : z_cut < so.n) :
    |∫ z in so.m..z_cut, (j_B * (wellLienard 0 (-1) (Or.inr rfl) p hk).G z) * (so.v_pos z + so.v_neg z)| ≤ 40 * e_δ := by
  let lp := wellLienard 0 (-1) (Or.inr rfl) p hk
  let q_cut := e_δ / |lp.B|
  have hzcut_le_1 : z_cut ≤ 1 := hzcut_le_half.trans hhalf_lt_1.le
  have hz_bound : ∀ z ∈ Set.Icc so.m z_cut, |j_B * lp.G z| ≤ 2 * e_δ ∧ |lp.F z| ≤ 10 := by
    intro z hz
    have hz_pos : 0 < z := so.hm_pos.trans_le hz.1
    have hz_le1 : z ≤ 1 := hz.2.trans hzcut_le_1
    have hzk_le : z ^ lp.k ≤ q_cut := by
      have hk' : 0 < lp.k := hk
      have hpow := Real.rpow_le_rpow hz_pos.le hz.2 hk'.le
      have hqc_pos : 0 ≤ q_cut := div_nonneg heδ_pos hB_pos.le
      have hk_eq : (1 / lp.k) * lp.k = 1 := one_div_mul_cancel hk'.ne'
      rw [hz_cut_eq, ← Real.rpow_mul hqc_pos, hk_eq, Real.rpow_one] at hpow
      exact hpow
    have hzk_pos : 0 < z ^ lp.k := Real.rpow_pos_of_pos hz_pos _
    have hsac := lp.smallAC_bounds (fun hd => (wr.hL_lo hd).le)
      (so.hmk_gt_L.le.trans (Real.rpow_le_rpow so.hm_pos.le hz.1 hk.le)) hzk_pos
    have hGz : |j_B * lp.G z| ≤ 2 * e_δ := by
      rw [abs_mul, hjB_abs, one_mul]
      have h_abs_le_sum : |lp.G z| ≤ |lp.A| + |lp.B| * z ^ lp.k + |lp.C| / z ^ lp.k := by
        dsimp only [LienardParams.G]
        have a1 := abs_add_le (lp.A + lp.B * z ^ lp.k) (lp.C / z ^ lp.k)
        have a2 := abs_add_le lp.A (lp.B * z ^ lp.k)
        rw [abs_div, abs_of_pos hzk_pos] at a1
        rw [abs_mul, abs_of_pos hzk_pos] at a2
        linarith only [a1, a2]
      have hBq : |lp.B| * z ^ lp.k ≤ e_δ := by
        have hmul := mul_le_mul_of_nonneg_left hzk_le hB_pos.le
        have hBq_eq : |lp.B| * q_cut = e_δ := mul_div_cancel₀ e_δ hB_pos.ne'
        rwa [hBq_eq] at hmul
      linarith only [h_abs_le_sum, hBq, hsac.2.2.1, heδ_eq]
    have hFz : |lp.F z| ≤ 10 := by
      have hU_abs : |lp.U (z ^ lp.k)| ≤ 10 := by
        have h1 : |lp.σ * lp.R| ≤ 2 := by
          have hR_le : |lp.R| ≤ 2 := by
            linarith only [abs_sub_abs_le_abs_sub lp.R 1, hR_bound, show |(1 : ℝ)| = 1 by norm_num]
          rw [abs_mul, abs_of_pos lp.hσ_pos]
          calc lp.σ * |lp.R| ≤ r * 2 := mul_le_mul hσ_lt.le hR_le (abs_nonneg _) hr.le
            _ ≤ 1 * 2 := by linarith only [hr1]
            _ = 2 := by norm_num
        have h2 : |lp.b_s * z ^ lp.k| ≤ 3 := by
          have hq1 : z ^ lp.k ≤ 1 := hzk_le.trans (hq_cut_le.trans (by norm_num))
          have hb3 : |lp.b_s| ≤ 3 := by
            linarith only [abs_sub_abs_le_abs_sub lp.b_s 2, hbs_bounds, hr1, show |(2 : ℝ)| = 2 by norm_num]
          rw [abs_mul, abs_of_pos hzk_pos]
          exact (mul_le_mul hb3 hq1 hzk_pos.le (by norm_num)).trans (by norm_num)
        have h3 : |lp.c_s * (z ^ lp.k) ^ 2| ≤ 1 := by
          have hc_s1 : lp.c_s = -1 := by
            dsimp only [LienardParams.c_s]; rw [hσ_eq]; have hpc : lp.c = p.c := rfl
            rw [hpc, div_neg, div_self hcp.ne]
          have hq1 : z ^ lp.k ≤ 1 := hzk_le.trans (hq_cut_le.trans (by norm_num))
          rw [hc_s1, abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg (sq_nonneg _), sq]
          exact (mul_le_mul hq1 hq1 hzk_pos.le zero_le_one).trans (by norm_num)
        have h4 : |lp.A * lp.D / z ^ lp.k + lp.D ^ 2 / (z ^ lp.k) ^ 2| ≤ 1 := by
          have h5 : |lp.A * lp.D| / z ^ lp.k + lp.D ^ 2 / (z ^ lp.k) ^ 2 ≤ 5 * r := by
            have hα1 : 2 * |lp.α| + 4 ≤ 5 := by linarith only [hα_bd]
            calc |lp.A * lp.D| / z ^ lp.k + lp.D ^ 2 / (z ^ lp.k) ^ 2
                ≤ lp.σ * (2 * |lp.α| + 4) := hsac.2.2.2
              _ ≤ lp.σ * 5 := mul_le_mul_of_nonneg_left hα1 lp.hσ_pos.le
              _ ≤ r * 5 := mul_le_mul_of_nonneg_right hσ_lt.le (by norm_num)
              _ = 5 * r := by ring
          have ha := abs_add_le (lp.A * lp.D / z ^ lp.k) (lp.D ^ 2 / (z ^ lp.k) ^ 2)
          rw [abs_div, abs_div, abs_of_pos hzk_pos, abs_of_nonneg (sq_nonneg lp.D), abs_of_pos (sq_pos_of_pos hzk_pos)] at ha
          linarith only [ha, h5, hr1]
        dsimp only [LienardParams.U]
        have a1 := abs_sub (lp.σ * lp.R + lp.b_s * z ^ lp.k + lp.c_s * (z ^ lp.k) ^ 2)
          (lp.A * lp.D / z ^ lp.k + lp.D ^ 2 / (z ^ lp.k) ^ 2)
        have a2 := abs_add_le (lp.σ * lp.R + lp.b_s * z ^ lp.k) (lp.c_s * (z ^ lp.k) ^ 2)
        have a3 := abs_add_le (lp.σ * lp.R) (lp.b_s * z ^ lp.k)
        rw [show lp.σ * lp.R + lp.b_s * z ^ lp.k + lp.c_s * (z ^ lp.k) ^ 2 -
          lp.A * lp.D / z ^ lp.k - lp.D ^ 2 / (z ^ lp.k) ^ 2 =
          (lp.σ * lp.R + lp.b_s * z ^ lp.k + lp.c_s * (z ^ lp.k) ^ 2) -
          (lp.A * lp.D / z ^ lp.k + lp.D ^ 2 / (z ^ lp.k) ^ 2) by ring]
        linarith only [a1, a2, a3, h1, h2, h3, h4]
      dsimp only [LienardParams.F]
      rw [abs_mul, abs_of_pos hz_pos]
      exact (mul_le_mul hz_le1 hU_abs (abs_nonneg _) zero_le_one).trans (by norm_num)
    exact ⟨hGz, hFz⟩
  have hv_le10 : ∀ z ∈ Set.Icc so.m z_cut, so.v_pos z ≤ 10 ∧ so.v_neg z ≤ 10 := by
    have hcut_Icc : Set.Icc so.m z_cut ⊆ Set.Icc so.m so.n := Set.Icc_subset_Icc_right hzcut_lt_n.le
    obtain ⟨z_p, hz_p_mem, hz_p_max⟩ := (isCompact_Icc (a := so.m) (b := z_cut)).exists_isMaxOn
      ⟨so.m, left_mem_Icc.2 hm_le_zcut⟩ (so.hv_pos_cont.mono hcut_Icc)
    obtain ⟨z_n, hz_n_mem, hz_n_max⟩ := (isCompact_Icc (a := so.m) (b := z_cut)).exists_isMaxOn
      ⟨so.m, left_mem_Icc.2 hm_le_zcut⟩ (so.hv_neg_cont.mono hcut_Icc)
    have hSp : so.v_pos z_p ≤ 10 := by
      have he := so.energy_integral_pos le_rfl hz_p_mem.1 (hz_p_mem.2.trans hzcut_lt_n.le)
      rw [so.hv_zero.1] at he
      have hlen : z_p - so.m ≤ 1 := by linarith only [hz_p_mem.2, hzcut_le_1, so.hm_pos]
      have hv_nn : 0 ≤ so.v_pos z_p := by
        rcases eq_or_lt_of_le hz_p_mem.1 with rfl | h1
        · rw [so.hv_zero.1]
        · exact (so.hv_Ioo_pos z_p ⟨h1, hz_p_mem.2.trans_lt hzcut_lt_n⟩).1.le
      have h_int_le : ∫ z in so.m..z_p, (lp.F z + lp.G z * so.v_pos z) ≤ 10 + 2 * e_δ * so.v_pos z_p := by
        have hhi : ContinuousOn (fun z => lp.F z + lp.G z * so.v_pos z) (Set.Icc so.m z_p) :=
          (so.F_G_continuousOn.1.add (so.F_G_continuousOn.2.mul so.hv_pos_cont)).mono
            (Set.Icc_subset_Icc_right (hz_p_mem.2.trans hzcut_lt_n.le))
        have hbound : ∀ z ∈ Set.Icc so.m z_p, lp.F z + lp.G z * so.v_pos z ≤ 10 + 2 * e_δ * so.v_pos z_p := fun z hz => by
          have hzb := hz_bound z ⟨hz.1, hz.2.trans hz_p_mem.2⟩
          have hG_abs : |lp.G z| ≤ 2 * e_δ := by simpa [abs_mul, hjB_abs] using hzb.1
          have hv_nonneg : 0 ≤ so.v_pos z := by
            rcases eq_or_lt_of_le hz.1 with rfl | h1
            · rw [so.hv_zero.1]
            · exact (so.hv_Ioo_pos z ⟨h1, hz.2.trans_lt (hz_p_mem.2.trans_lt hzcut_lt_n)⟩).1.le
          have hvp_le : so.v_pos z ≤ so.v_pos z_p := hz_p_max ⟨hz.1, hz.2.trans hz_p_mem.2⟩
          have hGzvp : lp.G z * so.v_pos z ≤ 2 * e_δ * so.v_pos z_p := by
            calc lp.G z * so.v_pos z ≤ |lp.G z * so.v_pos z| := le_abs_self _
              _ = |lp.G z| * so.v_pos z := by rw [abs_mul, abs_of_nonneg hv_nonneg]
              _ ≤ (2 * e_δ) * so.v_pos z_p := mul_le_mul hG_abs hvp_le hv_nonneg (by positivity)
          linarith only [(abs_le.1 hzb.2).2, hGzvp]
        calc ∫ z in so.m..z_p, (lp.F z + lp.G z * so.v_pos z)
            ≤ ∫ _ in so.m..z_p, (10 + 2 * e_δ * so.v_pos z_p) :=
              intervalIntegral.integral_mono_on hz_p_mem.1 (hhi.intervalIntegrable_of_Icc hz_p_mem.1)
                intervalIntegrable_const hbound
          _ = (z_p - so.m) * (10 + 2 * e_δ * so.v_pos z_p) := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ 1 * (10 + 2 * e_δ * so.v_pos z_p) :=
              mul_le_mul_of_nonneg_right hlen (by positivity)
          _ = 10 + 2 * e_δ * so.v_pos z_p := one_mul _
      have hS2 : so.v_pos z_p ^ 2 ≤ 20 + 4 * e_δ * so.v_pos z_p := by linarith only [he, h_int_le]
      by_contra hgt; push Not at hgt
      have h1 : 10 * so.v_pos z_p < so.v_pos z_p ^ 2 := by
        rw [sq]; exact mul_lt_mul_of_pos_right hgt (by linarith only [hgt])
      have h2 : 4 * e_δ * so.v_pos z_p ≤ (4 / 100) * so.v_pos z_p :=
        mul_le_mul_of_nonneg_right (by linarith only [heδ_1100]) hv_nn
      linarith only [h1, hS2, h2, hgt]
    have hSn : so.v_neg z_n ≤ 10 := by
      have he := so.energy_integral_neg le_rfl hz_n_mem.1 (hz_n_mem.2.trans hzcut_lt_n.le)
      rw [so.hv_zero.2.2.1] at he
      have hlen : z_n - so.m ≤ 1 := by linarith only [hz_n_mem.2, hzcut_le_1, so.hm_pos]
      have hv_nn : 0 ≤ so.v_neg z_n := by
        rcases eq_or_lt_of_le hz_n_mem.1 with rfl | h1
        · rw [so.hv_zero.2.2.1]
        · exact (so.hv_Ioo_pos z_n ⟨h1, hz_n_mem.2.trans_lt hzcut_lt_n⟩).2.le
      have h_int_le : ∫ z in so.m..z_n, (lp.F z - lp.G z * so.v_neg z) ≤ 10 + 2 * e_δ * so.v_neg z_n := by
        have hhi : ContinuousOn (fun z => lp.F z - lp.G z * so.v_neg z) (Set.Icc so.m z_n) :=
          (so.F_G_continuousOn.1.sub (so.F_G_continuousOn.2.mul so.hv_neg_cont)).mono
            (Set.Icc_subset_Icc_right (hz_n_mem.2.trans hzcut_lt_n.le))
        have hbound : ∀ z ∈ Set.Icc so.m z_n, lp.F z - lp.G z * so.v_neg z ≤ 10 + 2 * e_δ * so.v_neg z_n := fun z hz => by
          have hzb := hz_bound z ⟨hz.1, hz.2.trans hz_n_mem.2⟩
          have hG_abs : |lp.G z| ≤ 2 * e_δ := by simpa [abs_mul, hjB_abs] using hzb.1
          have hv_nonneg : 0 ≤ so.v_neg z := by
            rcases eq_or_lt_of_le hz.1 with rfl | h1
            · rw [so.hv_zero.2.2.1]
            · exact (so.hv_Ioo_pos z ⟨h1, hz.2.trans_lt (hz_n_mem.2.trans_lt hzcut_lt_n)⟩).2.le
          have hvn_le : so.v_neg z ≤ so.v_neg z_n := hz_n_max ⟨hz.1, hz.2.trans hz_n_mem.2⟩
          have hGzvn : -(lp.G z * so.v_neg z) ≤ 2 * e_δ * so.v_neg z_n := by
            calc -(lp.G z * so.v_neg z) ≤ |lp.G z * so.v_neg z| := neg_le_abs _
              _ = |lp.G z| * so.v_neg z := by rw [abs_mul, abs_of_nonneg hv_nonneg]
              _ ≤ (2 * e_δ) * so.v_neg z_n := mul_le_mul hG_abs hvn_le hv_nonneg (by positivity)
          linarith only [(abs_le.1 hzb.2).2, hGzvn]
        calc ∫ z in so.m..z_n, (lp.F z - lp.G z * so.v_neg z)
            ≤ ∫ _ in so.m..z_n, (10 + 2 * e_δ * so.v_neg z_n) :=
              intervalIntegral.integral_mono_on hz_n_mem.1 (hhi.intervalIntegrable_of_Icc hz_n_mem.1)
                intervalIntegrable_const hbound
          _ = (z_n - so.m) * (10 + 2 * e_δ * so.v_neg z_n) := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ 1 * (10 + 2 * e_δ * so.v_neg z_n) := mul_le_mul_of_nonneg_right hlen (by positivity)
          _ = 10 + 2 * e_δ * so.v_neg z_n := one_mul _
      have hS2 : so.v_neg z_n ^ 2 ≤ 20 + 4 * e_δ * so.v_neg z_n := by linarith only [he, h_int_le]
      by_contra hgt; push Not at hgt
      have h1 : 10 * so.v_neg z_n < so.v_neg z_n ^ 2 := by
        rw [sq]; exact mul_lt_mul_of_pos_right hgt (by linarith only [hgt])
      have h2 : 4 * e_δ * so.v_neg z_n ≤ (4 / 100) * so.v_neg z_n :=
        mul_le_mul_of_nonneg_right (by linarith only [heδ_1100]) hv_nn
      linarith only [h1, hS2, h2, hgt]
    exact fun z hz => ⟨(hz_p_max hz).trans hSp, (hz_n_max hz).trans hSn⟩
  have hcont_c : ContinuousOn (fun z => |(j_B * lp.G z) * (so.v_pos z + so.v_neg z)|) (Set.Icc so.m z_cut) :=
    ((continuousOn_const.mul (so.F_G_continuousOn.2.mono (Set.Icc_subset_Icc_right hzcut_lt_n.le))).mul
      ((so.hv_pos_cont.add so.hv_neg_cont).mono (Set.Icc_subset_Icc_right hzcut_lt_n.le))).abs
  calc |∫ z in so.m..z_cut, (j_B * lp.G z) * (so.v_pos z + so.v_neg z)|
      ≤ ∫ z in so.m..z_cut, |(j_B * lp.G z) * (so.v_pos z + so.v_neg z)| :=
        intervalIntegral.abs_integral_le_integral_abs hm_le_zcut
    _ ≤ ∫ _ in so.m..z_cut, (40 * e_δ) := by
        refine intervalIntegral.integral_mono_on hm_le_zcut (hcont_c.intervalIntegrable_of_Icc hm_le_zcut)
          intervalIntegrable_const fun z hz => ?_
        have hzb := hz_bound z hz
        have hvb := hv_le10 z hz
        have hv_nn : 0 ≤ so.v_pos z + so.v_neg z := by
          rcases eq_or_lt_of_le hz.1 with rfl | h1
          · rw [so.hv_zero.1, so.hv_zero.2.2.1]; norm_num
          · have hv := so.hv_Ioo_pos z ⟨h1, hz.2.trans_lt hzcut_lt_n⟩; linarith only [hv.1, hv.2]
        rw [abs_mul, abs_of_nonneg hv_nn]
        exact (mul_le_mul hzb.1 (by linarith only [hvb.1, hvb.2] : so.v_pos z + so.v_neg z ≤ 20)
          hv_nn (by positivity)).trans_eq (by ring)
    _ = (z_cut - so.m) * (40 * e_δ) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ 1 * (40 * e_δ) := mul_le_mul_of_nonneg_right (by linarith only [hzcut_le_1, so.hm_pos]) (by positivity)
    _ = 40 * e_δ := one_mul _

/-- `B → 0` on the distant well (`s = -1`, `c₀ = 0`, `b₀ = -2`, `p.c < 0`). -/
theorem distant_well_B_bound {b₁ : ℝ} (hb₁ : 0 < b₁) :
    ∃ r > (0 : ℝ), ∀ p : NormalParams, dist p ⟨2, 1, -2, 0, 0, 0, 0⟩ < r →
      p.c < 0 → ∀ hk : 0 < p.k,
        let lp := wellLienard 0 (-1) (Or.inr rfl) p hk
        ∀ wr : WellRootData lp, ∀ Γ, IsPeriodicOrbit (normalField p) Γ →
          (∀ q ∈ Γ, q.1 < 0) → |lp.B| < b₁ := by
  let b_cap : ℝ := min b₁ 1
  have hb_cap : 0 < b_cap := lt_min hb₁ one_pos
  obtain ⟨r₀, hr₀, hdist0⟩ := available_well_root_structure_dist (ε := 1 / 4) (by norm_num)
  let r_lim := min (min r₀ (1 / 64)) (min (b_cap ^ 2 / 40000) (b_cap / 24))
  -- Need `δ * (|α| + 2 * |2 - k|) ≤ ...`, note `δ = √(-c) < √r`! Use `r := min r_lim (r_lim ^ 2)`.
  let r := min r_lim (r_lim ^ 2 / 16)
  have hr_lim : 0 < r_lim := lt_min (lt_min hr₀ (by norm_num)) (lt_min (by positivity) (by positivity))
  have hr : 0 < r := lt_min hr_lim (by positivity)
  refine ⟨r, hr, fun p hp hcp hk wr Γ hΓ hside => ?_⟩
  let lp := wellLienard 0 (-1) (Or.inr rfl) p hk
  by_contra hge; push Not at hge
  have hB_ge : b_cap ≤ |lp.B| := (min_le_left b₁ 1).trans hge
  have hcomp := NormalParams.norm_components_le (p - ⟨2, 1, -2, 0, 0, 0, 0⟩)
  have hdist : ‖p - ⟨2, 1, -2, 0, 0, 0, 0⟩‖ < r := by simpa [dist_eq_norm] using hp
  have hk_lt : |p.k - 2| < r := (hcomp.1).trans_lt hdist
  have hρ_lt : |p.ρ - 1| < r := (hcomp.2.1).trans_lt hdist
  have hb_lt : |p.b - (-2)| < r := (hcomp.2.2.1).trans_lt hdist
  have hc_lt : |p.c - 0| < r := (hcomp.2.2.2.1).trans_lt hdist
  have hα_lt : |p.α| < r := by simpa using (hcomp.2.2.2.2.2.1).trans_lt hdist
  have hr_lim1 : r_lim ≤ 1 / 64 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_le_r0 : r ≤ r₀ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  -- Get `SingleOval` from `lp.exists_single_oval_of_well`
  have hside_s : ∀ q ∈ Γ, 0 < lp.s * q.1 := fun q hq => by dsimp [lp, wellLienard]; linarith [hside q hq]
  obtain ⟨so⟩ := lp.exists_single_oval_of_well wr hΓ hside_s
  -- `wr.p_ν ∈ (3/2, 5/2)` from `hdist0`? Wait: `wr` is arbitrary, check `lp.U` directly at `3/2` and `5/2`!
  have hδ_eq : lp.δ = Real.sqrt (-p.c) := if_pos ⟨rfl, rfl, hcp⟩
  have hσ_eq : lp.σ = -p.c := wellLienard_sigma_dist ⟨rfl, rfl, hcp⟩
  have hσ_lt : lp.σ < r := by rw [hσ_eq]; simpa [abs_of_neg hcp] using hc_lt
  have hδ_lt : lp.δ < r_lim / 4 := by
    rw [hδ_eq, Real.sqrt_lt' (by positivity)]
    have : r ≤ r_lim ^ 2 / 16 := min_le_right _ _
    have hpow : (r_lim / 4) ^ 2 = r_lim ^ 2 / 16 := by ring
    linarith [hσ_eq ▸ hσ_lt]
  have hL_lt1 : wr.L < 1 := by
    by_cases hd0 : lp.d = 0
    · rw [wr.hL_eq0_iff.1 hd0]; exact one_pos
    · have := wr.hL_hi hd0
      have hd_lt : |p.d| < r := by change |p.d| < r; simpa using (hcomp.2.2.2.2.1).trans_lt hdist
      have hd1 : |lp.d| ≤ 1 := hd_lt.le.trans ((min_le_left _ _).trans (hr_lim1.trans (by norm_num)))
      have hσ1 : lp.σ ≤ 1 / 64 := hσ_lt.le.trans ((min_le_left _ _).trans hr_lim1)
      have hmul : 2 * lp.σ * |lp.d| ≤ 2 * (1 / 64) * 1 := by
        calc 2 * lp.σ * |lp.d| ≤ 2 * lp.σ * 1 :=
              mul_le_mul_of_nonneg_left hd1 (mul_nonneg (by norm_num) lp.hσ_pos.le)
          _ ≤ 2 * (1 / 64) * 1 := by linarith
      linarith
  have hr1 : r ≤ 1 / 64 := (min_le_left _ _).trans hr_lim1
  have herr_q : ∀ q ≥ (1 : ℝ), |lp.σ * lp.R - lp.A * lp.D / q - lp.D ^ 2 / q ^ 2| < 1 / 4 := by
    intro q hq
    have hsac := lp.smallAC_bounds (fun hd => (wr.hL_lo hd).le) (hL_lt1.le.trans hq) (by linarith)
    have ht1 : |lp.σ * lp.R| ≤ 2 * r := by
      have hβ_lt : |p.β| < r := by change |p.β| < r; simpa using (hcomp.2.2.2.2.2.2).trans_lt hdist
      have hd_lt : |lp.d| < r := by change |p.d| < r; simpa using (hcomp.2.2.2.2.1).trans_lt hdist
      have hR_le : |lp.R| ≤ 2 := by
        have hR_m1 : |lp.R - 1| ≤ 2 * r := by
          have : lp.R - 1 = (p.ρ - 1) - p.β * p.d := by dsimp [LienardParams.R, lp, wellLienard]; ring
          rw [this]; have := abs_sub (p.ρ - 1) (p.β * p.d)
          have hbd : |p.β * p.d| ≤ r := by
            rw [abs_mul]
            calc |p.β| * |p.d| ≤ r * r := mul_le_mul hβ_lt.le hd_lt.le (abs_nonneg _) hr.le
              _ ≤ 1 * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
              _ = r := one_mul r
          linarith
        calc |lp.R| ≤ 1 + |lp.R - 1| := by simpa using abs_add_le 1 (lp.R - 1)
          _ ≤ 2 := by linarith
      rw [abs_mul, abs_of_pos lp.hσ_pos]
      calc lp.σ * |lp.R| ≤ r * 2 := mul_le_mul hσ_lt.le hR_le (abs_nonneg _) hr.le
        _ = 2 * r := by ring
    have ht2 : |lp.A * lp.D| / q + lp.D ^ 2 / q ^ 2 ≤ 5 * r := by
      have hα1 : 2 * |lp.α| + 4 ≤ 5 := by
        have : |lp.α| ≤ 1 / 64 := hα_lt.le.trans hr1
        linarith
      calc |lp.A * lp.D| / q + lp.D ^ 2 / q ^ 2
          ≤ lp.σ * (2 * |lp.α| + 4) := hsac.2.2.2
        _ ≤ lp.σ * 5 := mul_le_mul_of_nonneg_left hα1 lp.hσ_pos.le
        _ ≤ r * 5 := mul_le_mul_of_nonneg_right hσ_lt.le (by norm_num)
        _ = 5 * r := by ring
    calc |lp.σ * lp.R - lp.A * lp.D / q - lp.D ^ 2 / q ^ 2|
        ≤ |lp.σ * lp.R| + (|lp.A * lp.D| / q + lp.D ^ 2 / q ^ 2) := by
          have := abs_sub (lp.σ * lp.R) (lp.A * lp.D / q + lp.D ^ 2 / q ^ 2)
          have htri := abs_add_le (lp.A * lp.D / q) (lp.D ^ 2 / q ^ 2)
          rw [abs_div, abs_div, abs_of_pos (by linarith : 0 < q), abs_of_nonneg (sq_nonneg lp.D),
            abs_of_pos (sq_pos_of_pos (by linarith : 0 < q))] at htri
          rw [show lp.σ * lp.R - lp.A * lp.D / q - lp.D ^ 2 / q ^ 2 =
            lp.σ * lp.R - (lp.A * lp.D / q + lp.D ^ 2 / q ^ 2) by ring]
          linarith
      _ ≤ 7 * r := by linarith
      _ < 1 / 4 := by linarith [hr1]
  have hU_split : ∀ q > 0, lp.U q = (lp.b_s * q - q ^ 2) + (lp.σ * lp.R - lp.A * lp.D / q - lp.D ^ 2 / q ^ 2) := fun q _ => by
    dsimp only [LienardParams.U, LienardParams.c_s]; rw [hσ_eq]
    have hpc : lp.c = p.c := rfl
    have hc_s1 : p.c / -p.c = -1 := by rw [div_neg, div_self hcp.ne]
    rw [hpc, hc_s1]; ring
  have hbs_bounds : |lp.b_s - 2| < r := by
    have hbs_eq : lp.b_s = -p.b := by dsimp [lp, wellLienard, LienardParams.b_s]; ring
    rw [hbs_eq, show -p.b - 2 = -(p.b - (-2)) by ring, abs_neg]
    exact hb_lt
  have hR_m1 : |lp.R - 1| ≤ 2 * r := by
    have hβ_lt : |p.β| < r := by change |p.β| < r; simpa using (hcomp.2.2.2.2.2.2).trans_lt hdist
    have hd_lt : |lp.d| < r := by change |p.d| < r; simpa using (hcomp.2.2.2.2.1).trans_lt hdist
    have : lp.R - 1 = (p.ρ - 1) - p.β * p.d := by dsimp [LienardParams.R, lp, wellLienard]; ring
    rw [this]; have := abs_sub (p.ρ - 1) (p.β * p.d)
    have hbd : |p.β * p.d| ≤ r := by
      rw [abs_mul]
      calc |p.β| * |p.d| ≤ r * r := mul_le_mul hβ_lt.le hd_lt.le (abs_nonneg _) hr.le
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
        _ = r := one_mul r
    linarith
  have hR_bound : |lp.R - 1| ≤ 1 / 8 := hR_m1.trans (by linarith)
  have hr_192 : r ≤ 1 / 192 := by
    have hsq : r_lim ^ 2 ≤ (1 / 64) ^ 2 := pow_le_pow_left₀ hr_lim.le hr_lim1 2
    have hr2 : r ≤ r_lim ^ 2 / 16 := min_le_right _ _
    linarith
  have hbs_bd : |lp.b_s * (|lp.d|)| ≤ 1 / 64 := by
    have hd_lt : |p.d| < r := by change |p.d| < r; simpa using (hcomp.2.2.2.2.1).trans_lt hdist
    have h1 : |lp.b_s| ≤ 3 := by
      calc |lp.b_s| ≤ 2 + |lp.b_s - 2| := by simpa using abs_add_le 2 (lp.b_s - 2)
        _ ≤ 3 := by linarith [hbs_bounds, hr1]
    rw [abs_mul, abs_abs]
    calc |lp.b_s| * |p.d| ≤ 3 * r := mul_le_mul h1 hd_lt.le (abs_nonneg _) (by norm_num)
      _ ≤ 3 * (1 / 192) := by linarith [hr_192]
      _ = 1 / 64 := by norm_num
  have hc_d2_bd : |lp.c * lp.d ^ 2| ≤ 1 / 128 := by
    have hc1 : |lp.c| ≤ 1 := by change |p.c| ≤ 1; simpa using hc_lt.le.trans (hr1.trans (by norm_num))
    have hd_lt : |p.d| < r := by change |p.d| < r; simpa using (hcomp.2.2.2.2.1).trans_lt hdist
    rw [abs_mul, abs_pow]
    have hd2 : |p.d| ^ 2 ≤ 1 / 128 := by
      calc |p.d| ^ 2 = |p.d| * |p.d| := sq _
        _ ≤ r * r := mul_le_mul hd_lt.le hd_lt.le (abs_nonneg _) hr.le
        _ ≤ (1 / 64) * (1 / 64) := mul_le_mul hr1 hr1 hr.le (by norm_num)
        _ ≤ 1 / 128 := by norm_num
    calc |lp.c| * |p.d| ^ 2 ≤ 1 * (1 / 128) := mul_le_mul hc1 hd2 (sq_nonneg _) zero_le_one
      _ = 1 / 128 := one_mul _
  have hα_bd : |lp.α| ≤ 1 / 16 := hα_lt.le.trans (hr1.trans (by norm_num))
  obtain ⟨L_s, hLs_0, hLs_n0, hUs_neg, hUs_pos⟩ := lp.exists_small_root_L hR_bound hbs_bd hc_d2_bd hα_bd
  have hL_eq_Ls : wr.L = L_s := by
    by_cases hd0 : lp.d = 0
    · rw [wr.hL_eq0_iff.1 hd0, hLs_0 hd0]
    · have hUL_0 := wr.hUL hd0
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hUs_neg wr.L ⟨lt_of_le_of_lt
          (div_nonneg (mul_nonneg lp.hσ_pos.le (abs_nonneg lp.d)) (by norm_num)) (wr.hL_lo hd0), hlt⟩).ne hUL_0
      · have hL_le : wr.L ≤ 2 * lp.σ * |lp.d| := (wr.hL_hi hd0).le
        exact (hUs_pos wr.L ⟨hgt, hL_le⟩).ne' hUL_0
  have hU_pos_all_01 : ∀ q ∈ Set.Ioc wr.L (3 / 2), 0 < lp.U q := by
    intro q hq
    rcases le_or_gt q 1 with hq1 | hq1
    · rcases le_or_gt q (2 * lp.σ * |lp.d|) with hq2 | hq2
      · rw [hL_eq_Ls] at hq
        exact hUs_pos q ⟨hq.1, hq2⟩
      · have hq_pos : 0 < q := lt_of_le_of_lt
            (mul_nonneg (mul_nonneg (by norm_num) lp.hσ_pos.le) (abs_nonneg _)) hq2
        let X : ℝ := q / lp.σ
        have hX_pos : 0 < X := div_pos hq_pos lp.hσ_pos
        have hX_gt : 2 * |lp.d| < X := (lt_div_iff₀ lp.hσ_pos).2 (by linarith)
        have hquart := lp.U_eq_quartic hX_pos
        rw [show lp.σ * X = q by dsimp [X]; field_simp [lp.hσ_pos.ne'] ] at hquart
        have hR_lo : 7 / 8 ≤ lp.R := by linarith [(abs_le.1 hR_bound).1]
        have hquad1 : 0 ≤ lp.R / 2 * X ^ 2 + lp.α * lp.d * X - lp.d ^ 2 := by
          have h_abs : |lp.d| * X ≤ X ^ 2 / 2 := by
            calc |lp.d| * X ≤ (X / 2) * X := mul_le_mul_of_nonneg_right (by linarith [hX_gt]) hX_pos.le
              _ = X ^ 2 / 2 := by ring
          have h1 : -(X ^ 2 / 32) ≤ lp.α * lp.d * X := by
            have h_le1 : -(lp.α * lp.d * X) ≤ |lp.α| * |lp.d| * X := by
              calc -(lp.α * lp.d * X) ≤ |lp.α * lp.d * X| := neg_le_abs _
                _ = |lp.α| * |lp.d| * |X| := by rw [abs_mul, abs_mul]
                _ = |lp.α| * |lp.d| * X := by rw [abs_of_pos hX_pos]
            have h_le2 : |lp.α| * |lp.d| * X ≤ (1 / 16) * (|lp.d| * X) := by
              have h0 : |lp.α| * |lp.d| ≤ (1 / 16) * |lp.d| := mul_le_mul_of_nonneg_right hα_bd (abs_nonneg _)
              calc |lp.α| * |lp.d| * X ≤ ((1 / 16) * |lp.d|) * X := mul_le_mul_of_nonneg_right h0 hX_pos.le
                _ = (1 / 16) * (|lp.d| * X) := by ring
            linarith
          have h2 : lp.d ^ 2 ≤ X ^ 2 / 4 := by
            rw [← sq_abs lp.d, sq]
            calc |lp.d| * |lp.d| ≤ (X / 2) * (X / 2) := mul_le_mul (by linarith) (by linarith) (abs_nonneg _) (by positivity)
              _ = X ^ 2 / 4 := by ring
          have hR_X2 : (7 / 16) * X ^ 2 ≤ lp.R / 2 * X ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg X)
          linarith [sq_nonneg X]
        have hquad2 : 0 < lp.R / 2 + (lp.b_s - q) * X := by
          have hbp : 0 ≤ lp.b_s - q := by linarith [(abs_lt.1 hbs_bounds).1, hr1]
          have hmul : 0 ≤ (lp.b_s - q) * X := mul_nonneg hbp hX_pos.le
          linarith
        have hfac : lp.c * X ^ 4 + lp.s * lp.b * X ^ 3 + lp.R * X ^ 2 - lp.s * lp.α * lp.d * X - lp.d ^ 2 =
            (lp.R / 2 * X ^ 2 + lp.α * lp.d * X - lp.d ^ 2) +
            X ^ 2 * (lp.R / 2 + (lp.b_s - q) * X) := by
          have hcX2 : lp.c * X ^ 2 = -q * X := by
            dsimp only [X]; rw [hσ_eq]; change p.c * (q / -p.c) ^ 2 = -q * (q / -p.c); field_simp [hcp.ne]
          have hs1 : lp.s = -1 := rfl
          have hs2 : lp.s * lp.b = lp.b_s := rfl
          have hs3 : lp.s * lp.α * lp.d = -lp.α * lp.d := by rw [hs1]; ring
          linear_combination X ^ 2 * hcX2 + X ^ 3 * hs2 - X * hs3
        have hX2U : 0 < X ^ 2 * lp.U q := by
          rw [hquart, hfac]
          have hprod : 0 < X ^ 2 * (lp.R / 2 + (lp.b_s - q) * X) :=
            mul_pos (sq_pos_of_pos hX_pos) hquad2
          exact mul_pos lp.hσ_pos (by linarith)
        exact pos_of_mul_pos_right hX2U (sq_nonneg X)
    · rw [hU_split q (by linarith)]
      have hbq : 2 - r - 3 / 2 ≤ lp.b_s - q := by linarith [(abs_lt.1 hbs_bounds).1, hq.2]
      have h1 : lp.b_s * q - q ^ 2 ≥ 2 - r - 3 / 2 := by
        calc lp.b_s * q - q ^ 2 = q * (lp.b_s - q) := by ring
          _ ≥ 1 * (2 - r - 3 / 2) := mul_le_mul hq1.le hbq (by linarith [hr1]) (by linarith [hq1])
          _ = 2 - r - 3 / 2 := one_mul _
      linarith [(abs_lt.1 (herr_q q hq1.le)).1, hr1]
  have hpν_gt_32 : 3 / 2 < wr.p_ν := by
    by_contra hle; push Not at hle
    exact (hU_pos_all_01 wr.p_ν ⟨wr.hp_gt, hle⟩).ne' wr.hUp
  -- Now compare `[m, z_cut]` vs `[(3/4)^(1/k), 1]` using `e_δ := lp.δ * (|p.α| + 2 * |2 - p.k|)`!
  let e_δ : ℝ := lp.δ * (|lp.α| + 2 * |2 - lp.k|)
  have heδ_bound : e_δ ≤ min (b_cap / 6) (1 / 100) := by
    have hk2 : |2 - lp.k| ≤ r := by change |2 - p.k| ≤ r; rw [abs_sub_comm]; exact hk_lt.le
    have hα2k : |lp.α| + 2 * |2 - lp.k| ≤ 3 * r := by
      have : |lp.α| = |p.α| := rfl
      linarith [hα_lt]
    have h3_164 : |lp.α| + 2 * |2 - lp.k| ≤ 1 / 64 := by linarith [hr_192]
    have heδ_1 : e_δ ≤ (r_lim / 4) * (1 / 64) :=
      mul_le_mul hδ_lt.le h3_164 (by positivity) (by positivity)
    have hrl_b : r_lim ≤ b_cap / 24 := (min_le_right _ _).trans (min_le_right _ _)
    have hrl_64 : r_lim ≤ 1 / 64 := hr_lim1
    exact le_min (by linarith) (by linarith)
  have heδ_sq : 40 * e_δ < b_cap ^ 2 / 972 := by
    have hk2 : |2 - lp.k| ≤ r := by change |2 - p.k| ≤ r; rw [abs_sub_comm]; exact hk_lt.le
    have h3 : |lp.α| + 2 * |2 - lp.k| ≤ 3 * r := by
      have : |lp.α| = |p.α| := rfl
      linarith [hα_lt]
    have h3_164 : |lp.α| + 2 * |2 - lp.k| ≤ 1 / 64 := by linarith [hr_192]
    have hrl_b : r_lim ≤ b_cap ^ 2 / 40000 := (min_le_right _ _).trans (min_le_left _ _)
    have h_small : e_δ ≤ (r_lim / 4) * (1 / 64) :=
      mul_le_mul hδ_lt.le h3_164 (by positivity) (by positivity)
    have hb2_pos : 0 < b_cap ^ 2 := sq_pos_of_pos hb_cap
    linarith
  let j_B : ℝ := if 0 < lp.B then 1 else -1
  have hjB_sq : j_B ^ 2 = 1 := by dsimp [j_B]; split_ifs <;> norm_num
  have hjB_abs : |j_B| = 1 := by dsimp [j_B]; split_ifs <;> norm_num
  have hjB_mul : j_B * lp.B = |lp.B| := by
    dsimp [j_B]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_nonpos (not_lt.1 h)]
  have hB_pos : 0 < |lp.B| := hb_cap.trans_le hB_ge
  have hjB_G_ge : ∀ z, so.m ≤ z →
      |lp.B| * z ^ lp.k - e_δ ≤ j_B * lp.G z := by
    intro z hz
    have hq_pos : 0 < z ^ lp.k := Real.rpow_pos_of_pos (so.hm_pos.trans_le hz) _
    have hq_geL : wr.L ≤ z ^ lp.k :=
      so.hmk_gt_L.le.trans (Real.rpow_le_rpow so.hm_pos.le hz lp.hk_pos.le)
    have hsac := lp.smallAC_bounds (fun hd => (wr.hL_lo hd).le) hq_geL hq_pos
    have hAC : |lp.A + lp.C / z ^ lp.k| ≤ e_δ := by
      have h1 : |lp.A + lp.C / z ^ lp.k| ≤ |lp.A| + |lp.C / z ^ lp.k| := abs_add_le _ _
      have h2 : |lp.C / z ^ lp.k| = |lp.C| / z ^ lp.k := by rw [abs_div, abs_of_pos hq_pos]
      dsimp [e_δ]; linarith [hsac.2.2.1]
    have hG_eq : j_B * lp.G z = |lp.B| * z ^ lp.k + j_B * (lp.A + lp.C / z ^ lp.k) := by
      dsimp [LienardParams.G]; rw [mul_add, mul_add, ← mul_assoc, hjB_mul]; ring
    have h_abs : -(j_B * (lp.A + lp.C / z ^ lp.k)) ≤ e_δ := by
      calc -(j_B * (lp.A + lp.C / z ^ lp.k)) ≤ |j_B * (lp.A + lp.C / z ^ lp.k)| := neg_le_abs _
        _ = |j_B| * |lp.A + lp.C / z ^ lp.k| := abs_mul _ _
        _ ≤ e_δ := by rw [hjB_abs, one_mul]; exact hAC
    linarith
  have hm_le_cut : so.m ^ lp.k ≤ e_δ / |lp.B| := by
    by_contra hgt; push Not at hgt
    have hjG_pos : ∀ z ∈ Set.Ioo so.m so.n, 0 < j_B * lp.G z := fun z hz => by
      have h1 := hjB_G_ge z hz.1.le
      have h2 : e_δ < |lp.B| * z ^ lp.k := by
        have hzk : so.m ^ lp.k < z ^ lp.k := Real.rpow_lt_rpow so.hm_pos.le hz.1 lp.hk_pos
        have hdiv : e_δ / |lp.B| < z ^ lp.k := hgt.trans hzk
        rw [mul_comm]; exact (div_lt_iff₀ hB_pos).1 hdiv
      linarith
    have hbal := congrArg (j_B * ·) so.energy_balance
    rw [mul_zero, ← intervalIntegral.integral_const_mul] at hbal
    have hcongr : (fun z => j_B * (lp.G z * (so.v_pos z + so.v_neg z))) =
        fun z => (j_B * lp.G z) * (so.v_pos z + so.v_neg z) := funext fun z => by ring
    rw [hcongr] at hbal
    have hmn : so.m < so.n := so.hm_lt_e.trans so.he_lt_n
    have hint_cont : ContinuousOn (fun z => (j_B * lp.G z) * (so.v_pos z + so.v_neg z)) (Set.Icc so.m so.n) :=
      (continuousOn_const.mul so.F_G_continuousOn.2).mul (so.hv_pos_cont.add so.hv_neg_cont)
    have hmid_pos : 0 < (j_B * lp.G so.e) * (so.v_pos so.e + so.v_neg so.e) := by
      have hv := so.hv_Ioo_pos so.e ⟨so.hm_lt_e, so.he_lt_n⟩
      exact mul_pos (hjG_pos so.e ⟨so.hm_lt_e, so.he_lt_n⟩) (add_pos hv.1 hv.2)
    have hint_pos := intervalIntegral.integral_pos hmn hint_cont
      (fun z hz => by
        rcases eq_or_lt_of_le hz.2 with rfl | h2
        · simp [so.hv_zero.2.1, so.hv_zero.2.2.2]
        · have hv := so.hv_Ioo_pos z ⟨hz.1, h2⟩
          exact mul_nonneg (hjG_pos z ⟨hz.1, h2⟩).le (add_pos hv.1 hv.2).le)
      ⟨so.e, ⟨so.hm_lt_e.le, so.he_lt_n.le⟩, hmid_pos⟩
    linarith
  have heδ_pos : 0 ≤ e_δ := mul_nonneg lp.hδ_pos.le (by positivity)
  let q_cut : ℝ := e_δ / |lp.B|
  have hq_cut_le : q_cut ≤ 1 / 6 := by
    dsimp [q_cut]
    have h1 : e_δ ≤ b_cap / 6 := heδ_bound.trans (min_le_left _ _)
    rw [div_le_iff₀ hB_pos]
    calc e_δ ≤ b_cap / 6 := h1
      _ ≤ |lp.B| / 6 := by linarith [hB_ge]
      _ = 1 / 6 * |lp.B| := by ring
  let z_cut : ℝ := q_cut ^ (1 / lp.k)
  have hm_le_zcut : so.m ≤ z_cut := by
    by_cases he0 : e_δ = 0
    · -- Wait: if `e_δ = 0`, `m^k ≤ 0` impossible since `0 < m^k`!
      have : 0 < so.m ^ lp.k := Real.rpow_pos_of_pos so.hm_pos _
      have : so.m ^ lp.k ≤ 0 := by simpa [he0, zero_div] using hm_le_cut
      linarith
    · have hqc_pos : 0 < q_cut := div_pos (lt_of_le_of_ne heδ_pos (Ne.symm he0)) hB_pos
      have hm_eq : so.m = (so.m ^ lp.k) ^ (1 / lp.k) := by
        rw [← Real.rpow_mul so.hm_pos.le]
        have hk_eq : lp.k * (1 / lp.k) = 1 := mul_one_div_cancel hk.ne'
        rw [hk_eq, Real.rpow_one]
      rw [hm_eq]
      exact Real.rpow_le_rpow (Real.rpow_pos_of_pos so.hm_pos _).le hm_le_cut (div_nonneg zero_le_one hk.le)
  have hzcut_le_half : z_cut ≤ (1 / 2 : ℝ) ^ (1 / lp.k) :=
    Real.rpow_le_rpow (div_nonneg heδ_pos hB_pos.le) (hq_cut_le.trans (by norm_num)) (div_nonneg zero_le_one hk.le)
  have hhalf_lt_1 : (1 / 2 : ℝ) ^ (1 / lp.k) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.2 hk)
  have h1_lt_e : 1 < so.e := by
    rw [so.he_eq]
    have h1p : (1 : ℝ) < wr.p_ν := by linarith [hpν_gt_32]
    have hpow := Real.rpow_lt_rpow zero_le_one h1p (one_div_pos.2 hk)
    rwa [Real.one_rpow] at hpow
  have hzcut_lt_n : z_cut < so.n :=
    hzcut_le_half.trans_lt (hhalf_lt_1.trans (h1_lt_e.trans so.he_lt_n))
  -- Bounds on `[m, z_cut]`
  have h_cut_int : |∫ z in so.m..z_cut, (j_B * lp.G z) * (so.v_pos z + so.v_neg z)| ≤ 40 * e_δ :=
    distant_well_cut_int_bound wr so hcp hσ_eq hσ_lt hr hr1 hR_bound hbs_bounds hα_bd hjB_abs hB_pos rfl
      heδ_pos (heδ_bound.trans (min_le_right _ _)) rfl hq_cut_le hm_le_zcut hzcut_le_half hhalf_lt_1 hzcut_lt_n
  -- Lower bound on `[z_cut, n]` via `[(3/4)^(1/k), 1] ⊂ [(1/2)^(1/k), 1] ⊂ [z_cut, e] ⊂ [z_cut, n]`
  let z_half : ℝ := (1 / 2 : ℝ) ^ (1 / lp.k)
  let z_34 : ℝ := (3 / 4 : ℝ) ^ (1 / lp.k)
  have hzh_le_34 : z_half ≤ z_34 := Real.rpow_le_rpow (by norm_num) (by norm_num) (div_nonneg zero_le_one hk.le)
  have hz34_lt_1 : z_34 < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.2 hk)
  have hk' : 0 < lp.k := hk
  have hk_bounds : 7 / 4 ≤ lp.k ∧ lp.k ≤ 9 / 4 := by
    have hr14 : r ≤ 1 / 4 := (min_le_left _ _).trans (hr_lim1.trans (by norm_num))
    have hk_lp : lp.k = p.k := rfl
    rw [hk_lp]
    constructor <;> linarith only [(abs_lt.1 hk_lt).1, (abs_lt.1 hk_lt).2, hr14]
  obtain ⟨h34_sub_half, h1_sub_34⟩ := distant_well_z34_sub_zhalf hk_bounds.1 hk_bounds.2
  have hjG_ge_pos : ∀ z ∈ Set.Icc z_cut so.n, 0 ≤ j_B * lp.G z := fun z hz => by
    have h1 := hjB_G_ge z (hm_le_zcut.trans hz.1)
    have hk_eq : lp.k = p.k := rfl
    have hzk : q_cut ≤ z ^ lp.k := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg heδ_pos hB_pos.le) _) hz.1 hk.le
      rw [hk_eq, ← Real.rpow_mul (div_nonneg heδ_pos hB_pos.le), one_div_mul_cancel hk.ne', Real.rpow_one] at this
      exact this
    have h2 : e_δ ≤ |lp.B| * z ^ lp.k := by
      have := mul_le_mul_of_nonneg_left hzk hB_pos.le
      rwa [show |lp.B| * q_cut = e_δ by dsimp [q_cut]; field_simp [hB_pos.ne'] ] at this
    linarith
  have hjG_ge_half : ∀ z ∈ Set.Icc z_half 1, b_cap / 3 ≤ j_B * lp.G z := fun z hz => by
    have h1 := hjB_G_ge z (hm_le_zcut.trans (hzcut_le_half.trans hz.1))
    have hk_eq : lp.k = p.k := rfl
    have hzk : 1 / 2 ≤ z ^ lp.k := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hz.1 hk.le
      rw [hk_eq, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hk.ne', Real.rpow_one] at this
      exact this
    have heδ_b : e_δ ≤ b_cap / 6 := heδ_bound.trans (min_le_left _ _)
    have hBzk : b_cap / 2 ≤ |lp.B| * z ^ lp.k := by
      calc b_cap / 2 = b_cap * (1 / 2) := by ring
        _ ≤ |lp.B| * z ^ lp.k := mul_le_mul hB_ge hzk (by norm_num) hB_pos.le
    linarith only [h1, hBzk, heδ_b]
  have hzcut_lt_half : z_cut < z_half := by
    have : q_cut < 1 / 2 := hq_cut_le.trans_lt (by norm_num)
    exact Real.rpow_lt_rpow (div_nonneg heδ_pos hB_pos.le) this (one_div_pos.2 hk)
  have hm_lt_half : so.m < z_half := hm_le_zcut.trans_lt hzcut_lt_half
  have h1_lt_n : 1 < so.n := h1_lt_e.trans so.he_lt_n
  have hv_sum_ge : ∀ z ∈ Set.Icc z_34 1, b_cap / 27 ≤ so.v_pos z + so.v_neg z :=
    distant_well_hv_sum_ge wr so hb_cap rfl hm_lt_half hzh_le_34 h1_lt_e h1_lt_n h34_sub_half hjG_ge_half
  -- Combine lower bounds over `[z_cut, z_34]`, `[z_34, 1]`, `[1, n]`
  let integrand : ℝ → ℝ := fun z => (j_B * lp.G z) * (so.v_pos z + so.v_neg z)
  have hint_cont : ContinuousOn integrand (Set.Icc so.m so.n) :=
    (continuousOn_const.mul so.F_G_continuousOn.2).mul (so.hv_pos_cont.add so.hv_neg_cont)
  have hint_nonneg : ∀ z ∈ Set.Icc z_cut so.n, 0 ≤ integrand z := fun z hz => by
    rcases eq_or_lt_of_le (hm_le_zcut.trans hz.1) with hzm | hzm
    · rw [← hzm]; dsimp only [integrand]; rw [so.hv_zero.1, so.hv_zero.2.2.1, add_zero, mul_zero]
    · rcases eq_or_lt_of_le hz.2 with rfl | hzn
      · dsimp only [integrand]; rw [so.hv_zero.2.1, so.hv_zero.2.2.2, add_zero, mul_zero]
      · have hv := so.hv_Ioo_pos z ⟨hzm, hzn⟩
        exact mul_nonneg (hjG_ge_pos z hz) (add_pos hv.1 hv.2).le
  have hzcut_le_34 : z_cut ≤ z_34 := hzcut_lt_half.le.trans hzh_le_34
  have h1_le_n : 1 ≤ so.n := h1_lt_n.le
  have hi_cut_34 : 0 ≤ ∫ z in z_cut..z_34, integrand z := intervalIntegral.integral_nonneg hzcut_le_34
    fun z hz => hint_nonneg z ⟨hz.1, hz.2.trans (hz34_lt_1.le.trans h1_le_n)⟩
  have hi_1_n : 0 ≤ ∫ z in (1 : ℝ)..so.n, integrand z := intervalIntegral.integral_nonneg h1_le_n
    fun z hz => hint_nonneg z ⟨hzcut_le_34.trans (hz34_lt_1.le.trans hz.1), hz.2⟩
  have hi_34_1 : b_cap ^ 2 / 972 ≤ ∫ z in z_34..1, integrand z := by
    have hsub1 : Set.Icc z_34 1 ⊆ Set.Icc so.m so.n := fun z hz =>
      ⟨hm_le_zcut.trans (hzcut_le_34.trans hz.1), hz.2.trans h1_le_n⟩
    have hmono : ∀ z ∈ Set.Icc z_34 1, b_cap ^ 2 / 81 ≤ integrand z := fun z hz => by
      have hg := hjG_ge_half z ⟨hzh_le_34.trans hz.1, hz.2⟩
      have hv := hv_sum_ge z hz
      have : (b_cap / 3) * (b_cap / 27) = b_cap ^ 2 / 81 := by ring
      rw [← this]
      exact mul_le_mul hg hv (by linarith only [hb_cap]) (by linarith only [hb_cap, hg])
    calc b_cap ^ 2 / 972 = (1 / 12) * (b_cap ^ 2 / 81) := by ring
      _ ≤ (1 - z_34) * (b_cap ^ 2 / 81) := mul_le_mul_of_nonneg_right h1_sub_34 (by positivity)
      _ = ∫ _ in z_34..1, (b_cap ^ 2 / 81) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ z in z_34..1, integrand z :=
          intervalIntegral.integral_mono_on hz34_lt_1.le intervalIntegrable_const
            ((hint_cont.mono hsub1).intervalIntegrable_of_Icc hz34_lt_1.le) hmono
  have h_split1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((hint_cont.mono (Set.Icc_subset_Icc_right (hzcut_le_34.trans (hz34_lt_1.le.trans h1_le_n)))).intervalIntegrable_of_Icc hm_le_zcut)
    ((hint_cont.mono (Set.Icc_subset_Icc hm_le_zcut (hz34_lt_1.le.trans h1_le_n))).intervalIntegrable_of_Icc hzcut_le_34)
  have h_split2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((hint_cont.mono (Set.Icc_subset_Icc_right (hz34_lt_1.le.trans h1_le_n))).intervalIntegrable_of_Icc (hm_le_zcut.trans hzcut_le_34))
    ((hint_cont.mono (Set.Icc_subset_Icc (hm_le_zcut.trans hzcut_le_34) h1_le_n)).intervalIntegrable_of_Icc hz34_lt_1.le)
  have h_split3 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((hint_cont.mono (Set.Icc_subset_Icc_right h1_le_n)).intervalIntegrable_of_Icc (hm_le_zcut.trans (hzcut_le_34.trans hz34_lt_1.le)))
    ((hint_cont.mono (Set.Icc_subset_Icc_left (hm_le_zcut.trans (hzcut_le_34.trans hz34_lt_1.le)))).intervalIntegrable_of_Icc h1_le_n)
  have hbal0 : ∫ z in so.m..so.n, integrand z = 0 := by
    have := congrArg (j_B * ·) so.energy_balance
    rw [mul_zero, ← intervalIntegral.integral_const_mul] at this
    simpa [integrand, mul_assoc] using this
  have hneg_cut : -(40 * e_δ) ≤ ∫ z in so.m..z_cut, integrand z := (abs_le.1 h_cut_int).1
  linarith only [h_split1, h_split2, h_split3, hi_cut_34, hi_1_n, hi_34_1, hbal0, hneg_cut, heδ_sq]

/-- Uniform continuity of `(k, z) ↦ z ^ k` and `(k, z) ↦ z ^ (2 * k)` near `k = 2` on `[0, Z]`. -/
lemma rpow_near_sq_bound {Z ε : ℝ} (hZ : 1 ≤ Z) (hε : 0 < ε) :
    ∃ δ_k > (0 : ℝ), δ_k ≤ 1 / 4 ∧ ∀ k z : ℝ, |k - 2| < δ_k → z ∈ Set.Icc 0 Z →
      |z ^ k - z ^ 2| < ε ∧ |z ^ (2 * k) - z ^ 4| < ε := by
  let K_box : Set (ℝ × ℝ) := Set.Icc (7 / 4) (9 / 4) ×ˢ Set.Icc 0 Z
  have hK_cpt : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  have hcont1 : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ p.1) K_box := by
    intro p hp
    exact ContinuousAt.continuousWithinAt (ContinuousAt.rpow continuousAt_snd continuousAt_fst (Or.inr (by linarith [hp.1.1])))
  have hcont2 : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ (2 * p.1)) K_box := by
    intro p hp
    exact ContinuousAt.continuousWithinAt (ContinuousAt.rpow continuousAt_snd (continuousAt_const.mul continuousAt_fst)
      (Or.inr (by linarith [hp.1.1])))
  have huc1 := hK_cpt.uniformContinuousOn_of_continuous hcont1
  have huc2 := hK_cpt.uniformContinuousOn_of_continuous hcont2
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.1 huc1 ε hε
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.1 huc2 ε hε
  refine ⟨min (min δ₁ δ₂) (1 / 4), lt_min (lt_min hδ₁_pos hδ₂_pos) (by norm_num), min_le_right _ _, ?_⟩
  intro k z hk hz
  have hk_Icc : k ∈ Set.Icc (7 / 4 : ℝ) (9 / 4) := by
    have := abs_lt.1 (hk.trans_le (min_le_right _ _)); constructor <;> linarith
  have hp_mem : (k, z) ∈ K_box := ⟨hk_Icc, hz⟩
  have h2_mem : (2, z) ∈ K_box := ⟨⟨by norm_num, by norm_num⟩, hz⟩
  have hdist : dist (k, z) (2, z) < min δ₁ δ₂ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using hk.trans_le (min_le_left _ _),
      by simpa [Real.dist_eq] using lt_min hδ₁_pos hδ₂_pos⟩
  have h1 := hδ₁ (k, z) hp_mem (2, z) h2_mem (hdist.trans_le (min_le_left _ _))
  have h2 := hδ₂ (k, z) hp_mem (2, z) h2_mem (hdist.trans_le (min_le_right _ _))
  simpa [Real.dist_eq, show (2 : ℝ) * 2 = 4 by norm_num, Real.rpow_two] using And.intro h1 h2

/-- Integral bound on the singular terms `u * (|A D| / u^k + D^2 / u^(2k))` on `[m, z] ⊂ (0, Z]` for `m^k ≥ σ |d| / 2`. -/
lemma singular_F_integral_bound (lp : LienardParams) {L Z m z : ℝ}
    (hL_lo : lp.d ≠ 0 → lp.σ * |lp.d| / 2 ≤ L)
    (hk_lo : 7 / 4 ≤ lp.k) (hk_hi : lp.k ≤ 9 / 4) (hZ : 1 ≤ Z)
    (hm_pos : 0 < m) (hm_L : L < m ^ lp.k) (hmz : m ≤ z) (hzZ : z ≤ Z)
    (hα1 : |lp.α| ≤ 1 / 2) (hd1 : |lp.d| ≤ 1) (hδ1 : lp.δ ≤ 1) :
    ∫ u in m..z, u * (|lp.A * lp.D| / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k)) ≤
      if lp.σ < 1 then 5 * Z ^ 2 * lp.σ
      else 16 * Z * (|lp.d| ^ (1 / 2 : ℝ)) := by
  have hcont : ContinuousOn (fun u => u * (|lp.A * lp.D| / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k))) (Set.Icc m z) :=
    continuousOn_id.mul
      ((continuousOn_const.div (ContinuousOn.rpow_const (continuousOn_id : ContinuousOn id (Set.Icc m z))
        (fun u (hu : u ∈ Set.Icc m z) => Or.inl (hm_pos.trans_le hu.1).ne'))
        fun u (hu : u ∈ Set.Icc m z) => (Real.rpow_pos_of_pos (hm_pos.trans_le hu.1) _).ne').add
       (continuousOn_const.div (ContinuousOn.rpow_const (continuousOn_id : ContinuousOn id (Set.Icc m z))
        (fun u (hu : u ∈ Set.Icc m z) => Or.inl (hm_pos.trans_le hu.1).ne'))
        fun u (hu : u ∈ Set.Icc m z) => (Real.rpow_pos_of_pos (hm_pos.trans_le hu.1) _).ne'))
  by_cases hsig : lp.σ < 1
  · have hmono : ∀ u ∈ Set.Icc m z,
        u * (|lp.A * lp.D| / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k)) ≤ 5 * Z * lp.σ := by
      intro u hu
      have hu_pos : 0 < u := hm_pos.trans_le hu.1
      have huk_pos : 0 < u ^ lp.k := Real.rpow_pos_of_pos hu_pos _
      have huk_ge : L ≤ u ^ lp.k := hm_L.le.trans (Real.rpow_le_rpow hm_pos.le hu.1 lp.hk_pos.le)
      have hsac := lp.smallAC_bounds hL_lo huk_ge huk_pos
      have h2k : u ^ (2 * lp.k) = (u ^ lp.k) ^ 2 := by
        rw [mul_comm, Real.rpow_mul hu_pos.le, Real.rpow_two]
      rw [h2k]
      have h5 : |lp.A * lp.D| / u ^ lp.k + lp.D ^ 2 / (u ^ lp.k) ^ 2 ≤ 5 * lp.σ := by
        have hα5 : 2 * |lp.α| + 4 ≤ 5 := by linarith [hα1]
        have hmul5 := mul_le_mul_of_nonneg_left hα5 lp.hσ_pos.le
        linarith [hsac.2.2.2]
      calc u * (|lp.A * lp.D| / u ^ lp.k + lp.D ^ 2 / (u ^ lp.k) ^ 2)
          ≤ Z * (5 * lp.σ) := mul_le_mul (hu.2.trans hzZ) h5 (by positivity) (by positivity)
        _ = 5 * Z * lp.σ := by ring
    rw [if_pos hsig]
    calc ∫ u in m..z, u * (|lp.A * lp.D| / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k))
        ≤ ∫ _ in m..z, (5 * Z * lp.σ) :=
          intervalIntegral.integral_mono_on hmz (hcont.intervalIntegrable_of_Icc hmz) intervalIntegrable_const hmono
      _ = (z - m) * (5 * Z * lp.σ) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ Z * (5 * Z * lp.σ) :=
          mul_le_mul_of_nonneg_right (by linarith [hzZ, hm_pos]) (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hZ])) lp.hσ_pos.le)
      _ = 5 * Z ^ 2 * lp.σ := by ring
  · rw [if_neg hsig]
    by_cases hd0 : lp.d = 0
    · have hD0 : lp.D = 0 := by dsimp [LienardParams.D]; rw [hd0]; simp
      simp [hD0, hd0]
    · -- Notice here `lp.σ ≥ 1` (`|d| > 0`, `m^k ≥ σ |d| / 2 ≥ |d| / 2`, and `lp.δ ≤ 1` ⇒ `lp.σ ≤ 1`, so `lp.σ = 1`!)
      have hσ_eq1 : lp.σ = 1 := le_antisymm (by dsimp [LienardParams.σ]; nlinarith [lp.hδ_pos]) (not_lt.1 hsig)
      have hδ_eq1 : lp.δ = 1 := by
        have : lp.δ ^ 2 = 1 := hσ_eq1
        nlinarith [lp.hδ_pos]
      have hd_pos : 0 < |lp.d| := abs_pos.2 hd0
      have hmk_ge : |lp.d| / 2 ≤ m ^ lp.k := by
        have hLo := hL_lo hd0
        rw [hσ_eq1, one_mul] at hLo
        linarith [hm_L]
      have hAD_le : |lp.A * lp.D| ≤ |lp.d| := by
        dsimp [LienardParams.A, LienardParams.D]
        have hs_abs : |lp.s| = 1 := by rcases lp.hs with h | h <;> simp [h]
        rw [abs_mul, abs_mul, abs_mul, abs_mul, hδ_eq1, hs_abs]
        have hα1' : |lp.α| ≤ 1 := hα1.trans (by norm_num)
        simpa [one_mul, mul_one] using mul_le_of_le_one_left hd_pos.le hα1'
      have hD2_eq : lp.D ^ 2 = lp.d ^ 2 := by
        dsimp [LienardParams.D]; rw [hδ_eq1]; ring_nf; rw [lp.hs_sq]; ring
      -- Term 1: `∫_m^z u^{1 - k} ≤ 4 * m^{-1/4} + Z`, times `|A D| ≤ |d|`
      -- Term 2: `∫_m^z D^2 u^{1 - 2k} ≤ D^2 / (2k - 2) * m^{2 - 2k}`
      have h_eq : ∀ u ∈ Set.Icc m z,
          u * (|lp.A * lp.D| / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k)) =
          |lp.A * lp.D| * u ^ (1 - lp.k) + lp.D ^ 2 * u ^ (1 - 2 * lp.k) := fun u hu => by
        have hu_pos : 0 < u := hm_pos.trans_le hu.1
        rw [sub_eq_add_neg, Real.rpow_add hu_pos, Real.rpow_one, Real.rpow_neg hu_pos.le,
            sub_eq_add_neg, Real.rpow_add hu_pos, Real.rpow_one, Real.rpow_neg hu_pos.le]
        ring
      have hi1 : ContinuousOn (fun u => |lp.A * lp.D| * u ^ (1 - lp.k)) (Set.Icc m z) :=
        continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (hm_pos.trans_le hu.1).ne')
      have hi2 : ContinuousOn (fun u => lp.D ^ 2 * u ^ (1 - 2 * lp.k)) (Set.Icc m z) :=
        continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (hm_pos.trans_le hu.1).ne')
      have h_split_int : ∫ u in m..z, u * (|lp.A * lp.D| / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k)) =
          |lp.A * lp.D| * (∫ u in m..z, u ^ (1 - lp.k)) +
          lp.D ^ 2 * (∫ u in m..z, u ^ (1 - 2 * lp.k)) := by
        rw [intervalIntegral.integral_congr (fun u hu => h_eq u (by rwa [Set.uIcc_of_le hmz] at hu)),
          intervalIntegral.integral_add
            (hi1.intervalIntegrable_of_Icc hmz) (hi2.intervalIntegrable_of_Icc hmz),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have ht1_int : ∫ u in m..z, u ^ (1 - lp.k) ≤ 4 * (|lp.d| / 2) ^ (-1 / (4 * lp.k)) + Z := by
        by_cases hm1 : 1 ≤ m
        · have hle1 : ∀ u ∈ Set.Icc m z, u ^ (1 - lp.k) ≤ 1 := fun u hu =>
            Real.rpow_le_one_of_one_le_of_nonpos (hm1.trans hu.1) (by linarith)
          have h1c : ContinuousOn (fun u => u ^ (1 - lp.k)) (Set.Icc m z) :=
            ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (hm_pos.trans_le hu.1).ne'
          calc ∫ u in m..z, u ^ (1 - lp.k)
              ≤ ∫ _ in m..z, (1 : ℝ) := intervalIntegral.integral_mono_on hmz (h1c.intervalIntegrable_of_Icc hmz)
                  intervalIntegrable_const hle1
            _ = z - m := by simp
            _ ≤ 4 * (|lp.d| / 2) ^ (-1 / (4 * lp.k)) + Z := by
                have : 0 ≤ 4 * (|lp.d| / 2) ^ (-1 / (4 * lp.k)) := by positivity
                linarith [hzZ, hm_pos]
        · push Not at hm1
          let z_mid := min z 1
          have hmz_mid : m ≤ z_mid := le_min hmz hm1.le
          have hz_mid_z : z_mid ≤ z := min_le_left _ _
          have h1c : ContinuousOn (fun u => u ^ (1 - lp.k)) (Set.Icc m z) :=
            ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (hm_pos.trans_le hu.1).ne'
          have h_add : (∫ u in m..z_mid, u ^ (1 - lp.k)) + (∫ u in z_mid..z, u ^ (1 - lp.k)) =
              ∫ u in m..z, u ^ (1 - lp.k) :=
            intervalIntegral.integral_add_adjacent_intervals
              ((h1c.mono (Set.Icc_subset_Icc_right hz_mid_z)).intervalIntegrable_of_Icc hmz_mid)
              ((h1c.mono (Set.Icc_subset_Icc_left hmz_mid)).intervalIntegrable_of_Icc hz_mid_z)
          have part1 : ∫ u in m..z_mid, u ^ (1 - lp.k) ≤ 4 * (|lp.d| / 2) ^ (-1 / (4 * lp.k)) := by
            have hle_54 : ∀ u ∈ Set.Icc m z_mid, u ^ (1 - lp.k) ≤ u ^ (-5 / 4 : ℝ) := fun u hu =>
              Real.rpow_le_rpow_of_exponent_ge (hm_pos.trans_le hu.1) (hu.2.trans (min_le_right _ _)) (by linarith)
            have h54_c : ContinuousOn (fun u : ℝ => u ^ (-5 / 4 : ℝ)) (Set.Icc m z_mid) :=
              ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (hm_pos.trans_le hu.1).ne'
            have hftc : ∫ u in m..z_mid, u ^ (-5 / 4 : ℝ) = -4 * z_mid ^ (-1 / 4 : ℝ) - (-4 * m ^ (-1 / 4 : ℝ)) := by
              have hd : ∀ u ∈ Set.uIcc m z_mid,
                  HasDerivAt (fun x : ℝ => -4 * x ^ (-1 / 4 : ℝ)) (u ^ (-5 / 4 : ℝ)) u := fun u hu => by
                rw [Set.uIcc_of_le hmz_mid] at hu
                have := (Real.hasDerivAt_rpow_const (Or.inl (hm_pos.trans_le hu.1).ne') :
                  HasDerivAt (fun x : ℝ => x ^ (-1 / 4 : ℝ)) ((-1 / 4 : ℝ) * u ^ ((-1 / 4 : ℝ) - 1)) u).const_mul (-4)
                refine this.congr_deriv ?_
                rw [show (-1 / 4 : ℝ) - 1 = -5 / 4 by norm_num]; ring
              exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h54_c.intervalIntegrable_of_Icc hmz_mid)
            have hzm_nn : 0 ≤ 4 * z_mid ^ (-1 / 4 : ℝ) :=
              mul_nonneg (by norm_num) (Real.rpow_nonneg (hm_pos.le.trans hmz_mid) _)
            have hm_le : m ^ (-1 / 4 : ℝ) ≤ (|lp.d| / 2) ^ (-1 / (4 * lp.k)) := by
              have h1 : m ^ (-1 / 4 : ℝ) = (m ^ lp.k) ^ (-1 / (4 * lp.k)) := by
                rw [← Real.rpow_mul hm_pos.le]; congr 1; field_simp [lp.hk_pos.ne']
              rw [h1]
              exact Real.rpow_le_rpow_of_nonpos (div_pos hd_pos (by norm_num)) hmk_ge
                (div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg (by norm_num) lp.hk_pos.le))
            calc ∫ u in m..z_mid, u ^ (1 - lp.k)
                ≤ ∫ u in m..z_mid, u ^ (-5 / 4 : ℝ) := intervalIntegral.integral_mono_on hmz_mid
                    ((h1c.mono (Set.Icc_subset_Icc_right hz_mid_z)).intervalIntegrable_of_Icc hmz_mid)
                    (h54_c.intervalIntegrable_of_Icc hmz_mid) hle_54
              _ = 4 * m ^ (-1 / 4 : ℝ) - 4 * z_mid ^ (-1 / 4 : ℝ) := by linarith
              _ ≤ 4 * m ^ (-1 / 4 : ℝ) := by linarith
              _ ≤ 4 * (|lp.d| / 2) ^ (-1 / (4 * lp.k)) := by linarith
          have part2 : ∫ u in z_mid..z, u ^ (1 - lp.k) ≤ Z := by
            rcases eq_or_lt_of_le hz_mid_z with h_eq | hlt_z
            · rw [h_eq, intervalIntegral.integral_same]; linarith
            · have hz1 : 1 ≤ z_mid := by
                rcases le_or_gt 1 z with hz_ge | hz_lt
                · exact le_min hz_ge le_rfl
                · exfalso; have : z_mid = z := min_eq_left hz_lt.le; linarith
              have hle1 : ∀ u ∈ Set.Icc z_mid z, u ^ (1 - lp.k) ≤ 1 := fun u hu =>
                Real.rpow_le_one_of_one_le_of_nonpos (hz1.trans hu.1) (by linarith)
              calc ∫ u in z_mid..z, u ^ (1 - lp.k)
                  ≤ ∫ _ in z_mid..z, (1 : ℝ) := intervalIntegral.integral_mono_on hz_mid_z
                      ((h1c.mono (Set.Icc_subset_Icc_left hmz_mid)).intervalIntegrable_of_Icc hz_mid_z)
                      intervalIntegrable_const hle1
                _ = z - z_mid := by simp
                _ ≤ Z := by linarith [hzZ, hm_pos.trans_le hmz_mid]
          linarith
      have ht1_prod : |lp.A * lp.D| * (∫ u in m..z, u ^ (1 - lp.k)) ≤ 9 * Z * |lp.d| ^ (1 / 2 : ℝ) := by
        have h1 : |lp.d| * (|lp.d| / 2) ^ (-1 / (4 * lp.k)) ≤ 2 * |lp.d| ^ (1 / 2 : ℝ) := by
          have hexp : (-1 / 4 : ℝ) ≤ -1 / (4 * lp.k) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            linarith [hk_lo]
          have hpow1 : (|lp.d| / 2) ^ (-1 / (4 * lp.k)) ≤ (|lp.d| / 2) ^ (-1 / 4 : ℝ) := by
            have hd2_le1 : |lp.d| / 2 ≤ 1 := by linarith
            exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hd2_le1 hexp
          have hpow2 : (|lp.d| / 2) ^ (-1 / 4 : ℝ) = 2 ^ (1 / 4 : ℝ) * |lp.d| ^ (-1 / 4 : ℝ) := by
            rw [div_eq_mul_inv, Real.mul_rpow hd_pos.le (by norm_num), Real.inv_rpow (by norm_num),
              ← Real.rpow_neg (by norm_num), show -((-1 : ℝ) / 4) = 1 / 4 by norm_num, mul_comm]
          have h2_le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
          have h34 : |lp.d| * |lp.d| ^ (-1 / 4 : ℝ) = |lp.d| ^ (3 / 4 : ℝ) := by
            nth_rw 1 [← Real.rpow_one |lp.d|]
            rw [← Real.rpow_add hd_pos]
            norm_num
          have hd34_12 : |lp.d| ^ (3 / 4 : ℝ) ≤ |lp.d| ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 (by norm_num)
          calc |lp.d| * (|lp.d| / 2) ^ (-1 / (4 * lp.k))
              ≤ |lp.d| * (2 ^ (1 / 4 : ℝ) * |lp.d| ^ (-1 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_left (hpow1.trans hpow2.le) hd_pos.le
            _ = 2 ^ (1 / 4 : ℝ) * (|lp.d| * |lp.d| ^ (-1 / 4 : ℝ)) := by ring
            _ ≤ 2 * |lp.d| ^ (1 / 2 : ℝ) := by rw [h34]; exact mul_le_mul h2_le hd34_12 (by positivity) (by norm_num)
        have h_int_nn : 0 ≤ ∫ u in m..z, u ^ (1 - lp.k) :=
          intervalIntegral.integral_nonneg hmz fun u hu => Real.rpow_nonneg (hm_pos.trans_le hu.1).le _
        have hd_le_sqrt : |lp.d| ≤ |lp.d| ^ (1 / 2 : ℝ) := by
          nth_rw 1 [← Real.rpow_one |lp.d|]
          exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
        calc |lp.A * lp.D| * (∫ u in m..z, u ^ (1 - lp.k))
            ≤ |lp.d| * (4 * (|lp.d| / 2) ^ (-1 / (4 * lp.k)) + Z) :=
              mul_le_mul hAD_le ht1_int h_int_nn hd_pos.le
          _ = 4 * (|lp.d| * (|lp.d| / 2) ^ (-1 / (4 * lp.k))) + |lp.d| * Z := by ring
          _ ≤ 8 * |lp.d| ^ (1 / 2 : ℝ) + Z * |lp.d| ^ (1 / 2 : ℝ) := by
              have h4 : 4 * (|lp.d| * (|lp.d| / 2) ^ (-1 / (4 * lp.k))) ≤ 8 * |lp.d| ^ (1 / 2 : ℝ) := by linarith
              have hZ_d : |lp.d| * Z ≤ Z * |lp.d| ^ (1 / 2 : ℝ) := by
                rw [mul_comm Z]
                exact mul_le_mul_of_nonneg_right hd_le_sqrt (by linarith [hZ])
              linarith
          _ ≤ 9 * Z * |lp.d| ^ (1 / 2 : ℝ) := by
              have h_le8 : 8 * |lp.d| ^ (1 / 2 : ℝ) ≤ 8 * Z * |lp.d| ^ (1 / 2 : ℝ) := by
                have h_sq_nn : 0 ≤ |lp.d| ^ (1 / 2 : ℝ) := by positivity
                calc 8 * |lp.d| ^ (1 / 2 : ℝ) = (8 * 1) * |lp.d| ^ (1 / 2 : ℝ) := by ring
                  _ ≤ (8 * Z) * |lp.d| ^ (1 / 2 : ℝ) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ (by norm_num)) h_sq_nn
                  _ = 8 * Z * |lp.d| ^ (1 / 2 : ℝ) := by ring
              linarith
      have ht2_int : lp.D ^ 2 * (∫ u in m..z, u ^ (1 - 2 * lp.k)) ≤ 4 * |lp.d| ^ (1 / 2 : ℝ) := by
        have h2c : ContinuousOn (fun u : ℝ => u ^ (1 - 2 * lp.k)) (Set.Icc m z) :=
          ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (hm_pos.trans_le hu.1).ne'
        have hk2_ne : 2 - 2 * lp.k ≠ 0 := by linarith
        have hftc : ∫ u in m..z, u ^ (1 - 2 * lp.k) =
            (z ^ (2 - 2 * lp.k) - m ^ (2 - 2 * lp.k)) / (2 - 2 * lp.k) := by
          have hd : ∀ u ∈ Set.uIcc m z,
              HasDerivAt (fun x : ℝ => x ^ (2 - 2 * lp.k) / (2 - 2 * lp.k)) (u ^ (1 - 2 * lp.k)) u := fun u hu => by
            rw [Set.uIcc_of_le hmz] at hu
            have := (Real.hasDerivAt_rpow_const (Or.inl (hm_pos.trans_le hu.1).ne') :
              HasDerivAt (fun x : ℝ => x ^ (2 - 2 * lp.k)) ((2 - 2 * lp.k) * u ^ (2 - 2 * lp.k - 1)) u).div_const (2 - 2 * lp.k)
            convert this using 1
            have hk1_ne : 1 - lp.k ≠ 0 := by linarith
            rw [show (2 - 2 * lp.k) - 1 = 1 - 2 * lp.k by ring]
            field_simp [hk2_ne, hk1_ne]
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h2c.intervalIntegrable_of_Icc hmz)).trans (sub_div _ _ _).symm
        have hneg_denom : 0 < 2 * lp.k - 2 := by linarith
        have hz_pos_2 : 0 ≤ z ^ (2 - 2 * lp.k) := Real.rpow_nonneg (hm_pos.trans_le hmz).le _
        have hint_le : ∫ u in m..z, u ^ (1 - 2 * lp.k) ≤ m ^ (2 - 2 * lp.k) / (2 * lp.k - 2) := by
          rw [hftc, show (z ^ (2 - 2 * lp.k) - m ^ (2 - 2 * lp.k)) / (2 - 2 * lp.k) =
            (m ^ (2 - 2 * lp.k) - z ^ (2 - 2 * lp.k)) / (2 * lp.k - 2) by
              rw [show (2 - 2 * lp.k : ℝ) = -(2 * lp.k - 2) by ring, div_neg]; ring]
          exact div_le_div_of_nonneg_right (by linarith) hneg_denom.le
        have hm_pow : m ^ (2 - 2 * lp.k) ≤ (|lp.d| / 2) ^ ((2 - 2 * lp.k) / lp.k) := by
          have h1 : m ^ (2 - 2 * lp.k) = (m ^ lp.k) ^ ((2 - 2 * lp.k) / lp.k) := by
            rw [← Real.rpow_mul hm_pos.le]; congr 1; field_simp [lp.hk_pos.ne']
          rw [h1]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hmk_ge
            (div_nonpos_of_nonpos_of_nonneg (by linarith) lp.hk_pos.le)
        have h2k_ge : (3 / 2 : ℝ) ≤ 2 * lp.k - 2 := by linarith
        have hd_pow : |lp.d| ^ 2 * (|lp.d| / 2) ^ ((2 - 2 * lp.k) / lp.k) ≤ 4 * |lp.d| ^ (1 / 2 : ℝ) := by
          rw [div_eq_mul_inv, Real.mul_rpow hd_pos.le (by norm_num), Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num)]
          have h2e : -(2 - 2 * lp.k) / lp.k ≤ 2 := by
            rw [div_le_iff₀ lp.hk_pos]; linarith
          have h2_le4 : (2 : ℝ) ^ (-(2 - 2 * lp.k) / lp.k) ≤ 4 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2e).trans (by norm_num)
          have hcomb : |lp.d| ^ 2 * |lp.d| ^ ((2 - 2 * lp.k) / lp.k) = |lp.d| ^ (2 / lp.k) := by
            conv_lhs => rw [← Real.rpow_natCast |lp.d| 2, ← Real.rpow_add hd_pos]
            congr 1; field_simp [lp.hk_pos.ne']; ring
          have h2k_exp : (1 / 2 : ℝ) ≤ 2 / lp.k := by rw [le_div_iff₀ lp.hk_pos]; linarith
          have hdk_le : |lp.d| ^ (2 / lp.k) ≤ |lp.d| ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 h2k_exp
          rw [show (-( (2 - 2 * lp.k) / lp.k)) = -(2 - 2 * lp.k) / lp.k by ring]
          calc |lp.d| ^ 2 * (|lp.d| ^ ((2 - 2 * lp.k) / lp.k) * 2 ^ (-(2 - 2 * lp.k) / lp.k))
              = 2 ^ (-(2 - 2 * lp.k) / lp.k) * (|lp.d| ^ 2 * |lp.d| ^ ((2 - 2 * lp.k) / lp.k)) := by ring
            _ ≤ 4 * |lp.d| ^ (1 / 2 : ℝ) := by rw [hcomb]; exact mul_le_mul h2_le4 hdk_le (by positivity) (by norm_num)
        rw [hD2_eq, ← sq_abs lp.d]
        have h32 : 1 / (2 * lp.k - 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hneg_denom.le
        calc |lp.d| ^ 2 * (∫ u in m..z, u ^ (1 - 2 * lp.k))
            ≤ |lp.d| ^ 2 * (m ^ (2 - 2 * lp.k) / (2 * lp.k - 2)) :=
              mul_le_mul_of_nonneg_left hint_le (sq_nonneg _)
          _ ≤ |lp.d| ^ 2 * m ^ (2 - 2 * lp.k) :=
              mul_le_mul_of_nonneg_left (div_le_self (by positivity) (by linarith : 1 ≤ 2 * lp.k - 2)) (sq_nonneg _)
          _ ≤ |lp.d| ^ 2 * (|lp.d| / 2) ^ ((2 - 2 * lp.k) / lp.k) :=
              mul_le_mul_of_nonneg_left hm_pow (sq_nonneg _)
          _ ≤ 4 * |lp.d| ^ (1 / 2 : ℝ) := hd_pow
      rw [h_split_int]
      have h4_le : 4 * |lp.d| ^ (1 / 2 : ℝ) ≤ 4 * Z * |lp.d| ^ (1 / 2 : ℝ) := by
        have h_sq_nn : 0 ≤ |lp.d| ^ (1 / 2 : ℝ) := by positivity
        calc 4 * |lp.d| ^ (1 / 2 : ℝ) = (4 * 1) * |lp.d| ^ (1 / 2 : ℝ) := by ring
          _ ≤ (4 * Z) * |lp.d| ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ (by norm_num)) h_sq_nn
          _ = 4 * Z * |lp.d| ^ (1 / 2 : ℝ) := by ring
      have hz_d_nn : 0 ≤ Z * |lp.d| ^ (1 / 2 : ℝ) := by positivity
      linarith

/-- Unperturbed forcing factor `U₀(q)` matching `-deriv (wellV0 b₀ c₀ s c) q`. -/
noncomputable def wellU0 (b₀ c₀ s c : ℝ) (q : ℝ) : ℝ :=
  if s = -1 ∧ c₀ = 0 ∧ c < 0 then 2 * q - q ^ 2 else 1 + (s * b₀) * q + c₀ * q ^ 2

lemma hasDerivAt_wellV0 (b₀ c₀ s c q : ℝ) :
    HasDerivAt (wellV0 b₀ c₀ s c) (-(wellU0 b₀ c₀ s c q)) q := by
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · have h1 : wellV0 b₀ c₀ s c = fun x => -x ^ 2 + x ^ 3 / 3 := funext fun x => if_pos hdist
    rw [h1]
    have h2 := ((hasDerivAt_pow 2 q).neg).add ((hasDerivAt_pow 3 q).div_const 3)
    convert h2 using 1
    dsimp [wellU0]; rw [if_pos hdist]; ring
  · have h1 : wellV0 b₀ c₀ s c = fun x => -x * baseF (s * b₀) c₀ x := funext fun x => if_neg hdist
    rw [h1]
    have h2 := (hasDerivAt_x_mul_baseF (s * b₀) c₀ q).neg
    convert h2 using 1
    · ext x; dsimp only [Pi.neg_apply]; ring
    · simp [wellU0, hdist]

/-- Pointwise bound on the regular polynomial discrepancy in `F(u) - u * U₀(u^2)`. -/
private lemma lem_limits_stepA_reg_pt {b₀ c₀ s : ℝ} (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1)
    (isDist : Bool) {p : NormalParams} {hk : 0 < p.k}
    (h_cond : (s = -1 ∧ c₀ = 0 ∧ p.c < 0) ↔ isDist = true)
    {Z scale L_V ε_e ε_pow err_denom S_max r u : ℝ}
    (hZ_ge1 : 1 ≤ Z) (hscale : 4 ≤ scale) (hL_V : 0 < L_V) (hε_e : 0 < ε_e)
    (hS_max : 1 ≤ S_max) (herr_denom_eq : err_denom = 64 * scale * Z ^ 6 + 64 * Z ^ 3 * S_max + 64)
    (hr : 0 < r) (hr_err : r ≤ ε_e / err_denom)
    (hε_pow_bd : ε_pow ≤ ε_e / (32 * L_V + 32 * scale * Z ^ 2))
    (hrp : |u ^ p.k - u ^ 2| < ε_pow ∧ |u ^ (2 * p.k) - u ^ 4| < ε_pow)
    (hk_lt : |p.k - 2| < r) (hb_lt : |p.b - b₀| < r) (hc_lt : |p.c - c₀| < r)
    (hR_m1 : |(wellLienard c₀ s hs p hk).R - 1| ≤ 2 * r)
    (hR_le2 : |(wellLienard c₀ s hs p hk).R| ≤ 2)
    (hbs_le : |(wellLienard c₀ s hs p hk).b_s| ≤ scale)
    (hcs_le : |(wellLienard c₀ s hs p hk).c_s| ≤ scale)
    (hu_pos : 0 < u) (hu_Z : u ≤ Z) :
    |u * ((if isDist then (wellLienard c₀ s hs p hk).σ * (wellLienard c₀ s hs p hk).R
          else (wellLienard c₀ s hs p hk).σ * (wellLienard c₀ s hs p hk).R - 1) +
        ((wellLienard c₀ s hs p hk).b_s * u ^ p.k - (if isDist then 2 else s * b₀) * u ^ 2) +
        ((wellLienard c₀ s hs p hk).c_s * u ^ (2 * p.k) - (if isDist then -1 else c₀) * u ^ 4))| ≤ ε_e / (8 * Z) := by
  let lp := wellLienard c₀ s hs p hk
  have hZ_pos : 0 < Z := by positivity
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  have hscale_pos : 0 < scale := by positivity
  have hscale_ne : scale ≠ 0 := hscale_pos.ne'
  have hS_pos : 0 < S_max := by positivity
  have herr_denom_pos : 0 < err_denom := by rw [herr_denom_eq]; positivity
  have hlc : lp.c = p.c := rfl
  have hls : lp.s = s := rfl
  have hs_abs : |lp.s| = 1 := by rw [hls]; rcases hs with h1 | h1 <;> simp [h1]
  have h1 : |if isDist then lp.σ * lp.R else lp.σ * lp.R - 1| ≤ 2 * r := by
    split_ifs with hd_b
    · have hd_p := h_cond.2 hd_b
      have hσr : lp.σ < r := by rw [wellLienard_sigma_dist hd_p]; simpa [hd_p.2.1, abs_of_neg hd_p.2.2] using hc_lt
      rw [abs_mul, abs_of_pos lp.hσ_pos]
      calc lp.σ * |lp.R| ≤ r * 2 := mul_le_mul hσr.le hR_le2 (abs_nonneg _) hr.le
        _ = 2 * r := by ring
    · have hnd_p : ¬ (s = -1 ∧ c₀ = 0 ∧ p.c < 0) := fun h => hd_b (h_cond.1 h)
      rw [wellLienard_sigma_fin hnd_p, one_mul]; exact hR_m1
  have hu2_le : u ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ hu_pos.le hu_Z 2
  have hu4_le : u ^ 4 ≤ Z ^ 4 := pow_le_pow_left₀ hu_pos.le hu_Z 4
  have h2 : |lp.b_s * u ^ p.k - (if isDist then 2 else s * b₀) * u ^ 2| ≤ r * Z ^ 2 + scale * ε_pow := by
    have h_diff_b : |lp.b_s - (if isDist then 2 else s * b₀)| ≤ r := by
      split_ifs with hd_b
      · have hd_p := h_cond.2 hd_b
        have hb0_2 : b₀ = -2 := hc0_eq hd_p.2.1
        have hlb : lp.b = p.b := rfl
        have : lp.b_s - 2 = -(p.b - b₀) := by dsimp only [LienardParams.b_s]; rw [hls, hlb, hd_p.1, hb0_2]; ring
        rw [this, abs_neg]; exact hb_lt.le
      · have : lp.b_s - s * b₀ = lp.s * (p.b - b₀) := by
          dsimp only [LienardParams.b_s]; rw [hls, show lp.b = p.b from rfl]; ring
        rw [this, abs_mul, hs_abs, one_mul]; exact hb_lt.le
    have htri := abs_add_le (lp.b_s * (u ^ p.k - u ^ 2)) ((lp.b_s - (if isDist then 2 else s * b₀)) * u ^ 2)
    have heq : lp.b_s * u ^ p.k - (if isDist then 2 else s * b₀) * u ^ 2 =
        lp.b_s * (u ^ p.k - u ^ 2) + (lp.b_s - (if isDist then 2 else s * b₀)) * u ^ 2 := by ring
    rw [heq]; refine htri.trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u)]
    calc |lp.b_s| * |u ^ p.k - u ^ 2| + |lp.b_s - if isDist then 2 else s * b₀| * u ^ 2
        ≤ scale * ε_pow + r * Z ^ 2 := add_le_add
            (mul_le_mul hbs_le hrp.1.le (abs_nonneg _) (by positivity))
            (mul_le_mul h_diff_b hu2_le (sq_nonneg _) hr.le)
      _ = r * Z ^ 2 + scale * ε_pow := by ring
  have h3 : |lp.c_s * u ^ (2 * p.k) - (if isDist then -1 else c₀) * u ^ 4| ≤ r * Z ^ 4 + scale * ε_pow := by
    have h_diff_c : |lp.c_s - (if isDist then -1 else c₀)| ≤ r := by
      split_ifs with hd_b
      · have hd_p := h_cond.2 hd_b
        have : lp.c_s = -1 := by
          dsimp only [LienardParams.c_s]; rw [wellLienard_sigma_dist hd_p, hlc, div_neg, div_self hd_p.2.2.ne]
        rw [this, sub_self, abs_zero]; exact hr.le
      · have hnd_p : ¬ (s = -1 ∧ c₀ = 0 ∧ p.c < 0) := fun h => hd_b (h_cond.1 h)
        have hσ1 : lp.σ = 1 := wellLienard_sigma_fin hnd_p
        dsimp only [LienardParams.c_s]; rw [hσ1, div_one]; exact hc_lt.le
    have htri := abs_add_le (lp.c_s * (u ^ (2 * p.k) - u ^ 4)) ((lp.c_s - (if isDist then -1 else c₀)) * u ^ 4)
    have heq : lp.c_s * u ^ (2 * p.k) - (if isDist then -1 else c₀) * u ^ 4 =
        lp.c_s * (u ^ (2 * p.k) - u ^ 4) + (lp.c_s - (if isDist then -1 else c₀)) * u ^ 4 := by ring
    rw [heq]; refine htri.trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu_pos.le 4)]
    calc |lp.c_s| * |u ^ (2 * p.k) - u ^ 4| + |lp.c_s - if isDist then -1 else c₀| * u ^ 4
        ≤ scale * ε_pow + r * Z ^ 4 := add_le_add
            (mul_le_mul hcs_le hrp.2.le (abs_nonneg _) (by positivity))
            (mul_le_mul h_diff_c hu4_le (pow_nonneg hu_pos.le 4) hr.le)
      _ = r * Z ^ 4 + scale * ε_pow := by ring
  have h_sum_bds : |if isDist then lp.σ * lp.R else lp.σ * lp.R - 1| +
      |lp.b_s * u ^ p.k - (if isDist then 2 else s * b₀) * u ^ 2| +
      |lp.c_s * u ^ (2 * p.k) - (if isDist then -1 else c₀) * u ^ 4| ≤
      2 * r + (r * Z ^ 2 + scale * ε_pow) + (r * Z ^ 4 + scale * ε_pow) := by linarith only [h1, h2, h3]
  have h_r_part : 2 * r + r * Z ^ 2 + r * Z ^ 4 ≤ ε_e / (16 * Z ^ 2) := by
    have h1d : 2 + Z ^ 2 + Z ^ 4 ≤ 4 * Z ^ 4 := by
      have h1_z4 : 1 ≤ Z ^ 4 := one_le_pow₀ hZ_ge1
      have hz2_4 : Z ^ 2 ≤ Z ^ 4 := pow_le_pow_right₀ hZ_ge1 (by norm_num)
      linarith only [h1_z4, hz2_4]
    have h2d : (4 * Z ^ 4) * (16 * Z ^ 2) ≤ err_denom := by
      rw [herr_denom_eq]
      have h6 : 64 * Z ^ 6 ≤ 64 * scale * Z ^ 6 :=
        mul_le_mul_of_nonneg_right (by linarith only [hscale]) (by positivity)
      linarith only [h6, show 0 ≤ 64 * Z ^ 3 * S_max + 64 by positivity]
    calc 2 * r + r * Z ^ 2 + r * Z ^ 4 = r * (2 + Z ^ 2 + Z ^ 4) := by ring
      _ ≤ (ε_e / err_denom) * (4 * Z ^ 4) := mul_le_mul hr_err h1d (by positivity) (by positivity)
      _ ≤ (ε_e / ((4 * Z ^ 4) * (16 * Z ^ 2))) * (4 * Z ^ 4) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hε_e.le (by positivity) h2d) (by positivity)
      _ = ε_e / (16 * Z ^ 2) := by field_simp [hZ_ne]; try ring
  have h_pow_part : 2 * scale * ε_pow ≤ ε_e / (16 * Z ^ 2) := by
    have hden : 32 * scale * Z ^ 2 ≤ 32 * L_V + 32 * scale * Z ^ 2 := by linarith only [hL_V]
    calc 2 * scale * ε_pow
        ≤ 2 * scale * (ε_e / (32 * L_V + 32 * scale * Z ^ 2)) := mul_le_mul_of_nonneg_left hε_pow_bd (by positivity)
      _ ≤ 2 * scale * (ε_e / (32 * scale * Z ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hε_e.le (by positivity) hden) (by positivity)
      _ = ε_e / (16 * Z ^ 2) := by field_simp [hscale_ne, hZ_ne]; try ring
  have h_pt_abs : |(if isDist then lp.σ * lp.R else lp.σ * lp.R - 1) +
      (lp.b_s * u ^ p.k - (if isDist then 2 else s * b₀) * u ^ 2) +
      (lp.c_s * u ^ (2 * p.k) - (if isDist then -1 else c₀) * u ^ 4)| ≤
      2 * r + (r * Z ^ 2 + scale * ε_pow) + (r * Z ^ 4 + scale * ε_pow) := by
    have t12 := abs_add_le (if isDist then lp.σ * lp.R else lp.σ * lp.R - 1)
      (lp.b_s * u ^ p.k - (if isDist then 2 else s * b₀) * u ^ 2)
    have t123 := abs_add_le ((if isDist then lp.σ * lp.R else lp.σ * lp.R - 1) +
      (lp.b_s * u ^ p.k - (if isDist then 2 else s * b₀) * u ^ 2))
      (lp.c_s * u ^ (2 * p.k) - (if isDist then -1 else c₀) * u ^ 4)
    linarith only [t12, t123, h_sum_bds]
  have h_half_sum : ε_e / (16 * Z ^ 2) + ε_e / (16 * Z ^ 2) = ε_e / (8 * Z ^ 2) := by
    field_simp [hZ_ne]; try ring
  have h_rhs : 2 * r + (r * Z ^ 2 + scale * ε_pow) + (r * Z ^ 4 + scale * ε_pow) ≤ ε_e / (8 * Z ^ 2) := by
    linarith only [h_r_part, h_pow_part, h_half_sum]
  have h_abs_u : |u| ≤ Z := by rw [abs_of_pos hu_pos]; exact hu_Z
  calc |u * ((if isDist then lp.σ * lp.R else lp.σ * lp.R - 1) +
        (lp.b_s * u ^ p.k - (if isDist then 2 else s * b₀) * u ^ 2) +
        (lp.c_s * u ^ (2 * p.k) - (if isDist then -1 else c₀) * u ^ 4))|
      = |u| * |(if isDist then lp.σ * lp.R else lp.σ * lp.R - 1) +
        (lp.b_s * u ^ p.k - (if isDist then 2 else s * b₀) * u ^ 2) +
        (lp.c_s * u ^ (2 * p.k) - (if isDist then -1 else c₀) * u ^ 4)| := abs_mul _ _
    _ ≤ Z * (2 * r + (r * Z ^ 2 + scale * ε_pow) + (r * Z ^ 4 + scale * ε_pow)) :=
        mul_le_mul h_abs_u h_pt_abs (abs_nonneg _) hZ_pos.le
    _ ≤ Z * (ε_e / (8 * Z ^ 2)) := mul_le_mul_of_nonneg_left h_rhs hZ_pos.le
    _ = ε_e / (8 * Z) := by field_simp [hZ_ne]; try ring

private lemma lem_limits_stepA_U0_pt {b₀ c₀ s : ℝ} (hs_abs : |s| = 1) (isDist : Bool)
    (U₀ : ℝ → ℝ) {Z scale U_reg_max u : ℝ} (hZ_ge1 : 1 ≤ Z)
    (hscale_eq : scale = |b₀| + |c₀| + 4) (hUreg_eq : U_reg_max = 2 * scale * (1 + Z ^ 4) + 6)
    (hU0_eq_fn : U₀ (u ^ 2) = (if isDist then 0 else 1) + (if isDist then 2 else s * b₀) * u ^ 2 +
      (if isDist then -1 else c₀) * u ^ 4)
    (hu_nn : 0 ≤ u) (hu_Z : u ≤ Z) :
    |u * U₀ (u ^ 2)| ≤ Z * U_reg_max := by
  have hZ_pos : 0 < Z := by linarith only [hZ_ge1]
  have hscale_nn : 0 ≤ scale := by rw [hscale_eq]; linarith only [abs_nonneg b₀, abs_nonneg c₀]
  have hu2_4 : u ^ 2 ≤ Z ^ 4 :=
    (pow_le_pow_left₀ hu_nn hu_Z 2).trans (pow_le_pow_right₀ hZ_ge1 (by norm_num))
  have hu4_le : u ^ 4 ≤ Z ^ 4 := pow_le_pow_left₀ hu_nn hu_Z 4
  have hdist : 2 * scale * (1 + Z ^ 4) + 6 = 1 + scale * Z ^ 4 + scale * Z ^ 4 + (2 * scale + 5) := by ring
  have hU0_le : |U₀ (u ^ 2)| ≤ U_reg_max := by
    rw [hUreg_eq]
    cases isDist <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hU0_eq_fn
    · have hb : |s * b₀| ≤ scale := by
        rw [hscale_eq, abs_mul, hs_abs, one_mul]; linarith only [abs_nonneg c₀]
      have hc : |c₀| ≤ scale := by rw [hscale_eq]; linarith only [abs_nonneg b₀]
      have t2 : |s * b₀ * u ^ 2| ≤ scale * Z ^ 4 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg u)]; exact mul_le_mul hb hu2_4 (sq_nonneg _) hscale_nn
      have t3 : |c₀ * u ^ 4| ≤ scale * Z ^ 4 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hu_nn 4)]; exact mul_le_mul hc hu4_le (pow_nonneg hu_nn 4) hscale_nn
      rw [hU0_eq_fn]
      have h1 : |1 + s * b₀ * u ^ 2 + c₀ * u ^ 4| ≤ |1 + s * b₀ * u ^ 2| + |c₀ * u ^ 4| := abs_add_le _ _
      have h2 : |1 + s * b₀ * u ^ 2| ≤ |(1 : ℝ)| + |s * b₀ * u ^ 2| := abs_add_le _ _
      rw [abs_one] at h2
      linarith only [h1, h2, t2, t3, hdist, hscale_nn]
    · have hb : |(2 : ℝ)| ≤ scale := by rw [hscale_eq]; norm_num; linarith only [abs_nonneg b₀, abs_nonneg c₀]
      have hc : |(-1 : ℝ)| ≤ scale := by rw [hscale_eq]; norm_num; linarith only [abs_nonneg b₀, abs_nonneg c₀]
      have t2 : |2 * u ^ 2| ≤ scale * Z ^ 4 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg u)]; exact mul_le_mul hb hu2_4 (sq_nonneg _) hscale_nn
      have t3 : |-1 * u ^ 4| ≤ scale * Z ^ 4 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hu_nn 4)]; exact mul_le_mul hc hu4_le (pow_nonneg hu_nn 4) hscale_nn
      rw [hU0_eq_fn]
      have h1 : |0 + 2 * u ^ 2 + -1 * u ^ 4| ≤ |0 + 2 * u ^ 2| + |-1 * u ^ 4| := abs_add_le _ _
      have h2 : |0 + 2 * u ^ 2| ≤ |(0 : ℝ)| + |2 * u ^ 2| := abs_add_le _ _
      rw [abs_zero] at h2
      linarith only [h1, h2, t2, t3, hdist, hscale_nn]
  rw [abs_mul, abs_of_nonneg hu_nn]
  exact mul_le_mul hu_Z hU0_le (abs_nonneg _) hZ_pos.le

/-- Step A helper for `lem_limits_of_model`: uniform `L¹` and difference bounds for `lp.F`. -/
private lemma lem_limits_stepA_F_err {b₀ c₀ s : ℝ} (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1)
    (isDist : Bool) (U₀ : ℝ → ℝ) (hU₀_cont : Continuous U₀)
    {p : NormalParams} {hk : 0 < p.k} (wr : WellRootData (wellLienard c₀ s hs p hk))
    {Γ : Set (ℝ × ℝ)} (so : SingleOval (wellLienard c₀ s hs p hk) wr Γ)
    (h_cond : (s = -1 ∧ c₀ = 0 ∧ p.c < 0) ↔ isDist = true) (hU₀_eq : wellU0 b₀ c₀ s p.c = U₀)
    {Z scale L_V ε_e ε_pow err_denom U_reg_max F_int_max S_max δ_k r : ℝ}
    (hZ_ge1 : 1 ≤ Z) (hscale_eq : scale = |b₀| + |c₀| + 4) (hL_V : 0 < L_V) (hε_e : 0 < ε_e) (hε_e1 : ε_e ≤ 1)
    (hS_max : 1 ≤ S_max) (herr_denom_eq : err_denom = 64 * scale * Z ^ 6 + 64 * Z ^ 3 * S_max + 64)
    (hUreg_eq : U_reg_max = 2 * scale * (1 + Z ^ 4) + 6)
    (hFint_eq : F_int_max = Z ^ 2 * U_reg_max + 1)
    (hr : 0 < r) (hr1 : r ≤ 1 / 64) (hr_err : r ≤ ε_e / err_denom) (hr_sqrt : r ≤ (ε_e / (200 * Z)) ^ 2)
    (hε_pow_bd : ε_pow ≤ ε_e / (32 * L_V + 32 * scale * Z ^ 2))
    (hrpow : ∀ k u, |k - 2| < δ_k → u ∈ Set.Icc 0 Z → |u ^ k - u ^ 2| < ε_pow ∧ |u ^ (2 * k) - u ^ 4| < ε_pow)
    (hk_bounds : 7 / 4 ≤ p.k ∧ p.k ≤ 9 / 4) (hk_lt : |p.k - 2| < r) (hk_lt_dk : |p.k - 2| < δ_k)
    (hb_lt : |p.b - b₀| < r) (hc_lt : |p.c - c₀| < r) (hd_lt : |p.d| < r) (hα_lt : |p.α| < r)
    (hR_m1 : |(wellLienard c₀ s hs p hk).R - 1| ≤ 2 * r)
    (hR_le2 : |(wellLienard c₀ s hs p hk).R| ≤ 2)
    (hbs_le : |(wellLienard c₀ s hs p hk).b_s| ≤ scale)
    (hcs_le : |(wellLienard c₀ s hs p hk).c_s| ≤ scale)
    (hδ_le1 : (wellLienard c₀ s hs p hk).δ ≤ 1)
    {z : ℝ} (hz_mn : z ∈ Set.Icc so.m so.n) (hz_Z : z ≤ Z) :
    |∫ u in so.m..z, ((wellLienard c₀ s hs p hk).F u - u * U₀ (u ^ 2))| ≤ ε_e / 4 ∧
    ∫ u in so.m..z, |(wellLienard c₀ s hs p hk).F u| ≤ F_int_max := by
  let lp := wellLienard c₀ s hs p hk
  have hscale : 4 ≤ scale := by rw [hscale_eq]; linarith only [abs_nonneg b₀, abs_nonneg c₀]
  have hZ_pos : 0 < Z := by positivity
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  have hscale_pos : 0 < scale := by positivity
  have hS_pos : 0 < S_max := by positivity
  have herr_denom_pos : 0 < err_denom := by rw [herr_denom_eq]; positivity
  have hlc : lp.c = p.c := rfl
  have hls : lp.s = s := rfl
  have hs_abs : |s| = 1 := by rcases hs with h1 | h1 <;> simp [h1]
  have hcont_F : ContinuousOn lp.F (Set.Icc so.m z) :=
    so.F_G_continuousOn.1.mono (Set.Icc_subset_Icc_right hz_mn.2)
  have hcont_U0 : ContinuousOn (fun u => u * U₀ (u ^ 2)) (Set.Icc so.m z) :=
    continuousOn_id.mul (hU₀_cont.comp (continuous_pow 2)).continuousOn
  have hU0_eq_fn : ∀ u : ℝ, U₀ (u ^ 2) =
      (if isDist then 0 else 1) + (if isDist then 2 else s * b₀) * u ^ 2 +
      (if isDist then -1 else c₀) * u ^ 4 := fun u => by
    rw [← hU₀_eq]; dsimp only [wellU0]
    by_cases hds : isDist = true
    · rw [if_pos (h_cond.2 hds)]; simp only [hds, ite_true]; ring
    · rw [if_neg (fun h => hds (h_cond.1 h))]; simp only [hds, Bool.false_eq_true, ite_false]; ring
  have h_diff_eq : ∀ u ∈ Set.Icc so.m z,
      lp.F u - u * U₀ (u ^ 2) =
      u * ((if isDist then lp.σ * lp.R else lp.σ * lp.R - 1) +
        (lp.b_s * u ^ lp.k - (if isDist then 2 else s * b₀) * u ^ 2) +
        (lp.c_s * u ^ (2 * lp.k) - (if isDist then -1 else c₀) * u ^ 4)) -
      u * (lp.A * lp.D / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k)) := fun u hu => by
    have hu_pos : 0 < u := so.hm_pos.trans_le hu.1
    have h2k : u ^ (2 * lp.k) = (u ^ lp.k) ^ 2 := by
      rw [mul_comm, Real.rpow_mul hu_pos.le, Real.rpow_two]
    dsimp only [LienardParams.F, LienardParams.U]
    rw [hU0_eq_fn u, h2k]
    by_cases hds : isDist = true <;> simp only [hds, ite_true, Bool.false_eq_true, ite_false] <;> ring
  have h_sing := singular_F_integral_bound lp (fun hd => (wr.hL_lo hd).le) hk_bounds.1 hk_bounds.2 hZ_ge1
    so.hm_pos so.hmk_gt_L hz_mn.1 hz_Z (hα_lt.le.trans (hr1.trans (by norm_num)))
    (hd_lt.le.trans (hr1.trans (by norm_num))) hδ_le1
  have h_sing_lt : (if lp.σ < 1 then 5 * Z ^ 2 * lp.σ else 16 * Z * |lp.d| ^ (1 / 2 : ℝ)) ≤ ε_e / 8 := by
    split_ifs with hsig
    · have hdist_t : isDist = true := by
        by_contra hnt
        have hσ1 := @wellLienard_sigma_fin c₀ s hs p hk (fun h => hnt (h_cond.1 h))
        linarith only [hsig, hσ1]
      have hd_p := h_cond.2 hdist_t
      have hσr : lp.σ < r := by
        rw [wellLienard_sigma_dist hd_p]; simpa [hd_p.2.1, abs_of_neg hd_p.2.2] using hc_lt
      have herr_z : 40 * Z ^ 2 ≤ err_denom := by
        have hZ2_6 : 40 * Z ^ 2 ≤ 64 * scale * Z ^ 6 := by
          have hZ2_4 : Z ^ 2 ≤ Z ^ 6 := by
            calc Z ^ 2 = Z ^ 2 * 1 := by ring
              _ ≤ Z ^ 2 * Z ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ hZ_ge1) (sq_nonneg _)
              _ = Z ^ 6 := by ring
          calc 40 * Z ^ 2 ≤ 64 * 4 * Z ^ 2 := by linarith only [sq_nonneg Z]
            _ ≤ 64 * scale * Z ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by norm_num)) (sq_nonneg Z)
            _ ≤ 64 * scale * Z ^ 6 := mul_le_mul_of_nonneg_left hZ2_4 (by positivity)
        rw [herr_denom_eq]; linarith only [hZ2_6, show 0 ≤ 64 * Z ^ 3 * S_max + 64 by positivity]
      calc 5 * Z ^ 2 * lp.σ ≤ 5 * Z ^ 2 * r := mul_le_mul_of_nonneg_left hσr.le (by positivity)
        _ ≤ 5 * Z ^ 2 * (ε_e / err_denom) := mul_le_mul_of_nonneg_left hr_err (by positivity)
        _ ≤ 5 * Z ^ 2 * (ε_e / (40 * Z ^ 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hε_e.le (by positivity) herr_z) (by positivity)
        _ = ε_e / 8 := by field_simp [hZ_ne]; try ring
    · have hd_sqrt : |lp.d| ^ (1 / 2 : ℝ) ≤ ε_e / (200 * Z) := by
        have h1 : |lp.d| ≤ (ε_e / (200 * Z)) ^ 2 := hd_lt.le.trans hr_sqrt
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_iff.2 ⟨by positivity, h1⟩
      calc 16 * Z * |lp.d| ^ (1 / 2 : ℝ) ≤ 16 * Z * (ε_e / (200 * Z)) := mul_le_mul_of_nonneg_left hd_sqrt (by positivity)
        _ = 16 / 200 * ε_e := by field_simp [hZ_ne]; try ring
        _ ≤ ε_e / 8 := by linarith only [hε_e]
  have h_reg_pt : ∀ u ∈ Set.Icc so.m z,
      |u * ((if isDist then lp.σ * lp.R else lp.σ * lp.R - 1) +
        (lp.b_s * u ^ lp.k - (if isDist then 2 else s * b₀) * u ^ 2) +
        (lp.c_s * u ^ (2 * lp.k) - (if isDist then -1 else c₀) * u ^ 4))| ≤ ε_e / (8 * Z) := fun u hu =>
    lem_limits_stepA_reg_pt hc0_eq hs isDist h_cond hZ_ge1 hscale hL_V hε_e hS_max herr_denom_eq
      hr hr_err hε_pow_bd (hrpow lp.k u hk_lt_dk ⟨(so.hm_pos.trans_le hu.1).le, hu.2.trans hz_Z⟩)
      hk_lt hb_lt hc_lt hR_m1 hR_le2 hbs_le hcs_le (so.hm_pos.trans_le hu.1) (hu.2.trans hz_Z)
  have h_reg_c : ContinuousOn (fun u => u * ((if isDist then lp.σ * lp.R else lp.σ * lp.R - 1) +
      (lp.b_s * u ^ lp.k - (if isDist then 2 else s * b₀) * u ^ 2) +
      (lp.c_s * u ^ (2 * lp.k) - (if isDist then -1 else c₀) * u ^ 4))) (Set.Icc so.m z) := by
    have hpos : ∀ u ∈ Set.Icc so.m z, u ≠ 0 := fun u hu => (so.hm_pos.trans_le hu.1).ne'
    have huk : ContinuousOn (fun u : ℝ => u ^ lp.k) (Set.Icc so.m z) :=
      ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (hpos u hu)
    have hu2k : ContinuousOn (fun u : ℝ => u ^ (2 * lp.k)) (Set.Icc so.m z) :=
      ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (hpos u hu)
    exact continuousOn_id.mul (((continuousOn_const.add
      ((continuousOn_const.mul huk).sub (continuousOn_const.mul (continuousOn_pow 2)))).add
      ((continuousOn_const.mul hu2k).sub (continuousOn_const.mul (continuousOn_pow 4)))))
  have h_sing_c : ContinuousOn (fun u => u * (lp.A * lp.D / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k))) (Set.Icc so.m z) := by
    have hpos : ∀ u ∈ Set.Icc so.m z, 0 < u := fun u hu => so.hm_pos.trans_le hu.1
    have huk : ContinuousOn (fun u : ℝ => u ^ lp.k) (Set.Icc so.m z) :=
      ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (hpos u hu).ne'
    have hu2k : ContinuousOn (fun u : ℝ => u ^ (2 * lp.k)) (Set.Icc so.m z) :=
      ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (hpos u hu).ne'
    exact continuousOn_id.mul
      ((continuousOn_const.div huk fun u hu => (Real.rpow_pos_of_pos (hpos u hu) _).ne').add
       (continuousOn_const.div hu2k fun u hu => (Real.rpow_pos_of_pos (hpos u hu) _).ne'))
  have hc_sing_abs : ContinuousOn (fun u => u * (|lp.A * lp.D| / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k)))
      (Set.Icc so.m z) := by
    have hpos : ∀ u ∈ Set.Icc so.m z, 0 < u := fun u hu => so.hm_pos.trans_le hu.1
    have huk : ContinuousOn (fun u : ℝ => u ^ lp.k) (Set.Icc so.m z) :=
      ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (hpos u hu).ne'
    have hu2k : ContinuousOn (fun u : ℝ => u ^ (2 * lp.k)) (Set.Icc so.m z) :=
      ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (hpos u hu).ne'
    exact continuousOn_id.mul
      ((continuousOn_const.div huk fun u hu => (Real.rpow_pos_of_pos (hpos u hu) _).ne').add
       (continuousOn_const.div hu2k fun u hu => (Real.rpow_pos_of_pos (hpos u hu) _).ne'))
  have h_abs_int : |∫ u in so.m..z, (lp.F u - u * U₀ (u ^ 2))| ≤ ε_e / 4 := by
    rw [intervalIntegral.integral_congr (Set.uIcc_of_le hz_mn.1 ▸ h_diff_eq),
      intervalIntegral.integral_sub (h_reg_c.intervalIntegrable_of_Icc hz_mn.1)
        (h_sing_c.intervalIntegrable_of_Icc hz_mn.1)]
    have hi1 : |∫ u in so.m..z, u * ((if isDist then lp.σ * lp.R else lp.σ * lp.R - 1) +
        (lp.b_s * u ^ lp.k - (if isDist then 2 else s * b₀) * u ^ 2) +
        (lp.c_s * u ^ (2 * lp.k) - (if isDist then -1 else c₀) * u ^ 4))| ≤ ε_e / 8 := by
      calc |∫ u in so.m..z, _| ≤ ∫ u in so.m..z, |u * ((if isDist then lp.σ * lp.R else lp.σ * lp.R - 1) +
            (lp.b_s * u ^ lp.k - (if isDist then 2 else s * b₀) * u ^ 2) +
            (lp.c_s * u ^ (2 * lp.k) - (if isDist then -1 else c₀) * u ^ 4))| :=
          intervalIntegral.abs_integral_le_integral_abs hz_mn.1
        _ ≤ ∫ _ in so.m..z, (ε_e / (8 * Z)) := intervalIntegral.integral_mono_on hz_mn.1
            (h_reg_c.abs.intervalIntegrable_of_Icc hz_mn.1) intervalIntegrable_const h_reg_pt
        _ = (z - so.m) * (ε_e / (8 * Z)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ Z * (ε_e / (8 * Z)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hz_Z, so.hm_pos]) (by positivity)
        _ = ε_e / 8 := by field_simp [hZ_ne]; try ring
    have hi2 : |∫ u in so.m..z, u * (lp.A * lp.D / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k))| ≤ ε_e / 8 := by
      have h_abs_eq : ∀ u ∈ Set.Icc so.m z,
          |u * (lp.A * lp.D / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k))| ≤
          u * (|lp.A * lp.D| / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k)) := fun u hu => by
        have hu_pos : 0 < u := so.hm_pos.trans_le hu.1
        rw [abs_mul, abs_of_pos hu_pos]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hu_pos.le
        rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hu_pos _), abs_div,
          abs_of_nonneg (sq_nonneg lp.D), abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
      calc |∫ u in so.m..z, _|
          ≤ ∫ u in so.m..z, |u * (lp.A * lp.D / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k))| :=
              intervalIntegral.abs_integral_le_integral_abs hz_mn.1
        _ ≤ ∫ u in so.m..z, u * (|lp.A * lp.D| / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k)) :=
              intervalIntegral.integral_mono_on hz_mn.1 (h_sing_c.abs.intervalIntegrable_of_Icc hz_mn.1)
                (hc_sing_abs.intervalIntegrable_of_Icc hz_mn.1) h_abs_eq
        _ ≤ ε_e / 8 := h_sing.trans h_sing_lt
    exact (abs_sub _ _).trans (by linarith only [hi1, hi2])
  have hF_abs_int : ∫ u in so.m..z, |lp.F u| ≤ F_int_max := by
    have hU0_pt : ∀ u ∈ Set.Icc so.m z, |u * U₀ (u ^ 2)| ≤ Z * U_reg_max := fun u hu =>
      lem_limits_stepA_U0_pt hs_abs isDist U₀ hZ_ge1 hscale_eq hUreg_eq (hU0_eq_fn u)
        (so.hm_pos.trans_le hu.1).le (hu.2.trans hz_Z)
    have h_diff_int_abs : ∫ u in so.m..z, |lp.F u - u * U₀ (u ^ 2)| ≤ 1 := by
      have h_abs_eq_int : ∫ u in so.m..z, |lp.F u - u * U₀ (u ^ 2)| =
          ∫ u in so.m..z, |u * ((if isDist then lp.σ * lp.R else lp.σ * lp.R - 1) +
            (lp.b_s * u ^ lp.k - (if isDist then 2 else s * b₀) * u ^ 2) +
            (lp.c_s * u ^ (2 * lp.k) - (if isDist then -1 else c₀) * u ^ 4)) -
          u * (lp.A * lp.D / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k))| :=
        intervalIntegral.integral_congr fun u hu => congrArg abs (h_diff_eq u (Set.uIcc_of_le hz_mn.1 ▸ hu))
      rw [h_abs_eq_int]
      have h_tri_d : ∀ u ∈ Set.Icc so.m z,
          |u * ((if isDist then lp.σ * lp.R else lp.σ * lp.R - 1) +
            (lp.b_s * u ^ lp.k - (if isDist then 2 else s * b₀) * u ^ 2) +
            (lp.c_s * u ^ (2 * lp.k) - (if isDist then -1 else c₀) * u ^ 4)) -
          u * (lp.A * lp.D / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k))| ≤
          ε_e / (8 * Z) + u * (|lp.A * lp.D| / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k)) := fun u hu => by
        have hu_pos : 0 < u := so.hm_pos.trans_le hu.1
        have h1 := abs_sub (u * ((if isDist then lp.σ * lp.R else lp.σ * lp.R - 1) +
          (lp.b_s * u ^ lp.k - (if isDist then 2 else s * b₀) * u ^ 2) +
          (lp.c_s * u ^ (2 * lp.k) - (if isDist then -1 else c₀) * u ^ 4)))
          (u * (lp.A * lp.D / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k)))
        have h2 : |u * (lp.A * lp.D / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k))| ≤
            u * (|lp.A * lp.D| / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k)) := by
          rw [abs_mul, abs_of_pos hu_pos]
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hu_pos.le
          rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hu_pos _), abs_div,
            abs_of_nonneg (sq_nonneg lp.D), abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
        linarith only [h_reg_pt u hu, h1, h2]
      have hc_abs : ContinuousOn (fun u => ε_e / (8 * Z) + u * (|lp.A * lp.D| / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k)))
          (Set.Icc so.m z) := continuousOn_const.add hc_sing_abs
      have hc_l := (h_reg_c.sub h_sing_c).abs
      have hi_split := intervalIntegral.integral_add (μ := MeasureTheory.volume)
        (intervalIntegrable_const : IntervalIntegrable (fun _ => ε_e / (8 * Z)) _ _ _)
        (hc_sing_abs.intervalIntegrable_of_Icc hz_mn.1)
      have h_c1 : ∫ _ in so.m..z, (ε_e / (8 * Z)) ≤ ε_e / 8 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have : (z - so.m) * (ε_e / (8 * Z)) ≤ Z * (ε_e / (8 * Z)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hz_Z, so.hm_pos]) (by positivity)
        rwa [show Z * (ε_e / (8 * Z)) = ε_e / 8 by field_simp [hZ_ne]; try ring] at this
      have h_int_le_e : ∫ u in so.m..z,
          |u * ((if isDist then lp.σ * lp.R else lp.σ * lp.R - 1) +
            (lp.b_s * u ^ lp.k - (if isDist then 2 else s * b₀) * u ^ 2) +
            (lp.c_s * u ^ (2 * lp.k) - (if isDist then -1 else c₀) * u ^ 4)) -
          u * (lp.A * lp.D / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k))| ≤ ε_e / 4 := by
        calc ∫ u in so.m..z, _
            ≤ ∫ u in so.m..z, (ε_e / (8 * Z) + u * (|lp.A * lp.D| / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k))) :=
              intervalIntegral.integral_mono_on hz_mn.1 (hc_l.intervalIntegrable_of_Icc hz_mn.1)
                (hc_abs.intervalIntegrable_of_Icc hz_mn.1) h_tri_d
          _ = (∫ _ in so.m..z, (ε_e / (8 * Z))) +
              ∫ u in so.m..z, u * (|lp.A * lp.D| / u ^ lp.k + lp.D ^ 2 / u ^ (2 * lp.k)) := hi_split
          _ ≤ ε_e / 8 + ε_e / 8 := add_le_add h_c1 (h_sing.trans h_sing_lt)
          _ = ε_e / 4 := by ring
      exact h_int_le_e.trans (by linarith only [hε_e1])
    have hU0_int : ∫ u in so.m..z, |u * U₀ (u ^ 2)| ≤ Z ^ 2 * U_reg_max := by
      have hUreg_nn : 0 ≤ U_reg_max := by rw [hUreg_eq]; positivity
      calc ∫ u in so.m..z, |u * U₀ (u ^ 2)|
          ≤ ∫ _ in so.m..z, (Z * U_reg_max) := intervalIntegral.integral_mono_on hz_mn.1
              (hcont_U0.abs.intervalIntegrable_of_Icc hz_mn.1) intervalIntegrable_const hU0_pt
        _ = (z - so.m) * (Z * U_reg_max) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ Z * (Z * U_reg_max) := mul_le_mul_of_nonneg_right (by linarith only [hz_Z, so.hm_pos]) (by positivity)
        _ = Z ^ 2 * U_reg_max := by ring
    have h_tri_F : ∀ u ∈ Set.Icc so.m z, |lp.F u| ≤ |u * U₀ (u ^ 2)| + |lp.F u - u * U₀ (u ^ 2)| := fun u _ => by
      calc |lp.F u| = |u * U₀ (u ^ 2) + (lp.F u - u * U₀ (u ^ 2))| := by ring_nf
        _ ≤ |u * U₀ (u ^ 2)| + |lp.F u - u * U₀ (u ^ 2)| := abs_add_le _ _
    calc ∫ u in so.m..z, |lp.F u|
        ≤ ∫ u in so.m..z, (|u * U₀ (u ^ 2)| + |lp.F u - u * U₀ (u ^ 2)|) :=
          intervalIntegral.integral_mono_on hz_mn.1 (hcont_F.abs.intervalIntegrable_of_Icc hz_mn.1)
            ((hcont_U0.abs.add (hcont_F.sub hcont_U0).abs).intervalIntegrable_of_Icc hz_mn.1) h_tri_F
      _ = (∫ u in so.m..z, |u * U₀ (u ^ 2)|) + ∫ u in so.m..z, |lp.F u - u * U₀ (u ^ 2)| :=
          intervalIntegral.integral_add (μ := MeasureTheory.volume)
            (hcont_U0.abs.intervalIntegrable_of_Icc hz_mn.1)
            ((hcont_F.sub hcont_U0).abs.intervalIntegrable_of_Icc hz_mn.1)
      _ ≤ Z ^ 2 * U_reg_max + 1 := add_le_add hU0_int h_diff_int_abs
      _ = F_int_max := hFint_eq.symm
  exact ⟨h_abs_int, hF_abs_int⟩

/-- Step F.2 helper for `lem_limits_of_model`: speed bound `v_±(z) ≤ C_S * z * √(lp.σ + z^k)` on `[m, n]`. -/
private lemma lem_limits_stepF2_speed {c₀ s : ℝ} (hs : s = 1 ∨ s = -1)
    {p : NormalParams} {hk : 0 < p.k} (wr : WellRootData (wellLienard c₀ s hs p hk))
    {Γ : Set (ℝ × ℝ)} (so : SingleOval (wellLienard c₀ s hs p hk) wr Γ)
    {Z scale C_reg C_S r z : ℝ}
    (hZ_ge4 : 4 ≤ Z) (hscale_ge1 : 1 ≤ scale)
    (hC_reg_eq : C_reg = scale * (1 + Z ^ 3) + 6)
    (hC_S_eq : C_S = 2 * (C_reg + 2) + 4 * Z ^ 3)
    (hC_S_ge1 : 1 ≤ C_S)
    (hr : 0 < r) (hr1 : r ≤ 1 / 64)
    (hk_bounds : 7 / 4 ≤ p.k ∧ p.k ≤ 9 / 4) (hk_lt : |p.k - 2| < r) (hα_lt : |p.α| < r)
    (hR_le2 : |(wellLienard c₀ s hs p hk).R| ≤ 2)
    (hbs_le : |(wellLienard c₀ s hs p hk).b_s| ≤ scale)
    (hcs_le : |(wellLienard c₀ s hs p hk).c_s| ≤ scale)
    (hB_le_116 : |(wellLienard c₀ s hs p hk).B| ≤ 1 / 16)
    (hv_nonneg : ∀ z ∈ Set.Icc so.m so.n, 0 ≤ so.v_pos z ∧ 0 ≤ so.v_neg z)
    (hz : z ∈ Set.Icc so.m so.n) (hz_Z : z ≤ Z) :
    so.v_pos z ≤ C_S * z * Real.sqrt ((wellLienard c₀ s hs p hk).σ + z ^ (wellLienard c₀ s hs p hk).k) ∧
    so.v_neg z ≤ C_S * z * Real.sqrt ((wellLienard c₀ s hs p hk).σ + z ^ (wellLienard c₀ s hs p hk).k) := by
  let lp := wellLienard c₀ s hs p hk
  have hscale_nn : 0 ≤ scale := by linarith only [hscale_ge1]
  have hZ_ge1 : 1 ≤ Z := by linarith only [hZ_ge4]
  have hz_pos : 0 < z := so.hm_pos.trans_le hz.1
  have hzk_pos : 0 < z ^ lp.k := Real.rpow_pos_of_pos hz_pos _
  let ωz : ℝ := Real.sqrt (lp.σ + z ^ lp.k)
  have hωz_pos : 0 < ωz := Real.sqrt_pos.2 (add_pos lp.hσ_pos hzk_pos)
  have hωz_sq : ωz ^ 2 = lp.σ + z ^ lp.k := Real.sq_sqrt (add_pos lp.hσ_pos hzk_pos).le
  have hk_eq : lp.k = p.k := rfl
  have hk_ub : lp.k ≤ 9 / 4 := hk_eq.symm ▸ hk_bounds.2
  have hF_bd_u : ∀ u ∈ Set.Icc so.m z, |lp.F u| ≤ u * (C_reg * ωz ^ 2) := by
    intro u hu
    have hu_pos : 0 < u := so.hm_pos.trans_le hu.1
    have huk_pos : 0 < u ^ lp.k := Real.rpow_pos_of_pos hu_pos _
    have huk_le : u ^ lp.k ≤ z ^ lp.k := Real.rpow_le_rpow hu_pos.le hu.2 hk.le
    have huk_Z3 : u ^ lp.k ≤ Z ^ 3 := by
      have h1 : u ^ lp.k ≤ Z ^ lp.k := Real.rpow_le_rpow hu_pos.le (hu.2.trans hz_Z) hk.le
      exact h1.trans ((Real.rpow_le_rpow_of_exponent_le hZ_ge1
        (hk_ub.trans (by norm_num : (9 / 4 : ℝ) ≤ ((3 : ℕ) : ℝ)))).trans_eq (Real.rpow_natCast Z 3))
    have hsac := lp.smallAC_bounds (fun hd => (wr.hL_lo hd).le)
      (so.hmk_gt_L.le.trans (Real.rpow_le_rpow so.hm_pos.le hu.1 hk.le)) huk_pos
    have hU_bd : |lp.U (u ^ lp.k)| ≤ C_reg * ωz ^ 2 := by
      have ht1 : |lp.σ * lp.R| ≤ 2 * lp.σ := by
        rw [abs_mul, abs_of_pos lp.hσ_pos]
        exact mul_le_mul_of_nonneg_left hR_le2 lp.hσ_pos.le |>.trans_eq (by ring)
      have ht2 : |lp.b_s * u ^ lp.k| ≤ scale * z ^ lp.k := by
        rw [abs_mul, abs_of_pos huk_pos]; exact mul_le_mul hbs_le huk_le huk_pos.le hscale_nn
      have ht3 : |lp.c_s * (u ^ lp.k) ^ 2| ≤ scale * Z ^ 3 * z ^ lp.k := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (u ^ lp.k)), sq]
        calc |lp.c_s| * (u ^ lp.k * u ^ lp.k) ≤ scale * (Z ^ 3 * z ^ lp.k) :=
              mul_le_mul hcs_le (mul_le_mul huk_Z3 huk_le huk_pos.le (by positivity)) (by positivity) hscale_nn
          _ = scale * Z ^ 3 * z ^ lp.k := by ring
      have ht4 : |lp.A * lp.D / u ^ lp.k + lp.D ^ 2 / (u ^ lp.k) ^ 2| ≤ 5 * lp.σ := by
        have ha := abs_add_le (lp.A * lp.D / u ^ lp.k) (lp.D ^ 2 / (u ^ lp.k) ^ 2)
        rw [abs_div, abs_of_pos huk_pos, abs_div, abs_of_nonneg (sq_nonneg lp.D), abs_of_pos (sq_pos_of_pos huk_pos)] at ha
        have hα1 : 2 * |lp.α| + 4 ≤ 5 := by
          have : lp.α = p.α := rfl
          rw [this]; linarith only [hα_lt, hr1]
        have hmul : (2 * |lp.α| + 4) * lp.σ ≤ 5 * lp.σ := mul_le_mul_of_nonneg_right hα1 lp.hσ_pos.le
        linarith only [ha, hsac.2.2.2, hmul]
      dsimp [LienardParams.U]
      have a1 := abs_sub (lp.σ * lp.R + lp.b_s * u ^ lp.k + lp.c_s * (u ^ lp.k) ^ 2)
        (lp.A * lp.D / u ^ lp.k + lp.D ^ 2 / (u ^ lp.k) ^ 2)
      have a2 := abs_add_le (lp.σ * lp.R + lp.b_s * u ^ lp.k) (lp.c_s * (u ^ lp.k) ^ 2)
      have a3 := abs_add_le (lp.σ * lp.R) (lp.b_s * u ^ lp.k)
      have h_all : |lp.σ * lp.R + lp.b_s * u ^ lp.k + lp.c_s * (u ^ lp.k) ^ 2 -
          lp.A * lp.D / u ^ lp.k - lp.D ^ 2 / (u ^ lp.k) ^ 2| ≤
          7 * lp.σ + scale * (1 + Z ^ 3) * z ^ lp.k := by
        have heq_sub : lp.σ * lp.R + lp.b_s * u ^ lp.k + lp.c_s * (u ^ lp.k) ^ 2 -
            lp.A * lp.D / u ^ lp.k - lp.D ^ 2 / (u ^ lp.k) ^ 2 =
            (lp.σ * lp.R + lp.b_s * u ^ lp.k + lp.c_s * (u ^ lp.k) ^ 2) -
            (lp.A * lp.D / u ^ lp.k + lp.D ^ 2 / (u ^ lp.k) ^ 2) := by ring
        rw [heq_sub]
        have hsum := a1.trans (add_le_add (a2.trans (add_le_add a3 le_rfl)) le_rfl)
        linarith only [hsum, ht1, ht2, ht3, ht4, show scale * z ^ lp.k + scale * Z ^ 3 * z ^ lp.k = scale * (1 + Z ^ 3) * z ^ lp.k by ring]
      have hC_ge7 : 7 ≤ C_reg := by
        rw [hC_reg_eq]
        have h1_Z3 : 1 ≤ 1 + Z ^ 3 := by linarith only [show 0 ≤ Z ^ 3 by positivity]
        have h1_sc : 1 ≤ scale * (1 + Z ^ 3) := one_le_mul_of_one_le_of_one_le hscale_ge1 h1_Z3
        linarith only [h1_sc]
      have hC_ge_sc : scale * (1 + Z ^ 3) ≤ C_reg := by rw [hC_reg_eq]; linarith only
      have h7σ : 7 * lp.σ ≤ C_reg * lp.σ := mul_le_mul_of_nonneg_right hC_ge7 lp.hσ_pos.le
      have hsc_z : scale * (1 + Z ^ 3) * z ^ lp.k ≤ C_reg * z ^ lp.k := mul_le_mul_of_nonneg_right hC_ge_sc hzk_pos.le
      calc _ ≤ 7 * lp.σ + scale * (1 + Z ^ 3) * z ^ lp.k := h_all
        _ ≤ C_reg * lp.σ + C_reg * z ^ lp.k := add_le_add h7σ hsc_z
        _ = C_reg * ωz ^ 2 := by rw [hωz_sq]; ring
    dsimp [LienardParams.F]
    rw [abs_mul, abs_of_pos hu_pos]
    exact mul_le_mul_of_nonneg_left hU_bd hu_pos.le
  have hG_bd_u : ∀ u ∈ Set.Icc so.m z, |lp.G u| ≤ 2 * Z ^ 3 * ωz := by
    intro u hu
    have hu_pos : 0 < u := so.hm_pos.trans_le hu.1
    have huk_pos : 0 < u ^ lp.k := Real.rpow_pos_of_pos hu_pos _
    have hsac := lp.smallAC_bounds (fun hd => (wr.hL_lo hd).le)
      (so.hmk_gt_L.le.trans (Real.rpow_le_rpow so.hm_pos.le hu.1 hk.le)) huk_pos
    have hAC_bd : |lp.A| + |lp.C| / u ^ lp.k ≤ lp.δ := by
      have hk2 : |2 - lp.k| ≤ r := by change |2 - p.k| ≤ r; rw [abs_sub_comm]; exact hk_lt.le
      have hα1 : |lp.α| + 2 * |2 - lp.k| ≤ 1 := by
        have : lp.α = p.α := rfl; rw [this]; linarith only [hα_lt, hk2, hr1]
      exact hsac.2.2.1.trans (mul_le_of_le_one_right lp.hδ_pos.le hα1)
    have hδ_le_ω : lp.δ ≤ ωz := by
      dsimp [ωz]; rw [show lp.δ = Real.sqrt lp.σ from by
        dsimp [LienardParams.σ]; exact (Real.sqrt_sq lp.hδ_pos.le).symm]
      exact Real.sqrt_le_sqrt (by linarith only [hzk_pos])
    have hB_bd : |lp.B| * u ^ lp.k ≤ Z ^ 2 * Real.sqrt (z ^ lp.k) := by
      have hu_k2 : u ^ lp.k = u ^ (lp.k / 2) * u ^ (lp.k / 2) := by
        rw [← Real.rpow_add hu_pos]; congr 1; ring
      have hk_pos_lp : 0 < lp.k := hk
      have hu1_Z2 : u ^ (lp.k / 2) ≤ Z ^ 2 := by
        have h1 : u ^ (lp.k / 2) ≤ Z ^ (lp.k / 2) :=
          Real.rpow_le_rpow hu_pos.le (hu.2.trans hz_Z) (by linarith only [hk_pos_lp])
        exact h1.trans ((Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by linarith only [hk_ub])).trans_eq (Real.rpow_natCast Z 2))
      have hu2_zk : u ^ (lp.k / 2) ≤ Real.sqrt (z ^ lp.k) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hz_pos.le, show lp.k * (1 / 2) = lp.k / 2 by ring]
        exact Real.rpow_le_rpow hu_pos.le hu.2 (by linarith only [hk_pos_lp])
      have hB1 : |lp.B| ≤ 1 := hB_le_116.trans (by norm_num)
      calc |lp.B| * u ^ lp.k ≤ 1 * (u ^ (lp.k / 2) * u ^ (lp.k / 2)) := by
            rw [← hu_k2]; exact mul_le_mul hB1 le_rfl huk_pos.le zero_le_one
        _ ≤ Z ^ 2 * Real.sqrt (z ^ lp.k) := by
            rw [one_mul]; exact mul_le_mul hu1_Z2 hu2_zk (by positivity) (by positivity)
    have hsq_zk_ω : Real.sqrt (z ^ lp.k) ≤ ωz := Real.sqrt_le_sqrt (by linarith only [lp.hσ_pos])
    have hG_tri : |lp.G u| ≤ (|lp.A| + |lp.C| / u ^ lp.k) + |lp.B| * u ^ lp.k := by
      dsimp [LienardParams.G]
      have a1 := abs_add_le (lp.A + lp.B * u ^ lp.k) (lp.C / u ^ lp.k)
      have a2 := abs_add_le lp.A (lp.B * u ^ lp.k)
      rw [abs_mul, abs_of_pos huk_pos] at a2
      have a3 : |lp.C / u ^ lp.k| = |lp.C| / u ^ lp.k := by rw [abs_div, abs_of_pos huk_pos]
      linarith only [a1, a2, a3]
    have h1z : 1 + Z ^ 2 ≤ 2 * Z ^ 3 := by nlinarith only [hZ_ge4, sq_nonneg Z]
    have hmul_z2 : Z ^ 2 * Real.sqrt (z ^ lp.k) ≤ Z ^ 2 * ωz := mul_le_mul_of_nonneg_left hsq_zk_ω (sq_nonneg _)
    calc |lp.G u| ≤ lp.δ + Z ^ 2 * Real.sqrt (z ^ lp.k) := by linarith only [hG_tri, hAC_bd, hB_bd]
      _ ≤ (1 + Z ^ 2) * ωz := by linarith only [hδ_le_ω, hmul_z2]
      _ ≤ 2 * Z ^ 3 * ωz := mul_le_mul_of_nonneg_right h1z hωz_pos.le
  have hsub_z : Set.Icc so.m z ⊆ Set.Icc so.m so.n := Set.Icc_subset_Icc_right hz.2
  obtain ⟨z_p, hz_p_mem, hz_p_max⟩ := isCompact_Icc.exists_isMaxOn ⟨so.m, left_mem_Icc.2 hz.1⟩
    (so.hv_pos_cont.mono hsub_z)
  obtain ⟨z_n, hz_n_mem, hz_n_max⟩ := isCompact_Icc.exists_isMaxOn ⟨so.m, left_mem_Icc.2 hz.1⟩
    (so.hv_neg_cont.mono hsub_z)
  have hC_reg_nn : 0 ≤ C_reg := by rw [hC_reg_eq]; positivity
  have hzw_nn : 0 ≤ z * ωz := mul_nonneg hz_pos.le hωz_pos.le
  have hquad_contra : ∀ v : ℝ, 0 ≤ v → C_S * (z * ωz) < v →
      v ^ 2 ≤ 2 * C_reg * (z * ωz) ^ 2 + 4 * Z ^ 3 * (z * ωz) * v → False := fun v hv_nn hgt hS2 => by
    have hS_zw : z * ωz ≤ v := by
      have : 1 * (z * ωz) ≤ C_S * (z * ωz) := mul_le_mul_of_nonneg_right hC_S_ge1 hzw_nn
      linarith only [hgt, this]
    have h_mul : C_S * (z * ωz) * v < v ^ 2 := by
      have h1_cs : 1 * (z * ωz) ≤ C_S * (z * ωz) := mul_le_mul_of_nonneg_right hC_S_ge1 hzw_nn
      have hv_pos : 0 < v := by linarith only [h1_cs, hgt, hzw_nn]
      exact (mul_lt_mul_of_pos_right hgt hv_pos).trans_eq (sq v).symm
    have h_c1 : 2 * C_reg * (z * ωz) ^ 2 ≤ 2 * C_reg * (z * ωz) * v := by
      calc 2 * C_reg * (z * ωz) ^ 2 = (2 * C_reg * (z * ωz)) * (z * ωz) := by ring
        _ ≤ (2 * C_reg * (z * ωz)) * v := mul_le_mul_of_nonneg_left hS_zw (by positivity)
        _ = 2 * C_reg * (z * ωz) * v := by ring
    have h_eq_C : C_S * (z * ωz) * v =
        2 * C_reg * (z * ωz) * v + 4 * Z ^ 3 * (z * ωz) * v + 4 * (z * ωz) * v := by
      rw [hC_S_eq]; ring
    have h_4nn : 0 ≤ 4 * (z * ωz) * v := by positivity
    linarith only [hS2, h_mul, h_c1, h_eq_C, h_4nn]
  have hSp : so.v_pos z_p ≤ C_S * z * ωz := by
    have he := so.energy_integral_pos le_rfl hz_p_mem.1 (hz_p_mem.2.trans hz.2)
    rw [so.hv_zero.1] at he
    have h0sq : (0 : ℝ) ^ 2 / 2 = 0 := by norm_num
    rw [h0sq, sub_zero] at he
    have hcont_F : ContinuousOn lp.F (Set.Icc so.m z_p) :=
      so.F_G_continuousOn.1.mono (Set.Icc_subset_Icc_right (hz_p_mem.2.trans hz.2))
    have hcont_Gv : ContinuousOn (fun u => lp.G u * so.v_pos u) (Set.Icc so.m z_p) :=
      (so.F_G_continuousOn.2.mul so.hv_pos_cont).mono (Set.Icc_subset_Icc_right (hz_p_mem.2.trans hz.2))
    have hvp_nn := (hv_nonneg z_p (hsub_z hz_p_mem)).1
    have h_int_F : ∫ u in so.m..z_p, lp.F u ≤ z ^ 2 * (C_reg * ωz ^ 2) := by
      have hmono : ∀ u ∈ Set.Icc so.m z_p, lp.F u ≤ z * (C_reg * ωz ^ 2) := fun u hu =>
        (le_abs_self _).trans ((hF_bd_u u ⟨hu.1, hu.2.trans hz_p_mem.2⟩).trans
          (mul_le_mul_of_nonneg_right (hu.2.trans hz_p_mem.2) (by positivity)))
      calc ∫ u in so.m..z_p, lp.F u
          ≤ ∫ _ in so.m..z_p, (z * (C_reg * ωz ^ 2)) :=
            intervalIntegral.integral_mono_on hz_p_mem.1 (hcont_F.intervalIntegrable_of_Icc hz_p_mem.1)
              intervalIntegrable_const hmono
        _ = (z_p - so.m) * (z * (C_reg * ωz ^ 2)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ z * (z * (C_reg * ωz ^ 2)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hz_p_mem.2, so.hm_pos]) (by positivity)
        _ = z ^ 2 * (C_reg * ωz ^ 2) := by ring
    have h_int_Gv : ∫ u in so.m..z_p, lp.G u * so.v_pos u ≤ (2 * Z ^ 3 * z * ωz) * so.v_pos z_p := by
      have hmono : ∀ u ∈ Set.Icc so.m z_p, lp.G u * so.v_pos u ≤ (2 * Z ^ 3 * ωz) * so.v_pos z_p := fun u hu => by
        have hu_z : u ∈ Set.Icc so.m z := ⟨hu.1, hu.2.trans hz_p_mem.2⟩
        have hG := hG_bd_u u hu_z
        have hv_nn := (hv_nonneg u (hsub_z hu_z)).1
        have hv_le := hz_p_max hu_z
        calc lp.G u * so.v_pos u ≤ (2 * Z ^ 3 * ωz) * so.v_pos u := mul_le_mul_of_nonneg_right (abs_le.1 hG).2 hv_nn
          _ ≤ (2 * Z ^ 3 * ωz) * so.v_pos z_p := mul_le_mul_of_nonneg_left hv_le (by positivity)
      calc ∫ u in so.m..z_p, lp.G u * so.v_pos u
          ≤ ∫ _ in so.m..z_p, ((2 * Z ^ 3 * ωz) * so.v_pos z_p) :=
            intervalIntegral.integral_mono_on hz_p_mem.1 (hcont_Gv.intervalIntegrable_of_Icc hz_p_mem.1)
              intervalIntegrable_const hmono
        _ = (z_p - so.m) * ((2 * Z ^ 3 * ωz) * so.v_pos z_p) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ z * ((2 * Z ^ 3 * ωz) * so.v_pos z_p) :=
            mul_le_mul_of_nonneg_right (by linarith only [hz_p_mem.2, so.hm_pos]) (by positivity)
        _ = (2 * Z ^ 3 * z * ωz) * so.v_pos z_p := by ring
    have hS2 : so.v_pos z_p ^ 2 ≤ 2 * C_reg * (z * ωz) ^ 2 + 4 * Z ^ 3 * (z * ωz) * so.v_pos z_p := by
      have h_add := intervalIntegral.integral_add (μ := MeasureTheory.volume)
        (hcont_F.intervalIntegrable_of_Icc hz_p_mem.1)
        (hcont_Gv.intervalIntegrable_of_Icc hz_p_mem.1)
      have hsq : z ^ 2 * (C_reg * ωz ^ 2) = C_reg * (z * ωz) ^ 2 := by ring
      have h2z : 2 * Z ^ 3 * z * ωz = 2 * Z ^ 3 * (z * ωz) := by ring
      rw [hsq] at h_int_F; rw [h2z] at h_int_Gv
      linarith only [he, h_add, h_int_F, h_int_Gv]
    by_contra hgt; push Not at hgt
    exact hquad_contra (so.v_pos z_p) hvp_nn (by linarith only [hgt]) hS2
  have hSn : so.v_neg z_n ≤ C_S * z * ωz := by
    have he := so.energy_integral_neg le_rfl hz_n_mem.1 (hz_n_mem.2.trans hz.2)
    rw [so.hv_zero.2.2.1] at he
    have h0sq : (0 : ℝ) ^ 2 / 2 = 0 := by norm_num
    rw [h0sq, sub_zero] at he
    have hcont_F : ContinuousOn lp.F (Set.Icc so.m z_n) :=
      so.F_G_continuousOn.1.mono (Set.Icc_subset_Icc_right (hz_n_mem.2.trans hz.2))
    have hcont_Gv : ContinuousOn (fun u => lp.G u * so.v_neg u) (Set.Icc so.m z_n) :=
      (so.F_G_continuousOn.2.mul so.hv_neg_cont).mono (Set.Icc_subset_Icc_right (hz_n_mem.2.trans hz.2))
    have hvn_nn := (hv_nonneg z_n (hsub_z hz_n_mem)).2
    have h_int_F : ∫ u in so.m..z_n, lp.F u ≤ z ^ 2 * (C_reg * ωz ^ 2) := by
      have hmono : ∀ u ∈ Set.Icc so.m z_n, lp.F u ≤ z * (C_reg * ωz ^ 2) := fun u hu =>
        (le_abs_self _).trans ((hF_bd_u u ⟨hu.1, hu.2.trans hz_n_mem.2⟩).trans
          (mul_le_mul_of_nonneg_right (hu.2.trans hz_n_mem.2) (by positivity)))
      calc ∫ u in so.m..z_n, lp.F u
          ≤ ∫ _ in so.m..z_n, (z * (C_reg * ωz ^ 2)) :=
            intervalIntegral.integral_mono_on hz_n_mem.1 (hcont_F.intervalIntegrable_of_Icc hz_n_mem.1)
              intervalIntegrable_const hmono
        _ = (z_n - so.m) * (z * (C_reg * ωz ^ 2)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ z * (z * (C_reg * ωz ^ 2)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hz_n_mem.2, so.hm_pos]) (by positivity)
        _ = z ^ 2 * (C_reg * ωz ^ 2) := by ring
    have h_int_Gv : -(∫ u in so.m..z_n, lp.G u * so.v_neg u) ≤ (2 * Z ^ 3 * z * ωz) * so.v_neg z_n := by
      have hmono : ∀ u ∈ Set.Icc so.m z_n, -(lp.G u * so.v_neg u) ≤ (2 * Z ^ 3 * ωz) * so.v_neg z_n := fun u hu => by
        have hu_z : u ∈ Set.Icc so.m z := ⟨hu.1, hu.2.trans hz_n_mem.2⟩
        have hG := hG_bd_u u hu_z
        have hv_nn := (hv_nonneg u (hsub_z hu_z)).2
        have hv_le := hz_n_max hu_z
        calc -(lp.G u * so.v_neg u) = (-lp.G u) * so.v_neg u := by ring
          _ ≤ (2 * Z ^ 3 * ωz) * so.v_neg u := mul_le_mul_of_nonneg_right (by linarith only [(abs_le.1 hG).1]) hv_nn
          _ ≤ (2 * Z ^ 3 * ωz) * so.v_neg z_n := mul_le_mul_of_nonneg_left hv_le (by positivity)
      calc -(∫ u in so.m..z_n, lp.G u * so.v_neg u)
          = ∫ u in so.m..z_n, -(lp.G u * so.v_neg u) := by rw [intervalIntegral.integral_neg]
        _ ≤ ∫ _ in so.m..z_n, ((2 * Z ^ 3 * ωz) * so.v_neg z_n) :=
            intervalIntegral.integral_mono_on hz_n_mem.1 (hcont_Gv.neg.intervalIntegrable_of_Icc hz_n_mem.1)
              intervalIntegrable_const hmono
        _ = (z_n - so.m) * ((2 * Z ^ 3 * ωz) * so.v_neg z_n) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ z * ((2 * Z ^ 3 * ωz) * so.v_neg z_n) :=
            mul_le_mul_of_nonneg_right (by linarith only [hz_n_mem.2, so.hm_pos]) (by positivity)
        _ = (2 * Z ^ 3 * z * ωz) * so.v_neg z_n := by ring
    have hS2 : so.v_neg z_n ^ 2 ≤ 2 * C_reg * (z * ωz) ^ 2 + 4 * Z ^ 3 * (z * ωz) * so.v_neg z_n := by
      have h_sub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
        (hcont_F.intervalIntegrable_of_Icc hz_n_mem.1)
        (hcont_Gv.intervalIntegrable_of_Icc hz_n_mem.1)
      have hsq : z ^ 2 * (C_reg * ωz ^ 2) = C_reg * (z * ωz) ^ 2 := by ring
      have h2z : 2 * Z ^ 3 * z * ωz = 2 * Z ^ 3 * (z * ωz) := by ring
      rw [hsq] at h_int_F; rw [h2z] at h_int_Gv
      linarith only [he, h_sub, h_int_F, h_int_Gv]
    by_contra hgt; push Not at hgt
    exact hquad_contra (so.v_neg z_n) hvn_nn (by linarith only [hgt]) hS2
  exact ⟨(hz_p_max (right_mem_Icc.2 hz.1)).trans (by linarith only [hSp]),
    (hz_n_max (right_mem_Icc.2 hz.1)).trans (by linarith only [hSn])⟩

/-- Steps B–D helper for `lem_limits_of_model`: uniform `v_± ≤ S_max` and energy proximity on `[m, z_end]`. -/
private lemma lem_limits_stepBCD_energy {c₀ s : ℝ} (hs : s = 1 ∨ s = -1)
    (V₀ U₀ : ℝ → ℝ) (hV_deriv : ∀ q, HasDerivAt V₀ (-U₀ q) q) (hU₀_cont : Continuous U₀)
    {p : NormalParams} {hk : 0 < p.k} (wr : WellRootData (wellLienard c₀ s hs p hk))
    {Γ : Set (ℝ × ℝ)} (so : SingleOval (wellLienard c₀ s hs p hk) wr Γ)
    {Z scale ε_e err_denom F_int_max S_max b_target r z_end : ℝ}
    (hZ_ge4 : 4 ≤ Z) (hscale_ge1 : 1 ≤ scale) (hε_e : 0 < ε_e) (hε_e1 : ε_e ≤ 1)
    (hS_max : 1 ≤ S_max) (hS_lb : 1 + Real.sqrt (2 * F_int_max) + 2 * Z ≤ S_max)
    (hb_target_le : b_target ≤ ε_e / (32 * Z ^ 4 * S_max))
    (herr_denom : 64 ≤ err_denom) (herr_denom_eq : err_denom = 64 * scale * Z ^ 6 + 64 * Z ^ 3 * S_max + 64)
    (hr : 0 < r) (hr_err : r ≤ ε_e / err_denom)
    (hk_bounds : 7 / 4 ≤ p.k ∧ p.k ≤ 9 / 4) (hk_lt : |p.k - 2| < r) (hα_lt : |p.α| < r)
    (hB_bt : |(wellLienard c₀ s hs p hk).B| ≤ b_target) (hδ_le1 : (wellLienard c₀ s hs p hk).δ ≤ 1)
    (hz_end_le_n : z_end ≤ so.n) (hm_le_zend : so.m ≤ z_end) (hzend_le_Z : z_end ≤ Z)
    (hF_err : ∀ z ∈ Set.Icc so.m z_end,
      |∫ u in so.m..z, ((wellLienard c₀ s hs p hk).F u - u * U₀ (u ^ 2))| ≤ ε_e / 4 ∧
      ∫ u in so.m..z, |(wellLienard c₀ s hs p hk).F u| ≤ F_int_max)
    (hv_nonneg : ∀ z ∈ Set.Icc so.m so.n, 0 ≤ so.v_pos z ∧ 0 ≤ so.v_neg z) :
    (∀ z ∈ Set.Icc so.m z_end, so.v_pos z ≤ S_max ∧ so.v_neg z ≤ S_max) ∧
    (∀ z ∈ Set.Icc so.m z_end,
      |so.v_pos z ^ 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2))| < ε_e ∧
      |so.v_neg z ^ 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2))| < ε_e) := by
  let lp := wellLienard c₀ s hs p hk
  have hscale_nn : 0 ≤ scale := by linarith only [hscale_ge1]
  have hZ_ge1 : 1 ≤ Z := by linarith only [hZ_ge4]
  have hZ_pos : 0 < Z := by positivity
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  have hS_pos : 0 < S_max := by positivity
  have hS_ne : S_max ≠ 0 := hS_pos.ne'
  have hk_eq : lp.k = p.k := rfl
  have hk_ub : lp.k ≤ 9 / 4 := hk_eq.symm ▸ hk_bounds.2
  have hF_nn : 0 ≤ F_int_max :=
    (intervalIntegral.integral_nonneg (left_mem_Icc.2 hm_le_zend).1 fun _ _ => abs_nonneg _).trans
      (hF_err so.m (left_mem_Icc.2 hm_le_zend)).2
  have hG_small_zend : ∀ u ∈ Set.Icc so.m z_end, |lp.G u| ≤ min 1 (ε_e / (8 * Z * S_max)) := by
    intro u hu
    have hu_pos : 0 < u := so.hm_pos.trans_le hu.1
    have hu_Z : u ≤ Z := hu.2.trans hzend_le_Z
    have huk_pos : 0 < u ^ lp.k := Real.rpow_pos_of_pos hu_pos _
    have huk_le : u ^ lp.k ≤ Z ^ 3 := by
      have : u ^ lp.k ≤ Z ^ lp.k := Real.rpow_le_rpow hu_pos.le hu_Z lp.hk_pos.le
      exact this.trans ((Real.rpow_le_rpow_of_exponent_le hZ_ge1
        (hk_ub.trans (by norm_num : (9 / 4 : ℝ) ≤ ((3 : ℕ) : ℝ)))).trans_eq (Real.rpow_natCast Z 3))
    have hsac := lp.smallAC_bounds (fun hd => (wr.hL_lo hd).le)
      (so.hmk_gt_L.le.trans (Real.rpow_le_rpow so.hm_pos.le hu.1 hk.le)) huk_pos
    have hG_tri : |lp.G u| ≤ (|lp.A| + |lp.C| / u ^ lp.k) + |lp.B| * u ^ lp.k := by
      dsimp [LienardParams.G]
      have a1 := abs_add_le (lp.A + lp.B * u ^ lp.k) (lp.C / u ^ lp.k)
      have a2 := abs_add_le lp.A (lp.B * u ^ lp.k)
      rw [abs_mul, abs_of_pos huk_pos] at a2
      have a3 : |lp.C / u ^ lp.k| = |lp.C| / u ^ lp.k := by rw [abs_div, abs_of_pos huk_pos]
      linarith only [a1, a2, a3]
    have hAC_bd : |lp.A| + |lp.C| / u ^ lp.k ≤ lp.δ * (3 * r) := by
      have hk2 : |2 - lp.k| ≤ r := by change |2 - p.k| ≤ r; rw [abs_sub_comm]; exact hk_lt.le
      have hα_3r : |lp.α| + 2 * |2 - lp.k| ≤ 3 * r := by
        have : |lp.α| = |p.α| := rfl; linarith only [this, hα_lt, hk2]
      exact hsac.2.2.1.trans (mul_le_mul_of_nonneg_left hα_3r lp.hδ_pos.le)
    have hB_bd : |lp.B| * u ^ lp.k ≤ ε_e / (32 * Z * S_max) := by
      have hb_target_nn : 0 ≤ b_target := (abs_nonneg _).trans hB_bt
      calc |lp.B| * u ^ lp.k ≤ b_target * Z ^ 3 := mul_le_mul hB_bt huk_le huk_pos.le hb_target_nn
        _ ≤ (ε_e / (32 * Z ^ 4 * S_max)) * Z ^ 3 := mul_le_mul_of_nonneg_right hb_target_le (by positivity)
        _ = ε_e / (32 * Z * S_max) := by field_simp [hZ_ne]; try ring
    have hAC_small : lp.δ * (3 * r) ≤ ε_e / (16 * Z * S_max) := by
      have h1 : 3 * r ≤ 3 * (ε_e / err_denom) := by linarith only [hr_err]
      have h2 : 48 * Z * S_max ≤ err_denom := by
        rw [herr_denom_eq]
        have : 48 * Z * S_max ≤ 64 * Z ^ 3 * S_max := by
          have h1z : 1 ≤ Z ^ 2 := one_le_pow₀ (by linarith only [hZ_ge4])
          have hzm : 48 * Z ≤ 64 * Z ^ 3 := by
            calc 48 * Z ≤ 64 * Z := by linarith only [hZ_pos]
              _ = 64 * Z * 1 := by ring
              _ ≤ 64 * Z * Z ^ 2 := mul_le_mul_of_nonneg_left h1z (by positivity)
              _ = 64 * Z ^ 3 := by ring
          exact mul_le_mul_of_nonneg_right hzm hS_pos.le
        linarith only [this, show 0 ≤ 64 * scale * Z ^ 6 + 64 by positivity]
      calc lp.δ * (3 * r) ≤ 1 * (3 * (ε_e / err_denom)) :=
            mul_le_mul hδ_le1 h1 (by positivity) zero_le_one
        _ ≤ ε_e / (16 * Z * S_max) := by
            rw [one_mul, mul_div_assoc', div_le_div_iff₀ (by linarith only [herr_denom]) (by positivity)]
            have h3 : 3 * ε_e * (16 * Z * S_max) = ε_e * (48 * Z * S_max) := by ring
            rw [h3]; exact mul_le_mul_of_nonneg_left h2 hε_e.le
    have h16 : ε_e / (16 * Z * S_max) = 2 * (ε_e / (32 * Z * S_max)) := by field_simp [hZ_ne, hS_ne]; try ring
    have h8 : ε_e / (8 * Z * S_max) = 4 * (ε_e / (32 * Z * S_max)) := by field_simp [hZ_ne, hS_ne]; try ring
    have h_ge_sum : |lp.G u| ≤ ε_e / (8 * Z * S_max) := by
      linarith only [hG_tri, hAC_bd, hB_bd, hAC_small, h16, h8, show 0 ≤ ε_e / (32 * Z * S_max) by positivity]
    have h_le1 : ε_e / (8 * Z * S_max) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : 1 ≤ 8 * Z * S_max := by nlinarith only [hZ_ge4, hS_max]
      linarith only [hε_e1, h1]
    exact le_min (h_ge_sum.trans h_le1) h_ge_sum
  have hv_Smax : ∀ z ∈ Set.Icc so.m z_end, so.v_pos z ≤ S_max ∧ so.v_neg z ≤ S_max := by
    have hsub_mn : Set.Icc so.m z_end ⊆ Set.Icc so.m so.n := Set.Icc_subset_Icc_right hz_end_le_n
    obtain ⟨z_p, hz_p_mem, hz_p_max⟩ := isCompact_Icc.exists_isMaxOn ⟨so.m, left_mem_Icc.2 hm_le_zend⟩
      (so.hv_pos_cont.mono hsub_mn)
    obtain ⟨z_n, hz_n_mem, hz_n_max⟩ := isCompact_Icc.exists_isMaxOn ⟨so.m, left_mem_Icc.2 hm_le_zend⟩
      (so.hv_neg_cont.mono hsub_mn)
    have hsqrt2 : Real.sqrt (Z ^ 2 + 2 * F_int_max) ≤ Z + Real.sqrt (2 * F_int_max) := by
      rw [Real.sqrt_le_left (by positivity)]
      have hsq_nn := Real.sqrt_nonneg (2 * F_int_max)
      have h_sq2 : Real.sqrt (2 * F_int_max) ^ 2 = 2 * F_int_max := Real.sq_sqrt (by positivity)
      have hcross : 0 ≤ 2 * Z * Real.sqrt (2 * F_int_max) := by positivity
      linarith only [h_sq2, hcross, show (Z + Real.sqrt (2 * F_int_max)) ^ 2 =
        Z ^ 2 + 2 * Z * Real.sqrt (2 * F_int_max) + Real.sqrt (2 * F_int_max) ^ 2 by ring]
    have hSp : so.v_pos z_p ≤ S_max := by
      have he := so.energy_integral_pos le_rfl hz_p_mem.1 (hz_p_mem.2.trans hz_end_le_n)
      rw [so.hv_zero.1] at he
      rw [show (0 : ℝ) ^ 2 / 2 = 0 by norm_num, sub_zero] at he
      have hF_bd := (hF_err z_p hz_p_mem).2
      have hcont_F : ContinuousOn lp.F (Set.Icc so.m z_p) :=
        so.F_G_continuousOn.1.mono (Set.Icc_subset_Icc_right (hz_p_mem.2.trans hz_end_le_n))
      have h_int_F : ∫ u in so.m..z_p, lp.F u ≤ F_int_max :=
        (le_trans (le_abs_self _) (intervalIntegral.abs_integral_le_integral_abs hz_p_mem.1)).trans hF_bd
      have hcont_Gv : ContinuousOn (fun u => lp.G u * so.v_pos u) (Set.Icc so.m z_p) :=
        (so.F_G_continuousOn.2.mul so.hv_pos_cont).mono (Set.Icc_subset_Icc_right (hz_p_mem.2.trans hz_end_le_n))
      have hvp_nn := (hv_nonneg z_p (hsub_mn hz_p_mem)).1
      have h_int_Gv : ∫ u in so.m..z_p, lp.G u * so.v_pos u ≤ Z * so.v_pos z_p := by
        have hmono : ∀ u ∈ Set.Icc so.m z_p, lp.G u * so.v_pos u ≤ so.v_pos z_p := fun u hu => by
          have hu_zend : u ∈ Set.Icc so.m z_end := ⟨hu.1, hu.2.trans hz_p_mem.2⟩
          have hG1 : |lp.G u| ≤ 1 := (hG_small_zend u hu_zend).trans (min_le_left _ _)
          exact (mul_le_of_le_one_left (hv_nonneg u (hsub_mn hu_zend)).1 (abs_le.1 hG1).2).trans (hz_p_max hu_zend)
        calc ∫ u in so.m..z_p, lp.G u * so.v_pos u
            ≤ ∫ _ in so.m..z_p, so.v_pos z_p :=
              intervalIntegral.integral_mono_on hz_p_mem.1 (hcont_Gv.intervalIntegrable_of_Icc hz_p_mem.1)
                intervalIntegrable_const hmono
          _ = (z_p - so.m) * so.v_pos z_p := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ Z * so.v_pos z_p :=
              mul_le_mul_of_nonneg_right (by linarith only [hz_p_mem.2.trans hzend_le_Z, so.hm_pos]) hvp_nn
      have hS2 : so.v_pos z_p ^ 2 ≤ 2 * F_int_max + 2 * Z * so.v_pos z_p := by
        have h_add := intervalIntegral.integral_add (μ := MeasureTheory.volume)
          (hcont_F.intervalIntegrable_of_Icc hz_p_mem.1)
          (hcont_Gv.intervalIntegrable_of_Icc hz_p_mem.1)
        linarith only [he, h_add, h_int_F, h_int_Gv]
      have hsqrt : so.v_pos z_p - Z ≤ Real.sqrt (Z ^ 2 + 2 * F_int_max) :=
        Real.le_sqrt_of_sq_le (by linarith only [hS2])
      linarith only [hsqrt, hsqrt2, hS_lb]
    have hSn : so.v_neg z_n ≤ S_max := by
      have he := so.energy_integral_neg le_rfl hz_n_mem.1 (hz_n_mem.2.trans hz_end_le_n)
      rw [so.hv_zero.2.2.1] at he
      rw [show (0 : ℝ) ^ 2 / 2 = 0 by norm_num, sub_zero] at he
      have hF_bd := (hF_err z_n hz_n_mem).2
      have hcont_F : ContinuousOn lp.F (Set.Icc so.m z_n) :=
        so.F_G_continuousOn.1.mono (Set.Icc_subset_Icc_right (hz_n_mem.2.trans hz_end_le_n))
      have h_int_F : ∫ u in so.m..z_n, lp.F u ≤ F_int_max :=
        (le_trans (le_abs_self _) (intervalIntegral.abs_integral_le_integral_abs hz_n_mem.1)).trans hF_bd
      have hcont_Gv : ContinuousOn (fun u => lp.G u * so.v_neg u) (Set.Icc so.m z_n) :=
        (so.F_G_continuousOn.2.mul so.hv_neg_cont).mono (Set.Icc_subset_Icc_right (hz_n_mem.2.trans hz_end_le_n))
      have hvn_nn := (hv_nonneg z_n (hsub_mn hz_n_mem)).2
      have h_int_Gv : -(∫ u in so.m..z_n, lp.G u * so.v_neg u) ≤ Z * so.v_neg z_n := by
        have hmono : ∀ u ∈ Set.Icc so.m z_n, -(lp.G u * so.v_neg u) ≤ so.v_neg z_n := fun u hu => by
          have hu_zend : u ∈ Set.Icc so.m z_end := ⟨hu.1, hu.2.trans hz_n_mem.2⟩
          have hG1 : |lp.G u| ≤ 1 := (hG_small_zend u hu_zend).trans (min_le_left _ _)
          have hnegG : -lp.G u ≤ 1 := by linarith only [(abs_le.1 hG1).1]
          calc -(lp.G u * so.v_neg u) = (-lp.G u) * so.v_neg u := by ring
            _ ≤ 1 * so.v_neg u := mul_le_mul_of_nonneg_right hnegG (hv_nonneg u (hsub_mn hu_zend)).2
            _ = so.v_neg u := one_mul _
            _ ≤ so.v_neg z_n := hz_n_max hu_zend
        calc -(∫ u in so.m..z_n, lp.G u * so.v_neg u)
            = ∫ u in so.m..z_n, -(lp.G u * so.v_neg u) := by rw [intervalIntegral.integral_neg]
          _ ≤ ∫ _ in so.m..z_n, so.v_neg z_n :=
              intervalIntegral.integral_mono_on hz_n_mem.1 (hcont_Gv.neg.intervalIntegrable_of_Icc hz_n_mem.1)
                intervalIntegrable_const hmono
          _ = (z_n - so.m) * so.v_neg z_n := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ Z * so.v_neg z_n :=
              mul_le_mul_of_nonneg_right (by linarith only [hz_n_mem.2.trans hzend_le_Z, so.hm_pos]) hvn_nn
      have hS2 : so.v_neg z_n ^ 2 ≤ 2 * F_int_max + 2 * Z * so.v_neg z_n := by
        have h_sub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
          (hcont_F.intervalIntegrable_of_Icc hz_n_mem.1)
          (hcont_Gv.intervalIntegrable_of_Icc hz_n_mem.1)
        linarith only [he, h_sub, h_int_F, h_int_Gv]
      have hsqrt : so.v_neg z_n - Z ≤ Real.sqrt (Z ^ 2 + 2 * F_int_max) :=
        Real.le_sqrt_of_sq_le (by linarith only [hS2])
      linarith only [hsqrt, hsqrt2, hS_lb]
    exact fun z hz => ⟨(hz_p_max hz).trans hSp, (hz_n_max hz).trans hSn⟩
  have hv_V0_zend : ∀ z ∈ Set.Icc so.m z_end,
      |so.v_pos z ^ 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2))| < ε_e ∧
      |so.v_neg z ^ 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2))| < ε_e := by
    intro z hz
    have hV_ftc : (V₀ (so.m ^ 2) - V₀ (z ^ 2)) / 2 = ∫ u in so.m..z, u * U₀ (u ^ 2) := by
      have hd : ∀ u ∈ Set.uIcc so.m z, HasDerivAt (fun x => -V₀ (x ^ 2) / 2) (u * U₀ (u ^ 2)) u := fun u _ => by
        have h2 := (hV_deriv (u ^ 2)).comp u (hasDerivAt_pow 2 u)
        exact ((h2.neg).div_const 2).congr_deriv (by ring)
      have hc : ContinuousOn (fun u => u * U₀ (u ^ 2)) (Set.Icc so.m z) :=
        continuousOn_id.mul (hU₀_cont.comp (continuous_pow 2)).continuousOn
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hz.1)
      linarith only [h1]
    have h_int_G_pos : |∫ u in so.m..z, lp.G u * so.v_pos u| ≤ ε_e / 8 := by
      have hcont_Gv : ContinuousOn (fun u => lp.G u * so.v_pos u) (Set.Icc so.m z) :=
        (so.F_G_continuousOn.2.mul so.hv_pos_cont).mono (Set.Icc_subset_Icc_right (hz.2.trans hz_end_le_n))
      have h_pt : ∀ u ∈ Set.Icc so.m z, |lp.G u * so.v_pos u| ≤ ε_e / (8 * Z) := fun u hu => by
        have hu_zend : u ∈ Set.Icc so.m z_end := ⟨hu.1, hu.2.trans hz.2⟩
        have hG_bd := (hG_small_zend u hu_zend).trans (min_le_right _ _)
        have hv_nn := (hv_nonneg u ⟨hu.1, hu.2.trans (hz.2.trans hz_end_le_n)⟩).1
        have hv_bd := (hv_Smax u hu_zend).1
        rw [abs_mul, abs_of_nonneg hv_nn]
        calc |lp.G u| * so.v_pos u ≤ (ε_e / (8 * Z * S_max)) * S_max :=
              mul_le_mul hG_bd hv_bd hv_nn (by positivity)
          _ = ε_e / (8 * Z) := by field_simp [hS_ne]; try ring
      calc |∫ u in so.m..z, lp.G u * so.v_pos u|
          ≤ ∫ u in so.m..z, |lp.G u * so.v_pos u| := intervalIntegral.abs_integral_le_integral_abs hz.1
        _ ≤ ∫ _ in so.m..z, (ε_e / (8 * Z)) := intervalIntegral.integral_mono_on hz.1
            (hcont_Gv.abs.intervalIntegrable_of_Icc hz.1) intervalIntegrable_const h_pt
        _ = (z - so.m) * (ε_e / (8 * Z)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ Z * (ε_e / (8 * Z)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hz.2.trans hzend_le_Z, so.hm_pos]) (by positivity)
        _ = ε_e / 8 := by field_simp [hZ_ne]; try ring
    have h_int_G_neg : |∫ u in so.m..z, lp.G u * so.v_neg u| ≤ ε_e / 8 := by
      have hcont_Gv : ContinuousOn (fun u => lp.G u * so.v_neg u) (Set.Icc so.m z) :=
        (so.F_G_continuousOn.2.mul so.hv_neg_cont).mono (Set.Icc_subset_Icc_right (hz.2.trans hz_end_le_n))
      have h_pt : ∀ u ∈ Set.Icc so.m z, |lp.G u * so.v_neg u| ≤ ε_e / (8 * Z) := fun u hu => by
        have hu_zend : u ∈ Set.Icc so.m z_end := ⟨hu.1, hu.2.trans hz.2⟩
        have hG_bd := (hG_small_zend u hu_zend).trans (min_le_right _ _)
        have hv_nn := (hv_nonneg u ⟨hu.1, hu.2.trans (hz.2.trans hz_end_le_n)⟩).2
        have hv_bd := (hv_Smax u hu_zend).2
        rw [abs_mul, abs_of_nonneg hv_nn]
        calc |lp.G u| * so.v_neg u ≤ (ε_e / (8 * Z * S_max)) * S_max :=
              mul_le_mul hG_bd hv_bd hv_nn (by positivity)
          _ = ε_e / (8 * Z) := by field_simp [hS_ne]; try ring
      calc |∫ u in so.m..z, lp.G u * so.v_neg u|
          ≤ ∫ u in so.m..z, |lp.G u * so.v_neg u| := intervalIntegral.abs_integral_le_integral_abs hz.1
        _ ≤ ∫ _ in so.m..z, (ε_e / (8 * Z)) := intervalIntegral.integral_mono_on hz.1
            (hcont_Gv.abs.intervalIntegrable_of_Icc hz.1) intervalIntegrable_const h_pt
        _ = (z - so.m) * (ε_e / (8 * Z)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ Z * (ε_e / (8 * Z)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hz.2.trans hzend_le_Z, so.hm_pos]) (by positivity)
        _ = ε_e / 8 := by field_simp [hZ_ne]; try ring
    have hcont_F : ContinuousOn lp.F (Set.Icc so.m z) :=
      so.F_G_continuousOn.1.mono (Set.Icc_subset_Icc_right (hz.2.trans hz_end_le_n))
    have hcont_U0 : ContinuousOn (fun u => u * U₀ (u ^ 2)) (Set.Icc so.m z) :=
      continuousOn_id.mul (hU₀_cont.comp (continuous_pow 2)).continuousOn
    have h_F_int_diff : (∫ u in so.m..z, lp.F u) - (V₀ (so.m ^ 2) - V₀ (z ^ 2)) / 2 =
        ∫ u in so.m..z, (lp.F u - u * U₀ (u ^ 2)) := by
      rw [hV_ftc, ← intervalIntegral.integral_sub (hcont_F.intervalIntegrable_of_Icc hz.1)
        (hcont_U0.intervalIntegrable_of_Icc hz.1)]
    have hF1 := (hF_err z hz).1
    constructor
    · have he := so.energy_integral_pos le_rfl hz.1 (hz.2.trans hz_end_le_n)
      have hcont_Gv : ContinuousOn (fun u => lp.G u * so.v_pos u) (Set.Icc so.m z) :=
        (so.F_G_continuousOn.2.mul so.hv_pos_cont).mono (Set.Icc_subset_Icc_right (hz.2.trans hz_end_le_n))
      have h_add := intervalIntegral.integral_add (μ := MeasureTheory.volume)
        (hcont_F.intervalIntegrable_of_Icc hz.1)
        (hcont_Gv.intervalIntegrable_of_Icc hz.1)
      rw [so.hv_zero.1, show (0 : ℝ) ^ 2 / 2 = 0 by norm_num, sub_zero] at he
      have hhalf : |so.v_pos z ^ 2 / 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2)) / 2| ≤ 3 / 8 * ε_e := by
        have heq : so.v_pos z ^ 2 / 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2)) / 2 =
            (∫ u in so.m..z, (lp.F u - u * U₀ (u ^ 2))) + ∫ u in so.m..z, lp.G u * so.v_pos u := by
          linarith only [he, h_add, h_F_int_diff]
        rw [heq]; exact (abs_add_le _ _).trans (by linarith only [hF1, h_int_G_pos])
      have h2x : |so.v_pos z ^ 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2))| =
          2 * |so.v_pos z ^ 2 / 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2)) / 2| := by
        rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]; congr 1; ring
      rw [h2x]; linarith only [hhalf, hε_e]
    · have he := so.energy_integral_neg le_rfl hz.1 (hz.2.trans hz_end_le_n)
      have hcont_Gv : ContinuousOn (fun u => lp.G u * so.v_neg u) (Set.Icc so.m z) :=
        (so.F_G_continuousOn.2.mul so.hv_neg_cont).mono (Set.Icc_subset_Icc_right (hz.2.trans hz_end_le_n))
      have h_sub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
        (hcont_F.intervalIntegrable_of_Icc hz.1)
        (hcont_Gv.intervalIntegrable_of_Icc hz.1)
      rw [so.hv_zero.2.2.1, show (0 : ℝ) ^ 2 / 2 = 0 by norm_num, sub_zero] at he
      have hhalf : |so.v_neg z ^ 2 / 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2)) / 2| ≤ 3 / 8 * ε_e := by
        have heq : so.v_neg z ^ 2 / 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2)) / 2 =
            (∫ u in so.m..z, (lp.F u - u * U₀ (u ^ 2))) - ∫ u in so.m..z, lp.G u * so.v_neg u := by
          linarith only [he, h_sub, h_F_int_diff]
        rw [heq]; exact (abs_sub _ _).trans (by linarith only [hF1, h_int_G_neg])
      have h2x : |so.v_neg z ^ 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2))| =
          2 * |so.v_neg z ^ 2 / 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2)) / 2| := by
        rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]; congr 1; ring
      rw [h2x]; linarith only [hhalf, hε_e]
  exact ⟨hv_Smax, hv_V0_zend⟩

/-- Steps F.3–F.4 helper for `lem_limits_of_model`: plane size and `|p.β|/σ` bound. -/
private lemma lem_limits_stepF34_plane_beta {c₀ s : ℝ} (hs : s = 1 ∨ s = -1)
    (V₀ : ℝ → ℝ) (p_lim q_stop : ℝ)
    (hp_pos : 0 < p_lim) (hV_anti_p : StrictAntiOn V₀ (Set.Icc 0 p_lim))
    {p : NormalParams} {hk : 0 < p.k} (wr : WellRootData (wellLienard c₀ s hs p hk))
    {Γ : Set (ℝ × ℝ)} (so : SingleOval (wellLienard c₀ s hs p hk) wr Γ)
    {Z Δ_V ε_e ε_pow S_max δ_k C_S C_y z_a z_b c_num C_den c_rat C_β : ℝ}
    (hΔ_V_pos : 0 < Δ_V) (hΔ_V_eq : Δ_V = V₀ (5 / 8 * p_lim) - V₀ (3 / 4 * p_lim))
    (hε_e_Δ : ε_e ≤ Δ_V / 4) (hε_pow_16 : ε_pow ≤ p_lim / 16)
    (hS_max : 1 ≤ S_max) (hC_y_eq : C_y = C_S + 2)
    (hza_eq : z_a = Real.sqrt (3 / 4 * p_lim)) (hzb_eq : z_b = Real.sqrt (13 / 16 * p_lim))
    (hc_num_eq : c_num = (z_b - z_a) * (p_lim / 2) * Real.sqrt (Δ_V / 2))
    (hC_den_eq : C_den = 2 * Z * S_max) (hc_rat_pos : 0 < c_rat)
    (hc_rat_le : c_rat ≤ p_lim / 2 ∧ c_rat ≤ c_num / C_den) (hC_β_eq : C_β = 2 / c_rat)
    (hrpow : ∀ k u, |k - 2| < δ_k → u ∈ Set.Icc 0 Z → |u ^ k - u ^ 2| < ε_pow ∧ |u ^ (2 * k) - u ^ 4| < ε_pow)
    (hk_lt_dk : |p.k - 2| < δ_k)
    (hwr_p_lo : |wr.p_ν - p_lim| < p_lim / 8)
    (hnk_lt_qs : so.n ^ p.k < q_stop) (hn_le_Z : so.n ≤ Z)
    (hv_nonneg : ∀ z ∈ Set.Icc so.m so.n, 0 ≤ so.v_pos z ∧ 0 ≤ so.v_neg z)
    (hv_Smax : ∀ z ∈ Set.Icc so.m so.n, so.v_pos z ≤ S_max ∧ so.v_neg z ≤ S_max)
    (hv_V0_mn : ∀ z ∈ Set.Icc so.m so.n,
      |so.v_pos z ^ 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2))| < ε_e ∧
      |so.v_neg z ^ 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2))| < ε_e)
    (h_speed_z : ∀ z ∈ Set.Icc so.m so.n,
      so.v_pos z ≤ C_S * z * Real.sqrt ((wellLienard c₀ s hs p hk).σ + z ^ p.k) ∧
      so.v_neg z ≤ C_S * z * Real.sqrt ((wellLienard c₀ s hs p hk).σ + z ^ p.k)) :
    (∀ q_pt ∈ Γ, |q_pt.1| ≤ q_stop / (wellLienard c₀ s hs p hk).σ ∧ |q_pt.2| ≤ C_y * Real.sqrt (1 + |q_pt.1|)) ∧
    |p.β| / (wellLienard c₀ s hs p hk).σ ≤ C_β * (|p.α| + |2 - p.k|) := by
  let lp := wellLienard c₀ s hs p hk
  have hls : lp.s = s := rfl
  have hlk : lp.k = p.k := rfl
  have hlβ : lp.β = p.β := rfl
  have hs_abs : |lp.s| = 1 := by rw [hls]; rcases hs with h1 | h1 <;> simp [h1]
  have hk_inv1 : (1 / lp.k) * lp.k = 1 := one_div_mul_cancel hk.ne'
  have hmn : so.m ≤ so.n := (so.hm_lt_e.trans so.he_lt_n).le
  have hza_pos : 0 < z_a := by rw [hza_eq]; exact Real.sqrt_pos.2 (by linarith only [hp_pos])
  have hza_lt_zb : z_a < z_b := by rw [hza_eq, hzb_eq]; exact Real.sqrt_lt_sqrt (by linarith only [hp_pos]) (by linarith only [hp_pos])
  have hzb_pos : 0 < z_b := hza_pos.trans hza_lt_zb
  have hC_den_pos : 0 < C_den := by
    rw [hC_den_eq]
    have hZ_pos : 0 < Z := (so.hm_pos.trans_le hmn).trans_le hn_le_Z
    positivity
  have h_plane : ∀ q_pt ∈ Γ, |q_pt.1| ≤ q_stop / lp.σ ∧ |q_pt.2| ≤ C_y * Real.sqrt (1 + |q_pt.1|) := by
    intro q_pt hq_pt
    rw [so.hγ_range] at hq_pt
    obtain ⟨t, rfl⟩ := hq_pt
    let τ := t / lp.δ
    have hwτ : lp.toLienard (so.γ t) = so.w τ := by rw [so.hw_def, mul_div_cancel₀ _ lp.hδ_pos.ne']
    have hq_from : so.γ t = lp.fromLienard (so.w τ) := by
      rw [← hwτ]; exact (lp.fromLienard_toLienard (so.hγ_side t)).symm
    obtain ⟨k_per, hk_per, _⟩ := existsUnique_add_zsmul_mem_Ico (so.ht_max_Ioo.1.trans so.ht_max_Ioo.2) τ 0
    let τ₀ := τ + k_per • so.T_L
    have hτ₀_mem : τ₀ ∈ Set.Icc 0 so.T_L := ⟨hk_per.1, by linarith only [hk_per.2]⟩
    have hw_eq_τ₀ : so.w τ₀ = so.w τ := Function.Periodic.zsmul so.hw_per k_per τ
    have hzτ_mem : (so.w τ).1 ∈ Set.Icc so.m so.n := by
      rw [← hw_eq_τ₀]
      rcases le_or_gt τ₀ so.t_max with h1 | h1
      · have a1 := so.hz_mono.monotoneOn (left_mem_Icc.2 so.ht_max_Ioo.1.le) ⟨hτ₀_mem.1, h1⟩ hτ₀_mem.1
        have a2 := so.hz_mono.monotoneOn ⟨hτ₀_mem.1, h1⟩ (right_mem_Icc.2 so.ht_max_Ioo.1.le) h1
        exact ⟨by simpa [so.hw0] using a1, by simpa [so.hwtmax] using a2⟩
      · have hwTL : so.w so.T_L = (so.m, 0) := by simpa [so.hw0] using so.hw_per 0
        have a1 := so.hz_anti.antitoneOn ⟨h1.le, hτ₀_mem.2⟩ (right_mem_Icc.2 so.ht_max_Ioo.2.le) hτ₀_mem.2
        have a2 := so.hz_anti.antitoneOn (left_mem_Icc.2 so.ht_max_Ioo.2.le) ⟨h1.le, hτ₀_mem.2⟩ h1.le
        exact ⟨by simpa [hwTL] using a1, by simpa [so.hwtmax] using a2⟩
    have hvτ_abs : |(so.w τ).2| ≤ C_S * (so.w τ).1 * Real.sqrt (lp.σ + (so.w τ).1 ^ lp.k) := by
      have hsp := h_speed_z _ hzτ_mem
      have hnn := hv_nonneg _ hzτ_mem
      have hfst : (so.w τ₀).1 = (so.w τ).1 := congrArg Prod.fst hw_eq_τ₀
      have hsnd : (so.w τ₀).2 = (so.w τ).2 := congrArg Prod.snd hw_eq_τ₀
      rcases le_or_gt τ₀ so.t_max with h1 | h1
      · have hgr := congrArg Prod.snd (so.hw_graph_top τ₀ ⟨hτ₀_mem.1, h1⟩)
        rw [hsnd, hfst] at hgr
        rw [hgr, abs_of_nonneg hnn.1]
        exact hsp.1
      · have hgr := congrArg Prod.snd (so.hw_graph_bot τ₀ ⟨h1.le, hτ₀_mem.2⟩)
        rw [hsnd, hfst] at hgr
        rw [hgr, abs_neg, abs_of_nonneg hnn.2]
        exact hsp.2
    let z := (so.w τ).1
    have hz_pos : 0 < z := so.hm_pos.trans_le hzτ_mem.1
    have hzk_pos : 0 < z ^ lp.k := Real.rpow_pos_of_pos hz_pos _
    have hzk_lt_qs : z ^ lp.k ≤ q_stop :=
      (Real.rpow_le_rpow hz_pos.le hzτ_mem.2 hk.le).trans hnk_lt_qs.le
    have hzk_ge_L : wr.L ≤ z ^ lp.k := so.hmk_gt_L.le.trans (Real.rpow_le_rpow so.hm_pos.le hzτ_mem.1 hk.le)
    have hx_eq : |(so.γ t).1| = z ^ lp.k / lp.σ := by
      rw [hq_from]; dsimp [LienardParams.fromLienard]
      rw [abs_div, abs_mul, hs_abs, one_mul, abs_of_pos hzk_pos, abs_of_pos lp.hσ_pos]
    have hx_bd : |(so.γ t).1| ≤ q_stop / lp.σ := by rw [hx_eq]; exact div_le_div_of_nonneg_right hzk_lt_qs lp.hσ_pos.le
    have h_sqrt_1x : lp.δ * Real.sqrt (1 + |(so.γ t).1|) = Real.sqrt (lp.σ + z ^ lp.k) := by
      rw [hx_eq, show (1 + z ^ lp.k / lp.σ) = (lp.σ + z ^ lp.k) / lp.σ by field_simp [lp.hσ_pos.ne']; try ring,
        Real.sqrt_div (add_pos lp.hσ_pos hzk_pos).le, show Real.sqrt lp.σ = lp.δ by
          dsimp [LienardParams.σ]; exact Real.sqrt_sq lp.hδ_pos.le,
        mul_div_cancel₀ _ lp.hδ_pos.ne']
    have hsac := lp.smallAC_bounds (fun hd => (wr.hL_lo hd).le) hzk_ge_L hzk_pos
    have hy_bd : |(so.γ t).2| ≤ C_y * Real.sqrt (1 + |(so.γ t).1|) := by
      have hy_eq : (so.γ t).2 = ((so.w τ).2 / z - lp.D / z ^ lp.k) / lp.δ := congrArg Prod.snd hq_from
      rw [hy_eq, abs_div, abs_of_pos lp.hδ_pos]
      have htri := abs_sub ((so.w τ).2 / z) (lp.D / z ^ lp.k)
      rw [abs_div, abs_of_pos hz_pos, abs_div, abs_of_pos hzk_pos] at htri
      have hv_div : |(so.w τ).2| / z ≤ C_S * lp.δ * Real.sqrt (1 + |(so.γ t).1|) := by
        rw [show C_S * lp.δ * Real.sqrt (1 + |(so.γ t).1|) = C_S * (lp.δ * Real.sqrt (1 + |(so.γ t).1|)) by ring,
          h_sqrt_1x, div_le_iff₀ hz_pos]
        exact hvτ_abs.trans_eq (by dsimp only [z]; ring)
      have hD_div : |lp.D| / z ^ lp.k ≤ 2 * lp.δ * Real.sqrt (1 + |(so.γ t).1|) := by
        have h1sq : 1 ≤ Real.sqrt (1 + |(so.γ t).1|) :=
          Real.one_le_sqrt.2 (by linarith only [abs_nonneg (so.γ t).1])
        calc |lp.D| / z ^ lp.k ≤ 2 * lp.δ := hsac.1
          _ ≤ 2 * lp.δ * Real.sqrt (1 + |(so.γ t).1|) :=
              le_mul_of_one_le_right (mul_nonneg zero_le_two lp.hδ_pos.le) h1sq
      rw [div_le_iff₀ lp.hδ_pos, hC_y_eq]
      have hsum_eq : (C_S + 2) * Real.sqrt (1 + |(so.γ t).1|) * lp.δ =
          C_S * lp.δ * Real.sqrt (1 + |(so.γ t).1|) + 2 * lp.δ * Real.sqrt (1 + |(so.γ t).1|) := by ring
      linarith only [htri, hv_div, hD_div, hsum_eq]
    exact ⟨hx_bd, hy_bd⟩
  have hβ_bd : |p.β| / lp.σ ≤ C_β * (|p.α| + |2 - p.k|) := by
    have hbal0 : ∫ z in so.m..so.n, lp.G z * (so.v_pos z + so.v_neg z) = 0 := so.energy_balance
    have hint_c : ContinuousOn (fun z => so.v_pos z + so.v_neg z) (Set.Icc so.m so.n) :=
      so.hv_pos_cont.add so.hv_neg_cont
    have hzk_c : ContinuousOn (fun z => z ^ lp.k) (Set.Icc so.m so.n) :=
      ContinuousOn.rpow_const continuousOn_id fun z hz => Or.inl (so.hm_pos.trans_le hz.1).ne'
    have hAC_c : ContinuousOn (fun z => lp.A + lp.C / z ^ lp.k) (Set.Icc so.m so.n) :=
      continuousOn_const.add (continuousOn_const.div hzk_c fun z hz =>
        (Real.rpow_pos_of_pos (so.hm_pos.trans_le hz.1) _).ne')
    have h_split_bal : lp.B * (∫ z in so.m..so.n, z ^ lp.k * (so.v_pos z + so.v_neg z)) =
        -(∫ z in so.m..so.n, (lp.A + lp.C / z ^ lp.k) * (so.v_pos z + so.v_neg z)) := by
      have hadd := intervalIntegral.integral_add (μ := MeasureTheory.volume)
        (((continuousOn_const (c := lp.B)).mul (hzk_c.mul hint_c)).intervalIntegrable_of_Icc hmn)
        ((hAC_c.mul hint_c).intervalIntegrable_of_Icc hmn)
      have hcongr : ∫ z in so.m..so.n, lp.G z * (so.v_pos z + so.v_neg z) =
          ∫ z in so.m..so.n, (lp.B * (z ^ lp.k * (so.v_pos z + so.v_neg z)) +
            (lp.A + lp.C / z ^ lp.k) * (so.v_pos z + so.v_neg z)) :=
        intervalIntegral.integral_congr fun z _ => by dsimp [LienardParams.G]; ring
      have hcm := intervalIntegral.integral_const_mul (μ := MeasureTheory.volume)
        lp.B (fun z => z ^ lp.k * (so.v_pos z + so.v_neg z)) (a := so.m) (b := so.n)
      simp only [Pi.add_apply, Pi.mul_apply] at hadd
      linarith only [hbal0, hcongr, hadd, hcm]
    have hB_int_le : |lp.B| * (∫ z in so.m..so.n, z ^ lp.k * (so.v_pos z + so.v_neg z)) ≤
        lp.δ * (|p.α| + 2 * |2 - p.k|) * (∫ z in so.m..so.n, (so.v_pos z + so.v_neg z)) := by
      have hzk_nn : 0 ≤ ∫ z in so.m..so.n, z ^ lp.k * (so.v_pos z + so.v_neg z) :=
        intervalIntegral.integral_nonneg hmn fun z hz => mul_nonneg
          (Real.rpow_nonneg (so.hm_pos.trans_le hz.1).le _)
          (add_nonneg (hv_nonneg z hz).1 (hv_nonneg z hz).2)
      rw [← abs_of_nonneg hzk_nn, ← abs_mul, h_split_bal, abs_neg]
      have hmono : ∀ z ∈ Set.Icc so.m so.n,
          |(lp.A + lp.C / z ^ lp.k) * (so.v_pos z + so.v_neg z)| ≤
          lp.δ * (|p.α| + 2 * |2 - p.k|) * (so.v_pos z + so.v_neg z) := fun z hz => by
        have hz_pos : 0 < z := so.hm_pos.trans_le hz.1
        have hzk_pos : 0 < z ^ lp.k := Real.rpow_pos_of_pos hz_pos _
        have hsac := lp.smallAC_bounds (fun hd => (wr.hL_lo hd).le)
          (so.hmk_gt_L.le.trans (Real.rpow_le_rpow so.hm_pos.le hz.1 hk.le)) hzk_pos
        have hAC_bd : |lp.A + lp.C / z ^ lp.k| ≤ lp.δ * (|p.α| + 2 * |2 - p.k|) := by
          have ha := abs_add_le lp.A (lp.C / z ^ lp.k)
          rw [abs_div, abs_of_pos hzk_pos] at ha
          exact ha.trans hsac.2.2.1
        have hv_nn := add_nonneg (hv_nonneg z hz).1 (hv_nonneg z hz).2
        rw [abs_mul, abs_of_nonneg hv_nn]
        exact mul_le_mul_of_nonneg_right hAC_bd hv_nn
      calc |∫ z in so.m..so.n, (lp.A + lp.C / z ^ lp.k) * (so.v_pos z + so.v_neg z)|
          ≤ ∫ z in so.m..so.n, |(lp.A + lp.C / z ^ lp.k) * (so.v_pos z + so.v_neg z)| :=
            intervalIntegral.abs_integral_le_integral_abs hmn
        _ ≤ ∫ z in so.m..so.n, lp.δ * (|p.α| + 2 * |2 - p.k|) * (so.v_pos z + so.v_neg z) :=
            intervalIntegral.integral_mono_on hmn ((hAC_c.mul hint_c).abs.intervalIntegrable_of_Icc hmn)
              ((continuousOn_const.mul hint_c).intervalIntegrable_of_Icc hmn) hmono
        _ = lp.δ * (|p.α| + 2 * |2 - p.k|) * ∫ z in so.m..so.n, (so.v_pos z + so.v_neg z) := by
            rw [intervalIntegral.integral_const_mul]
    have h_ratio_lb : c_rat * (∫ z in so.m..so.n, (so.v_pos z + so.v_neg z)) ≤
        ∫ z in so.m..so.n, z ^ lp.k * (so.v_pos z + so.v_neg z) := by
      by_cases hmk_half : p_lim / 2 ≤ so.m ^ lp.k
      · have hmono : ∀ z ∈ Set.Icc so.m so.n, c_rat * (so.v_pos z + so.v_neg z) ≤
            z ^ lp.k * (so.v_pos z + so.v_neg z) := fun z hz => by
          have hzk : c_rat ≤ z ^ lp.k := hc_rat_le.1.trans
            (hmk_half.trans (Real.rpow_le_rpow so.hm_pos.le hz.1 hk.le))
          exact mul_le_mul_of_nonneg_right hzk (add_nonneg (hv_nonneg z hz).1 (hv_nonneg z hz).2)
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hmn ((continuousOn_const.mul hint_c).intervalIntegrable_of_Icc hmn)
          ((hzk_c.mul hint_c).intervalIntegrable_of_Icc hmn) hmono
      · push Not at hmk_half
        have hm_Z : so.m ∈ Set.Icc 0 Z := ⟨so.hm_pos.le, hmn.trans hn_le_Z⟩
        have hm2_lt : so.m ^ 2 < 5 / 8 * p_lim := by
          have := (hrpow lp.k so.m hk_lt_dk hm_Z).1
          linarith only [(abs_lt.1 this).1, hε_pow_16, hmk_half, hp_pos]
        have hm_lt_za : so.m < z_a := by
          have hza_sq : z_a ^ 2 = 3 / 4 * p_lim := by rw [hza_eq]; exact Real.sq_sqrt (by linarith only [hp_pos])
          exact (sq_lt_sq₀ so.hm_pos.le hza_pos.le).1 (by linarith only [hm2_lt, hza_sq, hp_pos])
        have hzb_lt_n : z_b < so.n := by
          have hp_gt : 7 / 8 * p_lim < wr.p_ν := by linarith only [(abs_lt.1 hwr_p_lo).1]
          have he_pow : wr.p_ν < so.n ^ lp.k := by
            have he2 : so.e ^ lp.k = wr.p_ν := by
              rw [so.he_eq, ← Real.rpow_mul (wr.hL_nonneg.trans_lt wr.hp_gt).le, hk_inv1, Real.rpow_one]
            exact he2 ▸ (Real.rpow_lt_rpow (so.hm_pos.trans so.hm_lt_e).le so.he_lt_n hk)
          have hn_Z : so.n ∈ Set.Icc 0 Z := ⟨(so.hm_pos.trans_le hmn).le, hn_le_Z⟩
          have hn2 : z_b ^ 2 < so.n ^ 2 := by
            have := (hrpow lp.k so.n hk_lt_dk hn_Z).1
            have hz2 : z_b ^ 2 = 13 / 16 * p_lim := by rw [hzb_eq]; exact Real.sq_sqrt (by linarith only [hp_pos])
            linarith only [(abs_lt.1 this).2, hε_pow_16, hp_gt, he_pow, hz2, hp_pos]
          exact (sq_lt_sq₀ hzb_pos.le (so.hm_pos.trans_le hmn).le).1 hn2
        have h_sub_zab : Set.Icc z_a z_b ⊆ Set.Icc so.m so.n := fun z hz =>
          ⟨hm_lt_za.le.trans hz.1, hz.2.trans hzb_lt_n.le⟩
        have h_num_mono : ∀ z ∈ Set.Icc z_a z_b,
            (p_lim / 2) * Real.sqrt (Δ_V / 2) ≤ z ^ lp.k * (so.v_pos z + so.v_neg z) := fun z hz => by
          have hz_Z : z ∈ Set.Icc 0 Z := ⟨(hza_pos.trans_le hz.1).le, (hz.2.trans hzb_lt_n.le).trans hn_le_Z⟩
          have hz_rpow := (hrpow lp.k z hk_lt_dk hz_Z).1
          have hz2_lo : 3 / 4 * p_lim ≤ z ^ 2 := by
            have hza_sq : z_a ^ 2 = 3 / 4 * p_lim := by rw [hza_eq]; exact Real.sq_sqrt (by linarith only [hp_pos])
            have hsq := pow_le_pow_left₀ hza_pos.le hz.1 2
            linarith only [hsq, hza_sq]
          have hz2_hi : z ^ 2 ≤ 13 / 16 * p_lim := by
            have hzb_sq : z_b ^ 2 = 13 / 16 * p_lim := by rw [hzb_eq]; exact Real.sq_sqrt (by linarith only [hp_pos])
            have hsq := pow_le_pow_left₀ (hza_pos.trans_le hz.1).le hz.2 2
            linarith only [hsq, hzb_sq]
          have hzk_ge : p_lim / 2 ≤ z ^ lp.k := by linarith only [(abs_lt.1 hz_rpow).1, hε_pow_16, hz2_lo, hp_pos]
          have hVz := hv_V0_mn z (h_sub_zab hz)
          have hVm_gt : V₀ (5 / 8 * p_lim) ≤ V₀ (so.m ^ 2) :=
            hV_anti_p.antitoneOn ⟨sq_nonneg _, by linarith only [hm2_lt, hp_pos]⟩
              ⟨by linarith only [hp_pos], by linarith only [hp_pos]⟩ hm2_lt.le
          have hVz_le : V₀ (z ^ 2) ≤ V₀ (3 / 4 * p_lim) :=
            hV_anti_p.antitoneOn ⟨by linarith only [hp_pos], by linarith only [hp_pos]⟩
              ⟨sq_nonneg z, by linarith only [hz2_hi, hp_pos]⟩ hz2_lo
          have hv2_ge : Δ_V / 2 ≤ so.v_pos z ^ 2 := by
            rw [hΔ_V_eq] at hε_e_Δ ⊢
            linarith only [(abs_lt.1 hVz.1).1, hVm_gt, hVz_le, hε_e_Δ, hΔ_V_pos, hΔ_V_eq]
          have hv_pos_ge : Real.sqrt (Δ_V / 2) ≤ so.v_pos z :=
            Real.sqrt_le_iff.2 ⟨(hv_nonneg z (h_sub_zab hz)).1, hv2_ge⟩
          have hv_sum : Real.sqrt (Δ_V / 2) ≤ so.v_pos z + so.v_neg z := by
            linarith only [hv_pos_ge, (hv_nonneg z (h_sub_zab hz)).2]
          exact mul_le_mul hzk_ge hv_sum (Real.sqrt_nonneg _) (Real.rpow_nonneg (hza_pos.trans_le hz.1).le _)
        have h_num_ge : c_num ≤ ∫ z in so.m..so.n, z ^ lp.k * (so.v_pos z + so.v_neg z) := by
          have hc_int := hzk_c.mul hint_c
          have hn_pt : ∀ z ∈ Set.Icc so.m so.n, 0 ≤ z ^ lp.k * (so.v_pos z + so.v_neg z) := fun z hz =>
            mul_nonneg (Real.rpow_nonneg (so.hm_pos.trans_le hz.1).le _)
              (add_nonneg (hv_nonneg z hz).1 (hv_nonneg z hz).2)
          have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
            ((hc_int.mono (Set.Icc_subset_Icc_right (hza_lt_zb.le.trans hzb_lt_n.le))).intervalIntegrable_of_Icc hm_lt_za.le)
            ((hc_int.mono (Set.Icc_subset_Icc hm_lt_za.le hzb_lt_n.le)).intervalIntegrable_of_Icc hza_lt_zb.le)
          have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
            ((hc_int.mono (Set.Icc_subset_Icc_right hzb_lt_n.le)).intervalIntegrable_of_Icc (hm_lt_za.le.trans hza_lt_zb.le))
            ((hc_int.mono (Set.Icc_subset_Icc (hm_lt_za.le.trans hza_lt_zb.le) le_rfl)).intervalIntegrable_of_Icc hzb_lt_n.le)
          have hi1 : 0 ≤ ∫ z in so.m..z_a, z ^ lp.k * (so.v_pos z + so.v_neg z) :=
            intervalIntegral.integral_nonneg hm_lt_za.le fun z hz => hn_pt z ⟨hz.1, hz.2.trans (hza_lt_zb.le.trans hzb_lt_n.le)⟩
          have hi3 : 0 ≤ ∫ z in z_b..so.n, z ^ lp.k * (so.v_pos z + so.v_neg z) :=
            intervalIntegral.integral_nonneg hzb_lt_n.le fun z hz => hn_pt z ⟨(hm_lt_za.le.trans hza_lt_zb.le).trans hz.1, hz.2⟩
          have hi2 : c_num ≤ ∫ z in z_a..z_b, z ^ lp.k * (so.v_pos z + so.v_neg z) := by
            calc c_num = (z_b - z_a) * ((p_lim / 2) * Real.sqrt (Δ_V / 2)) := by rw [hc_num_eq]; ring
              _ = ∫ _ in z_a..z_b, ((p_lim / 2) * Real.sqrt (Δ_V / 2)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
              _ ≤ ∫ z in z_a..z_b, z ^ lp.k * (so.v_pos z + so.v_neg z) :=
                  intervalIntegral.integral_mono_on hza_lt_zb.le intervalIntegrable_const
                    ((hc_int.mono h_sub_zab).intervalIntegrable_of_Icc hza_lt_zb.le) h_num_mono
          simp only [Pi.mul_apply] at hs1 hs2
          linarith only [hs1, hs2, hi1, hi3, hi2]
        have h_den_le : ∫ z in so.m..so.n, (so.v_pos z + so.v_neg z) ≤ C_den := by
          have hmono : ∀ z ∈ Set.Icc so.m so.n, so.v_pos z + so.v_neg z ≤ 2 * S_max := fun z hz => by
            have hs := hv_Smax z hz; linarith only [hs.1, hs.2]
          calc ∫ z in so.m..so.n, (so.v_pos z + so.v_neg z)
              ≤ ∫ _ in so.m..so.n, (2 * S_max) := intervalIntegral.integral_mono_on hmn
                  (hint_c.intervalIntegrable_of_Icc hmn) intervalIntegrable_const hmono
            _ = (so.n - so.m) * (2 * S_max) := by rw [intervalIntegral.integral_const, smul_eq_mul]
            _ ≤ Z * (2 * S_max) := mul_le_mul_of_nonneg_right (by linarith only [hn_le_Z, so.hm_pos]) (by positivity)
            _ = C_den := by rw [hC_den_eq]; ring
        have h_den_nn : 0 ≤ ∫ z in so.m..so.n, (so.v_pos z + so.v_neg z) :=
          intervalIntegral.integral_nonneg hmn fun z hz => add_nonneg (hv_nonneg z hz).1 (hv_nonneg z hz).2
        calc c_rat * ∫ z in so.m..so.n, (so.v_pos z + so.v_neg z)
            ≤ (c_num / C_den) * C_den := mul_le_mul hc_rat_le.2 h_den_le h_den_nn (hc_rat_pos.le.trans hc_rat_le.2)
          _ = c_num := by field_simp [hC_den_pos.ne']; try ring
          _ ≤ ∫ z in so.m..so.n, z ^ lp.k * (so.v_pos z + so.v_neg z) := h_num_ge
    have h_int_v_pos : 0 < ∫ z in so.m..so.n, (so.v_pos z + so.v_neg z) := by
      have hv_e := so.hv_Ioo_pos so.e ⟨so.hm_lt_e, so.he_lt_n⟩
      exact intervalIntegral.integral_pos (so.hm_lt_e.trans so.he_lt_n) hint_c
        (fun z hz => add_nonneg (hv_nonneg z ⟨hz.1.le, hz.2⟩).1 (hv_nonneg z ⟨hz.1.le, hz.2⟩).2)
        ⟨so.e, ⟨so.hm_lt_e.le, so.he_lt_n.le⟩, add_pos hv_e.1 hv_e.2⟩
    have h_mul : c_rat * |lp.B| * ∫ z in so.m..so.n, (so.v_pos z + so.v_neg z) ≤
        lp.δ * (|p.α| + 2 * |2 - p.k|) * ∫ z in so.m..so.n, (so.v_pos z + so.v_neg z) := by
      calc c_rat * |lp.B| * ∫ z in so.m..so.n, (so.v_pos z + so.v_neg z)
          = |lp.B| * (c_rat * ∫ z in so.m..so.n, (so.v_pos z + so.v_neg z)) := by ring
        _ ≤ |lp.B| * ∫ z in so.m..so.n, z ^ lp.k * (so.v_pos z + so.v_neg z) :=
            mul_le_mul_of_nonneg_left h_ratio_lb (abs_nonneg _)
        _ ≤ lp.δ * (|p.α| + 2 * |2 - p.k|) * ∫ z in so.m..so.n, (so.v_pos z + so.v_neg z) := hB_int_le
    have h_cancel : c_rat * |lp.B| ≤ lp.δ * (|p.α| + 2 * |2 - p.k|) :=
      le_of_mul_le_mul_right h_mul h_int_v_pos
    have hB_div : |p.β| / lp.σ = |lp.B| / lp.δ := by
      dsimp [LienardParams.B, LienardParams.σ]
      rw [hlβ, abs_div, abs_mul, hs_abs, one_mul, abs_of_pos lp.hδ_pos]
      field_simp [lp.hδ_pos.ne']
    rw [hB_div, div_le_iff₀ lp.hδ_pos, hC_β_eq]
    have h1 : |lp.B| ≤ (|p.α| + 2 * |2 - p.k|) * lp.δ / c_rat := by
      rw [le_div_iff₀ hc_rat_pos]; linarith only [h_cancel]
    have h12 : |p.α| + 2 * |2 - p.k| ≤ 2 * (|p.α| + |2 - p.k|) := by linarith only [abs_nonneg p.α]
    calc |lp.B| ≤ (|p.α| + 2 * |2 - p.k|) * lp.δ / c_rat := h1
      _ = (1 / c_rat) * (|p.α| + 2 * |2 - p.k|) * lp.δ := by ring
      _ ≤ (1 / c_rat) * (2 * (|p.α| + |2 - p.k|)) * lp.δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (by positivity)) lp.hδ_pos.le
      _ = (2 / c_rat) * (|p.α| + |2 - p.k|) * lp.δ := by ring
  exact ⟨h_plane, hβ_bd⟩

/-- Helper factoring `lem_limits` for a fixed unperturbed well `(V₀, U₀, p_lim, ζ_lim, q_stop)`. -/
private lemma lem_limits_of_model {b₀ c₀ s : ℝ} (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1)
    (isDist : Bool)
    (V₀ U₀ : ℝ → ℝ) (p_lim ζ_lim q_stop : ℝ)
    (hp_pos : 0 < p_lim) (hp_lt_ζ : p_lim < ζ_lim) (hζ_lt_qs : ζ_lim < q_stop)
    (hV_stop_pos : 0 < V₀ q_stop)
    (hV_deriv : ∀ q, HasDerivAt V₀ (-U₀ q) q)
    (hV_anti_p : StrictAntiOn V₀ (Set.Icc 0 p_lim))
    (hV_nonpos_ζ : ∀ q ∈ Set.Icc 0 ζ_lim, V₀ q ≤ 0)
    (hU₀_cont : Continuous U₀)
    (hV_match : ∀ p : NormalParams, ((s = -1 ∧ c₀ = 0 ∧ p.c < 0) ↔ isDist = true) →
      wellV0 b₀ c₀ s p.c = V₀ ∧ wellU0 b₀ c₀ s p.c = U₀ ∧ wellZlim b₀ c₀ s p.c = ζ_lim)
    (hr_base : ∀ b_t > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r₀ →
      ¬ isUnavailableSide b₀ c₀ s p.c →
      ((s = -1 ∧ c₀ = 0 ∧ p.c < 0) ↔ isDist = true) ∧
      ∃ hk : 0 < p.k,
        let lp := wellLienard c₀ s hs p hk
        ∃ wr : WellRootData lp,
          |wr.p_ν - p_lim| < min (p_lim / 8) ((ζ_lim - p_lim) / 2) ∧
          (q_stop : WithTop ℝ) < wr.r_ν ∧
          (∀ Γ, IsPeriodicOrbit (normalField p) Γ → (∀ q ∈ Γ, 0 < s * q.1) →
            |lp.B| ≤ b_t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∃ C_S C_y C_β : ℝ, 0 < C_S ∧ 0 < C_y ∧ 0 < C_β ∧
      ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
        ¬ isUnavailableSide b₀ c₀ s p.c →
        ∃ hk : 0 < p.k,
          let lp := wellLienard c₀ s hs p hk
          ∃ wr : WellRootData lp,
            wellZlim b₀ c₀ s p.c < q_stop ∧ 0 < wellV0 b₀ c₀ s p.c q_stop ∧
            (q_stop : WithTop ℝ) < wr.r_ν ∧
            ∀ Γ, IsPeriodicOrbit (normalField p) Γ → (∀ q ∈ Γ, 0 < s * q.1) →
              ∀ so : SingleOval lp wr Γ,
                so.n ^ lp.k < q_stop ∧
                (∀ z ∈ Set.Icc so.m so.n,
                  so.v_pos z ≤ C_S * z * Real.sqrt (lp.σ + z ^ lp.k) ∧
                  so.v_neg z ≤ C_S * z * Real.sqrt (lp.σ + z ^ lp.k)) ∧
                (∀ z ∈ Set.Icc so.m so.n,
                  |so.v_pos z ^ 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2))| < ε ∧
                  |so.v_neg z ^ 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2))| < ε) ∧
                V₀ (so.m ^ 2) ≤ ε ∧
                |V₀ (so.m ^ 2) - V₀ (so.n ^ 2)| < ε ∧
                (∀ q_pt ∈ Γ, |q_pt.1| ≤ q_stop / lp.σ ∧ |q_pt.2| ≤ C_y * Real.sqrt (1 + |q_pt.1|)) ∧
                |p.β| / lp.σ ≤ C_β * (|p.α| + |2 - p.k|) := by
  have hqs_pos : 0 < q_stop := hp_pos.trans (hp_lt_ζ.trans hζ_lt_qs)
  let Z : ℝ := max (q_stop + 1) 4
  have hZ_ge4 : 4 ≤ Z := le_max_right _ _
  have hZ_ge1 : 1 ≤ Z := by linarith
  have hZ_pos : 0 < Z := by positivity
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  have hV_cont : Continuous V₀ := continuous_iff_continuousAt.2 fun q => (hV_deriv q).continuousAt
  obtain ⟨q_U, _, hq_U_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 (by positivity : (0 : ℝ) ≤ Z ^ 2 + 1)⟩
    (hU₀_cont.abs.continuousOn)
  let L_V : ℝ := |U₀ q_U| + 1
  have hL_V : 0 < L_V := by positivity
  have hV_lip : ∀ x y : ℝ, x ∈ Set.Icc 0 (Z ^ 2 + 1) → y ∈ Set.Icc 0 (Z ^ 2 + 1) →
      |V₀ x - V₀ y| ≤ L_V * |x - y| := by
    intro x y hx hy
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hV_deriv t).hasDerivWithinAt) (fun t ht => by
        rw [Real.norm_eq_abs, abs_neg]
        exact (hq_U_max ht).trans (by linarith)) (convex_Icc 0 (Z ^ 2 + 1)) hx hy
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      hmvt.trans (mul_le_mul_of_nonneg_right (by dsimp [L_V]; linarith) (abs_nonneg _))
  let Δ_V : ℝ := V₀ (5 / 8 * p_lim) - V₀ (3 / 4 * p_lim)
  have hΔ_V_pos : 0 < Δ_V :=
    sub_pos.2 (hV_anti_p ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
  let ε_e : ℝ := min (min (ε / 2) 1) (min (V₀ q_stop / 4) (Δ_V / 4))
  have hε_e : 0 < ε_e := lt_min (lt_min (by positivity) one_pos) (lt_min (by positivity) (by positivity))
  have hε_e1 : ε_e ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  let scale : ℝ := |b₀| + |c₀| + 4
  have hscale : 4 ≤ scale := by dsimp [scale]; linarith [abs_nonneg b₀, abs_nonneg c₀]
  have hscale_pos : 0 < scale := by positivity
  have hscale_ne : scale ≠ 0 := hscale_pos.ne'
  let ε_pow : ℝ := min (p_lim / 16) (ε_e / (32 * L_V + 32 * scale * Z ^ 2))
  have hε_pow : 0 < ε_pow := lt_min (by positivity) (by positivity)
  obtain ⟨δ_k, hδ_k_pos, hδ_k_14, hrpow⟩ := rpow_near_sq_bound hZ_ge1 hε_pow
  let U_reg_max : ℝ := 2 * scale * (1 + Z ^ 4) + 6
  let F_int_max : ℝ := Z ^ 2 * U_reg_max + 1
  let S_max : ℝ := 1 + Real.sqrt (2 * F_int_max) + 2 * Z
  have hS_max : 1 ≤ S_max := by dsimp [S_max]; linarith [Real.sqrt_nonneg (2 * F_int_max)]
  have hS_pos : 0 < S_max := by positivity
  have hS_ne : S_max ≠ 0 := hS_pos.ne'
  let b_target : ℝ := min (1 / 16) (ε_e / (32 * Z ^ 4 * S_max))
  have hb_target : 0 < b_target := lt_min (by norm_num) (by positivity)
  obtain ⟨r₀, hr₀, h_base⟩ := hr_base b_target hb_target
  let err_denom : ℝ := 64 * scale * Z ^ 6 + 64 * Z ^ 3 * S_max + 64
  have herr_denom : 64 ≤ err_denom := by dsimp [err_denom]; linarith [show 0 ≤ 64 * scale * Z ^ 6 + 64 * Z ^ 3 * S_max by positivity]
  let r : ℝ := min (min r₀ δ_k) (min (1 / 64) (min (ε_e / err_denom) ((ε_e / (200 * Z)) ^ 2)))
  have hr : 0 < r := lt_min (lt_min hr₀ hδ_k_pos) (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  let C_reg : ℝ := scale * (1 + Z ^ 3) + 6
  let C_z : ℝ := 2 * (C_reg + 2) + 4 * Z ^ 3
  have hC_z : 1 ≤ C_z := by
    dsimp [C_z, C_reg]
    have h1 : 0 ≤ scale * (1 + Z ^ 3) := by positivity
    have h2 : 0 ≤ Z ^ 3 := by positivity
    linarith
  let C_S : ℝ := C_z
  let C_y : ℝ := C_S + 2
  let z_a : ℝ := Real.sqrt (3 / 4 * p_lim)
  let z_b : ℝ := Real.sqrt (13 / 16 * p_lim)
  have hza_pos : 0 < z_a := Real.sqrt_pos.2 (by linarith)
  have hza_lt_zb : z_a < z_b := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  let c_num : ℝ := (z_b - z_a) * (p_lim / 2) * Real.sqrt (Δ_V / 2)
  have hc_num : 0 < c_num := mul_pos (mul_pos (sub_pos.2 hza_lt_zb) (by positivity)) (Real.sqrt_pos.2 (by positivity))
  let C_den : ℝ := 2 * Z * S_max
  have hC_den : 0 < C_den := by positivity
  let c_rat : ℝ := min (p_lim / 2) (c_num / C_den)
  have hc_rat : 0 < c_rat := lt_min (by positivity) (div_pos hc_num hC_den)
  let C_β : ℝ := 2 / c_rat
  refine ⟨r, hr, C_S, C_y, C_β, by linarith, by linarith, by positivity, fun p hp havail => ?_⟩
  have hp_r0 : dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r₀ :=
    hp.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨h_cond, hk, wr, hwr_p, hqr_stop, hB_le⟩ := h_base p hp_r0 havail
  let lp := wellLienard c₀ s hs p hk
  obtain ⟨hV₀_eq, hU₀_eq, hZ₀_eq⟩ := hV_match p h_cond
  have hcomp := NormalParams.norm_components_le (p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩)
  have hdist : ‖p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩‖ < r := by simpa [dist_eq_norm] using hp
  have hr1 : r ≤ 1 / 64 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_dk : r ≤ δ_k := (min_le_left _ _).trans (min_le_right _ _)
  have hr_err : r ≤ ε_e / err_denom := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_sqrt : r ≤ (ε_e / (200 * Z)) ^ 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hk_lt : |p.k - 2| < r := (hcomp.1).trans_lt hdist
  have hρ_lt : |p.ρ - 1| < r := (hcomp.2.1).trans_lt hdist
  have hb_lt : |p.b - b₀| < r := (hcomp.2.2.1).trans_lt hdist
  have hc_lt : |p.c - c₀| < r := (hcomp.2.2.2.1).trans_lt hdist
  have hd_lt : |p.d| < r := by simpa using (hcomp.2.2.2.2.1).trans_lt hdist
  have hα_lt : |p.α| < r := by simpa using (hcomp.2.2.2.2.2.1).trans_lt hdist
  have hβ_lt : |p.β| < r := by simpa using (hcomp.2.2.2.2.2.2).trans_lt hdist
  have hk_bounds : 7 / 4 ≤ lp.k ∧ lp.k ≤ 9 / 4 := by
    have hk_eq : lp.k = p.k := rfl
    have h14 : r ≤ 1 / 4 := hr1.trans (by norm_num)
    rw [hk_eq]
    constructor <;> linarith only [(abs_lt.1 hk_lt).1, (abs_lt.1 hk_lt).2, h14]
  have hk' : 0 < lp.k := hk
  have hlc : lp.c = p.c := rfl
  have hls : lp.s = s := rfl
  have hk_inv1 : (1 / lp.k) * lp.k = 1 := one_div_mul_cancel hk'.ne'
  have hk_inv2 : lp.k * (1 / lp.k) = 1 := mul_one_div_cancel hk'.ne'
  have hk_lt_dk : |lp.k - 2| < δ_k := hk_lt.trans_le hr_dk
  have hδ_le1 : lp.δ ≤ 1 := by
    have hδ_eq : lp.δ = wellDelta c₀ s p := rfl
    rw [hδ_eq]; dsimp only [wellDelta]; split_ifs with h
    · rw [Real.sqrt_le_one]
      have : |p.c| < r := by simpa [h.2.1] using hc_lt
      linarith only [abs_of_neg h.2.2, this, hr1]
    · exact le_rfl
  have hσ_le1 : lp.σ ≤ 1 := by
    simpa [LienardParams.σ] using pow_le_pow_left₀ lp.hδ_pos.le hδ_le1 2
  have hV_qs_gt : wellZlim b₀ c₀ s p.c < q_stop := hZ₀_eq.symm ▸ hζ_lt_qs
  refine ⟨hk, wr, hV_qs_gt, hV₀_eq.symm ▸ hV_stop_pos, hqr_stop, fun Γ hΓ hside_s so => ?_⟩
  let z_stop : ℝ := q_stop ^ (1 / lp.k)
  have hz_stop_pos : 0 < z_stop := Real.rpow_pos_of_pos hqs_pos _
  have hz_stop_le_Z : z_stop ≤ Z := by
    have hk_inv_le : 1 / lp.k ≤ 1 := div_le_one_of_le₀ (by linarith [hk_bounds.1]) hk.le
    calc q_stop ^ (1 / lp.k) ≤ (q_stop + 1) ^ (1 / lp.k) :=
          Real.rpow_le_rpow hqs_pos.le (by linarith) (div_nonneg zero_le_one hk.le)
      _ ≤ (q_stop + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hk_inv_le
      _ = q_stop + 1 := Real.rpow_one _
      _ ≤ Z := le_max_left _ _
  have hs_abs : |lp.s| = 1 := by
    have hls : lp.s = s := rfl
    rw [hls]; rcases hs with h1 | h1 <;> simp [h1]
  have hR_m1 : |lp.R - 1| ≤ 2 * r := by
    have : lp.R - 1 = (p.ρ - 1) - p.β * p.d := by
      change (p.ρ - p.β * p.d) - 1 = (p.ρ - 1) - p.β * p.d; ring
    rw [this]
    have htri := abs_sub (p.ρ - 1) (p.β * p.d)
    have hbd : |p.β * p.d| ≤ r := by
      rw [abs_mul]
      calc |p.β| * |p.d| ≤ r * r := mul_le_mul hβ_lt.le hd_lt.le (abs_nonneg _) hr.le
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right (by linarith only [hr1]) hr.le
        _ = r := one_mul r
    linarith only [htri, hρ_lt, hbd]
  have hR_le2 : |lp.R| ≤ 2 := by
    calc |lp.R| ≤ 1 + |lp.R - 1| := by simpa using abs_add_le 1 (lp.R - 1)
      _ ≤ 2 := by linarith only [hR_m1, hr1]
  have hbs_le : |lp.b_s| ≤ scale := by
    have hbs_eq : lp.b_s = lp.s * p.b := rfl
    rw [hbs_eq, abs_mul, hs_abs, one_mul]
    calc |p.b| ≤ |b₀| + |p.b - b₀| := by simpa using abs_add_le b₀ (p.b - b₀)
      _ ≤ |b₀| + 1 := by linarith only [hb_lt, hr1]
      _ ≤ scale := by dsimp [scale]; linarith only [abs_nonneg c₀]
  have hcs_le : |lp.c_s| ≤ scale := by
    by_cases hd_b : isDist = true
    · have hcond_p := h_cond.2 hd_b
      have : lp.c_s = -1 := by
        dsimp only [LienardParams.c_s]; rw [wellLienard_sigma_dist hcond_p, hlc, div_neg, div_self hcond_p.2.2.ne]
      rw [this, abs_neg, abs_one]; exact hscale.trans' (by norm_num)
    · have hnot_d : ¬ (s = -1 ∧ c₀ = 0 ∧ p.c < 0) := fun h => hd_b (h_cond.1 h)
      have hσ1 : lp.σ = 1 := wellLienard_sigma_fin hnot_d
      dsimp only [LienardParams.c_s]; rw [hσ1, div_one]
      calc |p.c| ≤ |c₀| + |p.c - c₀| := by simpa using abs_add_le c₀ (p.c - c₀)
        _ ≤ |c₀| + 1 := by linarith only [hc_lt, hr1]
        _ ≤ scale := by dsimp [scale]; linarith only [abs_nonneg b₀]
  have hB_bt : |lp.B| ≤ b_target := hB_le Γ hΓ hside_s
  have hB_le_116 : |lp.B| ≤ 1 / 16 := hB_bt.trans (min_le_left _ _)
  let z_end : ℝ := min so.n z_stop
  have hm_le_zend : so.m ≤ z_end := le_min (so.hm_lt_e.trans so.he_lt_n).le (by
    -- `so.m^k < wr.p_ν < ζ_lim < q_stop`, so `so.m < z_stop`!
    have hm_qs : so.m ^ lp.k < q_stop := by
      have hmk_lt_p : so.m ^ lp.k < wr.p_ν := by
        have hpow := Real.rpow_lt_rpow so.hm_pos.le so.hm_lt_e hk'
        rwa [so.he_eq, ← Real.rpow_mul (wr.hL_nonneg.trans_lt wr.hp_gt).le, hk_inv1, Real.rpow_one] at hpow
      have hp_lt_qs : wr.p_ν < q_stop := by
        linarith [(abs_lt.1 (hwr_p.trans_le (min_le_right _ _))).2, hp_lt_ζ, hζ_lt_qs]
      exact hmk_lt_p.trans hp_lt_qs
    have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos so.hm_pos _).le hm_qs (one_div_pos.2 hk')
    rw [← Real.rpow_mul so.hm_pos.le, hk_inv2, Real.rpow_one] at hpow
    exact hpow.le)
  have hzend_le_Z : z_end ≤ Z := (min_le_right _ _).trans hz_stop_le_Z
  -- Step A: `|∫ m..z, (lp.F u - u * U₀ (u^2))| < ε_e / 4` and speed `v_± ≤ S_max` on `[m, z_end]`!
  have hF_err : ∀ z ∈ Set.Icc so.m z_end,
      |∫ u in so.m..z, (lp.F u - u * U₀ (u ^ 2))| ≤ ε_e / 4 ∧
      ∫ u in so.m..z, |lp.F u| ≤ F_int_max := fun z hz =>
    lem_limits_stepA_F_err hc0_eq hs isDist U₀ hU₀_cont wr so h_cond hU₀_eq
      hZ_ge1 rfl hL_V hε_e hε_e1 hS_max rfl rfl rfl hr hr1 hr_err hr_sqrt (min_le_right _ _)
      hrpow hk_bounds hk_lt hk_lt_dk hb_lt hc_lt hd_lt hα_lt hR_m1 hR_le2 hbs_le hcs_le hδ_le1
      ⟨hz.1, hz.2.trans (min_le_left _ _)⟩ (hz.2.trans hzend_le_Z)
  have hv_nonneg : ∀ z ∈ Set.Icc so.m so.n, 0 ≤ so.v_pos z ∧ 0 ≤ so.v_neg z := fun z hz => by
    rcases eq_or_lt_of_le hz.1 with rfl | h1
    · rw [so.hv_zero.1, so.hv_zero.2.2.1]; exact ⟨le_rfl, le_rfl⟩
    · rcases eq_or_lt_of_le hz.2 with rfl | h2
      · rw [so.hv_zero.2.1, so.hv_zero.2.2.2]; exact ⟨le_rfl, le_rfl⟩
      · have := so.hv_Ioo_pos z ⟨h1, h2⟩; exact ⟨this.1.le, this.2.le⟩
  obtain ⟨hv_Smax, hv_V0_zend⟩ := lem_limits_stepBCD_energy hs V₀ U₀ hV_deriv hU₀_cont wr so
    hZ_ge4 (by linarith only [hscale]) hε_e hε_e1 hS_max le_rfl (min_le_right _ _) herr_denom rfl hr hr_err
    hk_bounds hk_lt hα_lt hB_bt hδ_le1 (min_le_left _ _) hm_le_zend hzend_le_Z hF_err hv_nonneg
  -- Step E: `so.n ^ lp.k < q_stop` (so `z_end = so.n`)!
  have hm_pow_ζ : so.m ^ lp.k < ζ_lim := by
    have hmk_lt_p : so.m ^ lp.k < wr.p_ν := by
      have hpow := Real.rpow_lt_rpow so.hm_pos.le so.hm_lt_e hk'
      rwa [so.he_eq, ← Real.rpow_mul (wr.hL_nonneg.trans_lt wr.hp_gt).le, hk_inv1, Real.rpow_one] at hpow
    linarith only [hmk_lt_p, (abs_lt.1 (hwr_p.trans_le (min_le_right _ _))).2, hp_lt_ζ]
  have hVm2_le : V₀ (so.m ^ 2) < ε_e / 4 := by
    have hm_Z : so.m ∈ Set.Icc 0 Z := ⟨so.hm_pos.le, hm_le_zend.trans hzend_le_Z⟩
    have hm_rpow := hrpow lp.k so.m hk_lt_dk hm_Z
    have hZ2 : Z ≤ Z ^ 2 := by nlinarith only [hZ_ge4]
    have hqs_Z : q_stop + 1 ≤ Z := le_max_left _ _
    have hmk_mem : so.m ^ lp.k ∈ Set.Icc 0 (Z ^ 2 + 1) := by
      have h1 : so.m ^ lp.k ≤ q_stop := by
        have hpow := Real.rpow_le_rpow so.hm_pos.le (hm_le_zend.trans (min_le_right _ _)) hk'.le
        dsimp only [z_stop] at hpow
        rwa [← Real.rpow_mul hqs_pos.le, hk_inv1, Real.rpow_one] at hpow
      exact ⟨(Real.rpow_pos_of_pos so.hm_pos _).le, by linarith only [h1, hqs_Z, hZ2]⟩
    have hm2_mem : so.m ^ 2 ∈ Set.Icc 0 (Z ^ 2 + 1) :=
      ⟨sq_nonneg _, by linarith only [pow_le_pow_left₀ hm_Z.1 hm_Z.2 2]⟩
    have hlip := hV_lip (so.m ^ 2) (so.m ^ lp.k) hm2_mem hmk_mem
    have hVmk_le0 : V₀ (so.m ^ lp.k) ≤ 0 := hV_nonpos_ζ _ ⟨hmk_mem.1, hm_pow_ζ.le⟩
    have hLε : L_V * ε_pow ≤ ε_e / 4 := by
      have h1 : ε_pow ≤ ε_e / (32 * L_V + 32 * scale * Z ^ 2) := min_le_right _ _
      have h2 : L_V * (ε_e / (32 * L_V + 32 * scale * Z ^ 2)) ≤ ε_e / 32 := by
        have hden : 32 * L_V ≤ 32 * L_V + 32 * scale * Z ^ 2 := le_add_of_nonneg_right (by positivity)
        calc L_V * (ε_e / (32 * L_V + 32 * scale * Z ^ 2))
            ≤ L_V * (ε_e / (32 * L_V)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hε_e.le (by positivity) hden) hL_V.le
          _ = ε_e / 32 := by field_simp [hL_V.ne']; try ring
      calc L_V * ε_pow ≤ L_V * (ε_e / (32 * L_V + 32 * scale * Z ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hL_V.le
        _ ≤ ε_e / 32 := h2
        _ ≤ ε_e / 4 := by linarith only [hε_e]
    have h_abs : |so.m ^ 2 - so.m ^ lp.k| < ε_pow := by simpa [abs_sub_comm] using hm_rpow.1
    linarith only [(abs_le.1 hlip).2, mul_lt_mul_of_pos_left h_abs hL_V, hVmk_le0, hLε]
  have hnk_lt_qs : so.n ^ lp.k < q_stop := by
    by_contra hle; push Not at hle
    have hzstop_le_n : z_stop ≤ so.n := by
      have hpow := Real.rpow_le_rpow hqs_pos.le hle (one_div_pos.2 hk').le
      rwa [← Real.rpow_mul (so.hm_pos.trans (so.hm_lt_e.trans so.he_lt_n)).le,
        hk_inv2, Real.rpow_one] at hpow
    have hz_end_eq : z_end = z_stop := min_eq_right hzstop_le_n
    have hz_in : z_stop ∈ Set.Icc so.m z_end := ⟨hz_end_eq ▸ hm_le_zend, hz_end_eq ▸ le_rfl⟩
    have hVz := (hv_V0_zend z_stop hz_in).1
    have hzrpow := hrpow lp.k z_stop hk_lt_dk ⟨hz_stop_pos.le, hz_stop_le_Z⟩
    have hzk_eq : z_stop ^ lp.k = q_stop := by
      dsimp only [z_stop]; rw [← Real.rpow_mul hqs_pos.le, hk_inv1, Real.rpow_one]
    rw [hzk_eq] at hzrpow
    have hZ2 : Z ≤ Z ^ 2 := by nlinarith only [hZ_ge4]
    have hqs_Z : q_stop + 1 ≤ Z := le_max_left _ _
    have hz2_mem : z_stop ^ 2 ∈ Set.Icc 0 (Z ^ 2 + 1) :=
      ⟨sq_nonneg _, by linarith only [pow_le_pow_left₀ hz_stop_pos.le hz_stop_le_Z 2]⟩
    have hqs_mem : q_stop ∈ Set.Icc 0 (Z ^ 2 + 1) :=
      ⟨hqs_pos.le, by linarith only [hqs_Z, hZ2]⟩
    have hlip := hV_lip q_stop (z_stop ^ 2) hqs_mem hz2_mem
    have hLε : L_V * ε_pow ≤ ε_e / 4 := by
      have h1 : ε_pow ≤ ε_e / (32 * L_V + 32 * scale * Z ^ 2) := min_le_right _ _
      have h2 : L_V * (ε_e / (32 * L_V + 32 * scale * Z ^ 2)) ≤ ε_e / 32 := by
        have hden : 32 * L_V ≤ 32 * L_V + 32 * scale * Z ^ 2 := le_add_of_nonneg_right (by positivity)
        calc L_V * (ε_e / (32 * L_V + 32 * scale * Z ^ 2))
            ≤ L_V * (ε_e / (32 * L_V)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hε_e.le (by positivity) hden) hL_V.le
          _ = ε_e / 32 := by field_simp [hL_V.ne']; try ring
      calc L_V * ε_pow ≤ L_V * (ε_e / (32 * L_V + 32 * scale * Z ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hL_V.le
        _ ≤ ε_e / 32 := h2
        _ ≤ ε_e / 4 := by linarith only [hε_e]
    have h_abs : |q_stop - z_stop ^ 2| < ε_pow := by simpa [abs_sub_comm] using hzrpow.1
    have hV_z2_pos : V₀ q_stop - ε_e / 4 < V₀ (z_stop ^ 2) :=
      by linarith only [(abs_le.1 hlip).2, mul_lt_mul_of_pos_left h_abs hL_V, hLε]
    have h_e4 : ε_e ≤ V₀ q_stop / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hv_neg : so.v_pos z_stop ^ 2 < 0 := by linarith only [(abs_lt.1 hVz).2, hV_z2_pos, hVm2_le, h_e4, hV_stop_pos]
    exact hv_neg.not_ge (sq_nonneg _)
  -- Therefore `z_end = so.n`!
  have hz_lt_stop : so.n < z_stop := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos (so.hm_pos.trans (so.hm_lt_e.trans so.he_lt_n)) _).le
      hnk_lt_qs (one_div_pos.2 hk')
    rwa [← Real.rpow_mul (so.hm_pos.trans (so.hm_lt_e.trans so.he_lt_n)).le,
      hk_inv2, Real.rpow_one] at hpow
  have hzend_eq : z_end = so.n := min_eq_left hz_lt_stop.le
  have hmn : so.m ≤ so.n := (so.hm_lt_e.trans so.he_lt_n).le
  have hn_le_Z : so.n ≤ Z := hzend_eq ▸ hzend_le_Z
  -- Step F.1: Energy proximity on `[m, n]`
  have hV_Icc : ∀ z ∈ Set.Icc so.m so.n,
      |so.v_pos z ^ 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2))| < ε ∧
      |so.v_neg z ^ 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2))| < ε := fun z hz => by
    have h1 := hv_V0_zend z ⟨hz.1, le_min hz.2 (hz.2.trans hz_lt_stop.le)⟩
    have h_e : ε_e ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨h1.1.trans_le (by linarith only [h_e, hε]), h1.2.trans_le (by linarith only [h_e, hε])⟩
  have hVm2_ε : V₀ (so.m ^ 2) ≤ ε := by
    have h_e : ε_e ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
    exact hVm2_le.le.trans (by linarith only [h_e, hε])
  have hVn2_ε : |V₀ (so.m ^ 2) - V₀ (so.n ^ 2)| < ε := by
    have h1 := (hV_Icc so.n (right_mem_Icc.2 hmn)).1
    rw [abs_sub_comm]; simpa [so.hv_zero.2.1] using h1
  -- Step F.2: Speed bound `so.v_± z ≤ C_S * z * √(lp.σ + z^k)` on `[m, n]`!
  have h_speed_z : ∀ z ∈ Set.Icc so.m so.n,
      so.v_pos z ≤ C_S * z * Real.sqrt (lp.σ + z ^ lp.k) ∧
      so.v_neg z ≤ C_S * z * Real.sqrt (lp.σ + z ^ lp.k) := fun z hz =>
    lem_limits_stepF2_speed hs wr so hZ_ge4 (by linarith only [hscale]) rfl rfl hC_z
      hr hr1 hk_bounds hk_lt hα_lt hR_le2 hbs_le hcs_le hB_le_116 hv_nonneg hz (hz.2.trans hn_le_Z)
  -- Step F.3–F.4: Plane bounds and `|p.β| / lp.σ ≤ C_β * (|p.α| + |2 - p.k|)`
  have hv_Smax_mn : ∀ z ∈ Set.Icc so.m so.n, so.v_pos z ≤ S_max ∧ so.v_neg z ≤ S_max := fun z hz =>
    hv_Smax z ⟨hz.1, le_min hz.2 (hz.2.trans hz_lt_stop.le)⟩
  have hv_V0_mn : ∀ z ∈ Set.Icc so.m so.n,
      |so.v_pos z ^ 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2))| < ε_e ∧
      |so.v_neg z ^ 2 - (V₀ (so.m ^ 2) - V₀ (z ^ 2))| < ε_e := fun z hz =>
    hv_V0_zend z ⟨hz.1, le_min hz.2 (hz.2.trans hz_lt_stop.le)⟩
  obtain ⟨h_plane, hβ_bd⟩ := lem_limits_stepF34_plane_beta hs V₀ p_lim q_stop hp_pos hV_anti_p wr so
    hΔ_V_pos rfl ((min_le_right _ _).trans (min_le_right _ _)) (min_le_left _ _) hS_max rfl rfl rfl rfl rfl
    hc_rat ⟨min_le_left _ _, min_le_right _ _⟩ rfl hrpow hk_lt_dk
    (hwr_p.trans_le (min_le_left _ _))
    hnk_lt_qs hn_le_Z hv_nonneg hv_Smax_mn hv_V0_mn h_speed_z
  exact ⟨hnk_lt_qs, h_speed_z, hV_Icc, hVm2_ε, hVn2_ε, h_plane, hβ_bd⟩

/-- Lemma 2.1 (`lem:limits` + `eq:plane-size`): uniform bounds on `n`, speeds `v_±`, limiting energy
equation `v_±² = V₀(m²) - V₀(z²) + o(1)`, plane size `|x| ≤ C/σ, |y| ≤ C√(1 + |x|)`, and `|β|/σ ≤ C(|α| + |2-k|)`. -/
theorem lem_limits {b₀ c₀ s : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hc0_eq : c₀ = 0 → b₀ = -2)
    (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∃ C_S C_y C_β : ℝ, 0 < C_S ∧ 0 < C_y ∧ 0 < C_β ∧
      ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
        ¬ isUnavailableSide b₀ c₀ s p.c →
        ∃ hk : 0 < p.k,
          let lp := wellLienard c₀ s hs p hk
          ∃ wr : WellRootData lp, ∃ q_stop : ℝ,
            wellZlim b₀ c₀ s p.c < q_stop ∧ 0 < wellV0 b₀ c₀ s p.c q_stop ∧
            (q_stop : WithTop ℝ) < wr.r_ν ∧
            ∀ Γ, IsPeriodicOrbit (normalField p) Γ → (∀ q ∈ Γ, 0 < s * q.1) →
              ∀ so : SingleOval lp wr Γ,
                so.n ^ lp.k < q_stop ∧
                (∀ z ∈ Set.Icc so.m so.n,
                  so.v_pos z ≤ C_S * z * Real.sqrt (lp.σ + z ^ lp.k) ∧
                  so.v_neg z ≤ C_S * z * Real.sqrt (lp.σ + z ^ lp.k)) ∧
                (∀ z ∈ Set.Icc so.m so.n,
                  |so.v_pos z ^ 2 - (wellV0 b₀ c₀ s p.c (so.m ^ 2) - wellV0 b₀ c₀ s p.c (z ^ 2))| < ε ∧
                  |so.v_neg z ^ 2 - (wellV0 b₀ c₀ s p.c (so.m ^ 2) - wellV0 b₀ c₀ s p.c (z ^ 2))| < ε) ∧
                wellV0 b₀ c₀ s p.c (so.m ^ 2) ≤ ε ∧
                |wellV0 b₀ c₀ s p.c (so.m ^ 2) - wellV0 b₀ c₀ s p.c (so.n ^ 2)| < ε ∧
                (∀ q_pt ∈ Γ, |q_pt.1| ≤ q_stop / lp.σ ∧ |q_pt.2| ≤ C_y * Real.sqrt (1 + |q_pt.1|)) ∧
                |p.β| / lp.σ ≤ C_β * (|p.α| + |2 - p.k|) := by
  by_cases hds : s = -1 ∧ c₀ = 0
  · obtain ⟨rfl, rfl⟩ := hds
    have hb0 : b₀ = -2 := hc0_eq rfl
    subst hb0
    let V₀ : ℝ → ℝ := fun q => -q ^ 2 + q ^ 3 / 3
    let U₀ : ℝ → ℝ := fun q => 2 * q - q ^ 2
    have hV_deriv : ∀ q, HasDerivAt V₀ (-U₀ q) q := fun q => by
      have h1 := ((hasDerivAt_pow 2 q).neg).add ((hasDerivAt_pow 3 q).div_const 3)
      convert h1 using 1; dsimp [U₀]; ring
    have hV_anti : StrictAntiOn V₀ (Set.Icc 0 2) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by dsimp [V₀]; fun_prop) fun q hq => ?_
      rw [interior_Icc] at hq
      rw [(hV_deriv q).deriv]
      dsimp [U₀]; nlinarith [hq.1, hq.2]
    have hV_nonpos : ∀ q ∈ Set.Icc 0 3, V₀ q ≤ 0 := fun q hq => by
      dsimp [V₀]; nlinarith [hq.1, hq.2, sq_nonneg q]
    have hV_match : ∀ p : NormalParams, ((-1 : ℝ) = -1 ∧ (0 : ℝ) = 0 ∧ p.c < 0 ↔ true = true) →
        wellV0 (-2) 0 (-1) p.c = V₀ ∧ wellU0 (-2) 0 (-1) p.c = U₀ ∧ wellZlim (-2) 0 (-1) p.c = 3 := by
      intro p hp
      have hpc : (-1 : ℝ) = -1 ∧ (0 : ℝ) = 0 ∧ p.c < 0 := hp.2 rfl
      refine ⟨funext fun q => if_pos hpc, funext fun q => if_pos hpc, if_pos hpc⟩
    have hr_base : ∀ b_t > (0 : ℝ), ∃ r₀ > (0 : ℝ),
        ∀ p : NormalParams, dist p ⟨2, 1, -2, 0, 0, 0, 0⟩ < r₀ →
          ¬ isUnavailableSide (-2) 0 (-1) p.c →
          ((-1 : ℝ) = -1 ∧ (0 : ℝ) = 0 ∧ p.c < 0 ↔ true = true) ∧
          ∃ hk : 0 < p.k,
            let lp := wellLienard 0 (-1) hs p hk
            ∃ wr : WellRootData lp,
              |wr.p_ν - 2| < min (2 / 8) ((3 - 2) / 2) ∧
              ((7 / 2 : ℝ) : WithTop ℝ) < wr.r_ν ∧
              (∀ Γ, IsPeriodicOrbit (normalField p) Γ → (∀ q ∈ Γ, 0 < (-1 : ℝ) * q.1) →
                |lp.B| ≤ b_t) := by
      intro b_t hb_t
      obtain ⟨r_wr, hr_wr, h_wr⟩ := available_well_root_structure_dist (ε := 1 / 8) (by norm_num)
      obtain ⟨r_B, hr_B, h_B⟩ := distant_well_B_bound hb_t
      refine ⟨min r_wr r_B, lt_min hr_wr hr_B, fun p hp havail => ?_⟩
      have hcp : p.c < 0 := by
        by_contra hge; push Not at hge
        exact havail ⟨rfl, Or.inr ⟨rfl, hge⟩⟩
      have hcond : (-1 : ℝ) = -1 ∧ (0 : ℝ) = 0 ∧ p.c < 0 ↔ true = true := ⟨fun _ => rfl, fun _ => ⟨rfl, rfl, hcp⟩⟩
      obtain ⟨hk, wr, hpν, _, hq_lt⟩ := h_wr p (hp.trans_le (min_le_left _ _)) hcp
      refine ⟨hcond, hk, wr, hpν.trans_le (by norm_num), hq_lt, fun Γ hΓ hside => ?_⟩
      have hside' : ∀ q ∈ Γ, q.1 < 0 := fun q hq => by linarith [hside q hq]
      exact (h_B p (hp.trans_le (min_le_right _ _)) hcp hk wr Γ hΓ hside').le
    obtain ⟨r, hr, C_S, C_y, C_β, hCS, hCy, hCβ, hmain⟩ :=
      lem_limits_of_model (b₀ := -2) (c₀ := 0) (s := -1) hc0_eq hs true V₀ U₀ 2 3 (7 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by dsimp [V₀]; norm_num)
        hV_deriv hV_anti hV_nonpos (by dsimp [U₀]; fun_prop) hV_match hr_base hε
    refine ⟨r, hr, C_S, C_y, C_β, hCS, hCy, hCβ, fun p hp havail => ?_⟩
    have hcp : p.c < 0 := by
      by_contra hge; push Not at hge
      exact havail ⟨rfl, Or.inr ⟨rfl, hge⟩⟩
    have hcond : (-1 : ℝ) = -1 ∧ (0 : ℝ) = 0 ∧ p.c < 0 ↔ true = true := ⟨fun _ => rfl, fun _ => ⟨rfl, rfl, hcp⟩⟩
    have hV_eq := (hV_match p hcond).1
    obtain ⟨hk, wr, hζ_lt, hV_pos, hwr_lt, hres⟩ := hmain p hp havail
    refine ⟨hk, wr, 7 / 2, hζ_lt, hV_pos, hwr_lt, fun Γ hΓ hside so => ?_⟩
    simpa only [hV_eq] using hres Γ hΓ hside so
  · have havail_c0 : ¬ isUnavailableSide b₀ c₀ s c₀ := by
      rintro ⟨rfl, h1 | ⟨h2, _⟩⟩
      · exact hnot_pos ⟨rfl, h1⟩
      · exact hds ⟨rfl, h2⟩
    have bv : ValidBaseParams (s * b₀) c₀ := validBaseParams_mul_side hval hs hnot_pos hds
    let V₀ : ℝ → ℝ := fun q => -q * baseF (s * b₀) c₀ q
    let U₀ : ℝ → ℝ := fun q => 1 + (s * b₀) * q + c₀ * q ^ 2
    let p_lim := baseCenterX (s * b₀) c₀
    let ζ_lim := baseFirstRoot (s * b₀) c₀
    have hp_pos : 0 < p_lim := baseCenterX_pos bv
    have hp_lt_ζ : p_lim < ζ_lim := baseCenterX_lt_baseFirstRoot bv
    let ε_p := min (p_lim / 16) ((ζ_lim - p_lim) / 4)
    have hε_p : 0 < ε_p := lt_min (by positivity) (by linarith)
    obtain ⟨r_fin, hr_fin, q_stop, hq_stop_gt, hV_stop_pos, h_fin⟩ :=
      available_well_root_structure_fin hval hs hds hnot_pos hε_p
    have hnot_dist : ∀ c : ℝ, ¬ (s = -1 ∧ c₀ = 0 ∧ c < 0) := fun _ h => hds ⟨h.1, h.2.1⟩
    have hζ_eq : ζ_lim < q_stop := by simpa [wellZlim, hnot_dist c₀, ζ_lim] using hq_stop_gt
    have hV_stop_pos' : 0 < V₀ q_stop := by simpa [wellV0, hnot_dist c₀, V₀] using hV_stop_pos
    have hV_deriv : ∀ q, HasDerivAt V₀ (-U₀ q) q := fun q => by
      convert (hasDerivAt_x_mul_baseF (s * b₀) c₀ q).neg using 1
      ext x; dsimp [V₀]; ring
    have hV_anti : StrictAntiOn V₀ (Set.Icc 0 p_lim) := by
      intro x hx y hy hxy
      simpa [V₀] using neg_lt_neg ((x_mul_baseF_strictMonoOn bv) hx hy hxy)
    have hV_nonpos : ∀ q ∈ Set.Icc 0 ζ_lim, V₀ q ≤ 0 := fun q hq => by
      dsimp [V₀]
      rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
      · simp
      · rcases eq_or_lt_of_le hq.2 with rfl | hq_lt
        · rw [baseF_baseFirstRoot bv]; ring_nf; exact le_rfl
        · have hf := baseF_pos_of_mem_Ico bv ⟨hq_pos.le, hq_lt⟩
          nlinarith
    have hV_match : ∀ p : NormalParams, ((s = -1 ∧ c₀ = 0 ∧ p.c < 0) ↔ false = true) →
        wellV0 b₀ c₀ s p.c = V₀ ∧ wellU0 b₀ c₀ s p.c = U₀ ∧ wellZlim b₀ c₀ s p.c = ζ_lim := by
      intro p _
      have hd := hnot_dist p.c
      refine ⟨funext fun q => if_neg hd, funext fun q => if_neg hd, if_neg hd⟩
    have hr_base : ∀ b_t > (0 : ℝ), ∃ r₀ > (0 : ℝ),
        ∀ p : NormalParams, dist p ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r₀ →
          ¬ isUnavailableSide b₀ c₀ s p.c →
          ((s = -1 ∧ c₀ = 0 ∧ p.c < 0) ↔ false = true) ∧
          ∃ hk : 0 < p.k,
            let lp := wellLienard c₀ s hs p hk
            ∃ wr : WellRootData lp,
              |wr.p_ν - p_lim| < min (p_lim / 8) ((ζ_lim - p_lim) / 2) ∧
              (q_stop : WithTop ℝ) < wr.r_ν ∧
              (∀ Γ, IsPeriodicOrbit (normalField p) Γ → (∀ q ∈ Γ, 0 < s * q.1) →
                |lp.B| ≤ b_t) := by
      intro b_t hb_t
      refine ⟨min r_fin b_t, lt_min hr_fin hb_t, fun p hp _ => ?_⟩
      have hcond : (s = -1 ∧ c₀ = 0 ∧ p.c < 0) ↔ false = true :=
        ⟨fun h => absurd h (hnot_dist p.c), fun h => by simp at h⟩
      obtain ⟨hk, wr, hpν, hq_lt⟩ := h_fin p (hp.trans_le (min_le_left _ _))
      have hpν' : |wr.p_ν - p_lim| < min (p_lim / 8) ((ζ_lim - p_lim) / 2) := by
        have hp_eq : wellPlim b₀ c₀ s c₀ = p_lim := if_neg (hnot_dist c₀)
        rw [hp_eq] at hpν
        exact hpν.trans_le (min_le_min (by linarith) (by linarith))
      refine ⟨hcond, hk, wr, hpν', hq_lt, fun _ _ _ => ?_⟩
      have hδ1 : (wellLienard c₀ s hs p hk).δ = 1 := by
        simp [wellLienard, wellDelta, hnot_dist p.c]
      have hcomp := NormalParams.norm_components_le (p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩)
      have hdist : ‖p - ⟨2, 1, b₀, c₀, 0, 0, 0⟩‖ < min r_fin b_t := by
        simpa [dist_eq_norm] using hp
      have hβ_lt : |p.β| < b_t := by
        have := (hcomp.2.2.2.2.2.2).trans_lt (hdist.trans_le (min_le_right _ _))
        simpa using this
      have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
      dsimp [LienardParams.B]
      rw [hδ1, div_one, abs_mul, show |(wellLienard c₀ s hs p hk).s| = 1 from hs_abs, one_mul]
      exact hβ_lt.le
    obtain ⟨r, hr, C_S, C_y, C_β, hCS, hCy, hCβ, hmain⟩ :=
      lem_limits_of_model hc0_eq hs false V₀ U₀ p_lim ζ_lim q_stop
        hp_pos hp_lt_ζ hζ_eq hV_stop_pos' hV_deriv hV_anti hV_nonpos
        (by dsimp [U₀]; fun_prop) hV_match hr_base hε
    refine ⟨r, hr, C_S, C_y, C_β, hCS, hCy, hCβ, fun p hp havail => ?_⟩
    have hV_eq := (hV_match p ⟨fun h => absurd h (hnot_dist p.c), fun h => by simp at h⟩).1
    obtain ⟨hk, wr, hζ_lt, hV_pos, hwr_lt, hres⟩ := hmain p hp havail
    refine ⟨hk, wr, q_stop, hζ_lt, hV_pos, hwr_lt, fun Γ hΓ hside so => ?_⟩
    simpa only [hV_eq] using hres Γ hΓ hside so

end TwoSaddlePairs
