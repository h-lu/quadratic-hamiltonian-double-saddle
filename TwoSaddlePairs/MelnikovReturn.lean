module

public import TwoSaddlePairs.BelowBoundary

@[expose] public section

/-!
# Below-Boundary Melnikov Return Maps (`Q_reg`, `Q_ctr`) and Area Limits

This module continues Section 3 of *Pairs of limit cycles near quadratic Hamiltonian
two-saddle loops* (`TwoSaddlePairs/BelowBoundary.lean`):

1. Conservative Liénard periodic curve and exact Melnikov integral (`conservative_lienard_periodic_curve`);
2. Regular below-boundary return map `Q_reg` (`exists_Q_reg`);
3. Elliptic-polar center return map `Q_ctr`, multiplicity transfer (`lem_mult_regular`,
   `lem_mult_center`, `lem_mult_simple_exists`), and `BC < 0` stability sign;
4. Area balance and `lem:one` (`area_balance`, `boundary_area_limits`, `lem_one`).
-/

namespace TwoSaddlePairs

open Set Filter Topology MeasureTheory

/-! ## Section 1: Conservative Liénard Periodic Curve and Melnikov Integral -/

section ConservativeCurve

lemma H_moment_neg (lam : ℝ) (i : ℤ) (s : ℝ) : H_moment lam i (-s) = H_moment lam i s := by
  unfold H_moment
  have h := intervalIntegral.integral_comp_neg (fun u : ℝ => G_dens lam i (s * u) * Real.sqrt (1 - u ^ 2))
    (a := -1) (b := 1)
  simp only [neg_neg] at h
  refine Eq.trans ?_ h
  congr 1 with u
  ring_nf

lemma theta_moment_integral {lam s₀ : ℝ} (i : ℤ) (hs₀ : |s₀| < Real.sqrt (h_bnd lam)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), G_dens lam i (s₀ * Real.sin θ) * (Real.cos θ) ^ 2 =
      2 * H_moment lam i s₀ := by
  let f : ℝ → ℝ := fun θ => G_dens lam i (s₀ * Real.sin θ) * (Real.cos θ) ^ 2
  have hf_cont_all : ∀ θ : ℝ, ContinuousAt f θ := fun θ => by
    have hlt : |s₀ * Real.sin θ| < Real.sqrt (h_bnd lam) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg s₀) (Real.abs_sin_le_one θ)).trans_lt hs₀
    have hs_cont : ContinuousAt (fun φ : ℝ => s₀ * Real.sin φ) θ :=
      Real.continuous_sin.continuousAt.const_mul s₀
    have hc_cont : ContinuousAt (fun φ : ℝ => (Real.cos φ) ^ 2) θ :=
      Real.continuous_cos.continuousAt.pow 2
    exact ((analyticAt_G_dens i hlt).continuousAt.comp_of_eq hs_cont rfl).mul hc_cont
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 hf_cont_all
  have hint_fn : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf_cont.intervalIntegrable a b
  have hper : ∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ := fun θ => by
    simp [f, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hshift : ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), f θ = ∫ θ in (-Real.pi / 2)..0, f θ := by
    have hc := intervalIntegral.integral_comp_add_right f (2 * Real.pi) (a := -Real.pi / 2) (b := 0)
    have heq : (fun x => f (x + 2 * Real.pi)) = f := funext hper
    rw [heq, show -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 by ring, zero_add] at hc
    exact hc.symm
  have hperiod_shift : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ =
      ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2), f θ := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_fn 0 (3 * Real.pi / 2)) (hint_fn (3 * Real.pi / 2) (2 * Real.pi))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_fn (-Real.pi / 2) 0) (hint_fn 0 (3 * Real.pi / 2))
    rw [← h1, hshift, add_comm, h2]
  have hsplit : ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2), f θ =
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2), f θ) +
        (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), f θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_fn (-Real.pi / 2) (Real.pi / 2)) (hint_fn (Real.pi / 2) (3 * Real.pi / 2))).symm
  have hright : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), f θ =
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2), f θ := by
    have hc := intervalIntegral.integral_comp_sub_left f Real.pi (a := Real.pi / 2) (b := 3 * Real.pi / 2)
    have hpi : ∀ φ : ℝ, f (Real.pi - φ) = f φ := fun φ => by
      simp [f, Real.sin_pi_sub, Real.cos_pi_sub]
    simp only [hpi] at hc
    rw [show Real.pi - 3 * Real.pi / 2 = -Real.pi / 2 by ring,
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hc
    exact hc
  have hleft : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), f θ = H_moment lam i s₀ := by
    let g : ℝ → ℝ := fun u => G_dens lam i (s₀ * u) * Real.sqrt (1 - u ^ 2)
    have hsub : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), f θ =
        ∫ θ in (-Real.pi / 2)..(Real.pi / 2), g (Real.sin θ) * Real.cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos_nn : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hsq : Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
        rw [show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by nlinarith [Real.sin_sq_add_cos_sq θ]]
        exact Real.sqrt_sq hcos_nn
      dsimp only [f, g]
      rw [hsq, mul_assoc]; ring_nf
    have hg_cont : ContinuousOn g (Real.sin '' uIcc (-Real.pi / 2) (Real.pi / 2)) := by
      have himg : Real.sin '' uIcc (-Real.pi / 2) (Real.pi / 2) ⊆ Set.Icc (-1 : ℝ) 1 := by
        rintro _ ⟨θ, _, rfl⟩; exact Real.sin_mem_Icc θ
      refine ContinuousOn.mono ?_ himg
      intro u hu
      have hlt : |s₀ * u| < Real.sqrt (h_bnd lam) := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg s₀) (abs_le.2 hu)).trans_lt hs₀
      exact (((analyticAt_G_dens i hlt).continuousAt.comp
        (continuousAt_id.const_mul s₀)).mul
        (continuousAt_const.sub (continuousAt_id.pow 2)).sqrt).continuousWithinAt
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := -Real.pi / 2) (b := Real.pi / 2)
      (f := Real.sin) (f' := Real.cos) (g := g)
      (fun θ _ => Real.hasDerivAt_sin θ) Real.continuous_cos.continuousOn hg_cont
    dsimp only [Function.comp_def] at hcomp
    rw [hsub, hcomp, show Real.sin (-Real.pi / 2) = -1 by simp [neg_div],
      show Real.sin (Real.pi / 2) = 1 by simp]
    rfl
  change ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 2 * H_moment lam i s₀
  rw [hperiod_shift, hsplit, hright, hleft, two_mul]

private lemma contDiff_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf' : ContDiff ℝ (⊤ : ℕ∞) f') (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) :
    ContDiff ℝ (⊤ : ℕ∞) f :=
  contDiff_infty_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, by
    rw [show deriv f = f' from funext fun x => (hd x).deriv]; exact hf'⟩

private lemma conservative_curve_tau_bij {τ' : ℝ → ℝ}
    (hτ'_cd : ContDiff ℝ (⊤ : ℕ∞) τ') (hτ'_pos : ∀ θ : ℝ, 0 < τ' θ)
    (hτ'_per : ∀ θ : ℝ, τ' (θ + 2 * Real.pi) = τ' θ) :
    let τ : ℝ → ℝ := fun θ => ∫ φ in (0 : ℝ)..θ, τ' φ
    let T₀ : ℝ := τ (2 * Real.pi)
    0 < T₀ ∧ StrictMono τ ∧ Function.Bijective τ ∧
    (∀ θ : ℝ, τ (θ + 2 * Real.pi) = τ θ + T₀) ∧
    (∀ θ : ℝ, HasDerivAt τ (τ' θ) θ) ∧ ContDiff ℝ (⊤ : ℕ∞) τ := by
  intro τ T₀
  have hτ_der : ∀ θ : ℝ, HasDerivAt τ (τ' θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right (hτ'_cd.continuous.intervalIntegrable 0 θ)
      (hτ'_cd.continuous.stronglyMeasurableAtFilter _ _) hτ'_cd.continuous.continuousAt
  have hτ_cd : ContDiff ℝ (⊤ : ℕ∞) τ := contDiff_of_hasDerivAt hτ'_cd hτ_der
  have hτ_mono : StrictMono τ :=
    strictMono_of_deriv_pos fun θ => by rw [(hτ_der θ).deriv]; exact hτ'_pos θ
  have hT₀_pos : 0 < T₀ := by
    have h0 : τ 0 = 0 := intervalIntegral.integral_same
    rw [← h0]; exact hτ_mono Real.two_pi_pos
  have hτ_per : ∀ θ : ℝ, τ (θ + 2 * Real.pi) = τ θ + T₀ := fun θ => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hτ'_cd.continuous.intervalIntegrable (μ := volume) 0 θ)
      (hτ'_cd.continuous.intervalIntegrable (μ := volume) θ (θ + 2 * Real.pi))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hτ'_cd.continuous.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hτ'_cd.continuous.intervalIntegrable (μ := volume) (2 * Real.pi) (θ + 2 * Real.pi))
    have h3 : ∫ φ in (2 * Real.pi)..(θ + 2 * Real.pi), τ' φ = ∫ φ in (0 : ℝ)..θ, τ' φ := by
      have hc := intervalIntegral.integral_comp_add_right τ' (2 * Real.pi) (a := 0) (b := θ)
      simp only [zero_add, hτ'_per] at hc
      exact hc.symm
    change τ (θ + 2 * Real.pi) = τ θ + T₀
    dsimp [τ, T₀] at hadd h2 h3 ⊢
    linarith [hadd, h2, h3]
  have hτ_surj : Function.Surjective τ := by
    have h_nat : ∀ n : ℕ, τ (n * (2 * Real.pi)) = n * T₀ ∧
        τ (-((n : ℝ) * (2 * Real.pi))) = -(n : ℝ) * T₀ := by
      intro n
      induction n with
      | zero => simp [τ, intervalIntegral.integral_same]
      | succ n ih =>
        constructor
        · rw [Nat.cast_succ, add_mul, one_mul, hτ_per, ih.1]; ring
        · have hstep : -(((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi = -((n : ℝ) * (2 * Real.pi)) := by
            push_cast; ring
          have hp := hτ_per (-(((n + 1 : ℕ) : ℝ) * (2 * Real.pi)))
          rw [hstep, ih.2] at hp
          calc τ (-(((n + 1 : ℕ) : ℝ) * (2 * Real.pi))) = -(n : ℝ) * T₀ - T₀ := by linarith
            _ = -(((n + 1 : ℕ) : ℝ)) * T₀ := by push_cast; ring
    have htop : Tendsto τ atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨n, hn⟩ := exists_nat_gt (M / T₀)
      refine ⟨n * (2 * Real.pi), fun θ hθ => ?_⟩
      have hle := hτ_mono.monotone hθ
      rw [(h_nat n).1] at hle
      exact ((div_lt_iff₀ hT₀_pos).1 hn).le.trans hle
    have hbot : Tendsto τ atBot atBot := by
      rw [tendsto_atBot_atBot]
      intro M
      obtain ⟨n, hn⟩ := exists_nat_gt (-M / T₀)
      refine ⟨-((n : ℝ) * (2 * Real.pi)), fun θ hθ => ?_⟩
      have hle := hτ_mono.monotone hθ
      rw [(h_nat n).2] at hle
      linarith [(div_lt_iff₀ hT₀_pos).1 hn]
    exact hτ_cd.continuous.surjective htop hbot
  exact ⟨hT₀_pos, hτ_mono, ⟨hτ_mono.injective, hτ_surj⟩, hτ_per, hτ_der, hτ_cd⟩

private noncomputable def mcQ (lam s₀ p θ : ℝ) : ℝ :=
  p * (1 + w_param lam (s₀ * Real.sin θ))

private noncomputable def mcZ (lam s₀ p θ : ℝ) : ℝ :=
  Real.sqrt (mcQ lam s₀ p θ)

private noncomputable def mcV (u₀ θ : ℝ) : ℝ :=
  u₀ * Real.cos θ

private noncomputable def mcTau' (lam s₀ p c_p θ : ℝ) : ℝ :=
  (p / (2 * Real.sqrt c_p * mcZ lam s₀ p θ)) * deriv (w_param lam) (s₀ * Real.sin θ)

private lemma conservative_curve_smooth_pieces {lam s₀ p c_p : ℝ}
    (hp_pos : 0 < p) (hc_pos : 0 < c_p) (hs₀_lt : |s₀| < Real.sqrt (h_bnd lam)) :
    (∀ θ, |s₀ * Real.sin θ| < Real.sqrt (h_bnd lam)) ∧
    (∀ θ, 0 < 1 + w_param lam (s₀ * Real.sin θ)) ∧
    (∀ θ, 0 < mcQ lam s₀ p θ) ∧ (∀ θ, 0 < mcZ lam s₀ p θ) ∧
    ContDiff ℝ (⊤ : ℕ∞) (mcQ lam s₀ p) ∧ ContDiff ℝ (⊤ : ℕ∞) (mcZ lam s₀ p) ∧
    ContDiff ℝ (⊤ : ℕ∞) (mcTau' lam s₀ p c_p) ∧ (∀ θ, 0 < mcTau' lam s₀ p c_p θ) := by
  have habs : ∀ θ, |s₀ * Real.sin θ| < Real.sqrt (h_bnd lam) := fun θ => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg s₀) (Real.abs_sin_le_one θ)).trans_lt hs₀_lt
  have h1w : ∀ θ, 0 < 1 + w_param lam (s₀ * Real.sin θ) := fun θ => one_add_w_param_pos (habs θ)
  have hq_pos : ∀ θ, 0 < mcQ lam s₀ p θ := fun θ => mul_pos hp_pos (h1w θ)
  have hz_pos : ∀ θ, 0 < mcZ lam s₀ p θ := fun θ => Real.sqrt_pos.2 (hq_pos θ)
  have hsin_cd : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => s₀ * Real.sin θ) :=
    contDiff_const.mul Real.contDiff_sin
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => w_param lam (s₀ * Real.sin θ)) := by
    rw [contDiff_iff_contDiffAt]
    intro θ
    exact ((contDiffAt_w_param (habs θ)).of_le le_top).comp (f := fun φ : ℝ => s₀ * Real.sin φ)
      θ hsin_cd.contDiffAt
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) (mcQ lam s₀ p) := contDiff_const.mul (contDiff_const.add hw_cd)
  have hz_cd : ContDiff ℝ (⊤ : ℕ∞) (mcZ lam s₀ p) := hq_cd.sqrt fun θ => (hq_pos θ).ne'
  have hdw_cd : ContDiff ℝ (⊤ : ℕ∞) (fun θ => deriv (w_param lam) (s₀ * Real.sin θ)) := by
    rw [contDiff_iff_contDiffAt]
    intro θ
    exact ((analyticAt_w_param (habs θ)).deriv.contDiffAt.of_le le_top).comp
      (f := fun φ : ℝ => s₀ * Real.sin φ) θ hsin_cd.contDiffAt
  have hτ'_cd : ContDiff ℝ (⊤ : ℕ∞) (mcTau' lam s₀ p c_p) :=
    (contDiff_const.div (contDiff_const.mul hz_cd) fun θ =>
      mul_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 hc_pos).ne') (hz_pos θ).ne').mul hdw_cd
  have hτ'_pos : ∀ θ, 0 < mcTau' lam s₀ p c_p θ := fun θ =>
    mul_pos (div_pos hp_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hc_pos)) (hz_pos θ)))
      (deriv_w_param_pos (habs θ))
  exact ⟨habs, h1w, hq_pos, hz_pos, hq_cd, hz_cd, hτ'_cd, hτ'_pos⟩

private lemma hasDerivAt_mcZ {lam s₀ p c_p u₀ θ : ℝ} (hp_pos : 0 < p) (hc_pos : 0 < c_p)
    (hs₀_eq : s₀ = u₀ / Real.sqrt c_p) (habs : |s₀ * Real.sin θ| < Real.sqrt (h_bnd lam)) :
    HasDerivAt (mcZ lam s₀ p) (mcTau' lam s₀ p c_p θ * mcV u₀ θ) θ := by
  have h1w : 0 < 1 + w_param lam (s₀ * Real.sin θ) := one_add_w_param_pos habs
  have hq_pos : 0 < mcQ lam s₀ p θ := mul_pos hp_pos h1w
  have hz_pos : 0 < mcZ lam s₀ p θ := Real.sqrt_pos.2 hq_pos
  have hwa := (analyticAt_w_param habs).differentiableAt.hasDerivAt
  have hsa : HasDerivAt (fun φ => s₀ * Real.sin φ) (s₀ * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul s₀
  have hcomp : HasDerivAt (fun φ => w_param lam (s₀ * Real.sin φ))
      (deriv (w_param lam) (s₀ * Real.sin θ) * (s₀ * Real.cos θ)) θ :=
    HasDerivAt.comp (h₂ := w_param lam) (h := fun φ => s₀ * Real.sin φ) θ hwa hsa
  have hq_d : HasDerivAt (mcQ lam s₀ p)
      (p * (deriv (w_param lam) (s₀ * Real.sin θ) * (s₀ * Real.cos θ))) θ :=
    (hcomp.const_add 1).const_mul p
  refine (hq_d.sqrt hq_pos.ne').congr_deriv ?_
  change p * (deriv (w_param lam) (s₀ * Real.sin θ) * (s₀ * Real.cos θ)) / (2 * mcZ lam s₀ p θ) =
    mcTau' lam s₀ p c_p θ * mcV u₀ θ
  dsimp only [mcTau', mcV]; rw [hs₀_eq]
  ring

private lemma conservative_curve_theta_dz {b₀ c₀ s c u₀ s₀ : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c) (hu₀_pos : 0 < u₀)
    (hs₀_sq : s₀ ^ 2 = u₀ ^ 2 / wellCp b₀ c₀ s c)
    (hs₀_lt : |s₀| < Real.sqrt (h_bnd (wellLam b₀ c₀ s c)))
    (hs₀_eq : s₀ = u₀ / Real.sqrt (wellCp b₀ c₀ s c)) :
    (∀ θ, mcV u₀ θ ^ 2 + wellV0 b₀ c₀ s c (mcQ (wellLam b₀ c₀ s c) s₀ (wellPlim b₀ c₀ s c) θ) =
      wellHctr b₀ c₀ s c + u₀ ^ 2) ∧
    (∀ θ, HasDerivAt (mcZ (wellLam b₀ c₀ s c) s₀ (wellPlim b₀ c₀ s c))
      (mcTau' (wellLam b₀ c₀ s c) s₀ (wellPlim b₀ c₀ s c) (wellCp b₀ c₀ s c) θ * mcV u₀ θ) θ) := by
  obtain ⟨hp_pos, hc_pos, _, _, _, hU, _⟩ := wellModel_scaling hval hs havail
  obtain ⟨habs, _, _, _, _, _, _, _⟩ := conservative_curve_smooth_pieces hp_pos hc_pos hs₀_lt
  refine ⟨fun θ => ?_, fun θ => hasDerivAt_mcZ hp_pos hc_pos hs₀_eq (habs θ)⟩
  · have hV := hU (1 + w_param (wellLam b₀ c₀ s c) (s₀ * Real.sin θ))
    change wellV0 b₀ c₀ s c (mcQ (wellLam b₀ c₀ s c) s₀ (wellPlim b₀ c₀ s c) θ) - wellHctr b₀ c₀ s c =
      wellCp b₀ c₀ s c * U0 (wellLam b₀ c₀ s c) (1 + w_param (wellLam b₀ c₀ s c) (s₀ * Real.sin θ)) at hV
    have hcp_mul : wellCp b₀ c₀ s c * (s₀ ^ 2 * Real.sin θ ^ 2) = u₀ ^ 2 * Real.sin θ ^ 2 := by
      rw [hs₀_sq, ← mul_assoc, mul_div_cancel₀ _ hc_pos.ne']
    rw [U0_one_add_w_param (habs θ), mul_pow, hcp_mul] at hV
    have hsc : u₀ ^ 2 * Real.cos θ ^ 2 + u₀ ^ 2 * Real.sin θ ^ 2 = u₀ ^ 2 := by
      rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    dsimp [mcV]; linarith

private lemma conservative_curve_theta_ode {b₀ c₀ s c u₀ s₀ : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c) (hu₀_pos : 0 < u₀)
    (hs₀_sq : s₀ ^ 2 = u₀ ^ 2 / wellCp b₀ c₀ s c)
    (hs₀_lt : |s₀| < Real.sqrt (h_bnd (wellLam b₀ c₀ s c)))
    (hs₀_eq : s₀ = u₀ / Real.sqrt (wellCp b₀ c₀ s c)) :
    let p := wellPlim b₀ c₀ s c
    let c_p := wellCp b₀ c₀ s c
    let lam := wellLam b₀ c₀ s c
    (∀ θ, mcV u₀ θ ^ 2 + wellV0 b₀ c₀ s c (mcQ lam s₀ p θ) = wellHctr b₀ c₀ s c + u₀ ^ 2) ∧
    (∀ θ, HasDerivAt (mcZ lam s₀ p) (mcTau' lam s₀ p c_p θ * mcV u₀ θ) θ) ∧
    (∀ θ, HasDerivAt (mcV u₀) (F_fam (baseFParam b₀ c₀ s c) (mcZ lam s₀ p θ) * mcTau' lam s₀ p c_p θ) θ) := by
  intro p c_p lam
  obtain ⟨hp_pos, hc_pos, _, _, _, _, _⟩ := wellModel_scaling hval hs havail
  obtain ⟨_, _, hq_pos, _, _, hz_cd, hτ'_cd, _⟩ := conservative_curve_smooth_pieces hp_pos hc_pos hs₀_lt
  obtain ⟨hV_id, hdz⟩ := conservative_curve_theta_dz hval hs havail hu₀_pos hs₀_sq hs₀_lt hs₀_eq
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) (mcV u₀) := contDiff_const.mul Real.contDiff_cos
  have hfp0 : baseFParam b₀ c₀ s c 0 = 2 := by
    by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0 <;> simp [baseFParam, hdist]
  have hF_eq : ∀ x : ℝ, F_fam (baseFParam b₀ c₀ s c) x = x * wellU0 b₀ c₀ s c (x ^ 2) := fun x => by
    have hzp : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by norm_cast
    dsimp [F_fam]; rw [hfp0, hzp]; congr 1
    by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
    · simp [U_fam, baseFParam, wellU0, hdist]; ring
    · simp [U_fam, baseFParam, wellU0, hdist]
  have hdense : Dense {θ : ℝ | mcV u₀ θ ≠ 0} := by
    rw [Metric.dense_iff]
    intro θ ε hε
    by_cases hc0 : Real.cos θ = 0
    · refine ⟨θ + min (ε / 2) (Real.pi / 4), ?_, ?_⟩
      · rw [Metric.mem_ball, dist_self_add_left, Real.norm_of_nonneg (by positivity)]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      · have hsin_nz : Real.sin θ ≠ 0 := by
          intro h; have := Real.sin_sq_add_cos_sq θ; rw [h, hc0] at this; norm_num at this
        rw [Set.mem_ofPred_eq]
        dsimp [mcV]; rw [Real.cos_add, hc0, zero_mul, zero_sub]
        have hlt1 : min (ε / 2) (Real.pi / 4) ∈ Set.Ioo 0 Real.pi :=
          ⟨lt_min (half_pos hε) (by positivity), (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])⟩
        exact mul_ne_zero hu₀_pos.ne' (neg_ne_zero.2 (mul_ne_zero hsin_nz
          (Real.sin_pos_of_mem_Ioo hlt1).ne'))
    · exact ⟨θ, Metric.mem_ball_self hε, fun h => hc0 ((mul_eq_zero.1 h).resolve_left hu₀_pos.ne')⟩
  have hwellU0_cont : Continuous (wellU0 b₀ c₀ s c) := by
    by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
    · have h : wellU0 b₀ c₀ s c = fun x => 2 * x - x ^ 2 := funext fun x => if_pos hdist
      rw [h]; fun_prop
    · have h : wellU0 b₀ c₀ s c = fun x => 1 + (s * b₀) * x + c₀ * x ^ 2 := funext fun x => if_neg hdist
      rw [h]; fun_prop
  have hrhs_cont : Continuous (fun θ => F_fam (baseFParam b₀ c₀ s c) (mcZ lam s₀ p θ) * mcTau' lam s₀ p c_p θ) := by
    simp_rw [hF_eq]
    exact (hz_cd.continuous.mul (hwellU0_cont.comp (hz_cd.continuous.pow 2))).mul hτ'_cd.continuous
  have heq_fn : (fun θ => deriv (mcV u₀) θ) =
      fun θ => F_fam (baseFParam b₀ c₀ s c) (mcZ lam s₀ p θ) * mcTau' lam s₀ p c_p θ := by
    refine Continuous.ext_on hdense (hv_cd.continuous_deriv (by simp)) hrhs_cont fun θ hθ => ?_
    have hd_const : HasDerivAt (fun φ => mcV u₀ φ ^ 2 + wellV0 b₀ c₀ s c (mcZ lam s₀ p φ ^ 2)) 0 θ := by
      have heq : (fun φ => mcV u₀ φ ^ 2 + wellV0 b₀ c₀ s c (mcZ lam s₀ p φ ^ 2)) =
          fun _ => wellHctr b₀ c₀ s c + u₀ ^ 2 := funext fun φ => by
        rw [show mcZ lam s₀ p φ ^ 2 = mcQ lam s₀ p φ from Real.sq_sqrt (hq_pos φ).le]
        exact hV_id φ
      rw [heq]; exact hasDerivAt_const θ _
    have hd_lhs : HasDerivAt (fun φ => mcV u₀ φ ^ 2 + wellV0 b₀ c₀ s c (mcZ lam s₀ p φ ^ 2))
        (2 * mcV u₀ θ * deriv (mcV u₀) θ -
          wellU0 b₀ c₀ s c (mcZ lam s₀ p θ ^ 2) * (2 * mcZ lam s₀ p θ * (mcTau' lam s₀ p c_p θ * mcV u₀ θ))) θ := by
      have hv2 := (hv_cd.differentiable (by simp) θ).hasDerivAt.pow 2
      have hz2 : HasDerivAt (fun φ => mcZ lam s₀ p φ ^ 2)
          (2 * mcZ lam s₀ p θ * (mcTau' lam s₀ p c_p θ * mcV u₀ θ)) θ :=
        ((hdz θ).pow 2).congr_deriv (by ring)
      have hV_d := (hasDerivAt_wellV0 b₀ c₀ s c (mcZ lam s₀ p θ ^ 2)).comp θ hz2
      exact (hv2.add hV_d).congr_deriv (by ring)
    have hzero := hd_lhs.unique hd_const
    rw [hF_eq]
    have hmul : 2 * mcV u₀ θ * (deriv (mcV u₀) θ -
        mcZ lam s₀ p θ * wellU0 b₀ c₀ s c (mcZ lam s₀ p θ ^ 2) * mcTau' lam s₀ p c_p θ) = 0 := by linarith only [hzero]
    have hnz : (2 * mcV u₀ θ) ≠ 0 := mul_ne_zero two_ne_zero hθ
    linarith [(mul_eq_zero.1 hmul).resolve_left hnz]
  refine ⟨hV_id, hdz, fun θ => ?_⟩
  exact (hv_cd.differentiable (by simp) θ).hasDerivAt.congr_deriv (congrFun heq_fn θ)

private lemma conservative_curve_melnikov {b₀ c₀ s c u₀ s₀ : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c) (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ ^ 2 < -wellHctr b₀ c₀ s c)
    (hs₀_pos : 0 < s₀) (hs₀_sq : s₀ ^ 2 = u₀ ^ 2 / wellCp b₀ c₀ s c)
    (hs₀_lt : s₀ < Real.sqrt (h_bnd (wellLam b₀ c₀ s c))) :
    let p := wellPlim b₀ c₀ s c
    let c_p := wellCp b₀ c₀ s c
    let lam := wellLam b₀ c₀ s c
    ∀ w : ℝ × ℝ × ℝ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          G_fam 2 w 1 (mcZ lam s₀ p θ) * mcV u₀ θ ^ 2 * mcTau' lam s₀ p c_p θ =
        u₀ ^ 2 * Real.sqrt (p / c_p) * K_norm lam 0 (u₀ ^ 2 / c_p) *
          mRatio b₀ c₀ s c w.1 w.2.1 w.2.2 (wellHctr b₀ c₀ s c + u₀ ^ 2) := by
  intro p c_p lam w
  obtain ⟨hp_pos, hc_pos, _, _, _, _, _⟩ := wellModel_scaling hval hs havail
  have habs_lt : |s₀| < Real.sqrt (h_bnd lam) := by rwa [abs_of_pos hs₀_pos]
  obtain ⟨_, h1w_pos, hq_pos, _, hq_cd, _, hτ'_cd, _⟩ :=
    conservative_curve_smooth_pieces hp_pos hc_pos habs_lt
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) (mcV u₀) := contDiff_const.mul Real.contDiff_cos
  have h_i_int : ∀ i : ℤ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), mcQ lam s₀ p θ ^ (i : ℝ) * mcV u₀ θ ^ 2 * mcTau' lam s₀ p c_p θ =
        u₀ ^ 2 * Real.sqrt (p / c_p) * p ^ (i : ℝ) * K_norm lam i (u₀ ^ 2 / c_p) := by
    intro i
    have hintegrand : ∀ θ : ℝ, mcQ lam s₀ p θ ^ (i : ℝ) * mcV u₀ θ ^ 2 * mcTau' lam s₀ p c_p θ =
        (u₀ ^ 2 * Real.sqrt (p / c_p) * p ^ (i : ℝ) / 2) *
          (G_dens lam i (s₀ * Real.sin θ) * Real.cos θ ^ 2) := fun θ => by
      have h1wp := h1w_pos θ
      have hz2 : mcZ lam s₀ p θ = Real.sqrt p * (1 + w_param lam (s₀ * Real.sin θ)) ^ (1 / 2 : ℝ) := by
        dsimp [mcZ, mcQ]; rw [Real.sqrt_mul hp_pos.le]; congr 1; exact Real.sqrt_eq_rpow _
      have hqr : mcQ lam s₀ p θ ^ (i : ℝ) = p ^ (i : ℝ) * (1 + w_param lam (s₀ * Real.sin θ)) ^ (i : ℝ) := by
        dsimp [mcQ]; exact Real.mul_rpow hp_pos.le h1wp.le
      have hrsub : (1 + w_param lam (s₀ * Real.sin θ)) ^ (i : ℝ) /
          (1 + w_param lam (s₀ * Real.sin θ)) ^ (1 / 2 : ℝ) =
          (1 + w_param lam (s₀ * Real.sin θ)) ^ ((i : ℝ) - 1 / 2) := (Real.rpow_sub h1wp _ _).symm
      have hsqrt_div : Real.sqrt p / Real.sqrt c_p = Real.sqrt (p / c_p) :=
        (Real.sqrt_div hp_pos.le c_p).symm
      have hpc : p / (2 * Real.sqrt c_p * Real.sqrt p) = Real.sqrt (p / c_p) / 2 := by
        have hsqp : p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp_pos.le).symm
        calc p / (2 * Real.sqrt c_p * Real.sqrt p)
            = (Real.sqrt p * Real.sqrt p) / (2 * Real.sqrt c_p * Real.sqrt p) := by rw [← hsqp]
          _ = (Real.sqrt p / Real.sqrt c_p) / 2 := by
            field_simp [(Real.sqrt_pos.2 hc_pos).ne', (Real.sqrt_pos.2 hp_pos).ne']
          _ = Real.sqrt (p / c_p) / 2 := by rw [hsqrt_div]
      dsimp [G_dens, mcV, mcTau']
      rw [hz2, hqr, mul_pow, ← hrsub]
      have hfactor : p / (2 * Real.sqrt c_p * (Real.sqrt p * (1 + w_param lam (s₀ * Real.sin θ)) ^ (1 / 2 : ℝ))) =
          (Real.sqrt (p / c_p) / 2) * ((1 + w_param lam (s₀ * Real.sin θ)) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [← hpc]; ring
      rw [hfactor]
      have hdiv_rpow : (1 + w_param lam (s₀ * Real.sin θ)) ^ (i : ℝ) *
          ((1 + w_param lam (s₀ * Real.sin θ)) ^ (1 / 2 : ℝ))⁻¹ =
          (1 + w_param lam (s₀ * Real.sin θ)) ^ (i : ℝ) /
            (1 + w_param lam (s₀ * Real.sin θ)) ^ (1 / 2 : ℝ) := (div_eq_mul_inv _ _).symm
      calc p ^ (i : ℝ) * (1 + w_param lam (s₀ * Real.sin θ)) ^ (i : ℝ) *
            (u₀ ^ 2 * Real.cos θ ^ 2) *
            ((Real.sqrt (p / c_p) / 2 * ((1 + w_param lam (s₀ * Real.sin θ)) ^ (1 / 2 : ℝ))⁻¹) *
              deriv (w_param lam) (s₀ * Real.sin θ))
          = (u₀ ^ 2 * Real.sqrt (p / c_p) * p ^ (i : ℝ) / 2) *
              ((1 + w_param lam (s₀ * Real.sin θ)) ^ (i : ℝ) *
                ((1 + w_param lam (s₀ * Real.sin θ)) ^ (1 / 2 : ℝ))⁻¹ *
                deriv (w_param lam) (s₀ * Real.sin θ) * Real.cos θ ^ 2) := by ring
        _ = _ := by rw [hdiv_rpow]
    rw [show (fun θ => mcQ lam s₀ p θ ^ (i : ℝ) * mcV u₀ θ ^ 2 * mcTau' lam s₀ p c_p θ) =
        fun θ => (u₀ ^ 2 * Real.sqrt (p / c_p) * p ^ (i : ℝ) / 2) *
          (G_dens lam i (s₀ * Real.sin θ) * Real.cos θ ^ 2) from funext hintegrand,
      intervalIntegral.integral_const_mul, theta_moment_integral i habs_lt]
    have hK_eq : H_moment lam i s₀ = K_norm lam i (u₀ ^ 2 / c_p) := by
      have hnn : 0 ≤ u₀ ^ 2 / c_p := by positivity
      have hsq : Real.sqrt (u₀ ^ 2 / c_p) = s₀ := by
        dsimp only [c_p]; rw [← hs₀_sq, Real.sqrt_sq hs₀_pos.le]
      rw [K_norm, if_pos hnn, hsq]
    rw [hK_eq]; ring
  have hi_cont : ∀ i : ℤ,
      IntervalIntegrable (fun θ => mcQ lam s₀ p θ ^ (i : ℝ) * mcV u₀ θ ^ 2 * mcTau' lam s₀ p c_p θ)
        volume 0 (2 * Real.pi) := fun i =>
    (((hq_cd.continuous.rpow_const fun θ => Or.inl (hq_pos θ).ne').mul
      (hv_cd.continuous.pow 2)).mul hτ'_cd.continuous).intervalIntegrable 0 (2 * Real.pi)
  have hsum : ∀ θ : ℝ, G_fam 2 w 1 (mcZ lam s₀ p θ) * mcV u₀ θ ^ 2 * mcTau' lam s₀ p c_p θ =
      w.1 * (mcQ lam s₀ p θ ^ ((0 : ℤ) : ℝ) * mcV u₀ θ ^ 2 * mcTau' lam s₀ p c_p θ) +
      w.2.1 * (mcQ lam s₀ p θ ^ ((1 : ℤ) : ℝ) * mcV u₀ θ ^ 2 * mcTau' lam s₀ p c_p θ) +
      w.2.2 * (mcQ lam s₀ p θ ^ ((-1 : ℤ) : ℝ) * mcV u₀ θ ^ 2 * mcTau' lam s₀ p c_p θ) := fun θ => by
    have hz2 : mcZ lam s₀ p θ ^ (2 : ℝ) = mcQ lam s₀ p θ := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact Real.sq_sqrt (hq_pos θ).le
    dsimp [G_fam]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg]
    rw [hz2, Real.rpow_zero, Real.rpow_one, Real.rpow_neg_one (mcQ lam s₀ p θ), div_eq_mul_inv]
    ring
  have hK0_pos : 0 < K_norm lam 0 (u₀ ^ 2 / c_p) :=
    K_norm_pos ⟨by positivity, (div_lt_iff₀ hc_pos).2 (by linarith [hu₀_lt, (wellModel_scaling hval hs havail).2.2.2.2.2.2])⟩
  have hK1 : K_norm lam 1 (u₀ ^ 2 / c_p) = K_norm lam 0 (u₀ ^ 2 / c_p) * ξ_norm lam (u₀ ^ 2 / c_p) := by
    dsimp [ξ_norm]; rw [mul_div_cancel₀ _ hK0_pos.ne']
  have hKm1 : K_norm lam (-1) (u₀ ^ 2 / c_p) = K_norm lam 0 (u₀ ^ 2 / c_p) * η_norm lam (u₀ ^ 2 / c_p) := by
    dsimp [η_norm]; rw [mul_div_cancel₀ _ hK0_pos.ne']
  have hm_eq : mRatio b₀ c₀ s c w.1 w.2.1 w.2.2 (wellHctr b₀ c₀ s c + u₀ ^ 2) =
      w.1 + w.2.1 * (p * ξ_norm lam (u₀ ^ 2 / c_p)) + w.2.2 * (p⁻¹ * η_norm lam (u₀ ^ 2 / c_p)) := by
    simp [mRatio, wellXi, wellEta, p, c_p, lam, add_sub_cancel_left, one_div]
  rw [show (fun θ => G_fam 2 w 1 (mcZ lam s₀ p θ) * mcV u₀ θ ^ 2 * mcTau' lam s₀ p c_p θ) = _ from funext hsum,
    intervalIntegral.integral_add ((hi_cont 0).const_mul _ |>.add ((hi_cont 1).const_mul _))
      ((hi_cont (-1)).const_mul _),
    intervalIntegral.integral_add ((hi_cont 0).const_mul _) ((hi_cont 1).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h_i_int 0, h_i_int 1, h_i_int (-1)]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, Real.rpow_zero, Real.rpow_one,
    Real.rpow_neg_one, hK1, hKm1]
  rw [hm_eq]; ring

/-- Explicit smooth `T₀`-periodic conservative Liénard orbit at energy `wellHctr + u₀^2`,
with exact Melnikov integral in terms of `K_norm` and `mRatio`. -/
theorem conservative_lienard_periodic_curve {b₀ c₀ s c u₀ : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ ^ 2 < -wellHctr b₀ c₀ s c) :
    let p := wellPlim b₀ c₀ s c
    let c_p := wellCp b₀ c₀ s c
    let lam := wellLam b₀ c₀ s c
    let e₀ := Real.sqrt p
    ∃ (γ : ℝ → ℝ × ℝ) (T₀ : ℝ),
      0 < T₀ ∧
      ContDiff ℝ (⊤ : ℕ∞) γ ∧
      γ 0 = (e₀, u₀) ∧
      (∀ t : ℝ, γ (t + T₀) = γ t) ∧
      (∀ t : ℝ, 0 < (γ t).1) ∧
      (∀ t : ℝ, HasDerivAt γ ((γ t).2, F_fam (baseFParam b₀ c₀ s c) (γ t).1) t) ∧
      (∀ t ∈ Set.Ioo 0 T₀, (γ t).1 = e₀ → (γ t).2 < 0) ∧
      (∀ t : ℝ, (γ t).2 ^ 2 + wellV0 b₀ c₀ s c ((γ t).1 ^ 2) = wellHctr b₀ c₀ s c + u₀ ^ 2) ∧
      (∀ w : ℝ × ℝ × ℝ,
        ∫ t in (0 : ℝ)..T₀, G_fam 2 w 1 (γ t).1 * (γ t).2 ^ 2 =
          u₀ ^ 2 * Real.sqrt (p / c_p) * K_norm lam 0 (u₀ ^ 2 / c_p) *
            mRatio b₀ c₀ s c w.1 w.2.1 w.2.2 (wellHctr b₀ c₀ s c + u₀ ^ 2)) := by
  intro p c_p lam e₀
  obtain ⟨hp_pos, hc_pos, _, _, _, _, h0⟩ := wellModel_scaling hval hs havail
  let s₀ : ℝ := u₀ / Real.sqrt c_p
  have hs₀_pos : 0 < s₀ := div_pos hu₀_pos (Real.sqrt_pos.2 hc_pos)
  have hs₀_sq : s₀ ^ 2 = u₀ ^ 2 / c_p := by dsimp [s₀]; rw [div_pow, Real.sq_sqrt hc_pos.le]
  have hs₀_lt : s₀ < Real.sqrt (h_bnd lam) := by
    rw [← Real.sqrt_sq hs₀_pos.le]
    refine Real.sqrt_lt_sqrt (sq_nonneg s₀) ?_
    rw [hs₀_sq, div_lt_iff₀ hc_pos]; linarith
  have habs_lt : |s₀| < Real.sqrt (h_bnd lam) := by rwa [abs_of_pos hs₀_pos]
  let q := mcQ lam s₀ p
  let z := mcZ lam s₀ p
  let v := mcV u₀
  let τ' := mcTau' lam s₀ p c_p
  obtain ⟨habs, _, hq_pos, hz_pos, _, hz_cd, hτ'_cd, hτ'_pos⟩ :=
    conservative_curve_smooth_pieces hp_pos hc_pos habs_lt
  have hτ'_per : ∀ θ : ℝ, τ' (θ + 2 * Real.pi) = τ' θ := fun θ => by
    dsimp [τ', mcTau', mcZ, mcQ]; simp [Real.sin_add_two_pi]
  obtain ⟨hT₀_pos, hτ_mono, hτ_bij, hτ_per, hτ_der, _⟩ :=
    conservative_curve_tau_bij hτ'_cd hτ'_pos hτ'_per
  let τ : ℝ → ℝ := fun θ => ∫ φ in (0 : ℝ)..θ, τ' φ
  let T₀ : ℝ := τ (2 * Real.pi)
  let θ_of : ℝ → ℝ := Function.surjInv hτ_bij.2
  have hτ_θ : ∀ t : ℝ, τ (θ_of t) = t := fun t => Function.surjInv_eq hτ_bij.2 t
  have hθ_τ : ∀ θ : ℝ, θ_of (τ θ) = θ := fun θ => hτ_mono.injective (hτ_θ (τ θ))
  have hθ_eq : θ_of = (StrictMono.orderIsoOfSurjective τ hτ_mono hτ_bij.2).symm := by
    ext x
    have h_inv := (StrictMono.orderIsoOfSurjective τ hτ_mono hτ_bij.2).apply_symm_apply x
    exact hτ_mono.injective ((hτ_θ x).trans h_inv.symm)
  have hθ_der : ∀ t : ℝ, HasDerivAt θ_of (τ' (θ_of t))⁻¹ t := fun t => by
    have hcont : ContinuousAt θ_of t := by
      rw [hθ_eq]
      exact (StrictMono.orderIsoOfSurjective τ hτ_mono hτ_bij.2).toHomeomorph.symm.continuous.continuousAt
    exact HasDerivAt.of_local_left_inverse hcont (hτ_der (θ_of t)) (hτ'_pos (θ_of t)).ne'
      (Filter.Eventually.of_forall hτ_θ)
  have hθ_cd : ContDiff ℝ (⊤ : ℕ∞) θ_of :=
    contDiff_infty.2 fun n => by
      induction n with
      | zero =>
        change ContDiff ℝ 0 θ_of
        rw [contDiff_zero, hθ_eq]
        exact (StrictMono.orderIsoOfSurjective τ hτ_mono hτ_bij.2).toHomeomorph.symm.continuous
      | succ n ih =>
        change ContDiff ℝ ((n : ℕ∞) + 1) θ_of
        rw [contDiff_succ_iff_deriv]
        refine ⟨fun t => (hθ_der t).differentiableAt, fun h => absurd h (by simp), ?_⟩
        rw [show deriv θ_of = fun t => (τ' (θ_of t))⁻¹ from funext fun t => (hθ_der t).deriv]
        exact ((hτ'_cd.of_le (WithTop.coe_le_coe.2 le_top)).comp ih).inv fun t => (hτ'_pos (θ_of t)).ne'
  obtain ⟨hV_id, hdz, hdv⟩ :=
    conservative_curve_theta_ode hval hs havail hu₀_pos hs₀_sq habs_lt rfl
  let γ : ℝ → ℝ × ℝ := fun t => (z (θ_of t), v (θ_of t))
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ := (hz_cd.comp hθ_cd).prodMk ((contDiff_const.mul Real.contDiff_cos).comp hθ_cd)
  have hθ_per : ∀ t : ℝ, θ_of (t + T₀) = θ_of t + 2 * Real.pi := fun t => by
    refine hτ_mono.injective ?_
    calc τ (θ_of (t + T₀)) = t + T₀ := hτ_θ (t + T₀)
      _ = τ (θ_of t) + T₀ := by rw [hτ_θ]
      _ = τ (θ_of t + 2 * Real.pi) := (hτ_per (θ_of t)).symm
  refine ⟨γ, T₀, hT₀_pos, hγ_cd, ?_, ?_, fun t => hz_pos (θ_of t), ?_, ?_, ?_, ?_⟩
  · have hθ0 : θ_of 0 = 0 := hτ_mono.injective <| by
      calc τ (θ_of 0) = 0 := hτ_θ 0
        _ = τ 0 := intervalIntegral.integral_same.symm
    dsimp [γ, z, mcZ, mcQ, v, mcV, e₀]
    rw [hθ0, Real.sin_zero, mul_zero, w_param_zero, add_zero, mul_one, Real.cos_zero, mul_one]
  · intro t; dsimp [γ, z, mcZ, mcQ, v, mcV]; rw [hθ_per t, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · intro t
    have h1 := ((hdz (θ_of t)).comp t (hθ_der t)).congr_deriv (by
      change τ' (θ_of t) * v (θ_of t) * (τ' (θ_of t))⁻¹ = v (θ_of t)
      rw [mul_comm _ (v (θ_of t)), mul_assoc, mul_inv_cancel₀ (hτ'_pos (θ_of t)).ne', mul_one])
    have h2 := ((hdv (θ_of t)).comp t (hθ_der t)).congr_deriv (by
      change (F_fam (baseFParam b₀ c₀ s c) (z (θ_of t)) * τ' (θ_of t)) * (τ' (θ_of t))⁻¹ = _
      rw [mul_assoc, mul_inv_cancel₀ (hτ'_pos (θ_of t)).ne', mul_one])
    exact h1.prodMk h2
  · intro t ht hze
    have hθ_Ioo : θ_of t ∈ Set.Ioo 0 (2 * Real.pi) := by
      have h0 : τ 0 = 0 := intervalIntegral.integral_same
      constructor
      · by_contra! hle
        have h1 : τ (θ_of t) ≤ τ 0 := hτ_mono.monotone hle
        rw [hτ_θ, h0] at h1; linarith [ht.1]
      · by_contra! hle
        have h1 : τ (2 * Real.pi) ≤ τ (θ_of t) := hτ_mono.monotone hle
        rw [hτ_θ] at h1; exact ht.2.not_ge h1
    have hq_eq : q (θ_of t) = p := by
      have h1 := congrArg (· ^ 2) hze
      dsimp only [γ, z, mcZ, e₀] at h1
      rwa [Real.sq_sqrt (hq_pos _).le, Real.sq_sqrt hp_pos.le] at h1
    have hw0 : w_param lam (s₀ * Real.sin (θ_of t)) = 0 := by
      dsimp [q, mcQ] at hq_eq; nlinarith [hp_pos]
    have hsin0 : Real.sin (θ_of t) = 0 := by
      have hinj := (strictMonoOn_w_param lam).injOn (abs_lt.1 (habs (θ_of t)))
        ⟨neg_lt_zero.2 (Real.sqrt_pos.2 (h_bnd_pos lam)), Real.sqrt_pos.2 (h_bnd_pos lam)⟩
        (by rw [hw0, w_param_zero])
      exact (mul_eq_zero.1 hinj).resolve_left hs₀_pos.ne'
    have hθ_pi : θ_of t = Real.pi := by
      have hsin_shift : Real.sin (θ_of t - Real.pi) = 0 := by rw [Real.sin_sub_pi, hsin0, neg_zero]
      have hsub_0 := (Real.sin_eq_zero_iff_of_lt_of_lt
        (by linarith [hθ_Ioo.1, Real.pi_pos]) (by linarith [hθ_Ioo.2, Real.pi_pos])).1 hsin_shift
      linarith
    dsimp [γ, v, mcV]; rw [hθ_pi, Real.cos_pi, mul_neg_one]; exact neg_lt_zero.2 hu₀_pos
  · intro t
    have hsq : (γ t).1 ^ 2 = q (θ_of t) := by
      dsimp [γ, z, mcZ]; exact Real.sq_sqrt (hq_pos (θ_of t)).le
    dsimp [γ] at hsq ⊢
    rw [hsq]
    exact hV_id (θ_of t)
  · intro w
    have hg_cont : Continuous (fun t => G_fam 2 w 1 (γ t).1 * (γ t).2 ^ 2) := by
      have hz_γ : ∀ t, 0 < (γ t).1 := fun t => hz_pos (θ_of t)
      refine Continuous.mul ?_ (hγ_cd.continuous.snd.pow 2)
      dsimp [G_fam]; simp only [one_mul]
      have hpow : Continuous (fun t => (γ t).1 ^ (2 : ℝ)) :=
        hγ_cd.continuous.fst.rpow_const fun t => Or.inl (hz_γ t).ne'
      exact (continuous_const.add (continuous_const.mul hpow)).add
        (continuous_const.div hpow fun t => (Real.rpow_pos_of_pos (hz_γ t) _).ne')
    have hc := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 2 * Real.pi)
      (f := τ) (f' := τ') (g := fun t => G_fam 2 w 1 (γ t).1 * (γ t).2 ^ 2)
      (fun θ _ => hτ_der θ) hτ'_cd.continuous.continuousOn hg_cont.continuousOn
    rw [show τ 0 = 0 from intervalIntegral.integral_same] at hc
    change ∫ t in (0 : ℝ)..T₀, G_fam 2 w 1 (γ t).1 * (γ t).2 ^ 2 = _
    dsimp only [Function.comp_def] at hc
    rw [← hc]
    have heq_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), G_fam 2 w 1 (γ (τ θ)).1 * (γ (τ θ)).2 ^ 2 * τ' θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), G_fam 2 w 1 (z θ) * v θ ^ 2 * τ' θ :=
      intervalIntegral.integral_congr fun θ _ => by dsimp [γ]; rw [hθ_τ θ]
    rw [heq_int]
    exact conservative_curve_melnikov hval hs havail hu₀_pos hu₀_lt hs₀_pos hs₀_sq hs₀_lt w

end ConservativeCurve

/-! ## Section 2: Regular Below-Boundary Return Map (`Q_reg`) -/

section RegularReturn

/-- Uniqueness on `[0, T]` for `C^1` ODEs on an open set `W` in a proper Banach space. -/
lemma contDiff_ode_unique_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : E → E} {W : Set E} (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f W)
    {T : ℝ} (hT : 0 ≤ T) {γ₁ γ₂ : ℝ → E}
    (h1_mem : ∀ t ∈ Set.Icc 0 T, γ₁ t ∈ W) (h2_mem : ∀ t ∈ Set.Icc 0 T, γ₂ t ∈ W)
    (h1_ode : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ₁ (f (γ₁ t)) (Set.Icc 0 T) t)
    (h2_ode : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ₂ (f (γ₂ t)) (Set.Icc 0 T) t)
    (h0 : γ₁ 0 = γ₂ 0) :
    ∀ t ∈ Set.Icc 0 T, γ₁ t = γ₂ t := by
  by_contra! hne
  let S : Set ℝ := {t ∈ Set.Icc 0 T | γ₁ t ≠ γ₂ t}
  have hS_ne : S.Nonempty := by obtain ⟨t, ht, h⟩ := hne; exact ⟨t, ht, h⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ Set.Icc 0 T := by
    refine ⟨le_csInf hS_ne fun _ ht => ht.1.1, ?_⟩
    obtain ⟨t, ht, _⟩ := hS_ne
    exact (csInf_le hS_bdd ⟨ht, by assumption⟩).trans ht.2
  have hγ₁_cont : ContinuousOn γ₁ (Set.Icc 0 T) := fun t ht => (h1_ode t ht).continuousWithinAt
  have hγ₂_cont : ContinuousOn γ₂ (Set.Icc 0 T) := fun t ht => (h2_ode t ht).continuousWithinAt
  have heq_t₀ : γ₁ t₀ = γ₂ t₀ := by
    by_contra hneq
    rcases eq_or_lt_of_le ht₀_mem.1 with ht₀_0 | ht₀_pos
    · rw [← ht₀_0] at hneq; exact hneq h0
    · have hne_ev : ∀ᶠ t in 𝓝[Set.Icc 0 T] t₀, γ₁ t ≠ γ₂ t := by
        have hc1 : ContinuousWithinAt γ₁ (Set.Icc 0 T) t₀ := hγ₁_cont t₀ ht₀_mem
        have hc2 : ContinuousWithinAt γ₂ (Set.Icc 0 T) t₀ := hγ₂_cont t₀ ht₀_mem
        exact (hc1.prodMk hc2).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hneq)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne_ev
      obtain ⟨r, hr, hr_spec⟩ := hne_ev
      let t₁ := max 0 (t₀ - r / 2)
      have ht₁_lt : t₁ < t₀ := max_lt ht₀_pos (by linarith)
      have ht₁_mem : t₁ ∈ Set.Icc 0 T := ⟨le_max_left _ _, ht₁_lt.le.trans ht₀_mem.2⟩
      have ht₁_S : t₁ ∈ S := ⟨ht₁_mem, hr_spec (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right 0 (t₀ - r / 2)], by linarith⟩) ht₁_mem⟩
      exact absurd (csInf_le hS_bdd ht₁_S) (not_le.2 ht₁_lt)
  have ht₀_lt : t₀ < T := by
    rcases eq_or_lt_of_le ht₀_mem.2 with ht₀_eq | hlt
    · obtain ⟨t, ht, hne_t⟩ := hS_ne
      have hle := csInf_le hS_bdd ⟨ht, hne_t⟩
      have ht_eq : t = t₀ := le_antisymm (ht₀_eq ▸ ht.2) hle
      exact absurd heq_t₀ (ht_eq ▸ hne_t)
    · exact hlt
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.1 hW (γ₁ t₀) (h1_mem t₀ ht₀_mem)
  have hcb_sub : Metric.closedBall (γ₁ t₀) (δ / 2) ⊆ W :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball_sub
  have hf_fderiv_cont : ContinuousOn (fun y => ‖fderiv ℝ f y‖₊) (Metric.closedBall (γ₁ t₀) (δ / 2)) :=
    ((hf.continuousOn_fderiv_of_isOpen hW le_rfl).mono hcb_sub).nnNorm
  obtain ⟨K, hK⟩ := (isCompact_closedBall (γ₁ t₀) (δ / 2)).bddAbove_image hf_fderiv_cont
  have hLip : LipschitzOnWith K f (Metric.closedBall (γ₁ t₀) (δ / 2)) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun y hy => (hf.differentiableOn (by simp) y (hcb_sub hy)).differentiableAt
      (hW.mem_nhds (hcb_sub hy))) (fun y hy => hK ⟨y, hy, rfl⟩) (convex_closedBall _ _)
  have h_ball_ev : ∀ᶠ t in 𝓝[Set.Icc 0 T] t₀,
      γ₁ t ∈ Metric.closedBall (γ₁ t₀) (δ / 2) ∧ γ₂ t ∈ Metric.closedBall (γ₁ t₀) (δ / 2) := by
    have h1 := (hγ₁_cont t₀ ht₀_mem).eventually (Metric.closedBall_mem_nhds _ (half_pos hδ))
    have h2 : ∀ᶠ t in 𝓝[Set.Icc 0 T] t₀, γ₂ t ∈ Metric.closedBall (γ₁ t₀) (δ / 2) := by
      rw [heq_t₀]; exact (hγ₂_cont t₀ ht₀_mem).eventually (Metric.closedBall_mem_nhds _ (half_pos hδ))
    exact h1.and h2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ball_ev
  obtain ⟨r, hr, hr_spec⟩ := h_ball_ev
  let b := min T (t₀ + r / 2)
  have ht₀_lt_b : t₀ < b := lt_min ht₀_lt (by linarith)
  have hb_le_T : b ≤ T := min_le_left _ _
  have h_sub_Icc : Set.Icc t₀ b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ht₀_mem.1 hb_le_T
  have h_in_ball : ∀ t ∈ Set.Icc t₀ b,
      γ₁ t ∈ Metric.closedBall (γ₁ t₀) (δ / 2) ∧ γ₂ t ∈ Metric.closedBall (γ₁ t₀) (δ / 2) := fun t ht =>
    hr_spec (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_right T (t₀ + r / 2)])
      (h_sub_Icc ht)
  have h_nhds : ∀ t ∈ Set.Ico t₀ b, Set.Icc 0 T ∈ 𝓝[Set.Ici t] t := fun t ht =>
    mem_nhdsWithin.2 ⟨Set.Iio T, isOpen_Iio, ht.2.trans_le hb_le_T,
      fun _ ⟨hx1, hx2⟩ => ⟨(ht₀_mem.1.trans ht.1).trans hx2, hx1.le⟩⟩
  have h_eq_on : Set.EqOn γ₁ γ₂ (Set.Icc t₀ b) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => Metric.closedBall (γ₁ t₀) (δ / 2))
      (K := K) (fun _ _ => hLip) (hγ₁_cont.mono h_sub_Icc)
      (fun t ht => (h1_ode t (h_sub_Icc ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin (h_nhds t ht))
      (fun t ht => (h_in_ball t ⟨ht.1, ht.2.le⟩).1)
      (hγ₂_cont.mono h_sub_Icc)
      (fun t ht => (h2_ode t (h_sub_Icc ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin (h_nhds t ht))
      (fun t ht => (h_in_ball t ⟨ht.1, ht.2.le⟩).2) heq_t₀
  obtain ⟨t, htS, ht_lt_b⟩ : ∃ t ∈ S, t < b := by
    by_contra! hge
    exact absurd (le_csInf hS_ne hge) (not_le.2 ht₀_lt_b)
  exact htS.2 (h_eq_on ⟨csInf_le hS_bdd htS, ht_lt_b.le⟩)

private lemma contDiff_ode_unique_Icc_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : E → E} {W : Set E} (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f W)
    {a : ℝ} (ha : a ≤ 0) {γ₁ γ₂ : ℝ → E}
    (h1_mem : ∀ t ∈ Set.Icc a 0, γ₁ t ∈ W) (h2_mem : ∀ t ∈ Set.Icc a 0, γ₂ t ∈ W)
    (h1_ode : ∀ t ∈ Set.Icc a 0, HasDerivWithinAt γ₁ (f (γ₁ t)) (Set.Icc a 0) t)
    (h2_ode : ∀ t ∈ Set.Icc a 0, HasDerivWithinAt γ₂ (f (γ₂ t)) (Set.Icc a 0) t)
    (h0 : γ₁ 0 = γ₂ 0) :
    ∀ t ∈ Set.Icc a 0, γ₁ t = γ₂ t := by
  intro t ht
  let ψ₁ : ℝ → E := fun τ => γ₁ (-τ)
  let ψ₂ : ℝ → E := fun τ => γ₂ (-τ)
  have heq : ψ₁ (-t) = ψ₂ (-t) := by
    refine contDiff_ode_unique_Icc (f := fun y => -f y) hW hf.neg (neg_nonneg.2 ha)
      (fun τ hτ => h1_mem (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      (fun τ hτ => h2_mem (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      (fun τ hτ => ?_) (fun τ hτ => ?_) (by simp [ψ₁, ψ₂, h0]) (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · have hlin : HasDerivWithinAt (fun r : ℝ => -r) (-1) (Set.Icc 0 (-a)) τ :=
        (hasDerivAt_neg τ).hasDerivWithinAt
      have hs := (h1_ode (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).scomp τ hlin
        fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
      simpa [ψ₁, Function.comp_def, neg_smul] using hs
    · have hlin : HasDerivWithinAt (fun r : ℝ => -r) (-1) (Set.Icc 0 (-a)) τ :=
        (hasDerivAt_neg τ).hasDerivWithinAt
      have hs := (h2_ode (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).scomp τ hlin
        fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
      simpa [ψ₂, Function.comp_def, neg_smul] using hs
  simpa [ψ₁, ψ₂, neg_neg] using heq

lemma parametricODESolution_joint_contDiffOn {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {f : Λ × E → E} {U : Set (Λ × E)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {lam₀ : Λ} {x₀ : E} {u₀ : ℝ → E}
    (hu₀_mem : ∀ t ∈ Set.Icc a b, (lam₀, u₀ t) ∈ U)
    (hu₀_zero : u₀ 0 = x₀)
    (hu₀_ode : ∀ t ∈ Set.Icc a b, HasDerivWithinAt u₀ (f (lam₀, u₀ t)) (Set.Icc a b) t)
    (sol : ParametricODESolution a b f U lam₀ x₀ u₀) :
    ∃ W_p : Set (Λ × E), IsOpen W_p ∧ (lam₀, x₀) ∈ W_p ∧
      ContDiffOn ℝ (⊤ : ℕ∞) sol.solMap W_p ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × Λ × E => sol.solMap q.2 (clampIcc a b (ha.le.trans hb.le) q.1))
        (Set.Ioo a b ×ˢ W_p) := by
  have hab : a ≤ b := ha.le.trans hb.le
  obtain ⟨W_0, hW0_mem, _⟩ :=
    (sol.contDiff_solMap.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn le_rfl (by simp)
  rcases mem_nhds_iff.1 (Filter.inter_mem (sol.solMap_mem.and (sol.solMap_zero.and sol.solMap_derivWithin)) hW0_mem)
      with ⟨W_p, hWp_sub, hWp_open, hWp_mem⟩
  have hWp_sol : ∀ p ∈ W_p, ∃ sol_p : ParametricODESolution a b f U p.1 p.2
      (fun t => sol.solMap p (clampIcc a b hab t)), True := fun p hp => by
    obtain ⟨hm, hz, hd⟩ := (hWp_sub hp).1
    let u_p : ℝ → E := fun t => sol.solMap p (clampIcc a b hab t)
    have hup_mem : ∀ t ∈ Set.Icc a b, (p.1, u_p t) ∈ U := fun t ht => by
      have hcl : clampIcc a b hab t = ⟨t, ht⟩ := by ext; exact clampIcc_of_mem hab ht
      dsimp [u_p]; rw [hcl]; exact hm ⟨t, ht⟩
    have hup_0 : u_p 0 = p.2 := by
      have hcl : clampIcc a b hab 0 = ⟨0, ha.le, hb.le⟩ := by ext; exact clampIcc_of_mem hab ⟨ha.le, hb.le⟩
      dsimp [u_p]; rw [hcl]; exact hz ha.le hb.le
    have hup_ode : ∀ t ∈ Set.Icc a b, HasDerivWithinAt u_p (f (p.1, u_p t)) (Set.Icc a b) t := fun t ht => by
      have hcl : clampIcc a b hab t = ⟨t, ht⟩ := by ext; exact clampIcc_of_mem hab ht
      have h1 := hd hab ⟨t, ht⟩
      dsimp [u_p]; rw [hcl]; exact h1
    obtain ⟨sol_p⟩ := exists_parametricODESolution ha.le hb.le hU hf hup_mem hup_0 hup_ode
    exact ⟨sol_p, trivial⟩
  have hloc_eq : ∀ p ∈ W_p, ∃ sol_p : ParametricODESolution a b f U p.1 p.2
      (fun t => sol.solMap p (clampIcc a b hab t)), sol.solMap =ᶠ[𝓝 p] sol_p.solMap := by
    intro p hp
    obtain ⟨sol_p, _⟩ := hWp_sol p hp
    refine ⟨sol_p, ?_⟩
    filter_upwards [hWp_open.mem_nhds hp, sol_p.solMap_mem, sol_p.solMap_zero, sol_p.solMap_derivWithin]
      with p' hp' hp'_mem hp'_0 hp'_ode
    obtain ⟨hm', hz', hd'⟩ := (hWp_sub hp').1
    let W_sl : Set E := {y | (p'.1, y) ∈ U}
    have hWsl_open : IsOpen W_sl := hU.preimage (continuous_const.prodMk continuous_id)
    have hf_sl : ContDiffOn ℝ 1 (fun y => f (p'.1, y)) W_sl :=
      ((hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy => hy).of_le
        (WithTop.coe_le_coe.2 le_top))
    let g₁ : ℝ → E := fun t => sol.solMap p' (clampIcc a b hab t)
    let g₂ : ℝ → E := fun t => sol_p.solMap p' (clampIcc a b hab t)
    have h_pos : ∀ t ∈ Set.Icc 0 b, g₁ t = g₂ t :=
      contDiff_ode_unique_Icc hWsl_open hf_sl hb.le
        (fun t ht => by
          have ht' : t ∈ Set.Icc a b := ⟨ha.le.trans ht.1, ht.2⟩
          have hcl : clampIcc a b hab t = ⟨t, ht'⟩ := by ext; exact clampIcc_of_mem hab ht'
          dsimp [g₁, W_sl]; rw [hcl]; exact hm' ⟨t, ht'⟩)
        (fun t ht => by
          have ht' : t ∈ Set.Icc a b := ⟨ha.le.trans ht.1, ht.2⟩
          have hcl : clampIcc a b hab t = ⟨t, ht'⟩ := by ext; exact clampIcc_of_mem hab ht'
          dsimp [g₂, W_sl]; rw [hcl]; exact hp'_mem ⟨t, ht'⟩)
        (fun t ht => by
          have ht' : t ∈ Set.Icc a b := ⟨ha.le.trans ht.1, ht.2⟩
          have hcl : clampIcc a b hab t = ⟨t, ht'⟩ := by ext; exact clampIcc_of_mem hab ht'
          have h1 := (hd' hab ⟨t, ht'⟩).mono (Set.Icc_subset_Icc (ha.le.trans le_rfl) le_rfl)
          dsimp [g₁]; rw [hcl]; exact h1)
        (fun t ht => by
          have ht' : t ∈ Set.Icc a b := ⟨ha.le.trans ht.1, ht.2⟩
          have hcl : clampIcc a b hab t = ⟨t, ht'⟩ := by ext; exact clampIcc_of_mem hab ht'
          have h1 := (hp'_ode hab ⟨t, ht'⟩).mono (Set.Icc_subset_Icc (ha.le.trans le_rfl) le_rfl)
          dsimp [g₂]; rw [hcl]; exact h1)
        (by
          have hcl0 : clampIcc a b hab 0 = ⟨0, ha.le, hb.le⟩ := by ext; exact clampIcc_of_mem hab ⟨ha.le, hb.le⟩
          dsimp [g₁, g₂]; rw [hcl0, hz' ha.le hb.le, hp'_0 ha.le hb.le])
    have h_neg : ∀ t ∈ Set.Icc a 0, g₁ t = g₂ t :=
      contDiff_ode_unique_Icc_neg hWsl_open hf_sl ha.le
        (fun t ht => by
          have ht' : t ∈ Set.Icc a b := ⟨ht.1, ht.2.trans hb.le⟩
          have hcl : clampIcc a b hab t = ⟨t, ht'⟩ := by ext; exact clampIcc_of_mem hab ht'
          dsimp [g₁, W_sl]; rw [hcl]; exact hm' ⟨t, ht'⟩)
        (fun t ht => by
          have ht' : t ∈ Set.Icc a b := ⟨ht.1, ht.2.trans hb.le⟩
          have hcl : clampIcc a b hab t = ⟨t, ht'⟩ := by ext; exact clampIcc_of_mem hab ht'
          dsimp [g₂, W_sl]; rw [hcl]; exact hp'_mem ⟨t, ht'⟩)
        (fun t ht => by
          have ht' : t ∈ Set.Icc a b := ⟨ht.1, ht.2.trans hb.le⟩
          have hcl : clampIcc a b hab t = ⟨t, ht'⟩ := by ext; exact clampIcc_of_mem hab ht'
          have h1 := (hd' hab ⟨t, ht'⟩).mono (Set.Icc_subset_Icc le_rfl hb.le)
          dsimp [g₁]; rw [hcl]; exact h1)
        (fun t ht => by
          have ht' : t ∈ Set.Icc a b := ⟨ht.1, ht.2.trans hb.le⟩
          have hcl : clampIcc a b hab t = ⟨t, ht'⟩ := by ext; exact clampIcc_of_mem hab ht'
          have h1 := (hp'_ode hab ⟨t, ht'⟩).mono (Set.Icc_subset_Icc le_rfl hb.le)
          dsimp [g₂]; rw [hcl]; exact h1)
        (by
          have hcl0 : clampIcc a b hab 0 = ⟨0, ha.le, hb.le⟩ := by ext; exact clampIcc_of_mem hab ⟨ha.le, hb.le⟩
          dsimp [g₁, g₂]; rw [hcl0, hz' ha.le hb.le, hp'_0 ha.le hb.le])
    ext t
    have hcl : clampIcc a b hab t.1 = t := by ext; exact clampIcc_of_mem hab t.2
    rw [← hcl]
    rcases le_total 0 t.1 with ht0 | ht0
    · exact h_pos t.1 ⟨ht0, t.2.2⟩
    · exact h_neg t.1 ⟨t.2.1, ht0⟩
  refine ⟨W_p, hWp_open, hWp_mem, ?_, ?_⟩
  · rw [hWp_open.contDiffOn_iff]
    intro p hp
    obtain ⟨sol_p, hev⟩ := hloc_eq p hp
    exact sol_p.contDiff_solMap.congr_of_eventuallyEq hev
  · rw [(isOpen_Ioo.prod hWp_open).contDiffOn_iff]
    rintro ⟨t₀, p⟩ ⟨ht₀, hp⟩
    obtain ⟨sol_p, hev⟩ := hloc_eq p hp
    obtain ⟨hm, hz, hd⟩ := (hWp_sub hp).1
    let u_p : ℝ → E := fun t => sol.solMap p (clampIcc a b hab t)
    have hup_mem : ∀ t ∈ Set.Icc a b, (p.1, u_p t) ∈ U := fun t ht => by
      have hcl : clampIcc a b hab t = ⟨t, ht⟩ := by ext; exact clampIcc_of_mem hab ht
      dsimp [u_p]; rw [hcl]; exact hm ⟨t, ht⟩
    have hup_0 : u_p 0 = p.2 := by
      have hcl : clampIcc a b hab 0 = ⟨0, ha.le, hb.le⟩ := by ext; exact clampIcc_of_mem hab ⟨ha.le, hb.le⟩
      dsimp [u_p]; rw [hcl]; exact hz ha.le hb.le
    have hup_ode : ∀ t ∈ Set.Icc a b, HasDerivWithinAt u_p (f (p.1, u_p t)) (Set.Icc a b) t := fun t ht => by
      have hcl : clampIcc a b hab t = ⟨t, ht⟩ := by ext; exact clampIcc_of_mem hab ht
      dsimp [u_p]; rw [hcl]; exact hd hab ⟨t, ht⟩
    have hjoint_p := parametricODESolution_joint_contDiffAt ha hb hU hf hup_mem hup_0 hup_ode sol_p ht₀
    have hev_pair : (fun q : ℝ × Λ × E => sol.solMap q.2 (clampIcc a b hab q.1)) =ᶠ[𝓝 (t₀, p)]
        fun q : ℝ × Λ × E => sol_p.solMap q.2 (clampIcc a b hab q.1) := by
      filter_upwards [continuousAt_snd.eventually hev] with q hq
      exact congrArg (fun f : C(Set.Icc a b, E) => f (clampIcc a b hab q.1)) hq
    exact hjoint_p.congr_of_eventuallyEq hev_pair

noncomputable def lienardRHS (q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  (q.2.2, F_fam q.1.1 q.2.1 + G_fam (q.1.1 0) q.1.2.1 q.1.2.2 q.2.1 * q.2.2)

private lemma lienardRHS_coord_cd (i : Fin 6) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.1.1 i) :=
  (contDiff_apply ℝ (fun _ : Fin 6 => ℝ) i : ContDiff ℝ (⊤ : ℕ∞) (fun fp : FParam => fp i)).comp
    (contDiff_fst.fst)

lemma lienardRHS_contDiffOn :
    ContDiffOn ℝ (⊤ : ℕ∞) lienardRHS {q | 0 < q.2.1} := by
  unfold lienardRHS
  have hpow : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.2.1 ^ (q.1.1 0)) {q | 0 < q.2.1} := fun x hx =>
    ((contDiffAt_snd.fst).rpow ((lienardRHS_coord_cd 0).contDiffAt) hx.ne').contDiffWithinAt
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => F_fam q.1.1 q.2.1) {q | 0 < q.2.1} := by
    unfold F_fam U_fam
    have hc1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.1.1 1) {q | 0 < q.2.1} :=
      (lienardRHS_coord_cd 1).contDiffOn
    have hc2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.1.1 2) {q | 0 < q.2.1} :=
      (lienardRHS_coord_cd 2).contDiffOn
    have hc3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.1.1 3) {q | 0 < q.2.1} :=
      (lienardRHS_coord_cd 3).contDiffOn
    have hc4 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.1.1 4) {q | 0 < q.2.1} :=
      (lienardRHS_coord_cd 4).contDiffOn
    have hc5 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.1.1 5) {q | 0 < q.2.1} :=
      (lienardRHS_coord_cd 5).contDiffOn
    have hU : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
          q.1.1 1 + q.1.1 2 * q.2.1 ^ (q.1.1 0) + q.1.1 3 * (q.2.1 ^ (q.1.1 0)) ^ 2 -
            q.1.1 5 / (q.2.1 ^ (q.1.1 0)) - q.1.1 4 ^ 2 / (q.2.1 ^ (q.1.1 0)) ^ 2) {q | 0 < q.2.1} :=
      (((hc1.add (hc2.mul hpow)).add (hc3.mul (hpow.pow 2))).sub
        (hc5.div hpow fun _ hp => (Real.rpow_pos_of_pos hp _).ne')).sub
        ((hc4.pow 2).div (hpow.pow 2) fun _ hp => pow_ne_zero 2 (Real.rpow_pos_of_pos hp _).ne')
    exact contDiffOn_snd.fst.mul hU
  have hG : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => G_fam (q.1.1 0) q.1.2.1 q.1.2.2 q.2.1)
      {q | 0 < q.2.1} := by
    unfold G_fam
    exact contDiff_fst.snd.snd.contDiffOn.mul
      (((contDiff_fst.snd.fst.fst.contDiffOn).add ((contDiff_fst.snd.fst.snd.fst.contDiffOn).mul hpow)).add
        ((contDiff_fst.snd.fst.snd.snd.contDiffOn).div hpow fun _ hp => (Real.rpow_pos_of_pos hp _).ne'))
  exact contDiffOn_snd.snd.prodMk (hF.add (hG.mul contDiffOn_snd.snd))

lemma lienard_energy_identity {fp : FParam} {w : ℝ × ℝ × ℝ} {μ T : ℝ} (hT : 0 ≤ T)
    {sol : ℝ → ℝ × ℝ} (hpos : ∀ t ∈ Set.Icc 0 T, 0 < (sol t).1)
    (hode : ∀ t ∈ Set.Icc 0 T, HasDerivAt sol (lienardRHS ((fp, w, μ), sol t)) t)
    (hzeq : (sol T).1 = (sol 0).1) :
    (sol T).2 ^ 2 / 2 - (sol 0).2 ^ 2 / 2 =
      μ * ∫ t in (0 : ℝ)..T, G_fam (fp 0) w 1 (sol t).1 * (sol t).2 ^ 2 := by
  let z₀ := (sol 0).1
  have hz₀_pos : 0 < z₀ := hpos 0 ⟨le_rfl, hT⟩
  have hF_cont : ContinuousOn (F_fam fp) (Set.Ioi 0) :=
    (F_fam_contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => hz).continuousOn
  let E : ℝ → ℝ := fun t => (sol t).2 ^ 2 / 2 - ∫ z in z₀..(sol t).1, F_fam fp z
  have hE_der : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt E (μ * (G_fam (fp 0) w 1 (sol t).1 * (sol t).2 ^ 2)) t := fun t ht => by
    have hzt_pos : 0 < (sol t).1 := hpos t ht
    have hz_d : HasDerivAt (fun r => (sol r).1) (sol t).2 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hode t ht)
    have hv_d : HasDerivAt (fun r => (sol r).2)
        (F_fam fp (sol t).1 + G_fam (fp 0) w μ (sol t).1 * (sol t).2) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hode t ht)
    have h_uIcc : uIcc z₀ (sol t).1 ⊆ Set.Ioi 0 := fun x hx =>
      lt_of_lt_of_le (lt_min hz₀_pos hzt_pos) hx.1
    have hInt_d : HasDerivAt (fun x => ∫ z in z₀..x, F_fam fp z) (F_fam fp (sol t).1) (sol t).1 :=
      intervalIntegral.integral_hasDerivAt_right
        ((hF_cont.mono h_uIcc).intervalIntegrable)
        (hF_cont.stronglyMeasurableAtFilter isOpen_Ioi (sol t).1 hzt_pos)
        (hF_cont.continuousAt (isOpen_Ioi.mem_nhds hzt_pos))
    have hcomp : HasDerivAt (fun r => ∫ z in z₀..(sol r).1, F_fam fp z)
        (F_fam fp (sol t).1 * (sol t).2) t :=
      HasDerivAt.comp (h₂ := fun x => ∫ z in z₀..x, F_fam fp z) (h := fun r => (sol r).1) t hInt_d hz_d
    have hv2_d : HasDerivAt (fun r => (sol r).2 ^ 2 / 2)
        ((sol t).2 * (F_fam fp (sol t).1 + G_fam (fp 0) w μ (sol t).1 * (sol t).2)) t :=
      ((hv_d.pow 2).div_const 2).congr_deriv (by ring)
    refine (hv2_d.sub hcomp).congr_deriv ?_
    dsimp [G_fam]; ring
  have hint_cont : ContinuousOn (fun t => μ * (G_fam (fp 0) w 1 (sol t).1 * (sol t).2 ^ 2)) (Set.Icc 0 T) := by
    have hsol_cont : ContinuousOn sol (Set.Icc 0 T) := fun t ht => (hode t ht).continuousAt.continuousWithinAt
    have hG_cont : ContinuousOn (fun t => G_fam (fp 0) w 1 (sol t).1) (Set.Icc 0 T) := by
      have hsub : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ => G_fam (fp 0) w 1 z) (Set.Ioi 0) :=
        G_fam_contDiffOn.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).contDiffOn
          fun z hz => hz
      exact hsub.continuousOn.comp hsol_cont.fst fun t ht => hpos t ht
    exact continuousOn_const.mul (hG_cont.mul (hsol_cont.snd.pow 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hE_der t (by simpa [uIcc_of_le hT] using ht))
    (hint_cont.intervalIntegrable_of_Icc hT)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hE0 : E 0 = (sol 0).2 ^ 2 / 2 := by simp [E, z₀, intervalIntegral.integral_same]
  have hET : E T = (sol T).2 ^ 2 / 2 := by simp [E, z₀, hzeq, intervalIntegral.integral_same]
  linarith

lemma lienard_ode_unique (lp : LienardParams) {T : ℝ} (hT : 0 ≤ T) {w₁ w₂ : ℝ → ℝ × ℝ}
    (h1_pos : ∀ r ∈ Set.Icc 0 T, 0 < (w₁ r).1) (h2_pos : ∀ r ∈ Set.Icc 0 T, 0 < (w₂ r).1)
    (h1_ode : ∀ r ∈ Set.Icc 0 T, HasDerivAt w₁ ((w₁ r).2, lp.F (w₁ r).1 + lp.G (w₁ r).1 * (w₁ r).2) r)
    (h2_ode : ∀ r ∈ Set.Icc 0 T, HasDerivAt w₂ ((w₂ r).2, lp.F (w₂ r).1 + lp.G (w₂ r).1 * (w₂ r).2) r)
    (h0 : w₁ 0 = w₂ 0) :
    ∀ r ∈ Set.Icc 0 T, w₁ r = w₂ r := by
  intro r hr
  let γ₁ : ℝ → ℝ × ℝ := fun t => lp.fromLienard (w₁ (t / lp.δ))
  let γ₂ : ℝ → ℝ × ℝ := fun t => lp.fromLienard (w₂ (t / lp.δ))
  have h_eq : γ₁ (lp.δ * r) = γ₂ (lp.δ * r) := by
    refine quadField_ode_unique (X := normalField lp.toNormalParams)
      isPreconnected_Icc (left_mem_Icc.mpr (mul_nonneg lp.hδ_pos.le hT))
      (fun t ht => ?_) (fun t ht => ?_) ?_ (lp.δ * r)
      ⟨mul_nonneg lp.hδ_pos.le hr.1, mul_le_mul_of_nonneg_left hr.2 lp.hδ_pos.le⟩
    · have hτ : t / lp.δ ∈ Set.Icc 0 T :=
        ⟨div_nonneg ht.1 lp.hδ_pos.le, (div_le_iff₀ lp.hδ_pos).2 (by linarith [ht.2])⟩
      exact (lp.hasDerivAt_fromLienard_of_ode (h1_pos _ hτ) (h1_ode _ hτ)).hasDerivWithinAt
    · have hτ : t / lp.δ ∈ Set.Icc 0 T :=
        ⟨div_nonneg ht.1 lp.hδ_pos.le, (div_le_iff₀ lp.hδ_pos).2 (by linarith [ht.2])⟩
      exact (lp.hasDerivAt_fromLienard_of_ode (h2_pos _ hτ) (h2_ode _ hτ)).hasDerivWithinAt
    · simp [γ₁, γ₂, h0]
  have h_res := congrArg lp.toLienard h_eq
  dsimp only [γ₁, γ₂] at h_res
  rw [mul_div_cancel_left₀ _ lp.hδ_pos.ne',
    lp.toLienard_fromLienard (h1_pos r hr), lp.toLienard_fromLienard (h2_pos r hr)] at h_res
  exact h_res

private lemma regReturn_cross_neg_of_close {γ₀ sol : ℝ → ℝ × ℝ} {T₀ e₀ u₀ η c_mid eps e_ctr T_reg : ℝ}
    {fp : FParam} {w : ℝ × ℝ × ℝ} {μ : ℝ}
    (hT₀ : 0 < T₀) (hη : 0 < η) (hη_T : η ≤ T₀ / 4) (hη_le_one : η ≤ 1) (hc_mid : 0 < c_mid) (hu₀ : 0 < u₀)
    (heps : eps ≤ min (min (c_mid / 3) (u₀ / 4)) (η / 2))
    (h_v0 : ∀ t ∈ Set.Icc 0 η, u₀ / 2 < (γ₀ t).2)
    (h_vT : ∀ t ∈ Set.Icc (T₀ - η) (T₀ + η), u₀ / 2 < (γ₀ t).2)
    (h_mid : ∀ t ∈ Set.Icc η (T₀ - η), c_mid ≤ max |(γ₀ t).1 - e₀| (-(γ₀ t).2))
    (he_close : |e_ctr - e₀| < eps) (hT_close : |T_reg - T₀| < eps)
    (hdist : ∀ t ∈ Set.Icc 0 (T₀ + 1), dist (sol t) (γ₀ t) < eps)
    (hsol_0 : (sol 0).1 = e_ctr) (hsol_T : (sol T_reg).1 = e_ctr)
    (hode : ∀ t ∈ Set.Icc 0 T_reg, HasDerivAt sol (lienardRHS ((fp, w, μ), sol t)) t) :
    0 < T_reg ∧ T_reg < T₀ + 1 ∧ u₀ / 4 < (sol T_reg).2 ∧
    ∀ t ∈ Set.Ioo 0 T_reg, (sol t).1 = e_ctr → (sol t).2 < 0 := by
  have heps1 : eps ≤ c_mid / 3 := heps.trans ((min_le_left _ _).trans (min_le_left _ _))
  have heps2 : eps ≤ u₀ / 4 := heps.trans ((min_le_left _ _).trans (min_le_right _ _))
  have heps3 : eps ≤ η / 2 := heps.trans (min_le_right _ _)
  have hT_pos : 0 < T_reg := by linarith [abs_lt.mp hT_close]
  have hT_lt : T_reg < T₀ + 1 := by linarith [abs_lt.mp hT_close]
  have hv_end : u₀ / 4 < (sol T_reg).2 := by
    have hTT : T_reg ∈ Set.Icc (T₀ - η) (T₀ + η) := ⟨by linarith [abs_lt.mp hT_close], by linarith [abs_lt.mp hT_close]⟩
    have hd0 := hdist T_reg ⟨hT_pos.le, hT_lt.le⟩
    rw [Prod.dist_eq] at hd0
    have hd := (le_max_right _ _).trans hd0.le
    rw [Real.dist_eq] at hd
    linarith [h_vT T_reg hTT, (abs_le.1 hd).1]
  refine ⟨hT_pos, hT_lt, hv_end, fun t ht hzt => ?_⟩
  have ht_Icc : t ∈ Set.Icc 0 (T₀ + 1) := ⟨ht.1.le, ht.2.le.trans hT_lt.le⟩
  have hsol_v_pos_left : ∀ s ∈ Set.Icc 0 η, 0 < (sol s).2 := fun s hs => by
    have hs1 : s ∈ Set.Icc 0 (T₀ + 1) := ⟨hs.1, hs.2.trans (by linarith)⟩
    have hd0 := hdist s hs1
    rw [Prod.dist_eq] at hd0
    have hd := (le_max_right _ _).trans hd0.le
    rw [Real.dist_eq] at hd
    linarith [h_v0 s hs, (abs_le.1 hd).1]
  have hsol_v_pos_right : ∀ s ∈ Set.Icc (T₀ - η) T_reg, 0 < (sol s).2 := fun s hs => by
    have hs1 : s ∈ Set.Icc (T₀ - η) (T₀ + η) := ⟨hs.1, hs.2.trans (by linarith [abs_lt.mp hT_close])⟩
    have hs2 : s ∈ Set.Icc 0 (T₀ + 1) := ⟨by linarith [hs.1], hs.2.trans hT_lt.le⟩
    have hd0 := hdist s hs2
    rw [Prod.dist_eq] at hd0
    have hd := (le_max_right _ _).trans hd0.le
    rw [Real.dist_eq] at hd
    linarith [h_vT s hs1, (abs_le.1 hd).1]
  rcases le_or_gt t η with ht1 | ht1
  · exfalso
    have hmono : StrictMonoOn (fun s => (sol s).1) (Set.Icc 0 t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun s hs => ((hode s ⟨hs.1, hs.2.trans ht.2.le⟩).continuousAt.continuousWithinAt).fst)
        fun s hs => ?_
      rw [interior_Icc] at hs
      have hd : HasDerivAt (fun r => (sol r).1) (sol s).2 s :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hode s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      rw [hd.deriv]; exact hsol_v_pos_left s ⟨hs.1.le, hs.2.le.trans ht1⟩
    have hlt := hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
    linarith [hsol_0, hzt]
  · rcases lt_or_ge t (T₀ - η) with ht2 | ht2
    · have hdx : |(γ₀ t).1 - e₀| < 2 * eps := by
        have hd0 := hdist t ht_Icc
        rw [Prod.dist_eq] at hd0
        have hd := (le_max_left _ _).trans_lt hd0
        rw [Real.dist_eq] at hd
        calc |(γ₀ t).1 - e₀| = |((γ₀ t).1 - (sol t).1) + (e_ctr - e₀)| := by rw [hzt]; ring_nf
          _ ≤ |(γ₀ t).1 - (sol t).1| + |e_ctr - e₀| := abs_add_le _ _
          _ < eps + eps := add_lt_add (by rwa [abs_sub_comm]) he_close
          _ = 2 * eps := by ring
      have hmid := h_mid t ⟨ht1.le, ht2.le⟩
      have hv_neg : -(γ₀ t).2 ≥ c_mid := by
        rcases le_max_iff.1 hmid with h | h
        · linarith
        · exact h
      have hd0 := hdist t ht_Icc
      rw [Prod.dist_eq] at hd0
      have hd := (le_max_right _ _).trans hd0.le
      rw [Real.dist_eq] at hd
      linarith [(abs_le.1 hd).2]
    · exfalso
      have hmono : StrictMonoOn (fun s => (sol s).1) (Set.Icc t T_reg) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun s hs => ((hode s ⟨ht.1.le.trans hs.1, hs.2⟩).continuousAt.continuousWithinAt).fst)
          fun s hs => ?_
        rw [interior_Icc] at hs
        have hd : HasDerivAt (fun r => (sol r).1) (sol s).2 s :=
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            (hode s ⟨ht.1.le.trans hs.1.le, hs.2.le⟩)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
        rw [hd.deriv]; exact hsol_v_pos_right s ⟨ht2.trans hs.1.le, hs.2.le⟩
      have hlt := hmono ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2
      linarith [hsol_T, hzt]

private lemma regReturn_implicit {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (w₀ : ℝ × ℝ × ℝ) {u₀ : ℝ} (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ ^ 2 < -wellHctr b₀ c₀ s c) :
    let fp₀ := baseFParam b₀ c₀ s c
    ∃ (U_fp : Set FParam) (U_w : Set (ℝ × ℝ × ℝ)) (r_μ r_u δ_e T₀ : ℝ)
      (e_ctr : FParam → ℝ)
      (P_reg T_reg : (FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ → ℝ)
      (solMap : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) → C(Set.Icc (-1 : ℝ) (T₀ + 1), ℝ × ℝ)),
      IsOpen U_fp ∧ fp₀ ∈ U_fp ∧ IsOpen U_w ∧ w₀ ∈ U_w ∧ 0 < r_μ ∧ 0 < r_u ∧ 0 < δ_e ∧ 0 < T₀ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e_ctr U_fp ∧ e_ctr fp₀ = Real.sqrt (wellPlim b₀ c₀ s c) ∧
      (∀ fp ∈ U_fp, 0 < fp 0 ∧ 0 < e_ctr fp ∧ U_fam fp (e_ctr fp ^ fp 0) = 0 ∧
        deriv (F_fam fp) (e_ctr fp) < 0 ∧
        ∀ e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e, U_fam fp (e ^ fp 0) = 0 → e = e_ctr fp) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) P_reg ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball u₀ r_u)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) T_reg ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball u₀ r_u)) ∧
      T_reg ((fp₀, w₀), 0, u₀) = T₀ ∧ P_reg ((fp₀, w₀), 0, u₀) = u₀ ∧
      (∀ u ∈ Metric.ball u₀ r_u, 0 < u ∧ u ^ 2 < -wellHctr b₀ c₀ s c) ∧
      (∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball (0 : ℝ) r_μ, ∀ u ∈ Metric.ball u₀ r_u,
        let q := ((fp, w), μ, u)
        let sol : ℝ → ℝ × ℝ := fun t =>
          if ht : t ∈ Set.Icc (-1 : ℝ) (T₀ + 1) then solMap ((fp, w, μ), (e_ctr fp, u)) ⟨t, ht⟩ else (0, 0)
        0 < T_reg q ∧ T_reg q < T₀ + 1 ∧ 0 < P_reg q ∧
        (∀ t ∈ Set.Icc 0 (T_reg q), HasDerivAt sol (lienardRHS ((fp, w, μ), sol t)) t ∧ 0 < (sol t).1) ∧
        (∀ t ∈ Set.Icc 0 (T₀ + 1), 0 < (sol t).1) ∧
        sol 0 = (e_ctr fp, u) ∧ sol (T_reg q) = (e_ctr fp, P_reg q) ∧
        (∀ t ∈ Set.Ioo 0 (T_reg q), (sol t).1 = e_ctr fp → (sol t).2 < 0)) ∧
      (∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ u ∈ Metric.ball u₀ r_u,
        ContinuousAt (fun μ => solMap ((fp, w, μ), (e_ctr fp, u))) 0) := by
  intro fp₀
  obtain ⟨U_e, δ_e, e_ctr, hUe_open, hUe_mem, hδe_pos, he_cd, he₀_eq, he_prop, he_uniq⟩ :=
    exists_e_ctr hval hs havail
  obtain ⟨γ₀, T₀, hT₀_pos, hγ₀_cd, hγ₀_0, hγ₀_per, hγ₀_pos, hγ₀_ode, hγ₀_cross, _, _⟩ :=
    conservative_lienard_periodic_curve hval hs havail hu₀_pos hu₀_lt
  let e₀ := Real.sqrt (wellPlim b₀ c₀ s c)
  have hlam0_mem : ∀ t ∈ Set.Icc (-1 : ℝ) (T₀ + 1), (((fp₀, w₀, (0 : ℝ)), γ₀ t) :
      (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ∈ {q | 0 < q.2.1} := fun t _ => hγ₀_pos t
  have hγ₀_ode' : ∀ t ∈ Set.Icc (-1 : ℝ) (T₀ + 1),
      HasDerivWithinAt γ₀ (lienardRHS ((fp₀, w₀, 0), γ₀ t)) (Set.Icc (-1) (T₀ + 1)) t := fun t _ => by
    have h_eq : lienardRHS ((fp₀, w₀, 0), γ₀ t) = ((γ₀ t).2, F_fam fp₀ (γ₀ t).1) := by
      simp [lienardRHS, G_fam]
    rw [h_eq]; exact (hγ₀_ode t).hasDerivWithinAt
  have hW_open : IsOpen ({q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) | 0 < q.2.1}) :=
    isOpen_lt continuous_const continuous_snd.fst
  obtain ⟨sol⟩ := exists_parametricODESolution (a := -1) (b := T₀ + 1)
    (by norm_num) (by linarith) hW_open lienardRHS_contDiffOn hlam0_mem hγ₀_0 hγ₀_ode'
  obtain ⟨W_p, hWp_open, hWp_mem, hWsol_cd, hjoint_cd⟩ :=
    parametricODESolution_joint_contDiffOn (by norm_num) (by linarith)
      hW_open lienardRHS_contDiffOn hlam0_mem hγ₀_0 hγ₀_ode' sol
  let Λ := (FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ
  let q₀ : Λ := ((fp₀, w₀), 0, u₀)
  let g_sol : Λ × ℝ → ℝ × ℝ := fun p =>
    sol.solMap ((p.1.1.1, p.1.1.2, p.1.2.1), (e_ctr p.1.1.1, p.1.2.2))
      (clampIcc (-1) (T₀ + 1) (by linarith) p.2)
  let Φ : Λ × ℝ → ℝ := fun p => (g_sol p).1 - e_ctr p.1.1.1
  let e_arg : Λ × ℝ → FParam := fun p => p.1.1.1
  let W₀ : Set (Λ × ℝ) :=
    (e_arg ⁻¹' U_e ∩ (fun p : Λ × ℝ => ((p.1.1.1, p.1.1.2, p.1.2.1), (e_ctr p.1.1.1, p.1.2.2))) ⁻¹' W_p) ∩
      ((fun p : Λ × ℝ => p.2) ⁻¹' Set.Ioo (-1 : ℝ) (T₀ + 1))
  have he_p_cont : Continuous e_arg := continuous_fst.fst.fst
  have h_embed_contOn : ContinuousOn
      (fun p : Λ × ℝ => (p.2, ((p.1.1.1, p.1.1.2, p.1.2.1), (e_ctr p.1.1.1, p.1.2.2))))
      (e_arg ⁻¹' U_e) := by
    refine continuous_snd.continuousOn.prodMk ?_
    refine ((he_p_cont.continuousOn.prodMk (continuous_fst.fst.snd.continuousOn.prodMk
      continuous_fst.snd.fst.continuousOn)).prodMk ?_)
    exact (he_cd.continuousOn.comp he_p_cont.continuousOn fun _ hp => hp).prodMk
      continuous_fst.snd.snd.continuousOn
  have hW₀_open : IsOpen W₀ := by
    have h1 : IsOpen (e_arg ⁻¹' U_e) := hUe_open.preimage he_p_cont
    have h2 : IsOpen ((fun p : Λ × ℝ => p.2) ⁻¹' Set.Ioo (-1 : ℝ) (T₀ + 1)) :=
      isOpen_Ioo.preimage continuous_snd
    have h3 : IsOpen (e_arg ⁻¹' U_e ∩
        (fun p : Λ × ℝ => ((p.1.1.1, p.1.1.2, p.1.2.1), (e_ctr p.1.1.1, p.1.2.2))) ⁻¹' W_p) :=
      ContinuousOn.isOpen_inter_preimage
        (h_embed_contOn.snd) h1 hWp_open
    exact h3.inter h2
  have hW₀_mem : (q₀, T₀) ∈ W₀ := by
    refine ⟨⟨hUe_mem, ?_⟩, ⟨by linarith, by linarith⟩⟩
    simpa [q₀, fp₀, he₀_eq, e₀] using hWp_mem
  have he_sub_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Λ × ℝ => e_ctr p.1.1.1) W₀ :=
    he_cd.comp (contDiff_fst.fst.fst.contDiffOn) fun _ hp => hp.1.1
  have h_embed_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Λ × ℝ => (p.2, ((p.1.1.1, p.1.1.2, p.1.2.1), (e_ctr p.1.1.1, p.1.2.2)))) W₀ :=
    contDiffOn_snd.prodMk
      ((contDiff_fst.fst.fst.contDiffOn.prodMk
        (contDiff_fst.fst.snd.contDiffOn.prodMk contDiff_fst.snd.fst.contDiffOn)).prodMk
        (he_sub_cd.prodMk contDiff_fst.snd.snd.contDiffOn))
  have hW₀_g_cd : ContDiffOn ℝ (⊤ : ℕ∞) g_sol W₀ :=
    hjoint_cd.comp h_embed_cd fun _ hp => ⟨hp.2, hp.1.2⟩
  have hW₀_Φ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ W₀ := hW₀_g_cd.fst.sub he_sub_cd
  have hΦ_0 : Φ (q₀, T₀) = 0 := by
    have hcl : clampIcc (-1) (T₀ + 1) (by linarith) T₀ = ⟨T₀, by linarith, by linarith⟩ := by
      ext; exact clampIcc_of_mem (by linarith) ⟨by linarith, by linarith⟩
    have hq_arg : ((q₀.1.1, q₀.1.2, q₀.2.1), (e_ctr q₀.1.1, q₀.2.2)) = ((fp₀, w₀, 0), (e₀, u₀)) := by
      simp [q₀, fp₀, he₀_eq, e₀]
    dsimp [Φ, g_sol]; rw [hcl, hq_arg, sol.solMap_self]
    have hper0 := hγ₀_per 0; rw [zero_add, hγ₀_0] at hper0; rw [hper0]
    simp only [q₀]; rw [he₀_eq]; ring
  have hΦ_der : deriv (fun T => Φ (q₀, T)) T₀ ≠ 0 := by
    have hfn : (fun T => g_sol (q₀, T)) =ᶠ[𝓝 T₀] γ₀ := by
      filter_upwards [Icc_mem_nhds (by linarith : (-1 : ℝ) < T₀) (by linarith : T₀ < T₀ + 1)] with T hT
      have hcl : clampIcc (-1) (T₀ + 1) (by linarith) T = ⟨T, hT⟩ := by ext; exact clampIcc_of_mem _ hT
      have hq_arg : ((q₀.1.1, q₀.1.2, q₀.2.1), (e_ctr q₀.1.1, q₀.2.2)) = ((fp₀, w₀, 0), (e₀, u₀)) := by
        simp [q₀, fp₀, he₀_eq, e₀]
      dsimp [g_sol]; rw [hcl, hq_arg, sol.solMap_self]
    have hd_γ : HasDerivAt (fun t => (γ₀ t).1) (γ₀ T₀).2 T₀ :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt T₀ (hγ₀_ode T₀)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    have hper0 := hγ₀_per 0; rw [zero_add, hγ₀_0] at hper0; rw [hper0] at hd_γ
    have hΦ_ev : (fun T => Φ (q₀, T)) =ᶠ[𝓝 T₀] fun T => (γ₀ T).1 - e₀ :=
      hfn.mono fun T hT => by simp [Φ, hT, q₀, fp₀, he₀_eq, e₀]
    rw [hΦ_ev.deriv_eq, (hd_γ.sub_const e₀).deriv]
    exact hu₀_pos.ne'
  obtain ⟨U_imp, δ_T, T_reg, hU_imp_open, hq₀_imp, hδT_pos, hT_cd, hT₀_eq, hU_imp_spec, _⟩ :=
    exists_implicitFunction_contDiffOn hW₀_open hW₀_Φ_cd hW₀_mem hΦ_0 hΦ_der
  have hγ₀_T₀ : γ₀ T₀ = (e₀, u₀) := by simpa [zero_add, hγ₀_0] using hγ₀_per 0
  have hcont_snd : Continuous (fun t => (γ₀ t).2) := hγ₀_cd.continuous.snd
  rcases Metric.eventually_nhds_iff.1
    ((hcont_snd.continuousAt (x := 0)).eventually (Ioi_mem_nhds (show u₀ / 2 < (γ₀ 0).2 by rw [hγ₀_0]; linarith))) with ⟨η₁, hη₁, hη₁_spec⟩
  rcases Metric.eventually_nhds_iff.1
    ((hcont_snd.continuousAt (x := T₀)).eventually (Ioi_mem_nhds (show u₀ / 2 < (γ₀ T₀).2 by rw [hγ₀_T₀]; linarith))) with ⟨η₂, hη₂, hη₂_spec⟩
  let η := min (min (η₁ / 2) (η₂ / 2)) (min (T₀ / 4) 1)
  have hη_pos : 0 < η := lt_min (lt_min (half_pos hη₁) (half_pos hη₂)) (lt_min (by positivity) one_pos)
  have hη_T : η ≤ T₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_one : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let Φ₀ : ℝ → ℝ := fun t => max |(γ₀ t).1 - e₀| (-(γ₀ t).2)
  have hΦ₀_cont : Continuous Φ₀ := (hγ₀_cd.continuous.fst.sub continuous_const).abs.max hcont_snd.neg
  obtain ⟨t_m, ht_m_mem, ht_m_min⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc η (T₀ - η))).exists_isMinOn
      ⟨η, le_rfl, by linarith⟩ hΦ₀_cont.continuousOn
  let c_mid := Φ₀ t_m
  have hc_mid_pos : 0 < c_mid := by
    by_cases heq : (γ₀ t_m).1 = e₀
    · exact lt_of_lt_of_le (neg_pos.2 (hγ₀_cross t_m ⟨hη_pos.trans_le ht_m_mem.1,
        by linarith [ht_m_mem.2, hη_pos]⟩ heq)) (le_max_right _ _)
    · exact lt_of_lt_of_le (abs_pos.2 (sub_ne_zero.2 heq)) (le_max_left _ _)
  let eps := min (min (c_mid / 3) (u₀ / 4)) (η / 2)
  have heps_pos : 0 < eps := lt_min (lt_min (by positivity) (by positivity)) (half_pos hη_pos)
  have hcont_embed : ContinuousAt (fun q : Λ => ((q.1.1, q.1.2, q.2.1), (e_ctr q.1.1, q.2.2))) q₀ :=
    (continuousAt_fst.fst.prodMk (continuousAt_fst.snd.prodMk continuousAt_snd.fst)).prodMk
      (((he_cd.continuousOn.continuousAt (hUe_open.mem_nhds hUe_mem)).comp_of_eq
        (continuousAt_fst.fst (x := q₀)) rfl).prodMk continuousAt_snd.snd)
  have h0_eq : ((q₀.1.1, q₀.1.2, q₀.2.1), (e_ctr q₀.1.1, q₀.2.2)) = ((fp₀, w₀, 0), (e₀, u₀)) := by
    simp [q₀, fp₀, he₀_eq, e₀]
  have h_ode_ev : ∀ᶠ q : Λ in 𝓝 q₀,
      ((q.1.1, q.1.2, q.2.1), (e_ctr q.1.1, q.2.2)) ∈
        {p | (∀ t : Set.Icc (-1 : ℝ) (T₀ + 1), 0 < (sol.solMap p t).1) ∧
          (sol.solMap p ⟨0, by norm_num, by linarith⟩ = p.2) ∧
          (∀ (hab : (-1 : ℝ) ≤ T₀ + 1) (t : Set.Icc (-1 : ℝ) (T₀ + 1)),
            HasDerivWithinAt (fun s => sol.solMap p (clampIcc (-1) (T₀ + 1) hab s))
              (lienardRHS (p.1, sol.solMap p t)) (Set.Icc (-1) (T₀ + 1)) t)} := by
    have hev_p := sol.solMap_mem.and ((sol.solMap_zero.mono fun _ h => h (by norm_num) (by linarith)).and
      sol.solMap_derivWithin)
    exact (hcont_embed.tendsto.mono_right (by rw [h0_eq])).eventually hev_p
  have h_unif_ev : ∀ᶠ q : Λ in 𝓝 q₀,
      dist (sol.solMap ((q.1.1, q.1.2, q.2.1), (e_ctr q.1.1, q.2.2)))
        (sol.solMap ((fp₀, w₀, 0), (e₀, u₀))) < eps := by
    have hcont_s : Tendsto (fun q : Λ => sol.solMap ((q.1.1, q.1.2, q.2.1), (e_ctr q.1.1, q.2.2)))
        (𝓝 q₀) (𝓝 (sol.solMap ((fp₀, w₀, 0), (e₀, u₀)))) :=
      ((sol.contDiff_solMap.continuousAt.tendsto.comp
        (hcont_embed.tendsto.mono_right (by rw [h0_eq]))))
    exact hcont_s.eventually (Metric.ball_mem_nhds _ heps_pos)
  have he_near_ev : ∀ᶠ q : Λ in 𝓝 q₀, |e_ctr q.1.1 - e₀| < eps :=
    (((he_cd.continuousOn.continuousAt (hUe_open.mem_nhds hUe_mem)).comp_of_eq
      (continuousAt_fst.fst (x := q₀)) rfl).tendsto.mono_right (by
        dsimp only [Function.comp_def, q₀]; rw [he₀_eq])).eventually (Metric.ball_mem_nhds e₀ heps_pos)
  have hT_near_ev : ∀ᶠ q : Λ in 𝓝 q₀, |T_reg q - T₀| < eps :=
    (hT_cd.continuousOn.continuousAt (hU_imp_open.mem_nhds hq₀_imp)).eventually
      (by rw [hT₀_eq]; exact Metric.ball_mem_nhds T₀ heps_pos)
  have h_u_pos_ev : ∀ᶠ q : Λ in 𝓝 q₀, 0 < q.2.2 ∧ q.2.2 ^ 2 < -wellHctr b₀ c₀ s c := by
    have hu_c : ContinuousAt (fun q : Λ => q.2.2) q₀ := continuousAt_snd.snd
    exact hu_c.eventually ((eventually_gt_nhds hu₀_pos).and
      (((continuousAt_id (x := u₀)).pow 2).eventually (Iio_mem_nhds hu₀_lt)))
  have hWsol_ev : ∀ᶠ q : Λ in 𝓝 q₀, ((q.1.1, q.1.2, q.2.1), (e_ctr q.1.1, q.2.2)) ∈ W_p :=
    (hcont_embed.tendsto.mono_right (by rw [h0_eq])).eventually (hWp_open.mem_nhds hWp_mem)
  have hUimp_ev : ∀ᶠ q : Λ in 𝓝 q₀, q ∈ U_imp := hU_imp_open.mem_nhds hq₀_imp
  have h_all_ev : ∀ᶠ q : Λ in 𝓝 q₀,
      q ∈ U_imp ∧ q.1.1 ∈ U_e ∧ ((q.1.1, q.1.2, q.2.1), (e_ctr q.1.1, q.2.2)) ∈ W_p ∧
      (0 < q.2.2 ∧ q.2.2 ^ 2 < -wellHctr b₀ c₀ s c) ∧
      |e_ctr q.1.1 - e₀| < eps ∧ |T_reg q - T₀| < eps ∧
      dist (sol.solMap ((q.1.1, q.1.2, q.2.1), (e_ctr q.1.1, q.2.2)))
        (sol.solMap ((fp₀, w₀, 0), (e₀, u₀))) < eps ∧
      ((q.1.1, q.1.2, q.2.1), (e_ctr q.1.1, q.2.2)) ∈
        {p | (∀ t : Set.Icc (-1 : ℝ) (T₀ + 1), 0 < (sol.solMap p t).1) ∧
          (sol.solMap p ⟨0, by norm_num, by linarith⟩ = p.2) ∧
          (∀ (hab : (-1 : ℝ) ≤ T₀ + 1) (t : Set.Icc (-1 : ℝ) (T₀ + 1)),
            HasDerivWithinAt (fun s => sol.solMap p (clampIcc (-1) (T₀ + 1) hab s))
              (lienardRHS (p.1, sol.solMap p t)) (Set.Icc (-1) (T₀ + 1)) t)} :=
    hUimp_ev.and ((continuousAt_fst.fst.eventually (hUe_open.mem_nhds hUe_mem)).and
      (hWsol_ev.and (h_u_pos_ev.and (he_near_ev.and (hT_near_ev.and (h_unif_ev.and h_ode_ev))))))
  rcases mem_nhds_prod_iff.1 h_all_ev with ⟨U_12, hU_12_mem, U_34, hU_34_mem, hU_prod⟩
  rcases mem_nhds_prod_iff.1 hU_12_mem with ⟨U_fp, hU_fp_mem, U_w, hU_w_mem, hU_12⟩
  rcases mem_nhds_prod_iff.1 hU_34_mem with ⟨U_μ, hU_μ_mem, U_u, hU_u_mem, hU_34⟩
  rcases mem_nhds_iff.1 hU_fp_mem with ⟨U_fp', hU_fp'_sub, hU_fp'_open, hfp₀_mem⟩
  rcases mem_nhds_iff.1 hU_w_mem with ⟨U_w', hU_w'_sub, hU_w'_open, hw₀_mem⟩
  rcases Metric.mem_nhds_iff.1 hU_μ_mem with ⟨r_μ, hr_μ, hr_μ_sub⟩
  rcases Metric.mem_nhds_iff.1 hU_u_mem with ⟨r_u, hr_u, hr_u_sub⟩
  let P_reg : Λ → ℝ := fun q => (g_sol (q, T_reg q)).2
  have hrect_sub : (U_fp' ×ˢ U_w') ×ˢ (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball u₀ r_u) ⊆ U_imp := fun q hq =>
    (hU_prod ⟨hU_12 ⟨hU_fp'_sub hq.1.1, hU_w'_sub hq.1.2⟩, hU_34 ⟨hr_μ_sub hq.2.1, hr_u_sub hq.2.2⟩⟩).1
  have hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) P_reg ((U_fp' ×ˢ U_w') ×ˢ (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball u₀ r_u)) :=
    (hW₀_g_cd.comp (contDiffOn_id.prodMk (hT_cd.mono hrect_sub))
      fun q hq => (hU_imp_spec q (hrect_sub hq)).1).snd
  refine ⟨U_fp', U_w', r_μ, r_u, δ_e, T₀, e_ctr, P_reg, T_reg, sol.solMap,
    hU_fp'_open, hfp₀_mem, hU_w'_open, hw₀_mem, hr_μ, hr_u, hδe_pos, hT₀_pos,
    he_cd.mono (fun fp hfp => by
      have hmem : ((fp, w₀), (0 : ℝ), u₀) ∈ U_12 ×ˢ U_34 :=
        ⟨hU_12 ⟨hU_fp'_sub hfp, hU_w'_sub hw₀_mem⟩,
          hU_34 ⟨hr_μ_sub (Metric.mem_ball_self hr_μ), hr_u_sub (Metric.mem_ball_self hr_u)⟩⟩
      exact (hU_prod hmem).2.1),
    he₀_eq, ?_, hP_cd, hT_cd.mono hrect_sub, hT₀_eq, ?_, ?_, ?_, ?_⟩
  · intro fp hfp
    have hmem : ((fp, w₀), (0 : ℝ), u₀) ∈ U_12 ×ˢ U_34 :=
      ⟨hU_12 ⟨hU_fp'_sub hfp, hU_w'_sub hw₀_mem⟩,
        hU_34 ⟨hr_μ_sub (Metric.mem_ball_self hr_μ), hr_u_sub (Metric.mem_ball_self hr_u)⟩⟩
    have hfp_e := (hU_prod hmem).2.1
    obtain ⟨hk, he_p, _, hU0, hdF⟩ := he_prop fp hfp_e
    exact ⟨hk, he_p, hU0, hdF, fun e he hUe => he_uniq fp hfp_e e he hUe⟩
  · have hcl : clampIcc (-1) (T₀ + 1) (by linarith) T₀ = ⟨T₀, by linarith, by linarith⟩ := by
      ext; exact clampIcc_of_mem (by linarith) ⟨by linarith, by linarith⟩
    have hq_arg : ((q₀.1.1, q₀.1.2, q₀.2.1), (e_ctr q₀.1.1, q₀.2.2)) = ((fp₀, w₀, 0), (e₀, u₀)) := by
      simp [q₀, fp₀, he₀_eq, e₀]
    dsimp [P_reg, g_sol]; rw [hT₀_eq, hcl, hq_arg, sol.solMap_self, hγ₀_T₀]
  · intro u hu
    have hmem : ((fp₀, w₀), (0 : ℝ), u) ∈ U_12 ×ˢ U_34 :=
      ⟨hU_12 ⟨hU_fp'_sub hfp₀_mem, hU_w'_sub hw₀_mem⟩,
        hU_34 ⟨hr_μ_sub (Metric.mem_ball_self hr_μ), hr_u_sub hu⟩⟩
    exact (hU_prod hmem).2.2.2.1
  · intro fp hfp w hw μ hμ u hu q sol_fn
    have hmem : q ∈ U_12 ×ˢ U_34 :=
      ⟨hU_12 ⟨hU_fp'_sub hfp, hU_w'_sub hw⟩, hU_34 ⟨hr_μ_sub hμ, hr_u_sub hu⟩⟩
    have hq_all := hU_prod hmem
    obtain ⟨hq_imp, _, _, hq_u, hq_e, hq_T, hq_dist, hq_pos_t, hq_0, hq_ode⟩ := hq_all
    have h_ode_Icc : ∀ t ∈ Set.Icc 0 (T_reg q),
        HasDerivAt sol_fn (lienardRHS ((fp, w, μ), sol_fn t)) t ∧ 0 < (sol_fn t).1 := fun t ht => by
      have heps_half : eps ≤ 1 / 2 := (min_le_right _ _).trans (by linarith [hη_one])
      have ht_Ioo : t ∈ Set.Ioo (-1 : ℝ) (T₀ + 1) :=
        ⟨by linarith [ht.1], ht.2.trans_lt (by linarith [abs_lt.mp hq_T, heps_half])⟩
      have ht_Icc : t ∈ Set.Icc (-1 : ℝ) (T₀ + 1) := Set.Ioo_subset_Icc_self ht_Ioo
      have hcl : clampIcc (-1) (T₀ + 1) (by linarith) t = ⟨t, ht_Icc⟩ := by ext; exact clampIcc_of_mem _ ht_Icc
      have hd := (hq_ode (by linarith) ⟨t, ht_Icc⟩).hasDerivAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)
      have hev_fn : (fun s => sol.solMap ((fp, w, μ), (e_ctr fp, u))
            (clampIcc (-1) (T₀ + 1) (by linarith) s)) =ᶠ[𝓝 t] sol_fn := by
        filter_upwards [Icc_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
        have hcl_s : clampIcc (-1) (T₀ + 1) (by linarith) s = ⟨s, hs⟩ := by ext; exact clampIcc_of_mem _ hs
        dsimp [sol_fn]; rw [hcl_s, dif_pos hs]
      refine ⟨?_, ?_⟩
      · simpa only [sol_fn, dif_pos ht_Icc, ← hcl] using hd.congr_of_eventuallyEq hev_fn.symm
      · dsimp [sol_fn]; rw [dif_pos ht_Icc]; exact hq_pos_t ⟨t, ht_Icc⟩
    have hsol0 : sol_fn 0 = (e_ctr fp, u) := by
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) (T₀ + 1) := ⟨by norm_num, by linarith⟩
      dsimp [sol_fn]; rw [dif_pos h0_mem]; exact hq_0
    have hsolT_eq : sol_fn (T_reg q) = g_sol (q, T_reg q) := by
      have heps_half : eps ≤ 1 / 2 := (min_le_right _ _).trans (by linarith [hη_one])
      have hT_Icc : T_reg q ∈ Set.Icc (-1 : ℝ) (T₀ + 1) :=
        ⟨by linarith [abs_lt.mp hq_T, heps_half], by linarith [abs_lt.mp hq_T, heps_half]⟩
      have hcl : clampIcc (-1) (T₀ + 1) (by linarith) (T_reg q) = ⟨T_reg q, hT_Icc⟩ := by
        ext; exact clampIcc_of_mem _ hT_Icc
      dsimp [sol_fn, g_sol]; rw [dif_pos hT_Icc, hcl]
    have hsolT_fst : (sol_fn (T_reg q)).1 = e_ctr fp := by
      have hΦ := (hU_imp_spec q hq_imp).2.2
      have hΦ_fst : (g_sol (q, T_reg q)).1 = e_ctr fp := sub_eq_zero.1 hΦ
      rw [hsolT_eq]; exact hΦ_fst
    have hsolT_snd : (sol_fn (T_reg q)).2 = P_reg q := by rw [hsolT_eq]
    have hdist_fn : ∀ t ∈ Set.Icc 0 (T₀ + 1), dist (sol_fn t) (γ₀ t) < eps := fun t ht => by
      have ht_Icc : t ∈ Set.Icc (-1 : ℝ) (T₀ + 1) := ⟨by linarith [ht.1], ht.2⟩
      have hγt : γ₀ t = sol.solMap ((fp₀, w₀, 0), (e₀, u₀)) ⟨t, ht_Icc⟩ := (sol.solMap_self ⟨t, ht_Icc⟩).symm
      dsimp [sol_fn]; rw [dif_pos ht_Icc, hγt]
      exact (ContinuousMap.dist_apply_le_dist _).trans_lt (by simpa [hγ₀_0, e₀] using hq_dist)
    have h_v0 : ∀ t ∈ Set.Icc 0 η, u₀ / 2 < (γ₀ t).2 := fun t ht =>
      hη₁_spec (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2, min_le_left (η₁ / 2) (η₂ / 2), min_le_left (min (η₁ / 2) (η₂ / 2)) (min (T₀ / 4) 1)])
    have h_vT : ∀ t ∈ Set.Icc (T₀ - η) (T₀ + η), u₀ / 2 < (γ₀ t).2 := fun t ht =>
      hη₂_spec (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_right (η₁ / 2) (η₂ / 2), min_le_left (min (η₁ / 2) (η₂ / 2)) (min (T₀ / 4) 1)])
    have h_mid_prop : ∀ t ∈ Set.Icc η (T₀ - η), c_mid ≤ max |(γ₀ t).1 - e₀| (-(γ₀ t).2) := fun t ht =>
      ht_m_min ht
    obtain ⟨hTp, hTlt, hv_pos, hcross⟩ := regReturn_cross_neg_of_close hT₀_pos hη_pos
      hη_T hη_one hc_mid_pos hu₀_pos le_rfl h_v0 h_vT h_mid_prop hq_e hq_T hdist_fn
      (by rw [hsol0]) hsolT_fst (fun t ht => (h_ode_Icc t ht).1)
    have hpos_full : ∀ t ∈ Set.Icc 0 (T₀ + 1), 0 < (sol_fn t).1 := fun t ht => by
      have htc : t ∈ Set.Icc (-1 : ℝ) (T₀ + 1) := ⟨by linarith [ht.1], ht.2⟩
      dsimp [sol_fn]; rw [dif_pos htc]; exact hq_pos_t ⟨t, htc⟩
    refine ⟨hTp, hTlt, by linarith [hq_u.1, hv_pos, hsolT_snd], h_ode_Icc, hpos_full, hsol0,
      Prod.ext hsolT_fst hsolT_snd, hcross⟩
  · intro fp hfp w hw u hu
    have hmem : ((fp, w), (0 : ℝ), u) ∈ U_12 ×ˢ U_34 :=
      ⟨hU_12 ⟨hU_fp'_sub hfp, hU_w'_sub hw⟩,
        hU_34 ⟨hr_μ_sub (Metric.mem_ball_self hr_μ), hr_u_sub hu⟩⟩
    have hq_mem := (hU_prod hmem).2.2.1
    exact (hWsol_cd.continuousOn.continuousAt (hWp_open.mem_nhds hq_mem)).comp_of_eq
      ((continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)).prodMk continuousAt_const) rfl

private lemma regReturn_mu_zero_formula {b₀ c₀ s c u₀ r_μ r_u T₀ : ℝ}
    {U_fp : Set FParam} {U_w : Set (ℝ × ℝ × ℝ)} {e_ctr : FParam → ℝ}
    {P_reg T_reg Q_reg : (FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ → ℝ}
    {solMap : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) → C(Set.Icc (-1 : ℝ) (T₀ + 1), ℝ × ℝ)}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c) (hT₀ : 0 < T₀)
    (hfp₀_mem : baseFParam b₀ c₀ s c ∈ U_fp) (he₀ : e_ctr (baseFParam b₀ c₀ s c) = Real.sqrt (wellPlim b₀ c₀ s c))
    (hr_μ : 0 < r_μ) (hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) P_reg ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball u₀ r_u)))
    (hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_reg ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball u₀ r_u)))
    (hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Q_reg ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball u₀ r_u)))
    (hU_fp_open : IsOpen U_fp) (hU_w_open : IsOpen U_w)
    (hPQ : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball (0 : ℝ) r_μ, ∀ u ∈ Metric.ball u₀ r_u,
      P_reg ((fp, w), μ, u) - u = μ * Q_reg ((fp, w), μ, u))
    (hu_pos : ∀ u ∈ Metric.ball u₀ r_u, 0 < u ∧ u ^ 2 < -wellHctr b₀ c₀ s c)
    (hode_all : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball (0 : ℝ) r_μ, ∀ u ∈ Metric.ball u₀ r_u,
      let q := ((fp, w), μ, u)
      let sol : ℝ → ℝ × ℝ := fun t =>
        if ht : t ∈ Set.Icc (-1 : ℝ) (T₀ + 1) then solMap ((fp, w, μ), (e_ctr fp, u)) ⟨t, ht⟩ else (0, 0)
      0 < T_reg q ∧ T_reg q < T₀ + 1 ∧ 0 < P_reg q ∧
      (∀ t ∈ Set.Icc 0 (T_reg q), HasDerivAt sol (lienardRHS ((fp, w, μ), sol t)) t ∧ 0 < (sol t).1) ∧
      (∀ t ∈ Set.Icc 0 (T₀ + 1), 0 < (sol t).1) ∧
      sol 0 = (e_ctr fp, u) ∧ sol (T_reg q) = (e_ctr fp, P_reg q) ∧
      (∀ t ∈ Set.Ioo 0 (T_reg q), (sol t).1 = e_ctr fp → (sol t).2 < 0))
    (hsol_cont : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ u ∈ Metric.ball u₀ r_u,
      ContinuousAt (fun μ => solMap ((fp, w, μ), (e_ctr fp, u))) 0) :
    ∀ w ∈ U_w, ∀ u ∈ Metric.ball u₀ r_u,
      Q_reg ((baseFParam b₀ c₀ s c, w), 0, u) =
        u * Real.sqrt (wellPlim b₀ c₀ s c / wellCp b₀ c₀ s c) *
          K_norm (wellLam b₀ c₀ s c) 0 (u ^ 2 / wellCp b₀ c₀ s c) *
          mRatio b₀ c₀ s c w.1 w.2.1 w.2.2 (wellHctr b₀ c₀ s c + u ^ 2) := by
  intro w hw u hu
  let fp₀ := baseFParam b₀ c₀ s c
  obtain ⟨hu_p, hu_lt⟩ := hu_pos u hu
  obtain ⟨γ_u, T_u, hTu_pos, hγu_cd, hγu_0, hγu_per, hγu_pos, hγu_ode, hγu_cross, _, hmel⟩ :=
    conservative_lienard_periodic_curve hval hs havail hu_p hu_lt
  have hfp0_2 : fp₀ 0 = 2 := by
    by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0 <;> simp [fp₀, baseFParam, hdist]
  let sol0 : ℝ → ℝ × ℝ := fun t =>
    if ht : t ∈ Set.Icc (-1 : ℝ) (T₀ + 1) then solMap ((fp₀, w, 0), (e_ctr fp₀, u)) ⟨t, ht⟩ else (0, 0)
  obtain ⟨hT0_pos, hT0_lt, hP0_pos, hsol0_ode, hsol0_pos_full, hsol0_0, hsol0_T, hsol0_cross⟩ :=
    hode_all fp₀ hfp₀_mem w hw 0 (Metric.mem_ball_self hr_μ) u hu
  have hT_and_sol : T_reg ((fp₀, w), 0, u) = T_u ∧ ∀ t ∈ Set.Icc 0 T_u, sol0 t = γ_u t := by
    let T_min := min (T_reg ((fp₀, w), 0, u)) T_u
    have hTmin_nn : 0 ≤ T_min := le_min hT0_pos.le hTu_pos.le
    have hsol0_0' : sol0 0 = (e_ctr fp₀, u) := hsol0_0
    have hsol0_T' : sol0 (T_reg ((fp₀, w), 0, u)) = (e_ctr fp₀, P_reg ((fp₀, w), 0, u)) := hsol0_T
    have huniq : ∀ t ∈ Set.Icc 0 T_min, sol0 t = γ_u t :=
      contDiff_ode_unique_Icc (f := fun y : ℝ × ℝ => lienardRHS ((fp₀, w, 0), y))
        (W := {p : ℝ × ℝ | 0 < p.1})
        (isOpen_lt continuous_const continuous_fst)
        ((lienardRHS_contDiffOn.comp (contDiff_const (c := (fp₀, w, (0 : ℝ))).prodMk contDiff_id).contDiffOn
          fun _ hy => hy).of_le (WithTop.coe_le_coe.2 le_top))
        hTmin_nn
        (fun t ht => (hsol0_ode t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).2)
        (fun t _ => hγu_pos t)
        (fun t ht => (hsol0_ode t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).1.hasDerivWithinAt)
        (fun t _ => by
          have h_eq : lienardRHS ((fp₀, w, 0), γ_u t) = ((γ_u t).2, F_fam fp₀ (γ_u t).1) := by
            simp [lienardRHS, G_fam]
          rw [h_eq]; exact (hγu_ode t).hasDerivWithinAt)
        (by rw [hsol0_0', he₀, hγu_0])
    have hT_eq : T_reg ((fp₀, w), 0, u) = T_u := by
      rcases lt_trichotomy (T_reg ((fp₀, w), 0, u)) T_u with hlt | heq | hgt
      · have hmin_eq : T_min = T_reg ((fp₀, w), 0, u) := min_eq_left hlt.le
        have hsame := huniq (T_reg ((fp₀, w), 0, u)) ⟨hT0_pos.le, hmin_eq.symm.le⟩
        rw [hsol0_T'] at hsame
        have hneg := hγu_cross (T_reg ((fp₀, w), 0, u)) ⟨hT0_pos, hlt⟩
          (by rw [← he₀]; exact congrArg Prod.fst hsame.symm)
        linarith [hP0_pos, congrArg Prod.snd hsame]
      · exact heq
      · have hmin_eq : T_min = T_u := min_eq_right hgt.le
        have hsame := huniq T_u ⟨hTu_pos.le, hmin_eq.symm.le⟩
        have hγu_T : γ_u T_u = (Real.sqrt (wellPlim b₀ c₀ s c), u) := by
          simpa [zero_add, hγu_0] using hγu_per 0
        rw [hγu_T] at hsame
        have hsol_Tu_fst : (fun t => if ht : t ∈ Set.Icc (-1 : ℝ) (T₀ + 1) then
            solMap ((fp₀, w, 0), (e_ctr fp₀, u)) ⟨t, ht⟩ else (0, 0)) T_u = (Real.sqrt (wellPlim b₀ c₀ s c), u) := hsame
        rw [he₀] at hsol_Tu_fst
        have hneg := hsol0_cross T_u ⟨hTu_pos, hgt⟩
          (by rw [he₀]; exact congrArg Prod.fst hsol_Tu_fst)
        linarith [hu_p, congrArg Prod.snd hsame]
    refine ⟨hT_eq, fun t ht => huniq t ⟨ht.1, by simp [T_min, hT_eq, ht.2]⟩⟩
  have hT_eq := hT_and_sol.1
  have hsol0_eq_γ := hT_and_sol.2
  have hTu_lt : T_u < T₀ + 1 := by rw [← hT_eq]; exact hT0_lt
  have hP0_eq : P_reg ((fp₀, w), 0, u) = u := by
    have := hPQ fp₀ hfp₀_mem w hw 0 (Metric.mem_ball_self hr_μ) u hu
    linarith
  have hopen : IsOpen ((U_fp ×ˢ U_w) ×ˢ (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball u₀ r_u)) :=
    (hU_fp_open.prod hU_w_open).prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hmem0 : ((fp₀, w), (0 : ℝ), u) ∈ (U_fp ×ˢ U_w) ×ˢ (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball u₀ r_u) :=
    ⟨⟨hfp₀_mem, hw⟩, Metric.mem_ball_self hr_μ, hu⟩
  have hLHS_tend : Tendsto (fun μ => ((P_reg ((fp₀, w), μ, u) + u) / 2) * Q_reg ((fp₀, w), μ, u))
      (𝓝[≠] 0) (𝓝 (u * Q_reg ((fp₀, w), 0, u))) := by
    have hP_c : ContinuousAt (fun μ => P_reg ((fp₀, w), μ, u)) 0 :=
      (hP_cd.continuousOn.continuousAt (hopen.mem_nhds hmem0)).comp_of_eq
        (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)) rfl
    have hQ_c : ContinuousAt (fun μ => Q_reg ((fp₀, w), μ, u)) 0 :=
      (hQ_cd.continuousOn.continuousAt (hopen.mem_nhds hmem0)).comp_of_eq
        (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)) rfl
    have ht := (((hP_c.add (continuousAt_const (y := u))).div_const 2).mul hQ_c).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ)))
    change Tendsto (fun μ => (P_reg ((fp₀, w), μ, u) + u) / 2 * Q_reg ((fp₀, w), μ, u))
      (𝓝[≠] 0) (𝓝 ((P_reg ((fp₀, w), 0, u) + u) / 2 * Q_reg ((fp₀, w), 0, u))) at ht
    simpa only [hP0_eq, add_self_div_two] using ht
  -- RHS convergence of `∫ t in 0..(T_reg ((fp₀, w), μ, u)), G_fam 2 w 1 (sol_μ t).1 * (sol_μ t).2 ^ 2`
  let sol_μ : ℝ → ℝ → ℝ × ℝ := fun μ t =>
    if ht : t ∈ Set.Icc (-1 : ℝ) (T₀ + 1) then solMap ((fp₀, w, μ), (e_ctr fp₀, u)) ⟨t, ht⟩ else (0, 0)
  have hsol_t_cont : ∀ μ : ℝ, ContinuousOn (sol_μ μ) (Set.Icc 0 (T₀ + 1)) := fun μ => by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmap : Continuous (fun t : Set.Icc (0 : ℝ) (T₀ + 1) =>
        (⟨t.1, ⟨by linarith [t.2.1], t.2.2⟩⟩ : Set.Icc (-1 : ℝ) (T₀ + 1))) :=
      continuous_subtype_val.subtype_mk _
    have hc : Continuous (fun t : Set.Icc (0 : ℝ) (T₀ + 1) =>
        solMap ((fp₀, w, μ), (e_ctr fp₀, u)) ⟨t.1, ⟨by linarith [t.2.1], t.2.2⟩⟩) :=
      (solMap ((fp₀, w, μ), (e_ctr fp₀, u))).continuous.comp hmap
    refine hc.congr fun t => ?_
    dsimp [sol_μ, Set.domRestrict]; split_ifs with h'
    · rfl
    · exact absurd ⟨by linarith [t.2.1], t.2.2⟩ h'
  have h0_mem_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (T₀ + 1) := ⟨le_rfl, by linarith⟩
  obtain ⟨t_min, ht_min_mem, ht_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, h0_mem_Icc⟩ (hsol_t_cont 0).fst
  let c_z := (sol0 t_min).1
  have hc_z : 0 < c_z := hsol0_pos_full t_min ht_min_mem
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, h0_mem_Icc⟩ (hsol_t_cont 0).norm
  let R_0 := ‖sol0 t_max‖
  let g : ℝ × ℝ → ℝ := fun p => G_fam 2 w 1 p.1 * p.2 ^ 2
  have hg_cont : ContinuousOn g {p : ℝ × ℝ | 0 < p.1} := by
    have hpow : ContinuousOn (fun z : ℝ => z ^ (2 : ℝ)) (Set.Ioi 0) :=
      continuousOn_id.rpow_const fun z hz => Or.inl (Set.mem_Ioi.1 hz).ne'
    have hG_sub : ContinuousOn (fun z : ℝ => G_fam 2 w 1 z) (Set.Ioi 0) := by
      unfold G_fam
      exact continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul hpow)).add
        (continuousOn_const.div hpow fun z hz => (Real.rpow_pos_of_pos hz _).ne'))
    exact (hG_sub.comp continuousOn_fst fun p hp => hp).mul (continuousOn_snd.pow 2)
  let K : Set (ℝ × ℝ) := {p : ℝ × ℝ | c_z / 2 ≤ p.1} ∩ Metric.closedBall (0 : ℝ × ℝ) (R_0 + c_z / 2)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℝ × ℝ) (R_0 + c_z / 2)).inter_left (isClosed_le continuous_const continuous_fst)
  have hK_pos : K ⊆ {p : ℝ × ℝ | 0 < p.1} := fun p hp => lt_of_lt_of_le (half_pos hc_z) hp.1
  have hK_ne : K.Nonempty := ⟨sol0 0,
    by change c_z / 2 ≤ (sol0 0).1; linarith [show c_z ≤ (sol0 0).1 from ht_min h0_mem_Icc],
    by rw [Metric.mem_closedBall, dist_zero_right]; linarith [show ‖sol0 0‖ ≤ R_0 from ht_max h0_mem_Icc]⟩
  obtain ⟨p_max, _, hp_max⟩ := hK_comp.exists_isMaxOn hK_ne (hg_cont.mono hK_pos).abs
  let M := max |g p_max| 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  rcases Metric.eventually_nhds_iff.1 ((hsol_cont fp₀ hfp₀_mem w hw u hu).eventually
      (Metric.ball_mem_nhds _ (half_pos hc_z))) with ⟨r₁', hr₁', hr₁'_spec⟩
  let r₁ := min r₁' r_μ
  have hr₁_pos : 0 < r₁ := lt_min hr₁' hr_μ
  have h_in_K : ∀ μ ∈ Metric.ball (0 : ℝ) r₁, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ + 1),
      sol_μ μ t ∈ K ∧ |g (sol_μ μ t)| ≤ M := fun μ hμ t ht => by
    have hμ' : μ ∈ Metric.ball (0 : ℝ) r₁' := (Metric.mem_ball.1 hμ).trans_le (min_le_left _ _)
    have hd_all := hr₁'_spec hμ'
    have htc : t ∈ Set.Icc (-1 : ℝ) (T₀ + 1) := ⟨by linarith [ht.1], ht.2⟩
    have hd_t : dist (sol_μ μ t) (sol0 t) < c_z / 2 := by
      dsimp [sol_μ, sol0]; rw [dif_pos htc, dif_pos htc]
      exact (ContinuousMap.dist_apply_le_dist _).trans_lt hd_all
    have hd_prod := hd_t
    rw [Prod.dist_eq] at hd_prod
    have hd1 : |(sol_μ μ t).1 - (sol0 t).1| < c_z / 2 := (le_max_left _ _).trans_lt hd_prod
    have h_fst : c_z / 2 ≤ (sol_μ μ t).1 := by
      linarith [abs_lt.1 hd1, show c_z ≤ (sol0 t).1 from ht_min ht]
    have h_norm : ‖sol_μ μ t‖ ≤ R_0 + c_z / 2 := by
      calc ‖sol_μ μ t‖ ≤ ‖sol0 t‖ + ‖sol_μ μ t - sol0 t‖ := by
            have := norm_add_le (sol0 t) (sol_μ μ t - sol0 t); rwa [add_sub_cancel] at this
        _ = ‖sol0 t‖ + dist (sol_μ μ t) (sol0 t) := by rw [dist_eq_norm, norm_sub_rev]
        _ ≤ R_0 + c_z / 2 := add_le_add (ht_max ht) hd_t.le
    have hmemK : sol_μ μ t ∈ K := ⟨h_fst, by simpa [Metric.mem_closedBall, dist_zero_right] using h_norm⟩
    exact ⟨hmemK, (hp_max hmemK).trans (le_max_left _ _)⟩
  have h_dct : Tendsto (fun μ => ∫ t in (0 : ℝ)..T_u, g (sol_μ μ t))
      (𝓝[≠] 0) (𝓝 (∫ t in (0 : ℝ)..T_u, g (sol0 t))) := by
    refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => M)
      ?_ ?_ intervalIntegrable_const ?_).mono_left nhdsWithin_le_nhds
    · filter_upwards [Metric.ball_mem_nhds 0 hr₁_pos] with μ hμ
      have hcont : ContinuousOn (fun t => g (sol_μ μ t)) (Set.Icc 0 (T₀ + 1)) :=
        hg_cont.comp (hsol_t_cont μ) fun t ht => hK_pos (h_in_K μ hμ t ht).1
      have hsub_uIoc : Set.uIoc 0 T_u ⊆ Set.Icc 0 T_u := by
        rw [Set.uIoc_of_le hTu_pos.le]; exact Set.Ioc_subset_Icc_self
      exact ((hcont.mono (Set.Icc_subset_Icc le_rfl hTu_lt.le)).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono hsub_uIoc le_rfl)
    · filter_upwards [Metric.ball_mem_nhds 0 hr₁_pos] with μ hμ
      filter_upwards with t ht
      rw [Set.uIoc_of_le hTu_pos.le] at ht
      have ht_Icc : t ∈ Set.Icc 0 (T₀ + 1) := ⟨ht.1.le, ht.2.trans hTu_lt.le⟩
      simpa [Real.norm_eq_abs] using (h_in_K μ hμ t ht_Icc).2
    · filter_upwards with t ht
      rw [Set.uIoc_of_le hTu_pos.le] at ht
      have htc : t ∈ Set.Icc (-1 : ℝ) (T₀ + 1) := ⟨by linarith [ht.1], ht.2.trans hTu_lt.le⟩
      have hpt : Tendsto (fun μ => sol_μ μ t) (𝓝 0) (𝓝 (sol0 t)) := by
        have hev : Tendsto (fun μ => solMap ((fp₀, w, μ), (e_ctr fp₀, u)) ⟨t, htc⟩)
            (𝓝 0) (𝓝 (solMap ((fp₀, w, 0), (e_ctr fp₀, u)) ⟨t, htc⟩)) :=
          Metric.tendsto_nhds.2 fun ε hε =>
            ((Metric.tendsto_nhds.1 (hsol_cont fp₀ hfp₀_mem w hw u hu).tendsto ε hε).mono fun μ hμ =>
              (ContinuousMap.dist_apply_le_dist _).trans_lt hμ)
        have heq_f : ∀ μ, sol_μ μ t = solMap ((fp₀, w, μ), (e_ctr fp₀, u)) ⟨t, htc⟩ :=
          fun μ => dite_eq_left htc
        have hsol0_t : sol0 t = solMap ((fp₀, w, 0), (e_ctr fp₀, u)) ⟨t, htc⟩ := heq_f 0
        rw [hsol0_t]
        exact hev.congr fun μ => (heq_f μ).symm
      exact (hg_cont.continuousAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
        (hsol0_pos_full t ⟨ht.1.le, ht.2.trans hTu_lt.le⟩))).tendsto.comp hpt
  have hT_cont : Tendsto (fun μ => T_reg ((fp₀, w), μ, u)) (𝓝[≠] 0) (𝓝 T_u) := by
    have hTc : ContinuousAt (fun μ => T_reg ((fp₀, w), μ, u)) 0 :=
      (hT_cd.continuousOn.continuousAt (hopen.mem_nhds hmem0)).comp_of_eq
        (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)) rfl
    rw [← hT_eq]
    exact hTc.tendsto.mono_left nhdsWithin_le_nhds
  have h_tail_zero : Tendsto (fun μ => ∫ t in T_u..(T_reg ((fp₀, w), μ, u)), g (sol_μ μ t))
      (𝓝[≠] 0) (𝓝 0) := by
    have hbd_ev : ∀ᶠ μ in 𝓝[≠] (0 : ℝ),
        ‖∫ t in T_u..(T_reg ((fp₀, w), μ, u)), g (sol_μ μ t)‖ ≤ M * |T_reg ((fp₀, w), μ, u) - T_u| := by
      have hμ_r1 : ∀ᶠ μ in 𝓝[≠] (0 : ℝ), μ ∈ Metric.ball (0 : ℝ) r₁ :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr₁_pos)
      have hμ_rμ : ∀ᶠ μ in 𝓝[≠] (0 : ℝ), μ ∈ Metric.ball (0 : ℝ) r_μ :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr_μ)
      filter_upwards [hμ_r1, hμ_rμ] with μ hμ1 hμr
      obtain ⟨hTμ_pos, hTμ_lt, _, _, _, _, _, _⟩ := hode_all fp₀ hfp₀_mem w hw μ hμr u hu
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      have ht_Icc : t ∈ Set.Icc 0 (T₀ + 1) := by
        rcases le_total T_u (T_reg ((fp₀, w), μ, u)) with hle | hle
        · rw [Set.uIoc_of_le hle] at ht; exact ⟨hTu_pos.le.trans ht.1.le, ht.2.trans hTμ_lt.le⟩
        · rw [Set.uIoc_of_ge hle] at ht; exact ⟨hTμ_pos.le.trans ht.1.le, ht.2.trans hTu_lt.le⟩
      simpa [Real.norm_eq_abs] using (h_in_K μ hμ1 t ht_Icc).2
    have hlim_bd : Tendsto (fun μ => M * |T_reg ((fp₀, w), μ, u) - T_u|) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ => M * |x - T_u|) :=
        continuous_const.mul (continuous_id.sub continuous_const).abs
      have h := hc.continuousAt.tendsto.comp hT_cont
      simpa only [Function.comp_def, sub_self, abs_zero, mul_zero] using h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_bd
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbd_ev
  have hRHS_tend : Tendsto (fun μ => ∫ t in (0 : ℝ)..(T_reg ((fp₀, w), μ, u)), g (sol_μ μ t))
      (𝓝[≠] 0) (𝓝 (∫ t in (0 : ℝ)..T_u, g (γ_u t))) := by
    have h_split : (fun μ => (∫ t in (0 : ℝ)..T_u, g (sol_μ μ t)) +
        ∫ t in T_u..(T_reg ((fp₀, w), μ, u)), g (sol_μ μ t)) =ᶠ[𝓝[≠] 0]
        fun μ => ∫ t in (0 : ℝ)..(T_reg ((fp₀, w), μ, u)), g (sol_μ μ t) := by
      have hμ_r1 : ∀ᶠ μ in 𝓝[≠] (0 : ℝ), μ ∈ Metric.ball (0 : ℝ) r₁ :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr₁_pos)
      have hμ_rμ : ∀ᶠ μ in 𝓝[≠] (0 : ℝ), μ ∈ Metric.ball (0 : ℝ) r_μ :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr_μ)
      filter_upwards [hμ_r1, hμ_rμ] with μ hμ1 hμr
      obtain ⟨hTμ_pos, hTμ_lt, _, _, _, _, _, _⟩ := hode_all fp₀ hfp₀_mem w hw μ hμr u hu
      have hcont : ContinuousOn (fun t => g (sol_μ μ t)) (Set.Icc 0 (T₀ + 1)) :=
        hg_cont.comp (hsol_t_cont μ) fun t ht => hK_pos (h_in_K μ hμ1 t ht).1
      have hi1 : IntervalIntegrable (fun t => g (sol_μ μ t)) volume 0 T_u :=
        (hcont.mono (by rw [Set.uIcc_of_le hTu_pos.le]; exact Set.Icc_subset_Icc le_rfl hTu_lt.le)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun t => g (sol_μ μ t)) volume T_u (T_reg ((fp₀, w), μ, u)) := by
        refine (hcont.mono ?_).intervalIntegrable
        rcases le_total T_u (T_reg ((fp₀, w), μ, u)) with hle | hle
        · rw [Set.uIcc_of_le hle]; exact Set.Icc_subset_Icc hTu_pos.le hTμ_lt.le
        · rw [Set.uIcc_of_ge hle]; exact Set.Icc_subset_Icc hTμ_pos.le hTu_lt.le
      exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have h_eq_γ : ∫ t in (0 : ℝ)..T_u, g (sol0 t) = ∫ t in (0 : ℝ)..T_u, g (γ_u t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hTu_pos.le] at ht
      rw [hsol0_eq_γ t ht]
    have hadd := h_dct.add h_tail_zero
    rw [add_zero, h_eq_γ] at hadd
    exact hadd.congr' h_split
  have h_eq_ev : (fun μ => ((P_reg ((fp₀, w), μ, u) + u) / 2) * Q_reg ((fp₀, w), μ, u)) =ᶠ[𝓝[≠] 0]
      fun μ => ∫ t in (0 : ℝ)..(T_reg ((fp₀, w), μ, u)), g (sol_μ μ t) := by
    have hμ_rμ : ∀ᶠ μ in 𝓝[≠] (0 : ℝ), μ ∈ Metric.ball (0 : ℝ) r_μ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr_μ)
    filter_upwards [hμ_rμ, self_mem_nhdsWithin] with μ hμr hμ_ne
    obtain ⟨hTμ_pos, _, _, hodeμ, _, hsolμ_0, hsolμ_T, _⟩ := hode_all fp₀ hfp₀_mem w hw μ hμr u hu
    have h0' : sol_μ μ 0 = (e_ctr fp₀, u) := hsolμ_0
    have hT' : sol_μ μ (T_reg ((fp₀, w), μ, u)) = (e_ctr fp₀, P_reg ((fp₀, w), μ, u)) := hsolμ_T
    have hzeq_μ : (sol_μ μ (T_reg ((fp₀, w), μ, u))).1 = (sol_μ μ 0).1 := by rw [h0', hT']
    have hid := lienard_energy_identity hTμ_pos.le (fun t ht => (hodeμ t ht).2)
      (fun t ht => (hodeμ t ht).1) hzeq_μ
    have hid' : (sol_μ μ (T_reg ((fp₀, w), μ, u))).2 ^ 2 / 2 - (sol_μ μ 0).2 ^ 2 / 2 =
        μ * ∫ t in (0 : ℝ)..(T_reg ((fp₀, w), μ, u)), G_fam (fp₀ 0) w 1 (sol_μ μ t).1 * (sol_μ μ t).2 ^ 2 := hid
    rw [h0', hT', hfp0_2] at hid'
    have hpq := hPQ fp₀ hfp₀_mem w hw μ hμr u hu
    have hcalc : ((P_reg ((fp₀, w), μ, u) + u) / 2) * Q_reg ((fp₀, w), μ, u) * μ =
        (∫ t in (0 : ℝ)..(T_reg ((fp₀, w), μ, u)), g (sol_μ μ t)) * μ := by
      calc ((P_reg ((fp₀, w), μ, u) + u) / 2) * Q_reg ((fp₀, w), μ, u) * μ
          = ((P_reg ((fp₀, w), μ, u) + u) / 2) * (μ * Q_reg ((fp₀, w), μ, u)) := by ring
        _ = ((P_reg ((fp₀, w), μ, u) + u) / 2) * (P_reg ((fp₀, w), μ, u) - u) := by rw [hpq]
        _ = P_reg ((fp₀, w), μ, u) ^ 2 / 2 - u ^ 2 / 2 := by ring
        _ = μ * ∫ t in (0 : ℝ)..(T_reg ((fp₀, w), μ, u)), g (sol_μ μ t) := hid'
        _ = (∫ t in (0 : ℝ)..(T_reg ((fp₀, w), μ, u)), g (sol_μ μ t)) * μ := by ring
    exact mul_right_cancel₀ hμ_ne hcalc
  have huniq_lim := tendsto_nhds_unique (hLHS_tend.congr' h_eq_ev) hRHS_tend
  rw [hmel w] at huniq_lim
  exact mul_left_cancel₀ hu_p.ne' (by linarith only [huniq_lim])

lemma exists_Q_reg {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (w₀ : ℝ × ℝ × ℝ) {u₀ : ℝ} (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ ^ 2 < -wellHctr b₀ c₀ s c) :
    let fp₀ := baseFParam b₀ c₀ s c
    ∃ (U_fp : Set FParam) (U_w : Set (ℝ × ℝ × ℝ)) (r_μ r_u δ_e T₀ : ℝ)
      (e_ctr : FParam → ℝ)
      (P_reg T_reg Q_reg : (FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ → ℝ)
      (solMap : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) → C(Set.Icc (-1 : ℝ) (T₀ + 1), ℝ × ℝ)),
      IsOpen U_fp ∧ fp₀ ∈ U_fp ∧ IsOpen U_w ∧ w₀ ∈ U_w ∧ 0 < r_μ ∧ 0 < r_u ∧ 0 < δ_e ∧ 0 < T₀ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e_ctr U_fp ∧ e_ctr fp₀ = Real.sqrt (wellPlim b₀ c₀ s c) ∧
      (∀ fp ∈ U_fp, 0 < fp 0 ∧ 0 < e_ctr fp ∧ U_fam fp (e_ctr fp ^ fp 0) = 0 ∧
        deriv (F_fam fp) (e_ctr fp) < 0 ∧
        ∀ e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e, U_fam fp (e ^ fp 0) = 0 → e = e_ctr fp) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) P_reg ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball u₀ r_u)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) T_reg ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball u₀ r_u)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Q_reg ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball u₀ r_u)) ∧
      T_reg ((fp₀, w₀), 0, u₀) = T₀ ∧ P_reg ((fp₀, w₀), 0, u₀) = u₀ ∧
      (∀ u ∈ Metric.ball u₀ r_u, 0 < u ∧ u ^ 2 < -wellHctr b₀ c₀ s c) ∧
      (∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball (0 : ℝ) r_μ, ∀ u ∈ Metric.ball u₀ r_u,
        P_reg ((fp, w), μ, u) - u = μ * Q_reg ((fp, w), μ, u)) ∧
      (∀ w ∈ U_w, ∀ u ∈ Metric.ball u₀ r_u,
        Q_reg ((fp₀, w), 0, u) =
          u * Real.sqrt (wellPlim b₀ c₀ s c / wellCp b₀ c₀ s c) *
            K_norm (wellLam b₀ c₀ s c) 0 (u ^ 2 / wellCp b₀ c₀ s c) *
            mRatio b₀ c₀ s c w.1 w.2.1 w.2.2 (wellHctr b₀ c₀ s c + u ^ 2)) ∧
      (∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball (0 : ℝ) r_μ, ∀ u ∈ Metric.ball u₀ r_u,
        let q := ((fp, w), μ, u)
        let sol : ℝ → ℝ × ℝ := fun t =>
          if ht : t ∈ Set.Icc (-1 : ℝ) (T₀ + 1) then solMap ((fp, w, μ), (e_ctr fp, u)) ⟨t, ht⟩ else (0, 0)
        0 < T_reg q ∧ T_reg q < T₀ + 1 ∧ 0 < P_reg q ∧
        (∀ t ∈ Set.Icc 0 (T_reg q), HasDerivAt sol (lienardRHS ((fp, w, μ), sol t)) t ∧ 0 < (sol t).1) ∧
        (∀ t ∈ Set.Icc 0 (T₀ + 1), 0 < (sol t).1) ∧
        sol 0 = (e_ctr fp, u) ∧ sol (T_reg q) = (e_ctr fp, P_reg q) ∧
        (∀ t ∈ Set.Ioo 0 (T_reg q), (sol t).1 = e_ctr fp → (sol t).2 < 0)) := by
  intro fp₀
  obtain ⟨U_fp, U_w, r_μ, r_u, δ_e, T₀, e_ctr, P_reg, T_reg, solMap,
    hU_fp_open, hfp₀_mem, hU_w_open, hw₀_mem, hr_μ, hr_u, hδ_e, hT₀,
    he_cd, he₀_eq, he_prop, hP_cd, hT_cd, hT₀_eq, hP₀_eq, hu_pos, hode_all, hsol_cont⟩ :=
    regReturn_implicit hval hs havail w₀ hu₀_pos hu₀_lt
  have hP0_all : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ u ∈ Metric.ball u₀ r_u,
      P_reg ((fp, w), 0, u) = u := by
    intro fp hfp w hw u hu
    obtain ⟨hT_pos, _, hP_pos, hode, _, hsol0, hsolT, _⟩ :=
      hode_all fp hfp w hw 0 (Metric.mem_ball_self hr_μ) u hu
    let sol : ℝ → ℝ × ℝ := fun t =>
      if ht : t ∈ Set.Icc (-1 : ℝ) (T₀ + 1) then solMap ((fp, w, 0), (e_ctr fp, u)) ⟨t, ht⟩ else (0, 0)
    have hsol0' : sol 0 = (e_ctr fp, u) := hsol0
    have hsolT' : sol (T_reg ((fp, w), 0, u)) = (e_ctr fp, P_reg ((fp, w), 0, u)) := hsolT
    have hzeq : (sol (T_reg ((fp, w), 0, u))).1 = (sol 0).1 := by rw [hsol0', hsolT']
    have hid := lienard_energy_identity hT_pos.le (fun t ht => (hode t ht).2)
      (fun t ht => (hode t ht).1) hzeq
    have hid' : (sol (T_reg ((fp, w), 0, u))).2 ^ 2 / 2 - (sol 0).2 ^ 2 / 2 =
        0 * ∫ t in (0 : ℝ)..(T_reg ((fp, w), 0, u)), G_fam (fp 0) w 1 (sol t).1 * (sol t).2 ^ 2 := hid
    rw [hsol0', hsolT', zero_mul] at hid'
    have hsq : P_reg ((fp, w), 0, u) ^ 2 = u ^ 2 := by linarith [hid']
    have hu_p : 0 < u := (hu_pos u hu).1
    nlinarith [sq_nonneg (P_reg ((fp, w), 0, u) - u)]
  let E := (FParam × (ℝ × ℝ × ℝ)) × ℝ
  let U_E : Set E := (U_fp ×ˢ U_w) ×ˢ Metric.ball u₀ r_u
  have hUE_open : IsOpen U_E := (hU_fp_open.prod hU_w_open).prod Metric.isOpen_ball
  let Φ : E × ℝ → ℝ := fun p => P_reg (p.1.1, p.2, p.1.2) - p.1.2
  have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ (U_E ×ˢ Metric.ball 0 r_μ) := by
    refine (hP_cd.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd)).contDiffOn ?_).sub
      contDiffOn_fst.snd
    rintro ⟨⟨⟨fp, w⟩, u⟩, μ⟩ ⟨⟨⟨hfp, hw⟩, hu⟩, hμ⟩
    exact ⟨⟨hfp, hw⟩, hμ, hu⟩
  obtain ⟨Ψ, hΨ_cd, hΨ_eq, _⟩ := hadamard_div_param hUE_open hr_μ Φ hΦ_cd
    (fun ⟨⟨fp, w⟩, u⟩ ⟨⟨hfp, hw⟩, hu⟩ => by dsimp [Φ]; rw [hP0_all fp hfp w hw u hu, sub_self])
  let Q_reg : (FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ → ℝ := fun q => Ψ ((q.1, q.2.2), q.2.1)
  have hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Q_reg ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball u₀ r_u)) :=
    hΨ_cd.comp ((contDiff_fst.prodMk contDiff_snd.snd).prodMk contDiff_snd.fst).contDiffOn
      fun ⟨⟨fp, w⟩, μ, u⟩ ⟨⟨hfp, hw⟩, hμ, hu⟩ => ⟨⟨⟨hfp, hw⟩, hu⟩, hμ⟩
  have hPQ : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball (0 : ℝ) r_μ, ∀ u ∈ Metric.ball u₀ r_u,
      P_reg ((fp, w), μ, u) - u = μ * Q_reg ((fp, w), μ, u) := fun fp hfp w hw μ hμ u hu =>
    hΨ_eq ((fp, w), u) ⟨⟨hfp, hw⟩, hu⟩ μ hμ
  have hQ0 := regReturn_mu_zero_formula hval hs havail hT₀ hfp₀_mem he₀_eq hr_μ
    hP_cd hT_cd hQ_cd hU_fp_open hU_w_open hPQ hu_pos hode_all hsol_cont
  exact ⟨U_fp, U_w, r_μ, r_u, δ_e, T₀, e_ctr, P_reg, T_reg, Q_reg, solMap,
    hU_fp_open, hfp₀_mem, hU_w_open, hw₀_mem, hr_μ, hr_u, hδ_e, hT₀,
    he_cd, he₀_eq, he_prop, hP_cd, hT_cd, hQ_cd, hT₀_eq, hP₀_eq, hu_pos, hPQ, hQ0, hode_all⟩

lemma regReturn_singleOval_link {b₀ c₀ s c u₀ r_μ r_u δ_e T₀ : ℝ}
    {U_fp : Set FParam} {U_w : Set (ℝ × ℝ × ℝ)} {e_ctr : FParam → ℝ}
    {P_reg T_reg Q_reg : (FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ → ℝ}
    {solMap : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) → C(Set.Icc (-1 : ℝ) (T₀ + 1), ℝ × ℝ)}
    (he_prop : ∀ fp ∈ U_fp, 0 < fp 0 ∧ 0 < e_ctr fp ∧ U_fam fp (e_ctr fp ^ fp 0) = 0 ∧
      deriv (F_fam fp) (e_ctr fp) < 0 ∧
      ∀ e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e, U_fam fp (e ^ fp 0) = 0 → e = e_ctr fp)
    (hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) P_reg ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball u₀ r_u)))
    (hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_reg ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball u₀ r_u)))
    (hPQ : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball (0 : ℝ) r_μ, ∀ u ∈ Metric.ball u₀ r_u,
      P_reg ((fp, w), μ, u) - u = μ * Q_reg ((fp, w), μ, u))
    (hu_pos : ∀ u ∈ Metric.ball u₀ r_u, 0 < u ∧ u ^ 2 < -wellHctr b₀ c₀ s c)
    (hode_all : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball (0 : ℝ) r_μ, ∀ u ∈ Metric.ball u₀ r_u,
      let q := ((fp, w), μ, u)
      let sol : ℝ → ℝ × ℝ := fun t =>
        if ht : t ∈ Set.Icc (-1 : ℝ) (T₀ + 1) then solMap ((fp, w, μ), (e_ctr fp, u)) ⟨t, ht⟩ else (0, 0)
      0 < T_reg q ∧ T_reg q < T₀ + 1 ∧ 0 < P_reg q ∧
      (∀ t ∈ Set.Icc 0 (T_reg q), HasDerivAt sol (lienardRHS ((fp, w, μ), sol t)) t ∧ 0 < (sol t).1) ∧
      (∀ t ∈ Set.Icc 0 (T₀ + 1), 0 < (sol t).1) ∧
      sol 0 = (e_ctr fp, u) ∧ sol (T_reg q) = (e_ctr fp, P_reg q) ∧
      (∀ t ∈ Set.Ioo 0 (T_reg q), (sol t).1 = e_ctr fp → (sol t).2 < 0))
    (lp : LienardParams) (wr : WellRootData lp) {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ)
    {w : ℝ × ℝ × ℝ} {μ : ℝ}
    (hfp_mem : lpToFParam lp ∈ U_fp) (hw_mem : w ∈ U_w) (hμ_mem : μ ∈ Metric.ball (0 : ℝ) r_μ)
    (hA : lp.A = μ * w.1) (hB : lp.B = μ * w.2.1) (hC : lp.C = μ * w.2.2)
    (he_ball : so.e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e)
    (hu_mem : so.v_pos so.e ∈ Metric.ball u₀ r_u) :
    so.e = e_ctr (lpToFParam lp) ∧
    T_reg ((lpToFParam lp, w), μ, so.v_pos so.e) = so.T_L ∧
    P_reg ((lpToFParam lp, w), μ, so.v_pos so.e) = so.v_pos so.e ∧
    (μ ≠ 0 → Q_reg ((lpToFParam lp, w), μ, so.v_pos so.e) = 0) ∧
    (∀ {δ' : ℝ}, 0 < δ' →
      (∀ u ∈ Set.Ioo (so.v_pos so.e - δ') (so.v_pos so.e + δ'), u ∈ Metric.ball u₀ r_u) →
      ∃ δ'' ∈ Set.Ioc 0 δ',
        IsFirstReturnMap (normalField lp.toNormalParams) Γ
          (lp.fromLienard (so.e, so.v_pos so.e)) (0, 1 / (so.e * lp.δ)) (lp.δ * so.T_L)
          (fun s_u => P_reg ((lpToFParam lp, w), μ, so.v_pos so.e + s_u) - so.v_pos so.e)
          (fun s_u => lp.δ * T_reg ((lpToFParam lp, w), μ, so.v_pos so.e + s_u)) δ'') := by
  let fp := lpToFParam lp
  let u := so.v_pos so.e
  have he_eq_ctr : so.e = e_ctr fp := by
    have hpν_pos : 0 < wr.p_ν := wr.hL_nonneg.trans_lt wr.hp_gt
    have hpν : so.e ^ lp.k = wr.p_ν := by
      rw [so.he_eq, ← Real.rpow_mul hpν_pos.le, one_div_mul_cancel lp.hk_pos.ne', Real.rpow_one]
    have hU0 : U_fam fp (so.e ^ fp 0) = 0 := by
      rw [show fp 0 = lp.k from rfl, hpν, (lpToFParam_eq lp w μ hA hB hC wr.p_ν).1]
      exact wr.hUp
    exact (he_prop fp hfp_mem).2.2.2.2 so.e he_ball hU0
  have hcont_w1 : ContinuousOn (fun τ => (so.w τ).1) (Set.Icc 0 so.t_max) := fun τ _ =>
    (so.hw_ode τ).continuousAt.continuousWithinAt.fst
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Ioo so.ht_max_Ioo.1.le hcont_w1
    ⟨by rw [so.hw0]; exact so.hm_lt_e, by rw [so.hwtmax]; exact so.he_lt_n⟩
  have hw_r0 : so.w r₀ = (so.e, u) := by
    have hgt := so.hw_graph_top r₀ (Set.Ioo_subset_Icc_self hr₀_mem)
    dsimp only at hr₀_eq; rw [hr₀_eq] at hgt; exact hgt
  let w_shift : ℝ → ℝ × ℝ := fun r => so.w (r + r₀)
  have hw_shift_ode : ∀ r, HasDerivAt w_shift ((w_shift r).2, lp.F (w_shift r).1 + lp.G (w_shift r).1 * (w_shift r).2) r := fun r => by
    have hl : HasDerivAt (fun τ => τ + r₀) 1 r := by simpa using (hasDerivAt_id r).add_const r₀
    have hc := (so.hw_ode (r + r₀)).scomp r hl
    simpa [w_shift, Function.comp_def, one_smul] using hc
  have hw_shift_0 : w_shift 0 = (so.e, u) := by simp [w_shift, hw_r0]
  have hw_shift_T : w_shift so.T_L = (so.e, u) := by
    dsimp [w_shift]; rw [add_comm so.T_L r₀, so.hw_per]; exact hw_r0
  have hw_shift_cross : ∀ r ∈ Set.Ioo 0 so.T_L, (w_shift r).1 = so.e → (w_shift r).2 < 0 := by
    intro r hr hze
    rcases le_or_gt (r + r₀) so.t_max with h1 | h1
    · exfalso
      have hinj := so.hz_mono.injOn ⟨by linarith [hr.1, hr₀_mem.1], h1⟩
        (Set.Ioo_subset_Icc_self hr₀_mem) (hze.trans hr₀_eq.symm)
      linarith [hr.1]
    · rcases lt_or_ge (r + r₀) so.T_L with h2 | h2
      · exact so.hv_neg_bot (r + r₀) ⟨h1, h2⟩
      · exfalso
        have hsub_mem : r + r₀ - so.T_L ∈ Set.Icc 0 so.t_max :=
          ⟨by linarith, by linarith [hr.2, hr₀_mem.2]⟩
        have hper : so.w (r + r₀ - so.T_L) = w_shift r := by
          dsimp [w_shift]; rw [← so.hw_per (r + r₀ - so.T_L), sub_add_cancel]
        have hinj := so.hz_mono.injOn hsub_mem (Set.Ioo_subset_Icc_self hr₀_mem)
          (by rw [hper]; exact hze.trans hr₀_eq.symm)
        linarith [hr.2]
  obtain ⟨hT_pos, _, hP_pos, hsol_ode, _, hsol_0, hsol_T, hsol_cross⟩ :=
    hode_all fp hfp_mem w hw_mem μ hμ_mem u hu_mem
  let sol : ℝ → ℝ × ℝ := fun t =>
    if ht : t ∈ Set.Icc (-1 : ℝ) (T₀ + 1) then solMap ((fp, w, μ), (e_ctr fp, u)) ⟨t, ht⟩ else (0, 0)
  have hsol_ode_lp : ∀ r ∈ Set.Icc 0 (T_reg ((fp, w), μ, u)),
      HasDerivAt sol ((sol r).2, lp.F (sol r).1 + lp.G (sol r).1 * (sol r).2) r := fun r hr => by
    have hd := (hsol_ode r hr).1
    have hrhs : lienardRHS ((fp, w, μ), sol r) = ((sol r).2, lp.F (sol r).1 + lp.G (sol r).1 * (sol r).2) := by
      have heq := lpToFParam_eq lp w μ hA hB hC (sol r).1
      dsimp [lienardRHS]; rw [heq.2.1, heq.2.2]
    rwa [hrhs] at hd
  have hsol_0' : sol 0 = (e_ctr fp, u) := hsol_0
  have hsol_T' : sol (T_reg ((fp, w), μ, u)) = (e_ctr fp, P_reg ((fp, w), μ, u)) := hsol_T
  let T_min := min (T_reg ((fp, w), μ, u)) so.T_L
  have hT_L_pos : 0 < so.T_L := so.ht_max_Ioo.1.trans so.ht_max_Ioo.2
  have huniq : ∀ r ∈ Set.Icc 0 T_min, sol r = w_shift r :=
    lienard_ode_unique lp (le_min hT_pos.le hT_L_pos.le)
      (fun r hr => (hsol_ode r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).2)
      (fun r _ => so.hw_pos _)
      (fun r hr => hsol_ode_lp r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩)
      (fun r _ => hw_shift_ode r)
      (by rw [hsol_0', hw_shift_0, he_eq_ctr])
  have hT_eq : T_reg ((fp, w), μ, u) = so.T_L := by
    rcases lt_trichotomy (T_reg ((fp, w), μ, u)) so.T_L with hlt | heq | hgt
    · have hsame := huniq (T_reg ((fp, w), μ, u)) ⟨hT_pos.le, (min_eq_left hlt.le).symm.le⟩
      rw [hsol_T'] at hsame
      have hneg := hw_shift_cross (T_reg ((fp, w), μ, u)) ⟨hT_pos, hlt⟩
        (by rw [← hsame, ← he_eq_ctr])
      linarith [hP_pos, congrArg Prod.snd hsame]
    · exact heq
    · have hsame := huniq so.T_L ⟨hT_L_pos.le, (min_eq_right hgt.le).symm.le⟩
      rw [hw_shift_T] at hsame
      have hsol_TL_eq : (fun t => if ht : t ∈ Set.Icc (-1 : ℝ) (T₀ + 1) then
          solMap ((fp, w, μ), (e_ctr fp, u)) ⟨t, ht⟩ else (0, 0)) so.T_L = (so.e, u) := hsame
      have hneg := hsol_cross so.T_L ⟨hT_L_pos, hgt⟩
        (by rw [hsol_TL_eq, he_eq_ctr])
      linarith [(hu_pos u hu_mem).1, congrArg Prod.snd hsame]
  have hP_eq : P_reg ((fp, w), μ, u) = u := by
    have hsame := huniq T_min ⟨le_min hT_pos.le hT_L_pos.le, le_rfl⟩
    have h1 : T_min = T_reg ((fp, w), μ, u) := min_eq_left hT_eq.le
    have h2 : T_min = so.T_L := min_eq_right hT_eq.ge
    have hs1 : sol (T_reg ((fp, w), μ, u)) = w_shift so.T_L := by
      calc sol (T_reg ((fp, w), μ, u)) = sol T_min := by rw [h1]
        _ = w_shift T_min := hsame
        _ = w_shift so.T_L := by rw [h2]
    rw [hsol_T', hw_shift_T] at hs1
    exact congrArg Prod.snd hs1
  have hQ_eq : μ ≠ 0 → Q_reg ((fp, w), μ, u) = 0 := fun hμ_ne => by
    have hpq := hPQ fp hfp_mem w hw_mem μ hμ_mem u hu_mem
    rw [hP_eq, sub_self] at hpq
    exact (mul_eq_zero.1 hpq.symm).resolve_left hμ_ne
  refine ⟨he_eq_ctr, hT_eq, hP_eq, hQ_eq, fun {δ'} hδ' hsub => ?_⟩
  have hP_sub : ContDiffOn ℝ (⊤ : ℕ∞) (fun u' => P_reg ((fp, w), μ, u')) (Set.Ioo (u - δ') (u + δ')) :=
    hP_cd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      fun u' hu' => ⟨⟨hfp_mem, hw_mem⟩, hμ_mem, hsub u' hu'⟩
  have hT_sub : ContDiffOn ℝ (⊤ : ℕ∞) (fun u' => T_reg ((fp, w), μ, u')) (Set.Ioo (u - δ') (u + δ')) :=
    hT_cd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      fun u' hu' => ⟨⟨hfp_mem, hw_mem⟩, hμ_mem, hsub u' hu'⟩
  refine lienard_section_isFirstReturnMap lp wr so (z₀ := so.e) (u₀ := u)
    ⟨so.hm_lt_e, so.he_lt_n⟩ (Or.inl rfl) hδ' hP_sub hT_sub hP_eq hT_eq fun u' hu' => ?_
  obtain ⟨hTu'_pos, _, _, hodeu', _, hsolu'_0, hsolu'_T, _⟩ :=
    hode_all fp hfp_mem w hw_mem μ hμ_mem u' (hsub u' hu')
  refine ⟨fun t =>
    if ht : t ∈ Set.Icc (-1 : ℝ) (T₀ + 1) then solMap ((fp, w, μ), (e_ctr fp, u')) ⟨t, ht⟩ else (0, 0),
    fun r hr => ?_, ?_, ?_, hTu'_pos⟩
  · have h1 := (hodeu' r hr).1
    have h2 := (hodeu' r hr).2
    have heq := lpToFParam_eq lp w μ hA hB hC
      ((fun t => if ht : t ∈ Set.Icc (-1 : ℝ) (T₀ + 1) then
        solMap ((fp, w, μ), (e_ctr fp, u')) ⟨t, ht⟩ else (0, 0)) r).1
    dsimp [lienardRHS] at h1
    rw [heq.2.1, heq.2.2] at h1
    exact ⟨h1, h2⟩
  · simpa [he_eq_ctr] using hsolu'_0
  · simpa [he_eq_ctr] using hsolu'_T

end RegularReturn

/-! ## Section 3: Elliptic-Polar Center Return Map `Q_ctr` and Multiplicity/Stability -/

section CenterReturn

private lemma F_fam_center_expansion {b₀ c₀ s c : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    let fp₀ := baseFParam b₀ c₀ s c
    ∃ (U_fp : Set FParam) (δ_e r_y : ℝ) (e_ctr ω : FParam → ℝ) (H₁ H₂ : FParam × ℝ → ℝ),
      IsOpen U_fp ∧ fp₀ ∈ U_fp ∧ 0 < δ_e ∧ 0 < r_y ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e_ctr U_fp ∧ ContDiffOn ℝ (⊤ : ℕ∞) ω U_fp ∧
      ContDiffOn ℝ (⊤ : ℕ∞) H₁ (U_fp ×ˢ Metric.ball 0 r_y) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) H₂ (U_fp ×ˢ Metric.ball 0 r_y) ∧
      e_ctr fp₀ = Real.sqrt (wellPlim b₀ c₀ s c) ∧
      (∀ fp ∈ U_fp, 0 < fp 0 ∧ 0 < e_ctr fp ∧ 0 < ω fp ∧
        e_ctr fp ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e ∧
        U_fam fp (e_ctr fp ^ fp 0) = 0 ∧
        deriv (F_fam fp) (e_ctr fp) = -(ω fp) ^ 2 ∧
        (∀ e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e,
          U_fam fp (e ^ fp 0) = 0 → e = e_ctr fp)) ∧
      (∀ fp ∈ U_fp, ∀ y ∈ Metric.ball (0 : ℝ) r_y,
        0 < e_ctr fp + y ∧
        F_fam fp (e_ctr fp + y) = -(ω fp) ^ 2 * y + y ^ 2 * H₂ (fp, y)) := by
  intro fp₀
  obtain ⟨U_fp₀, δ_e, e_ctr, hU₀_open, hfp₀_mem, hδ_e, he_cd, he₀_eq, he_prop, he_uniq⟩ :=
    exists_e_ctr hval hs havail
  let S_F : Set (FParam × ℝ) := {p : FParam × ℝ | 0 < p.2}
  have hSF_open : IsOpen S_F := isOpen_lt continuous_const continuous_snd
  let DF : FParam × ℝ → ℝ := fun p =>
    fderivWithin ℝ (fun q : FParam × ℝ => F_fam q.1 q.2) S_F p (0, 1)
  have hDF_cd : ContDiffOn ℝ (⊤ : ℕ∞) DF S_F :=
    (F_fam_contDiffOn.fderivWithin hSF_open.uniqueDiffOn (by simp)).clm_apply contDiffOn_const
  let dF_ctr : FParam → ℝ := fun fp => DF (fp, e_ctr fp)
  have hdF_cd : ContDiffOn ℝ (⊤ : ℕ∞) dF_ctr U_fp₀ :=
    hDF_cd.comp (contDiffOn_id.prodMk he_cd) fun fp hfp => (he_prop fp hfp).2.1
  have hdF_eq : ∀ fp ∈ U_fp₀, dF_ctr fp = deriv (F_fam fp) (e_ctr fp) := by
    intro fp hfp
    have hmem : (fp, e_ctr fp) ∈ S_F := (he_prop fp hfp).2.1
    have hfd_at : HasFDerivAt (fun q : FParam × ℝ => F_fam q.1 q.2)
        (fderivWithin ℝ (fun q : FParam × ℝ => F_fam q.1 q.2) S_F (fp, e_ctr fp)) (fp, e_ctr fp) :=
      ((F_fam_contDiffOn.contDiffAt (hSF_open.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt.congr_fderiv
        (fderivWithin_of_isOpen hSF_open hmem).symm
    have hline : HasDerivAt (fun y : ℝ => (fp, y)) ((0 : FParam), (1 : ℝ)) (e_ctr fp) :=
      (hasDerivAt_const (e_ctr fp) fp).prodMk (hasDerivAt_id (e_ctr fp))
    exact (hfd_at.comp_hasDerivAt (e_ctr fp) hline).deriv.symm
  let ω : FParam → ℝ := fun fp => Real.sqrt (-dF_ctr fp)
  have hdF_neg : ∀ fp ∈ U_fp₀, 0 < -dF_ctr fp := fun fp hfp => by
    rw [hdF_eq fp hfp]; linarith [(he_prop fp hfp).2.2.2.2]
  have hω_cd : ContDiffOn ℝ (⊤ : ℕ∞) ω U_fp₀ :=
    hdF_cd.neg.sqrt fun fp hfp => (hdF_neg fp hfp).ne'
  have he_cont : ContinuousAt e_ctr fp₀ := (he_cd.continuousOn.continuousAt (hU₀_open.mem_nhds hfp₀_mem))
  have he_pos₀ : 0 < e_ctr fp₀ := (he_prop fp₀ hfp₀_mem).2.1
  have hU_e : {fp : FParam | e_ctr fp₀ / 2 < e_ctr fp} ∈ 𝓝 fp₀ :=
    he_cont.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self he_pos₀))
  have hmem_nhds : U_fp₀ ∩ {fp : FParam | e_ctr fp₀ / 2 < e_ctr fp} ∈ 𝓝 fp₀ :=
    Filter.inter_mem (hU₀_open.mem_nhds hfp₀_mem) hU_e
  obtain ⟨ρ₀, hρ₀_pos, hball_sub⟩ := Metric.mem_nhds_iff.1 hmem_nhds
  let U_fp := Metric.ball fp₀ ρ₀
  have hU_fp_sub : U_fp ⊆ U_fp₀ := fun fp hfp => (hball_sub hfp).1
  let r_y := e_ctr fp₀ / 4
  have hr_y : 0 < r_y := by positivity
  have hz_pos : ∀ fp ∈ U_fp, ∀ y ∈ Metric.ball (0 : ℝ) r_y, 0 < e_ctr fp + y := by
    intro fp hfp y hy
    have he_gt : e_ctr fp₀ / 2 < e_ctr fp := (hball_sub hfp).2
    have hy_abs : |y| < e_ctr fp₀ / 4 := by simpa [Real.dist_eq, r_y] using hy
    linarith [abs_lt.1 hy_abs]
  let Φ₁ : FParam × ℝ → ℝ := fun p => F_fam p.1 (e_ctr p.1 + p.2)
  have hΦ₁_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ₁ (U_fp ×ˢ Metric.ball 0 r_y) := by
    have he_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × ℝ => e_ctr p.1) (U_fp ×ˢ Metric.ball 0 r_y) :=
      (he_cd.mono hU_fp_sub).comp contDiffOn_fst fun p hp => hp.1
    have hmap : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × ℝ => (p.1, e_ctr p.1 + p.2))
        (U_fp ×ˢ Metric.ball 0 r_y) :=
      contDiffOn_fst.prodMk (he_comp.add contDiffOn_snd)
    exact F_fam_contDiffOn.comp (f := fun p : FParam × ℝ => (p.1, e_ctr p.1 + p.2))
      (t := {p : FParam × ℝ | 0 < p.2}) hmap fun p hp => hz_pos p.1 hp.1 p.2 hp.2
  have hΦ₁_zero : ∀ fp ∈ U_fp, Φ₁ (fp, 0) = 0 := fun fp hfp => by
    dsimp [Φ₁]
    rw [add_zero, F_fam, (he_prop fp (hU_fp_sub hfp)).2.2.2.1, mul_zero]
  obtain ⟨H₁, hH₁_cd, hH₁_eq, hH₁_0⟩ := hadamard_div_param Metric.isOpen_ball hr_y Φ₁ hΦ₁_cd hΦ₁_zero
  have hH₁_0_eq : ∀ fp ∈ U_fp, H₁ (fp, 0) = -(ω fp) ^ 2 := fun fp hfp => by
    have hsq : ω fp ^ 2 = -dF_ctr fp := Real.sq_sqrt (hdF_neg fp (hU_fp_sub hfp)).le
    have h_line : HasDerivAt (fun u : ℝ => e_ctr fp + u) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (e_ctr fp)
    have h_F_diff : DifferentiableAt ℝ (F_fam fp) (e_ctr fp) := by
      have hmem : (fp, e_ctr fp) ∈ S_F := (he_prop fp (hU_fp_sub hfp)).2.1
      have hd := (F_fam_contDiffOn.contDiffAt (hSF_open.mem_nhds hmem)).differentiableAt (by simp)
      have hline : DifferentiableAt ℝ (fun y : ℝ => (fp, y)) (e_ctr fp) :=
        (differentiableAt_const fp).prodMk differentiableAt_id
      exact hd.comp (e_ctr fp) hline
    have hcomp : HasDerivAt (fun u : ℝ => Φ₁ (fp, u)) (deriv (F_fam fp) (e_ctr fp)) 0 := by
      have h : HasDerivAt (F_fam fp ∘ fun u : ℝ => e_ctr fp + u) (deriv (F_fam fp) (e_ctr fp) * 1) 0 :=
        h_F_diff.hasDerivAt.comp_of_eq (0 : ℝ) h_line (add_zero (e_ctr fp)).symm
      rw [mul_one] at h
      exact h
    rw [hH₁_0 fp hfp, hcomp.deriv, ← hdF_eq fp (hU_fp_sub hfp), hsq, neg_neg]
  let Φ₂ : FParam × ℝ → ℝ := fun p => H₁ p + ω p.1 ^ 2
  have hΦ₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ₂ (U_fp ×ˢ Metric.ball 0 r_y) := by
    have hω_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : FParam × ℝ => ω p.1) (U_fp ×ˢ Metric.ball 0 r_y) :=
      (hω_cd.mono hU_fp_sub).comp contDiffOn_fst fun p hp => hp.1
    exact hH₁_cd.add (hω_comp.pow 2)
  have hΦ₂_zero : ∀ fp ∈ U_fp, Φ₂ (fp, 0) = 0 := fun fp hfp => by
    dsimp [Φ₂]; rw [hH₁_0_eq fp hfp]; ring
  obtain ⟨H₂, hH₂_cd, hH₂_eq, _⟩ := hadamard_div_param Metric.isOpen_ball hr_y Φ₂ hΦ₂_cd hΦ₂_zero
  refine ⟨U_fp, δ_e, r_y, e_ctr, ω, H₁, H₂, Metric.isOpen_ball, Metric.mem_ball_self hρ₀_pos,
    hδ_e, hr_y, he_cd.mono hU_fp_sub, hω_cd.mono hU_fp_sub, hH₁_cd, hH₂_cd, he₀_eq, ?_, ?_⟩
  · intro fp hfp
    have hp := he_prop fp (hU_fp_sub hfp)
    have hω_pos : 0 < ω fp := Real.sqrt_pos.2 (hdF_neg fp (hU_fp_sub hfp))
    have hω_sq : deriv (F_fam fp) (e_ctr fp) = -(ω fp) ^ 2 := by
      have hsq : ω fp ^ 2 = -dF_ctr fp := Real.sq_sqrt (hdF_neg fp (hU_fp_sub hfp)).le
      rw [← hdF_eq fp (hU_fp_sub hfp)]; linarith
    exact ⟨hp.1, hp.2.1, hω_pos, hp.2.2.1, hp.2.2.2.1, hω_sq, fun e he hU => he_uniq fp (hU_fp_sub hfp) e he hU⟩
  · intro fp hfp y hy
    refine ⟨hz_pos fp hfp y hy, ?_⟩
    have h1 : F_fam fp (e_ctr fp + y) = y * H₁ (fp, y) := hH₁_eq fp hfp y hy
    have h2 : H₁ (fp, y) + ω fp ^ 2 = y * H₂ (fp, y) := hH₂_eq fp hfp y hy
    have h3 : H₁ (fp, y) = -(ω fp) ^ 2 + y * H₂ (fp, y) := by linarith
    rw [h1, h3]; ring

private lemma g_abs_continuousOn {U_fp : Set FParam} {U_w : Set (ℝ × ℝ × ℝ)} {r_y : ℝ}
    {e_ctr : FParam → ℝ} (he_cd : ContDiffOn ℝ (⊤ : ℕ∞) e_ctr U_fp)
    (hz_pos : ∀ fp ∈ U_fp, ∀ y ∈ Metric.ball (0 : ℝ) r_y, 0 < e_ctr fp + y) :
    ContinuousOn (fun q : FParam × (ℝ × ℝ × ℝ) × ℝ => |G_fam (q.1 0) q.2.1 1 (e_ctr q.1 + q.2.2)|)
      (U_fp ×ˢ U_w ×ˢ Metric.ball 0 r_y) := by
  let K : Set (FParam × (ℝ × ℝ × ℝ) × ℝ) := U_fp ×ˢ U_w ×ˢ Metric.ball 0 r_y
  have he_K : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : FParam × (ℝ × ℝ × ℝ) × ℝ => e_ctr q.1) K :=
    he_cd.comp (f := fun q : FParam × (ℝ × ℝ × ℝ) × ℝ => q.1) contDiffOn_fst fun q hq => hq.1
  have hz_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : FParam × (ℝ × ℝ × ℝ) × ℝ => e_ctr q.1 + q.2.2) K :=
    he_K.add contDiffOn_snd.snd
  have hc_k : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : FParam × (ℝ × ℝ × ℝ) × ℝ => q.1 0) K :=
    ((contDiff_apply ℝ (fun _ : Fin 6 => ℝ) 0 : ContDiff ℝ (⊤ : ℕ∞) (fun fp : FParam => fp 0)).comp
      contDiff_fst).contDiffOn
  have hc_w1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : FParam × (ℝ × ℝ × ℝ) × ℝ => q.2.1.1) K := contDiffOn_snd.fst.fst
  have hc_w2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : FParam × (ℝ × ℝ × ℝ) × ℝ => q.2.1.2.1) K := contDiffOn_snd.fst.snd.fst
  have hc_w3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : FParam × (ℝ × ℝ × ℝ) × ℝ => q.2.1.2.2) K := contDiffOn_snd.fst.snd.snd
  have hrp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : FParam × (ℝ × ℝ × ℝ) × ℝ => (e_ctr q.1 + q.2.2) ^ (q.1 0)) K :=
    hz_cd.rpow hc_k fun q hq => (hz_pos q.1 hq.1 q.2.2 hq.2.2).ne'
  have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : FParam × (ℝ × ℝ × ℝ) × ℝ => G_fam (q.1 0) q.2.1 1 (e_ctr q.1 + q.2.2)) K := by
    have heq_fun : (fun q : FParam × (ℝ × ℝ × ℝ) × ℝ => G_fam (q.1 0) q.2.1 1 (e_ctr q.1 + q.2.2)) =
        fun q => 1 * (q.2.1.1 + q.2.1.2.1 * (e_ctr q.1 + q.2.2) ^ (q.1 0) +
          q.2.1.2.2 / (e_ctr q.1 + q.2.2) ^ (q.1 0)) := rfl
    rw [heq_fun]
    exact contDiffOn_const.mul ((hc_w1.add (hc_w2.mul hrp)).add
      (hc_w3.div hrp fun q hq => (Real.rpow_pos_of_pos (hz_pos q.1 hq.1 q.2.2 hq.2.2) _).ne'))
  exact hg_cd.continuousOn.abs

private lemma polar_den_fac_contDiffOn {U_fp : Set FParam} {U_w : Set (ℝ × ℝ × ℝ)} {r_μ r_r r_y : ℝ}
    {e_ctr ω : FParam → ℝ} {H₂ : FParam × ℝ → ℝ}
    (he_cd : ContDiffOn ℝ (⊤ : ℕ∞) e_ctr U_fp) (hω_cd : ContDiffOn ℝ (⊤ : ℕ∞) ω U_fp)
    (hH₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) H₂ (U_fp ×ˢ Metric.ball 0 r_y))
    (hω_ne : ∀ fp ∈ U_fp, ω fp ≠ 0)
    (hx_in : ∀ fp ∈ U_fp, ∀ θ : ℝ, ∀ r ∈ Metric.ball (0 : ℝ) r_r,
      (r / ω fp) * Real.sin θ ∈ Metric.ball (0 : ℝ) r_y)
    (hz_pos : ∀ fp ∈ U_fp, ∀ θ : ℝ, ∀ r ∈ Metric.ball (0 : ℝ) r_r,
      0 < e_ctr fp + (r / ω fp) * Real.sin θ) :
    let D := (U_fp ×ˢ U_w ×ˢ Metric.ball 0 r_μ) ×ˢ (Set.univ ×ˢ Metric.ball 0 r_r)
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
        ω q.1.1 - (q.2.2 / ω q.1.1 ^ 2) * Real.sin q.2.1 ^ 3 * H₂ (q.1.1, (q.2.2 / ω q.1.1) * Real.sin q.2.1) -
          G_fam (q.1.1 0) q.1.2.1 q.1.2.2 (e_ctr q.1.1 + (q.2.2 / ω q.1.1) * Real.sin q.2.1) *
            Real.sin q.2.1 * Real.cos q.2.1) D ∧
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
        (q.2.2 / ω q.1.1 ^ 2) * Real.sin q.2.1 ^ 2 * Real.cos q.2.1 *
            H₂ (q.1.1, (q.2.2 / ω q.1.1) * Real.sin q.2.1) +
          G_fam (q.1.1 0) q.1.2.1 q.1.2.2 (e_ctr q.1.1 + (q.2.2 / ω q.1.1) * Real.sin q.2.1) *
            Real.cos q.2.1 ^ 2) D := by
  intro D
  have hc_fp : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.1.1) D :=
    contDiffOn_fst.fst
  have hc_ω : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => ω q.1.1) D :=
    hω_cd.comp (f := fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.1.1) hc_fp fun _ hq => hq.1.1
  have hc_e : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => e_ctr q.1.1) D :=
    he_cd.comp (f := fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.1.1) hc_fp fun _ hq => hq.1.1
  have hc_θ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.2.1) D :=
    contDiffOn_snd.fst
  have hc_r : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.2.2) D :=
    contDiffOn_snd.snd
  have hc_sin : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => Real.sin q.2.1) D :=
    Real.contDiff_sin.contDiffOn.comp (f := fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.2.1)
      (t := Set.univ) hc_θ fun _ _ => Set.mem_univ _
  have hc_cos : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => Real.cos q.2.1) D :=
    Real.contDiff_cos.contDiffOn.comp (f := fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.2.1)
      (t := Set.univ) hc_θ fun _ _ => Set.mem_univ _
  have hω_ne' : ∀ q ∈ D, ω q.1.1 ≠ 0 := fun q hq => hω_ne q.1.1 hq.1.1
  have hc_x : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => (q.2.2 / ω q.1.1) * Real.sin q.2.1) D :=
    (hc_r.div hc_ω hω_ne').mul hc_sin
  have hc_z : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => e_ctr q.1.1 + (q.2.2 / ω q.1.1) * Real.sin q.2.1) D :=
    hc_e.add hc_x
  have hc_H₂ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => H₂ (q.1.1, (q.2.2 / ω q.1.1) * Real.sin q.2.1)) D :=
    hH₂_cd.comp (f := fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => (q.1.1, (q.2.2 / ω q.1.1) * Real.sin q.2.1))
      (hc_fp.prodMk hc_x) fun q hq => ⟨hq.1.1, hx_in q.1.1 hq.1.1 q.2.1 q.2.2 hq.2.2⟩
  have hc_k : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.1.1 0) D :=
    ((contDiff_apply ℝ (fun _ : Fin 6 => ℝ) 0 : ContDiff ℝ (⊤ : ℕ∞) (fun fp : FParam => fp 0)).comp
      contDiff_fst.fst).contDiffOn
  have hc_μ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.1.2.2) D :=
    contDiffOn_fst.snd.snd
  have hc_w1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.1.2.1.1) D :=
    contDiffOn_fst.snd.fst.fst
  have hc_w2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.1.2.1.2.1) D :=
    contDiffOn_fst.snd.fst.snd.fst
  have hc_w3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.1.2.1.2.2) D :=
    contDiffOn_fst.snd.fst.snd.snd
  have hrp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
        (e_ctr q.1.1 + (q.2.2 / ω q.1.1) * Real.sin q.2.1) ^ (q.1.1 0)) D :=
    hc_z.rpow hc_k fun q hq => (hz_pos q.1.1 hq.1.1 q.2.1 q.2.2 hq.2.2).ne'
  have hc_G : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
        G_fam (q.1.1 0) q.1.2.1 q.1.2.2 (e_ctr q.1.1 + (q.2.2 / ω q.1.1) * Real.sin q.2.1)) D := by
    have heq_G : (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
          G_fam (q.1.1 0) q.1.2.1 q.1.2.2 (e_ctr q.1.1 + (q.2.2 / ω q.1.1) * Real.sin q.2.1)) =
        fun q => q.1.2.2 * (q.1.2.1.1 + q.1.2.1.2.1 * (e_ctr q.1.1 + (q.2.2 / ω q.1.1) * Real.sin q.2.1) ^ (q.1.1 0) +
          q.1.2.1.2.2 / (e_ctr q.1.1 + (q.2.2 / ω q.1.1) * Real.sin q.2.1) ^ (q.1.1 0)) := rfl
    rw [heq_G]
    exact hc_μ.mul ((hc_w1.add (hc_w2.mul hrp)).add
      (hc_w3.div hrp fun q hq => (Real.rpow_pos_of_pos (hz_pos q.1.1 hq.1.1 q.2.1 q.2.2 hq.2.2) _).ne'))
  have hc_r_ω2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => q.2.2 / ω q.1.1 ^ 2) D :=
    hc_r.div (hc_ω.pow 2) fun q hq => pow_ne_zero 2 (hω_ne' q hq)
  exact ⟨(hc_ω.sub ((hc_r_ω2.mul (hc_sin.pow 3)).mul hc_H₂)).sub ((hc_G.mul hc_sin).mul hc_cos),
    (((hc_r_ω2.mul (hc_sin.pow 2)).mul hc_cos).mul hc_H₂).add (hc_G.mul (hc_cos.pow 2))⟩

private lemma polar_den_bound_aux {ω₀ M_H M_G r_r r_μ ω_fp H₂_val G₁_val μ θ r : ℝ}
    (hω₀_pos : 0 < ω₀) (hω_lb : ω₀ / 2 < ω_fp)
    (hM_H_nn : 0 ≤ M_H) (hM_G_nn : 0 ≤ M_G)
    (hH_le : |H₂_val| ≤ M_H) (hG_le : |G₁_val| ≤ M_G)
    (hr_r_le2 : r_r ≤ ((ω₀ / 2) ^ 2 * (ω₀ / 8)) / (M_H + 1))
    (hr_μ_eq : r_μ * (M_G + 1) = ω₀ / 8)
    (hμ : μ ∈ Metric.ball (0 : ℝ) r_μ) (hr : r ∈ Metric.ball (0 : ℝ) r_r) :
    ω₀ / 4 < ω_fp - (r / ω_fp ^ 2) * Real.sin θ ^ 3 * H₂_val -
      (μ * G₁_val) * Real.sin θ * Real.cos θ := by
  have hr_abs : |r| < r_r := by simpa [Real.dist_eq] using hr
  have hμ_abs : |μ| < r_μ := by simpa [Real.dist_eq] using hμ
  have hω_sq : (ω₀ / 2) ^ 2 < ω_fp ^ 2 := by nlinarith [hω₀_pos]
  have hs3 : |Real.sin θ ^ 3| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
  have hω_pos : 0 < ω_fp := by linarith
  have h1_bound : |(r / ω_fp ^ 2) * Real.sin θ ^ 3 * H₂_val| < ω₀ / 8 := by
    have hsub1 : |(r / ω_fp ^ 2) * Real.sin θ ^ 3 * H₂_val| ≤ (|r| / (ω₀ / 2) ^ 2) * M_H := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (pow_pos hω_pos 2)]
      have h_base : |r| / ω_fp ^ 2 ≤ |r| / (ω₀ / 2) ^ 2 :=
        div_le_div_of_nonneg_left (abs_nonneg r) (by positivity) hω_sq.le
      calc (|r| / ω_fp ^ 2) * |Real.sin θ ^ 3| * |H₂_val|
          ≤ (|r| / ω_fp ^ 2) * 1 * M_H := by gcongr
        _ = (|r| / ω_fp ^ 2) * M_H := by ring
        _ ≤ (|r| / (ω₀ / 2) ^ 2) * M_H := by gcongr
    have hr_lt : |r| < ((ω₀ / 2) ^ 2 * (ω₀ / 8)) / (M_H + 1) := hr_abs.trans_le hr_r_le2
    calc |(r / ω_fp ^ 2) * Real.sin θ ^ 3 * H₂_val|
        ≤ (|r| / (ω₀ / 2) ^ 2) * M_H := hsub1
      _ ≤ (|r| / (ω₀ / 2) ^ 2) * (M_H + 1) := by gcongr; linarith
      _ < (((ω₀ / 2) ^ 2 * (ω₀ / 8)) / (M_H + 1) / (ω₀ / 2) ^ 2) * (M_H + 1) := by gcongr
      _ = ω₀ / 8 := by field_simp [hω₀_pos.ne']
  have h2_bound : |(μ * G₁_val) * Real.sin θ * Real.cos θ| < ω₀ / 8 := by
    rw [abs_mul, abs_mul, abs_mul]
    have h1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have h2 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    calc |μ| * |G₁_val| * |Real.sin θ| * |Real.cos θ|
        ≤ |μ| * M_G * 1 * 1 := by gcongr
      _ = |μ| * M_G := by ring
      _ ≤ |μ| * (M_G + 1) := by gcongr; linarith
      _ < r_μ * (M_G + 1) := by gcongr
      _ = ω₀ / 8 := hr_μ_eq
  linarith [abs_lt.1 h1_bound, abs_lt.1 h2_bound]

private lemma polarRHS_smooth_domain {b₀ c₀ s c : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c) (w₀ : ℝ × ℝ × ℝ) :
    let fp₀ := baseFParam b₀ c₀ s c
    ∃ (U_fp : Set FParam) (U_w : Set (ℝ × ℝ × ℝ)) (r_μ r_r δ_e : ℝ) (e_ctr ω : FParam → ℝ)
      (H₂ : FParam × ℝ → ℝ),
      IsOpen U_fp ∧ fp₀ ∈ U_fp ∧ IsOpen U_w ∧ w₀ ∈ U_w ∧ 0 < r_μ ∧ 0 < r_r ∧ 0 < δ_e ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e_ctr U_fp ∧ ContDiffOn ℝ (⊤ : ℕ∞) ω U_fp ∧
      e_ctr fp₀ = Real.sqrt (wellPlim b₀ c₀ s c) ∧
      (∀ fp ∈ U_fp, 0 < fp 0 ∧ 0 < e_ctr fp ∧ ω fp₀ / 2 < ω fp ∧
        e_ctr fp ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e ∧
        U_fam fp (e_ctr fp ^ fp 0) = 0 ∧ deriv (F_fam fp) (e_ctr fp) = -(ω fp) ^ 2 ∧
        (∀ e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e,
          U_fam fp (e ^ fp 0) = 0 → e = e_ctr fp)) ∧
      (∀ fp ∈ U_fp, ∀ θ : ℝ, ∀ r ∈ Metric.ball (0 : ℝ) r_r,
        0 < e_ctr fp + (r / ω fp) * Real.sin θ ∧
        F_fam fp (e_ctr fp + (r / ω fp) * Real.sin θ) =
          -(ω fp) ^ 2 * ((r / ω fp) * Real.sin θ) +
            ((r / ω fp) * Real.sin θ) ^ 2 * H₂ (fp, (r / ω fp) * Real.sin θ)) ∧
      (∀ (fp : FParam) (w : ℝ × ℝ × ℝ) (μ θ r : ℝ),
        fp ∈ U_fp → w ∈ U_w → μ ∈ Metric.ball (0 : ℝ) r_μ → r ∈ Metric.ball (0 : ℝ) r_r →
        ω fp₀ / 4 < ω fp - (r / ω fp ^ 2) * Real.sin θ ^ 3 * H₂ (fp, (r / ω fp) * Real.sin θ) -
          G_fam (fp 0) w μ (e_ctr fp + (r / ω fp) * Real.sin θ) * Real.sin θ * Real.cos θ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
          ω q.1.1 - (q.2.2 / ω q.1.1 ^ 2) * Real.sin q.2.1 ^ 3 * H₂ (q.1.1, (q.2.2 / ω q.1.1) * Real.sin q.2.1) -
            G_fam (q.1.1 0) q.1.2.1 q.1.2.2 (e_ctr q.1.1 + (q.2.2 / ω q.1.1) * Real.sin q.2.1) *
              Real.sin q.2.1 * Real.cos q.2.1)
        ((U_fp ×ˢ U_w ×ˢ Metric.ball 0 r_μ) ×ˢ (Set.univ ×ˢ Metric.ball 0 r_r)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
          (q.2.2 / ω q.1.1 ^ 2) * Real.sin q.2.1 ^ 2 * Real.cos q.2.1 *
              H₂ (q.1.1, (q.2.2 / ω q.1.1) * Real.sin q.2.1) +
            G_fam (q.1.1 0) q.1.2.1 q.1.2.2 (e_ctr q.1.1 + (q.2.2 / ω q.1.1) * Real.sin q.2.1) *
              Real.cos q.2.1 ^ 2)
        ((U_fp ×ˢ U_w ×ˢ Metric.ball 0 r_μ) ×ˢ (Set.univ ×ˢ Metric.ball 0 r_r)) := by
  intro fp₀
  obtain ⟨U_fp₁, δ_e, r_y, e_ctr, ω, _H₁, H₂, hU₁_open, hfp₀_mem₁, hδ_e, hr_y,
    he_cd, hω_cd, _hH₁_cd, hH₂_cd, he₀_eq, he_prop, hF_exp⟩ :=
    F_fam_center_expansion hval hs havail
  have hω_pos₀ : 0 < ω fp₀ := (he_prop fp₀ hfp₀_mem₁).2.2.1
  have hω_cont : ContinuousAt ω fp₀ := hω_cd.continuousOn.continuousAt (hU₁_open.mem_nhds hfp₀_mem₁)
  have hnhds_fp : U_fp₁ ∩ {fp : FParam | ω fp₀ / 2 < ω fp} ∈ 𝓝 fp₀ :=
    Filter.inter_mem (hU₁_open.mem_nhds hfp₀_mem₁)
      (hω_cont.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hω_pos₀)))
  obtain ⟨ρ₁, hρ₁_pos, hball_sub⟩ := Metric.mem_nhds_iff.1 hnhds_fp
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_lt⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₁ :=
    ⟨ρ₁ / 2, by positivity, half_lt_self hρ₁_pos⟩
  have hK_fp_sub : Metric.closedBall fp₀ ρ₂ ⊆ U_fp₁ := fun fp hfp =>
    (hball_sub (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hfp).trans_lt hρ₂_lt))).1
  have hK_H : IsCompact (Metric.closedBall fp₀ ρ₂ ×ˢ Metric.closedBall (0 : ℝ) (r_y / 2)) :=
    (isCompact_closedBall fp₀ ρ₂).prod (isCompact_closedBall 0 (r_y / 2))
  have hK_H_ne : (Metric.closedBall fp₀ ρ₂ ×ˢ Metric.closedBall (0 : ℝ) (r_y / 2)).Nonempty :=
    ⟨(fp₀, 0), Metric.mem_closedBall_self hρ₂_pos.le, Metric.mem_closedBall_self (by positivity)⟩
  have hKH_sub : Metric.closedBall fp₀ ρ₂ ×ˢ Metric.closedBall (0 : ℝ) (r_y / 2) ⊆ U_fp₁ ×ˢ Metric.ball 0 r_y :=
    fun p hp => ⟨hK_fp_sub hp.1, Metric.mem_ball.2 ((Metric.mem_closedBall.1 hp.2).trans_lt (half_lt_self hr_y))⟩
  have hH₂_cont : ContinuousOn (fun p => |H₂ p|)
      (Metric.closedBall fp₀ ρ₂ ×ˢ Metric.closedBall (0 : ℝ) (r_y / 2)) :=
    (hH₂_cd.continuousOn.mono hKH_sub).abs
  obtain ⟨p_H, _, hp_H_max⟩ := hK_H.exists_isMaxOn hK_H_ne hH₂_cont
  obtain ⟨M_H, hM_H_nn, hM_H⟩ : ∃ M : ℝ, 0 ≤ M ∧
      ∀ fp ∈ Metric.closedBall fp₀ ρ₂, ∀ y ∈ Metric.closedBall (0 : ℝ) (r_y / 2), |H₂ (fp, y)| ≤ M :=
    ⟨|H₂ p_H|, abs_nonneg _, fun fp hfp y hy => isMaxOn_iff.1 hp_H_max (fp, y) ⟨hfp, hy⟩⟩
  obtain ⟨r_r₁, hr_r₁, hr_r₁_le1, hr_r₁_le2⟩ :
      ∃ r : ℝ, 0 < r ∧ r ≤ (r_y / 2) * (ω fp₀ / 2) ∧
        r ≤ ((ω fp₀ / 2) ^ 2 * (ω fp₀ / 8)) / (M_H + 1) :=
    ⟨min ((r_y / 2) * (ω fp₀ / 2)) (((ω fp₀ / 2) ^ 2 * (ω fp₀ / 8)) / (M_H + 1)),
      by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨U_fp, hU_fp_open, hfp₀_mem_U, hU_fp_sub, hU_fp_cb, hω_gt⟩ :
      ∃ U : Set FParam, IsOpen U ∧ fp₀ ∈ U ∧ U ⊆ U_fp₁ ∧ U ⊆ Metric.closedBall fp₀ ρ₂ ∧
        ∀ fp ∈ U, ω fp₀ / 2 < ω fp :=
    ⟨Metric.ball fp₀ ρ₂, Metric.isOpen_ball, Metric.mem_ball_self hρ₂_pos,
      fun fp hfp => hK_fp_sub (Metric.ball_subset_closedBall hfp),
      fun _ hfp => Metric.ball_subset_closedBall hfp,
      fun fp hfp => (hball_sub (Metric.mem_ball.2 ((Metric.mem_ball.1 hfp).trans hρ₂_lt))).2⟩
  obtain ⟨U_w, hU_w_open, hw₀_mem_U, hU_w_cb⟩ :
      ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ w₀ ∈ U ∧ U ⊆ Metric.closedBall w₀ 1 :=
    ⟨Metric.ball w₀ 1, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one,
      fun _ hw => Metric.ball_subset_closedBall hw⟩
  have hx_in : ∀ fp ∈ U_fp, ∀ θ : ℝ, ∀ r ∈ Metric.ball (0 : ℝ) r_r₁,
      |(r / ω fp) * Real.sin θ| < r_y / 2 := by
    intro fp hfp θ r hr
    have hr_abs : |r| < r_r₁ := by simpa [Real.dist_eq] using hr
    have hω_lb : ω fp₀ / 2 < ω fp := hω_gt fp hfp
    calc |(r / ω fp) * Real.sin θ| = (|r| / ω fp) * |Real.sin θ| := by
          rw [abs_mul, abs_div, abs_of_pos (show 0 < ω fp by linarith [hω_pos₀, hω_lb])]
      _ ≤ |r| / ω fp := mul_le_of_le_one_right
          (div_nonneg (abs_nonneg r) (by linarith [hω_pos₀, hω_lb])) (Real.abs_sin_le_one θ)
      _ ≤ |r| / (ω fp₀ / 2) := div_le_div_of_nonneg_left (abs_nonneg r) (by positivity) hω_lb.le
      _ < r_r₁ / (ω fp₀ / 2) := div_lt_div_of_pos_right hr_abs (by positivity)
      _ ≤ ((r_y / 2) * (ω fp₀ / 2)) / (ω fp₀ / 2) :=
          div_le_div_of_nonneg_right hr_r₁_le1 (by positivity)
      _ = r_y / 2 := mul_div_cancel_right₀ _ (by positivity)
  have hz_pos_all : ∀ fp ∈ U_fp, ∀ θ : ℝ, ∀ r ∈ Metric.ball (0 : ℝ) r_r₁,
      0 < e_ctr fp + (r / ω fp) * Real.sin θ := fun fp hfp θ r hr =>
    (hF_exp fp (hU_fp_sub hfp) ((r / ω fp) * Real.sin θ)
      (Metric.mem_ball.2 (by rw [Real.dist_eq, sub_zero]; exact (hx_in fp hfp θ r hr).trans (half_lt_self hr_y)))).1
  have hK_G : IsCompact (Metric.closedBall fp₀ ρ₂ ×ˢ Metric.closedBall w₀ 1 ×ˢ Metric.closedBall (0 : ℝ) (r_y / 2)) :=
    (isCompact_closedBall fp₀ ρ₂).prod ((isCompact_closedBall w₀ 1).prod (isCompact_closedBall 0 (r_y / 2)))
  have hK_G_ne : (Metric.closedBall fp₀ ρ₂ ×ˢ Metric.closedBall w₀ 1 ×ˢ Metric.closedBall (0 : ℝ) (r_y / 2)).Nonempty :=
    ⟨(fp₀, w₀, 0), Metric.mem_closedBall_self hρ₂_pos.le,
      Metric.mem_closedBall_self zero_le_one, Metric.mem_closedBall_self (by positivity)⟩
  have hg_cont : ContinuousOn (fun q : FParam × (ℝ × ℝ × ℝ) × ℝ => |G_fam (q.1 0) q.2.1 1 (e_ctr q.1 + q.2.2)|)
      (Metric.closedBall fp₀ ρ₂ ×ˢ Metric.closedBall w₀ 1 ×ˢ Metric.closedBall (0 : ℝ) (r_y / 2)) :=
    (g_abs_continuousOn (U_w := Set.univ) he_cd (fun fp hfp y hy => (hF_exp fp hfp y hy).1)).mono fun q hq =>
      ⟨hK_fp_sub hq.1, Set.mem_univ _,
        Metric.mem_ball.2 ((Metric.mem_closedBall.1 hq.2.2).trans_lt (half_lt_self hr_y))⟩
  obtain ⟨q_G, _, hq_G_max⟩ := hK_G.exists_isMaxOn hK_G_ne hg_cont
  obtain ⟨M_G, hM_G_nn, hM_G⟩ : ∃ M : ℝ, 0 ≤ M ∧
      ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ y ∈ Metric.ball (0 : ℝ) (r_y / 2),
        |G_fam (fp 0) w 1 (e_ctr fp + y)| ≤ M :=
    ⟨|G_fam (q_G.1 0) q_G.2.1 1 (e_ctr q_G.1 + q_G.2.2)|, abs_nonneg _,
      fun fp hfp w hw y hy => isMaxOn_iff.1 hq_G_max (fp, w, y)
        ⟨hU_fp_cb hfp, hU_w_cb hw, Metric.ball_subset_closedBall hy⟩⟩
  obtain ⟨r_μ, hr_μ, hr_μ_eq⟩ : ∃ r : ℝ, 0 < r ∧ r * (M_G + 1) = ω fp₀ / 8 :=
    ⟨(ω fp₀ / 8) / (M_G + 1), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have hx_in_ry : ∀ fp ∈ U_fp, ∀ θ : ℝ, ∀ r ∈ Metric.ball (0 : ℝ) r_r₁,
      (r / ω fp) * Real.sin θ ∈ Metric.ball (0 : ℝ) r_y := fun fp hfp θ r hr =>
    Metric.mem_ball.2 (by rw [Real.dist_eq, sub_zero]; exact (hx_in fp hfp θ r hr).trans (half_lt_self hr_y))
  have hH₂_sub_D : U_fp ×ˢ Metric.ball (0 : ℝ) r_y ⊆ U_fp₁ ×ˢ Metric.ball 0 r_y :=
    fun p hp => ⟨hU_fp_sub hp.1, hp.2⟩
  obtain ⟨hc_den, hc_fac⟩ := polar_den_fac_contDiffOn (U_fp := U_fp) (U_w := U_w) (r_μ := r_μ)
    (r_r := r_r₁) (r_y := r_y) (he_cd.mono hU_fp_sub) (hω_cd.mono hU_fp_sub) (hH₂_cd.mono hH₂_sub_D)
    (fun fp hfp => by linarith [hω_gt fp hfp]) hx_in_ry hz_pos_all
  refine ⟨U_fp, U_w, r_μ, r_r₁, δ_e, e_ctr, ω, H₂, hU_fp_open, hfp₀_mem_U,
    hU_w_open, hw₀_mem_U, hr_μ, hr_r₁, hδ_e,
    he_cd.mono hU_fp_sub, hω_cd.mono hU_fp_sub, he₀_eq, ?_, ?_, ?_, hc_den, hc_fac⟩
  · intro fp hfp
    have hp := he_prop fp (hU_fp_sub hfp)
    exact ⟨hp.1, hp.2.1, hω_gt fp hfp, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
  · intro fp hfp θ r hr
    exact hF_exp fp (hU_fp_sub hfp) ((r / ω fp) * Real.sin θ)
      (Metric.mem_ball.2 (by rw [Real.dist_eq, sub_zero]; exact (hx_in fp hfp θ r hr).trans (half_lt_self hr_y)))
  · intro fp w μ θ r hfp hw hμ hr
    have hH_le := hM_H fp (hU_fp_cb hfp) _
      (Metric.mem_closedBall.2 (by rw [Real.dist_eq, sub_zero]; exact (hx_in fp hfp θ r hr).le))
    have hG_le := hM_G fp hfp w hw _
      (Metric.mem_ball.2 (by rw [Real.dist_eq, sub_zero]; exact hx_in fp hfp θ r hr))
    have hG_eq : G_fam (fp 0) w μ (e_ctr fp + (r / ω fp) * Real.sin θ) =
        μ * G_fam (fp 0) w 1 (e_ctr fp + (r / ω fp) * Real.sin θ) := by simp [G_fam]
    rw [hG_eq]
    exact polar_den_bound_aux hω_pos₀ (hω_gt fp hfp) hM_H_nn hM_G_nn hH_le hG_le hr_r₁_le2 hr_μ_eq hμ hr

private lemma polar_ode_reparam {b_time : ℝ} (ha_neg : (-1 : ℝ) < 0) (hb_gt : 2 * Real.pi + 1 / 2 ≤ b_time)
    {fp : FParam} {w : ℝ × ℝ × ℝ} {μ u ω₀ : ℝ}
    {e_ctr ω : FParam → ℝ} {H₂ : FParam × ℝ → ℝ}
    {D_ode : Set ((FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ))}
    {Θ_den R_fac : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) → ℝ}
    {polarRHS : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) → ℝ × ℝ}
    {solMap : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) → C(Set.Icc (-1 : ℝ) b_time, ℝ × ℝ)}
    {P_val T_val : ℝ}
    (hω₀_pos : 0 < ω₀) (hω_pos : 0 < ω fp)
    (hΘ_eq : ∀ q, Θ_den q = ω q.1.1 - (q.2.2 / ω q.1.1 ^ 2) * Real.sin q.2.1 ^ 3 *
      H₂ (q.1.1, (q.2.2 / ω q.1.1) * Real.sin q.2.1) -
      G_fam (q.1.1 0) q.1.2.1 q.1.2.2 (e_ctr q.1.1 + (q.2.2 / ω q.1.1) * Real.sin q.2.1) *
        Real.sin q.2.1 * Real.cos q.2.1)
    (hR_eq : ∀ q, R_fac q = (q.2.2 / ω q.1.1 ^ 2) * Real.sin q.2.1 ^ 2 * Real.cos q.2.1 *
      H₂ (q.1.1, (q.2.2 / ω q.1.1) * Real.sin q.2.1) +
      G_fam (q.1.1 0) q.1.2.1 q.1.2.2 (e_ctr q.1.1 + (q.2.2 / ω q.1.1) * Real.sin q.2.1) *
        Real.cos q.2.1 ^ 2)
    (hRHS_eq : ∀ q, polarRHS q = (1, q.2.2 * R_fac q / Θ_den q))
    (hden_cont : ContinuousOn Θ_den D_ode) (hfac_cont : ContinuousOn R_fac D_ode)
    (hden_lb : ∀ q ∈ D_ode, ω₀ / 4 < Θ_den q)
    (hF_exp : ∀ θ r : ℝ, ((fp, w, μ), (θ, r)) ∈ D_ode →
      0 < e_ctr fp + (r / ω fp) * Real.sin θ ∧
      F_fam fp (e_ctr fp + (r / ω fp) * Real.sin θ) =
        -(ω fp) ^ 2 * ((r / ω fp) * Real.sin θ) +
          ((r / ω fp) * Real.sin θ) ^ 2 * H₂ (fp, (r / ω fp) * Real.sin θ))
    (hsol_in : ∀ θ : Set.Icc (-1 : ℝ) b_time, ((fp, w, μ), solMap ((fp, w, μ), (0, u)) θ) ∈ D_ode)
    (hsol_0_ic : solMap ((fp, w, μ), (0, u)) ⟨0, ha_neg.le, by linarith [Real.pi_pos, hb_gt]⟩ = (0, u))
    (hsol_ode : ∀ (hab : (-1 : ℝ) ≤ b_time) t,
      HasDerivWithinAt (fun s => solMap ((fp, w, μ), (0, u)) (clampIcc (-1) b_time hab s))
        (polarRHS ((fp, w, μ), solMap ((fp, w, μ), (0, u)) t)) (Set.Icc (-1) b_time) ↑t)
    (hP_def : P_val = (solMap ((fp, w, μ), (0, u)) ⟨2 * Real.pi, by linarith [Real.pi_pos], by linarith [hb_gt]⟩).2)
    (hT_def : T_val = ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Θ_den ((fp, w, μ), solMap ((fp, w, μ), (0, u))
        (clampIcc (-1) b_time (ha_neg.le.trans (by linarith [Real.pi_pos, hb_gt])) θ)))⁻¹) :
    let sol_θ : ℝ → ℝ × ℝ := fun θ =>
      if hθ : θ ∈ Set.Icc (-1 : ℝ) b_time then solMap ((fp, w, μ), (0, u)) ⟨θ, hθ⟩ else (0, 0)
    (∀ θ ∈ Set.Icc (-1 : ℝ) b_time, (sol_θ θ).1 = θ) ∧
    (∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      (sol_θ θ).2 = u * Real.exp (∫ φ in (0 : ℝ)..θ, R_fac ((fp, w, μ), sol_θ φ) / Θ_den ((fp, w, μ), sol_θ φ))) ∧
    (∃ (w_sol : ℝ → ℝ × ℝ) (τ τ' : ℝ → ℝ),
      0 < T_val ∧
      (∀ t ∈ Set.Icc 0 T_val, HasDerivAt w_sol (lienardRHS ((fp, w, μ), w_sol t)) t ∧ 0 < (w_sol t).1) ∧
      w_sol 0 = (e_ctr fp, u) ∧
      w_sol T_val = (e_ctr fp, P_val) ∧
      (u ≠ 0 → ∀ t ∈ Set.Ioo 0 T_val, (w_sol t).1 = e_ctr fp → u * (w_sol t).2 < 0) ∧
      StrictMono τ ∧ τ 0 = 0 ∧ τ (2 * Real.pi) = T_val ∧ Continuous τ' ∧ (∀ θ : ℝ, HasDerivAt τ (τ' θ) θ) ∧
      (∀ θ ∈ Set.Icc 0 (2 * Real.pi), τ' θ = (Θ_den ((fp, w, μ), sol_θ θ))⁻¹) ∧
      (∀ θ ∈ Set.Icc 0 (2 * Real.pi),
        w_sol (τ θ) = (e_ctr fp + ((sol_θ θ).2 / ω fp) * Real.sin θ, (sol_θ θ).2 * Real.cos θ))) := by
  intro sol_θ
  have hb_pos : 0 < b_time := by linarith [Real.pi_pos, hb_gt]
  have hab : (-1 : ℝ) ≤ b_time := ha_neg.le.trans hb_pos.le
  have h2pi_mem : (2 * Real.pi) ∈ Set.Icc (-1 : ℝ) b_time := ⟨by linarith [Real.pi_pos], by linarith [hb_gt]⟩
  have hΘ_ne : ∀ q ∈ D_ode, Θ_den q ≠ 0 := fun q hq => by linarith [hden_lb q hq]
  have hsol_0 : sol_θ 0 = (0, u) := by
    dsimp [sol_θ]; rw [dif_pos ⟨ha_neg.le, hb_pos.le⟩]; exact hsol_0_ic
  have hsol_in' : ∀ θ ∈ Set.Icc (-1 : ℝ) b_time, ((fp, w, μ), sol_θ θ) ∈ D_ode := fun θ hθ => by
    dsimp [sol_θ]; rw [dif_pos hθ]; exact hsol_in ⟨θ, hθ⟩
  have hsol_ode_Icc : ∀ θ ∈ Set.Icc (-1 : ℝ) b_time,
      HasDerivWithinAt sol_θ (polarRHS ((fp, w, μ), sol_θ θ)) (Set.Icc (-1) b_time) θ := by
    intro θ hθ
    have hd := hsol_ode hab ⟨θ, hθ⟩
    have heq_on : ∀ t ∈ Set.Icc (-1 : ℝ) b_time,
        sol_θ t = solMap ((fp, w, μ), (0, u)) (clampIcc (-1) b_time hab t) := fun t ht => by
      have hcl : clampIcc (-1) b_time hab t = ⟨t, ht⟩ := Set.projIcc_of_mem _ ht
      dsimp [sol_θ]; rw [hcl, dif_pos ht]
    have hd' := hd.congr heq_on (heq_on θ hθ)
    have hsol_at : sol_θ θ = solMap ((fp, w, μ), (0, u)) ⟨θ, hθ⟩ := dif_pos hθ
    rw [← hsol_at] at hd'
    exact hd'
  have hsol_ode_Ioo : ∀ θ ∈ Set.Ioo (-1 : ℝ) b_time,
      HasDerivAt sol_θ (polarRHS ((fp, w, μ), sol_θ θ)) θ := fun θ hθ =>
    (hsol_ode_Icc θ (Set.Ioo_subset_Icc_self hθ)).hasDerivAt (Icc_mem_nhds hθ.1 hθ.2)
  have hθ_fst : ∀ θ ∈ Set.Icc (-1 : ℝ) b_time, (sol_θ θ).1 = θ := by
    intro θ hθ
    have hdiff_on : ∀ t ∈ Set.Icc (-1 : ℝ) b_time,
        HasDerivWithinAt (fun s => (sol_θ s).1 - s) 0 (Set.Icc (-1 : ℝ) b_time) t := fun t ht => by
      have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hsol_ode_Icc t ht)).sub (hasDerivWithinAt_id t _)
      exact h1.congr_deriv (by simp [hRHS_eq])
    have hdiff_on' : DifferentiableOn ℝ (fun s => (sol_θ s).1 - s) (Set.Icc (-1 : ℝ) b_time) :=
      fun t ht => (hdiff_on t ht).differentiableWithinAt
    have hfd_zero : ∀ t ∈ Set.Icc (-1 : ℝ) b_time,
        fderivWithin ℝ (fun s => (sol_θ s).1 - s) (Set.Icc (-1 : ℝ) b_time) t = 0 := fun t ht =>
      ((hdiff_on t ht).hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Icc (by linarith [hb_pos]) t ht)).trans (ContinuousLinearMap.toSpanSingleton_zero ℝ)
    have hconst := (convex_Icc (-1 : ℝ) b_time).is_const_of_fderivWithin_eq_zero
      hdiff_on' hfd_zero hθ ⟨ha_neg.le, hb_pos.le⟩
    have h0_sub : (sol_θ 0).1 - 0 = 0 := by rw [hsol_0]; norm_num
    linarith [hconst, h0_sub]
  have hsol_cont_Icc : ContinuousOn sol_θ (Set.Icc (-1 : ℝ) b_time) := fun t ht =>
    (hsol_ode_Icc t ht).continuousWithinAt
  have hr_exp : ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      (sol_θ θ).2 = u * Real.exp (∫ φ in (0 : ℝ)..θ, R_fac ((fp, w, μ), sol_θ φ) / Θ_den ((fp, w, μ), sol_θ φ)) := by
    let a_fn : ℝ → ℝ := fun φ => R_fac ((fp, w, μ), sol_θ φ) / Θ_den ((fp, w, μ), sol_θ φ)
    have ha_cont : ContinuousOn a_fn (Set.Icc 0 (2 * Real.pi)) := by
      have hsub : Set.Icc (0 : ℝ) (2 * Real.pi) ⊆ Set.Icc (-1) b_time := fun φ hφ =>
        ⟨by linarith [hφ.1], by linarith [hφ.2, hb_gt]⟩
      have hpair : ContinuousOn (fun φ => ((fp, w, μ), sol_θ φ)) (Set.Icc 0 (2 * Real.pi)) :=
        continuousOn_const.prodMk (hsol_cont_Icc.mono hsub)
      exact (hfac_cont.comp hpair fun φ hφ => hsol_in' φ (hsub hφ)).div
        (hden_cont.comp hpair fun φ hφ => hsol_in' φ (hsub hφ)) fun φ hφ => hΘ_ne _ (hsol_in' φ (hsub hφ))
    have hr_cont : ContinuousOn (fun θ => (sol_θ θ).2) (Set.Icc 0 (2 * Real.pi)) :=
      (hsol_cont_Icc.mono fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2, hb_gt]⟩).snd
    have hr_ode : ∀ θ ∈ Set.Ico 0 (2 * Real.pi),
        HasDerivWithinAt (fun θ' => (sol_θ θ').2) (a_fn θ * (sol_θ θ).2 + 0) (Set.Ici θ) θ := fun θ hθ => by
      have hsub_oo : θ ∈ Set.Ioo (-1 : ℝ) b_time := ⟨by linarith [hθ.1], by linarith [hθ.2, hb_gt]⟩
      have hd_at := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ (hsol_ode_Ioo θ hsub_oo)
      refine hd_at.hasDerivWithinAt.congr_deriv ?_
      simp only [Function.comp_def, ContinuousLinearMap.coe_snd', hRHS_eq]
      dsimp [a_fn]; ring
    intro θ hθ
    have h_if := ode_integrating_factor (by positivity : (0 : ℝ) ≤ 2 * Real.pi) ha_cont
      continuous_zero.continuousOn hr_cont hr_ode θ hθ
    simpa [hsol_0, mul_comm u] using h_if
  have h_ab_sub : (-1 / 2 : ℝ) ≤ 2 * Real.pi + 1 / 2 := by linarith [Real.pi_pos]
  have h_Icc_sub : ∀ φ ∈ Set.Icc (-1 / 2 : ℝ) (2 * Real.pi + 1 / 2), φ ∈ Set.Icc (-1 : ℝ) b_time :=
    fun φ hφ => ⟨by linarith [hφ.1], by linarith [hφ.2, hb_gt]⟩
  let cl_sub : ℝ → Set.Icc (-1 : ℝ) b_time := fun φ =>
    ⟨(clampIcc (-1 / 2) (2 * Real.pi + 1 / 2) h_ab_sub φ).1,
      h_Icc_sub _ (clampIcc (-1 / 2) (2 * Real.pi + 1 / 2) h_ab_sub φ).2⟩
  let τ'_ext : ℝ → ℝ := fun φ => (Θ_den ((fp, w, μ), solMap ((fp, w, μ), (0, u)) (cl_sub φ)))⁻¹
  have hcl_cont : Continuous fun φ => ((fp, w, μ), solMap ((fp, w, μ), (0, u)) (cl_sub φ)) := by
    refine continuous_const.prodMk ((ContinuousMap.continuous _).comp (Continuous.subtype_mk ?_ _))
    exact continuous_const.max (continuous_const.min continuous_id)
  have hΘ_ext_cont : Continuous fun φ => Θ_den ((fp, w, μ), solMap ((fp, w, μ), (0, u)) (cl_sub φ)) :=
    hden_cont.comp_continuous hcl_cont fun φ => hsol_in (cl_sub φ)
  have hΘ_ext_pos : ∀ φ : ℝ, 0 < Θ_den ((fp, w, μ), solMap ((fp, w, μ), (0, u)) (cl_sub φ)) := fun φ => by
    linarith [hden_lb _ (hsol_in (cl_sub φ))]
  have hτ'_cont : Continuous τ'_ext := hΘ_ext_cont.inv₀ fun φ => (hΘ_ext_pos φ).ne'
  have hτ'_pos : ∀ φ : ℝ, 0 < τ'_ext φ := fun φ => inv_pos.2 (hΘ_ext_pos φ)
  have hK_den : IsCompact (Set.Icc (-1 / 2 : ℝ) (2 * Real.pi + 1 / 2)) := isCompact_Icc
  obtain ⟨φ_M, _, hφ_M_max⟩ := hK_den.exists_isMaxOn ⟨0, by norm_num, by positivity⟩ hΘ_ext_cont.continuousOn
  let M_den := Θ_den ((fp, w, μ), solMap ((fp, w, μ), (0, u)) (cl_sub φ_M))
  have hM_den_pos : 0 < M_den := hΘ_ext_pos φ_M
  have hτ'_lb : ∀ φ : ℝ, M_den⁻¹ ≤ τ'_ext φ := fun φ => by
    have hcl_mem : (cl_sub φ).1 ∈ Set.Icc (-1 / 2 : ℝ) (2 * Real.pi + 1 / 2) :=
      (clampIcc (-1 / 2) (2 * Real.pi + 1 / 2) h_ab_sub φ).2
    have hΘ_le : Θ_den ((fp, w, μ), solMap ((fp, w, μ), (0, u)) (cl_sub φ)) ≤ M_den := by
      have heq_cl : cl_sub (cl_sub φ).1 = cl_sub φ :=
        Subtype.ext (congrArg (Subtype.val : Set.Icc (-1 / 2 : ℝ) (2 * Real.pi + 1 / 2) → ℝ)
          (Set.projIcc_of_mem h_ab_sub hcl_mem))
      simpa [M_den, heq_cl] using isMaxOn_iff.1 hφ_M_max (cl_sub φ).1 hcl_mem
    exact inv_anti₀ (hΘ_ext_pos φ) hΘ_le
  let τ : ℝ → ℝ := fun θ => ∫ φ in (0 : ℝ)..θ, τ'_ext φ
  have hτ_der : ∀ θ : ℝ, HasDerivAt τ (τ'_ext θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right (hτ'_cont.intervalIntegrable 0 θ)
      (hτ'_cont.stronglyMeasurableAtFilter _ _) hτ'_cont.continuousAt
  have hτ_mono : StrictMono τ := strictMono_of_deriv_pos fun θ => by rw [(hτ_der θ).deriv]; exact hτ'_pos θ
  have hτ_surj : Function.Surjective τ := by
    have h_top : Tendsto τ atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (inv_pos.2 hM_den_pos))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with θ hθ
      have h1 : ∫ φ in (0 : ℝ)..θ, M_den⁻¹ ≤ ∫ φ in (0 : ℝ)..θ, τ'_ext φ :=
        intervalIntegral.integral_mono_on hθ intervalIntegrable_const (hτ'_cont.intervalIntegrable 0 θ) fun φ _ => hτ'_lb φ
      simpa [τ, mul_comm] using h1
    have h_bot : Tendsto τ atBot atBot := by
      refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot (inv_pos.2 hM_den_pos))
      filter_upwards [eventually_le_atBot (0 : ℝ)] with θ hθ
      have h1 : ∫ φ in θ..0, M_den⁻¹ ≤ ∫ φ in θ..0, τ'_ext φ :=
        intervalIntegral.integral_mono_on hθ intervalIntegrable_const (hτ'_cont.intervalIntegrable θ 0) fun φ _ => hτ'_lb φ
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
      have h2 : ∫ φ in (0 : ℝ)..θ, τ'_ext φ = -(∫ φ in θ..0, τ'_ext φ) := intervalIntegral.integral_symm θ 0
      dsimp [τ]; linarith
    exact (continuous_iff_continuousAt.2 fun x => (hτ_der x).continuousAt).surjective h_top h_bot
  let iso := hτ_mono.orderIsoOfSurjective τ hτ_surj
  let θ_of : ℝ → ℝ := iso.symm
  have hτ_θ : ∀ t : ℝ, τ (θ_of t) = t := fun t => iso.apply_symm_apply t
  have hθ_τ : ∀ θ : ℝ, θ_of (τ θ) = θ := fun θ => iso.symm_apply_apply θ
  have hθ_cont : Continuous θ_of := iso.toHomeomorph.symm.continuous
  have hθ_der : ∀ t : ℝ, HasDerivAt θ_of (τ'_ext (θ_of t))⁻¹ t := fun t =>
    HasDerivAt.of_local_left_inverse hθ_cont.continuousAt (hτ_der (θ_of t)) (hτ'_pos _).ne'
      (Filter.Eventually.of_forall hτ_θ)
  have hτ_0 : τ 0 = 0 := intervalIntegral.integral_same
  have hτ_2pi : τ (2 * Real.pi) = T_val := by
    rw [hT_def]
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    rw [Set.uIcc_of_le (by positivity)] at hφ
    have h1 : φ ∈ Set.Icc (-1 / 2 : ℝ) (2 * Real.pi + 1 / 2) := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have h2 : φ ∈ Set.Icc (-1 : ℝ) b_time := h_Icc_sub φ h1
    have hc1 : cl_sub φ = ⟨φ, h2⟩ :=
      Subtype.ext (show (cl_sub φ).1 = φ from congrArg Subtype.val (Set.projIcc_of_mem h_ab_sub h1))
    have hc2 : clampIcc (-1 : ℝ) b_time hab φ = ⟨φ, h2⟩ := Set.projIcc_of_mem hab h2
    dsimp [τ'_ext]; rw [hc1, hc2]
  have hT_pos : 0 < T_val := by rw [← hτ_2pi, ← hτ_0]; exact hτ_mono (by positivity)
  let w_sol : ℝ → ℝ × ℝ := fun t =>
    (e_ctr fp + ((sol_θ (θ_of t)).2 / ω fp) * Real.sin (θ_of t), (sol_θ (θ_of t)).2 * Real.cos (θ_of t))
  have hθ_in_2pi : ∀ t ∈ Set.Icc 0 T_val, θ_of t ∈ Set.Icc 0 (2 * Real.pi) := fun t ht =>
    ⟨hτ_mono.le_iff_le.1 (by rw [hτ_0, hτ_θ]; exact ht.1),
     hτ_mono.le_iff_le.1 (by rw [hτ_2pi, hτ_θ]; exact ht.2)⟩
  have hw_ode : ∀ t ∈ Set.Icc 0 T_val,
      HasDerivAt w_sol (lienardRHS ((fp, w, μ), w_sol t)) t ∧ 0 < (w_sol t).1 := fun t ht => by
    have hθ_2pi := hθ_in_2pi t ht
    have hθ_oo : θ_of t ∈ Set.Ioo (-1 : ℝ) b_time := ⟨by linarith [hθ_2pi.1], by linarith [hθ_2pi.2, hb_gt]⟩
    have hθ_sub : θ_of t ∈ Set.Icc (-1 / 2 : ℝ) (2 * Real.pi + 1 / 2) := ⟨by linarith [hθ_2pi.1], by linarith [hθ_2pi.2]⟩
    have hθ_icc : θ_of t ∈ Set.Icc (-1 : ℝ) b_time := Set.Ioo_subset_Icc_self hθ_oo
    have h_cl_eq : cl_sub (θ_of t) = ⟨θ_of t, hθ_icc⟩ :=
      Subtype.ext (show (cl_sub (θ_of t)).1 = θ_of t from
        congrArg Subtype.val (Set.projIcc_of_mem h_ab_sub hθ_sub))
    have hsol_at : solMap ((fp, w, μ), (0, u)) ⟨θ_of t, hθ_icc⟩ = sol_θ (θ_of t) := by
      dsimp [sol_θ]; rw [dif_pos hθ_icc]
    have hτ'_inv_eq : (τ'_ext (θ_of t))⁻¹ = Θ_den ((fp, w, μ), sol_θ (θ_of t)) := by
      dsimp [τ'_ext]; rw [h_cl_eq, hsol_at, inv_inv]
    have hfst_eq : (sol_θ (θ_of t)).1 = θ_of t := hθ_fst (θ_of t) hθ_icc
    have hr_dθ : HasDerivAt (fun θ => (sol_θ θ).2)
        ((sol_θ (θ_of t)).2 * R_fac ((fp, w, μ), sol_θ (θ_of t)) / Θ_den ((fp, w, μ), sol_θ (θ_of t))) (θ_of t) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (θ_of t)
        (hsol_ode_Ioo (θ_of t) hθ_oo)).congr_deriv (by simp [hRHS_eq])
    have hr_dt : HasDerivAt (fun s => (sol_θ (θ_of s)).2)
        ((sol_θ (θ_of t)).2 * R_fac ((fp, w, μ), sol_θ (θ_of t))) t := by
      refine (hr_dθ.scomp t ((hθ_der t).congr_deriv hτ'_inv_eq)).congr_deriv ?_
      have hne := hΘ_ne _ (hsol_in' (θ_of t) hθ_icc)
      simp only [smul_eq_mul]; field_simp [hne]
    have hθ_dt : HasDerivAt θ_of (Θ_den ((fp, w, μ), sol_θ (θ_of t))) t :=
      (hθ_der t).congr_deriv hτ'_inv_eq
    have hsin_dt : HasDerivAt (fun s => Real.sin (θ_of s))
        (Real.cos (θ_of t) * Θ_den ((fp, w, μ), sol_θ (θ_of t))) t :=
      ((Real.hasDerivAt_sin (θ_of t)).scomp t hθ_dt).congr_deriv (mul_comm _ _)
    have hcos_dt : HasDerivAt (fun s => Real.cos (θ_of s))
        (-Real.sin (θ_of t) * Θ_den ((fp, w, μ), sol_θ (θ_of t))) t :=
      ((Real.hasDerivAt_cos (θ_of t)).scomp t hθ_dt).congr_deriv (mul_comm _ _)
    have hz_dt : HasDerivAt (fun s => (w_sol s).1) (w_sol t).2 t := by
      have hz1 := (hasDerivAt_const t (e_ctr fp)).add ((hr_dt.div_const (ω fp)).mul hsin_dt)
      refine hz1.congr_deriv ?_
      dsimp [w_sol]
      rw [hR_eq, hΘ_eq, hfst_eq]
      field_simp [hω_pos.ne']
      ring
    have hmem_D := hsol_in' (θ_of t) hθ_icc
    have hmem' : ((fp, w, μ), (θ_of t, (sol_θ (θ_of t)).2)) ∈ D_ode := by
      have hpair_eq : ((fp, w, μ), (θ_of t, (sol_θ (θ_of t)).2)) = ((fp, w, μ), sol_θ (θ_of t)) :=
        Prod.ext rfl (Prod.ext hfst_eq.symm rfl)
      rw [hpair_eq]
      exact hmem_D
    have hF_eval := hF_exp (θ_of t) (sol_θ (θ_of t)).2 hmem'
    have hv_dt : HasDerivAt (fun s => (w_sol s).2)
        (F_fam fp (w_sol t).1 + G_fam (fp 0) w μ (w_sol t).1 * (w_sol t).2) t := by
      refine (hr_dt.mul hcos_dt).congr_deriv ?_
      dsimp [w_sol]
      rw [hF_eval.2, hR_eq, hΘ_eq, hfst_eq]
      set rv := (sol_θ (θ_of t)).2
      set sθ := Real.sin (θ_of t)
      set cθ := Real.cos (θ_of t)
      set Gv := G_fam (fp 0) w μ (e_ctr fp + rv / ω fp * sθ)
      set Hv := H₂ (fp, rv / ω fp * sθ)
      have hsc : sθ ^ 2 + cθ ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ_of t)
      field_simp [hω_pos.ne']
      linear_combination (rv ^ 2 * sθ ^ 2 * Hv + rv * ω fp ^ 2 * Gv * cθ) * hsc
    exact ⟨hz_dt.prodMk hv_dt, hF_eval.1⟩
  have hw_0 : w_sol 0 = (e_ctr fp, u) := by
    have hθ0 : θ_of 0 = 0 := calc
      θ_of 0 = θ_of (τ 0) := by rw [hτ_0]
      _ = 0 := hθ_τ 0
    have hr0 : (sol_θ 0).2 = u := congrArg Prod.snd hsol_0
    dsimp [w_sol]; rw [hθ0, hr0, Real.sin_zero, Real.cos_zero, mul_zero, add_zero, mul_one]
  have hw_T : w_sol T_val = (e_ctr fp, P_val) := by
    have hθ2pi : θ_of T_val = 2 * Real.pi := by rw [← hτ_2pi, hθ_τ (2 * Real.pi)]
    have hr2pi : (sol_θ (2 * Real.pi)).2 = P_val := by
      dsimp [sol_θ]; rw [dif_pos h2pi_mem, hP_def]
    dsimp [w_sol]; rw [hθ2pi, hr2pi, Real.sin_two_pi, Real.cos_two_pi, mul_zero, add_zero, mul_one]
  have hw_cross : u ≠ 0 → ∀ t ∈ Set.Ioo 0 T_val, (w_sol t).1 = e_ctr fp → u * (w_sol t).2 < 0 := by
    intro hu_ne t ht hz_eq
    have hθ_gt : 0 < θ_of t := hτ_mono.lt_iff_lt.1 (by rw [hτ_0, hτ_θ]; exact ht.1)
    have hθ_lt : θ_of t < 2 * Real.pi := hτ_mono.lt_iff_lt.1 (by rw [hτ_θ, hτ_2pi]; exact ht.2)
    have hr_sign : 0 < u * (sol_θ (θ_of t)).2 := by
      rw [hr_exp (θ_of t) ⟨hθ_gt.le, hθ_lt.le⟩]
      calc 0 < u * u * Real.exp _ := mul_pos (mul_self_pos.2 hu_ne) (Real.exp_pos _)
        _ = u * (u * Real.exp _) := by ring
    have hr_ne : (sol_θ (θ_of t)).2 ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hr_sign; exact lt_irrefl 0 hr_sign
    have hsin0 : Real.sin (θ_of t) = 0 := by
      have hmul0 : ((sol_θ (θ_of t)).2 / ω fp) * Real.sin (θ_of t) = 0 := by
        dsimp [w_sol] at hz_eq; linarith
      exact (mul_eq_zero.1 hmul0).resolve_left (div_ne_zero hr_ne hω_pos.ne')
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hsin0
    have hn_pos : (0 : ℤ) < n := by
      by_contra hle; push Not at hle
      have hnonpos : (n : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 hle) Real.pi_pos.le
      linarith
    have hn_lt : n < 2 := by
      by_contra hge; push Not at hge
      have hge2 : (2 : ℝ) * Real.pi ≤ (n : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hge) Real.pi_pos.le
      linarith
    have hn1 : n = 1 := by omega
    have hθ_pi : θ_of t = Real.pi := by rw [← hn, hn1]; simp
    dsimp [w_sol]
    rw [hθ_pi, Real.cos_pi]; rw [hθ_pi] at hr_sign; linarith
  have hw_τ : ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      w_sol (τ θ) = (e_ctr fp + ((sol_θ θ).2 / ω fp) * Real.sin θ, (sol_θ θ).2 * Real.cos θ) := fun θ _ => by
    dsimp [w_sol]; rw [hθ_τ θ]
  have hτ'_eq : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), τ'_ext θ = (Θ_den ((fp, w, μ), sol_θ θ))⁻¹ := fun θ hθ => by
    have h1 : θ ∈ Set.Icc (-1 / 2 : ℝ) (2 * Real.pi + 1 / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have h2 : θ ∈ Set.Icc (-1 : ℝ) b_time := h_Icc_sub θ h1
    have hc1 : cl_sub θ = ⟨θ, h2⟩ :=
      Subtype.ext (show (cl_sub θ).1 = θ from congrArg Subtype.val (Set.projIcc_of_mem h_ab_sub h1))
    dsimp [τ'_ext, sol_θ]; rw [hc1, dif_pos h2]
  exact ⟨hθ_fst, hr_exp, ⟨w_sol, τ, τ'_ext, hT_pos, hw_ode, hw_0, hw_T, hw_cross,
    hτ_mono, hτ_0, hτ_2pi, hτ'_cont, hτ_der, hτ'_eq, hw_τ⟩⟩

private lemma polar_integral_tendsto {r_μ : ℝ} (hr_μ : 0 < r_μ) (w : ℝ × ℝ × ℝ) (e₀ ω₀ : ℝ) (hω₀ : ω₀ ≠ 0)
    (r_fn Θ_fn : ℝ → ℝ → ℝ)
    (hΘ_cont : ContinuousOn (fun p : ℝ × ℝ => Θ_fn p.1 p.2)
      (Metric.closedBall 0 (r_μ / 2) ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hΘ_ne : ∀ p ∈ Metric.closedBall (0 : ℝ) (r_μ / 2) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi), Θ_fn p.1 p.2 ≠ 0)
    (hr_cont : ContinuousOn (fun p : ℝ × ℝ => r_fn p.1 p.2)
      (Metric.closedBall 0 (r_μ / 2) ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hz_pos : ∀ p ∈ Metric.closedBall (0 : ℝ) (r_μ / 2) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      0 < e₀ + (r_fn p.1 p.2 / ω₀) * Real.sin p.2) :
    let I_fn : ℝ → ℝ → ℝ := fun μ θ =>
      G_fam 2 w 1 (e₀ + (r_fn μ θ / ω₀) * Real.sin θ) * (r_fn μ θ * Real.cos θ) ^ 2 * (Θ_fn μ θ)⁻¹
    Tendsto (fun μ => ∫ θ in (0 : ℝ)..(2 * Real.pi), I_fn μ θ)
      (𝓝[≠] (0 : ℝ)) (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), I_fn 0 θ)) := by
  intro I_fn
  let K_μθ := Metric.closedBall (0 : ℝ) (r_μ / 2) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK_μθ : IsCompact K_μθ := (isCompact_closedBall 0 (r_μ / 2)).prod isCompact_Icc
  have hK_ne : K_μθ.Nonempty := ⟨(0, 0), Metric.mem_closedBall_self (by positivity), ⟨le_rfl, by positivity⟩⟩
  have hz_cont : ContinuousOn (fun p : ℝ × ℝ => e₀ + (r_fn p.1 p.2 / ω₀) * Real.sin p.2) K_μθ :=
    continuousOn_const.add ((hr_cont.div_const ω₀).mul (Real.continuous_sin.comp continuous_snd).continuousOn)
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ => G_fam 2 w 1 (e₀ + (r_fn p.1 p.2 / ω₀) * Real.sin p.2)) K_μθ := by
    have hrp : ContinuousOn (fun p : ℝ × ℝ => (e₀ + (r_fn p.1 p.2 / ω₀) * Real.sin p.2) ^ (2 : ℝ)) K_μθ :=
      hz_cont.rpow_const fun p hp => Or.inl (hz_pos p hp).ne'
    have hG_eq : (fun p : ℝ × ℝ => G_fam 2 w 1 (e₀ + (r_fn p.1 p.2 / ω₀) * Real.sin p.2)) =
        fun p => 1 * (w.1 + w.2.1 * (e₀ + (r_fn p.1 p.2 / ω₀) * Real.sin p.2) ^ (2 : ℝ) +
          w.2.2 / (e₀ + (r_fn p.1 p.2 / ω₀) * Real.sin p.2) ^ (2 : ℝ)) := rfl
    rw [hG_eq]
    exact continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul hrp)).add
      (continuousOn_const.div hrp fun p hp => (Real.rpow_pos_of_pos (hz_pos p hp) _).ne'))
  have hI_cont : ContinuousOn (fun p : ℝ × ℝ => I_fn p.1 p.2) K_μθ :=
    (hG_cont.mul ((hr_cont.mul (Real.continuous_cos.comp continuous_snd).continuousOn).pow 2)).mul
      (hΘ_cont.inv₀ hΘ_ne)
  obtain ⟨p_I, _, hp_I_max⟩ := hK_μθ.exists_isMaxOn hK_ne hI_cont.abs
  let M_I := |I_fn p_I.1 p_I.2|
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M_I) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (half_pos hr_μ))] with μ hμ
    have hcont_θ : ContinuousOn (fun θ : ℝ => I_fn μ θ) (Set.Icc 0 (2 * Real.pi)) :=
      hI_cont.comp (g := fun p : ℝ × ℝ => I_fn p.1 p.2) (f := fun θ : ℝ => (μ, θ))
        (continuousOn_const.prodMk continuousOn_id) fun θ hθ => ⟨Metric.ball_subset_closedBall hμ, hθ⟩
    exact (hcont_θ.mono (by rw [Set.uIoc_of_le (by positivity)]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_Ioc
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (half_pos hr_μ))] with μ hμ
    refine ae_of_all _ fun θ hθ => ?_
    rw [Set.uIoc_of_le (by positivity)] at hθ
    rw [Real.norm_eq_abs]
    exact isMaxOn_iff.1 hp_I_max (μ, θ) ⟨Metric.ball_subset_closedBall hμ, Set.Ioc_subset_Icc_self hθ⟩
  · refine ae_of_all _ fun θ hθ => ?_
    rw [Set.uIoc_of_le (by positivity)] at hθ
    have hcont_μ : ContinuousAt (fun μ => I_fn μ θ) 0 := by
      have hcont_on : ContinuousOn (fun μ : ℝ => I_fn μ θ) (Metric.closedBall 0 (r_μ / 2)) :=
        hI_cont.comp (g := fun p : ℝ × ℝ => I_fn p.1 p.2) (f := fun μ : ℝ => (μ, θ))
          (continuousOn_id.prodMk continuousOn_const) fun μ hμ => ⟨hμ, Set.Ioc_subset_Icc_self hθ⟩
      exact hcont_on.continuousAt (Metric.closedBall_mem_nhds 0 (half_pos hr_μ))
    exact hcont_μ.tendsto.mono_left nhdsWithin_le_nhds

private lemma polar_mu_zero_conservative_match {b₀ c₀ s c : ℝ}
    (hs : s = 1 ∨ s = -1) (w : ℝ × ℝ × ℝ) {u ω₀ T_ctr0 : ℝ}
    (hu_ne : u ≠ 0) (hω₀_pos : 0 < ω₀)
    {w_sol0 : ℝ → ℝ × ℝ} {τ₀ r_θ0 : ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ} {T₀ : ℝ}
    (hT0_pos : 0 < T_ctr0) (hT₀_pos : 0 < T₀)
    (hw0_ode : ∀ t ∈ Set.Icc 0 T_ctr0,
      HasDerivAt w_sol0 ((w_sol0 t).2, F_fam (baseFParam b₀ c₀ s c) (w_sol0 t).1) t ∧ 0 < (w_sol0 t).1)
    (hw0_0 : w_sol0 0 = (Real.sqrt (wellPlim b₀ c₀ s c), u))
    (hw0_T : w_sol0 T_ctr0 = (Real.sqrt (wellPlim b₀ c₀ s c), u))
    (hw0_cross : ∀ t ∈ Set.Ioo 0 T_ctr0, (w_sol0 t).1 = Real.sqrt (wellPlim b₀ c₀ s c) → u * (w_sol0 t).2 < 0)
    (hτ0_mono : StrictMono τ₀) (hτ0_0 : τ₀ 0 = 0) (hτ0_2pi : τ₀ (2 * Real.pi) = T_ctr0)
    (hτ0_cont : Continuous τ₀)
    (hw0_τ : ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      w_sol0 (τ₀ θ) = (Real.sqrt (wellPlim b₀ c₀ s c) + (r_θ0 θ / ω₀) * Real.sin θ, r_θ0 θ * Real.cos θ))
    (hγ_0 : γ 0 = (Real.sqrt (wellPlim b₀ c₀ s c), |u|))
    (hγ_per : ∀ t : ℝ, γ (t + T₀) = γ t) (hγ_pos : ∀ t : ℝ, 0 < (γ t).1)
    (hγ_ode : ∀ t : ℝ, HasDerivAt γ ((γ t).2, F_fam (baseFParam b₀ c₀ s c) (γ t).1) t)
    (hγ_cross : ∀ t ∈ Set.Ioo 0 T₀, (γ t).1 = Real.sqrt (wellPlim b₀ c₀ s c) → (γ t).2 < 0) :
    ∫ t in (0 : ℝ)..T_ctr0, G_fam 2 w 1 (w_sol0 t).1 * (w_sol0 t).2 ^ 2 =
      ∫ t in (0 : ℝ)..T₀, G_fam 2 w 1 (γ t).1 * (γ t).2 ^ 2 := by
  let fp₀ := baseFParam b₀ c₀ s c
  let e₀ := Real.sqrt (wellPlim b₀ c₀ s c)
  let u' := |u|
  have hu'_pos : 0 < u' := abs_pos.2 hu_ne
  have hw_uniq : ∀ (f₁ f₂ : ℝ → ℝ × ℝ) (T : ℝ), 0 ≤ T →
      (∀ t ∈ Set.Icc 0 T, 0 < (f₁ t).1) → (∀ t ∈ Set.Icc 0 T, 0 < (f₂ t).1) →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt f₁ ((f₁ t).2, F_fam fp₀ (f₁ t).1) t) →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt f₂ ((f₂ t).2, F_fam fp₀ (f₂ t).1) t) →
      f₁ 0 = f₂ 0 → ∀ t ∈ Set.Icc 0 T, f₁ t = f₂ t := by
    intro f₁ f₂ T hT hf₁_pos hf₂_pos hf₁_ode hf₂_ode hf0
    let p_base : NormalParams := if s = -1 ∧ c₀ = 0 ∧ c < 0 then
      { k := 2, ρ := 0, b := -2, c := -1, d := 0, α := 0, β := 0 } else
      { k := 2, ρ := 1, b := b₀, c := c₀, d := 0, α := 0, β := 0 }
    let lp₀ : LienardParams :=
      { k := 2, s := s, δ := 1, ρ := p_base.ρ, b := p_base.b, c := p_base.c, d := 0, α := 0, β := 0,
        hk_pos := by norm_num, hs := hs, hδ_pos := zero_lt_one }
    have hlp_F : ∀ z, lp₀.F z = F_fam fp₀ z := fun z => by
      dsimp [LienardParams.F, LienardParams.U, lp₀, LienardParams.σ, LienardParams.R,
        LienardParams.b_s, LienardParams.c_s, LienardParams.D, LienardParams.A,
        F_fam, U_fam, fp₀, baseFParam, p_base]
      rcases hs with hs1 | hs1 <;> split_ifs with hdist <;>
        (all_goals try linarith [hs1, hdist.1]) <;> (try simp [hs1] <;> ring)
    have hlp_G : ∀ z, lp₀.G z = 0 := fun z => by
      simp [LienardParams.G, LienardParams.A, LienardParams.B, LienardParams.C, LienardParams.D, lp₀]
    refine lienard_ode_unique lp₀ hT hf₁_pos hf₂_pos ?_ ?_ hf0
    · intro t ht; simpa [hlp_F, hlp_G] using hf₁_ode t ht
    · intro t ht; simpa [hlp_F, hlp_G] using hf₂_ode t ht
  rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
  · have hu'_eq : u' = -u := abs_of_neg hu_neg
    let t_rev := τ₀ Real.pi
    have ht_rev_oo : t_rev ∈ Set.Ioo 0 T_ctr0 :=
      ⟨hτ0_0 ▸ hτ0_mono Real.pi_pos, hτ0_2pi ▸ hτ0_mono (by linarith [Real.pi_pos])⟩
    have hw_rev_1 : (w_sol0 t_rev).1 = e₀ := by
      have h := hw0_τ Real.pi ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
      simp [t_rev, h, Real.sin_pi, e₀]
    have hw_rev_pos : 0 < (w_sol0 t_rev).2 :=
      pos_of_mul_neg_right (hw0_cross t_rev ht_rev_oo hw_rev_1) hu_neg.le
    have hid_rev := lienard_energy_identity (fp := baseFParam b₀ c₀ s c) (w := w) (μ := 0) ht_rev_oo.1.le
      (fun t ht => (hw0_ode t ⟨ht.1, ht.2.trans ht_rev_oo.2.le⟩).2)
      (fun t ht => by simpa [lienardRHS, G_fam] using (hw0_ode t ⟨ht.1, ht.2.trans ht_rev_oo.2.le⟩).1)
      (by rw [hw0_0, hw_rev_1])
    have hid_rev' : (w_sol0 t_rev).2 ^ 2 / 2 - u ^ 2 / 2 = 0 := by
      rw [hw0_0] at hid_rev; simpa [G_fam] using hid_rev
    have hw_rev_2 : (w_sol0 t_rev).2 = u' := by
      nlinarith [sq_nonneg ((w_sol0 t_rev).2 - u'), hu'_pos, hw_rev_pos, hu'_eq]
    have hw_rev_eq : w_sol0 t_rev = γ 0 := Prod.ext (by rw [hw_rev_1, hγ_0]) (by rw [hw_rev_2, hγ_0])
    let m₁ := min (T_ctr0 - t_rev) T₀
    have hm₁_nn : 0 ≤ m₁ := le_min (by linarith [ht_rev_oo.2]) hT₀_pos.le
    have hcomp₁ : ∀ s ∈ Set.Icc 0 m₁, w_sol0 (t_rev + s) = γ s :=
      hw_uniq (fun s => w_sol0 (t_rev + s)) γ m₁ hm₁_nn
        (fun s hs => (hw0_ode (t_rev + s) ⟨by linarith [ht_rev_oo.1, hs.1],
          by linarith [hs.2, min_le_left (T_ctr0 - t_rev) T₀]⟩).2)
        (fun s _ => hγ_pos s)
        (fun s hs => by
          have hl : HasDerivAt (fun x => t_rev + x) 1 s := by simpa using (hasDerivAt_id s).const_add t_rev
          simpa [Function.comp_def, one_smul] using
            (hw0_ode (t_rev + s) ⟨by linarith [ht_rev_oo.1, hs.1],
              by linarith [hs.2, min_le_left (T_ctr0 - t_rev) T₀]⟩).1.scomp s hl)
        (fun s _ => hγ_ode s) (by simpa [add_zero] using hw_rev_eq)
    have h_no_e₀ : ∀ a b, 0 ≤ a → a < b → b ≤ 2 * Real.pi → (∀ θ ∈ Set.Ioo a b, Real.sin θ ≠ 0) →
        ∀ t ∈ Set.Ioo (τ₀ a) (τ₀ b), (w_sol0 t).1 ≠ e₀ := by
      intro a b ha_nn hab hb_le hsin_ne t ht heq1
      obtain ⟨θ, hθ_oo, hθ_eq⟩ := intermediate_value_Ioo hab.le
        hτ0_cont.continuousOn ⟨ht.1, ht.2⟩
      have ha_pos : 0 ≤ τ₀ a := hτ0_0 ▸ hτ0_mono.monotone ha_nn
      have hb_pos' : τ₀ b ≤ T_ctr0 := hτ0_2pi ▸ hτ0_mono.monotone hb_le
      have hid_t := lienard_energy_identity (fp := baseFParam b₀ c₀ s c) (w := w) (μ := 0)
        (ha_pos.trans ht.1.le)
        (fun r hr => (hw0_ode r ⟨hr.1, hr.2.trans (ht.2.le.trans hb_pos')⟩).2)
        (fun r hr => by simpa [lienardRHS, G_fam] using
          (hw0_ode r ⟨hr.1, hr.2.trans (ht.2.le.trans hb_pos')⟩).1)
        (by rw [hw0_0, heq1])
      have hsq_t : (w_sol0 t).2 ^ 2 = u ^ 2 := by
        rw [hw0_0] at hid_t
        have hid_t' : (w_sol0 t).2 ^ 2 / 2 - u ^ 2 / 2 =
            0 * ∫ r in (0 : ℝ)..t, G_fam (fp₀ 0) w 1 (w_sol0 r).1 * (w_sol0 r).2 ^ 2 := by
          simpa [G_fam] using hid_t
        linarith
      have hθ_icc : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨ha_nn.trans hθ_oo.1.le, hθ_oo.2.le.trans hb_le⟩
      have hsol0_2_eq : (w_sol0 (τ₀ θ)).2 = r_θ0 θ * Real.cos θ := congrArg Prod.snd (hw0_τ θ hθ_icc)
      have hr_ne0 : r_θ0 θ ≠ 0 := fun h0 => by
        rw [← hθ_eq] at hsq_t
        have h20 : (w_sol0 (τ₀ θ)).2 = 0 := by rw [hsol0_2_eq, h0, zero_mul]
        rw [h20, zero_pow (by norm_num)] at hsq_t
        exact hu_ne (sq_eq_zero_iff.1 hsq_t.symm)
      have hz_line := congrArg Prod.fst (hw0_τ θ hθ_icc)
      rw [hθ_eq, heq1] at hz_line
      have hmul0 : (r_θ0 θ / ω₀) * Real.sin θ = 0 := by linarith
      rcases mul_eq_zero.1 hmul0 with h1 | h2
      · exact hr_ne0 ((div_eq_zero_iff.1 h1).resolve_right hω₀_pos.ne')
      · exact hsin_ne θ hθ_oo h2
    have hsub_le : T_ctr0 - t_rev ≤ T₀ := by
      by_contra hgt; push Not at hgt
      have h_eq := hcomp₁ T₀ ⟨hT₀_pos.le, (min_eq_right hgt.le).ge⟩
      have h_no := h_no_e₀ Real.pi (2 * Real.pi) Real.pi_pos.le (by linarith [Real.pi_pos]) le_rfl
        (fun θ hθ => by
          have h := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hθ.1) (by linarith [hθ.2] : θ - Real.pi < Real.pi)
          rw [Real.sin_sub_pi] at h; linarith)
        (t_rev + T₀) ⟨by linarith [hT₀_pos], by rw [hτ0_2pi]; linarith⟩
      exact h_no (by rw [h_eq, ← zero_add T₀, hγ_per 0, hγ_0])
    let s₁ := T_ctr0 - t_rev
    have hs₁_pos : 0 < s₁ := by linarith [ht_rev_oo.2]
    have hs₁_lt : s₁ < T₀ := by
      refine lt_of_le_of_ne hsub_le fun heq => ?_
      have h_eq := hcomp₁ s₁ ⟨hs₁_pos.le, le_min le_rfl hsub_le⟩
      have h1 : w_sol0 (t_rev + s₁) = (e₀, u) := by
        rw [show t_rev + s₁ = T_ctr0 by dsimp [s₁]; ring]; exact hw0_T
      have h2 : γ s₁ = (e₀, u') := by rw [heq, ← zero_add T₀, hγ_per 0, hγ_0]
      have hu_eq : u = u' := congrArg Prod.snd (h1.symm.trans (h_eq.trans h2))
      linarith [hu_neg, hu'_pos]
    have hγ_s1 : γ s₁ = (e₀, u) := by
      have h_eq := hcomp₁ s₁ ⟨hs₁_pos.le, le_min le_rfl hsub_le⟩
      rw [show t_rev + s₁ = T_ctr0 by dsimp [s₁]; ring, hw0_T] at h_eq
      exact h_eq.symm
    let m₂ := min t_rev (T₀ - s₁)
    have hm₂_nn : 0 ≤ m₂ := le_min ht_rev_oo.1.le (by linarith [hs₁_lt])
    have hcomp₂ : ∀ s ∈ Set.Icc 0 m₂, w_sol0 s = γ (s₁ + s) :=
      hw_uniq w_sol0 (fun s => γ (s₁ + s)) m₂ hm₂_nn
        (fun s hs => (hw0_ode s ⟨hs.1, (hs.2.trans (min_le_left _ _)).trans ht_rev_oo.2.le⟩).2)
        (fun s _ => hγ_pos (s₁ + s))
        (fun s hs => (hw0_ode s ⟨hs.1, (hs.2.trans (min_le_left _ _)).trans ht_rev_oo.2.le⟩).1)
        (fun s _ => by
          have hl : HasDerivAt (fun x => s₁ + x) 1 s := by simpa using (hasDerivAt_id s).const_add s₁
          simpa [Function.comp_def, one_smul] using (hγ_ode (s₁ + s)).scomp s hl)
        (by rw [hw0_0, add_zero, hγ_s1])
    have h_trev_eq : t_rev = T₀ - s₁ := by
      rcases lt_trichotomy t_rev (T₀ - s₁) with hlt | heq | hgt
      · exfalso
        have h_eq := hcomp₂ t_rev ⟨ht_rev_oo.1.le, (min_eq_left hlt.le).ge⟩
        have hcross := hγ_cross (s₁ + t_rev) ⟨by linarith [hs₁_pos, ht_rev_oo.1], by linarith⟩
          (by rw [← h_eq, hw_rev_1])
        rw [← h_eq, hw_rev_2] at hcross; linarith [hu'_pos]
      · exact heq
      · exfalso
        have h_eq := hcomp₂ (T₀ - s₁) ⟨by linarith [hs₁_lt], (min_eq_right hgt.le).ge⟩
        have hmem_oo : T₀ - s₁ ∈ Set.Ioo (τ₀ 0) (τ₀ Real.pi) := ⟨by rw [hτ0_0]; linarith [hs₁_lt], hgt⟩
        exact h_no_e₀ 0 Real.pi le_rfl Real.pi_pos (by linarith [Real.pi_pos])
          (fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')
          (T₀ - s₁) hmem_oo (by rw [h_eq, add_sub_cancel, ← zero_add T₀, hγ_per 0, hγ_0])
    have hT_eq_T₀ : T_ctr0 = T₀ := by dsimp [s₁] at h_trev_eq; linarith
    have h_all_eq : ∀ s ∈ Set.Icc 0 T₀, w_sol0 s = γ (s₁ + s) := by
      intro s hs
      rcases le_or_gt s t_rev with h1 | h1
      · exact hcomp₂ s ⟨hs.1, le_min h1 (by linarith [h_trev_eq])⟩
      · have hs_sub : s - t_rev ∈ Set.Icc 0 s₁ := ⟨by linarith, by linarith [hs.2, hT_eq_T₀]⟩
        have h_c1 := hcomp₁ (s - t_rev) ⟨hs_sub.1, le_min hs_sub.2 (hs_sub.2.trans hsub_le)⟩
        rw [show t_rev + (s - t_rev) = s by ring] at h_c1
        rw [h_c1, show s₁ + s = (s - t_rev) + T₀ by linarith [h_trev_eq], hγ_per]
    have hcongr_1 : ∫ t in (0 : ℝ)..T_ctr0, G_fam 2 w 1 (w_sol0 t).1 * (w_sol0 t).2 ^ 2 =
        ∫ s in (0 : ℝ)..T₀, G_fam 2 w 1 (γ (s₁ + s)).1 * (γ (s₁ + s)).2 ^ 2 := by
      rw [hT_eq_T₀]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hT₀_pos.le] at hs; rw [h_all_eq s hs]
    rw [hcongr_1]
    have hper_g : Function.Periodic (fun t => G_fam 2 w 1 (γ t).1 * (γ t).2 ^ 2) T₀ := fun t => by
      dsimp only; rw [hγ_per t]
    have hshift := hper_g.intervalIntegral_add_eq s₁ 0
    have hcomp_eq : ∫ s in (0 : ℝ)..T₀, G_fam 2 w 1 (γ (s₁ + s)).1 * (γ (s₁ + s)).2 ^ 2 =
        ∫ t in s₁..(s₁ + T₀), G_fam 2 w 1 (γ t).1 * (γ t).2 ^ 2 := by
      simpa [add_comm s₁, zero_add] using
        (intervalIntegral.integral_comp_add_right (fun t => G_fam 2 w 1 (γ t).1 * (γ t).2 ^ 2) s₁
          (a := (0 : ℝ)) (b := T₀))
    rw [hcomp_eq]; simpa using hshift
  · have hu'_eq : u' = u := abs_of_pos hu_pos
    let m₀ := min T_ctr0 T₀
    have hm₀_nn : 0 ≤ m₀ := le_min hT0_pos.le hT₀_pos.le
    have huniq : ∀ t ∈ Set.Icc 0 m₀, w_sol0 t = γ t :=
      hw_uniq w_sol0 γ m₀ hm₀_nn
        (fun t ht => (hw0_ode t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).2)
        (fun t _ => hγ_pos t)
        (fun t ht => (hw0_ode t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).1)
        (fun t _ => hγ_ode t) (by rw [hw0_0, hγ_0, abs_of_pos hu_pos])
    have hT_eq : T_ctr0 = T₀ := by
      rcases lt_trichotomy T_ctr0 T₀ with hlt | heq | hgt
      · exfalso
        have h_eq := huniq T_ctr0 ⟨hT0_pos.le, (min_eq_left hlt.le).ge⟩
        rw [hw0_T] at h_eq
        have hcross := hγ_cross T_ctr0 ⟨hT0_pos, hlt⟩ (by rw [← h_eq])
        linarith [congrArg Prod.snd h_eq, hu_pos]
      · exact heq
      · exfalso
        have h_eq := huniq T₀ ⟨hT₀_pos.le, (min_eq_right hgt.le).ge⟩
        have hγ_T₀ : γ T₀ = γ 0 := by rw [← zero_add T₀, hγ_per 0]
        have hcross := hw0_cross T₀ ⟨hT₀_pos, hgt⟩ (by rw [h_eq, hγ_T₀, hγ_0])
        have h2 : (w_sol0 T₀).2 = |u| := by rw [h_eq, hγ_T₀, hγ_0]
        rw [h2, abs_of_pos hu_pos] at hcross; linarith [mul_self_pos.2 hu_ne]
    rw [hT_eq]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hT₀_pos.le] at ht
    rw [huniq t ⟨ht.1, by dsimp [m₀]; rw [hT_eq, min_self]; exact ht.2⟩]

theorem exists_Q_ctr {b₀ c₀ s c : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c) (w₀ : ℝ × ℝ × ℝ) :
    let fp₀ := baseFParam b₀ c₀ s c
    ∃ (U_fp : Set FParam) (U_w : Set (ℝ × ℝ × ℝ)) (r_μ r_u δ_e : ℝ)
      (e_ctr : FParam → ℝ)
      (P_ctr T_ctr Q_ctr : (FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ → ℝ),
      IsOpen U_fp ∧ fp₀ ∈ U_fp ∧
      IsOpen U_w ∧ w₀ ∈ U_w ∧
      0 < r_μ ∧ 0 < r_u ∧ 0 < δ_e ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e_ctr U_fp ∧
      e_ctr fp₀ = Real.sqrt (wellPlim b₀ c₀ s c) ∧
      (∀ fp ∈ U_fp, 0 < fp 0 ∧ 0 < e_ctr fp ∧ U_fam fp (e_ctr fp ^ fp 0) = 0 ∧
        deriv (F_fam fp) (e_ctr fp) < 0 ∧
        ∀ e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e, U_fam fp (e ^ fp 0) = 0 → e = e_ctr fp) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) P_ctr ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball 0 r_u)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) T_ctr ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball 0 r_u)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Q_ctr ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball 0 r_u)) ∧
      (∀ u ∈ Metric.ball (0 : ℝ) r_u, u ^ 2 < -wellHctr b₀ c₀ s c) ∧
      (∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball (0 : ℝ) r_μ,
        P_ctr ((fp, w), μ, 0) = 0) ∧
      (∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball (0 : ℝ) r_μ, ∀ u ∈ Metric.ball (0 : ℝ) r_u,
        P_ctr ((fp, w), μ, u) - u = μ * u * Q_ctr ((fp, w), μ, u)) ∧
      (∀ w ∈ U_w, ∀ u ∈ Metric.ball (0 : ℝ) r_u,
        Q_ctr ((fp₀, w), 0, u) =
          Real.sqrt (wellPlim b₀ c₀ s c / wellCp b₀ c₀ s c) *
            K_norm (wellLam b₀ c₀ s c) 0 (u ^ 2 / wellCp b₀ c₀ s c) *
            mRatio b₀ c₀ s c w.1 w.2.1 w.2.2 (wellHctr b₀ c₀ s c + u ^ 2)) ∧
      (∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball (0 : ℝ) r_μ, ∀ u ∈ Metric.ball (0 : ℝ) r_u,
        ∃ (w_sol : ℝ → ℝ × ℝ),
          let q := ((fp, w), μ, u)
          0 < T_ctr q ∧
          (∀ t ∈ Set.Icc 0 (T_ctr q),
            HasDerivAt w_sol (lienardRHS ((fp, w, μ), w_sol t)) t ∧ 0 < (w_sol t).1) ∧
          w_sol 0 = (e_ctr fp, u) ∧
          w_sol (T_ctr q) = (e_ctr fp, P_ctr q) ∧
          (u ≠ 0 → ∀ t ∈ Set.Ioo 0 (T_ctr q), (w_sol t).1 = e_ctr fp → u * (w_sol t).2 < 0)) := by
  intro fp₀
  obtain ⟨U_fp₁, U_w₁, r_μ₁, r_r₁, δ_e, e_ctr, ω, H₂,
    hU₁_open, hfp₀_mem₁, hU_w₁_open, hw₀_mem₁, hr_μ₁, hr_r₁, hδ_e,
    he_cd, hω_cd, he₀_eq, he_prop, hF_exp, hden_lb, hden_cd, hfac_cd⟩ :=
    polarRHS_smooth_domain hval hs havail w₀
  let Θ_den : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) → ℝ := fun q =>
    ω q.1.1 - (q.2.2 / ω q.1.1 ^ 2) * Real.sin q.2.1 ^ 3 * H₂ (q.1.1, (q.2.2 / ω q.1.1) * Real.sin q.2.1) -
      G_fam (q.1.1 0) q.1.2.1 q.1.2.2 (e_ctr q.1.1 + (q.2.2 / ω q.1.1) * Real.sin q.2.1) *
        Real.sin q.2.1 * Real.cos q.2.1
  let R_fac : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) → ℝ := fun q =>
    (q.2.2 / ω q.1.1 ^ 2) * Real.sin q.2.1 ^ 2 * Real.cos q.2.1 *
        H₂ (q.1.1, (q.2.2 / ω q.1.1) * Real.sin q.2.1) +
      G_fam (q.1.1 0) q.1.2.1 q.1.2.2 (e_ctr q.1.1 + (q.2.2 / ω q.1.1) * Real.sin q.2.1) *
        Real.cos q.2.1 ^ 2
  let polarRHS : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun q =>
    (1, q.2.2 * R_fac q / Θ_den q)
  let D_ode : Set ((FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ)) :=
    (U_fp₁ ×ˢ U_w₁ ×ˢ Metric.ball 0 r_μ₁) ×ˢ (Set.univ ×ˢ Metric.ball 0 r_r₁)
  have hD_open : IsOpen D_ode :=
    (hU₁_open.prod (hU_w₁_open.prod Metric.isOpen_ball)).prod (isOpen_univ.prod Metric.isOpen_ball)
  have hω₀_pos : 0 < ω fp₀ := by linarith [(he_prop fp₀ hfp₀_mem₁).2.2.1]
  have hΘ_ne : ∀ q ∈ D_ode, Θ_den q ≠ 0 := fun q hq => by
    have := hden_lb q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 hq.1.1 hq.1.2.1 hq.1.2.2 hq.2.2
    linarith
  have hrhs_cd : ContDiffOn ℝ (⊤ : ℕ∞) polarRHS D_ode :=
    contDiffOn_const.prodMk ((contDiffOn_snd.snd.mul hfac_cd).div hden_cd hΘ_ne)
  let b_time : ℝ := 2 * Real.pi + 1
  have ha_neg : (-1 : ℝ) < 0 := by norm_num
  have hb_pos : (0 : ℝ) < b_time := by positivity
  let u₀_curve : ℝ → ℝ × ℝ := fun s => (s, 0)
  have hu₀_in : ∀ t ∈ Set.Icc (-1 : ℝ) b_time, ((fp₀, w₀, (0 : ℝ)), u₀_curve t) ∈ D_ode := by
    intro t _
    exact ⟨⟨hfp₀_mem₁, hw₀_mem₁, Metric.mem_ball_self hr_μ₁⟩, trivial, Metric.mem_ball_self hr_r₁⟩
  have hu₀_ode : ∀ t ∈ Set.Icc (-1 : ℝ) b_time,
      HasDerivAt u₀_curve (polarRHS ((fp₀, w₀, 0), u₀_curve t)) t := by
    intro t _
    have h0 : HasDerivAt u₀_curve (1, 0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
    convert h0 using 2
    simp [u₀_curve]
  obtain ⟨sol⟩ := exists_parametricODESolution ha_neg.le hb_pos.le hD_open hrhs_cd
    hu₀_in rfl fun t ht => (hu₀_ode t ht).hasDerivWithinAt
  obtain ⟨W_p, hW_p_open, hW_p_mem, hsol_cd, hsol_joint_cd⟩ :=
    parametricODESolution_joint_contDiffOn ha_neg hb_pos hD_open hrhs_cd
      hu₀_in rfl (fun t ht => (hu₀_ode t ht).hasDerivWithinAt) sol
  have hmem_prod : (fp₀, w₀, (0 : ℝ)) ∈ (U_fp₁ ×ˢ U_w₁ ×ˢ Metric.ball 0 r_μ₁) ∧
      ((0 : ℝ), (0 : ℝ)) ∈ (Set.univ ×ˢ Metric.ball 0 r_r₁) :=
    ⟨⟨hfp₀_mem₁, hw₀_mem₁, Metric.mem_ball_self hr_μ₁⟩, trivial, Metric.mem_ball_self hr_r₁⟩
  have hW_int : W_p ∩ D_ode ∩
      {p : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) | ∀ t, (p.1, sol.solMap p t) ∈ D_ode} ∩
      {p : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) | ∀ (ha : (-1 : ℝ) ≤ 0) (hb : 0 ≤ b_time),
        sol.solMap p ⟨0, ha, hb⟩ = p.2} ∩
      {p : (FParam × (ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) | ∀ (hab : (-1 : ℝ) ≤ b_time) t,
        HasDerivWithinAt (fun s => sol.solMap p (clampIcc (-1) b_time hab s))
          (polarRHS (p.1, sol.solMap p t)) (Set.Icc (-1) b_time) ↑t} ∈
      𝓝 ((fp₀, w₀, (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
      ((hW_p_open.inter hD_open).mem_nhds ⟨hW_p_mem, hmem_prod⟩)
      sol.solMap_mem) sol.solMap_zero) sol.solMap_derivWithin
  rw [nhds_prod_eq] at hW_int
  obtain ⟨S₁, hS₁_nhds, S₂, hS₂_nhds, hS_sub⟩ := Filter.mem_prod_iff.1 hW_int
  rw [nhds_prod_eq] at hS₁_nhds
  obtain ⟨U_fp₂, hU_fp₂_nhds, S_wμ, hS_wμ_nhds, hS₁_sub⟩ := Filter.mem_prod_iff.1 hS₁_nhds
  rw [nhds_prod_eq] at hS_wμ_nhds
  obtain ⟨U_w₂, hU_w₂_nhds, S_μ, hS_μ_nhds, hSwμ_sub⟩ := Filter.mem_prod_iff.1 hS_wμ_nhds
  obtain ⟨U_fp, hU_fp_sub', hU_fp_open, hfp₀_mem⟩ := mem_nhds_iff.1 hU_fp₂_nhds
  obtain ⟨U_w, hU_w_sub', hU_w_open, hw₀_mem⟩ := mem_nhds_iff.1 hU_w₂_nhds
  obtain ⟨r_μ₂, hr_μ₂, hS_μ_sub⟩ := Metric.mem_nhds_iff.1 hS_μ_nhds
  obtain ⟨r_u₂, hr_u₂, hS₂_sub⟩ := Metric.mem_nhds_iff.1 hS₂_nhds
  have hHctr_neg : 0 < -wellHctr b₀ c₀ s c := neg_pos.2 (wellHctr_neg hval hs havail)
  let r_u : ℝ := min r_u₂ (Real.sqrt (-wellHctr b₀ c₀ s c) / 2)
  have hr_u : 0 < r_u := by positivity
  let r_μ : ℝ := min r_μ₁ r_μ₂
  have hr_μ : 0 < r_μ := lt_min hr_μ₁ hr_μ₂
  have hu_sq_lt : ∀ u ∈ Metric.ball (0 : ℝ) r_u, u ^ 2 < -wellHctr b₀ c₀ s c := fun u hu => by
    have hu_abs : |u| < Real.sqrt (-wellHctr b₀ c₀ s c) / 2 :=
      (by simpa [Real.dist_eq] using hu : |u| < r_u).trans_le (min_le_right _ _)
    have h1 : |u| < Real.sqrt (-wellHctr b₀ c₀ s c) := by linarith [Real.sqrt_pos.2 hHctr_neg]
    calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      _ < (Real.sqrt (-wellHctr b₀ c₀ s c)) ^ 2 := pow_lt_pow_left₀ h1 (abs_nonneg u) (by norm_num)
      _ = -wellHctr b₀ c₀ s c := Real.sq_sqrt hHctr_neg.le
  have hparam_mem : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball (0 : ℝ) r_μ, ∀ u ∈ Metric.ball (0 : ℝ) r_u,
      ((fp, w, μ), ((0 : ℝ), u)) ∈ W_p ∧
      ((fp, w, μ), ((0 : ℝ), u)) ∈ D_ode ∧
      (∀ t, ((fp, w, μ), sol.solMap ((fp, w, μ), ((0 : ℝ), u)) t) ∈ D_ode) ∧
      sol.solMap ((fp, w, μ), ((0 : ℝ), u)) ⟨0, ha_neg.le, hb_pos.le⟩ = ((0 : ℝ), u) ∧
      (∀ (hab : (-1 : ℝ) ≤ b_time) t,
        HasDerivWithinAt (fun s => sol.solMap ((fp, w, μ), ((0 : ℝ), u)) (clampIcc (-1) b_time hab s))
          (polarRHS ((fp, w, μ), sol.solMap ((fp, w, μ), ((0 : ℝ), u)) t)) (Set.Icc (-1) b_time) ↑t) := by
    intro fp hfp w hw μ hμ u hu
    have hmem := hS_sub (Set.mk_mem_prod
      (hS₁_sub (Set.mk_mem_prod (hU_fp_sub' hfp)
        (hSwμ_sub (Set.mk_mem_prod (hU_w_sub' hw)
          (hS_μ_sub (Metric.ball_subset_ball (min_le_right _ _) hμ))))))
      (show ((0 : ℝ), u) ∈ S₂ from hS₂_sub (Metric.mem_ball.2 (by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact (Metric.mem_ball.1 hu).trans_le (min_le_left _ _)))))
    exact ⟨hmem.1.1.1.1, hmem.1.1.1.2, hmem.1.1.2, hmem.1.2 ha_neg.le hb_pos.le, hmem.2⟩
  have hU_fp_sub : U_fp ⊆ U_fp₁ := fun fp hfp => by
    exact (hparam_mem fp hfp w₀ hw₀_mem 0 (Metric.mem_ball_self hr_μ) 0 (Metric.mem_ball_self hr_u)).2.1.1.1
  have hU_w_sub : U_w ⊆ U_w₁ := fun w hw => by
    exact (hparam_mem fp₀ hfp₀_mem w hw 0 (Metric.mem_ball_self hr_μ) 0 (Metric.mem_ball_self hr_u)).2.1.1.2.1
  -- Define `P_ctr`, `T_ctr`
  let h2pi_mem : (2 * Real.pi) ∈ Set.Icc (-1 : ℝ) b_time :=
    ⟨by linarith [Real.pi_pos], by dsimp [b_time]; linarith⟩
  let P_ctr : (FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ → ℝ := fun q =>
    (sol.solMap ((q.1.1, q.1.2, q.2.1), (0, q.2.2)) ⟨2 * Real.pi, h2pi_mem⟩).2
  let U_q : Set ((FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ) :=
    (U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball 0 r_u)
  have hUq_open : IsOpen U_q :=
    IsOpen.prod (IsOpen.prod hU_fp_open hU_w_open) (IsOpen.prod Metric.isOpen_ball Metric.isOpen_ball)
  have harg_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : (FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ => ((q.1.1, q.1.2, q.2.1), ((0 : ℝ), q.2.2))) U_q :=
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd.fst)).prodMk
      (contDiff_const.prodMk contDiff_snd.snd) |>.contDiffOn
  have hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) P_ctr U_q := by
    have hjoint := hsol_joint_cd.comp ((contDiffOn_const (c := (2 * Real.pi : ℝ))).prodMk harg_cd) fun q hq =>
      ⟨⟨by linarith [Real.pi_pos], by dsimp [b_time]; linarith⟩,
        (hparam_mem q.1.1 hq.1.1 q.1.2 hq.1.2 q.2.1 hq.2.1 q.2.2 hq.2.2).1⟩
    have hclamp : clampIcc (-1 : ℝ) b_time (ha_neg.le.trans hb_pos.le) (2 * Real.pi) =
        ⟨2 * Real.pi, h2pi_mem⟩ := Set.projIcc_of_mem _ h2pi_mem
    have heq_P : (fun q => (sol.solMap ((q.1.1, q.1.2, q.2.1), (0, q.2.2))
        (clampIcc (-1 : ℝ) b_time (ha_neg.le.trans hb_pos.le) (2 * Real.pi))).2) = P_ctr := by
      ext q; dsimp [P_ctr]; rw [hclamp]
    exact heq_P ▸ hjoint.snd
  -- Smoothness of `T_ctr` via `ContDiffOn.parametric_integral` on `Ioc 0 (2*π) ⊆ Icc 0 (2*π)`
  let T_kern : ((FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ) → ℝ → ℝ := fun q θ =>
    (Θ_den ((q.1.1, q.1.2, q.2.1),
      sol.solMap ((q.1.1, q.1.2, q.2.1), (0, q.2.2)) (clampIcc (-1) b_time (ha_neg.le.trans hb_pos.le) θ)))⁻¹
  let T_ctr : (FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ → ℝ := fun q =>
    ∫ θ in (0 : ℝ)..(2 * Real.pi), T_kern q θ
  have hsol_in_D : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball (0 : ℝ) r_μ, ∀ u ∈ Metric.ball (0 : ℝ) r_u,
      ∀ θ : Set.Icc (-1 : ℝ) b_time, ((fp, w, μ), sol.solMap ((fp, w, μ), (0, u)) θ) ∈ D_ode :=
    fun fp hfp w hw μ hμ u hu θ => (hparam_mem fp hfp w hw μ hμ u hu).2.2.1 θ
  have hT_kern_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry T_kern) (U_q ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    have hjoint_state : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ((FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ) × ℝ =>
          ((p.1.1.1, p.1.1.2, p.1.2.1),
            sol.solMap ((p.1.1.1, p.1.1.2, p.1.2.1), (0, p.1.2.2))
              (clampIcc (-1) b_time (ha_neg.le.trans hb_pos.le) p.2)))
        (U_q ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      have hpar : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : ((FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ) × ℝ => (p.1.1.1, p.1.1.2, p.1.2.1))
          (U_q ×ˢ Set.Icc 0 (2 * Real.pi)) :=
        (contDiff_fst.fst.fst.prodMk (contDiff_fst.fst.snd.prodMk contDiff_fst.snd.fst)).contDiffOn
      have harg_s : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : ((FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ) × ℝ =>
            (p.2, ((p.1.1.1, p.1.1.2, p.1.2.1), ((0 : ℝ), p.1.2.2))))
          (U_q ×ˢ Set.Icc 0 (2 * Real.pi)) :=
        contDiffOn_snd.prodMk (harg_cd.comp contDiffOn_fst fun _ hp => hp.1)
      have hsol_p := hsol_joint_cd.comp harg_s fun p hp =>
        ⟨⟨by linarith [hp.2.1], by dsimp [b_time]; linarith [hp.2.2]⟩,
          (hparam_mem p.1.1.1 hp.1.1.1 p.1.1.2 hp.1.1.2 p.1.2.1 hp.1.2.1 p.1.2.2 hp.1.2.2).1⟩
      exact hpar.prodMk hsol_p
    have hΘ_comp : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ((FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ) × ℝ =>
          Θ_den ((p.1.1.1, p.1.1.2, p.1.2.1),
            sol.solMap ((p.1.1.1, p.1.1.2, p.1.2.1), (0, p.1.2.2))
              (clampIcc (-1) b_time (ha_neg.le.trans hb_pos.le) p.2)))
        (U_q ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      refine hden_cd.comp (f := fun p : ((FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ) × ℝ =>
          ((p.1.1.1, p.1.1.2, p.1.2.1),
            sol.solMap ((p.1.1.1, p.1.1.2, p.1.2.1), (0, p.1.2.2))
              (clampIcc (-1) b_time (ha_neg.le.trans hb_pos.le) p.2))) hjoint_state fun p hp =>
        hsol_in_D p.1.1.1 hp.1.1.1 p.1.1.2 hp.1.1.2 p.1.2.1 hp.1.2.1 p.1.2.2 hp.1.2.2 _
    refine hΘ_comp.inv fun p hp =>
      hΘ_ne _ (hsol_in_D p.1.1.1 hp.1.1.1 p.1.1.2 hp.1.1.2 p.1.2.1 hp.1.2.1 p.1.2.2 hp.1.2.2 _)
  have hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_ctr U_q := by
    have heq_set : (fun q => T_ctr q) = fun q => ∫ θ in Set.Ioc 0 (2 * Real.pi), T_kern q θ := by
      ext q
      exact intervalIntegral.integral_of_le (by positivity)
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun q => T_ctr q) U_q
    rw [heq_set]
    exact ContDiffOn.parametric_integral hUq_open isCompact_Icc Ioc_subset_Icc_self hT_kern_cd
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  -- Establish ODE properties of `sol_θ` and reparameterize `w_sol` for every `q ∈ U_q`
  have h_ode_props : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball (0 : ℝ) r_μ, ∀ u ∈ Metric.ball (0 : ℝ) r_u,
      let q := ((fp, w), μ, u)
      let sol_θ : ℝ → ℝ × ℝ := fun θ =>
        if hθ : θ ∈ Set.Icc (-1 : ℝ) b_time then sol.solMap ((fp, w, μ), (0, u)) ⟨θ, hθ⟩ else (0, 0)
      (∀ θ ∈ Set.Icc (-1 : ℝ) b_time, (sol_θ θ).1 = θ) ∧
      (∀ θ ∈ Set.Icc 0 (2 * Real.pi),
        (sol_θ θ).2 = u * Real.exp (∫ φ in (0 : ℝ)..θ, R_fac ((fp, w, μ), sol_θ φ) / Θ_den ((fp, w, μ), sol_θ φ))) ∧
      (∃ (w_sol : ℝ → ℝ × ℝ) (τ τ' : ℝ → ℝ),
        0 < T_ctr q ∧
        (∀ t ∈ Set.Icc 0 (T_ctr q),
          HasDerivAt w_sol (lienardRHS ((fp, w, μ), w_sol t)) t ∧ 0 < (w_sol t).1) ∧
        w_sol 0 = (e_ctr fp, u) ∧
        w_sol (T_ctr q) = (e_ctr fp, P_ctr q) ∧
        (u ≠ 0 → ∀ t ∈ Set.Ioo 0 (T_ctr q), (w_sol t).1 = e_ctr fp → u * (w_sol t).2 < 0) ∧
        StrictMono τ ∧ τ 0 = 0 ∧ τ (2 * Real.pi) = T_ctr q ∧ Continuous τ' ∧ (∀ θ : ℝ, HasDerivAt τ (τ' θ) θ) ∧
        (∀ θ ∈ Set.Icc 0 (2 * Real.pi), τ' θ = (Θ_den ((fp, w, μ), sol_θ θ))⁻¹) ∧
        (∀ θ ∈ Set.Icc 0 (2 * Real.pi),
          w_sol (τ θ) =
            (e_ctr fp + ((sol_θ θ).2 / ω fp) * Real.sin θ, (sol_θ θ).2 * Real.cos θ))) := by
    intro fp hfp w hw μ hμ u hu
    have hω_pos : 0 < ω fp := by linarith [(he_prop fp (hU_fp_sub hfp)).2.2.1]
    exact polar_ode_reparam ha_neg (by dsimp [b_time]; linarith [Real.pi_pos])
      hω₀_pos hω_pos (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hden_cd.continuousOn hfac_cd.continuousOn
      (fun q hq => hden_lb q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 hq.1.1 hq.1.2.1 hq.1.2.2 hq.2.2)
      (fun θ r hD => hF_exp fp (hU_fp_sub hfp) θ r hD.2.2)
      (hsol_in_D fp hfp w hw μ hμ u hu)
      (hparam_mem fp hfp w hw μ hμ u hu).2.2.2.1
      (hparam_mem fp hfp w hw μ hμ u hu).2.2.2.2 rfl rfl
  -- `P_ctr ((fp, w), μ, 0) = 0`
  have hP_zero_u : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball (0 : ℝ) r_μ,
      P_ctr ((fp, w), μ, 0) = 0 := fun fp hfp w hw μ hμ => by
    obtain ⟨_, hr_exp, _⟩ := h_ode_props fp hfp w hw μ hμ 0 (Metric.mem_ball_self hr_u)
    have h2 := hr_exp (2 * Real.pi) ⟨by positivity, le_rfl⟩
    rw [zero_mul] at h2
    dsimp only at h2
    rw [dif_pos h2pi_mem] at h2
    exact h2
  -- `P_ctr ((fp, w), 0, u) = u`
  have hP_zero_μ : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ u ∈ Metric.ball (0 : ℝ) r_u,
      P_ctr ((fp, w), 0, u) = u := by
    intro fp hfp w hw u hu
    obtain ⟨_, hr_exp, ⟨w_sol, _, _, hT_pos, hw_ode, hw_0, hw_T, _⟩⟩ :=
      h_ode_props fp hfp w hw 0 (Metric.mem_ball_self hr_μ) u hu
    have hid := lienard_energy_identity hT_pos.le (fun t ht => (hw_ode t ht).2)
      (fun t ht => (hw_ode t ht).1) (by rw [hw_0, hw_T])
    have hid' : (w_sol (T_ctr ((fp, w), 0, u))).2 ^ 2 / 2 - (w_sol 0).2 ^ 2 / 2 =
        0 * ∫ t in (0 : ℝ)..(T_ctr ((fp, w), 0, u)), G_fam (fp 0) w 1 (w_sol t).1 * (w_sol t).2 ^ 2 := hid
    rw [hw_0, hw_T, zero_mul] at hid'
    have hsq : P_ctr ((fp, w), 0, u) ^ 2 = u ^ 2 := by linarith
    obtain ⟨E, hr2pi⟩ : ∃ E : ℝ, P_ctr ((fp, w), 0, u) = u * Real.exp E := by
      have h := hr_exp (2 * Real.pi) ⟨by positivity, le_rfl⟩
      dsimp only at h
      rw [dif_pos h2pi_mem] at h
      exact ⟨_, h⟩
    rcases eq_or_ne u 0 with rfl | hu_ne
    · exact hP_zero_u fp hfp w hw 0 (Metric.mem_ball_self hr_μ)
    · have hsign : 0 < u * P_ctr ((fp, w), 0, u) := by
        rw [hr2pi]
        calc 0 < u * u * Real.exp E := mul_pos (mul_self_pos.2 hu_ne) (Real.exp_pos _)
          _ = u * (u * Real.exp E) := by ring
      have hfac : (P_ctr ((fp, w), 0, u) - u) * (P_ctr ((fp, w), 0, u) + u) = 0 := by linarith [hsq]
      rcases mul_eq_zero.1 hfac with hsub | hadd
      · linarith
      · exfalso
        have hp_neg_u : P_ctr ((fp, w), 0, u) = -u := by linarith
        rw [hp_neg_u] at hsign
        nlinarith [mul_self_pos.2 hu_ne]
  -- Apply `hadamard_double_div` to `P_ctr - u`
  let Φ : (FParam × (ℝ × ℝ × ℝ)) × ℝ × ℝ → ℝ := fun q => P_ctr q - q.2.2
  have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_q := hP_cd.sub contDiffOn_snd.snd
  obtain ⟨Q_ctr, hQ_cd, hPQ_eq, _⟩ := hadamard_double_div (hU_fp_open.prod hU_w_open) hr_μ hr_u Φ hΦ_cd
    (fun ⟨fp, w⟩ ⟨hfp, hw⟩ u hu => by dsimp [Φ]; rw [hP_zero_μ fp hfp w hw u hu, sub_self])
    (fun ⟨fp, w⟩ ⟨hfp, hw⟩ μ hμ => by dsimp [Φ]; rw [hP_zero_u fp hfp w hw μ hμ, sub_zero])
  -- Prove `Q_ctr ((fp₀, w), 0, u)` formula
  have hfp₀_k : fp₀ 0 = 2 := by
    dsimp [fp₀, baseFParam]; split_ifs <;> rfl
  have hQ0_formula : ∀ w ∈ U_w, ∀ u ∈ Metric.ball (0 : ℝ) r_u,
      Q_ctr ((fp₀, w), 0, u) =
        Real.sqrt (wellPlim b₀ c₀ s c / wellCp b₀ c₀ s c) *
          K_norm (wellLam b₀ c₀ s c) 0 (u ^ 2 / wellCp b₀ c₀ s c) *
          mRatio b₀ c₀ s c w.1 w.2.1 w.2.2 (wellHctr b₀ c₀ s c + u ^ 2) := by
    have hQ0_ne : ∀ w ∈ U_w, ∀ u ∈ Metric.ball (0 : ℝ) r_u, u ≠ 0 →
        Q_ctr ((fp₀, w), 0, u) =
          Real.sqrt (wellPlim b₀ c₀ s c / wellCp b₀ c₀ s c) *
            K_norm (wellLam b₀ c₀ s c) 0 (u ^ 2 / wellCp b₀ c₀ s c) *
            mRatio b₀ c₀ s c w.1 w.2.1 w.2.2 (wellHctr b₀ c₀ s c + u ^ 2) := by
      intro w hw u hu hu_ne
      let sol_θ_μ : ℝ → ℝ → ℝ × ℝ := fun μ θ =>
        if hθ : θ ∈ Set.Icc (-1 : ℝ) b_time then sol.solMap ((fp₀, w, μ), (0, u)) ⟨θ, hθ⟩ else (0, 0)
      let K_μθ := Metric.closedBall (0 : ℝ) (r_μ / 2) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
      have hLHS_tend : Tendsto (fun μ => u * Q_ctr ((fp₀, w), μ, u) * ((P_ctr ((fp₀, w), μ, u) + u) / 2))
          (𝓝[≠] (0 : ℝ)) (𝓝 (u ^ 2 * Q_ctr ((fp₀, w), 0, u))) := by
        have hQc : ContinuousAt (fun μ => Q_ctr ((fp₀, w), μ, u)) 0 :=
          (hQ_cd.continuousOn.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
            fun μ hμ => by change ((fp₀, w), μ, u) ∈ U_q; exact ⟨⟨hfp₀_mem, hw⟩, hμ, hu⟩).continuousAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_μ))
        have hPc : ContinuousAt (fun μ => P_ctr ((fp₀, w), μ, u)) 0 :=
          (hP_cd.continuousOn.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
            fun μ hμ => by change ((fp₀, w), μ, u) ∈ U_q; exact ⟨⟨hfp₀_mem, hw⟩, hμ, hu⟩).continuousAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_μ))
        have hlim := (((continuousAt_const (y := u)).mul hQc).mul
          ((hPc.add (continuousAt_const (y := u))).div_const 2)).tendsto
        have hlim' : Tendsto (fun μ => u * Q_ctr ((fp₀, w), μ, u) * ((P_ctr ((fp₀, w), μ, u) + u) / 2))
            (𝓝 (0 : ℝ)) (𝓝 (u ^ 2 * Q_ctr ((fp₀, w), 0, u))) := by
          convert hlim using 2
          simp [hP_zero_μ fp₀ hfp₀_mem w hw u hu]; ring
        exact hlim'.mono_left nhdsWithin_le_nhds
      have hjoint_sub : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ => ((fp₀, w, p.1),
            sol.solMap ((fp₀, w, p.1), (0, u)) (clampIcc (-1) b_time (ha_neg.le.trans hb_pos.le) p.2))) K_μθ := by
        have hpar_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (fp₀, w, p.1)) K_μθ :=
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_fst)).contDiffOn
        have harg_s : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p : ℝ × ℝ => (p.2, ((fp₀, w, p.1), ((0 : ℝ), u)))) K_μθ :=
          (contDiff_snd.prodMk ((contDiff_const.prodMk (contDiff_const.prodMk contDiff_fst)).prodMk contDiff_const)).contDiffOn
        have hsol_p := hsol_joint_cd.comp harg_s fun p hp =>
          ⟨⟨by linarith [hp.2.1], by dsimp [b_time]; linarith [hp.2.2]⟩,
            (hparam_mem fp₀ hfp₀_mem w hw p.1
              (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hp.1).trans_lt (half_lt_self hr_μ))) u hu).1⟩
        exact hpar_cd.prodMk hsol_p
      have hsol_in_K : ∀ p ∈ K_μθ,
          ((fp₀, w, p.1), sol.solMap ((fp₀, w, p.1), (0, u))
            (clampIcc (-1) b_time (ha_neg.le.trans hb_pos.le) p.2)) ∈ D_ode := fun p hp =>
        hsol_in_D fp₀ hfp₀_mem w hw p.1
          (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hp.1).trans_lt (half_lt_self hr_μ))) u hu _
      have hΘ_cont := hden_cd.continuousOn.comp hjoint_sub.continuousOn hsol_in_K
      have hr_cont : ContinuousOn (fun p : ℝ × ℝ =>
          (sol.solMap ((fp₀, w, p.1), (0, u))
            (clampIcc (-1) b_time (ha_neg.le.trans hb_pos.le) p.2)).2) K_μθ :=
        hjoint_sub.continuousOn.snd.snd
      have hz_pos : ∀ p ∈ K_μθ,
          0 < e_ctr fp₀ + ((sol.solMap ((fp₀, w, p.1), (0, u))
            (clampIcc (-1) b_time (ha_neg.le.trans hb_pos.le) p.2)).2 / ω fp₀) * Real.sin p.2 := fun p hp => by
        have hd := hsol_in_K p hp
        have hθ_mem : p.2 ∈ Set.Icc (-1 : ℝ) b_time := ⟨by linarith [hp.2.1], by dsimp [b_time]; linarith [hp.2.2]⟩
        have hμ_b : p.1 ∈ Metric.ball (0 : ℝ) r_μ :=
          Metric.mem_ball.2 ((Metric.mem_closedBall.1 hp.1).trans_lt (half_lt_self hr_μ))
        have hc : clampIcc (-1 : ℝ) b_time (ha_neg.le.trans hb_pos.le) p.2 = ⟨p.2, hθ_mem⟩ :=
          Set.projIcc_of_mem _ hθ_mem
        rw [hc] at hd ⊢
        exact (hF_exp fp₀ (hU_fp_sub hfp₀_mem) p.2 _ hd.2.2).1
      have hRHS_tend := polar_integral_tendsto hr_μ w (e_ctr fp₀) (ω fp₀) hω₀_pos.ne'
        (fun μ θ => (sol.solMap ((fp₀, w, μ), (0, u)) (clampIcc (-1) b_time (ha_neg.le.trans hb_pos.le) θ)).2)
        (fun μ θ => Θ_den ((fp₀, w, μ), sol.solMap ((fp₀, w, μ), (0, u))
          (clampIcc (-1) b_time (ha_neg.le.trans hb_pos.le) θ)))
        hΘ_cont (fun p hp => hΘ_ne _ (hsol_in_K p hp)) hr_cont hz_pos
      have h_eq_ev : (fun μ => u * Q_ctr ((fp₀, w), μ, u) * ((P_ctr ((fp₀, w), μ, u) + u) / 2)) =ᶠ[𝓝[≠] (0 : ℝ)]
          (fun μ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
            let r_val := (sol.solMap ((fp₀, w, μ), (0, u))
              (clampIcc (-1) b_time (ha_neg.le.trans hb_pos.le) θ)).2
            G_fam 2 w 1 (e_ctr fp₀ + (r_val / ω fp₀) * Real.sin θ) * (r_val * Real.cos θ) ^ 2 *
              (Θ_den ((fp₀, w, μ), sol.solMap ((fp₀, w, μ), (0, u))
                (clampIcc (-1) b_time (ha_neg.le.trans hb_pos.le) θ)))⁻¹) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr_μ)] with μ hμ_ne hμ_b
        obtain ⟨_, _, ⟨w_sol, τ, τ', _hT_pos, _hw_ode, _hw_0, _hw_T, _hw_cross,
          _hτ_mono, hτ_0, hτ_2pi, hτ'_cont, hτ_der, hτ'_eq, hw_τ⟩⟩ := h_ode_props fp₀ hfp₀_mem w hw μ hμ_b u hu
        have hid := lienard_energy_identity _hT_pos.le (fun t ht => (_hw_ode t ht).2)
          (fun t ht => (_hw_ode t ht).1) (by rw [_hw_0, _hw_T])
        have hid' : P_ctr ((fp₀, w), μ, u) ^ 2 / 2 - u ^ 2 / 2 =
            μ * ∫ t in (0 : ℝ)..(T_ctr ((fp₀, w), μ, u)), G_fam 2 w 1 (w_sol t).1 * (w_sol t).2 ^ 2 := by
          rw [_hw_0, _hw_T, hfp₀_k] at hid
          exact hid
        have hLHS_id : P_ctr ((fp₀, w), μ, u) ^ 2 / 2 - u ^ 2 / 2 =
            μ * (u * Q_ctr ((fp₀, w), μ, u) * ((P_ctr ((fp₀, w), μ, u) + u) / 2)) := by
          have hpq := hPQ_eq (fp₀, w) ⟨hfp₀_mem, hw⟩ μ hμ_b u hu
          dsimp [Φ] at hpq
          calc P_ctr ((fp₀, w), μ, u) ^ 2 / 2 - u ^ 2 / 2
              = (P_ctr ((fp₀, w), μ, u) - u) * ((P_ctr ((fp₀, w), μ, u) + u) / 2) := by ring
            _ = (μ * u * Q_ctr ((fp₀, w), μ, u)) * ((P_ctr ((fp₀, w), μ, u) + u) / 2) := by rw [hpq]
            _ = _ := by ring
        have h_int_eq_μ := mul_left_cancel₀ hμ_ne (hid'.symm.trans hLHS_id)
        have hg_cont : ContinuousOn (fun t => G_fam 2 w 1 (w_sol t).1 * (w_sol t).2 ^ 2)
            (τ '' Set.uIcc 0 (2 * Real.pi)) := by
          refine ContinuousOn.mono (s := Set.Icc 0 (T_ctr ((fp₀, w), μ, u))) ?_ ?_
          · have hw_cont : ContinuousOn w_sol (Set.Icc 0 (T_ctr ((fp₀, w), μ, u))) := fun t ht =>
              (_hw_ode t ht).1.continuousAt.continuousWithinAt
            have hrp : ContinuousOn (fun t => (w_sol t).1 ^ (2 : ℝ)) (Set.Icc 0 (T_ctr ((fp₀, w), μ, u))) :=
              hw_cont.fst.rpow_const fun t ht => Or.inl (_hw_ode t ht).2.ne'
            change ContinuousOn (fun t => (1 * (w.1 + w.2.1 * (w_sol t).1 ^ (2 : ℝ) +
                w.2.2 / (w_sol t).1 ^ (2 : ℝ))) * (w_sol t).2 ^ 2)
              (Set.Icc 0 (T_ctr ((fp₀, w), μ, u)))
            exact (continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul hrp)).add
              (continuousOn_const.div hrp fun t ht =>
                (Real.rpow_pos_of_pos (_hw_ode t ht).2 _).ne'))).mul (hw_cont.snd.pow 2)
          · rintro _ ⟨θ, hθ, rfl⟩; rw [Set.uIcc_of_le (by positivity)] at hθ
            exact ⟨hτ_0 ▸ _hτ_mono.monotone hθ.1, hτ_2pi ▸ _hτ_mono.monotone hθ.2⟩
        have hch := intervalIntegral.integral_comp_mul_deriv'
          (a := (0 : ℝ)) (b := 2 * Real.pi) (f := τ) (f' := τ')
          (g := fun t => G_fam 2 w 1 (w_sol t).1 * (w_sol t).2 ^ 2)
          (fun θ _ => hτ_der θ) hτ'_cont.continuousOn hg_cont
        rw [hτ_0, hτ_2pi] at hch
        rw [← h_int_eq_μ, ← hch]
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le (by positivity)] at hθ
        have hθ_mem : θ ∈ Set.Icc (-1 : ℝ) b_time := ⟨by linarith [hθ.1], by dsimp [b_time]; linarith [hθ.2]⟩
        have hc : clampIcc (-1 : ℝ) b_time (ha_neg.le.trans hb_pos.le) θ = ⟨θ, hθ_mem⟩ :=
          Set.projIcc_of_mem _ hθ_mem
        dsimp only [Function.comp_def]
        rw [hw_τ θ hθ, hτ'_eq θ hθ, hc]; dsimp [sol_θ_μ]; rw [dif_pos hθ_mem]
      have h_int0_eq := tendsto_nhds_unique (hLHS_tend.congr' h_eq_ev) hRHS_tend
      obtain ⟨_, _, ⟨w_sol0, τ₀, τ₀', hT0_pos, hw0_ode, hw0_0, hw0_T, hw0_cross,
        hτ0_mono, hτ0_0, hτ0_2pi, hτ0'_cont, hτ0_der, hτ0'_eq, hw0_τ⟩⟩ :=
        h_ode_props fp₀ hfp₀_mem w hw 0 (Metric.mem_ball_self hr_μ) u hu
      have h_mel0_eq : u ^ 2 * Q_ctr ((fp₀, w), 0, u) =
          ∫ t in (0 : ℝ)..(T_ctr ((fp₀, w), 0, u)), G_fam 2 w 1 (w_sol0 t).1 * (w_sol0 t).2 ^ 2 := by
        rw [h_int0_eq]
        have hg_cont : ContinuousOn (fun t => G_fam 2 w 1 (w_sol0 t).1 * (w_sol0 t).2 ^ 2)
            (τ₀ '' Set.uIcc 0 (2 * Real.pi)) := by
          refine ContinuousOn.mono (s := Set.Icc 0 (T_ctr ((fp₀, w), 0, u))) ?_ ?_
          · have hw_cont : ContinuousOn w_sol0 (Set.Icc 0 (T_ctr ((fp₀, w), 0, u))) := fun t ht =>
              (hw0_ode t ht).1.continuousAt.continuousWithinAt
            have hrp : ContinuousOn (fun t => (w_sol0 t).1 ^ (2 : ℝ)) (Set.Icc 0 (T_ctr ((fp₀, w), 0, u))) :=
              hw_cont.fst.rpow_const fun t ht => Or.inl (hw0_ode t ht).2.ne'
            change ContinuousOn (fun t => (1 * (w.1 + w.2.1 * (w_sol0 t).1 ^ (2 : ℝ) +
                w.2.2 / (w_sol0 t).1 ^ (2 : ℝ))) * (w_sol0 t).2 ^ 2)
              (Set.Icc 0 (T_ctr ((fp₀, w), 0, u)))
            exact (continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul hrp)).add
              (continuousOn_const.div hrp fun t ht =>
                (Real.rpow_pos_of_pos (hw0_ode t ht).2 _).ne'))).mul (hw_cont.snd.pow 2)
          · rintro _ ⟨θ, hθ, rfl⟩; rw [Set.uIcc_of_le (by positivity)] at hθ
            exact ⟨hτ0_0 ▸ hτ0_mono.monotone hθ.1, hτ0_2pi ▸ hτ0_mono.monotone hθ.2⟩
        have hch := intervalIntegral.integral_comp_mul_deriv'
          (a := (0 : ℝ)) (b := 2 * Real.pi) (f := τ₀) (f' := τ₀')
          (g := fun t => G_fam 2 w 1 (w_sol0 t).1 * (w_sol0 t).2 ^ 2)
          (fun θ _ => hτ0_der θ) hτ0'_cont.continuousOn hg_cont
        rw [hτ0_0, hτ0_2pi] at hch
        rw [← hch]
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le (by positivity)] at hθ
        have hθ_mem : θ ∈ Set.Icc (-1 : ℝ) b_time := ⟨by linarith [hθ.1], by dsimp [b_time]; linarith [hθ.2]⟩
        have hc : clampIcc (-1 : ℝ) b_time (ha_neg.le.trans hb_pos.le) θ = ⟨θ, hθ_mem⟩ :=
          Set.projIcc_of_mem _ hθ_mem
        dsimp only [Function.comp_def]
        rw [hw0_τ θ hθ, hτ0'_eq θ hθ, hc]; dsimp [sol_θ_μ]; rw [dif_pos hθ_mem]
      obtain ⟨γ, T₀, hT₀_pos, _hγ_cd, hγ_0, hγ_per, hγ_pos, hγ_ode, hγ_cross, _hγ_eng, hγ_mel⟩ :=
        conservative_lienard_periodic_curve hval hs havail (abs_pos.2 hu_ne) ((sq_abs u).symm ▸ hu_sq_lt u hu)
      have h_mel_cons := polar_mu_zero_conservative_match (r_θ0 := fun θ => (sol_θ_μ 0 θ).2)
        hs w hu_ne hω₀_pos hT0_pos hT₀_pos
        (fun t ht => ⟨by simpa [lienardRHS, G_fam] using (hw0_ode t ht).1, (hw0_ode t ht).2⟩)
        (by rw [← he₀_eq]; exact hw0_0)
        (by rw [← he₀_eq, hw0_T, hP_zero_μ fp₀ hfp₀_mem w hw u hu])
        (fun t ht hz => hw0_cross hu_ne t ht (by rw [he₀_eq]; exact hz))
        hτ0_mono hτ0_0 hτ0_2pi (continuous_iff_continuousAt.2 fun θ => (hτ0_der θ).continuousAt)
        (fun θ hθ => by rw [← he₀_eq]; exact hw0_τ θ hθ)
        hγ_0 hγ_per hγ_pos hγ_ode hγ_cross
      have hmul_eq : u ^ 2 * Q_ctr ((fp₀, w), 0, u) =
          u ^ 2 * (Real.sqrt (wellPlim b₀ c₀ s c / wellCp b₀ c₀ s c) *
            K_norm (wellLam b₀ c₀ s c) 0 (u ^ 2 / wellCp b₀ c₀ s c) *
            mRatio b₀ c₀ s c w.1 w.2.1 w.2.2 (wellHctr b₀ c₀ s c + u ^ 2)) := by
        calc u ^ 2 * Q_ctr ((fp₀, w), 0, u)
            = ∫ t in (0 : ℝ)..T₀, G_fam 2 w 1 (γ t).1 * (γ t).2 ^ 2 := h_mel0_eq.trans h_mel_cons
          _ = |u| ^ 2 * Real.sqrt (wellPlim b₀ c₀ s c / wellCp b₀ c₀ s c) *
                K_norm (wellLam b₀ c₀ s c) 0 (|u| ^ 2 / wellCp b₀ c₀ s c) *
                mRatio b₀ c₀ s c w.1 w.2.1 w.2.2 (wellHctr b₀ c₀ s c + |u| ^ 2) := hγ_mel w
          _ = _ := by rw [sq_abs u]; ring
      exact mul_left_cancel₀ (pow_ne_zero 2 hu_ne) hmul_eq
    -- Now prove `u = 0` by `u → 0` (`u ≠ 0`) using continuity of both sides
    intro w hw u hu
    rcases ne_or_eq u 0 with hu_ne | rfl
    · exact hQ0_ne w hw u hu hu_ne
    · have hLHS_cont : ContinuousAt (fun u' => Q_ctr ((fp₀, w), 0, u')) 0 :=
        (hQ_cd.continuousOn.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
          fun u' hu' => ⟨⟨hfp₀_mem, hw⟩, Metric.mem_ball_self hr_μ, hu'⟩).continuousAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_u))
      have hK_an : AnalyticAt ℝ (fun u' => K_norm (wellLam b₀ c₀ s c) 0 (u' ^ 2 / wellCp b₀ c₀ s c)) 0 := by
        have hk0 := analyticAt_K_norm_zero (wellLam b₀ c₀ s c) 0
        have harg : AnalyticAt ℝ (fun u' : ℝ => u' ^ 2 / wellCp b₀ c₀ s c) 0 := by fun_prop
        exact hk0.comp_of_eq harg (by simp)
      have hm_an : AnalyticAt ℝ (fun u' => mRatio b₀ c₀ s c w.1 w.2.1 w.2.2 (wellHctr b₀ c₀ s c + u' ^ 2)) 0 := by
        have hm0 := mRatio_analyticAt (wA := w.1) (wB := w.2.1) (wC := w.2.2) hval hs havail
          ⟨le_rfl, wellHctr_neg hval hs havail⟩
        have harg : AnalyticAt ℝ (fun u' : ℝ => wellHctr b₀ c₀ s c + u' ^ 2) 0 := by fun_prop
        exact hm0.comp_of_eq harg (by simp)
      have hRHS_cont : ContinuousAt
          (fun u' => Real.sqrt (wellPlim b₀ c₀ s c / wellCp b₀ c₀ s c) *
            K_norm (wellLam b₀ c₀ s c) 0 (u' ^ 2 / wellCp b₀ c₀ s c) *
            mRatio b₀ c₀ s c w.1 w.2.1 w.2.2 (wellHctr b₀ c₀ s c + u' ^ 2)) 0 :=
        (continuousAt_const.mul hK_an.continuousAt).mul hm_an.continuousAt
      have hev : (fun u' => Q_ctr ((fp₀, w), 0, u')) =ᶠ[𝓝[≠] (0 : ℝ)]
          (fun u' => Real.sqrt (wellPlim b₀ c₀ s c / wellCp b₀ c₀ s c) *
            K_norm (wellLam b₀ c₀ s c) 0 (u' ^ 2 / wellCp b₀ c₀ s c) *
            mRatio b₀ c₀ s c w.1 w.2.1 w.2.2 (wellHctr b₀ c₀ s c + u' ^ 2)) := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr_u)] with u' hu'_ne hu'_b
        exact hQ0_ne w hw u' hu'_b hu'_ne
      exact tendsto_nhds_unique ((hLHS_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
        (hRHS_cont.tendsto.mono_left nhdsWithin_le_nhds)
  -- Assemble final result
  refine ⟨U_fp, U_w, r_μ, r_u, δ_e, e_ctr, P_ctr, T_ctr, Q_ctr,
    hU_fp_open, hfp₀_mem, hU_w_open, hw₀_mem, hr_μ, hr_u, hδ_e,
    he_cd.mono hU_fp_sub, he₀_eq, ?_, hP_cd, hT_cd, hQ_cd, hu_sq_lt, hP_zero_u, ?_, hQ0_formula, ?_⟩
  · intro fp hfp
    have hp := he_prop fp (hU_fp_sub hfp)
    have hω_pos : 0 < ω fp := by linarith [hp.2.2.1]
    have hder_neg : deriv (F_fam fp) (e_ctr fp) < 0 := by
      rw [hp.2.2.2.2.2.1]; exact neg_lt_zero.2 (pow_pos hω_pos 2)
    exact ⟨hp.1, hp.2.1, hp.2.2.2.2.1, hder_neg, hp.2.2.2.2.2.2⟩
  · intro fp hfp w hw μ hμ u hu
    exact hPQ_eq (fp, w) ⟨hfp, hw⟩ μ hμ u hu
  · intro fp hfp w hw μ hμ u hu
    obtain ⟨_, _, ⟨w_sol, _, _, hT_pos, hw_ode, hw_0, hw_T, hw_cross, _⟩⟩ :=
      h_ode_props fp hfp w hw μ hμ u hu
    exact ⟨w_sol, hT_pos, hw_ode, hw_0, hw_T, hw_cross⟩

end CenterReturn

section CrossingLink

/-- Two `SingleOval`s of the same `LienardParams` whose `w`-curves intersect share the same
phase-plane orbit `Γ`. -/
lemma singleOval_range_eq_of_hit {lp : LienardParams} {wr : WellRootData lp}
    {Γ₁ Γ₂ : Set (ℝ × ℝ)} (so₁ : SingleOval lp wr Γ₁) (so₂ : SingleOval lp wr Γ₂)
    {τ₁ τ₂ : ℝ} (hhit : so₁.w τ₁ = so₂.w τ₂) : Γ₁ = Γ₂ := by
  have hγ_hit : so₁.γ (lp.δ * τ₁) = so₂.γ (lp.δ * τ₂) := by
    have h1 := congrArg lp.fromLienard hhit
    rw [so₁.hw_def, so₂.hw_def, lp.fromLienard_toLienard (so₁.hγ_side _),
      lp.fromLienard_toLienard (so₂.hγ_side _)] at h1
    exact h1
  let d := lp.δ * τ₂ - lp.δ * τ₁
  have hshift_ode : ∀ t : ℝ, HasDerivAt (fun s => so₂.γ (s + d))
      ((normalField lp.toNormalParams).eval (so₂.γ (t + d))) t := by
    intro t
    have hd : HasDerivAt (fun s : ℝ => s + d) 1 t := by
      simpa using (hasDerivAt_id t).add_const d
    have hc := (so₂.hγ_ode (t + d)).scomp t hd
    rw [one_smul] at hc
    exact hc
  have heq_t0 : so₁.γ (lp.δ * τ₁) = (fun s => so₂.γ (s + d)) (lp.δ * τ₁) := by
    dsimp only [d]
    rw [show lp.δ * τ₁ + (lp.δ * τ₂ - lp.δ * τ₁) = lp.δ * τ₂ by ring]
    exact hγ_hit
  have h_all : ∀ t : ℝ, so₁.γ t = so₂.γ (t + d) := fun t =>
    quadField_ode_unique_univ so₁.hγ_ode hshift_ode heq_t0 t
  rw [so₁.hγ_range, so₂.hγ_range]
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t + d, (h_all t).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t - d, ?_⟩
    rw [h_all (t - d), sub_add_cancel]

lemma singleOval_v_pos_e_inj {lp : LienardParams} {wr : WellRootData lp}
    {Γ₁ Γ₂ : Set (ℝ × ℝ)} (so₁ : SingleOval lp wr Γ₁) (so₂ : SingleOval lp wr Γ₂)
    (he : so₁.e = so₂.e) (hv : so₁.v_pos so₁.e = so₂.v_pos so₂.e) : Γ₁ = Γ₂ := by
  have hit_top : ∀ {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ),
      ∃ τ ∈ Set.Icc 0 so.t_max, so.w τ = (so.e, so.v_pos so.e) := by
    intro Γ so
    have hcont : ContinuousOn (fun τ => (so.w τ).1) (Set.Icc 0 so.t_max) :=
      continuous_fst.comp_continuousOn fun τ _ =>
        ((so.hw_ode τ).continuousAt).continuousWithinAt
    have h0 : (so.w 0).1 = so.m := by rw [so.hw0]
    have ht : (so.w so.t_max).1 = so.n := by rw [so.hwtmax]
    have hmem : so.e ∈ Set.Icc (so.w 0).1 (so.w so.t_max).1 := by
      rw [h0, ht]
      exact ⟨so.hm_lt_e.le, so.he_lt_n.le⟩
    obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Icc so.ht_max_Ioo.1.le hcont hmem
    dsimp only at hτe
    refine ⟨τ, hτ, ?_⟩
    rw [so.hw_graph_top τ hτ, hτe]
  obtain ⟨τ₁, _, hτ₁⟩ := hit_top so₁
  obtain ⟨τ₂, _, hτ₂⟩ := hit_top so₂
  refine singleOval_range_eq_of_hit so₁ so₂ (τ₁ := τ₁) (τ₂ := τ₂) ?_
  rw [hτ₁, hτ₂, hv, he]

lemma singleOval_v_neg_e_inj {lp : LienardParams} {wr : WellRootData lp}
    {Γ₁ Γ₂ : Set (ℝ × ℝ)} (so₁ : SingleOval lp wr Γ₁) (so₂ : SingleOval lp wr Γ₂)
    (he : so₁.e = so₂.e) (hv : -so₁.v_neg so₁.e = -so₂.v_neg so₂.e) : Γ₁ = Γ₂ := by
  have hit_bot : ∀ {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ),
      ∃ τ ∈ Set.Icc so.t_max so.T_L, so.w τ = (so.e, -so.v_neg so.e) := by
    intro Γ so
    have hcont : ContinuousOn (fun τ => (so.w τ).1) (Set.Icc so.t_max so.T_L) :=
      continuous_fst.comp_continuousOn fun τ _ =>
        ((so.hw_ode τ).continuousAt).continuousWithinAt
    have ht : (so.w so.t_max).1 = so.n := by rw [so.hwtmax]
    have hT : (so.w so.T_L).1 = so.m := by
      have hp := so.hw_per 0
      rw [zero_add, so.hw0] at hp
      rw [hp]
    have hmem : so.e ∈ Set.Icc (so.w so.T_L).1 (so.w so.t_max).1 := by
      rw [hT, ht]
      exact ⟨so.hm_lt_e.le, so.he_lt_n.le⟩
    obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Icc' so.ht_max_Ioo.2.le hcont hmem
    dsimp only at hτe
    refine ⟨τ, hτ, ?_⟩
    rw [so.hw_graph_bot τ hτ, hτe]
  obtain ⟨τ₁, _, hτ₁⟩ := hit_bot so₁
  obtain ⟨τ₂, _, hτ₂⟩ := hit_bot so₂
  refine singleOval_range_eq_of_hit so₁ so₂ (τ₁ := τ₁) (τ₂ := τ₂) ?_
  rw [hτ₁, hτ₂, hv, he]

lemma singleOval_m_inj {lp : LienardParams} {wr : WellRootData lp}
    {Γ₁ Γ₂ : Set (ℝ × ℝ)} (so₁ : SingleOval lp wr Γ₁) (so₂ : SingleOval lp wr Γ₂)
    (hm : so₁.m = so₂.m) : Γ₁ = Γ₂ :=
  singleOval_range_eq_of_hit so₁ so₂ (by rw [so₁.hw0, so₂.hw0, hm])

lemma exists_Q_ctr_bounded {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c) (w₀ : ℝ × ℝ × ℝ) :
    let fp₀ := baseFParam b₀ c₀ s c
    ∃ U_fp : Set FParam, ∃ U_w : Set (ℝ × ℝ × ℝ), ∃ r_μ r_u δ_e : ℝ,
    ∃ e_ctr : FParam → ℝ, ∃ P_ctr T_ctr Q_ctr : (FParam × ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ,
      IsOpen U_fp ∧ fp₀ ∈ U_fp ∧ IsOpen U_w ∧ w₀ ∈ U_w ∧ 0 < r_μ ∧ 0 < r_u ∧ 0 < δ_e ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e_ctr U_fp ∧ e_ctr fp₀ = Real.sqrt (wellPlim b₀ c₀ s c) ∧
      (∀ fp ∈ U_fp, 0 < fp 0 ∧ 0 < e_ctr fp ∧ U_fam fp ((e_ctr fp) ^ (fp 0)) = 0 ∧
        deriv (F_fam fp) (e_ctr fp) < 0 ∧
        ∀ e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e,
          U_fam fp (e ^ (fp 0)) = 0 → e = e_ctr fp) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) P_ctr ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball 0 r_u)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) T_ctr ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball 0 r_u)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Q_ctr ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball 0 r_u)) ∧
      (∀ u ∈ Metric.ball 0 r_u, u ^ 2 < -wellHctr b₀ c₀ s c) ∧
      (∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball 0 r_μ, P_ctr ((fp, w), μ, 0) = 0) ∧
      (∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball 0 r_μ, ∀ u ∈ Metric.ball 0 r_u,
        P_ctr ((fp, w), μ, u) - u = μ * u * Q_ctr ((fp, w), μ, u)) ∧
      (∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball 0 r_μ, ∀ u ∈ Metric.ball 0 r_u,
        |μ * Q_ctr ((fp, w), μ, u)| < 1 / 2) ∧
      (∀ w ∈ U_w, ∀ u ∈ Metric.ball 0 r_u,
        Q_ctr ((fp₀, w), 0, u) =
          Real.sqrt (wellPlim b₀ c₀ s c / wellCp b₀ c₀ s c) *
          K_norm (wellLam b₀ c₀ s c) 0 (u ^ 2 / wellCp b₀ c₀ s c) *
          mRatio b₀ c₀ s c w.1 w.2.1 w.2.2 (wellHctr b₀ c₀ s c + u ^ 2)) ∧
      (∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball 0 r_μ, ∀ u ∈ Metric.ball 0 r_u,
        ∃ w_sol : ℝ → ℝ × ℝ,
          let q := ((fp, w), μ, u)
          0 < T_ctr q ∧
          (∀ t ∈ Set.Icc 0 (T_ctr q),
            HasDerivAt w_sol (lienardRHS ((fp, w, μ), w_sol t)) t ∧ 0 < (w_sol t).1) ∧
          w_sol 0 = (e_ctr fp, u) ∧ w_sol (T_ctr q) = (e_ctr fp, P_ctr q) ∧
          (u ≠ 0 → ∀ t ∈ Set.Ioo 0 (T_ctr q), (w_sol t).1 = e_ctr fp → u * (w_sol t).2 < 0)) := by
  dsimp only
  set fp₀ := baseFParam b₀ c₀ s c
  obtain ⟨U_fp, U_w, r_μ, r_u, δ_e, e_ctr, P_ctr, T_ctr, Q_ctr,
      hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, hδ_e, he_cd, he₀, he_prop,
      hP_cd, hT_cd, hQ_cd, hu_sq, hP0, hPQ, hQ0, hode⟩ :=
    exists_Q_ctr hval hs havail w₀
  have hQ_cont : ContinuousOn (fun q : (FParam × ℝ × ℝ × ℝ) × ℝ × ℝ => q.2.1 * Q_ctr q)
      ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball 0 r_u)) :=
    ((continuous_fst.comp continuous_snd).continuousOn.mono (Set.subset_univ _)).mul
      hQ_cd.continuousOn
  have hdom_open : IsOpen ((U_fp ×ˢ U_w) ×ˢ (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball (0 : ℝ) r_u)) :=
    (hU_fp.prod hU_w).prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have h_pt : ((fp₀, w₀), ((0 : ℝ), (0 : ℝ))) ∈
      (U_fp ×ˢ U_w) ×ˢ (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball (0 : ℝ) r_u) :=
    Set.mk_mem_prod (Set.mk_mem_prod hfp₀ hw₀)
      (Set.mk_mem_prod (Metric.mem_ball_self hr_μ) (Metric.mem_ball_self hr_u))
  have hdom_nhds : (U_fp ×ˢ U_w) ×ˢ (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball (0 : ℝ) r_u) ∈
      nhds (((fp₀, w₀), ((0 : ℝ), (0 : ℝ))) : (FParam × ℝ × ℝ × ℝ) × ℝ × ℝ) :=
    hdom_open.mem_nhds h_pt
  have h_ca : ContinuousAt (fun q : (FParam × ℝ × ℝ × ℝ) × ℝ × ℝ => q.2.1 * Q_ctr q)
      ((fp₀, w₀), ((0 : ℝ), (0 : ℝ))) :=
    hQ_cont.continuousAt hdom_nhds
  have h_ev : ∀ᶠ q in nhds ((fp₀, w₀), (0 : ℝ), (0 : ℝ)), |q.2.1 * Q_ctr q| < 1 / 2 := by
    have h0 : |((0 : ℝ) * Q_ctr ((fp₀, w₀), 0, 0))| < 1 / 2 := by norm_num
    exact (continuous_abs.continuousAt.comp h_ca).eventually (isOpen_Iio.mem_nhds h0)
  rw [nhds_prod_eq, nhds_prod_eq] at h_ev
  rcases Filter.mem_prod_iff.mp h_ev with ⟨S_1, hS_1, S_2, hS_2, h_box1⟩
  rcases Filter.mem_prod_iff.mp hS_1 with ⟨S_fp, hS_fp, S_w, hS_w, h_box2⟩
  rw [nhds_prod_eq] at hS_2
  rcases Filter.mem_prod_iff.mp hS_2 with ⟨S_μ, hS_μ, S_u, hS_u, h_box3⟩
  rcases mem_nhds_iff.mp hS_fp with ⟨U_fp1, hU_fp1_sub, hU_fp1_open, hfp₀_1⟩
  rcases mem_nhds_iff.mp hS_w with ⟨U_w1, hU_w1_sub, hU_w1_open, hw₀_1⟩
  rcases Metric.mem_nhds_iff.mp hS_μ with ⟨r_μ1, hr_μ1_pos, hr_μ1_sub⟩
  rcases Metric.mem_nhds_iff.mp hS_u with ⟨r_u1, hr_u1_pos, hr_u1_sub⟩
  let U_fp' := U_fp ∩ U_fp1
  let U_w' := U_w ∩ U_w1
  let r_μ' := min r_μ r_μ1
  let r_u' := min r_u r_u1
  have hU_fp'_sub : U_fp' ⊆ U_fp := Set.inter_subset_left
  have hU_w'_sub : U_w' ⊆ U_w := Set.inter_subset_left
  have hr_μ'_sub : Metric.ball (0 : ℝ) r_μ' ⊆ Metric.ball 0 r_μ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hr_u'_sub : Metric.ball (0 : ℝ) r_u' ⊆ Metric.ball 0 r_u :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hdom' : ((U_fp' ×ˢ U_w') ×ˢ (Metric.ball (0 : ℝ) r_μ' ×ˢ Metric.ball (0 : ℝ) r_u')) ⊆
      ((U_fp ×ˢ U_w) ×ˢ (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball (0 : ℝ) r_u)) :=
    Set.prod_mono (Set.prod_mono hU_fp'_sub hU_w'_sub) (Set.prod_mono hr_μ'_sub hr_u'_sub)
  refine ⟨U_fp', U_w', r_μ', r_u', δ_e, e_ctr, P_ctr, T_ctr, Q_ctr,
    hU_fp.inter hU_fp1_open, ⟨hfp₀, hfp₀_1⟩, hU_w.inter hU_w1_open, ⟨hw₀, hw₀_1⟩,
    lt_min hr_μ hr_μ1_pos, lt_min hr_u hr_u1_pos, hδ_e,
    he_cd.mono hU_fp'_sub, he₀, fun fp hfp => he_prop fp (hU_fp'_sub hfp),
    hP_cd.mono hdom', hT_cd.mono hdom', hQ_cd.mono hdom',
    fun u hu => hu_sq u (hr_u'_sub hu),
    fun fp hfp w hw μ hμ => hP0 fp (hU_fp'_sub hfp) w (hU_w'_sub hw) μ (hr_μ'_sub hμ),
    fun fp hfp w hw μ hμ u hu =>
      hPQ fp (hU_fp'_sub hfp) w (hU_w'_sub hw) μ (hr_μ'_sub hμ) u (hr_u'_sub hu),
    ?_, fun w hw u hu => hQ0 w (hU_w'_sub hw) u (hr_u'_sub hu),
    fun fp hfp w hw μ hμ u hu =>
      hode fp (hU_fp'_sub hfp) w (hU_w'_sub hw) μ (hr_μ'_sub hμ) u (hr_u'_sub hu)⟩
  intro fp hfp w hw μ hμ u hu
  exact h_box1 (Set.mk_mem_prod (h_box2 (Set.mk_mem_prod (hU_fp1_sub hfp.2) (hU_w1_sub hw.2)))
    (h_box3 (Set.mk_mem_prod (hr_μ1_sub (Metric.ball_subset_ball (min_le_right _ _) hμ))
      (hr_u1_sub (Metric.ball_subset_ball (min_le_right _ _) hu)))))

private lemma singleOval_e_eq_e_ctr {b₀ c₀ s c δ_e : ℝ} {U_fp : Set FParam}
    {e_ctr : FParam → ℝ}
    (he_prop : ∀ fp ∈ U_fp, 0 < fp 0 ∧ 0 < e_ctr fp ∧ U_fam fp ((e_ctr fp) ^ (fp 0)) = 0 ∧
      deriv (F_fam fp) (e_ctr fp) < 0 ∧
      ∀ e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e,
        U_fam fp (e ^ (fp 0)) = 0 → e = e_ctr fp)
    (lp : LienardParams) (wr : WellRootData lp) {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ)
    {w : ℝ × ℝ × ℝ} {μ : ℝ} (hfp_mem : lpToFParam lp ∈ U_fp)
    (hA : lp.A = μ * w.1) (hB : lp.B = μ * w.2.1) (hC : lp.C = μ * w.2.2)
    (he_ball : so.e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e) :
    so.e = e_ctr (lpToFParam lp) := by
  have hp_pos : 0 < wr.p_ν := lt_of_le_of_lt wr.hL_nonneg wr.hp_gt
  have h_pow : so.e ^ (lpToFParam lp 0) = wr.p_ν := by
    change so.e ^ lp.k = wr.p_ν
    rw [so.he_eq, ← Real.rpow_mul hp_pos.le, one_div_mul_cancel lp.hk_pos.ne', Real.rpow_one]
  have hU_e : U_fam (lpToFParam lp) (so.e ^ (lpToFParam lp 0)) = 0 := by
    rw [h_pow, (lpToFParam_eq lp w μ hA hB hC wr.p_ν).1, wr.hUp]
  exact (he_prop _ hfp_mem).2.2.2.2 so.e he_ball hU_e

private lemma singleOval_crossing_time {lp : LienardParams} {wr : WellRootData lp}
    {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ) {u₀ : ℝ}
    (hu_eq : u₀ = so.v_pos so.e ∨ u₀ = -so.v_neg so.e) :
    ∃ τ₀ : ℝ, so.w τ₀ = (so.e, u₀) ∧
      ∀ t ∈ Set.Ioo 0 so.T_L, (so.w (τ₀ + t)).1 = so.e → u₀ * (so.w (τ₀ + t)).2 < 0 := by
  have he_Ioo : so.e ∈ Set.Ioo so.m so.n := ⟨so.hm_lt_e, so.he_lt_n⟩
  have hv_pos_e : 0 < so.v_pos so.e := (so.hv_Ioo_pos so.e he_Ioo).1
  have hv_neg_e : 0 < so.v_neg so.e := (so.hv_Ioo_pos so.e he_Ioo).2
  rcases hu_eq with rfl | rfl
  · have hcont : ContinuousOn (fun τ => (so.w τ).1) (Set.Icc 0 so.t_max) :=
      continuous_fst.comp_continuousOn fun τ _ =>
        ((so.hw_ode τ).continuousAt).continuousWithinAt
    have h0 : (so.w 0).1 = so.m := by rw [so.hw0]
    have ht : (so.w so.t_max).1 = so.n := by rw [so.hwtmax]
    obtain ⟨τ₀, hτ₀_mem, hτ₀_e⟩ := intermediate_value_Icc so.ht_max_Ioo.1.le hcont
      (by rw [h0, ht]; exact ⟨so.hm_lt_e.le, so.he_lt_n.le⟩)
    dsimp only at hτ₀_e
    have hτ₀_pos : 0 < τ₀ := lt_of_le_of_ne hτ₀_mem.1 (by rintro rfl; linarith [h0, so.hm_lt_e])
    have hτ₀_lt : τ₀ < so.t_max := lt_of_le_of_ne hτ₀_mem.2 (by rintro rfl; linarith [ht, so.he_lt_n])
    refine ⟨τ₀, by rw [so.hw_graph_top τ₀ hτ₀_mem, hτ₀_e], fun t ht ht_e => ?_⟩
    by_cases h1 : τ₀ + t ≤ so.t_max
    · have h_mem : τ₀ + t ∈ Set.Icc 0 so.t_max := ⟨by linarith [ht.1], h1⟩
      have hne := ne_of_lt (so.hz_mono hτ₀_mem h_mem (by linarith [ht.1]))
      exact absurd (hτ₀_e.trans ht_e.symm) hne
    · push Not at h1
      by_cases h2 : τ₀ + t < so.T_L
      · have hneg := so.hv_neg_bot (τ₀ + t) ⟨h1, h2⟩
        exact mul_neg_of_pos_of_neg hv_pos_e hneg
      · push Not at h2
        have hper : so.w (τ₀ + t - so.T_L) = so.w (τ₀ + t) := by
          have := so.hw_per (τ₀ + t - so.T_L)
          rw [sub_add_cancel] at this
          exact this.symm
        have h_mem : τ₀ + t - so.T_L ∈ Set.Icc 0 so.t_max :=
          ⟨by linarith [h2], by linarith [ht.2, hτ₀_lt]⟩
        have h_lt : τ₀ + t - so.T_L < τ₀ := by linarith [ht.2]
        have hne := ne_of_lt (so.hz_mono h_mem hτ₀_mem h_lt)
        have heq : (so.w (τ₀ + t - so.T_L)).1 = (so.w τ₀).1 := by
          rw [hper, ht_e, hτ₀_e]
        exact absurd heq hne
  · have hcont : ContinuousOn (fun τ => (so.w τ).1) (Set.Icc so.t_max so.T_L) :=
      continuous_fst.comp_continuousOn fun τ _ =>
        ((so.hw_ode τ).continuousAt).continuousWithinAt
    have ht : (so.w so.t_max).1 = so.n := by rw [so.hwtmax]
    have hT : (so.w so.T_L).1 = so.m := by
      have hp := so.hw_per 0
      rw [zero_add, so.hw0] at hp; rw [hp]
    obtain ⟨τ₀, hτ₀_mem, hτ₀_e⟩ := intermediate_value_Icc' so.ht_max_Ioo.2.le hcont
      (by rw [hT, ht]; exact ⟨so.hm_lt_e.le, so.he_lt_n.le⟩)
    dsimp only at hτ₀_e
    have hτ₀_gt : so.t_max < τ₀ := lt_of_le_of_ne hτ₀_mem.1 (by rintro rfl; linarith [ht, so.he_lt_n])
    have hτ₀_lt : τ₀ < so.T_L := lt_of_le_of_ne hτ₀_mem.2 (by rintro rfl; linarith [hT, so.hm_lt_e])
    refine ⟨τ₀, by rw [so.hw_graph_bot τ₀ hτ₀_mem, hτ₀_e], fun t ht ht_e => ?_⟩
    by_cases h1 : τ₀ + t ≤ so.T_L
    · have h_mem : τ₀ + t ∈ Set.Icc so.t_max so.T_L := ⟨by linarith [hτ₀_gt, ht.1], h1⟩
      have hne := ne_of_gt (so.hz_anti hτ₀_mem h_mem (by linarith [ht.1]))
      exact absurd (hτ₀_e.trans ht_e.symm) hne
    · push Not at h1
      have hper : so.w (τ₀ + t - so.T_L) = so.w (τ₀ + t) := by
        have := so.hw_per (τ₀ + t - so.T_L)
        rw [sub_add_cancel] at this
        exact this.symm
      by_cases h2 : τ₀ + t - so.T_L < so.t_max
      · have hpos := so.hv_pos_top (τ₀ + t - so.T_L) ⟨by linarith [h1], h2⟩
        rw [← hper]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.2 hv_neg_e) hpos
      · push Not at h2
        have h_mem : τ₀ + t - so.T_L ∈ Set.Icc so.t_max so.T_L :=
          ⟨h2, by linarith [ht.2, hτ₀_lt]⟩
        have h_lt : τ₀ + t - so.T_L < τ₀ := by linarith [ht.2]
        have hne := ne_of_gt (so.hz_anti h_mem hτ₀_mem h_lt)
        have heq : (so.w (τ₀ + t - so.T_L)).1 = (so.w τ₀).1 := by
          rw [hper, ht_e, hτ₀_e]
        exact absurd heq hne

lemma ctrReturn_singleOval_link {b₀ c₀ s c r_μ r_u δ_e : ℝ} {U_fp : Set FParam}
    {U_w : Set (ℝ × ℝ × ℝ)} {e_ctr : FParam → ℝ}
    {P_ctr T_ctr Q_ctr : (FParam × ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ}
    (he_prop : ∀ fp ∈ U_fp, 0 < fp 0 ∧ 0 < e_ctr fp ∧ U_fam fp ((e_ctr fp) ^ (fp 0)) = 0 ∧
      deriv (F_fam fp) (e_ctr fp) < 0 ∧
      ∀ e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e,
        U_fam fp (e ^ (fp 0)) = 0 → e = e_ctr fp)
    (hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) P_ctr ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball 0 r_u)))
    (hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_ctr ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball 0 r_u)))
    (hPQ : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball 0 r_μ, ∀ u ∈ Metric.ball 0 r_u,
      P_ctr ((fp, w), μ, u) - u = μ * u * Q_ctr ((fp, w), μ, u))
    (hode_all : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball 0 r_μ, ∀ u ∈ Metric.ball 0 r_u,
      ∃ w_sol : ℝ → ℝ × ℝ,
        let q := ((fp, w), μ, u)
        0 < T_ctr q ∧
        (∀ t ∈ Set.Icc 0 (T_ctr q),
          HasDerivAt w_sol (lienardRHS ((fp, w, μ), w_sol t)) t ∧ 0 < (w_sol t).1) ∧
        w_sol 0 = (e_ctr fp, u) ∧ w_sol (T_ctr q) = (e_ctr fp, P_ctr q) ∧
        (u ≠ 0 → ∀ t ∈ Set.Ioo 0 (T_ctr q), (w_sol t).1 = e_ctr fp → u * (w_sol t).2 < 0))
    (lp : LienardParams) (wr : WellRootData lp) {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ)
    {w : ℝ × ℝ × ℝ} {μ u₀ : ℝ}
    (hfp_mem : lpToFParam lp ∈ U_fp) (hw_mem : w ∈ U_w) (hμ_mem : μ ∈ Metric.ball 0 r_μ)
    (hA : lp.A = μ * w.1) (hB : lp.B = μ * w.2.1) (hC : lp.C = μ * w.2.2)
    (he_ball : so.e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e)
    (hu_eq : u₀ = so.v_pos so.e ∨ u₀ = -so.v_neg so.e)
    (hu_mem : u₀ ∈ Metric.ball 0 r_u)
    (hsmall : |μ * Q_ctr ((lpToFParam lp, w), μ, u₀)| < 1) :
    so.e = e_ctr (lpToFParam lp) ∧
    T_ctr ((lpToFParam lp, w), μ, u₀) = so.T_L ∧
    P_ctr ((lpToFParam lp, w), μ, u₀) = u₀ ∧
    (μ ≠ 0 → Q_ctr ((lpToFParam lp, w), μ, u₀) = 0) ∧
    (∀ {δ' : ℝ}, 0 < δ' →
      (∀ u ∈ Set.Ioo (u₀ - δ') (u₀ + δ'), u ∈ Metric.ball 0 r_u) →
      ∃ δ'' ∈ Set.Ioc 0 δ',
        IsFirstReturnMap (normalField lp.toNormalParams) Γ (lp.fromLienard (so.e, u₀))
          (0, 1 / (so.e * lp.δ)) (lp.δ * so.T_L)
          (fun s_u => P_ctr ((lpToFParam lp, w), μ, u₀ + s_u) - u₀)
          (fun s_u => lp.δ * T_ctr ((lpToFParam lp, w), μ, u₀ + s_u)) δ'') := by
  have he_eq := singleOval_e_eq_e_ctr he_prop lp wr so hfp_mem hA hB hC he_ball
  set fp := lpToFParam lp
  set q₀ := ((fp, w), μ, u₀)
  have hu₀_ne : u₀ ≠ 0 := by
    have he_Ioo : so.e ∈ Set.Ioo so.m so.n := ⟨so.hm_lt_e, so.he_lt_n⟩
    rcases hu_eq with rfl | rfl
    · exact (so.hv_Ioo_pos so.e he_Ioo).1.ne'
    · exact neg_ne_zero.2 (so.hv_Ioo_pos so.e he_Ioo).2.ne'
  obtain ⟨τ₀, hτ₀, hcross_so⟩ := singleOval_crossing_time so hu_eq
  obtain ⟨w_sol, hT_pos, hw_ode, hw_0, hw_T, hcross_sol⟩ :=
    hode_all fp hfp_mem w hw_mem μ hμ_mem u₀ hu_mem
  have hRHS_eq : ∀ y : ℝ × ℝ, lienardRHS ((fp, w, μ), y) =
      (y.2, lp.F y.1 + lp.G y.1 * y.2) := by
    intro y
    have hlp := lpToFParam_eq lp w μ hA hB hC y.1
    change (y.2, F_fam fp y.1 + G_fam (fp 0) w μ y.1 * y.2) = _
    rw [hlp.2.1, hlp.2.2]
  have hshift_ode : ∀ t : ℝ, HasDerivAt (fun r => so.w (τ₀ + r))
      ((so.w (τ₀ + t)).2, lp.F (so.w (τ₀ + t)).1 + lp.G (so.w (τ₀ + t)).1 * (so.w (τ₀ + t)).2) t := by
    intro t
    have hd : HasDerivAt (fun r : ℝ => τ₀ + r) 1 t := by
      simpa using (hasDerivAt_id t).const_add τ₀
    have hc := (so.hw_ode (τ₀ + t)).scomp t hd
    rw [one_smul] at hc
    exact hc
  let Tmin := min (T_ctr q₀) so.T_L
  have hTmin_nonneg : 0 ≤ Tmin := le_min hT_pos.le (lt_trans so.ht_max_Ioo.1 so.ht_max_Ioo.2).le
  have hagree : ∀ t ∈ Set.Icc 0 Tmin, w_sol t = so.w (τ₀ + t) := by
    intro t ht
    refine lienard_ode_unique lp hTmin_nonneg
      (fun r hr => (hw_ode r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).2)
      (fun r _ => so.hw_pos (τ₀ + r))
      (fun r hr => by
        have := (hw_ode r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).1
        rwa [hRHS_eq] at this)
      (fun r _ => hshift_ode r)
      (by rw [hw_0, add_zero, hτ₀, he_eq]) t ht
  have hT_eq : T_ctr q₀ = so.T_L := by
    have hTL_pos : 0 < so.T_L := lt_trans so.ht_max_Ioo.1 so.ht_max_Ioo.2
    rcases lt_trichotomy (T_ctr q₀) so.T_L with hlt | heq | hgt
    · have hTmin_eq : Tmin = T_ctr q₀ := min_eq_left hlt.le
      have hag := hagree (T_ctr q₀) ⟨hT_pos.le, by rw [hTmin_eq]⟩
      have h_fst : (so.w (τ₀ + T_ctr q₀)).1 = so.e := by
        rw [← hag, hw_T, he_eq]
      have h_neg := hcross_so (T_ctr q₀) ⟨hT_pos, hlt⟩ h_fst
      have h_P_val : (so.w (τ₀ + T_ctr q₀)).2 = P_ctr q₀ := by
        rw [← hag, hw_T]
      have hPQ_q₀ := hPQ fp hfp_mem w hw_mem μ hμ_mem u₀ hu_mem
      have h_pos_mul : 0 < u₀ * P_ctr q₀ := by
        have h1 : P_ctr q₀ = u₀ * (1 + μ * Q_ctr q₀) := by linarith [hPQ_q₀]
        have h1p : 0 < 1 + μ * Q_ctr q₀ := by linarith [(abs_lt.mp hsmall).1]
        rw [h1, show u₀ * (u₀ * (1 + μ * Q_ctr q₀)) = (u₀ ^ 2) * (1 + μ * Q_ctr q₀) by ring]
        exact mul_pos (sq_pos_of_ne_zero hu₀_ne) h1p
      rw [h_P_val] at h_neg
      linarith [h_neg, h_pos_mul]
    · exact heq
    · have hTmin_eq : Tmin = so.T_L := min_eq_right hgt.le
      have hag := hagree so.T_L ⟨hTL_pos.le, by rw [hTmin_eq]⟩
      have hper : so.w (τ₀ + so.T_L) = so.w τ₀ := so.hw_per τ₀
      have h_fst : (w_sol so.T_L).1 = e_ctr fp := by
        rw [hag, hper, hτ₀, he_eq]
      have h_neg := hcross_sol hu₀_ne so.T_L ⟨hTL_pos, hgt⟩ h_fst
      have h_snd : (w_sol so.T_L).2 = u₀ := by
        rw [hag, hper, hτ₀]
      rw [h_snd] at h_neg
      linarith [sq_pos_of_ne_zero hu₀_ne, show u₀ * u₀ = u₀ ^ 2 by ring]
  have hP_eq : P_ctr q₀ = u₀ := by
    have hTmin_eq : Tmin = so.T_L := by dsimp [Tmin]; rw [hT_eq, min_self]
    have hag := hagree so.T_L ⟨(lt_trans so.ht_max_Ioo.1 so.ht_max_Ioo.2).le, by rw [hTmin_eq]⟩
    have h2 : (w_sol (T_ctr q₀)).2 = P_ctr q₀ := by rw [hw_T]
    rw [← h2, hT_eq, hag, so.hw_per τ₀, hτ₀]
  have hQ_eq : μ ≠ 0 → Q_ctr q₀ = 0 := by
    intro hμ_ne
    have hPQ_q₀ := hPQ fp hfp_mem w hw_mem μ hμ_mem u₀ hu_mem
    rw [hP_eq, sub_self] at hPQ_q₀
    exact (mul_eq_zero.mp hPQ_q₀.symm).resolve_left (mul_ne_zero hμ_ne hu₀_ne)
  refine ⟨he_eq, hT_eq, hP_eq, hQ_eq, fun {δ'} hδ' hu_sub => ?_⟩
  have hbox_mem : ∀ u ∈ Set.Ioo (u₀ - δ') (u₀ + δ'),
      ((fp, w), μ, u) ∈ (U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball 0 r_u) :=
    fun u hu => ⟨⟨hfp_mem, hw_mem⟩, hμ_mem, hu_sub u hu⟩
  have h_emb : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ => ((fp, w), μ, u)) (Set.Ioo (u₀ - δ') (u₀ + δ')) :=
    contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id)
  have hP_cd_1d : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => P_ctr ((fp, w), μ, u)) (Set.Ioo (u₀ - δ') (u₀ + δ')) :=
    hP_cd.comp h_emb hbox_mem
  have hT_cd_1d : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => T_ctr ((fp, w), μ, u)) (Set.Ioo (u₀ - δ') (u₀ + δ')) :=
    hT_cd.comp h_emb hbox_mem
  have hsol : ∀ u ∈ Set.Ioo (u₀ - δ') (u₀ + δ'), ∃ w_sol : ℝ → ℝ × ℝ,
      (∀ r ∈ Set.Icc 0 (T_ctr ((fp, w), μ, u)),
        HasDerivAt w_sol ((w_sol r).2, lp.F (w_sol r).1 + lp.G (w_sol r).1 * (w_sol r).2) r ∧
        0 < (w_sol r).1) ∧
      w_sol 0 = (so.e, u) ∧
      w_sol (T_ctr ((fp, w), μ, u)) = (so.e, P_ctr ((fp, w), μ, u)) ∧
      0 < T_ctr ((fp, w), μ, u) := by
    intro u hu
    obtain ⟨w_sol, hT_u, hw_ode_u, hw_0_u, hw_T_u, _⟩ :=
      hode_all fp hfp_mem w hw_mem μ hμ_mem u (hu_sub u hu)
    refine ⟨w_sol, fun r hr => ?_, by rw [hw_0_u, he_eq], by rw [hw_T_u, he_eq], hT_u⟩
    have h1 := hw_ode_u r hr
    exact ⟨by rw [← hRHS_eq (w_sol r)]; exact h1.1, h1.2⟩
  exact lienard_section_isFirstReturnMap lp wr so ⟨so.hm_lt_e, so.he_lt_n⟩ hu_eq hδ'
    hP_cd_1d hT_cd_1d hP_eq hT_eq hsol

end CrossingLink

section MultiplicityBridge

lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {x : ℝ} {n k : ℕ}
    (hf : ContDiffAt ℝ ((n + k : ℕ) : WithTop ℕ∞) f x) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (iteratedDeriv k f) x := by
  induction k generalizing f n with
  | zero =>
    simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    have hf_df : ContDiffAt ℝ ((n + k : ℕ) : WithTop ℕ∞) (deriv f) x := by
      have hne : ((n + (k + 1) : ℕ) : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞) := by
        exact_mod_cast ENat.natCast_ne_top (n + (k + 1))
      have hle : ((n + k : ℕ) : WithTop ℕ∞) + 1 ≤ ((n + (k + 1) : ℕ) : WithTop ℕ∞) := by
        norm_cast
      have hdf := (hf.fderiv_right hle).clm_apply (contDiffAt_const (c := (1 : ℝ)))
      refine hdf.congr_of_eventuallyEq ?_
      filter_upwards [hf.eventually hne] with t ht
      have h1_ne : ((n + (k + 1) : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
      have hd : HasDerivAt f (fderiv ℝ f t 1) t :=
        (ht.differentiableAt h1_ne).hasFDerivAt.hasDerivAt
      exact hd.deriv
    simpa [iteratedDeriv_succ'] using ih hf_df

lemma iteratedDeriv_param_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    {F : E × ℝ → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ I)) :
    ∀ k : ℕ, ContinuousOn (fun q : E × ℝ => iteratedDeriv k (fun t => F (q.1, t)) q.2) (U ×ˢ I) := by
  intro k
  induction k generalizing F with
  | zero =>
    simpa [iteratedDeriv_zero] using hF.continuousOn
  | succ k ih =>
    have hS_open : IsOpen (U ×ˢ I) := hU.prod hI
    have hF_df : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : E × ℝ => (fderivWithin ℝ F (U ×ˢ I) q) (0, 1)) (U ×ˢ I) := by
      have hdf := hF.fderivWithin (m := (⊤ : ℕ∞)) hS_open.uniqueDiffOn (by simp)
      exact hdf.clm_apply contDiffOn_const
    refine (ih hF_df).congr ?_
    rintro ⟨p, x⟩ hx
    have h_ev : (fun t => deriv (fun s => F (p, s)) t) =ᶠ[nhds x]
        (fun t => (fderivWithin ℝ F (U ×ˢ I) (p, t)) (0, 1)) := by
      have hopen_slice : IsOpen {t | (p, t) ∈ U ×ˢ I} :=
        hS_open.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [hopen_slice.mem_nhds hx] with t ht
      have h_at : ContDiffAt ℝ (⊤ : ℕ∞) F (p, t) := hF.contDiffAt (hS_open.mem_nhds ht)
      have h_line : HasDerivAt (fun s : ℝ => (p, s)) (0, 1) t :=
        (hasDerivAt_const t p).prodMk (hasDerivAt_id t)
      have h_comp : HasDerivAt (fun s => F (p, s)) ((fderiv ℝ F (p, t)) (0, 1)) t :=
        (h_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h_line
      rw [h_comp.deriv, fderivWithin_of_isOpen hS_open ht]
    dsimp only
    rw [iteratedDeriv_succ', h_ev.iteratedDeriv_eq]

lemma iteratedDeriv_zero_of_mul_eq_zero {φ g : ℝ → ℝ} {u₀ : ℝ} {k : ℕ}
    (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ u₀) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g u₀)
    (hφ0 : φ u₀ ≠ 0) (hvan : ∀ j < k, iteratedDeriv j (fun u => φ u * g u) u₀ = 0) :
    ∀ j < k, iteratedDeriv j g u₀ = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hmul := iteratedDeriv_mul (hφ.of_le (by simp)) (hg.of_le (by simp)) (n := j)
    have hvan_j : iteratedDeriv j (φ * g) u₀ = 0 := hvan j hj
    rw [hmul] at hvan_j
    have hsum : ∑ i ∈ Finset.range (j + 1),
        ↑(j.choose i) * iteratedDeriv i φ u₀ * iteratedDeriv (j - i) g u₀ =
        φ u₀ * iteratedDeriv j g u₀ := by
      rw [Finset.sum_range_succ']
      have hrest : ∑ i ∈ Finset.range j,
          ↑(j.choose (i + 1)) * iteratedDeriv (i + 1) φ u₀ * iteratedDeriv (j - (i + 1)) g u₀ = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_lt : i < j := Finset.mem_range.mp hi
        have hsub_lt : j - (i + 1) < j := by omega
        rw [ih _ hsub_lt (lt_trans hsub_lt hj), mul_zero]
      simp [hrest, iteratedDeriv_zero]
    rw [hsum] at hvan_j
    exact (mul_eq_zero.mp hvan_j).resolve_left hφ0

private lemma hasDerivAt_comp_quad_iter {m : ℝ → ℝ} {h_ctr u : ℝ} {k : ℕ}
    (hm : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) m (h_ctr + u ^ 2)) :
    HasDerivAt (fun t => iteratedDeriv k m (h_ctr + t ^ 2))
      ((2 * u) * iteratedDeriv (k + 1) m (h_ctr + u ^ 2)) u := by
  have hk_at : ContDiffAt ℝ (1 : WithTop ℕ∞) (iteratedDeriv k m) (h_ctr + u ^ 2) :=
    contDiffAt_iteratedDeriv (n := 1) (k := k) (hm.of_le (by norm_cast; omega))
  have hd_q : HasDerivAt (fun t : ℝ => h_ctr + t ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add h_ctr
  have hd_c := (hk_at.differentiableAt (by simp)).hasDerivAt.comp u hd_q
  rw [Function.comp_def, ← iteratedDeriv_succ, mul_comm] at hd_c
  exact hd_c

lemma comp_quad_deriv_ev {m : ℝ → ℝ} {h_ctr u₀ : ℝ}
    (hm : ContDiffAt ℝ (5 : WithTop ℕ∞) m (h_ctr + u₀ ^ 2)) :
    (∀ᶠ u in nhds u₀,
      iteratedDeriv 1 (fun t => m (h_ctr + t ^ 2)) u =
        (2 * u) * iteratedDeriv 1 m (h_ctr + u ^ 2) ∧
      iteratedDeriv 2 (fun t => m (h_ctr + t ^ 2)) u =
        2 * iteratedDeriv 1 m (h_ctr + u ^ 2) + (2 * u) ^ 2 * iteratedDeriv 2 m (h_ctr + u ^ 2) ∧
      iteratedDeriv 3 (fun t => m (h_ctr + t ^ 2)) u =
        12 * u * iteratedDeriv 2 m (h_ctr + u ^ 2) + (2 * u) ^ 3 * iteratedDeriv 3 m (h_ctr + u ^ 2)) ∧
    iteratedDeriv 4 (fun t => m (h_ctr + t ^ 2)) u₀ =
      12 * iteratedDeriv 2 m (h_ctr + u₀ ^ 2) +
        48 * u₀ ^ 2 * iteratedDeriv 3 m (h_ctr + u₀ ^ 2) +
        (2 * u₀) ^ 4 * iteratedDeriv 4 m (h_ctr + u₀ ^ 2) := by
  have hm_nhds : ∀ᶠ x in nhds (h_ctr + u₀ ^ 2), ContDiffAt ℝ (5 : WithTop ℕ∞) m x :=
    hm.eventually (by simp)
  have h_u_ev : ∀ᶠ u in nhds u₀, ContDiffAt ℝ (5 : WithTop ℕ∞) m (h_ctr + u ^ 2) :=
    (by fun_prop : Continuous fun u : ℝ => h_ctr + u ^ 2).continuousAt.eventually hm_nhds
  have h1_ev : ∀ᶠ u in nhds u₀,
      iteratedDeriv 1 (fun t => m (h_ctr + t ^ 2)) u =
        (2 * u) * iteratedDeriv 1 m (h_ctr + u ^ 2) := by
    filter_upwards [h_u_ev] with u hu
    simpa [iteratedDeriv_one] using
      (hasDerivAt_comp_quad_iter (k := 0) (hu.of_le (by norm_cast))).deriv
  have h2_ev : ∀ᶠ u in nhds u₀,
      iteratedDeriv 2 (fun t => m (h_ctr + t ^ 2)) u =
        2 * iteratedDeriv 1 m (h_ctr + u ^ 2) + (2 * u) ^ 2 * iteratedDeriv 2 m (h_ctr + u ^ 2) := by
    filter_upwards [h1_ev.eventually_nhds, h_u_ev] with u hu1 hu
    have h_lin : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have h_rhs := h_lin.mul (hasDerivAt_comp_quad_iter (k := 1) (hu.of_le (by norm_cast)))
    have h_eq : deriv (iteratedDeriv 1 (fun t => m (h_ctr + t ^ 2))) u =
        deriv (fun t => (2 * t) * iteratedDeriv 1 m (h_ctr + t ^ 2)) u :=
      Filter.EventuallyEq.deriv_eq hu1
    have h_rhs' : HasDerivAt (fun t => (2 * t) * iteratedDeriv 1 m (h_ctr + t ^ 2))
        (2 * iteratedDeriv 1 m (h_ctr + u ^ 2) + 2 * u * (2 * u * iteratedDeriv (1 + 1) m (h_ctr + u ^ 2))) u :=
      h_rhs
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, h_eq, h_rhs'.deriv]
    ring
  have h3_ev : ∀ᶠ u in nhds u₀,
      iteratedDeriv 3 (fun t => m (h_ctr + t ^ 2)) u =
        12 * u * iteratedDeriv 2 m (h_ctr + u ^ 2) + (2 * u) ^ 3 * iteratedDeriv 3 m (h_ctr + u ^ 2) := by
    filter_upwards [h2_ev.eventually_nhds, h_u_ev] with u hu2 hu
    have h_d1 := (hasDerivAt_comp_quad_iter (k := 1) (hu.of_le (by norm_cast))).const_mul (2 : ℝ)
    have h_d2_sq : HasDerivAt (fun t : ℝ => (2 * t) ^ 2) (8 * u) u := by
      have hd1 : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      convert hd1.pow 2 using 1; ring
    have h_rhs := h_d1.add (h_d2_sq.mul (hasDerivAt_comp_quad_iter (k := 2) (hu.of_le (by norm_cast))))
    have h_eq : deriv (iteratedDeriv 2 (fun t => m (h_ctr + t ^ 2))) u =
        deriv (fun t => 2 * iteratedDeriv 1 m (h_ctr + t ^ 2) +
          (2 * t) ^ 2 * iteratedDeriv 2 m (h_ctr + t ^ 2)) u :=
      Filter.EventuallyEq.deriv_eq hu2
    have h_rhs' : HasDerivAt (fun t => 2 * iteratedDeriv 1 m (h_ctr + t ^ 2) +
        (2 * t) ^ 2 * iteratedDeriv 2 m (h_ctr + t ^ 2)) _ u :=
      h_rhs
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, h_eq, h_rhs'.deriv]
    ring
  have h4 : iteratedDeriv 4 (fun t => m (h_ctr + t ^ 2)) u₀ =
      12 * iteratedDeriv 2 m (h_ctr + u₀ ^ 2) +
        48 * u₀ ^ 2 * iteratedDeriv 3 m (h_ctr + u₀ ^ 2) +
        (2 * u₀) ^ 4 * iteratedDeriv 4 m (h_ctr + u₀ ^ 2) := by
    have h_d2_lin : HasDerivAt (fun t : ℝ => 12 * t) 12 u₀ := by
      simpa using (hasDerivAt_id u₀).const_mul (12 : ℝ)
    have h_d2 := h_d2_lin.mul (hasDerivAt_comp_quad_iter (k := 2) (hm.of_le (by norm_cast)))
    have h_d3_cu : HasDerivAt (fun t : ℝ => (2 * t) ^ 3) (24 * u₀ ^ 2) u₀ := by
      have hd1 : HasDerivAt (fun t : ℝ => 2 * t) 2 u₀ := by
        simpa using (hasDerivAt_id u₀).const_mul (2 : ℝ)
      convert hd1.pow 3 using 1; ring
    have h_rhs := h_d2.add (h_d3_cu.mul (hasDerivAt_comp_quad_iter (k := 3) (hm.of_le (by norm_cast))))
    have h_eq : deriv (iteratedDeriv 3 (fun t => m (h_ctr + t ^ 2))) u₀ =
        deriv (fun t => 12 * t * iteratedDeriv 2 m (h_ctr + t ^ 2) +
          (2 * t) ^ 3 * iteratedDeriv 3 m (h_ctr + t ^ 2)) u₀ :=
      Filter.EventuallyEq.deriv_eq h3_ev
    have h_rhs' : HasDerivAt (fun t => 12 * t * iteratedDeriv 2 m (h_ctr + t ^ 2) +
        (2 * t) ^ 3 * iteratedDeriv 3 m (h_ctr + t ^ 2)) _ u₀ :=
      h_rhs
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, h_eq, h_rhs'.deriv]
    ring
  refine ⟨?_, h4⟩
  filter_upwards [h1_ev, h2_ev, h3_ev] with u h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma iteratedDeriv_comp_quad_reg_le3 {m : ℝ → ℝ} {h_ctr u₀ : ℝ} {k : ℕ}
    (hu₀ : u₀ ≠ 0) (hm : ContDiffAt ℝ (⊤ : ℕ∞) m (h_ctr + u₀ ^ 2))
    (hk : k ≤ 3) (hvan : ∀ j < k, iteratedDeriv j (fun u => m (h_ctr + u ^ 2)) u₀ = 0) :
    ∀ j < k, iteratedDeriv j m (h_ctr + u₀ ^ 2) = 0 := by
  have hev := (comp_quad_deriv_ev (hm.of_le (by simp))).1.self_of_nhds
  have hm0 : 0 < k → iteratedDeriv 0 m (h_ctr + u₀ ^ 2) = 0 := fun hk0 => by
    simpa [iteratedDeriv_zero] using hvan 0 hk0
  have hm1 : 1 < k → iteratedDeriv 1 m (h_ctr + u₀ ^ 2) = 0 := fun hk1 => by
    have h1 := hvan 1 hk1
    rw [hev.1] at h1
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hu₀)
  have hm2 : 2 < k → iteratedDeriv 2 m (h_ctr + u₀ ^ 2) = 0 := fun hk2 => by
    have h2 := hvan 2 hk2
    rw [hev.2.1, hm1 (lt_trans one_lt_two hk2), mul_zero, zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 (mul_ne_zero two_ne_zero hu₀))
  intro j hj
  match j with
  | 0 => exact hm0 hj
  | 1 => exact hm1 hj
  | 2 => exact hm2 hj
  | _ + 3 => omega

lemma iteratedDeriv_comp_quad_ctr_le3 {m : ℝ → ℝ} {h_ctr : ℝ} {k : ℕ}
    (hm : ContDiffAt ℝ (⊤ : ℕ∞) m h_ctr)
    (hk : k ≤ 3) (hvan : ∀ j < 2 * k, iteratedDeriv j (fun u => m (h_ctr + u ^ 2)) 0 = 0) :
    ∀ j < k, iteratedDeriv j m h_ctr = 0 := by
  have hm' : ContDiffAt ℝ (5 : WithTop ℕ∞) m (h_ctr + (0 : ℝ) ^ 2) := by
    simpa using hm.of_le (by simp)
  have hev := comp_quad_deriv_ev hm'
  have hev0 := hev.1.self_of_nhds
  have h4 := hev.2
  simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 4 ≠ 0), add_zero, mul_zero, zero_mul] at hev0 h4
  intro j hj
  match j with
  | 0 => simpa [iteratedDeriv_zero] using hvan 0 (by omega)
  | 1 =>
    have h2 := hvan 2 (by omega)
    rw [hev0.2.1] at h2
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  | 2 =>
    have h4_0 := hvan 4 (by omega)
    rw [h4] at h4_0
    exact (mul_eq_zero.mp h4_0).resolve_left (by norm_num)
  | _ + 3 => omega

noncomputable def c_fac (b₀ c₀ s c u : ℝ) : ℝ :=
  Real.sqrt (wellPlim b₀ c₀ s c / wellCp b₀ c₀ s c) *
    K_norm (wellLam b₀ c₀ s c) 0 (u ^ 2 / wellCp b₀ c₀ s c)

lemma c_fac_pos {b₀ c₀ s c u : ℝ} (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c) (hu : u ^ 2 < -wellHctr b₀ c₀ s c) :
    0 < c_fac b₀ c₀ s c u := by
  obtain ⟨hp, hc, _, _, _, _, h0⟩ := wellModel_scaling hval hs havail
  have hK_mem : u ^ 2 / wellCp b₀ c₀ s c ∈ Set.Ico 0 (h_bnd (wellLam b₀ c₀ s c)) := by
    refine ⟨div_nonneg (sq_nonneg u) hc.le, ?_⟩
    rw [div_lt_iff₀ hc]
    linarith [h0]
  exact mul_pos (Real.sqrt_pos.2 (div_pos hp hc)) (K_norm_pos hK_mem)

lemma c_fac_smooth_at {b₀ c₀ s c u₀ : ℝ} (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1)
    (havail : ¬ isUnavailableSide b₀ c₀ s c) (hu₀ : u₀ ^ 2 < -wellHctr b₀ c₀ s c) :
    ContDiffAt ℝ (⊤ : ℕ∞) (c_fac b₀ c₀ s c) u₀ := by
  have hmRatio_1 : ∀ h : ℝ, mRatio b₀ c₀ s c 1 0 0 h = 1 := fun h => by simp [mRatio]
  have h_pos_case : ∀ v₀ : ℝ, 0 < v₀ → v₀ ^ 2 < -wellHctr b₀ c₀ s c →
      ContDiffAt ℝ (⊤ : ℕ∞) (c_fac b₀ c₀ s c) v₀ := by
    intro v₀ hv₀_pos hv₀_lt
    obtain ⟨U_fp, U_w, r_μ, r_u, δ_e, T₀, e_ctr, P_reg, T_reg, Q_reg, solMap,
        hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, _, _, _, _, _, _, _, hQ_cd, _, _, _, _, hQ0, _⟩ :=
      exists_Q_reg hval hs havail (1, 0, 0) hv₀_pos hv₀_lt
    have hdom_open : IsOpen ((U_fp ×ˢ U_w) ×ˢ (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball v₀ r_u)) :=
      (hU_fp.prod hU_w).prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
    have h_emb : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ => ((baseFParam b₀ c₀ s c, ((1 : ℝ), (0 : ℝ), (0 : ℝ))), (0 : ℝ), u))
        (Metric.ball v₀ r_u) :=
      contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id)
    have hQ_1d : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u => Q_reg ((baseFParam b₀ c₀ s c, (1, 0, 0)), 0, u)) (Metric.ball v₀ r_u) :=
      hQ_cd.comp h_emb fun u hu => Set.mk_mem_prod (Set.mk_mem_prod hfp₀ hw₀)
        (Set.mk_mem_prod (Metric.mem_ball_self hr_μ) hu)
    have hQ_at : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun u => Q_reg ((baseFParam b₀ c₀ s c, (1, 0, 0)), 0, u)) v₀ :=
      hQ_1d.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_u))
    have hdiv_at : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun u => Q_reg ((baseFParam b₀ c₀ s c, (1, 0, 0)), 0, u) / u) v₀ :=
      hQ_at.div contDiffAt_id hv₀_pos.ne'
    refine hdiv_at.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_u),
      (isOpen_Ioi (a := (0 : ℝ))).mem_nhds hv₀_pos] with u hu hu_pos
    rw [hQ0 (1, 0, 0) hw₀ u hu, hmRatio_1, mul_one, c_fac]
    have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp hu_pos).ne'
    field_simp [hu_ne]
  rcases lt_trichotomy u₀ 0 with hlt | rfl | hgt
  · have hpos := h_pos_case (-u₀) (neg_pos.2 hlt) (by simpa using hu₀)
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => c_fac b₀ c₀ s c (-u)) u₀ :=
      hpos.comp u₀ contDiffAt_id.neg
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards with u
    simp [c_fac]
  · obtain ⟨U_fp, U_w, r_μ, r_u, δ_e, e_ctr, P_ctr, T_ctr, Q_ctr,
        hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, _, _, _, _, _, _, hQ_cd, _, _, _, hQ0, _⟩ :=
      exists_Q_ctr hval hs havail (1, 0, 0)
    have h_emb : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ => ((baseFParam b₀ c₀ s c, ((1 : ℝ), (0 : ℝ), (0 : ℝ))), (0 : ℝ), u))
        (Metric.ball 0 r_u) :=
      contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id)
    have hQ_1d : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u => Q_ctr ((baseFParam b₀ c₀ s c, (1, 0, 0)), 0, u)) (Metric.ball 0 r_u) :=
      hQ_cd.comp h_emb fun u hu => Set.mk_mem_prod (Set.mk_mem_prod hfp₀ hw₀)
        (Set.mk_mem_prod (Metric.mem_ball_self hr_μ) hu)
    have hQ_at : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun u => Q_ctr ((baseFParam b₀ c₀ s c, (1, 0, 0)), 0, u)) 0 :=
      hQ_1d.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_u))
    refine hQ_at.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_u)] with u hu
    rw [hQ0 (1, 0, 0) hw₀ u hu, hmRatio_1, mul_one, c_fac]
  · exact h_pos_case u₀ hgt hu₀

private lemma iteratedDeriv_eq_zero_of_lt_returnMultiplicity {P : ℝ → ℝ} {j : ℕ}
    (hj : (j : ℕ∞) < returnMultiplicity P) :
    iteratedDeriv j (fun s => P s - s) 0 = 0 := by
  by_contra hne
  have hmem : (j : ℕ∞) ∈
      {m : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = m ∧ iteratedDeriv n (fun s => P s - s) 0 ≠ 0} :=
    ⟨j, rfl, hne⟩
  exact not_le_of_gt hj (sInf_le hmem)

private lemma reg_vanish_of_singleOval {b₀ c₀ s c u₀ r_μ r_u δ_e T₀ : ℝ}
    {U_fp : Set FParam} {U_w : Set (ℝ × ℝ × ℝ)} {e_ctr : FParam → ℝ}
    {P_reg T_reg Q_reg : (FParam × ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ}
    {solMap : (FParam × (ℝ × ℝ × ℝ) × ℝ) × ℝ × ℝ → C(Set.Icc (-1) (T₀ + 1), ℝ × ℝ)}
    (he_prop : ∀ fp ∈ U_fp, 0 < fp 0 ∧ 0 < e_ctr fp ∧ U_fam fp ((e_ctr fp) ^ (fp 0)) = 0 ∧
      deriv (F_fam fp) (e_ctr fp) < 0 ∧
      ∀ e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e,
        U_fam fp (e ^ (fp 0)) = 0 → e = e_ctr fp)
    (hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) P_reg ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball u₀ r_u)))
    (hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_reg ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball u₀ r_u)))
    (hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Q_reg ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball u₀ r_u)))
    (hPQ : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball 0 r_μ, ∀ u ∈ Metric.ball u₀ r_u,
      P_reg ((fp, w), μ, u) - u = μ * Q_reg ((fp, w), μ, u))
    (hu_pos : ∀ u ∈ Metric.ball u₀ r_u, 0 < u ∧ u ^ 2 < -wellHctr b₀ c₀ s c)
    (hode_all : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball 0 r_μ, ∀ u ∈ Metric.ball u₀ r_u,
      let q := ((fp, w), μ, u)
      let sol := fun t => if ht : t ∈ Set.Icc (-1) (T₀ + 1) then
        solMap ((fp, w, μ), e_ctr fp, u) ⟨t, ht⟩ else (0, 0)
      0 < T_reg q ∧ T_reg q < T₀ + 1 ∧ 0 < P_reg q ∧
      (∀ t ∈ Set.Icc 0 (T_reg q),
        HasDerivAt sol (lienardRHS ((fp, w, μ), sol t)) t ∧ 0 < (sol t).1) ∧
      (∀ t ∈ Set.Icc 0 (T₀ + 1), 0 < (sol t).1) ∧
      sol 0 = (e_ctr fp, u) ∧ sol (T_reg q) = (e_ctr fp, P_reg q) ∧
      (∀ t ∈ Set.Ioo 0 (T_reg q), (sol t).1 = e_ctr fp → (sol t).2 < 0))
    {lp : LienardParams} {wr : WellRootData lp} {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ)
    {w : ℝ × ℝ × ℝ} {μ : ℝ}
    (hfp_mem : lpToFParam lp ∈ U_fp) (hw_mem : w ∈ U_w) (hμ_mem : μ ∈ Metric.ball 0 r_μ)
    (hμ_ne : μ ≠ 0) (hA : lp.A = μ * w.1) (hB : lp.B = μ * w.2.1) (hC : lp.C = μ * w.2.2)
    (he_ball : so.e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e)
    (hu_mem : so.v_pos so.e ∈ Metric.ball u₀ r_u) :
    ∀ j < (min (3 : ℕ∞) (limitCycleMultiplicity (normalField lp.toNormalParams) Γ)).toNat,
      iteratedDeriv j (fun u => Q_reg ((lpToFParam lp, w), μ, u)) (so.v_pos so.e) = 0 := by
  have hlink := regReturn_singleOval_link he_prop hP_cd hT_cd hPQ hu_pos hode_all
    lp wr so hfp_mem hw_mem hμ_mem hA hB hC he_ball hu_mem
  let u_Γ := so.v_pos so.e
  let δ' := r_u - dist u_Γ u₀
  have hδ' : 0 < δ' := sub_pos.2 (Metric.mem_ball.1 hu_mem)
  have hu_sub : ∀ u ∈ Set.Ioo (u_Γ - δ') (u_Γ + δ'), u ∈ Metric.ball u₀ r_u := by
    intro u hu
    rw [Metric.mem_ball, Real.dist_eq]
    have hab : |u - u_Γ| < δ' := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have htri : |u - u₀| ≤ |u - u_Γ| + |u_Γ - u₀| := by
      have := abs_add_le (u - u_Γ) (u_Γ - u₀)
      simpa [sub_eq_add_neg, add_assoc] using this
    dsimp only [δ'] at hδ' hab
    rw [Metric.mem_ball, Real.dist_eq] at hu_mem
    rw [Real.dist_eq] at hδ' hab
    linarith [htri, hab]
  obtain ⟨δ'', hδ''_mem, hret⟩ := hlink.2.2.2.2 hδ' hu_sub
  have hmult_eq : limitCycleMultiplicity (normalField lp.toNormalParams) Γ =
      returnMultiplicity (fun s_u => P_reg ((lpToFParam lp, w), μ, u_Γ + s_u) - u_Γ) :=
    limitCycleMultiplicity_eq_returnMultiplicity hret
  have hQ_1d : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => Q_reg ((lpToFParam lp, w), μ, u)) (Metric.ball u₀ r_u) :=
    hQ_cd.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
      (fun u hu => Set.mk_mem_prod (Set.mk_mem_prod hfp_mem hw_mem) (Set.mk_mem_prod hμ_mem hu))
  have hQ_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_Γ :=
    hQ_1d.contDiffAt (Metric.isOpen_ball.mem_nhds hu_mem)
  have hQ_at' : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => Q_reg ((lpToFParam lp, w), μ, u)) (u_Γ + 0) := by
    rwa [add_zero]
  have hQ_shift : ContDiffAt ℝ (⊤ : ℕ∞) (fun s_u => Q_reg ((lpToFParam lp, w), μ, u_Γ + s_u)) 0 :=
    hQ_at'.comp 0 ((contDiffAt_const (c := u_Γ)).add (contDiffAt_id (𝕜 := ℝ)))
  intro j hj
  have hj_lt : (j : ℕ∞) < returnMultiplicity
      (fun s_u => P_reg ((lpToFParam lp, w), μ, u_Γ + s_u) - u_Γ) := by
    rw [← hmult_eq]
    have hne : min (3 : ℕ∞) (limitCycleMultiplicity (normalField lp.toNormalParams) Γ) ≠ ⊤ :=
      ((min_le_left _ _).trans_lt (by decide)).ne
    have hcast : ((min (3 : ℕ∞) (limitCycleMultiplicity (normalField lp.toNormalParams) Γ)).toNat : ℕ∞) =
        min (3 : ℕ∞) (limitCycleMultiplicity (normalField lp.toNormalParams) Γ) :=
      ENat.coe_toNat hne
    have hj_enat : (j : ℕ∞) < min (3 : ℕ∞) (limitCycleMultiplicity (normalField lp.toNormalParams) Γ) := by
      rw [← hcast]
      exact Nat.cast_lt.2 hj
    exact lt_of_lt_of_le hj_enat (min_le_right _ _)
  have hvan0 := iteratedDeriv_eq_zero_of_lt_returnMultiplicity hj_lt
  have hev : (fun s_u => (P_reg ((lpToFParam lp, w), μ, u_Γ + s_u) - u_Γ) - s_u) =ᶠ[nhds 0]
      (fun s_u => μ * Q_reg ((lpToFParam lp, w), μ, u_Γ + s_u)) := by
    filter_upwards [(Metric.isOpen_ball (x := u₀) (ε := r_u)).preimage
      (continuous_const.add continuous_id) |>.mem_nhds (by simpa using hu_mem)] with s_u hs_u
    have := hPQ (lpToFParam lp) hfp_mem w hw_mem μ hμ_mem (u_Γ + s_u) hs_u
    linarith
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul μ (hQ_shift.of_le (by simp))] at hvan0
  have h_eq : iteratedDeriv j (fun s_u => Q_reg ((lpToFParam lp, w), μ, u_Γ + s_u)) 0 =
      iteratedDeriv j (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_Γ := by
    rw [iteratedDeriv_comp_const_add j (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_Γ]
    simp
  rw [← h_eq]
  exact (mul_eq_zero.mp hvan0).resolve_left hμ_ne

theorem lem_mult_regular {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (w₀ : ℝ × ℝ × ℝ) {u₀ : ℝ} (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ ^ 2 < -wellHctr b₀ c₀ s c)
    (lp : ℕ → LienardParams) (wr : ∀ n, WellRootData (lp n))
    (w : ℕ → ℝ × ℝ × ℝ) (μ : ℕ → ℝ) (S : ℕ → Finset (Set (ℝ × ℝ)))
    (so : ∀ n, ∀ Γ ∈ S n, SingleOval (lp n) (wr n) Γ)
    (hfp_lim : Filter.Tendsto (fun n => lpToFParam (lp n)) Filter.atTop (nhds (baseFParam b₀ c₀ s c)))
    (hw_lim : Filter.Tendsto w Filter.atTop (nhds w₀))
    (hμ_lim : Filter.Tendsto μ Filter.atTop (nhds 0)) (hμ_ne : ∀ n, μ n ≠ 0)
    (hA : ∀ n, (lp n).A = μ n * (w n).1)
    (hB : ∀ n, (lp n).B = μ n * (w n).2.1)
    (hC : ∀ n, (lp n).C = μ n * (w n).2.2)
    (he_lim : Filter.Tendsto (fun n => (wr n).p_ν ^ (1 / (lp n).k)) Filter.atTop
      (nhds (Real.sqrt (wellPlim b₀ c₀ s c))))
    (hu_lim : ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      ∀ Γ (hΓ : Γ ∈ S n), |(so n Γ hΓ).v_pos (so n Γ hΓ).e - u₀| < ε)
    (hmult : ∀ n, ∀ Γ ∈ S n,
      1 ≤ limitCycleMultiplicity (normalField (lp n).toNormalParams) Γ)
    {hwt : ℕ} (hj : ∀ᶠ n in Filter.atTop,
      hwt ≤ ∑ Γ ∈ S n, (min (3 : ℕ∞) (limitCycleMultiplicity (normalField (lp n).toNormalParams) Γ)).toNat) :
    ∀ k < min 3 hwt,
      iteratedDeriv k (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) (wellHctr b₀ c₀ s c + u₀ ^ 2) = 0 := by
  set fp₀ := baseFParam b₀ c₀ s c
  obtain ⟨U_fp, U_w, r_μ, r_u, δ_e, T₀, e_ctr, P_reg, T_reg, Q_reg, solMap,
      hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, hδ_e, _, _, _, he_prop,
      hP_cd, hT_cd, hQ_cd, _, _, hu_pos, hPQ, hQ0, hode_all⟩ :=
    exists_Q_reg hval hs havail w₀ hu₀_pos hu₀_lt
  have hQ_van : ∀ k < min 3 hwt,
      iteratedDeriv k (fun u => Q_reg ((fp₀, w₀), 0, u)) u₀ = 0 := by
    intro k hk
    have hM_ge : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hM_le3 : k + 1 ≤ 3 := by omega
    have hM_le_wt : k + 1 ≤ hwt := by omega
    let Q_reassoc : ((FParam × ℝ × ℝ × ℝ) × ℝ) × ℝ → ℝ := fun q => Q_reg (q.1.1, q.1.2, q.2)
    have hQ_re_cd : ContDiffOn ℝ (⊤ : ℕ∞) Q_reassoc
        (((U_fp ×ˢ U_w) ×ˢ Metric.ball (0 : ℝ) r_μ) ×ˢ Metric.ball u₀ r_u) := by
      refine hQ_cd.comp
        ((contDiffOn_fst.comp contDiffOn_fst (fun _ _ => Set.mem_univ _)).prodMk
          ((contDiffOn_snd.comp contDiffOn_fst (fun _ _ => Set.mem_univ _)).prodMk contDiffOn_snd)) ?_
      rintro ⟨⟨p, μ_val⟩, u⟩ ⟨⟨hp, hμv⟩, hu⟩
      exact Set.mk_mem_prod hp (Set.mk_mem_prod hμv hu)
    have hcont : ContinuousOn (fun q : ((FParam × ℝ × ℝ × ℝ) × ℝ) × ℝ =>
        iteratedDeriv k (fun t => Q_reg (q.1.1, q.1.2, t)) q.2)
        (((U_fp ×ˢ U_w) ×ˢ Metric.ball (0 : ℝ) r_μ) ×ˢ Metric.ball u₀ r_u) :=
      iteratedDeriv_param_continuous ((hU_fp.prod hU_w).prod Metric.isOpen_ball)
        Metric.isOpen_ball hQ_re_cd k
    have hseq : ∀ m : ℕ, ∃ n ≥ m, ∃ ξ ∈ Metric.ball u₀ (min (r_u / 2) (1 / ((m : ℝ) + 1))),
        lpToFParam (lp n) ∈ U_fp ∧ w n ∈ U_w ∧ μ n ∈ Metric.ball (0 : ℝ) r_μ ∧
        iteratedDeriv k (fun u => Q_reg ((lpToFParam (lp n), w n), μ n, u)) ξ = 0 := by
      intro m
      let δ_m := min (r_u / 2) (1 / ((m : ℝ) + 1))
      have hδ_m_pos : 0 < δ_m := lt_min (half_pos hr_u) (by positivity)
      have hδ_m_lt : δ_m < r_u := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_u)
      have hev_all : ∀ᶠ n in Filter.atTop, m ≤ n ∧
          lpToFParam (lp n) ∈ U_fp ∧ w n ∈ U_w ∧ μ n ∈ Metric.ball (0 : ℝ) r_μ ∧
          (wr n).p_ν ^ (1 / (lp n).k) ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e ∧
          (∀ Γ (hΓ : Γ ∈ S n), |(so n Γ hΓ).v_pos (so n Γ hΓ).e - u₀| < δ_m) ∧
          k + 1 ≤ ∑ Γ ∈ S n, (min (3 : ℕ∞) (limitCycleMultiplicity (normalField (lp n).toNormalParams) Γ)).toNat := by
        refine (Filter.eventually_ge_atTop m).and ((hfp_lim.eventually (hU_fp.mem_nhds hfp₀)).and
          ((hw_lim.eventually (hU_w.mem_nhds hw₀)).and
          ((hμ_lim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_μ))).and
          ((he_lim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_e))).and
          ((hu_lim δ_m hδ_m_pos).and (hj.mono fun _ h => hM_le_wt.trans h))))))
      obtain ⟨n, hn_ge, hfp_n, hw_n, hμ_n, he_n, hu_n, hsum_n⟩ := hev_all.exists
      let u_of : Set (ℝ × ℝ) → ℝ := fun Γ =>
        if hΓ : Γ ∈ S n then (so n Γ hΓ).v_pos (so n Γ hΓ).e else 0
      let wt_of : Set (ℝ × ℝ) → ℕ := fun Γ =>
        (min (3 : ℕ∞) (limitCycleMultiplicity (normalField (lp n).toNormalParams) Γ)).toNat
      let w_u : ℝ → ℕ := fun u => ∑ Γ ∈ (S n).filter (fun Γ => u_of Γ = u), wt_of Γ
      have hu_inj : Set.InjOn u_of (S n) := by
        intro Γ₁ hΓ₁ Γ₂ hΓ₂ h_eq
        have hΓ₁' : Γ₁ ∈ S n := hΓ₁
        have hΓ₂' : Γ₂ ∈ S n := hΓ₂
        let hs1 := so n Γ₁ hΓ₁'
        let hs2 := so n Γ₂ hΓ₂'
        have he12 : hs1.e = hs2.e := by rw [hs1.he_eq, hs2.he_eq]
        dsimp only [u_of] at h_eq
        rw [dif_pos hΓ₁', dif_pos hΓ₂'] at h_eq
        exact singleOval_v_pos_e_inj hs1 hs2 he12 h_eq
      have hwu_eq : ∀ Γ ∈ S n, w_u (u_of Γ) = wt_of Γ := by
        intro Γ hΓ
        dsimp only [w_u]
        have hf_eq : (S n).filter (fun Γ' => u_of Γ' = u_of Γ) = {Γ} := by
          ext Γ'
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hΓ', heq⟩ => hu_inj hΓ' hΓ heq, fun h => by subst h; exact ⟨hΓ, rfl⟩⟩
        rw [hf_eq, Finset.sum_singleton]
      have hS_u_mem : ∀ u ∈ (S n).image u_of, u ∈ Set.Ioo (u₀ - δ_m) (u₀ + δ_m) := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨Γ, hΓ, rfl⟩
        dsimp only [u_of]
        rw [dif_pos hΓ]
        have hlt := hu_n Γ hΓ
        exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      have hQ_sub : ContDiffOn ℝ (3 : ℕ) (fun u => Q_reg ((lpToFParam (lp n), w n), μ n, u))
          (Set.Ioo (u₀ - δ_m) (u₀ + δ_m)) := by
        have hcd := hQ_cd.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
          (fun u (hu : u ∈ Set.Ioo (u₀ - δ_m) (u₀ + δ_m)) =>
            Set.mk_mem_prod (Set.mk_mem_prod hfp_n hw_n) (Set.mk_mem_prod hμ_n
              (Metric.ball_subset_ball hδ_m_lt.le
                (by dsimp; rw [Metric.mem_ball, Real.dist_eq]; exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩))))
        exact hcd.of_le (by simp)
      have hwu_van : ∀ u ∈ (S n).image u_of,
          1 ≤ w_u u ∧ ∀ j < w_u u, iteratedDeriv j (fun t => Q_reg ((lpToFParam (lp n), w n), μ n, t)) u = 0 := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨Γ, hΓ, rfl⟩
        rw [hwu_eq Γ hΓ]
        have h1_le : 1 ≤ wt_of Γ := by
          have hm1 := hmult n Γ hΓ
          have hmin1 : (1 : ℕ∞) ≤ min (3 : ℕ∞) (limitCycleMultiplicity (normalField (lp n).toNormalParams) Γ) :=
            le_min (by decide) hm1
          have hne : min (3 : ℕ∞) (limitCycleMultiplicity (normalField (lp n).toNormalParams) Γ) ≠ ⊤ :=
            ((min_le_left _ _).trans_lt (by decide)).ne
          have hcast : ((wt_of Γ : ℕ) : ℕ∞) =
              min (3 : ℕ∞) (limitCycleMultiplicity (normalField (lp n).toNormalParams) Γ) :=
            ENat.coe_toNat hne
          rw [← hcast] at hmin1
          exact Nat.cast_le.1 hmin1
        refine ⟨h1_le, ?_⟩
        let hsΓ := so n Γ hΓ
        have he_b : hsΓ.e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e := by
          rw [hsΓ.he_eq]; exact he_n
        have hu_b : hsΓ.v_pos hsΓ.e ∈ Metric.ball u₀ r_u := by
          have hlt := hu_n Γ hΓ
          rw [Metric.mem_ball, Real.dist_eq]
          exact lt_trans hlt hδ_m_lt
        have hvan := reg_vanish_of_singleOval he_prop hP_cd hT_cd hQ_cd hPQ hu_pos hode_all
          hsΓ hfp_n hw_n hμ_n (hμ_ne n) (hA n) (hB n) (hC n) he_b hu_b
        dsimp only [u_of]
        rw [dif_pos hΓ]
        exact hvan
      have hsum_u : k + 1 ≤ ∑ u ∈ (S n).image u_of, w_u u := by
        rw [Finset.sum_image (fun Γ₁ hΓ₁ Γ₂ hΓ₂ heq => hu_inj hΓ₁ hΓ₂ heq)]
        refine hsum_n.trans_eq (Finset.sum_congr rfl fun Γ hΓ => (hwu_eq Γ hΓ).symm)
      obtain ⟨ξ, hξ_mem, hξ_van⟩ := exists_iteratedDeriv_eq_zero_of_multiplicity_sum
        (a := u₀ - δ_m) (b := u₀ + δ_m) (by linarith) hQ_sub hS_u_mem hwu_van hM_ge hM_le3 hsum_u
      have hξ_ball : ξ ∈ Metric.ball u₀ δ_m := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact abs_lt.2 ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
      exact ⟨n, hn_ge, ξ, hξ_ball, hfp_n, hw_n, hμ_n, by simpa using hξ_van⟩
    choose n_seq hn_ge ξ_seq hξ_ball hfp_seq hw_seq hμ_seq hξ_van using hseq
    have hn_tendsto : Filter.Tendsto n_seq Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono hn_ge Filter.tendsto_id
    have hξ_tendsto : Filter.Tendsto ξ_seq Filter.atTop (nhds u₀) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      filter_upwards [Filter.eventually_ge_atTop N] with m hm
      have h1 := Metric.mem_ball.1 (hξ_ball m)
      have h2 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      exact lt_of_lt_of_le (lt_of_lt_of_le h1 (min_le_right _ _)) (h2.trans hN.le)
    have hq_tendsto : Filter.Tendsto (fun m => (((lpToFParam (lp (n_seq m)), w (n_seq m)), μ (n_seq m)), ξ_seq m))
        Filter.atTop (nhds (((fp₀, w₀), (0 : ℝ)), u₀)) := by
      simpa only [← nhds_prod_eq, Function.comp_def] using
        (((hfp_lim.comp hn_tendsto).prodMk (hw_lim.comp hn_tendsto)).prodMk (hμ_lim.comp hn_tendsto)).prodMk hξ_tendsto
    have hpt_mem : (((fp₀, w₀), (0 : ℝ)), u₀) ∈
        (((U_fp ×ˢ U_w) ×ˢ Metric.ball (0 : ℝ) r_μ) ×ˢ Metric.ball u₀ r_u) :=
      Set.mk_mem_prod (Set.mk_mem_prod (Set.mk_mem_prod hfp₀ hw₀) (Metric.mem_ball_self hr_μ))
        (Metric.mem_ball_self hr_u)
    have hca : Filter.Tendsto (fun m => iteratedDeriv k (fun t => Q_reg ((lpToFParam (lp (n_seq m)), w (n_seq m)), μ (n_seq m), t)) (ξ_seq m))
        Filter.atTop (nhds (iteratedDeriv k (fun u => Q_reg ((fp₀, w₀), 0, u)) u₀)) :=
      (hcont.continuousAt (((hU_fp.prod hU_w).prod Metric.isOpen_ball |>.prod Metric.isOpen_ball).mem_nhds hpt_mem)).tendsto.comp hq_tendsto
    have hconst0 : Filter.Tendsto (fun m => iteratedDeriv k (fun t => Q_reg ((lpToFParam (lp (n_seq m)), w (n_seq m)), μ (n_seq m), t)) (ξ_seq m))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr fun m => (hξ_van m).symm
    exact tendsto_nhds_unique hca hconst0
  have hQ_prod : (fun u => Q_reg ((fp₀, w₀), 0, u)) =ᶠ[nhds u₀]
      (fun u => (u * c_fac b₀ c₀ s c u) * mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 (wellHctr b₀ c₀ s c + u ^ 2)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_u)] with u hu
    rw [hQ0 w₀ hw₀ u hu, c_fac]
    ring
  have hvan_prod : ∀ k < min 3 hwt,
      iteratedDeriv k (fun u => (u * c_fac b₀ c₀ s c u) *
        mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 (wellHctr b₀ c₀ s c + u ^ 2)) u₀ = 0 := by
    intro k hk
    rw [← hQ_prod.iteratedDeriv_eq]
    exact hQ_van k hk
  have hφ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => u * c_fac b₀ c₀ s c u) u₀ :=
    contDiffAt_id.mul (c_fac_smooth_at hval hs havail hu₀_lt)
  have hm_at : ContDiffAt ℝ (⊤ : ℕ∞) (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) (wellHctr b₀ c₀ s c + u₀ ^ 2) := by
    have ha := mRatio_analyticAt (wA := w₀.1) (wB := w₀.2.1) (wC := w₀.2.2)
      (h := wellHctr b₀ c₀ s c + u₀ ^ 2) hval hs havail
      ⟨by linarith [sq_nonneg u₀], by linarith [hu₀_lt]⟩
    exact ha.contDiffAt.of_le le_top
  have hm_at' : ContDiffAt ℝ (⊤ : ℕ∞) (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) (wellHctr b₀ c₀ s c + u₀ ^ 2) := hm_at
  have hg_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun u => mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 (wellHctr b₀ c₀ s c + u ^ 2)) u₀ :=
    hm_at'.comp (g := mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2)
      (f := fun u : ℝ => wellHctr b₀ c₀ s c + u ^ 2)
      u₀ ((contDiffAt_const (c := wellHctr b₀ c₀ s c)).add ((contDiffAt_id (𝕜 := ℝ)).pow 2))
  have hφ_ne : u₀ * c_fac b₀ c₀ s c u₀ ≠ 0 :=
    mul_ne_zero hu₀_pos.ne' (c_fac_pos hval hs havail hu₀_lt).ne'
  exact iteratedDeriv_comp_quad_reg_le3 hu₀_pos.ne' hm_at (min_le_left _ _)
    (iteratedDeriv_zero_of_mul_eq_zero hφ_cd hg_cd hφ_ne hvan_prod)

private lemma ctr_vanish_of_singleOval {b₀ c₀ s c r_μ r_u δ_e : ℝ}
    {U_fp : Set FParam} {U_w : Set (ℝ × ℝ × ℝ)} {e_ctr : FParam → ℝ}
    {P_ctr T_ctr Q_ctr : (FParam × ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ}
    (he_prop : ∀ fp ∈ U_fp, 0 < fp 0 ∧ 0 < e_ctr fp ∧ U_fam fp ((e_ctr fp) ^ (fp 0)) = 0 ∧
      deriv (F_fam fp) (e_ctr fp) < 0 ∧
      ∀ e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e,
        U_fam fp (e ^ (fp 0)) = 0 → e = e_ctr fp)
    (hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) P_ctr ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball 0 r_u)))
    (hT_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_ctr ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball 0 r_u)))
    (hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Q_ctr ((U_fp ×ˢ U_w) ×ˢ (Metric.ball 0 r_μ ×ˢ Metric.ball 0 r_u)))
    (hPQ : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball 0 r_μ, ∀ u ∈ Metric.ball 0 r_u,
      P_ctr ((fp, w), μ, u) - u = μ * u * Q_ctr ((fp, w), μ, u))
    (hode_all : ∀ fp ∈ U_fp, ∀ w ∈ U_w, ∀ μ ∈ Metric.ball 0 r_μ, ∀ u ∈ Metric.ball 0 r_u,
      ∃ w_sol : ℝ → ℝ × ℝ,
        let q := ((fp, w), μ, u)
        0 < T_ctr q ∧
        (∀ t ∈ Set.Icc 0 (T_ctr q),
          HasDerivAt w_sol (lienardRHS ((fp, w, μ), w_sol t)) t ∧ 0 < (w_sol t).1) ∧
        w_sol 0 = (e_ctr fp, u) ∧ w_sol (T_ctr q) = (e_ctr fp, P_ctr q) ∧
        (u ≠ 0 → ∀ t ∈ Set.Ioo 0 (T_ctr q), (w_sol t).1 = e_ctr fp → u * (w_sol t).2 < 0))
    {lp : LienardParams} {wr : WellRootData lp} {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ)
    {w : ℝ × ℝ × ℝ} {μ u_Γ : ℝ}
    (hfp_mem : lpToFParam lp ∈ U_fp) (hw_mem : w ∈ U_w) (hμ_mem : μ ∈ Metric.ball 0 r_μ)
    (hμ_ne : μ ≠ 0) (hA : lp.A = μ * w.1) (hB : lp.B = μ * w.2.1) (hC : lp.C = μ * w.2.2)
    (he_ball : so.e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e)
    (hu_eq : u_Γ = so.v_pos so.e ∨ u_Γ = -so.v_neg so.e)
    (hu_mem : u_Γ ∈ Metric.ball 0 r_u)
    (hsmall : |μ * Q_ctr ((lpToFParam lp, w), μ, u_Γ)| < 1) :
    ∀ j < (min (3 : ℕ∞) (limitCycleMultiplicity (normalField lp.toNormalParams) Γ)).toNat,
      iteratedDeriv j (fun u => Q_ctr ((lpToFParam lp, w), μ, u)) u_Γ = 0 := by
  have hu_ne : u_Γ ≠ 0 := by
    have he_Ioo : so.e ∈ Set.Ioo so.m so.n := ⟨so.hm_lt_e, so.he_lt_n⟩
    rcases hu_eq with rfl | rfl
    · exact (so.hv_Ioo_pos so.e he_Ioo).1.ne'
    · exact neg_ne_zero.2 (so.hv_Ioo_pos so.e he_Ioo).2.ne'
  have hlink := ctrReturn_singleOval_link he_prop hP_cd hT_cd hPQ hode_all
    lp wr so hfp_mem hw_mem hμ_mem hA hB hC he_ball hu_eq hu_mem hsmall
  let δ' := r_u - dist u_Γ 0
  have hδ' : 0 < δ' := sub_pos.2 (Metric.mem_ball.1 hu_mem)
  have hu_sub : ∀ u ∈ Set.Ioo (u_Γ - δ') (u_Γ + δ'), u ∈ Metric.ball 0 r_u := by
    intro u hu
    rw [Metric.mem_ball, Real.dist_eq]
    have hab : |u - u_Γ| < δ' := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have htri : |u - 0| ≤ |u - u_Γ| + |u_Γ - 0| := by
      have := abs_add_le (u - u_Γ) (u_Γ - 0)
      simpa [sub_eq_add_neg, add_assoc] using this
    dsimp only [δ'] at hδ' hab
    rw [Metric.mem_ball, Real.dist_eq] at hu_mem
    rw [Real.dist_eq] at hδ' hab
    linarith [htri, hab]
  obtain ⟨δ'', hδ''_mem, hret⟩ := hlink.2.2.2.2 hδ' hu_sub
  have hmult_eq : limitCycleMultiplicity (normalField lp.toNormalParams) Γ =
      returnMultiplicity (fun s_u => P_ctr ((lpToFParam lp, w), μ, u_Γ + s_u) - u_Γ) :=
    limitCycleMultiplicity_eq_returnMultiplicity hret
  have hQ_1d : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => Q_ctr ((lpToFParam lp, w), μ, u)) (Metric.ball 0 r_u) :=
    hQ_cd.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
      (fun u hu => Set.mk_mem_prod (Set.mk_mem_prod hfp_mem hw_mem) (Set.mk_mem_prod hμ_mem hu))
  have hQ_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => Q_ctr ((lpToFParam lp, w), μ, u)) u_Γ :=
    hQ_1d.contDiffAt (Metric.isOpen_ball.mem_nhds hu_mem)
  have hQ_at' : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => Q_ctr ((lpToFParam lp, w), μ, u)) (u_Γ + 0) := by
    rwa [add_zero]
  have hQ_shift : ContDiffAt ℝ (⊤ : ℕ∞) (fun s_u => Q_ctr ((lpToFParam lp, w), μ, u_Γ + s_u)) 0 :=
    hQ_at'.comp 0 ((contDiffAt_const (c := u_Γ)).add (contDiffAt_id (𝕜 := ℝ)))
  have hvan_shift : ∀ j < (min (3 : ℕ∞) (limitCycleMultiplicity (normalField lp.toNormalParams) Γ)).toNat,
      iteratedDeriv j (fun s_u => (μ * (u_Γ + s_u)) * Q_ctr ((lpToFParam lp, w), μ, u_Γ + s_u)) 0 = 0 := by
    intro j hj
    have hj_lt : (j : ℕ∞) < returnMultiplicity
        (fun s_u => P_ctr ((lpToFParam lp, w), μ, u_Γ + s_u) - u_Γ) := by
      rw [← hmult_eq]
      have hne : min (3 : ℕ∞) (limitCycleMultiplicity (normalField lp.toNormalParams) Γ) ≠ ⊤ :=
        ((min_le_left _ _).trans_lt (by decide)).ne
      have hcast : ((min (3 : ℕ∞) (limitCycleMultiplicity (normalField lp.toNormalParams) Γ)).toNat : ℕ∞) =
          min (3 : ℕ∞) (limitCycleMultiplicity (normalField lp.toNormalParams) Γ) :=
        ENat.coe_toNat hne
      have hj_enat : (j : ℕ∞) < min (3 : ℕ∞) (limitCycleMultiplicity (normalField lp.toNormalParams) Γ) := by
        rw [← hcast]
        exact Nat.cast_lt.2 hj
      exact lt_of_lt_of_le hj_enat (min_le_right _ _)
    have hvan0 := iteratedDeriv_eq_zero_of_lt_returnMultiplicity hj_lt
    have hev : (fun s_u => (P_ctr ((lpToFParam lp, w), μ, u_Γ + s_u) - u_Γ) - s_u) =ᶠ[nhds 0]
        (fun s_u => (μ * (u_Γ + s_u)) * Q_ctr ((lpToFParam lp, w), μ, u_Γ + s_u)) := by
      filter_upwards [(Metric.isOpen_ball (x := (0 : ℝ)) (ε := r_u)).preimage
        (continuous_const.add continuous_id) |>.mem_nhds (by simpa using hu_mem)] with s_u hs_u
      have := hPQ (lpToFParam lp) hfp_mem w hw_mem μ hμ_mem (u_Γ + s_u) hs_u
      linarith
    rw [← hev.iteratedDeriv_eq]
    exact hvan0
  have hφ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s_u : ℝ => μ * (u_Γ + s_u)) 0 :=
    contDiffAt_const.mul ((contDiffAt_const (c := u_Γ)).add (contDiffAt_id (𝕜 := ℝ)))
  have hvan_q := iteratedDeriv_zero_of_mul_eq_zero hφ_cd hQ_shift (by simpa using mul_ne_zero hμ_ne hu_ne) hvan_shift
  intro j hj
  have h_eq : iteratedDeriv j (fun s_u => Q_ctr ((lpToFParam lp, w), μ, u_Γ + s_u)) 0 =
      iteratedDeriv j (fun u => Q_ctr ((lpToFParam lp, w), μ, u)) u_Γ := by
    rw [iteratedDeriv_comp_const_add j (fun u => Q_ctr ((lpToFParam lp, w), μ, u)) u_Γ]
    simp
  rw [← h_eq]
  exact hvan_q j hj

theorem lem_mult_center {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (w₀ : ℝ × ℝ × ℝ)
    (lp : ℕ → LienardParams) (wr : ∀ n, WellRootData (lp n))
    (w : ℕ → ℝ × ℝ × ℝ) (μ : ℕ → ℝ) (S : ℕ → Finset (Set (ℝ × ℝ)))
    (so : ∀ n, ∀ Γ ∈ S n, SingleOval (lp n) (wr n) Γ)
    (hfp_lim : Filter.Tendsto (fun n => lpToFParam (lp n)) Filter.atTop (nhds (baseFParam b₀ c₀ s c)))
    (hw_lim : Filter.Tendsto w Filter.atTop (nhds w₀))
    (hμ_lim : Filter.Tendsto μ Filter.atTop (nhds 0)) (hμ_ne : ∀ n, μ n ≠ 0)
    (hA : ∀ n, (lp n).A = μ n * (w n).1)
    (hB : ∀ n, (lp n).B = μ n * (w n).2.1)
    (hC : ∀ n, (lp n).C = μ n * (w n).2.2)
    (he_lim : Filter.Tendsto (fun n => (wr n).p_ν ^ (1 / (lp n).k)) Filter.atTop
      (nhds (Real.sqrt (wellPlim b₀ c₀ s c))))
    (hu_pos_lim : ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      ∀ Γ (hΓ : Γ ∈ S n), |(so n Γ hΓ).v_pos (so n Γ hΓ).e| < ε)
    (hu_neg_lim : ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      ∀ Γ (hΓ : Γ ∈ S n), |(so n Γ hΓ).v_neg (so n Γ hΓ).e| < ε)
    (hmult : ∀ n, ∀ Γ ∈ S n,
      1 ≤ limitCycleMultiplicity (normalField (lp n).toNormalParams) Γ)
    {hwt : ℕ} (hj : ∀ᶠ n in Filter.atTop,
      hwt ≤ ∑ Γ ∈ S n, (min (3 : ℕ∞) (limitCycleMultiplicity (normalField (lp n).toNormalParams) Γ)).toNat) :
    ∀ k < min 3 hwt,
      iteratedDeriv k (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) (wellHctr b₀ c₀ s c) = 0 := by
  set fp₀ := baseFParam b₀ c₀ s c
  obtain ⟨U_fp, U_w, r_μ, r_u, δ_e, e_ctr, P_ctr, T_ctr, Q_ctr,
      hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, hδ_e, _, _, he_prop,
      hP_cd, hT_cd, hQ_cd, hu_sq, _, hPQ, hsmall, hQ0, hode_all⟩ :=
    exists_Q_ctr_bounded hval hs havail w₀
  have hQ_van : ∀ k < 2 * min 3 hwt,
      iteratedDeriv k (fun u => Q_ctr ((fp₀, w₀), 0, u)) 0 = 0 := by
    intro k hk
    have hM_ge : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hM_le6 : k + 1 ≤ 6 := by omega
    let Q_reassoc : ((FParam × ℝ × ℝ × ℝ) × ℝ) × ℝ → ℝ := fun q => Q_ctr (q.1.1, q.1.2, q.2)
    have hQ_re_cd : ContDiffOn ℝ (⊤ : ℕ∞) Q_reassoc
        (((U_fp ×ˢ U_w) ×ˢ Metric.ball (0 : ℝ) r_μ) ×ˢ Metric.ball (0 : ℝ) r_u) := by
      refine hQ_cd.comp
        ((contDiffOn_fst.comp contDiffOn_fst (fun _ _ => Set.mem_univ _)).prodMk
          ((contDiffOn_snd.comp contDiffOn_fst (fun _ _ => Set.mem_univ _)).prodMk contDiffOn_snd)) ?_
      rintro ⟨⟨p, μ_val⟩, u⟩ ⟨⟨hp, hμv⟩, hu⟩
      exact Set.mk_mem_prod hp (Set.mk_mem_prod hμv hu)
    have hcont : ContinuousOn (fun q : ((FParam × ℝ × ℝ × ℝ) × ℝ) × ℝ =>
        iteratedDeriv k (fun t => Q_ctr (q.1.1, q.1.2, t)) q.2)
        (((U_fp ×ˢ U_w) ×ˢ Metric.ball (0 : ℝ) r_μ) ×ˢ Metric.ball (0 : ℝ) r_u) :=
      iteratedDeriv_param_continuous ((hU_fp.prod hU_w).prod Metric.isOpen_ball)
        Metric.isOpen_ball hQ_re_cd k
    have hseq : ∀ m : ℕ, ∃ n ≥ m, ∃ ξ ∈ Metric.ball (0 : ℝ) (min (r_u / 2) (1 / ((m : ℝ) + 1))),
        lpToFParam (lp n) ∈ U_fp ∧ w n ∈ U_w ∧ μ n ∈ Metric.ball (0 : ℝ) r_μ ∧
        iteratedDeriv k (fun u => Q_ctr ((lpToFParam (lp n), w n), μ n, u)) ξ = 0 := by
      intro m
      let δ_m := min (r_u / 2) (1 / ((m : ℝ) + 1))
      have hδ_m_pos : 0 < δ_m := lt_min (half_pos hr_u) (by positivity)
      have hδ_m_lt : δ_m < r_u := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_u)
      have hev_all : ∀ᶠ n in Filter.atTop, m ≤ n ∧
          lpToFParam (lp n) ∈ U_fp ∧ w n ∈ U_w ∧ μ n ∈ Metric.ball (0 : ℝ) r_μ ∧
          (wr n).p_ν ^ (1 / (lp n).k) ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e ∧
          (∀ Γ (hΓ : Γ ∈ S n), |(so n Γ hΓ).v_pos (so n Γ hΓ).e| < δ_m) ∧
          (∀ Γ (hΓ : Γ ∈ S n), |(so n Γ hΓ).v_neg (so n Γ hΓ).e| < δ_m) ∧
          min 3 hwt ≤ ∑ Γ ∈ S n, (min (3 : ℕ∞) (limitCycleMultiplicity (normalField (lp n).toNormalParams) Γ)).toNat := by
        refine (Filter.eventually_ge_atTop m).and ((hfp_lim.eventually (hU_fp.mem_nhds hfp₀)).and
          ((hw_lim.eventually (hU_w.mem_nhds hw₀)).and
          ((hμ_lim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_μ))).and
          ((he_lim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_e))).and
          ((hu_pos_lim δ_m hδ_m_pos).and ((hu_neg_lim δ_m hδ_m_pos).and
            (hj.mono fun _ h => le_trans (min_le_right _ _) h)))))))
      obtain ⟨n, hn_ge, hfp_n, hw_n, hμ_n, he_n, hup_n, hun_n, hsum_n⟩ := hev_all.exists
      let u_pos : Set (ℝ × ℝ) → ℝ := fun Γ =>
        if hΓ : Γ ∈ S n then (so n Γ hΓ).v_pos (so n Γ hΓ).e else 0
      let u_neg : Set (ℝ × ℝ) → ℝ := fun Γ =>
        if hΓ : Γ ∈ S n then -(so n Γ hΓ).v_neg (so n Γ hΓ).e else 0
      let wt_of : Set (ℝ × ℝ) → ℕ := fun Γ =>
        (min (3 : ℕ∞) (limitCycleMultiplicity (normalField (lp n).toNormalParams) Γ)).toNat
      have hp_inj : Set.InjOn u_pos (S n) := by
        intro Γ₁ hΓ₁ Γ₂ hΓ₂ h_eq
        have hΓ₁' : Γ₁ ∈ S n := hΓ₁
        have hΓ₂' : Γ₂ ∈ S n := hΓ₂
        let hs1 := so n Γ₁ hΓ₁'; let hs2 := so n Γ₂ hΓ₂'
        dsimp only [u_pos] at h_eq; rw [dif_pos hΓ₁', dif_pos hΓ₂'] at h_eq
        exact singleOval_v_pos_e_inj hs1 hs2 (by rw [hs1.he_eq, hs2.he_eq]) h_eq
      have hn_inj : Set.InjOn u_neg (S n) := by
        intro Γ₁ hΓ₁ Γ₂ hΓ₂ h_eq
        have hΓ₁' : Γ₁ ∈ S n := hΓ₁
        have hΓ₂' : Γ₂ ∈ S n := hΓ₂
        let hs1 := so n Γ₁ hΓ₁'; let hs2 := so n Γ₂ hΓ₂'
        dsimp only [u_neg] at h_eq; rw [dif_pos hΓ₁', dif_pos hΓ₂'] at h_eq
        exact singleOval_v_neg_e_inj hs1 hs2 (by rw [hs1.he_eq, hs2.he_eq]) h_eq
      have hp_pos : ∀ Γ ∈ S n, 0 < u_pos Γ := by
        intro Γ hΓ
        dsimp only [u_pos]; rw [dif_pos hΓ]
        exact ((so n Γ hΓ).hv_Ioo_pos _ ⟨(so n Γ hΓ).hm_lt_e, (so n Γ hΓ).he_lt_n⟩).1
      have hn_neg : ∀ Γ ∈ S n, u_neg Γ < 0 := by
        intro Γ hΓ
        dsimp only [u_neg]; rw [dif_pos hΓ]
        exact neg_lt_zero.2 ((so n Γ hΓ).hv_Ioo_pos _ ⟨(so n Γ hΓ).hm_lt_e, (so n Γ hΓ).he_lt_n⟩).2
      let S_pos := (S n).image u_pos
      let S_neg := (S n).image u_neg
      have hdisj : Disjoint S_pos S_neg := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rcases Finset.mem_image.mp hu1 with ⟨Γ₁, hΓ₁, rfl⟩
        rcases Finset.mem_image.mp hu2 with ⟨Γ₂, hΓ₂, heq⟩
        linarith [hp_pos Γ₁ hΓ₁, hn_neg Γ₂ hΓ₂]
      let S_u := S_pos ∪ S_neg
      let w_u : ℝ → ℕ := fun u =>
        (∑ Γ ∈ (S n).filter (fun Γ => u_pos Γ = u), wt_of Γ) +
        (∑ Γ ∈ (S n).filter (fun Γ => u_neg Γ = u), wt_of Γ)
      have hwu_pos : ∀ Γ ∈ S n, w_u (u_pos Γ) = wt_of Γ := by
        intro Γ hΓ
        dsimp only [w_u]
        have hf1 : (S n).filter (fun Γ' => u_pos Γ' = u_pos Γ) = {Γ} := by
          ext Γ'; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hΓ', heq⟩ => hp_inj hΓ' hΓ heq, fun h => by subst h; exact ⟨hΓ, rfl⟩⟩
        have hf2 : (S n).filter (fun Γ' => u_neg Γ' = u_pos Γ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro Γ' hΓ' heq
          linarith [hp_pos Γ hΓ, hn_neg Γ' hΓ']
        rw [hf1, hf2, Finset.sum_singleton, Finset.sum_empty, add_zero]
      have hwu_neg : ∀ Γ ∈ S n, w_u (u_neg Γ) = wt_of Γ := by
        intro Γ hΓ
        dsimp only [w_u]
        have hf1 : (S n).filter (fun Γ' => u_pos Γ' = u_neg Γ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro Γ' hΓ' heq
          linarith [hp_pos Γ' hΓ', hn_neg Γ hΓ]
        have hf2 : (S n).filter (fun Γ' => u_neg Γ' = u_neg Γ) = {Γ} := by
          ext Γ'; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hΓ', heq⟩ => hn_inj hΓ' hΓ heq, fun h => by subst h; exact ⟨hΓ, rfl⟩⟩
        rw [hf1, hf2, Finset.sum_empty, Finset.sum_singleton, zero_add]
      have hS_u_mem : ∀ u ∈ S_u, u ∈ Set.Ioo (-δ_m) δ_m := by
        intro u hu
        rcases Finset.mem_union.mp hu with hu1 | hu2
        · rcases Finset.mem_image.mp hu1 with ⟨Γ, hΓ, rfl⟩
          dsimp only [u_pos]; rw [dif_pos hΓ]
          exact abs_lt.mp (hup_n Γ hΓ)
        · rcases Finset.mem_image.mp hu2 with ⟨Γ, hΓ, rfl⟩
          dsimp only [u_neg]; rw [dif_pos hΓ]
          have := abs_lt.mp (hun_n Γ hΓ)
          exact ⟨by linarith [this.2], by linarith [this.1]⟩
      have hQ_sub : ContDiffOn ℝ (6 : ℕ) (fun u => Q_ctr ((lpToFParam (lp n), w n), μ n, u))
          (Set.Ioo (-δ_m) δ_m) := by
        have hcd := hQ_cd.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
          (fun u (hu : u ∈ Set.Ioo (-δ_m) δ_m) =>
            Set.mk_mem_prod (Set.mk_mem_prod hfp_n hw_n) (Set.mk_mem_prod hμ_n
              (Metric.ball_subset_ball hδ_m_lt.le
                (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.2 ⟨hu.1, hu.2⟩))))
        exact hcd.of_le (by simp)
      have hwt_pos : ∀ Γ ∈ S n, 1 ≤ wt_of Γ := by
        intro Γ hΓ
        have hm1 := hmult n Γ hΓ
        have hmin1 : (1 : ℕ∞) ≤ min (3 : ℕ∞) (limitCycleMultiplicity (normalField (lp n).toNormalParams) Γ) :=
          le_min (by decide) hm1
        have hne : min (3 : ℕ∞) (limitCycleMultiplicity (normalField (lp n).toNormalParams) Γ) ≠ ⊤ :=
          ((min_le_left _ _).trans_lt (by decide)).ne
        have hcast : ((wt_of Γ : ℕ) : ℕ∞) =
            min (3 : ℕ∞) (limitCycleMultiplicity (normalField (lp n).toNormalParams) Γ) :=
          ENat.coe_toNat hne
        rw [← hcast] at hmin1
        exact Nat.cast_le.1 hmin1
      have hwu_van : ∀ u ∈ S_u,
          1 ≤ w_u u ∧ ∀ j < w_u u, iteratedDeriv j (fun t => Q_ctr ((lpToFParam (lp n), w n), μ n, t)) u = 0 := by
        intro u hu
        rcases Finset.mem_union.mp hu with hu1 | hu2
        · rcases Finset.mem_image.mp hu1 with ⟨Γ, hΓ, rfl⟩
          rw [hwu_pos Γ hΓ]
          let hsΓ := so n Γ hΓ
          have he_b : hsΓ.e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e := by
            rw [hsΓ.he_eq]; exact he_n
          have hu_b : hsΓ.v_pos hsΓ.e ∈ Metric.ball (0 : ℝ) r_u := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero]
            exact lt_trans (hup_n Γ hΓ) hδ_m_lt
          have hsm : |μ n * Q_ctr ((lpToFParam (lp n), w n), μ n, hsΓ.v_pos hsΓ.e)| < 1 :=
            lt_trans (hsmall _ hfp_n _ hw_n _ hμ_n _ hu_b) (by norm_num)
          refine ⟨hwt_pos Γ hΓ, ?_⟩
          have hvan := ctr_vanish_of_singleOval he_prop hP_cd hT_cd hQ_cd hPQ hode_all
            hsΓ hfp_n hw_n hμ_n (hμ_ne n) (hA n) (hB n) (hC n) he_b (Or.inl rfl) hu_b hsm
          dsimp only [u_pos]; rw [dif_pos hΓ]; exact hvan
        · rcases Finset.mem_image.mp hu2 with ⟨Γ, hΓ, rfl⟩
          rw [hwu_neg Γ hΓ]
          let hsΓ := so n Γ hΓ
          have he_b : hsΓ.e ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e := by
            rw [hsΓ.he_eq]; exact he_n
          have hu_b : -hsΓ.v_neg hsΓ.e ∈ Metric.ball (0 : ℝ) r_u := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg]
            exact lt_trans (hun_n Γ hΓ) hδ_m_lt
          have hsm : |μ n * Q_ctr ((lpToFParam (lp n), w n), μ n, -hsΓ.v_neg hsΓ.e)| < 1 :=
            lt_trans (hsmall _ hfp_n _ hw_n _ hμ_n _ hu_b) (by norm_num)
          refine ⟨hwt_pos Γ hΓ, ?_⟩
          have hvan := ctr_vanish_of_singleOval he_prop hP_cd hT_cd hQ_cd hPQ hode_all
            hsΓ hfp_n hw_n hμ_n (hμ_ne n) (hA n) (hB n) (hC n) he_b (Or.inr rfl) hu_b hsm
          dsimp only [u_neg]; rw [dif_pos hΓ]; exact hvan
      have hsum_u : k + 1 ≤ ∑ u ∈ S_u, w_u u := by
        rw [Finset.sum_union hdisj, Finset.sum_image (fun Γ₁ hΓ₁ Γ₂ hΓ₂ heq => hp_inj hΓ₁ hΓ₂ heq),
          Finset.sum_image (fun Γ₁ hΓ₁ Γ₂ hΓ₂ heq => hn_inj hΓ₁ hΓ₂ heq)]
        have hs1 : ∑ Γ ∈ S n, w_u (u_pos Γ) = ∑ Γ ∈ S n, wt_of Γ :=
          Finset.sum_congr rfl fun Γ hΓ => hwu_pos Γ hΓ
        have hs2 : ∑ Γ ∈ S n, w_u (u_neg Γ) = ∑ Γ ∈ S n, wt_of Γ :=
          Finset.sum_congr rfl fun Γ hΓ => hwu_neg Γ hΓ
        rw [hs1, hs2]
        dsimp only [wt_of]
        omega
      obtain ⟨ξ, hξ_mem, hξ_van⟩ := exists_iteratedDeriv_eq_zero_of_multiplicity_sum
        (a := -δ_m) (b := δ_m) (by linarith) hQ_sub hS_u_mem hwu_van hM_ge hM_le6 hsum_u
      have hξ_ball : ξ ∈ Metric.ball (0 : ℝ) δ_m := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact abs_lt.2 hξ_mem
      exact ⟨n, hn_ge, ξ, hξ_ball, hfp_n, hw_n, hμ_n, by simpa using hξ_van⟩
    choose n_seq hn_ge ξ_seq hξ_ball hfp_seq hw_seq hμ_seq hξ_van using hseq
    have hn_tendsto : Filter.Tendsto n_seq Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono hn_ge Filter.tendsto_id
    have hξ_tendsto : Filter.Tendsto ξ_seq Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      filter_upwards [Filter.eventually_ge_atTop N] with m hm
      have h1 := Metric.mem_ball.1 (hξ_ball m)
      have h2 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      exact lt_of_lt_of_le (lt_of_lt_of_le h1 (min_le_right _ _)) (h2.trans hN.le)
    have hq_tendsto : Filter.Tendsto (fun m => (((lpToFParam (lp (n_seq m)), w (n_seq m)), μ (n_seq m)), ξ_seq m))
        Filter.atTop (nhds (((fp₀, w₀), (0 : ℝ)), (0 : ℝ))) := by
      simpa only [← nhds_prod_eq, Function.comp_def] using
        (((hfp_lim.comp hn_tendsto).prodMk (hw_lim.comp hn_tendsto)).prodMk (hμ_lim.comp hn_tendsto)).prodMk hξ_tendsto
    have hpt_mem : (((fp₀, w₀), (0 : ℝ)), (0 : ℝ)) ∈
        (((U_fp ×ˢ U_w) ×ˢ Metric.ball (0 : ℝ) r_μ) ×ˢ Metric.ball (0 : ℝ) r_u) :=
      Set.mk_mem_prod (Set.mk_mem_prod (Set.mk_mem_prod hfp₀ hw₀) (Metric.mem_ball_self hr_μ))
        (Metric.mem_ball_self hr_u)
    have hca : Filter.Tendsto (fun m => iteratedDeriv k (fun t => Q_ctr ((lpToFParam (lp (n_seq m)), w (n_seq m)), μ (n_seq m), t)) (ξ_seq m))
        Filter.atTop (nhds (iteratedDeriv k (fun u => Q_ctr ((fp₀, w₀), 0, u)) 0)) :=
      (hcont.continuousAt (((hU_fp.prod hU_w).prod Metric.isOpen_ball |>.prod Metric.isOpen_ball).mem_nhds hpt_mem)).tendsto.comp hq_tendsto
    have hconst0 : Filter.Tendsto (fun m => iteratedDeriv k (fun t => Q_ctr ((lpToFParam (lp (n_seq m)), w (n_seq m)), μ (n_seq m), t)) (ξ_seq m))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr fun m => (hξ_van m).symm
    exact tendsto_nhds_unique hca hconst0
  have hQ_prod : (fun u => Q_ctr ((fp₀, w₀), 0, u)) =ᶠ[nhds 0]
      (fun u => c_fac b₀ c₀ s c u * mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 (wellHctr b₀ c₀ s c + u ^ 2)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_u)] with u hu
    rw [hQ0 w₀ hw₀ u hu, c_fac]
  have hvan_prod : ∀ k < 2 * min 3 hwt,
      iteratedDeriv k (fun u => c_fac b₀ c₀ s c u *
        mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 (wellHctr b₀ c₀ s c + u ^ 2)) 0 = 0 := by
    intro k hk
    rw [← hQ_prod.iteratedDeriv_eq]
    exact hQ_van k hk
  have hc0_lt : (0 : ℝ) ^ 2 < -wellHctr b₀ c₀ s c := by
    simpa using neg_pos.2 (wellHctr_neg hval hs havail)
  have hφ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (c_fac b₀ c₀ s c) 0 :=
    c_fac_smooth_at hval hs havail hc0_lt
  have hm_at : ContDiffAt ℝ (⊤ : ℕ∞) (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) (wellHctr b₀ c₀ s c) := by
    have ha := mRatio_analyticAt (wA := w₀.1) (wB := w₀.2.1) (wC := w₀.2.2)
      (h := wellHctr b₀ c₀ s c) hval hs havail ⟨le_rfl, wellHctr_neg hval hs havail⟩
    exact ha.contDiffAt.of_le le_top
  have hm_at' : ContDiffAt ℝ (⊤ : ℕ∞) (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) (wellHctr b₀ c₀ s c + (0 : ℝ) ^ 2) := by
    simpa using hm_at
  have hg_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun u => mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 (wellHctr b₀ c₀ s c + u ^ 2)) 0 :=
    hm_at'.comp (g := mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2)
      (f := fun u : ℝ => wellHctr b₀ c₀ s c + u ^ 2)
      (0 : ℝ) ((contDiffAt_const (c := wellHctr b₀ c₀ s c)).add ((contDiffAt_id (𝕜 := ℝ)).pow 2))
  have hφ_ne : c_fac b₀ c₀ s c 0 ≠ 0 := (c_fac_pos hval hs havail hc0_lt).ne'
  exact iteratedDeriv_comp_quad_ctr_le3 hm_at (min_le_left _ _)
    (iteratedDeriv_zero_of_mul_eq_zero hφ_cd hg_cd hφ_ne hvan_prod)

private lemma deriv_Q_reg_base_eq {b₀ c₀ s c u₀ r_u : ℝ}
    {U_w : Set (ℝ × ℝ × ℝ)} {Q_reg : (FParam × ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (w₀ : ℝ × ℝ × ℝ) (hw₀ : w₀ ∈ U_w) (hr_u : 0 < r_u)
    (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ ^ 2 < -wellHctr b₀ c₀ s c)
    (hQ0 : ∀ w ∈ U_w, ∀ u ∈ Metric.ball u₀ r_u,
      Q_reg ((baseFParam b₀ c₀ s c, w), 0, u) =
        u * Real.sqrt (wellPlim b₀ c₀ s c / wellCp b₀ c₀ s c) *
        K_norm (wellLam b₀ c₀ s c) 0 (u ^ 2 / wellCp b₀ c₀ s c) *
        mRatio b₀ c₀ s c w.1 w.2.1 w.2.2 (wellHctr b₀ c₀ s c + u ^ 2))
    (hm0 : mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 (wellHctr b₀ c₀ s c + u₀ ^ 2) = 0) :
    deriv (fun u => Q_reg ((baseFParam b₀ c₀ s c, w₀), 0, u)) u₀ =
      2 * u₀ ^ 2 * c_fac b₀ c₀ s c u₀ *
        deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) (wellHctr b₀ c₀ s c + u₀ ^ 2) := by
  have hev : (fun u => Q_reg ((baseFParam b₀ c₀ s c, w₀), 0, u)) =ᶠ[nhds u₀]
      (fun u => (u * c_fac b₀ c₀ s c u) *
        mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 (wellHctr b₀ c₀ s c + u ^ 2)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_u)] with u hu
    rw [hQ0 w₀ hw₀ u hu, c_fac]
    ring
  have hφ : HasDerivAt (fun u => u * c_fac b₀ c₀ s c u)
      (deriv (fun u => u * c_fac b₀ c₀ s c u) u₀) u₀ :=
    ((contDiffAt_id.mul (c_fac_smooth_at hval hs havail hu₀_lt)).differentiableAt (by simp)).hasDerivAt
  have hm_at : ContDiffAt ℝ (⊤ : ℕ∞) (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2)
      (wellHctr b₀ c₀ s c + u₀ ^ 2) := by
    have ha := mRatio_analyticAt (wA := w₀.1) (wB := w₀.2.1) (wC := w₀.2.2)
      (h := wellHctr b₀ c₀ s c + u₀ ^ 2) hval hs havail ⟨by linarith [sq_nonneg u₀], by linarith⟩
    exact ha.contDiffAt.of_le le_top
  have hd_q : HasDerivAt (fun u : ℝ => wellHctr b₀ c₀ s c + u ^ 2) (2 * u₀) u₀ := by
    simpa using (hasDerivAt_pow 2 u₀).const_add (wellHctr b₀ c₀ s c)
  have hg : HasDerivAt (fun u => mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 (wellHctr b₀ c₀ s c + u ^ 2))
      (deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) (wellHctr b₀ c₀ s c + u₀ ^ 2) * (2 * u₀)) u₀ := by
    simpa [Function.comp_def] using (hm_at.differentiableAt (by simp)).hasDerivAt.comp u₀ hd_q
  rw [hev.deriv_eq]
  change deriv ((fun u => u * c_fac b₀ c₀ s c u) *
      fun u => mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 (wellHctr b₀ c₀ s c + u ^ 2)) u₀ = _
  rw [(hφ.mul hg).deriv, hm0, mul_zero, zero_add]
  ring

private lemma deriv2_Q_ctr_base_eq {b₀ c₀ s c r_u : ℝ}
    {U_w : Set (ℝ × ℝ × ℝ)} {Q_ctr : (FParam × ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (w₀ : ℝ × ℝ × ℝ) (hw₀ : w₀ ∈ U_w) (hr_u : 0 < r_u)
    (hQ0 : ∀ w ∈ U_w, ∀ u ∈ Metric.ball 0 r_u,
      Q_ctr ((baseFParam b₀ c₀ s c, w), 0, u) =
        Real.sqrt (wellPlim b₀ c₀ s c / wellCp b₀ c₀ s c) *
        K_norm (wellLam b₀ c₀ s c) 0 (u ^ 2 / wellCp b₀ c₀ s c) *
        mRatio b₀ c₀ s c w.1 w.2.1 w.2.2 (wellHctr b₀ c₀ s c + u ^ 2))
    (hm0 : mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 (wellHctr b₀ c₀ s c) = 0) :
    iteratedDeriv 2 (fun u => Q_ctr ((baseFParam b₀ c₀ s c, w₀), 0, u)) 0 =
      2 * c_fac b₀ c₀ s c 0 *
        deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) (wellHctr b₀ c₀ s c) := by
  have hev : (fun u => Q_ctr ((baseFParam b₀ c₀ s c, w₀), 0, u)) =ᶠ[nhds 0]
      (fun u => c_fac b₀ c₀ s c u *
        mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 (wellHctr b₀ c₀ s c + u ^ 2)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_u)] with u hu
    rw [hQ0 w₀ hw₀ u hu, c_fac]
  have hc0_lt : (0 : ℝ) ^ 2 < -wellHctr b₀ c₀ s c := by
    simpa using neg_pos.2 (wellHctr_neg hval hs havail)
  have hφ_cd := (c_fac_smooth_at hval hs havail hc0_lt).of_le (by simp : (2 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))
  have hm_at : ContDiffAt ℝ (⊤ : ℕ∞) (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) (wellHctr b₀ c₀ s c) :=
    (mRatio_analyticAt (wA := w₀.1) (wB := w₀.2.1) (wC := w₀.2.2)
      (h := wellHctr b₀ c₀ s c) hval hs havail ⟨le_rfl, wellHctr_neg hval hs havail⟩).contDiffAt.of_le le_top
  have hm_at' : ContDiffAt ℝ (⊤ : ℕ∞) (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2)
      (wellHctr b₀ c₀ s c + (0 : ℝ) ^ 2) := by simpa using hm_at
  have hg_cd := (hm_at'.comp (g := mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2)
    (f := fun u : ℝ => wellHctr b₀ c₀ s c + u ^ 2) (0 : ℝ)
    ((contDiffAt_const (c := wellHctr b₀ c₀ s c)).add ((contDiffAt_id (𝕜 := ℝ)).pow 2))).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))
  have hg_cd' : ContDiffAt ℝ (2 : WithTop ℕ∞)
      (fun u => mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 (wellHctr b₀ c₀ s c + u ^ 2)) 0 := hg_cd
  have hev_g := (comp_quad_deriv_ev (hm_at'.of_le (by simp))).1.self_of_nhds
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero, zero_mul] at hev_g
  rw [hev.iteratedDeriv_eq]
  change iteratedDeriv 2 (c_fac b₀ c₀ s c *
      fun u => mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 (wellHctr b₀ c₀ s c + u ^ 2)) 0 = _
  rw [iteratedDeriv_mul hφ_cd hg_cd']
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat, Nat.sub_zero, show 2 - 1 = 1 from rfl, Nat.sub_self,
    iteratedDeriv_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
    hev_g.1, hev_g.2.1, iteratedDeriv_one]
  rw [hm0]
  ring

private lemma nhds_prod4_pos_of_pos {fp₀ : FParam} {w₀ : ℝ × ℝ × ℝ} {u₀ : ℝ}
    {F : (FParam × ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ}
    (hF_ca : ContinuousAt F ((fp₀, w₀), ((0 : ℝ), u₀)))
    (hF_pos : 0 < F ((fp₀, w₀), ((0 : ℝ), u₀))) :
    ∃ U_fp' : Set FParam, ∃ U_w' : Set (ℝ × ℝ × ℝ), ∃ r_μ' r_u' : ℝ,
      IsOpen U_fp' ∧ fp₀ ∈ U_fp' ∧ IsOpen U_w' ∧ w₀ ∈ U_w' ∧ 0 < r_μ' ∧ 0 < r_u' ∧
      ∀ fp ∈ U_fp', ∀ w ∈ U_w', ∀ μ ∈ Metric.ball (0 : ℝ) r_μ', ∀ u ∈ Metric.ball u₀ r_u',
        0 < F ((fp, w), μ, u) := by
  have hev : ∀ᶠ q : (FParam × ℝ × ℝ × ℝ) × ℝ × ℝ in nhds ((fp₀, w₀), ((0 : ℝ), u₀)), 0 < F q :=
    hF_ca.eventually (isOpen_Ioi.mem_nhds hF_pos)
  rw [nhds_prod_eq, nhds_prod_eq] at hev
  rcases Filter.mem_prod_iff.mp hev with ⟨S1, hS1, S2, hS2, hbox1⟩
  rcases Filter.mem_prod_iff.mp hS1 with ⟨S_fp, hS_fp, S_w, hS_w, hbox2⟩
  rw [nhds_prod_eq] at hS2
  rcases Filter.mem_prod_iff.mp hS2 with ⟨S_μ, hS_μ, S_u, hS_u, hbox3⟩
  rcases mem_nhds_iff.mp hS_fp with ⟨U_fp1, hU_fp1_sub, hU_fp1_open, hfp₀_1⟩
  rcases mem_nhds_iff.mp hS_w with ⟨U_w1, hU_w1_sub, hU_w1_open, hw₀_1⟩
  rcases Metric.mem_nhds_iff.mp hS_μ with ⟨r_μ1, hr_μ1_pos, hr_μ1_sub⟩
  rcases Metric.mem_nhds_iff.mp hS_u with ⟨r_u1, hr_u1_pos, hr_u1_sub⟩
  refine ⟨U_fp1, U_w1, r_μ1, r_u1, hU_fp1_open, hfp₀_1, hU_w1_open, hw₀_1, hr_μ1_pos, hr_u1_pos, ?_⟩
  intro fp hfp w hw μ hμ u hu
  exact hbox1 (Set.mk_mem_prod (hbox2 (Set.mk_mem_prod (hU_fp1_sub hfp) (hU_w1_sub hw)))
    (hbox3 (Set.mk_mem_prod (hr_μ1_sub hμ) (hr_u1_sub hu))))

private lemma nhds_iteratedDeriv_Q_pos
    {U_fp : Set FParam} {U_w : Set (ℝ × ℝ × ℝ)} {r_μ r_u u₀ D : ℝ}
    {fp₀ : FParam} {w₀ : ℝ × ℝ × ℝ} {Q : (FParam × ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ}
    (hU_fp : IsOpen U_fp) (hfp₀ : fp₀ ∈ U_fp) (hU_w : IsOpen U_w) (hw₀ : w₀ ∈ U_w)
    (hr_μ : 0 < r_μ) (hr_u : 0 < r_u)
    (hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Q ((U_fp ×ˢ U_w) ×ˢ (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball u₀ r_u)))
    (k : ℕ)
    (hpos : 0 < D * iteratedDeriv k (fun t => Q ((fp₀, w₀), 0, t)) u₀) :
    ∃ U_fp' : Set FParam, ∃ U_w' : Set (ℝ × ℝ × ℝ), ∃ r_μ' r_u' : ℝ,
      IsOpen U_fp' ∧ fp₀ ∈ U_fp' ∧ IsOpen U_w' ∧ w₀ ∈ U_w' ∧ 0 < r_μ' ∧ 0 < r_u' ∧
      ∀ fp ∈ U_fp', ∀ w ∈ U_w', ∀ μ ∈ Metric.ball (0 : ℝ) r_μ', ∀ u ∈ Metric.ball u₀ r_u',
        0 < D * iteratedDeriv k (fun t => Q ((fp, w), μ, t)) u := by
  let S₃ := (U_fp ×ˢ U_w) ×ˢ Metric.ball (0 : ℝ) r_μ
  have hS₃_open : IsOpen S₃ := (hU_fp.prod hU_w).prod Metric.isOpen_ball
  have hQ_re_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ((FParam × ℝ × ℝ × ℝ) × ℝ) × ℝ => Q (q.1.1, q.1.2, q.2))
      (S₃ ×ˢ Metric.ball u₀ r_u) := by
    refine hQ_cd.comp
      ((contDiffOn_fst.comp contDiffOn_fst (fun _ _ => Set.mem_univ _)).prodMk
        ((contDiffOn_snd.comp contDiffOn_fst (fun _ _ => Set.mem_univ _)).prodMk contDiffOn_snd)) ?_
    rintro ⟨⟨p, μv⟩, u⟩ ⟨⟨hp, hμv⟩, hu⟩
    exact Set.mk_mem_prod hp (Set.mk_mem_prod hμv hu)
  have hk := iteratedDeriv_param_continuous hS₃_open Metric.isOpen_ball hQ_re_cd k
  have hk_ca : ContinuousAt (fun q : ((FParam × ℝ × ℝ × ℝ) × ℝ) × ℝ =>
      D * iteratedDeriv k (fun t => Q (q.1.1, q.1.2, t)) q.2) (((fp₀, w₀), (0 : ℝ)), u₀) :=
    continuousAt_const.mul (hk.continuousAt ((hS₃_open.prod Metric.isOpen_ball).mem_nhds
      (Set.mk_mem_prod (Set.mk_mem_prod (Set.mk_mem_prod hfp₀ hw₀) (Metric.mem_ball_self hr_μ))
        (Metric.mem_ball_self hr_u))))
  have hev : ∀ᶠ q : ((FParam × ℝ × ℝ × ℝ) × ℝ) × ℝ in nhds (((fp₀, w₀), (0 : ℝ)), u₀),
      0 < D * iteratedDeriv k (fun t => Q (q.1.1, q.1.2, t)) q.2 :=
    hk_ca.eventually (isOpen_Ioi.mem_nhds hpos)
  rw [nhds_prod_eq] at hev
  rcases Filter.mem_prod_iff.mp hev with ⟨S1, hS1, S_u, hS_u, hbox1⟩
  rw [nhds_prod_eq] at hS1
  rcases Filter.mem_prod_iff.mp hS1 with ⟨S2, hS2, S_μ, hS_μ, hbox2⟩
  rw [nhds_prod_eq] at hS2
  rcases Filter.mem_prod_iff.mp hS2 with ⟨S_fp, hS_fp, S_w, hS_w, hbox3⟩
  rcases mem_nhds_iff.mp hS_fp with ⟨U_fp', hU_fp'_sub, hU_fp'_open, hfp₀'⟩
  rcases mem_nhds_iff.mp hS_w with ⟨U_w', hU_w'_sub, hU_w'_open, hw₀'⟩
  rcases Metric.mem_nhds_iff.mp hS_μ with ⟨r_μ', hr_μ'_pos, hr_μ'_sub⟩
  rcases Metric.mem_nhds_iff.mp hS_u with ⟨r_u', hr_u'_pos, hr_u'_sub⟩
  refine ⟨U_fp', U_w', r_μ', r_u', hU_fp'_open, hfp₀', hU_w'_open, hw₀', hr_μ'_pos, hr_u'_pos, ?_⟩
  intro fp hfp w hw μ hμ u hu
  exact hbox1 (Set.mk_mem_prod (hbox2 (Set.mk_mem_prod
    (hbox3 (Set.mk_mem_prod (hU_fp'_sub hfp) (hU_w'_sub hw))) (hr_μ'_sub hμ))) (hr_u'_sub hu))

private lemma reg_simple_root_box
    {U_fp : Set FParam} {U_w : Set (ℝ × ℝ × ℝ)} {r_μ r_u u₀ D₀ ε : ℝ}
    {fp₀ : FParam} {w₀ : ℝ × ℝ × ℝ} {Q_reg : (FParam × ℝ × ℝ × ℝ) × ℝ × ℝ → ℝ}
    (hU_fp : IsOpen U_fp) (hfp₀ : fp₀ ∈ U_fp) (hU_w : IsOpen U_w) (hw₀ : w₀ ∈ U_w)
    (hr_μ : 0 < r_μ) (hr_u : 0 < r_u) (hε : 0 < ε) (hD₀ : D₀ ≠ 0)
    (hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Q_reg ((U_fp ×ˢ U_w) ×ˢ (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball u₀ r_u)))
    (hQ0_zero : Q_reg ((fp₀, w₀), 0, u₀) = 0)
    (hD₀_eq : deriv (fun u => Q_reg ((fp₀, w₀), 0, u)) u₀ = D₀) :
    ∃ U_fp' : Set FParam, ∃ U_w' : Set (ℝ × ℝ × ℝ), ∃ r_μ' δ₁ : ℝ,
      IsOpen U_fp' ∧ fp₀ ∈ U_fp' ∧ U_fp' ⊆ U_fp ∧
      IsOpen U_w' ∧ w₀ ∈ U_w' ∧ U_w' ⊆ U_w ∧
      0 < r_μ' ∧ r_μ' ≤ r_μ ∧ 0 < δ₁ ∧ δ₁ < r_u ∧ δ₁ ≤ ε ∧
      ∀ fp ∈ U_fp', ∀ w ∈ U_w', ∀ μ ∈ Metric.ball (0 : ℝ) r_μ',
        Q_reg ((fp, w), μ, u₀ - δ₁ / 2) * D₀ < 0 ∧
        0 < Q_reg ((fp, w), μ, u₀ + δ₁ / 2) * D₀ ∧
        ∀ t ∈ Set.Icc (u₀ - δ₁ / 2) (u₀ + δ₁ / 2),
          0 < D₀ * deriv (fun u => Q_reg ((fp, w), μ, u)) t := by
  obtain ⟨U_fp1, U_w1, r_μ1, r_u1, hU_fp1, hfp₀1, hU_w1, hw₀1, hr_μ1, hr_u1, hd1_pos⟩ :=
    nhds_iteratedDeriv_Q_pos hU_fp hfp₀ hU_w hw₀ hr_μ hr_u hQ_cd 1
      (by simp only [iteratedDeriv_one, hD₀_eq]; exact mul_self_pos.2 hD₀)
  let U_fp1' := U_fp ∩ U_fp1
  let U_w1' := U_w ∩ U_w1
  let r_μ1' := min r_μ r_μ1
  let r_u1' := min r_u r_u1
  have hr_μ1'_pos : 0 < r_μ1' := lt_min hr_μ hr_μ1
  have hr_u1'_pos : 0 < r_u1' := lt_min hr_u hr_u1
  have hr_μ1_le : r_μ1' ≤ r_μ := min_le_left _ _
  have hr_u1_le : r_u1' ≤ r_u := min_le_left _ _
  have hd1_pos' : ∀ fp ∈ U_fp1', ∀ w ∈ U_w1', ∀ μ ∈ Metric.ball (0 : ℝ) r_μ1', ∀ u ∈ Metric.ball u₀ r_u1',
      0 < D₀ * deriv (fun t => Q_reg ((fp, w), μ, t)) u := by
    intro fp hfp w hw μ hμ u hu
    have h := hd1_pos fp hfp.2 w hw.2 μ (Metric.ball_subset_ball (min_le_right _ _) hμ)
      u (Metric.ball_subset_ball (min_le_right _ _) hu)
    rwa [iteratedDeriv_one] at h
  let δ₁ := min (min (r_u / 2) ε) r_u1'
  have hδ₁_pos : 0 < δ₁ := lt_min (lt_min (half_pos hr_u) hε) hr_u1'_pos
  have hδ₁_lt_ru : δ₁ < r_u :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr_u)
  have hδ₁_le_ε : δ₁ ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₁_le_ru1 : δ₁ ≤ r_u1' := min_le_right _ _
  let u₁ := u₀ - δ₁ / 2
  let u₂ := u₀ + δ₁ / 2
  have hu_ball1 : ∀ t ∈ Set.Icc u₁ u₂, t ∈ Metric.ball u₀ r_u1' := by
    intro t ht
    dsimp [u₁, u₂] at ht
    rw [Metric.mem_ball, Real.dist_eq]
    have : |t - u₀| ≤ δ₁ / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith [hδ₁_le_ru1]
  have hQ_1d : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => Q_reg ((fp₀, w₀), 0, u)) (Metric.ball u₀ r_u) :=
    hQ_cd.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
      (fun u hu => Set.mk_mem_prod (Set.mk_mem_prod hfp₀ hw₀) (Set.mk_mem_prod (Metric.mem_ball_self hr_μ) hu))
  have hd_on : ∀ t ∈ Set.Icc u₁ u₂,
      HasDerivAt (fun u => Q_reg ((fp₀, w₀), 0, u)) (deriv (fun u => Q_reg ((fp₀, w₀), 0, u)) t) t := by
    intro t ht
    have ht_b : t ∈ Metric.ball u₀ r_u := Metric.ball_subset_ball hr_u1_le (hu_ball1 t ht)
    exact ((hQ_1d.contDiffAt (Metric.isOpen_ball.mem_nhds ht_b)).differentiableAt (by simp)).hasDerivAt
  have hcont_on1 : ContinuousOn (fun u => Q_reg ((fp₀, w₀), 0, u)) (Set.Icc u₁ u₀) :=
    fun t ht => (hd_on t ⟨ht.1, ht.2.trans (by dsimp [u₂]; linarith)⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope (fun u => Q_reg ((fp₀, w₀), 0, u))
    (deriv (fun u => Q_reg ((fp₀, w₀), 0, u))) (by dsimp [u₁]; linarith) hcont_on1
    (fun t ht => hd_on t ⟨ht.1.le, ht.2.le.trans (by dsimp [u₂]; linarith)⟩)
  have hpos_ξ₁ : 0 < D₀ * deriv (fun u => Q_reg ((fp₀, w₀), 0, u)) ξ₁ :=
    hd1_pos' fp₀ ⟨hfp₀, hfp₀1⟩ w₀ ⟨hw₀, hw₀1⟩ 0 (Metric.mem_ball_self hr_μ1'_pos) ξ₁
      (hu_ball1 ξ₁ ⟨hξ₁_mem.1.le, hξ₁_mem.2.le.trans (by dsimp [u₂]; linarith)⟩)
  have hsign1 : 0 < -(Q_reg ((fp₀, w₀), 0, u₁) * D₀) := by
    have hslope : Q_reg ((fp₀, w₀), 0, u₀) - Q_reg ((fp₀, w₀), 0, u₁) =
        deriv (fun u => Q_reg ((fp₀, w₀), 0, u)) ξ₁ * (u₀ - u₁) := by
      have := hξ₁_eq
      rw [eq_div_iff (by dsimp [u₁]; linarith)] at this
      exact this.symm
    rw [hQ0_zero, zero_sub] at hslope
    have hu01 : 0 < u₀ - u₁ := by dsimp [u₁]; linarith
    have heq : -(Q_reg ((fp₀, w₀), 0, u₁) * D₀) =
        (D₀ * deriv (fun u => Q_reg ((fp₀, w₀), 0, u)) ξ₁) * (u₀ - u₁) := by
      calc -(Q_reg ((fp₀, w₀), 0, u₁) * D₀) = (-Q_reg ((fp₀, w₀), 0, u₁)) * D₀ := by ring
      _ = (deriv (fun u => Q_reg ((fp₀, w₀), 0, u)) ξ₁ * (u₀ - u₁)) * D₀ := by rw [hslope]
      _ = (D₀ * deriv (fun u => Q_reg ((fp₀, w₀), 0, u)) ξ₁) * (u₀ - u₁) := by ring
    rw [heq]
    exact mul_pos hpos_ξ₁ hu01
  have hcont_on2 : ContinuousOn (fun u => Q_reg ((fp₀, w₀), 0, u)) (Set.Icc u₀ u₂) :=
    fun t ht => (hd_on t ⟨(by dsimp [u₁]; linarith [ht.1]), ht.2⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope (fun u => Q_reg ((fp₀, w₀), 0, u))
    (deriv (fun u => Q_reg ((fp₀, w₀), 0, u))) (by dsimp [u₂]; linarith) hcont_on2
    (fun t ht => hd_on t ⟨(by dsimp [u₁]; linarith [ht.1]), ht.2.le⟩)
  have hpos_ξ₂ : 0 < D₀ * deriv (fun u => Q_reg ((fp₀, w₀), 0, u)) ξ₂ :=
    hd1_pos' fp₀ ⟨hfp₀, hfp₀1⟩ w₀ ⟨hw₀, hw₀1⟩ 0 (Metric.mem_ball_self hr_μ1'_pos) ξ₂
      (hu_ball1 ξ₂ ⟨by dsimp [u₁]; linarith [hξ₂_mem.1], hξ₂_mem.2.le⟩)
  have hsign2 : 0 < Q_reg ((fp₀, w₀), 0, u₂) * D₀ := by
    have hslope : Q_reg ((fp₀, w₀), 0, u₂) - Q_reg ((fp₀, w₀), 0, u₀) =
        deriv (fun u => Q_reg ((fp₀, w₀), 0, u)) ξ₂ * (u₂ - u₀) := by
      have := hξ₂_eq
      rw [eq_div_iff (by dsimp [u₂]; linarith)] at this
      exact this.symm
    rw [hQ0_zero, sub_zero] at hslope
    have hu20 : 0 < u₂ - u₀ := by dsimp [u₂]; linarith
    calc 0 < (D₀ * deriv (fun u => Q_reg ((fp₀, w₀), 0, u)) ξ₂) * (u₂ - u₀) :=
          mul_pos hpos_ξ₂ hu20
      _ = Q_reg ((fp₀, w₀), 0, u₂) * D₀ := by
          rw [mul_assoc, ← hslope, mul_comm]
  have hdom_open : IsOpen ((U_fp ×ˢ U_w) ×ˢ (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball u₀ r_u)) :=
    (hU_fp.prod hU_w).prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hQ_ca1 : ContinuousAt (fun q : (FParam × ℝ × ℝ × ℝ) × ℝ × ℝ => -(Q_reg ((q.1.1, q.1.2), q.2.1, u₁) * D₀))
      ((fp₀, w₀), ((0 : ℝ), u₀)) := by
    have hq_pt1 : ((fp₀, w₀), ((0 : ℝ), u₁)) ∈ (U_fp ×ˢ U_w) ×ˢ (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball u₀ r_u) :=
      Set.mk_mem_prod (Set.mk_mem_prod hfp₀ hw₀)
        (Set.mk_mem_prod (Metric.mem_ball_self hr_μ) (Metric.ball_subset_ball hr_u1_le (hu_ball1 u₁ ⟨le_rfl, by dsimp [u₁, u₂]; linarith⟩)))
    have hq_ca := hQ_cd.continuousOn.continuousAt (hdom_open.mem_nhds hq_pt1)
    have hm : Continuous (fun q : (FParam × ℝ × ℝ × ℝ) × ℝ × ℝ => ((q.1.1, q.1.2), (q.2.1, u₁))) :=
      (continuous_fst.fst.prodMk continuous_fst.snd).prodMk (continuous_fst.comp continuous_snd |>.prodMk continuous_const)
    exact ((hq_ca.comp_of_eq hm.continuousAt rfl).mul continuousAt_const).neg
  obtain ⟨U_fp2, U_w2, r_μ2, r_u2, hU_fp2, hfp₀2, hU_w2, hw₀2, hr_μ2, hr_u2, hneg1⟩ :=
    nhds_prod4_pos_of_pos hQ_ca1 hsign1
  have hQ_ca2 : ContinuousAt (fun q : (FParam × ℝ × ℝ × ℝ) × ℝ × ℝ => Q_reg ((q.1.1, q.1.2), q.2.1, u₂) * D₀)
      ((fp₀, w₀), ((0 : ℝ), u₀)) := by
    have hq_pt2 : ((fp₀, w₀), ((0 : ℝ), u₂)) ∈ (U_fp ×ˢ U_w) ×ˢ (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball u₀ r_u) :=
      Set.mk_mem_prod (Set.mk_mem_prod hfp₀ hw₀)
        (Set.mk_mem_prod (Metric.mem_ball_self hr_μ) (Metric.ball_subset_ball hr_u1_le (hu_ball1 u₂ ⟨by dsimp [u₁, u₂]; linarith, le_rfl⟩)))
    have hq_ca := hQ_cd.continuousOn.continuousAt (hdom_open.mem_nhds hq_pt2)
    have hm : Continuous (fun q : (FParam × ℝ × ℝ × ℝ) × ℝ × ℝ => ((q.1.1, q.1.2), (q.2.1, u₂))) :=
      (continuous_fst.fst.prodMk continuous_fst.snd).prodMk (continuous_fst.comp continuous_snd |>.prodMk continuous_const)
    exact (hq_ca.comp_of_eq hm.continuousAt rfl).mul continuousAt_const
  obtain ⟨U_fp3, U_w3, r_μ3, r_u3, hU_fp3, hfp₀3, hU_w3, hw₀3, hr_μ3, hr_u3, hpos2⟩ :=
    nhds_prod4_pos_of_pos hQ_ca2 hsign2
  refine ⟨U_fp1' ∩ (U_fp2 ∩ U_fp3), U_w1' ∩ (U_w2 ∩ U_w3), min r_μ1' (min r_μ2 r_μ3), δ₁,
    (hU_fp.inter hU_fp1).inter (hU_fp2.inter hU_fp3), ⟨⟨hfp₀, hfp₀1⟩, hfp₀2, hfp₀3⟩,
    Set.inter_subset_left.trans Set.inter_subset_left,
    (hU_w.inter hU_w1).inter (hU_w2.inter hU_w3), ⟨⟨hw₀, hw₀1⟩, hw₀2, hw₀3⟩,
    Set.inter_subset_left.trans Set.inter_subset_left,
    lt_min hr_μ1'_pos (lt_min hr_μ2 hr_μ3), (min_le_left _ _).trans hr_μ1_le,
    hδ₁_pos, hδ₁_lt_ru, hδ₁_le_ε, ?_⟩
  intro fp hfp w hw μ hμ
  refine ⟨neg_pos.1 (hneg1 fp hfp.2.1 w hw.2.1 μ
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hμ) u₀ (Metric.mem_ball_self hr_u2)),
    hpos2 fp hfp.2.2 w hw.2.2 μ
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hμ) u₀ (Metric.mem_ball_self hr_u3),
    fun t ht => ?_⟩
  exact hd1_pos' fp hfp.1 w hw.1 μ (Metric.ball_subset_ball (min_le_left _ _) hμ) t (hu_ball1 t ht)

theorem lem_mult_simple_exists {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (w₀ : ℝ × ℝ × ℝ) {h₀ ε : ℝ} (hh₀ : h₀ ∈ Set.Ioo (wellHctr b₀ c₀ s c) 0)
    (hm0 : mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 h₀ = 0)
    (hdm0 : deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀ ≠ 0) (hε : 0 < ε) :
    let u₀ := Real.sqrt (h₀ - wellHctr b₀ c₀ s c)
    ∃ U_fp : Set FParam, ∃ U_w : Set (ℝ × ℝ × ℝ), ∃ r_μ δ_e : ℝ,
      IsOpen U_fp ∧ baseFParam b₀ c₀ s c ∈ U_fp ∧ IsOpen U_w ∧ w₀ ∈ U_w ∧ 0 < r_μ ∧ 0 < δ_e ∧
      ∀ (lp : LienardParams) (wr : WellRootData lp) (w : ℝ × ℝ × ℝ) (μ : ℝ),
        lpToFParam lp ∈ U_fp → w ∈ U_w → μ ∈ Metric.ball (0 : ℝ) r_μ → μ ≠ 0 →
        lp.A = μ * w.1 → lp.B = μ * w.2.1 → lp.C = μ * w.2.2 →
        wr.p_ν ^ (1 / lp.k) ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e →
        ∃ Γ : Set (ℝ × ℝ), ∃ so : SingleOval lp wr Γ,
          IsLimitCycle (normalField lp.toNormalParams) Γ ∧
          IsHyperbolic (normalField lp.toNormalParams) Γ ∧
          (∀ q ∈ Γ, 0 < lp.s * q.1) ∧
          |so.v_pos so.e - u₀| < ε ∧
          0 < (floquetMultiplier (normalField lp.toNormalParams) Γ - 1) *
            (μ * deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀) := by
  dsimp only
  set fp₀ := baseFParam b₀ c₀ s c
  set u₀ := Real.sqrt (h₀ - wellHctr b₀ c₀ s c)
  have hu₀_pos : 0 < u₀ := Real.sqrt_pos.2 (sub_pos.2 hh₀.1)
  have hu₀_sq : u₀ ^ 2 = h₀ - wellHctr b₀ c₀ s c := Real.sq_sqrt (sub_nonneg.2 hh₀.1.le)
  have hu₀_lt : u₀ ^ 2 < -wellHctr b₀ c₀ s c := by linarith [hh₀.2, hu₀_sq]
  have hh₀_eq : wellHctr b₀ c₀ s c + u₀ ^ 2 = h₀ := by linarith [hu₀_sq]
  obtain ⟨U_fp, U_w, r_μ, r_u, δ_e, T₀, e_ctr, P_reg, T_reg, Q_reg, solMap,
      hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, hδ_e, _, _, _, he_prop,
      hP_cd, hT_cd, hQ_cd, _, _, hu_pos, hPQ, hQ0, hode_all⟩ :=
    exists_Q_reg hval hs havail w₀ hu₀_pos hu₀_lt
  set D₀ := deriv (fun u => Q_reg ((fp₀, w₀), 0, u)) u₀
  have hD₀_eq : D₀ = 2 * u₀ ^ 2 * c_fac b₀ c₀ s c u₀ *
      deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀ := by
    rw [← hh₀_eq]
    exact deriv_Q_reg_base_eq hval hs havail w₀ hw₀ hr_u hu₀_pos hu₀_lt hQ0 (by rwa [hh₀_eq])
  have hcfac_pos : 0 < c_fac b₀ c₀ s c u₀ := c_fac_pos hval hs havail hu₀_lt
  have hD₀_ne : D₀ ≠ 0 := by
    rw [hD₀_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hu₀_pos.ne')) hcfac_pos.ne') hdm0
  have hQ0_zero : Q_reg ((fp₀, w₀), 0, u₀) = 0 := by
    rw [hQ0 w₀ hw₀ u₀ (Metric.mem_ball_self hr_u), hh₀_eq, hm0, mul_zero]
  obtain ⟨U_fp', U_w', r_μ', δ₁, hU_fp', hfp₀', hU_fp'_sub, hU_w', hw₀', hU_w'_sub,
      hr_μ', hr_μ'_le, hδ₁_pos, hδ₁_lt_ru, hδ₁_le_ε, hbox⟩ :=
    reg_simple_root_box hU_fp hfp₀ hU_w hw₀ hr_μ hr_u hε hD₀_ne hQ_cd hQ0_zero rfl
  refine ⟨U_fp', U_w', r_μ', δ_e, hU_fp', hfp₀', hU_w', hw₀', hr_μ', hδ_e, ?_⟩
  intro lp wr w μ hfp_mem hw_mem hμ_mem hμ_ne hA hB hC he_ball
  have hfp_0 := hU_fp'_sub hfp_mem
  have hw_0 := hU_w'_sub hw_mem
  have hμ_0 := Metric.ball_subset_ball hr_μ'_le hμ_mem
  obtain ⟨hs_lo, hs_hi, hd_pos⟩ := hbox _ hfp_mem _ hw_mem _ hμ_mem
  let u₁ := u₀ - δ₁ / 2
  let u₂ := u₀ + δ₁ / 2
  have hu_icc_ball : ∀ u ∈ Set.Icc u₁ u₂, u ∈ Metric.ball u₀ r_u := by
    intro u hu
    dsimp [u₁, u₂] at hu
    rw [Metric.mem_ball, Real.dist_eq]
    have : |u - u₀| ≤ δ₁ / 2 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    linarith
  have hQ_cont_1d : ContinuousOn (fun u => Q_reg ((lpToFParam lp, w), μ, u)) (Set.Icc u₁ u₂) :=
    (hQ_cd.continuousOn.comp
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      (fun u hu => Set.mk_mem_prod (Set.mk_mem_prod hfp_0 hw_0) (Set.mk_mem_prod hμ_0 (hu_icc_ball u hu))))
  have hQ_sign12 : Q_reg ((lpToFParam lp, w), μ, u₁) ≤ 0 ∧ 0 ≤ Q_reg ((lpToFParam lp, w), μ, u₂) ∨
      Q_reg ((lpToFParam lp, w), μ, u₂) ≤ 0 ∧ 0 ≤ Q_reg ((lpToFParam lp, w), μ, u₁) := by
    rcases lt_trichotomy D₀ 0 with hD_neg | hD_z | hD_pos
    · right
      have hhi : Q_reg ((lpToFParam lp, w), μ, u₂) < 0 := by
        dsimp only [u₂]
        rcases mul_pos_iff.mp hs_hi with ⟨_, h⟩ | ⟨h, _⟩
        · linarith
        · exact h
      have hlo : 0 < Q_reg ((lpToFParam lp, w), μ, u₁) := by
        dsimp only [u₁]
        rcases mul_neg_iff.mp hs_lo with ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · linarith
      exact ⟨hhi.le, hlo.le⟩
    · exact absurd hD_z hD₀_ne
    · left
      have hlo : Q_reg ((lpToFParam lp, w), μ, u₁) < 0 := by
        dsimp only [u₁]
        rcases mul_neg_iff.mp hs_lo with ⟨_, h⟩ | ⟨h, _⟩
        · linarith
        · exact h
      have hhi : 0 < Q_reg ((lpToFParam lp, w), μ, u₂) := by
        dsimp only [u₂]
        rcases mul_pos_iff.mp hs_hi with ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · linarith
      exact ⟨hlo.le, hhi.le⟩
  obtain ⟨u_star, hu_star_mem, hu_star_Q⟩ : ∃ u_star ∈ Set.Icc u₁ u₂,
      Q_reg ((lpToFParam lp, w), μ, u_star) = 0 := by
    rcases hQ_sign12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc (by dsimp [u₁, u₂]; linarith) hQ_cont_1d ⟨h1, h2⟩
    · exact intermediate_value_Icc' (by dsimp [u₁, u₂]; linarith) hQ_cont_1d ⟨h1, h2⟩
  have hu_star_ball : u_star ∈ Metric.ball u₀ r_u := hu_icc_ball u_star hu_star_mem
  have hu_star_pos : 0 < u_star := (hu_pos u_star hu_star_ball).1
  have hu_star_close : |u_star - u₀| < ε := by
    dsimp [u₁, u₂] at hu_star_mem
    have : |u_star - u₀| ≤ δ₁ / 2 := abs_le.2 ⟨by linarith [hu_star_mem.1], by linarith [hu_star_mem.2]⟩
    linarith [hδ₁_le_ε]
  set fp := lpToFParam lp
  set q_star := ((fp, w), μ, u_star)
  obtain ⟨hT_pos, hT_lt, _, hsol_ode, _, hsol_0, hsol_T, hsol_cross⟩ :=
    hode_all fp hfp_0 w hw_0 μ hμ_0 u_star hu_star_ball
  let sol := fun t => if ht : t ∈ Set.Icc (-1) (T₀ + 1) then
    solMap ((fp, w, μ), e_ctr fp, u_star) ⟨t, ht⟩ else (0, 0)
  have hsol_0' : sol 0 = (e_ctr fp, u_star) := hsol_0
  have hsol_T' : sol (T_reg q_star) = (e_ctr fp, P_reg q_star) := hsol_T
  have hP_eq : P_reg q_star = u_star := by
    have := hPQ fp hfp_0 w hw_0 μ hμ_0 u_star hu_star_ball
    rw [hu_star_Q, mul_zero, sub_eq_zero] at this
    exact this
  have hRHS_eq : ∀ y : ℝ × ℝ, lienardRHS ((fp, w, μ), y) =
      (y.2, lp.F y.1 + lp.G y.1 * y.2) := by
    intro y
    have hlp := lpToFParam_eq lp w μ hA hB hC y.1
    change (y.2, F_fam fp y.1 + G_fam (fp 0) w μ y.1 * y.2) = _
    rw [hlp.2.1, hlp.2.2]
  let γ_s : ℝ → ℝ × ℝ := fun t => lp.fromLienard (sol (t / lp.δ))
  have hT_norm_pos : 0 < lp.δ * T_reg q_star := mul_pos lp.hδ_pos hT_pos
  have he_ctr_pos : 0 < e_ctr fp := (he_prop fp hfp_0).2.1
  let p₀ := lp.fromLienard (e_ctr fp, 2 * u_star / 3)
  let n : ℝ × ℝ := (0, 1 / (e_ctr fp * lp.δ))
  have hn_ne : n ≠ 0 := by
    intro h
    have h2 : (0 : ℝ) = 1 / (e_ctr fp * lp.δ) := (congrArg Prod.snd h).symm
    exact absurd h2 (ne_of_lt (one_div_pos.2 (mul_pos he_ctr_pos lp.hδ_pos)))
  have hp₀_add : ∀ u : ℝ, p₀ + u • n = lp.fromLienard (e_ctr fp, 2 * u_star / 3 + u) := by
    intro u
    ext
    · simp [p₀, n, LienardParams.fromLienard]
    · simp [p₀, n, LienardParams.fromLienard]; ring
  have hγ_ode : ∀ t ∈ Set.Icc 0 (lp.δ * T_reg q_star),
      HasDerivAt γ_s ((normalField lp.toNormalParams).eval (γ_s t)) t := by
    intro t ht
    have hτ : t / lp.δ ∈ Set.Icc 0 (T_reg q_star) :=
      ⟨div_nonneg ht.1 lp.hδ_pos.le, (div_le_iff₀ lp.hδ_pos).2 (by simpa [mul_comm] using ht.2)⟩
    have h1 := hsol_ode (t / lp.δ) hτ
    have hd_s : HasDerivAt sol ((sol (t / lp.δ)).2, lp.F (sol (t / lp.δ)).1 + lp.G (sol (t / lp.δ)).1 * (sol (t / lp.δ)).2) (t / lp.δ) := by
      rw [← hRHS_eq]; exact h1.1
    exact lp.hasDerivAt_fromLienard_of_ode h1.2 hd_s
  have hγ_0 : γ_s 0 = p₀ + (u_star / 3) • n := by
    dsimp [γ_s]; rw [zero_div, hsol_0', hp₀_add]; congr 2; ring
  have hγ_T : γ_s (lp.δ * T_reg q_star) = p₀ + (u_star / 3) • n := by
    dsimp [γ_s]
    rw [mul_div_cancel_left₀ _ lp.hδ_pos.ne', hsol_T', hP_eq, hp₀_add]; congr 2; ring
  have hγ_no : ∀ t ∈ Set.Ioo 0 (lp.δ * T_reg q_star),
      γ_s t ∉ (fun u => p₀ + u • n) '' Set.Ioo (-(u_star / 2)) (u_star / 2) := by
    rintro t ht ⟨u, hu_mem, heq⟩
    dsimp only at heq
    rw [hp₀_add u] at heq
    have hτ : t / lp.δ ∈ Set.Ioo 0 (T_reg q_star) :=
      ⟨div_pos ht.1 lp.hδ_pos, (div_lt_iff₀ lp.hδ_pos).2 (by simpa [mul_comm] using ht.2)⟩
    have h_sol_pos : 0 < (sol (t / lp.δ)).1 := (hsol_ode (t / lp.δ) ⟨hτ.1.le, hτ.2.le⟩).2
    have hto := congrArg lp.toLienard heq
    rw [lp.toLienard_fromLienard (by simpa using he_ctr_pos),
      lp.toLienard_fromLienard (by simpa using h_sol_pos)] at hto
    have h1 : (sol (t / lp.δ)).1 = e_ctr fp := congrArg Prod.fst hto |>.symm
    have h2 : (sol (t / lp.δ)).2 = 2 * u_star / 3 + u := congrArg Prod.snd hto |>.symm
    have hneg := hsol_cross (t / lp.δ) hτ h1
    linarith [hu_mem.1, hu_star_pos]
  obtain ⟨γ', hΓ_per, hΓ_range, _⟩ := periodicOrbit_of_return_segment hT_norm_pos
    (by linarith) ⟨by linarith, by linarith⟩ hn_ne hγ_ode hγ_0 hγ_T hγ_no
  let Γ := Set.range γ'
  have hside : ∀ q ∈ Γ, 0 < lp.s * q.1 := by
    intro q hq
    dsimp only [Γ] at hq
    rw [hΓ_range] at hq
    rcases hq with ⟨t, ht, rfl⟩
    have hτ : t / lp.δ ∈ Set.Icc 0 (T_reg q_star) :=
      ⟨div_nonneg ht.1 lp.hδ_pos.le, (div_le_iff₀ lp.hδ_pos).2 (by simpa [mul_comm] using ht.2)⟩
    have hz_pos : 0 < (sol (t / lp.δ)).1 := (hsol_ode (t / lp.δ) hτ).2
    dsimp [γ_s, LienardParams.fromLienard]
    have hs2 : lp.s * lp.s = 1 := by rcases lp.hs with h | h <;> rw [h] <;> norm_num
    rw [← mul_div_assoc, ← mul_assoc, hs2, one_mul]
    exact div_pos (Real.rpow_pos_of_pos hz_pos _) lp.hσ_pos
  obtain ⟨so⟩ := lp.exists_single_oval_of_well wr hΓ_per hside
  have he_eq := singleOval_e_eq_e_ctr he_prop lp wr so hfp_0 hA hB hC (by rwa [so.he_eq])
  have hv_pos_eq : so.v_pos so.e = u_star := by
    have hmem_Γ : lp.fromLienard (e_ctr fp, u_star) ∈ Γ := by
      dsimp only [Γ]
      rw [hΓ_range]
      refine ⟨0, ⟨le_rfl, hT_norm_pos.le⟩, ?_⟩
      dsimp [γ_s]; rw [zero_div, hsol_0']
    dsimp only [Γ] at hmem_Γ
    rw [so.hγ_range] at hmem_Γ
    rcases hmem_Γ with ⟨t_0, ht_0⟩
    have hTL_pos : 0 < so.T_L := lt_trans so.ht_max_Ioo.1 so.ht_max_Ioo.2
    let k_int : ℤ := ⌊(t_0 / lp.δ) / so.T_L⌋
    let τ : ℝ := t_0 / lp.δ - (k_int : ℝ) * so.T_L
    have hτ_mem : τ ∈ Set.Icc 0 so.T_L := by
      have hfl := Int.fract_nonneg ((t_0 / lp.δ) / so.T_L)
      have hfl1 := Int.fract_lt_one ((t_0 / lp.δ) / so.T_L)
      have h_eq : τ = Int.fract ((t_0 / lp.δ) / so.T_L) * so.T_L := by
        rw [Int.fract]
        dsimp only [τ, k_int]
        field_simp [hTL_pos.ne']
      rw [h_eq]
      exact ⟨mul_nonneg hfl hTL_pos.le, mul_le_of_le_one_left hTL_pos.le hfl1.le⟩
    have hper_int : so.γ (lp.δ * τ) = so.γ t_0 := by
      have harg : lp.δ * τ = t_0 + ((-k_int : ℤ) : ℝ) * (lp.δ * so.T_L) := by
        dsimp only [τ]
        push_cast
        field_simp [lp.hδ_pos.ne']
        ring
      rw [harg]
      exact (Function.Periodic.int_mul so.hγ_per (-k_int)) t_0
    have hw_τ : so.w τ = (so.e, u_star) := by
      rw [so.hw_def, hper_int, ht_0, lp.toLienard_fromLienard (by simpa using he_ctr_pos), he_eq]
    by_cases hτ_top : τ ≤ so.t_max
    · have ht_top := so.hw_graph_top τ ⟨hτ_mem.1, hτ_top⟩
      rw [hw_τ] at ht_top
      exact ((congrArg Prod.snd ht_top).trans (by rw [congrArg Prod.fst ht_top])).symm
    · push Not at hτ_top
      exfalso
      rcases lt_or_eq_of_le hτ_mem.2 with hτ_lt | hτ_eq
      · have hneg := so.hv_neg_bot τ ⟨hτ_top, hτ_lt⟩
        rw [hw_τ] at hneg
        linarith
      · have hper0 := so.hw_per 0
        rw [zero_add, so.hw0] at hper0
        rw [hτ_eq, hper0] at hw_τ
        have h0 : (0 : ℝ) = u_star := congrArg Prod.snd hw_τ
        linarith
  have hlink := regReturn_singleOval_link he_prop hP_cd hT_cd hPQ hu_pos hode_all
    lp wr so hfp_0 hw_0 hμ_0 hA hB hC (by rwa [so.he_eq]) (by rwa [hv_pos_eq])
  rw [hv_pos_eq] at hlink
  let δ' := r_u - dist u_star u₀
  have hδ' : 0 < δ' := sub_pos.2 (Metric.mem_ball.1 hu_star_ball)
  have hu_sub : ∀ u ∈ Set.Ioo (u_star - δ') (u_star + δ'), u ∈ Metric.ball u₀ r_u := by
    intro u hu
    rw [Metric.mem_ball, Real.dist_eq]
    have hab : |u - u_star| < δ' := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have htri : |u - u₀| ≤ |u - u_star| + |u_star - u₀| := by
      have := abs_add_le (u - u_star) (u_star - u₀)
      simpa [sub_eq_add_neg, add_assoc] using this
    dsimp only [δ'] at hδ' hab
    rw [Metric.mem_ball, Real.dist_eq] at hu_star_ball
    rw [Real.dist_eq] at hδ' hab
    linarith [htri, hab]
  obtain ⟨δ'', _, hret⟩ := hlink.2.2.2.2 hδ' hu_sub
  have hfl_eq : floquetMultiplier (normalField lp.toNormalParams) Γ =
      deriv (fun s_u => P_reg ((lpToFParam lp, w), μ, u_star + s_u) - u_star) 0 :=
    floquetMultiplier_eq_deriv hret
  have hQ_1d : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => Q_reg ((lpToFParam lp, w), μ, u))
      (Metric.ball u₀ r_u) :=
    hQ_cd.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
      (fun u hu => Set.mk_mem_prod (Set.mk_mem_prod hfp_0 hw_0) (Set.mk_mem_prod hμ_0 hu))
  have hQ_at : HasDerivAt (fun u => Q_reg ((lpToFParam lp, w), μ, u))
      (deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_star) u_star :=
    ((hQ_1d.contDiffAt (Metric.isOpen_ball.mem_nhds hu_star_ball)).differentiableAt (by simp)).hasDerivAt
  have hev_P : (fun s_u => P_reg ((lpToFParam lp, w), μ, u_star + s_u) - u_star) =ᶠ[nhds (0 : ℝ)]
      (fun s_u => s_u + μ * Q_reg ((lpToFParam lp, w), μ, u_star + s_u)) := by
    filter_upwards [(Metric.isOpen_ball (x := u₀) (ε := r_u)).preimage
      (continuous_const.add continuous_id) |>.mem_nhds
        (show u_star + (0 : ℝ) ∈ Metric.ball u₀ r_u by simpa only [add_zero] using hu_star_ball)] with s_u hs_u
    have := hPQ fp hfp_0 w hw_0 μ hμ_0 (u_star + s_u) hs_u
    linarith
  have hd_shift : HasDerivAt (fun s_u => s_u + μ * Q_reg ((lpToFParam lp, w), μ, u_star + s_u))
      (1 + μ * deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_star) 0 := by
    have hQ_at' : HasDerivAt (fun u => Q_reg ((lpToFParam lp, w), μ, u))
        (deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_star) (u_star + 0) := by
      rwa [add_zero]
    have hd_q : HasDerivAt (fun s_u => Q_reg ((lpToFParam lp, w), μ, u_star + s_u))
        (deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_star) 0 :=
      hQ_at'.comp_const_add u_star 0
    exact (hasDerivAt_id (0 : ℝ)).add (hd_q.const_mul μ)
  have hfl_sub : floquetMultiplier (normalField lp.toNormalParams) Γ - 1 =
      μ * deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_star := by
    rw [hfl_eq, hev_P.deriv_eq, hd_shift.deriv]
    ring
  have hd_pos_star : 0 < D₀ * deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_star :=
    hd_pos u_star hu_star_mem
  have hfl_ne : floquetMultiplier (normalField lp.toNormalParams) Γ ≠ 1 := by
    intro heq1
    have h0 : μ * deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_star = 0 := by linarith
    have h1 := (mul_eq_zero.mp h0).resolve_left hμ_ne
    rw [h1, mul_zero] at hd_pos_star
    exact lt_irrefl 0 hd_pos_star
  have hhyp : IsHyperbolic (normalField lp.toNormalParams) Γ := hfl_ne
  have hlc : IsLimitCycle (normalField lp.toNormalParams) Γ := by
    have hret1 : returnMultiplicity (fun s_u => P_reg ((lpToFParam lp, w), μ, u_star + s_u) - u_star) ≤ 1 := by
      refine sInf_le ⟨1, rfl, ?_⟩
      rw [iteratedDeriv_one]
      have hd_sub : deriv (fun s => (P_reg ((lpToFParam lp, w), μ, u_star + s) - u_star) - s) 0 =
          floquetMultiplier (normalField lp.toNormalParams) Γ - 1 := by
        have h1 : HasDerivAt (fun s_u => P_reg ((lpToFParam lp, w), μ, u_star + s_u) - u_star)
            (1 + μ * deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_star) 0 :=
          hd_shift.congr_of_eventuallyEq hev_P
        have h2 : HasDerivAt (fun s => (P_reg ((lpToFParam lp, w), μ, u_star + s) - u_star) - s)
            (1 + μ * deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_star - 1) 0 :=
          h1.sub (hasDerivAt_id (0 : ℝ))
        rw [h2.deriv, ← hfl_sub]
        ring
      rw [hd_sub]
      exact sub_ne_zero.2 hfl_ne
    exact isLimitCycle_of_returnMultiplicity_lt_top hret (lt_of_le_of_lt hret1 (by decide))
  refine ⟨Γ, so, hlc, hhyp, hside, by rwa [hv_pos_eq], ?_⟩
  rw [hfl_sub]
  have hpos_fac : 0 < 2 * u₀ ^ 2 * c_fac b₀ c₀ s c u₀ :=
    mul_pos (mul_pos two_pos (pow_pos hu₀_pos 2)) hcfac_pos
  have hprod_d : (D₀ * deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_star) =
      (2 * u₀ ^ 2 * c_fac b₀ c₀ s c u₀) *
      (deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀ *
        deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_star) := by
    rw [hD₀_eq]; ring
  rw [hprod_d] at hd_pos_star
  have hdm_pos : 0 < deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀ *
      deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_star :=
    (mul_pos_iff_of_pos_left hpos_fac).1 hd_pos_star
  calc 0 < (μ ^ 2) * (deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀ *
        deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_star) :=
      mul_pos (sq_pos_of_ne_zero hμ_ne) hdm_pos
    _ = μ * deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_star *
        (μ * deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀) := by ring

lemma below_boundary_stability_sign_reg {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (w₀ : ℝ × ℝ × ℝ) {h₀ : ℝ} (hh₀ : h₀ ∈ Set.Ioo (wellHctr b₀ c₀ s c) 0)
    (hm0 : mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 h₀ = 0)
    (hdm0 : deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀ ≠ 0) :
    let u₀ := Real.sqrt (h₀ - wellHctr b₀ c₀ s c)
    ∃ U_fp : Set FParam, ∃ U_w : Set (ℝ × ℝ × ℝ), ∃ r_μ r_u δ_e : ℝ,
      IsOpen U_fp ∧ baseFParam b₀ c₀ s c ∈ U_fp ∧ IsOpen U_w ∧ w₀ ∈ U_w ∧ 0 < r_μ ∧ 0 < r_u ∧ 0 < δ_e ∧
      ∀ (lp : LienardParams) (wr : WellRootData lp) {Γ : Set (ℝ × ℝ)}
        (so : SingleOval lp wr Γ) (w : ℝ × ℝ × ℝ) (μ : ℝ),
        lpToFParam lp ∈ U_fp → w ∈ U_w → μ ∈ Metric.ball (0 : ℝ) r_μ → μ ≠ 0 →
        lp.A = μ * w.1 → lp.B = μ * w.2.1 → lp.C = μ * w.2.2 →
        wr.p_ν ^ (1 / lp.k) ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e →
        so.v_pos so.e ∈ Metric.ball u₀ r_u →
        0 < (floquetMultiplier (normalField lp.toNormalParams) Γ - 1) *
          (μ * deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀) := by
  dsimp only
  set fp₀ := baseFParam b₀ c₀ s c
  set u₀ := Real.sqrt (h₀ - wellHctr b₀ c₀ s c)
  have hu₀_pos : 0 < u₀ := Real.sqrt_pos.2 (sub_pos.2 hh₀.1)
  have hu₀_sq : u₀ ^ 2 = h₀ - wellHctr b₀ c₀ s c := Real.sq_sqrt (sub_nonneg.2 hh₀.1.le)
  have hu₀_lt : u₀ ^ 2 < -wellHctr b₀ c₀ s c := by linarith [hh₀.2, hu₀_sq]
  have hh₀_eq : wellHctr b₀ c₀ s c + u₀ ^ 2 = h₀ := by linarith [hu₀_sq]
  obtain ⟨U_fp, U_w, r_μ, r_u, δ_e, T₀, e_ctr, P_reg, T_reg, Q_reg, solMap,
      hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, hδ_e, _, _, _, he_prop,
      hP_cd, hT_cd, hQ_cd, _, _, hu_pos, hPQ, hQ0, hode_all⟩ :=
    exists_Q_reg hval hs havail w₀ hu₀_pos hu₀_lt
  set D₀ := deriv (fun u => Q_reg ((fp₀, w₀), 0, u)) u₀
  have hD₀_eq : D₀ = 2 * u₀ ^ 2 * c_fac b₀ c₀ s c u₀ *
      deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀ := by
    rw [← hh₀_eq]
    exact deriv_Q_reg_base_eq hval hs havail w₀ hw₀ hr_u hu₀_pos hu₀_lt hQ0 (by rwa [hh₀_eq])
  have hcfac_pos : 0 < c_fac b₀ c₀ s c u₀ := c_fac_pos hval hs havail hu₀_lt
  have hD₀_ne : D₀ ≠ 0 := by
    rw [hD₀_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hu₀_pos.ne')) hcfac_pos.ne') hdm0
  obtain ⟨U_fp1, U_w1, r_μ1, r_u1, hU_fp1, hfp₀1, hU_w1, hw₀1, hr_μ1, hr_u1, hd1_pos⟩ :=
    nhds_iteratedDeriv_Q_pos hU_fp hfp₀ hU_w hw₀ hr_μ hr_u hQ_cd 1
      (by simp only [iteratedDeriv_one]; exact mul_self_pos.2 hD₀_ne)
  refine ⟨U_fp ∩ U_fp1, U_w ∩ U_w1, min r_μ r_μ1, min r_u r_u1, δ_e,
    hU_fp.inter hU_fp1, ⟨hfp₀, hfp₀1⟩, hU_w.inter hU_w1, ⟨hw₀, hw₀1⟩,
    lt_min hr_μ hr_μ1, lt_min hr_u hr_u1, hδ_e, ?_⟩
  intro lp wr Γ so w μ hfp hw hμ hμ_ne hA hB hC he_ball hu_ball
  have hfp_0 := hfp.1; have hw_0 := hw.1
  have hμ_0 := Metric.ball_subset_ball (min_le_left _ _) hμ
  have hu_0 := Metric.ball_subset_ball (min_le_left _ _) hu_ball
  have hlink := regReturn_singleOval_link he_prop hP_cd hT_cd hPQ hu_pos hode_all
    lp wr so hfp_0 hw_0 hμ_0 hA hB hC (by rwa [so.he_eq]) hu_0
  let u_s := so.v_pos so.e
  let δ' := r_u - dist u_s u₀
  have hδ' : 0 < δ' := sub_pos.2 (Metric.mem_ball.1 hu_0)
  have hu_sub : ∀ u ∈ Set.Ioo (u_s - δ') (u_s + δ'), u ∈ Metric.ball u₀ r_u := by
    intro u hu
    rw [Metric.mem_ball, Real.dist_eq]
    have hab : |u - u_s| < δ' := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have htri : |u - u₀| ≤ |u - u_s| + |u_s - u₀| := by
      have := abs_add_le (u - u_s) (u_s - u₀)
      simpa [sub_eq_add_neg, add_assoc] using this
    dsimp only [δ'] at hδ' hab
    rw [Metric.mem_ball, Real.dist_eq] at hu_0
    rw [Real.dist_eq] at hδ' hab
    linarith [htri, hab]
  obtain ⟨δ'', _, hret⟩ := hlink.2.2.2.2 hδ' hu_sub
  have hfl_eq := floquetMultiplier_eq_deriv hret
  have hQ_1d : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => Q_reg ((lpToFParam lp, w), μ, u))
      (Metric.ball u₀ r_u) :=
    hQ_cd.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
      (fun u hu => Set.mk_mem_prod (Set.mk_mem_prod hfp_0 hw_0) (Set.mk_mem_prod hμ_0 hu))
  have hQ_at : HasDerivAt (fun u => Q_reg ((lpToFParam lp, w), μ, u))
      (deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_s) (u_s + 0) := by
    rw [add_zero]
    exact ((hQ_1d.contDiffAt (Metric.isOpen_ball.mem_nhds hu_0)).differentiableAt (by simp)).hasDerivAt
  have hev_P : (fun s_u => P_reg ((lpToFParam lp, w), μ, u_s + s_u) - u_s) =ᶠ[nhds (0 : ℝ)]
      (fun s_u => s_u + μ * Q_reg ((lpToFParam lp, w), μ, u_s + s_u)) := by
    filter_upwards [(Metric.isOpen_ball (x := u₀) (ε := r_u)).preimage
      (continuous_const.add continuous_id) |>.mem_nhds
        (show u_s + (0 : ℝ) ∈ Metric.ball u₀ r_u by simpa only [add_zero] using hu_0)] with s_u hs_u
    have := hPQ (lpToFParam lp) hfp_0 w hw_0 μ hμ_0 (u_s + s_u) hs_u
    linarith
  have hd_shift : HasDerivAt (fun s_u => s_u + μ * Q_reg ((lpToFParam lp, w), μ, u_s + s_u))
      (1 + μ * deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_s) 0 :=
    (hasDerivAt_id (0 : ℝ)).add ((hQ_at.comp_const_add u_s 0).const_mul μ)
  have hfl_sub : floquetMultiplier (normalField lp.toNormalParams) Γ - 1 =
      μ * deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_s := by
    rw [hfl_eq, hev_P.deriv_eq, hd_shift.deriv]; ring
  have hd_pos_star : 0 < D₀ * deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_s := by
    have h := hd1_pos (lpToFParam lp) hfp.2 w hw.2 μ (Metric.ball_subset_ball (min_le_right _ _) hμ)
      u_s (Metric.ball_subset_ball (min_le_right _ _) hu_ball)
    rwa [iteratedDeriv_one] at h
  have hpos_fac : 0 < 2 * u₀ ^ 2 * c_fac b₀ c₀ s c u₀ :=
    mul_pos (mul_pos two_pos (pow_pos hu₀_pos 2)) hcfac_pos
  have hdm_pos : 0 < deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀ *
      deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_s := by
    have hprod : D₀ * deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_s =
        (2 * u₀ ^ 2 * c_fac b₀ c₀ s c u₀) *
        (deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀ *
          deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_s) := by rw [hD₀_eq]; ring
    rw [hprod] at hd_pos_star
    exact (mul_pos_iff_of_pos_left hpos_fac).1 hd_pos_star
  rw [hfl_sub]
  calc 0 < μ ^ 2 * (deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀ *
        deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_s) :=
      mul_pos (sq_pos_of_ne_zero hμ_ne) hdm_pos
    _ = μ * deriv (fun u => Q_reg ((lpToFParam lp, w), μ, u)) u_s *
        (μ * deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀) := by ring

lemma below_boundary_stability_sign_ctr {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (w₀ : ℝ × ℝ × ℝ)
    (hm0 : mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 (wellHctr b₀ c₀ s c) = 0)
    (hdm0 : deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) (wellHctr b₀ c₀ s c) ≠ 0) :
    ∃ U_fp : Set FParam, ∃ U_w : Set (ℝ × ℝ × ℝ), ∃ r_μ r_u δ_e : ℝ,
      IsOpen U_fp ∧ baseFParam b₀ c₀ s c ∈ U_fp ∧ IsOpen U_w ∧ w₀ ∈ U_w ∧ 0 < r_μ ∧ 0 < r_u ∧ 0 < δ_e ∧
      ∀ (lp : LienardParams) (wr : WellRootData lp) {Γ : Set (ℝ × ℝ)}
        (so : SingleOval lp wr Γ) (w : ℝ × ℝ × ℝ) (μ : ℝ),
        lpToFParam lp ∈ U_fp → w ∈ U_w → μ ∈ Metric.ball (0 : ℝ) r_μ → μ ≠ 0 →
        lp.A = μ * w.1 → lp.B = μ * w.2.1 → lp.C = μ * w.2.2 →
        wr.p_ν ^ (1 / lp.k) ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e →
        so.v_pos so.e ∈ Metric.ball (0 : ℝ) r_u →
        -so.v_neg so.e ∈ Metric.ball (0 : ℝ) r_u →
        0 < (floquetMultiplier (normalField lp.toNormalParams) Γ - 1) *
          (μ * deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) (wellHctr b₀ c₀ s c)) := by
  set fp₀ := baseFParam b₀ c₀ s c
  obtain ⟨U_fp, U_w, r_μ, r_u, δ_e, e_ctr, P_ctr, T_ctr, Q_ctr,
      hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, hδ_e, _, _, he_prop,
      hP_cd, hT_cd, hQ_cd, _, _, hPQ, hsmall, hQ0, hode_all⟩ :=
    exists_Q_ctr_bounded hval hs havail w₀
  set D₂ := iteratedDeriv 2 (fun u => Q_ctr ((fp₀, w₀), 0, u)) 0
  have hD₂_eq : D₂ = 2 * c_fac b₀ c₀ s c 0 *
      deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) (wellHctr b₀ c₀ s c) :=
    deriv2_Q_ctr_base_eq hval hs havail w₀ hw₀ hr_u hQ0 hm0
  have hc0_lt : (0 : ℝ) ^ 2 < -wellHctr b₀ c₀ s c := by
    simpa using neg_pos.2 (wellHctr_neg hval hs havail)
  have hcfac_pos : 0 < c_fac b₀ c₀ s c 0 := c_fac_pos hval hs havail hc0_lt
  have hD₂_ne : D₂ ≠ 0 := by
    rw [hD₂_eq]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hcfac_pos.ne') hdm0
  obtain ⟨U_fp1, U_w1, r_μ1, r_u1, hU_fp1, hfp₀1, hU_w1, hw₀1, hr_μ1, hr_u1, hd2_pos⟩ :=
    nhds_iteratedDeriv_Q_pos hU_fp hfp₀ hU_w hw₀ hr_μ hr_u hQ_cd 2 (mul_self_pos.2 hD₂_ne)
  refine ⟨U_fp ∩ U_fp1, U_w ∩ U_w1, min r_μ r_μ1, min r_u r_u1, δ_e,
    hU_fp.inter hU_fp1, ⟨hfp₀, hfp₀1⟩, hU_w.inter hU_w1, ⟨hw₀, hw₀1⟩,
    lt_min hr_μ hr_μ1, lt_min hr_u hr_u1, hδ_e, ?_⟩
  intro lp wr Γ so w μ hfp hw hμ hμ_ne hA hB hC he_ball hup_ball hun_ball
  have hfp_0 := hfp.1; have hw_0 := hw.1
  have hμ_0 := Metric.ball_subset_ball (min_le_left _ _) hμ
  have hup_0 := Metric.ball_subset_ball (min_le_left _ _) hup_ball
  have hun_0 := Metric.ball_subset_ball (min_le_left _ _) hun_ball
  let u_pos := so.v_pos so.e
  let u_neg := -so.v_neg so.e
  have he_Ioo : so.e ∈ Set.Ioo so.m so.n := ⟨so.hm_lt_e, so.he_lt_n⟩
  have hu_pos_gt : 0 < u_pos := (so.hv_Ioo_pos so.e he_Ioo).1
  have hu_neg_lt : u_neg < 0 := neg_lt_zero.2 (so.hv_Ioo_pos so.e he_Ioo).2
  have hsm_pos : |μ * Q_ctr ((lpToFParam lp, w), μ, u_pos)| < 1 :=
    lt_trans (hsmall _ hfp_0 _ hw_0 _ hμ_0 _ hup_0) (by norm_num)
  have hsm_neg : |μ * Q_ctr ((lpToFParam lp, w), μ, u_neg)| < 1 :=
    lt_trans (hsmall _ hfp_0 _ hw_0 _ hμ_0 _ hun_0) (by norm_num)
  have hlink_pos := ctrReturn_singleOval_link he_prop hP_cd hT_cd hPQ hode_all
    lp wr so hfp_0 hw_0 hμ_0 hA hB hC (by rwa [so.he_eq]) (Or.inl rfl) hup_0 hsm_pos
  have hlink_neg := ctrReturn_singleOval_link he_prop hP_cd hT_cd hPQ hode_all
    lp wr so hfp_0 hw_0 hμ_0 hA hB hC (by rwa [so.he_eq]) (Or.inr rfl) hun_0 hsm_neg
  have hQ_pos0 : Q_ctr ((lpToFParam lp, w), μ, u_pos) = 0 := hlink_pos.2.2.2.1 hμ_ne
  have hQ_neg0 : Q_ctr ((lpToFParam lp, w), μ, u_neg) = 0 := hlink_neg.2.2.2.1 hμ_ne
  let δ' := r_u - dist u_pos 0
  have hδ' : 0 < δ' := sub_pos.2 (Metric.mem_ball.1 hup_0)
  have hu_sub : ∀ u ∈ Set.Ioo (u_pos - δ') (u_pos + δ'), u ∈ Metric.ball (0 : ℝ) r_u := by
    intro u hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have hab : |u - u_pos| < δ' := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have htri : |u| ≤ |u - u_pos| + |u_pos| := by simpa [sub_add_cancel] using abs_add_le (u - u_pos) u_pos
    dsimp only [δ'] at hδ' hab
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hup_0
    rw [Real.dist_eq, sub_zero] at hδ' hab
    linarith [htri, hab]
  obtain ⟨δ'', _, hret⟩ := hlink_pos.2.2.2.2 hδ' hu_sub
  have hfl_eq := floquetMultiplier_eq_deriv hret
  have hQ_1d : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => Q_ctr ((lpToFParam lp, w), μ, u))
      (Metric.ball (0 : ℝ) r_u) :=
    hQ_cd.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
      (fun u hu => Set.mk_mem_prod (Set.mk_mem_prod hfp_0 hw_0) (Set.mk_mem_prod hμ_0 hu))
  have hQ_d1 : ∀ u ∈ Set.Icc u_neg u_pos,
      HasDerivAt (fun t => Q_ctr ((lpToFParam lp, w), μ, t))
        (deriv (fun t => Q_ctr ((lpToFParam lp, w), μ, t)) u) u := by
    intro u hu
    have hu_b : u ∈ Metric.ball (0 : ℝ) r_u := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hup_0 hun_0
      exact abs_lt.2 ⟨by linarith [(abs_lt.mp hun_0).1, hu.1], by linarith [(abs_lt.mp hup_0).2, hu.2]⟩
    exact ((hQ_1d.contDiffAt (Metric.isOpen_ball.mem_nhds hu_b)).differentiableAt (by simp)).hasDerivAt
  obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope
    (fun t => Q_ctr ((lpToFParam lp, w), μ, t))
    (deriv (fun t => Q_ctr ((lpToFParam lp, w), μ, t)))
    (by linarith [hu_neg_lt, hu_pos_gt])
    (fun u hu => (hQ_d1 u hu).continuousAt.continuousWithinAt)
    (fun u hu => hQ_d1 u ⟨hu.1.le, hu.2.le⟩)
  have hderiv_ξ : deriv (fun t => Q_ctr ((lpToFParam lp, w), μ, t)) ξ = 0 := by
    rw [hξ_slope, hQ_pos0, hQ_neg0, sub_self, zero_div]
  have hQ_d2 : ∀ u ∈ Set.Icc ξ u_pos,
      HasDerivAt (deriv (fun t => Q_ctr ((lpToFParam lp, w), μ, t)))
        (iteratedDeriv 2 (fun t => Q_ctr ((lpToFParam lp, w), μ, t)) u) u := by
    intro u hu
    have hu_b : u ∈ Metric.ball (0 : ℝ) r_u := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hup_0 hun_0
      exact abs_lt.2 ⟨by linarith [(abs_lt.mp hun_0).1, hξ_mem.1, hu.1],
        by linarith [(abs_lt.mp hup_0).2, hu.2]⟩
    have hcd := hQ_1d.contDiffAt (Metric.isOpen_ball.mem_nhds hu_b)
    have hcd1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (iteratedDeriv 1 (fun t => Q_ctr ((lpToFParam lp, w), μ, t))) u :=
      contDiffAt_iteratedDeriv (n := 1) (k := 1) (hcd.of_le (by simp))
    have hd := (hcd1.differentiableAt (by simp)).hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    rwa [iteratedDeriv_one] at hd
  obtain ⟨η, hη_mem, hη_slope⟩ := exists_hasDerivAt_eq_slope
    (deriv (fun t => Q_ctr ((lpToFParam lp, w), μ, t)))
    (iteratedDeriv 2 (fun t => Q_ctr ((lpToFParam lp, w), μ, t)))
    hξ_mem.2
    (fun u hu => (hQ_d2 u hu).continuousAt.continuousWithinAt)
    (fun u hu => hQ_d2 u ⟨hu.1.le, hu.2.le⟩)
  have hderiv_upos : deriv (fun t => Q_ctr ((lpToFParam lp, w), μ, t)) u_pos =
      (u_pos - ξ) * iteratedDeriv 2 (fun t => Q_ctr ((lpToFParam lp, w), μ, t)) η := by
    have h := hη_slope
    rw [hderiv_ξ, sub_zero, eq_div_iff (sub_pos.2 hξ_mem.2).ne'] at h
    linarith
  have hη_ball1 : η ∈ Metric.ball (0 : ℝ) (min r_u r_u1) := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hup_ball hun_ball ⊢
    exact abs_lt.2 ⟨by linarith [(abs_lt.mp hun_ball).1, hξ_mem.1, hη_mem.1],
      by linarith [(abs_lt.mp hup_ball).2, hη_mem.2]⟩
  have hd2_η : 0 < D₂ * iteratedDeriv 2 (fun t => Q_ctr ((lpToFParam lp, w), μ, t)) η :=
    hd2_pos (lpToFParam lp) hfp.2 w hw.2 μ (Metric.ball_subset_ball (min_le_right _ _) hμ)
      η (Metric.ball_subset_ball (min_le_right _ _) hη_ball1)
  have hev_P : (fun s_u => P_ctr ((lpToFParam lp, w), μ, u_pos + s_u) - u_pos) =ᶠ[nhds (0 : ℝ)]
      (fun s_u => s_u + μ * (u_pos + s_u) * Q_ctr ((lpToFParam lp, w), μ, u_pos + s_u)) := by
    filter_upwards [(Metric.isOpen_ball (x := (0 : ℝ)) (ε := r_u)).preimage
      (continuous_const.add continuous_id) |>.mem_nhds
        (show u_pos + (0 : ℝ) ∈ Metric.ball (0 : ℝ) r_u by simpa only [add_zero] using hup_0)] with s_u hs_u
    have := hPQ (lpToFParam lp) hfp_0 w hw_0 μ hμ_0 (u_pos + s_u) hs_u
    linarith
  have hQ_at' : HasDerivAt (fun t => Q_ctr ((lpToFParam lp, w), μ, t))
      (deriv (fun t => Q_ctr ((lpToFParam lp, w), μ, t)) u_pos) (u_pos + 0) := by
    rw [add_zero]; exact hQ_d1 u_pos ⟨hu_neg_lt.le.trans hu_pos_gt.le, le_rfl⟩
  have hd_shift : HasDerivAt
      (fun s_u => s_u + μ * (u_pos + s_u) * Q_ctr ((lpToFParam lp, w), μ, u_pos + s_u))
      (1 + μ * u_pos * deriv (fun t => Q_ctr ((lpToFParam lp, w), μ, t)) u_pos) 0 := by
    have hd_q := hQ_at'.comp_const_add u_pos 0
    have hd_lin : HasDerivAt (fun s_u : ℝ => μ * (u_pos + s_u)) μ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add u_pos).const_mul μ
    have hd_mul := hd_lin.mul hd_q
    rw [add_zero, hQ_pos0, mul_zero, zero_add] at hd_mul
    exact (hasDerivAt_id (0 : ℝ)).add hd_mul
  have hfl_sub : floquetMultiplier (normalField lp.toNormalParams) Γ - 1 =
      μ * (u_pos * (u_pos - ξ)) * iteratedDeriv 2 (fun t => Q_ctr ((lpToFParam lp, w), μ, t)) η := by
    rw [hfl_eq, hev_P.deriv_eq, hd_shift.deriv, hderiv_upos]; ring
  have hpos_geom : 0 < u_pos * (u_pos - ξ) := mul_pos hu_pos_gt (sub_pos.2 hξ_mem.2)
  have hpos_fac : 0 < 2 * c_fac b₀ c₀ s c 0 := mul_pos two_pos hcfac_pos
  have hdm_pos : 0 < deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) (wellHctr b₀ c₀ s c) *
      iteratedDeriv 2 (fun t => Q_ctr ((lpToFParam lp, w), μ, t)) η := by
    have hprod : D₂ * iteratedDeriv 2 (fun t => Q_ctr ((lpToFParam lp, w), μ, t)) η =
        (2 * c_fac b₀ c₀ s c 0) *
        (deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) (wellHctr b₀ c₀ s c) *
          iteratedDeriv 2 (fun t => Q_ctr ((lpToFParam lp, w), μ, t)) η) := by rw [hD₂_eq]; ring
    rw [hprod] at hd2_η
    exact (mul_pos_iff_of_pos_left hpos_fac).1 hd2_η
  rw [hfl_sub]
  calc 0 < (μ ^ 2 * (u_pos * (u_pos - ξ))) *
        (deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) (wellHctr b₀ c₀ s c) *
          iteratedDeriv 2 (fun t => Q_ctr ((lpToFParam lp, w), μ, t)) η) :=
      mul_pos (mul_pos (sq_pos_of_ne_zero hμ_ne) hpos_geom) hdm_pos
    _ = μ * (u_pos * (u_pos - ξ)) * iteratedDeriv 2 (fun t => Q_ctr ((lpToFParam lp, w), μ, t)) η *
        (μ * deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) (wellHctr b₀ c₀ s c)) := by ring

private lemma singleOval_isPeriodicOrbit {lp : LienardParams} {wr : WellRootData lp}
    {Γ : Set (ℝ × ℝ)} (so : SingleOval lp wr Γ) :
    IsPeriodicOrbit (normalField lp.toNormalParams) Γ := by
  have hT_L_pos : 0 < so.T_L := so.ht_max_Ioo.1.trans so.ht_max_Ioo.2
  refine ⟨so.γ, lp.δ * so.T_L, mul_pos lp.hδ_pos hT_L_pos, so.hγ_ode, so.hγ_per, so.hγ_range,
    ⟨lp.δ * so.t_max, fun h => ?_⟩⟩
  have hw := congrArg (fun p => (lp.toLienard p).1) h
  have h1 : (lp.toLienard (so.γ (lp.δ * so.t_max))).1 = so.n := by
    rw [← so.hw_def so.t_max, so.hwtmax]
  have h0 : (lp.toLienard (so.γ 0)).1 = so.m := by
    simpa [mul_zero, so.hw0] using congrArg Prod.fst (so.hw_def 0).symm
  rw [h1, h0] at hw
  exact (so.hm_lt_e.trans so.he_lt_n).ne' hw

lemma below_boundary_stability_sign {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (w₀ : ℝ × ℝ × ℝ) {h₀ : ℝ} (hh₀ : h₀ ∈ Set.Ico (wellHctr b₀ c₀ s c) 0)
    (hm0 : mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 h₀ = 0)
    (hdm0 : deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀ ≠ 0) :
    let u₀ := Real.sqrt (h₀ - wellHctr b₀ c₀ s c)
    ∃ U_fp : Set FParam, ∃ U_w : Set (ℝ × ℝ × ℝ), ∃ r_μ r_u δ_e : ℝ,
      IsOpen U_fp ∧ baseFParam b₀ c₀ s c ∈ U_fp ∧ IsOpen U_w ∧ w₀ ∈ U_w ∧ 0 < r_μ ∧ 0 < r_u ∧ 0 < δ_e ∧
      ∀ (lp : LienardParams) (wr : WellRootData lp) {Γ : Set (ℝ × ℝ)}
        (so : SingleOval lp wr Γ) (w : ℝ × ℝ × ℝ) (μ : ℝ),
        lpToFParam lp ∈ U_fp → w ∈ U_w → μ ∈ Metric.ball (0 : ℝ) r_μ → μ ≠ 0 →
        lp.A = μ * w.1 → lp.B = μ * w.2.1 → lp.C = μ * w.2.2 →
        wr.p_ν ^ (1 / lp.k) ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e →
        so.v_pos so.e ∈ Metric.ball u₀ r_u →
        (u₀ = 0 → -so.v_neg so.e ∈ Metric.ball 0 r_u) →
        0 < floquetMultiplier (normalField lp.toNormalParams) Γ ∧
        0 < (floquetMultiplier (normalField lp.toNormalParams) Γ - 1) *
          (μ * deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀) := by
  dsimp only
  rcases eq_or_lt_of_le hh₀.1 with h_eq | h_lt
  · subst h_eq
    obtain ⟨U_fp, U_w, r_μ, r_u, δ_e, hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, hδ_e, hmain⟩ :=
      below_boundary_stability_sign_ctr hval hs havail w₀ hm0 hdm0
    refine ⟨U_fp, U_w, r_μ, r_u, δ_e, hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, hδ_e, ?_⟩
    intro lp wr Γ so w μ hfp hw hμ hμ_ne hA hB hC he_ball hup hneg
    have h0 : Real.sqrt (wellHctr b₀ c₀ s c - wellHctr b₀ c₀ s c) = 0 := by simp
    rw [h0] at hup
    exact ⟨floquetMultiplier_pos (singleOval_isPeriodicOrbit so),
      hmain lp wr so w μ hfp hw hμ hμ_ne hA hB hC he_ball hup (hneg h0)⟩
  · obtain ⟨U_fp, U_w, r_μ, r_u, δ_e, hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, hδ_e, hmain⟩ :=
      below_boundary_stability_sign_reg hval hs havail w₀ ⟨h_lt, hh₀.2⟩ hm0 hdm0
    refine ⟨U_fp, U_w, r_μ, r_u, δ_e, hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, hδ_e, ?_⟩
    intro lp wr Γ so w μ hfp hw hμ hμ_ne hA hB hC he_ball hup _
    exact ⟨floquetMultiplier_pos (singleOval_isPeriodicOrbit so),
      hmain lp wr so w μ hfp hw hμ hμ_ne hA hB hC he_ball hup⟩

lemma below_boundary_stability_sign_of_BC_nonpos {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (w₀ : ℝ × ℝ × ℝ) (hwBC : w₀.2.1 * w₀.2.2 ≤ 0) (hwne : w₀.2.1 ≠ 0 ∨ w₀.2.2 ≠ 0)
    {h₀ : ℝ} (hh₀ : h₀ ∈ Set.Ico (wellHctr b₀ c₀ s c) 0)
    (hm0 : mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2 h₀ = 0) :
    let u₀ := Real.sqrt (h₀ - wellHctr b₀ c₀ s c)
    ∃ U_fp : Set FParam, ∃ U_w : Set (ℝ × ℝ × ℝ), ∃ r_μ r_u δ_e : ℝ,
      IsOpen U_fp ∧ baseFParam b₀ c₀ s c ∈ U_fp ∧ IsOpen U_w ∧ w₀ ∈ U_w ∧ 0 < r_μ ∧ 0 < r_u ∧ 0 < δ_e ∧
      ∀ (lp : LienardParams) (wr : WellRootData lp) {Γ : Set (ℝ × ℝ)}
        (so : SingleOval lp wr Γ) (w : ℝ × ℝ × ℝ) (μ : ℝ),
        lpToFParam lp ∈ U_fp → w ∈ U_w → μ ∈ Metric.ball (0 : ℝ) r_μ → 0 < μ →
        lp.A = μ * w.1 → lp.B = μ * w.2.1 → lp.C = μ * w.2.2 →
        wr.p_ν ^ (1 / lp.k) ∈ Metric.ball (Real.sqrt (wellPlim b₀ c₀ s c)) δ_e →
        so.v_pos so.e ∈ Metric.ball u₀ r_u →
        (u₀ = 0 → -so.v_neg so.e ∈ Metric.ball 0 r_u) →
        ((0 ≤ w₀.2.1 ∧ w₀.2.2 ≤ 0) → IsAttracting (normalField lp.toNormalParams) Γ) ∧
        ((w₀.2.1 ≤ 0 ∧ 0 ≤ w₀.2.2) → IsRepelling (normalField lp.toNormalParams) Γ) := by
  dsimp only
  have hmono := (m_lin_strict_mono_of_BC_nonpos hval hs havail (wA := w₀.1) hwBC hwne).1 h₀ hh₀
  have hdm0 : deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀ ≠ 0 := by
    rcases mul_nonpos_iff.1 hwBC with ⟨hB, hC⟩ | ⟨hB, hC⟩
    · exact (hmono.2 ⟨hB, hC⟩).ne
    · exact (hmono.1 ⟨hB, hC⟩).ne'
  obtain ⟨U_fp, U_w, r_μ, r_u, δ_e, hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, hδ_e, hsign⟩ :=
    below_boundary_stability_sign hval hs havail w₀ hh₀ hm0 hdm0
  refine ⟨U_fp, U_w, r_μ, r_u, δ_e, hU_fp, hfp₀, hU_w, hw₀, hr_μ, hr_u, hδ_e, ?_⟩
  intro lp wr Γ so w μ hfp hw hμ hμ_pos hA hB hC he_ball hup hneg
  obtain ⟨hfl_pos, hprod⟩ :=
    hsign lp wr so w μ hfp hw hμ hμ_pos.ne' hA hB hC he_ball hup hneg
  refine ⟨?_, ?_⟩
  · rintro ⟨hB, hC⟩
    have hd_neg : deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀ < 0 := hmono.2 ⟨hB, hC⟩
    have hμd_neg : μ * deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀ < 0 :=
      mul_neg_of_pos_of_neg hμ_pos hd_neg
    have hfl_lt : floquetMultiplier (normalField lp.toNormalParams) Γ < 1 := by
      have : floquetMultiplier (normalField lp.toNormalParams) Γ - 1 < 0 :=
        neg_of_mul_pos_left hprod hμd_neg.le
      linarith
    exact ⟨hfl_pos, hfl_lt⟩
  · rintro ⟨hB, hC⟩
    have hd_pos : 0 < deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀ := hmono.1 ⟨hB, hC⟩
    have hμd_pos : 0 < μ * deriv (mRatio b₀ c₀ s c w₀.1 w₀.2.1 w₀.2.2) h₀ :=
      mul_pos hμ_pos hd_pos
    have hfl_gt : 1 < floquetMultiplier (normalField lp.toNormalParams) Γ := by
      have : 0 < floquetMultiplier (normalField lp.toNormalParams) Γ - 1 :=
        pos_of_mul_pos_left hprod hμd_pos.le
      linarith
    exact hfl_gt

end MultiplicityBridge

/-! ## Section 4: Area Balance and `lem:one` -/

section AreaBalance

/-- Moment integral `J_{i,ν} = ∫_m^n z^{ki} (v_+(z) + v_-(z)) dz` along a `SingleOval`. -/
noncomputable def J_area (lp : LienardParams) (wr : WellRootData lp) {Γ : Set (ℝ × ℝ)}
    (so : SingleOval lp wr Γ) (i : ℤ) : ℝ :=
  ∫ z in so.m..so.n, z ^ (lp.k * (i : ℝ)) * (so.v_pos z + so.v_neg z)

/-- Area ratio `ξ_ν = J_{1,ν} / J_{0,ν}`. -/
noncomputable def ξ_area (lp : LienardParams) (wr : WellRootData lp) {Γ : Set (ℝ × ℝ)}
    (so : SingleOval lp wr Γ) : ℝ :=
  J_area lp wr so 1 / J_area lp wr so 0

/-- Reciprocal area ratio `η_ν = J_{-1,ν} / J_{0,ν}`. -/
noncomputable def η_area (lp : LienardParams) (wr : WellRootData lp) {Γ : Set (ℝ × ℝ)}
    (so : SingleOval lp wr Γ) : ℝ :=
  J_area lp wr so (-1) / J_area lp wr so 0

lemma J_area_pos (lp : LienardParams) (wr : WellRootData lp) {Γ : Set (ℝ × ℝ)}
    (so : SingleOval lp wr Γ) (i : ℤ) : 0 < J_area lp wr so i := by
  have hmn : so.m < so.n := so.hm_lt_e.trans so.he_lt_n
  have hcont_pow : ContinuousOn (fun z : ℝ => z ^ (lp.k * (i : ℝ))) (Set.Icc so.m so.n) :=
    continuousOn_id.rpow_const fun z hz => Or.inl (so.hm_pos.trans_le hz.1).ne'
  have hcont : ContinuousOn (fun z => z ^ (lp.k * (i : ℝ)) * (so.v_pos z + so.v_neg z))
      (Set.Icc so.m so.n) :=
    hcont_pow.mul (so.hv_pos_cont.add so.hv_neg_cont)
  refine intervalIntegral.integral_pos hmn hcont ?_ ?_
  · intro z hz
    have hpow : 0 < z ^ (lp.k * (i : ℝ)) := Real.rpow_pos_of_pos (so.hm_pos.trans hz.1) _
    rcases eq_or_lt_of_le hz.2 with rfl | hzn
    · rw [so.hv_zero.2.1, so.hv_zero.2.2.2, add_zero, mul_zero]
    · have hv := so.hv_Ioo_pos z ⟨hz.1, hzn⟩
      exact mul_nonneg hpow.le (by linarith [hv.1, hv.2])
  · refine ⟨so.e, ⟨so.hm_lt_e.le, so.he_lt_n.le⟩, ?_⟩
    have hpow : 0 < so.e ^ (lp.k * (i : ℝ)) := Real.rpow_pos_of_pos (so.hm_pos.trans so.hm_lt_e) _
    have hv := so.hv_Ioo_pos so.e ⟨so.hm_lt_e, so.he_lt_n⟩
    exact mul_pos hpow (add_pos hv.1 hv.2)

lemma area_balance (lp : LienardParams) (wr : WellRootData lp) {Γ : Set (ℝ × ℝ)}
    (so : SingleOval lp wr Γ) :
    lp.A * J_area lp wr so 0 + lp.B * J_area lp wr so 1 + lp.C * J_area lp wr so (-1) = 0 ∧
    lp.A + lp.B * ξ_area lp wr so + lp.C * η_area lp wr so = 0 := by
  have hmn : so.m ≤ so.n := (so.hm_lt_e.trans so.he_lt_n).le
  have hint_pos : ∀ i : ℤ, IntervalIntegrable
      (fun z => z ^ (lp.k * (i : ℝ)) * (so.v_pos z + so.v_neg z)) MeasureTheory.volume so.m so.n := fun i => by
    have hcp : ContinuousOn (fun z : ℝ => z ^ (lp.k * (i : ℝ))) (Set.Icc so.m so.n) :=
      continuousOn_id.rpow_const fun z hz => Or.inl (so.hm_pos.trans_le hz.1).ne'
    exact (hcp.mul (so.hv_pos_cont.add so.hv_neg_cont)).intervalIntegrable_of_Icc hmn
  have hbal := so.energy_balance
  have hrew : ∀ z ∈ Set.uIoc so.m so.n,
      lp.G z * (so.v_pos z + so.v_neg z) =
        lp.A * (z ^ (lp.k * ((0 : ℤ) : ℝ)) * (so.v_pos z + so.v_neg z)) +
        lp.B * (z ^ (lp.k * ((1 : ℤ) : ℝ)) * (so.v_pos z + so.v_neg z)) +
        lp.C * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) * (so.v_pos z + so.v_neg z)) := by
    intro z hz
    rw [Set.uIoc_of_le hmn] at hz
    have hz_pos : 0 < z := so.hm_pos.trans hz.1
    have hzk0 : z ^ (lp.k * ((0 : ℤ) : ℝ)) = 1 := by simp
    have hzk1 : z ^ (lp.k * ((1 : ℤ) : ℝ)) = z ^ lp.k := by simp
    have hzk_neg1 : z ^ (lp.k * ((-1 : ℤ) : ℝ)) = 1 / z ^ lp.k := by
      simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, Real.rpow_neg hz_pos.le, one_div]
    rw [hzk0, hzk1, hzk_neg1]
    dsimp [LienardParams.G]
    ring
  have heq : lp.A * J_area lp wr so 0 + lp.B * J_area lp wr so 1 + lp.C * J_area lp wr so (-1) = 0 := by
    rw [← hbal]
    have hc := intervalIntegral.integral_congr_ae (μ := volume) (a := so.m) (b := so.n)
      (MeasureTheory.ae_of_all _ hrew)
    rw [hc, intervalIntegral.integral_add
        (((hint_pos 0).const_mul lp.A).add ((hint_pos 1).const_mul lp.B))
        ((hint_pos (-1)).const_mul lp.C),
      intervalIntegral.integral_add ((hint_pos 0).const_mul lp.A) ((hint_pos 1).const_mul lp.B),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  refine ⟨heq, ?_⟩
  have hJ0_pos : 0 < J_area lp wr so 0 := J_area_pos lp wr so 0
  dsimp [ξ_area, η_area]
  field_simp [hJ0_pos.ne']
  linarith

private lemma singleOval_mem_img {lp : LienardParams} {wr : WellRootData lp} {Γ : Set (ℝ × ℝ)}
    (so : SingleOval lp wr Γ) :
    ∀ z ∈ Set.Icc so.m so.n,
      (z, so.v_pos z) ∈ lp.toLienard '' Γ ∧ (z, -so.v_neg z) ∈ lp.toLienard '' Γ := by
  intro z hz
  have ht_pos : 0 < so.t_max := so.ht_max_Ioo.1
  have ht_lt : so.t_max < so.T_L := so.ht_max_Ioo.2
  have hw_top_img : (fun τ => (so.w τ).1) '' Set.Icc 0 so.t_max = Set.Icc so.m so.n := by
    have hsub : (fun τ => (so.w τ).1) '' Set.Icc 0 so.t_max ⊆ Set.Icc so.m so.n := by
      rintro _ ⟨τ, hτ, rfl⟩
      exact ⟨by simpa [so.hw0] using so.hz_mono.monotoneOn (Set.left_mem_Icc.2 ht_pos.le) hτ hτ.1,
        by simpa [so.hwtmax] using so.hz_mono.monotoneOn hτ (Set.right_mem_Icc.2 ht_pos.le) hτ.2⟩
    refine Set.Subset.antisymm hsub fun y hy => ?_
    have hcont : ContinuousOn (fun τ => (so.w τ).1) (Set.Icc 0 so.t_max) :=
      continuousOn_fst.comp (fun τ _ => (so.hw_ode τ).continuousAt.continuousWithinAt) (fun _ _ => Set.mem_univ _)
    have hiv := intermediate_value_Icc ht_pos.le hcont
    rw [so.hw0, so.hwtmax] at hiv
    exact hiv hy
  have hw_bot_img : (fun τ => (so.w τ).1) '' Set.Icc so.t_max so.T_L = Set.Icc so.m so.n := by
    have hsub : (fun τ => (so.w τ).1) '' Set.Icc so.t_max so.T_L ⊆ Set.Icc so.m so.n := by
      rintro _ ⟨τ, hτ, rfl⟩
      have hwTL : (so.w so.T_L).1 = so.m := by
        have hp0 := congrArg Prod.fst (so.hw_per 0)
        rw [zero_add, so.hw0] at hp0
        exact hp0
      exact ⟨by simpa [hwTL] using so.hz_anti.antitoneOn hτ (Set.right_mem_Icc.2 ht_lt.le) hτ.2,
        by simpa [so.hwtmax] using so.hz_anti.antitoneOn (Set.left_mem_Icc.2 ht_lt.le) hτ hτ.1⟩
    refine Set.Subset.antisymm hsub fun y hy => ?_
    have hcont : ContinuousOn (fun τ => (so.w τ).1) (Set.Icc so.t_max so.T_L) :=
      continuousOn_fst.comp (fun τ _ => (so.hw_ode τ).continuousAt.continuousWithinAt) (fun _ _ => Set.mem_univ _)
    have hiv := intermediate_value_Icc' ht_lt.le hcont
    have hwTL : (so.w so.T_L).1 = so.m := by
      have hp0 := congrArg Prod.fst (so.hw_per 0)
      rw [zero_add, so.hw0] at hp0
      exact hp0
    rw [hwTL, so.hwtmax] at hiv
    exact hiv hy
  obtain ⟨τ₁, hτ₁, hz₁⟩ := hw_top_img ▸ hz
  obtain ⟨τ₂, hτ₂, hz₂⟩ := hw_bot_img ▸ hz
  refine ⟨⟨so.γ (lp.δ * τ₁), ?_, ?_⟩, ⟨so.γ (lp.δ * τ₂), ?_, ?_⟩⟩
  · exact (Set.ext_iff.1 so.hγ_range _).2 ⟨lp.δ * τ₁, rfl⟩
  · change (so.w τ₁).1 = z at hz₁
    have hgr := so.hw_graph_top τ₁ hτ₁; rw [hz₁] at hgr; exact (so.hw_def τ₁).symm.trans hgr
  · exact (Set.ext_iff.1 so.hγ_range _).2 ⟨lp.δ * τ₂, rfl⟩
  · change (so.w τ₂).1 = z at hz₂
    have hgr := so.hw_graph_bot τ₂ hτ₂; rw [hz₂] at hgr; exact (so.hw_def τ₂).symm.trans hgr

private lemma singleOval_img_mem {lp : LienardParams} {wr : WellRootData lp} {Γ : Set (ℝ × ℝ)}
    (so : SingleOval lp wr Γ) :
    ∀ q ∈ lp.toLienard '' Γ, q.1 ∈ Set.Icc so.m so.n ∧
      (0 < q.2 → q.2 = so.v_pos q.1) ∧ (q.2 < 0 → q.2 = -so.v_neg q.1) := by
  rintro q ⟨pt, hpt, rfl⟩
  rw [so.hγ_range] at hpt
  obtain ⟨t, rfl⟩ := hpt
  have ht_pos : 0 < so.t_max := so.ht_max_Ioo.1
  have ht_lt : so.t_max < so.T_L := so.ht_max_Ioo.2
  have hTL : 0 < so.T_L := ht_pos.trans ht_lt
  obtain ⟨k, τ, hk_mem, hteq⟩ : ∃ k : ℤ, ∃ τ ∈ Set.Ico 0 so.T_L, t / lp.δ = τ + k * so.T_L := by
    refine ⟨⌊(t / lp.δ) / so.T_L⌋, Int.fract ((t / lp.δ) / so.T_L) * so.T_L,
      ⟨mul_nonneg (Int.fract_nonneg _) hTL.le, (mul_lt_iff_lt_one_left hTL).2 (Int.fract_lt_one _)⟩, ?_⟩
    rw [Int.fract]; field_simp [hTL.ne']; ring
  have hw_eq : lp.toLienard (so.γ t) = so.w τ := by
    have hwper : ∀ m : ℤ, so.w (τ + m * so.T_L) = so.w τ := fun m => by
      induction m using Int.induction_on with
      | zero => simp
      | succ a ha =>
        rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, so.hw_per, ha]
      | pred a ha =>
        have h1 := so.hw_per (τ + ((-a : ℤ) - 1) * so.T_L)
        rw [show τ + ((-a : ℤ) - 1) * so.T_L + so.T_L = τ + (-a : ℤ) * so.T_L by ring, ha] at h1
        simpa [Int.cast_sub, Int.cast_natCast, Int.cast_one] using h1.symm
    have hst : lp.toLienard (so.γ t) = so.w (t / lp.δ) := by
      rw [so.hw_def (t / lp.δ)]; congr 2; field_simp [lp.hδ_pos.ne']
    rw [hst, hteq]; exact hwper k
  rw [hw_eq]
  rcases le_or_gt τ so.t_max with htop | hbot
  · have hτ : τ ∈ Set.Icc 0 so.t_max := ⟨hk_mem.1, htop⟩
    have hz_mem : (so.w τ).1 ∈ Set.Icc so.m so.n :=
      ⟨by simpa [so.hw0] using so.hz_mono.monotoneOn (Set.left_mem_Icc.2 ht_pos.le) hτ hτ.1,
       by simpa [so.hwtmax] using so.hz_mono.monotoneOn hτ (Set.right_mem_Icc.2 ht_pos.le) hτ.2⟩
    have hv_eq : (so.w τ).2 = so.v_pos (so.w τ).1 := congrArg Prod.snd (so.hw_graph_top τ hτ)
    refine ⟨hz_mem, fun _ => hv_eq, fun hneg => ?_⟩
    have hnn : 0 ≤ so.v_pos (so.w τ).1 := by
      rcases eq_or_lt_of_le hz_mem.1 with hm | hm
      · rw [← hm, so.hv_zero.1]
      · rcases eq_or_lt_of_le hz_mem.2 with hn | hn
        · rw [hn, so.hv_zero.2.1]
        · exact (so.hv_Ioo_pos _ ⟨hm, hn⟩).1.le
    linarith
  · have hτ : τ ∈ Set.Icc so.t_max so.T_L := ⟨hbot.le, hk_mem.2.le⟩
    have hwTL : (so.w so.T_L).1 = so.m := by
      have hp0 := congrArg Prod.fst (so.hw_per 0)
      rw [zero_add, so.hw0] at hp0
      exact hp0
    have hz_mem : (so.w τ).1 ∈ Set.Icc so.m so.n :=
      ⟨by simpa [hwTL] using so.hz_anti.antitoneOn hτ (Set.right_mem_Icc.2 ht_lt.le) hτ.2,
       by simpa [so.hwtmax] using so.hz_anti.antitoneOn (Set.left_mem_Icc.2 ht_lt.le) hτ hτ.1⟩
    have hv_eq : (so.w τ).2 = -so.v_neg (so.w τ).1 := congrArg Prod.snd (so.hw_graph_bot τ hτ)
    refine ⟨hz_mem, fun hpos => ?_, fun _ => hv_eq⟩
    have hnn : 0 ≤ so.v_neg (so.w τ).1 := by
      rcases eq_or_lt_of_le hz_mem.1 with hm | hm
      · rw [← hm, so.hv_zero.2.2.1]
      · rcases eq_or_lt_of_le hz_mem.2 with hn | hn
        · rw [hn, so.hv_zero.2.2.2]
        · exact (so.hv_Ioo_pos _ ⟨hm, hn⟩).2.le
    linarith

/-- Any two `SingleOval` witnesses for the same periodic orbit `Γ` share `(m, n)` and branch functions `v_pos, v_neg`. -/
lemma singleOval_branches_eq {lp : LienardParams} {wr₁ wr₂ : WellRootData lp} {Γ : Set (ℝ × ℝ)}
    (so₁ : SingleOval lp wr₁ Γ) (so₂ : SingleOval lp wr₂ Γ) :
    so₁.m = so₂.m ∧ so₁.n = so₂.n ∧
    ∀ z ∈ Set.Icc so₁.m so₁.n, so₁.v_pos z = so₂.v_pos z ∧ so₁.v_neg z = so₂.v_neg z := by
  have hmn1 : so₁.m ≤ so₁.n := (so₁.hm_lt_e.trans so₁.he_lt_n).le
  have hmn2 : so₂.m ≤ so₂.n := (so₂.hm_lt_e.trans so₂.he_lt_n).le
  have hm_eq : so₁.m = so₂.m := by
    have h21 : so₂.m ≤ so₁.m :=
      ((singleOval_img_mem so₂ _ (singleOval_mem_img so₁ so₁.m ⟨le_rfl, hmn1⟩).1).1).1
    have h12 : so₁.m ≤ so₂.m :=
      ((singleOval_img_mem so₁ _ (singleOval_mem_img so₂ so₂.m ⟨le_rfl, hmn2⟩).1).1).1
    exact le_antisymm h12 h21
  have hn_eq : so₁.n = so₂.n := by
    have h12 : so₁.n ≤ so₂.n :=
      ((singleOval_img_mem so₂ _ (singleOval_mem_img so₁ so₁.n ⟨hmn1, le_rfl⟩).1).1).2
    have h21 : so₂.n ≤ so₁.n :=
      ((singleOval_img_mem so₁ _ (singleOval_mem_img so₂ so₂.n ⟨hmn2, le_rfl⟩).1).1).2
    exact le_antisymm h12 h21
  refine ⟨hm_eq, hn_eq, fun z hz => ?_⟩
  rcases eq_or_lt_of_le hz.1 with hm | hmz
  · rw [← hm, so₁.hv_zero.1, so₁.hv_zero.2.2.1, hm_eq, so₂.hv_zero.1, so₂.hv_zero.2.2.1]
    exact ⟨rfl, rfl⟩
  · rcases eq_or_lt_of_le hz.2 with hn | hzn
    · rw [hn, so₁.hv_zero.2.1, so₁.hv_zero.2.2.2, hn_eq, so₂.hv_zero.2.1, so₂.hv_zero.2.2.2]
      exact ⟨rfl, rfl⟩
    · have hv1 := so₁.hv_Ioo_pos z ⟨hmz, hzn⟩
      have himg := singleOval_mem_img so₁ z hz
      have hp := (singleOval_img_mem so₂ _ himg.1).2.1 hv1.1
      have hn := (singleOval_img_mem so₂ _ himg.2).2.2 (neg_lt_zero.2 hv1.2)
      exact ⟨hp, by linarith⟩

lemma singleOval_J_area_eq {lp : LienardParams} {wr₁ wr₂ : WellRootData lp} {Γ : Set (ℝ × ℝ)}
    (so₁ : SingleOval lp wr₁ Γ) (so₂ : SingleOval lp wr₂ Γ) (i : ℤ) :
    J_area lp wr₁ so₁ i = J_area lp wr₂ so₂ i := by
  obtain ⟨hm_eq, hn_eq, hv_eq⟩ := singleOval_branches_eq so₁ so₂
  dsimp [J_area]
  rw [hm_eq, hn_eq]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [Set.uIcc_of_le (hm_eq ▸ hn_eq ▸ (so₁.hm_lt_e.trans so₁.he_lt_n).le)] at hz
  have := hv_eq z ⟨hm_eq.symm ▸ hz.1, hn_eq.symm ▸ hz.2⟩
  rw [this.1, this.2]

private lemma wellParams_eq_clim {b₀ c₀ s : ℝ} (hs : s = 1 ∨ s = -1)
    (hnot_pos : ¬ (s = -1 ∧ 0 < c₀)) :
    let c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
    ¬ isUnavailableSide b₀ c₀ s c_lim ∧
    ∀ {c : ℝ}, ¬ isUnavailableSide b₀ c₀ s c →
      wellV0 b₀ c₀ s c = wellV0 b₀ c₀ s c_lim ∧
      wellZlim b₀ c₀ s c = wellZlim b₀ c₀ s c_lim ∧
      wellPlim b₀ c₀ s c = wellPlim b₀ c₀ s c_lim ∧
      wellHctr b₀ c₀ s c = wellHctr b₀ c₀ s c_lim ∧
      wellXi b₀ c₀ s c = wellXi b₀ c₀ s c_lim ∧
      wellEta b₀ c₀ s c = wellEta b₀ c₀ s c_lim ∧
      wellJ_bnd b₀ c₀ s c = wellJ_bnd b₀ c₀ s c_lim ∧
      wellXiBnd b₀ c₀ s c = wellXiBnd b₀ c₀ s c_lim ∧
      mRatio b₀ c₀ s c = mRatio b₀ c₀ s c_lim := by
  dsimp only
  set c_lim : ℝ := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  have hnav : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨hs1, hc_gt | ⟨hc0, hclim_ge⟩⟩
    · exact hnot_pos ⟨hs1, hc_gt⟩
    · have hif : c_lim = -1 := if_pos ⟨hs1, hc0⟩
      linarith
  refine ⟨hnav, fun {c} hc => ?_⟩
  have hc_iff : (s = -1 ∧ c₀ = 0 ∧ c < 0) ↔ (s = -1 ∧ c₀ = 0 ∧ c_lim < 0) := by
    constructor
    · rintro ⟨hs1, hc0, _⟩
      exact ⟨hs1, hc0, by simp [c_lim, hs1, hc0]⟩
    · rintro ⟨hs1, hc0, _⟩
      refine ⟨hs1, hc0, lt_of_not_ge fun hge => hc ⟨hs1, Or.inr ⟨hc0, hge⟩⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext q; simp only [wellV0, hc_iff]
  · simp only [wellZlim, hc_iff]
  · simp only [wellPlim, hc_iff]
  · simp only [wellHctr, wellV0, wellPlim, hc_iff]
  · ext h; simp only [wellXi, wellPlim, wellLam, wellHctr, wellV0, wellCp, hc_iff]
  · ext h; simp only [wellEta, wellPlim, wellLam, wellHctr, wellV0, wellCp, hc_iff]
  · ext i; simp only [wellJ_bnd, wellZlim, wellV0, hc_iff]
  · simp only [wellXiBnd, wellJ_bnd, wellZlim, wellV0, hc_iff]
  · ext wA wB wC h; simp only [mRatio, wellXi, wellEta, wellPlim, wellLam, wellHctr, wellV0, wellCp, hc_iff]

private lemma base_one_add_half_pos {b₀ c₀ : ℝ} (hval : ValidBaseParams b₀ c₀) :
    0 < 1 + b₀ * (baseCenterX b₀ c₀ / 2) + c₀ * (baseCenterX b₀ c₀ / 2) ^ 2 := by
  set xc := baseCenterX b₀ c₀
  have hxc_eq := baseCenterX_eq hval
  have hxc_pos := baseCenterX_pos hval
  have hlin : 1 + b₀ * (xc / 2) + c₀ * (xc / 2) ^ 2 = 1 / 2 - c₀ * xc ^ 2 / 4 := by
    linarith [hxc_eq]
  rw [hlin]
  rcases hval with hcneg | ⟨hc0, _⟩ | ⟨hcpos, _, hdisc⟩
  · have : 0 ≤ -c₀ * xc ^ 2 := mul_nonneg (neg_pos.2 hcneg).le (sq_nonneg xc)
    linarith
  · rw [hc0]; norm_num
  · have hderiv : b₀ + 2 * c₀ * xc = -Real.sqrt (b₀ ^ 2 - 4 * c₀) := by
      dsimp [xc, baseCenterX]; rw [if_neg hcpos.ne']; field_simp [hcpos.ne']; ring
    have hid : 1 - c₀ * xc ^ 2 = -xc * (b₀ + 2 * c₀ * xc) := by linarith [hxc_eq]
    rw [hderiv] at hid
    have hD : 0 < b₀ ^ 2 - 4 * c₀ := by linarith [hcpos, hdisc]
    have hsqrt_pos : 0 < Real.sqrt (b₀ ^ 2 - 4 * c₀) := Real.sqrt_pos.2 hD
    have hc_prod : c₀ * xc ^ 2 < 1 := by nlinarith [mul_pos hxc_pos hsqrt_pos]
    linarith

private lemma well_not_dist_valid {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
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

private lemma wellV0_cont (b₀ c₀ s c : ℝ) : Continuous (wellV0 b₀ c₀ s c) := by
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · have h : wellV0 b₀ c₀ s c = fun q => -q ^ 2 + q ^ 3 / 3 := funext fun q => if_pos hdist
    rw [h]; fun_prop
  · have h : wellV0 b₀ c₀ s c = fun q => -q * baseF (s * b₀) c₀ q := funext fun q => if_neg hdist
    rw [h]; exact continuous_id.neg.mul (continuous_baseF (s * b₀) c₀)

private lemma wellV0_neg_Ioo {b₀ c₀ s c q : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hq : q ∈ Set.Ioo 0 (wellZlim b₀ c₀ s c)) :
    wellV0 b₀ c₀ s c q < 0 := by
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · have hV : wellV0 b₀ c₀ s c q = -q ^ 2 + q ^ 3 / 3 := if_pos hdist
    have hZ : wellZlim b₀ c₀ s c = 3 := if_pos hdist
    rw [hZ] at hq; rw [hV]
    nlinarith [hq.1, hq.2, sq_pos_of_pos hq.1]
  · have hval_B := well_not_dist_valid hval hs havail hdist
    have hV : wellV0 b₀ c₀ s c q = -q * baseF (s * b₀) c₀ q := if_neg hdist
    have hZ : wellZlim b₀ c₀ s c = baseFirstRoot (s * b₀) c₀ := if_neg hdist
    rw [hZ] at hq
    have hF := baseF_pos_of_mem_Ico hval_B ⟨hq.1.le, hq.2⟩
    rw [hV]; nlinarith [hq.1, hF]

private lemma wellV0_pos_of_Ioc_wellZlim {b₀ c₀ s c q_stop q : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c)
    (hq_stop : 0 < wellV0 b₀ c₀ s c q_stop) (hq : q ∈ Set.Ioc (wellZlim b₀ c₀ s c) q_stop) :
    0 < wellV0 b₀ c₀ s c q := by
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · have hV : wellV0 b₀ c₀ s c q = -q ^ 2 + q ^ 3 / 3 := if_pos hdist
    have hZ : wellZlim b₀ c₀ s c = 3 := if_pos hdist
    rw [hZ] at hq
    rw [hV]
    have hq3 : 0 < q / 3 - 1 := by linarith [hq.1]
    nlinarith [sq_pos_of_pos (by linarith [hq.1] : 0 < q)]
  · have hval_B := well_not_dist_valid hval hs havail hdist
    have hZ_pos : 0 < wellZlim b₀ c₀ s c :=
      (well_limit_props hval hs havail).1.trans (well_limit_props hval hs havail).2.1
    have hZ_eq : wellZlim b₀ c₀ s c = baseFirstRoot (s * b₀) c₀ := if_neg hdist
    have hq_pos : 0 < q := hZ_pos.trans hq.1
    have hq_stop_gt : wellZlim b₀ c₀ s c < q_stop := hq.1.trans_le hq.2
    have hq_stop_pos : 0 < q_stop := hZ_pos.trans hq_stop_gt
    have hF_stop : baseF (s * b₀) c₀ q_stop < 0 := by
      have hV_stop : wellV0 b₀ c₀ s c q_stop = -q_stop * baseF (s * b₀) c₀ q_stop := if_neg hdist
      rw [hV_stop] at hq_stop
      nlinarith
    have hF_Z : baseF (s * b₀) c₀ (wellZlim b₀ c₀ s c) = 0 := by
      rw [hZ_eq]; exact baseF_baseFirstRoot hval_B
    have hF_fac : ∀ t : ℝ, baseF (s * b₀) c₀ t =
        (t - wellZlim b₀ c₀ s c) * (c₀ / 3 * t - 1 / wellZlim b₀ c₀ s c) := by
      intro t
      have hζ_ne : wellZlim b₀ c₀ s c ≠ 0 := hZ_pos.ne'
      have hb_eq : s * b₀ / 2 = -1 / wellZlim b₀ c₀ s c - c₀ / 3 * wellZlim b₀ c₀ s c := by
        dsimp [baseF] at hF_Z
        field_simp [hζ_ne] at hF_Z ⊢
        linarith
      dsimp [baseF]
      calc 1 + s * b₀ * t / 2 + c₀ * t ^ 2 / 3
          = 1 + (s * b₀ / 2) * t + c₀ / 3 * t ^ 2 := by ring
        _ = 1 + (-1 / wellZlim b₀ c₀ s c - c₀ / 3 * wellZlim b₀ c₀ s c) * t + c₀ / 3 * t ^ 2 := by rw [hb_eq]
        _ = (t - wellZlim b₀ c₀ s c) * (c₀ / 3 * t - 1 / wellZlim b₀ c₀ s c) := by
            field_simp [hζ_ne]; ring
    rw [hF_fac] at hF_stop
    have hlin_stop : c₀ / 3 * q_stop - 1 / wellZlim b₀ c₀ s c < 0 :=
      neg_of_mul_neg_right hF_stop (sub_pos.2 hq_stop_gt).le
    have hlin_q : c₀ / 3 * q - 1 / wellZlim b₀ c₀ s c < 0 := by
      rcases le_or_gt c₀ 0 with hc0 | hc0
      · have h1 : c₀ / 3 * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hq_pos.le
        have h2 : 0 < 1 / wellZlim b₀ c₀ s c := div_pos one_pos hZ_pos
        linarith
      · have : c₀ / 3 * q ≤ c₀ / 3 * q_stop := mul_le_mul_of_nonneg_left hq.2 (by linarith)
        linarith
    have hV_q : wellV0 b₀ c₀ s c q = -q * baseF (s * b₀) c₀ q := if_neg hdist
    rw [hV_q, hF_fac]
    have hF_q : (q - wellZlim b₀ c₀ s c) * (c₀ / 3 * q - 1 / wellZlim b₀ c₀ s c) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.2 hq.1) hlin_q
    nlinarith

private lemma wellV0_pos_near_wellZlim {b₀ c₀ s c : ℝ}
    (hval : ValidBaseParams b₀ c₀) (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c) :
    ∃ q_hi > wellZlim b₀ c₀ s c, 0 < wellV0 b₀ c₀ s c q_hi := by
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · refine ⟨4, ?_, ?_⟩
    · rw [wellZlim, if_pos hdist]; norm_num
    · rw [wellV0, if_pos hdist]; norm_num
  · have hval_B := well_not_dist_valid hval hs havail hdist
    obtain ⟨δ, hδ_pos, hδ⟩ := baseF_neg_near_baseFirstRoot hval_B
    refine ⟨wellZlim b₀ c₀ s c + δ / 2, by linarith, ?_⟩
    have hZ_pos : 0 < wellZlim b₀ c₀ s c :=
      (well_limit_props hval hs havail).1.trans (well_limit_props hval hs havail).2.1
    have hZ_eq : wellZlim b₀ c₀ s c = baseFirstRoot (s * b₀) c₀ := if_neg hdist
    have hV_eq : wellV0 b₀ c₀ s c (wellZlim b₀ c₀ s c + δ / 2) =
        -(wellZlim b₀ c₀ s c + δ / 2) * baseF (s * b₀) c₀ (wellZlim b₀ c₀ s c + δ / 2) :=
      if_neg hdist
    have hF_neg : baseF (s * b₀) c₀ (wellZlim b₀ c₀ s c + δ / 2) < 0 :=
      hδ (wellZlim b₀ c₀ s c + δ / 2) ⟨by linarith [hZ_eq], by linarith [hZ_eq]⟩
    rw [hV_eq]
    nlinarith [hZ_pos, hδ_pos, hF_neg]

private lemma normalParams_tendsto_components {p : ℕ → NormalParams} {p₀ : NormalParams}
    (hp : Tendsto p atTop (𝓝 p₀)) :
    Tendsto (fun n => (p n).k) atTop (𝓝 p₀.k) ∧
    Tendsto (fun n => (p n).ρ) atTop (𝓝 p₀.ρ) ∧
    Tendsto (fun n => (p n).b) atTop (𝓝 p₀.b) ∧
    Tendsto (fun n => (p n).c) atTop (𝓝 p₀.c) ∧
    Tendsto (fun n => (p n).d) atTop (𝓝 p₀.d) ∧
    Tendsto (fun n => (p n).α) atTop (𝓝 p₀.α) ∧
    Tendsto (fun n => (p n).β) atTop (𝓝 p₀.β) := by
  have hcoord : ∀ i : Fin 7, Tendsto (fun n => NormalParams.toFinCLE (p n) i) atTop
      (𝓝 (NormalParams.toFinCLE p₀ i)) := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) i).comp
      NormalParams.toFinCLE.toContinuousLinearMap).continuous.tendsto p₀ |>.comp hp
  exact ⟨hcoord 0, hcoord 1, hcoord 2, hcoord 3, hcoord 4, hcoord 5, hcoord 6⟩

private lemma wellLienard_U_half_pos {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hk : ∀ n, 0 < (p n).k) :
    let c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
    let P_lim := wellPlim b₀ c₀ s c_lim
    ∃ cU > (0 : ℝ), ∀ᶠ n in atTop, cU < (wellLienard c₀ s hs (p n) (hk n)).U (P_lim / 2) := by
  dsimp only
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  set P_lim := wellPlim b₀ c₀ s c_lim
  obtain ⟨hnav_clim, _⟩ := wellParams_eq_clim (b₀ := b₀) hs hnot_pos
  obtain ⟨_, hρ_lim, hb_lim, hc_lim, hd_lim, hα_lim, hβ_lim⟩ := normalParams_tendsto_components hp
  have hU_lim : ∃ L > (0 : ℝ),
      Tendsto (fun n => (wellLienard c₀ s hs (p n) (hk n)).U (P_lim / 2)) atTop (𝓝 L) := by
    by_cases hdist : s = -1 ∧ c₀ = 0
    · have hb_val : b₀ = -2 := hc0_eq hdist.2
      have hP_eq : P_lim = 2 := by simp [P_lim, wellPlim, c_lim, hdist]
      have hc_neg : ∀ n, (p n).c < 0 := fun n => lt_of_not_ge fun hge =>
        havail n ⟨hdist.1, Or.inr ⟨hdist.2, hge⟩⟩
      let f_dist : ℕ → ℝ := fun n =>
        -(p n).c * ((p n).ρ - (p n).β * (p n).d) + s * (p n).b - 1 -
          Real.sqrt (-(p n).c) * (p n).α * (s * (Real.sqrt (-(p n).c)) ^ 3 * (p n).d) -
          (s * (Real.sqrt (-(p n).c)) ^ 3 * (p n).d) ^ 2
      have hU_ev : (fun n => (wellLienard c₀ s hs (p n) (hk n)).U (P_lim / 2)) =ᶠ[atTop] f_dist := by
        refine Eventually.of_forall fun n => ?_
        set lp := wellLienard c₀ s hs (p n) (hk n)
        have hδ : lp.δ = Real.sqrt (-(p n).c) := if_pos ⟨hdist.1, hdist.2, hc_neg n⟩
        have hσ : lp.σ = -(p n).c := by
          rw [LienardParams.σ, hδ, Real.sq_sqrt (neg_pos.2 (hc_neg n)).le]
        have hcs : lp.c_s = -1 := by
          rw [LienardParams.c_s, hσ]; change (p n).c / -(p n).c = -1; field_simp [(hc_neg n).ne]
        change lp.U (P_lim / 2) = f_dist n
        rw [LienardParams.U, LienardParams.R, LienardParams.b_s, LienardParams.A, LienardParams.D,
          hP_eq, show (2 : ℝ) / 2 = 1 by norm_num, hσ, hcs, hδ]
        dsimp [f_dist, lp, wellLienard]; ring
      have hsqrt_c : Tendsto (fun n => Real.sqrt (-(p n).c)) atTop (𝓝 0) := by
        simpa [hdist.2] using hc_lim.neg.sqrt
      have hlim : Tendsto f_dist atTop (𝓝 1) := by
        have h1 : Tendsto (fun n => -(p n).c * ((p n).ρ - (p n).β * (p n).d) + s * (p n).b - 1) atTop
            (𝓝 1) := by
          have hc0_eq' : c₀ = 0 := hdist.2
          have ht1 : Tendsto (fun n => -(p n).c * ((p n).ρ - (p n).β * (p n).d)) atTop (𝓝 (0 : ℝ)) := by
            simpa [hc0_eq'] using hc_lim.neg.mul (hρ_lim.sub (hβ_lim.mul hd_lim))
          have ht2 : Tendsto (fun n => (-1 : ℝ) * (p n).b) atTop (𝓝 (2 : ℝ)) := by
            simpa [hb_val] using (tendsto_const_nhds (x := (-1 : ℝ))).mul hb_lim
          have ht : Tendsto (fun n => -(p n).c * ((p n).ρ - (p n).β * (p n).d) + s * (p n).b - 1)
              atTop (𝓝 (1 : ℝ)) := by
            rw [hdist.1]
            simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
              (ht1.add ht2).sub (tendsto_const_nhds (x := (1 : ℝ)))
          exact ht
        have h2 : Tendsto (fun n => Real.sqrt (-(p n).c) * (p n).α * (s * Real.sqrt (-(p n).c) ^ 3 * (p n).d))
            atTop (𝓝 (0 : ℝ)) := by
          simpa using ((hsqrt_c.mul hα_lim).mul (((tendsto_const_nhds (x := s)).mul (hsqrt_c.pow 3)).mul hd_lim))
        have h3 : Tendsto (fun n => (s * Real.sqrt (-(p n).c) ^ 3 * (p n).d) ^ 2) atTop (𝓝 (0 : ℝ)) := by
          simpa using ((((tendsto_const_nhds (x := s)).mul (hsqrt_c.pow 3)).mul hd_lim).pow 2)
        simpa [f_dist] using (h1.sub h2).sub h3
      exact ⟨1, one_pos, hlim.congr' hU_ev.symm⟩
    · have hval_B := well_not_dist_valid hval hs hnav_clim (fun h => hdist ⟨h.1, h.2.1⟩)
      have hP_eq : P_lim = baseCenterX (s * b₀) c₀ := if_neg (fun h => hdist ⟨h.1, h.2.1⟩)
      have hL_pos : 0 < 1 + (s * b₀) * (P_lim / 2) + c₀ * (P_lim / 2) ^ 2 := by
        rw [hP_eq]; exact base_one_add_half_pos hval_B
      let f_fin : ℕ → ℝ := fun n =>
        1 * ((p n).ρ - (p n).β * (p n).d) + s * (p n).b * (P_lim / 2) + (p n).c * (P_lim / 2) ^ 2 -
          (p n).α * (s * (p n).d) / (P_lim / 2) - (s * (p n).d) ^ 2 / (P_lim / 2) ^ 2
      have hU_ev : (fun n => (wellLienard c₀ s hs (p n) (hk n)).U (P_lim / 2)) =ᶠ[atTop] f_fin := by
        refine Eventually.of_forall fun n => ?_
        set lp := wellLienard c₀ s hs (p n) (hk n)
        have hδ : lp.δ = 1 := if_neg fun h => hdist ⟨h.1, h.2.1⟩
        have hσ : lp.σ = 1 := by rw [LienardParams.σ, hδ]; norm_num
        have hcs : lp.c_s = (p n).c := by rw [LienardParams.c_s, hσ, div_one]; rfl
        change lp.U (P_lim / 2) = f_fin n
        rw [LienardParams.U, LienardParams.R, LienardParams.b_s, LienardParams.A, LienardParams.D,
          hσ, hcs, hδ]
        dsimp [f_fin, lp, wellLienard]; ring
      have h1 : Tendsto (fun n => 1 * ((p n).ρ - (p n).β * (p n).d) + s * (p n).b * (P_lim / 2) +
          (p n).c * (P_lim / 2) ^ 2) atTop
          (𝓝 (1 * (1 - 0 * 0) + s * b₀ * (P_lim / 2) + c₀ * (P_lim / 2) ^ 2)) :=
        ((tendsto_const_nhds.mul (hρ_lim.sub (hβ_lim.mul hd_lim))).add
          ((tendsto_const_nhds.mul hb_lim).mul tendsto_const_nhds)).add (hc_lim.mul tendsto_const_nhds)
      have h2 : Tendsto (fun n => (p n).α * (s * (p n).d) / (P_lim / 2)) atTop (𝓝 0) := by
        simpa using (hα_lim.mul (tendsto_const_nhds.mul hd_lim)).div_const (P_lim / 2)
      have h3 : Tendsto (fun n => (s * (p n).d) ^ 2 / (P_lim / 2) ^ 2) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds.mul hd_lim).pow 2).div_const ((P_lim / 2) ^ 2)
      have hlim : Tendsto f_fin atTop (𝓝 (1 + (s * b₀) * (P_lim / 2) + c₀ * (P_lim / 2) ^ 2)) := by
        simpa [f_fin] using (h1.sub h2).sub h3
      exact ⟨1 + (s * b₀) * (P_lim / 2) + c₀ * (P_lim / 2) ^ 2, hL_pos, hlim.congr' hU_ev.symm⟩
  obtain ⟨L, hL_pos, hU_t⟩ := hU_lim
  exact ⟨L / 2, half_pos hL_pos, hU_t (Ioi_mem_nhds (half_lt_self hL_pos))⟩

private lemma boundary_right_turn_lo {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n)) :
    let c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
    ∀ᶠ n in atTop, Real.sqrt (wellPlim b₀ c₀ s c_lim / 2) / 2 ≤ (so n).n := by
  dsimp only
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  set P_lim := wellPlim b₀ c₀ s c_lim
  obtain ⟨hnav_clim, hweq⟩ := wellParams_eq_clim (b₀ := b₀) hs hnot_pos
  have hP_pos : 0 < P_lim := (well_limit_props hval hs hnav_clim).1
  have hP_lt_Z : P_lim < wellZlim b₀ c₀ s c_lim := (well_limit_props hval hs hnav_clim).2.1
  obtain ⟨_, _, hU_half_ev⟩ := wellLienard_U_half_pos hval hc0_eq hs hnot_pos hp havail hk
  obtain ⟨r₁, hr₁_pos, _, _, _, _, _, _, hlim1⟩ := lem_limits hval hc0_eq hs hnot_pos zero_lt_one
  have hk_lim := (normalParams_tendsto_components hp).1
  have hpow_lim : Tendsto (fun n => (P_lim / 2) ^ (1 / (p n).k)) atTop
      (𝓝 ((P_lim / 2) ^ (1 / (2 : ℝ)))) :=
    tendsto_const_nhds.rpow (tendsto_const_nhds.div hk_lim (by norm_num)) (Or.inl (half_pos hP_pos).ne')
  have hpow_gt : ∀ᶠ n in atTop, Real.sqrt (P_lim / 2) / 2 ≤ (P_lim / 2) ^ (1 / (p n).k) := by
    rw [← Real.sqrt_eq_rpow] at hpow_lim
    exact Eventually.mono (hpow_lim (Ioi_mem_nhds (half_lt_self (Real.sqrt_pos.2 (half_pos hP_pos)))))
      fun _ h => h.le
  filter_upwards [hp (Metric.ball_mem_nhds _ hr₁_pos), hU_half_ev, hpow_gt] with n hn_r hU_half hpow
  obtain ⟨hk', wr_lim, q_stop, hZ_lt_q, _, hq_lt_r, _⟩ := hlim1 (p n) hn_r (havail n)
  obtain ⟨hso_lim⟩ := (wellLienard c₀ s hs (p n) hk').exists_single_oval_of_well wr_lim (hΓ n) (hside n)
  have hZ_eq : wellZlim b₀ c₀ s (p n).c = wellZlim b₀ c₀ s c_lim := (hweq (havail n)).2.1
  rw [hZ_eq] at hZ_lt_q
  have hP2_lt_r : ((P_lim / 2 : ℝ) : WithTop ℝ) < wr_lim.r_ν :=
    lt_trans (WithTop.coe_lt_coe.2 ((half_lt_self hP_pos).trans (hP_lt_Z.trans hZ_lt_q))) hq_lt_r
  have hp_nu_ge : P_lim / 2 ≤ wr_lim.p_ν := by
    by_contra hlt
    push_neg at hlt
    have hU_neg := wr_lim.hU_neg_right (P_lim / 2) hlt hP2_lt_r
    have : (wellLienard c₀ s hs (p n) hk').U (P_lim / 2) =
        (wellLienard c₀ s hs (p n) (hk n)).U (P_lim / 2) := rfl
    linarith
  have he_ge : (P_lim / 2) ^ (1 / (p n).k) ≤ hso_lim.e := by
    rw [hso_lim.he_eq]
    exact Real.rpow_le_rpow (half_pos hP_pos).le hp_nu_ge (div_nonneg zero_le_one hk'.le)
  have hn_eq : (so n).n = hso_lim.n := (singleOval_branches_eq (so n) hso_lim).2.1
  rw [hn_eq]
  exact hpow.trans (he_ge.trans hso_lim.he_lt_n.le)

private lemma wellV0_sq_tendsto_zero {b₀ c₀ s c_lim : ℝ} {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => wellV0 b₀ c₀ s c_lim (u n ^ 2)) atTop (𝓝 0) := by
  have h0 : wellV0 b₀ c₀ s c_lim 0 = 0 := by
    by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c_lim < 0 <;> simp [wellV0, hdist]
  have hc : Continuous fun x : ℝ => wellV0 b₀ c₀ s c_lim (x ^ 2) :=
    (wellV0_cont b₀ c₀ s c_lim).comp (continuous_pow 2)
  have ht0 := hc.tendsto 0
  rw [show (0 : ℝ) ^ 2 = 0 by ring, h0] at ht0
  exact ht0.comp hu

private lemma boundary_right_turn_tendsto {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n))
    (hm0 : Tendsto (fun n => (so n).m) atTop (𝓝 0)) :
    let c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
    Tendsto (fun n => (so n).n) atTop (𝓝 (Real.sqrt (wellZlim b₀ c₀ s c_lim))) := by
  dsimp only
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  obtain ⟨hnav_clim, hweq⟩ := wellParams_eq_clim (b₀ := b₀) hs hnot_pos
  set Z_lim := Real.sqrt (wellZlim b₀ c₀ s c_lim)
  set P_lim := wellPlim b₀ c₀ s c_lim
  have hP_pos : 0 < P_lim := (well_limit_props hval hs hnav_clim).1
  have hP_lt_Z : P_lim < wellZlim b₀ c₀ s c_lim := (well_limit_props hval hs hnav_clim).2.1
  have hZ_pos : 0 < wellZlim b₀ c₀ s c_lim := hP_pos.trans hP_lt_Z
  have hZlim_pos : 0 < Z_lim := Real.sqrt_pos.2 hZ_pos
  have hc_e_pos : 0 < Real.sqrt (P_lim / 2) / 2 := div_pos (Real.sqrt_pos.2 (half_pos hP_pos)) two_pos
  have hc_e_lt : Real.sqrt (P_lim / 2) / 2 < Z_lim := by
    have h1 : Real.sqrt (P_lim / 2) < Z_lim := Real.sqrt_lt_sqrt (half_pos hP_pos).le (by linarith)
    linarith [Real.sqrt_pos.2 (half_pos hP_pos)]
  have he_lo := boundary_right_turn_lo hval hc0_eq hs hnot_pos hp havail hk hΓ hside so
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  let ε₁ := min ε₀ ((Z_lim - Real.sqrt (P_lim / 2) / 2) / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε₀ (half_pos (sub_pos.2 hc_e_lt))
  obtain ⟨q_hi, hq_hi_gt, hV_qhi_pos⟩ := wellV0_pos_near_wellZlim hval hs hnav_clim
  let z₁ := min (Z_lim + ε₁) (Real.sqrt q_hi)
  have hz₁_gt : Z_lim < z₁ := lt_min (by linarith) (Real.sqrt_lt_sqrt hZ_pos.le hq_hi_gt)
  have hz₁_sq_mem : z₁ ^ 2 ∈ Set.Ioc (wellZlim b₀ c₀ s c_lim) q_hi := by
    refine ⟨?_, ?_⟩
    · rw [← Real.sq_sqrt hZ_pos.le]
      exact sq_lt_sq' (by linarith [hZlim_pos, hz₁_gt]) hz₁_gt
    · rw [← Real.sq_sqrt (hZ_pos.trans hq_hi_gt).le]
      have hmin_nn : 0 ≤ min (Z_lim + ε₁) (Real.sqrt q_hi) := le_min (by linarith) (Real.sqrt_nonneg _)
      exact sq_le_sq' (by linarith [hmin_nn, Real.sqrt_nonneg q_hi]) (min_le_right _ _)
  have hVz₁_pos : 0 < wellV0 b₀ c₀ s c_lim (z₁ ^ 2) :=
    wellV0_pos_of_Ioc_wellZlim hval hs hnav_clim hV_qhi_pos hz₁_sq_mem
  let K_lo := Set.Icc (Real.sqrt (P_lim / 2) / 2) (Z_lim - ε₁)
  have hK_lo_ne : K_lo.Nonempty :=
    ⟨Z_lim - ε₁, ⟨by have : ε₁ ≤ (Z_lim - Real.sqrt (P_lim / 2) / 2) / 2 := min_le_right _ _; linarith, le_rfl⟩⟩
  have hV_cont : Continuous (fun z => -wellV0 b₀ c₀ s c_lim (z ^ 2)) :=
    ((wellV0_cont b₀ c₀ s c_lim).comp (continuous_pow 2)).neg
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := isCompact_Icc.exists_isMinOn hK_lo_ne hV_cont.continuousOn
  have hm₁_pos : 0 < -wellV0 b₀ c₀ s c_lim (z_min ^ 2) := by
    have hz_pos : 0 < z_min := hc_e_pos.trans_le hz_min_mem.1
    have hz_lt : z_min < Z_lim := hz_min_mem.2.trans_lt (sub_lt_self _ hε₁_pos)
    refine neg_pos.2 (wellV0_neg_Ioo hval hs hnav_clim ⟨sq_pos_of_pos hz_pos, ?_⟩)
    rw [← Real.sq_sqrt hZ_pos.le]
    exact sq_lt_sq' (by linarith) hz_lt
  let ε := min (-wellV0 b₀ c₀ s c_lim (z_min ^ 2) / 3) (wellV0 b₀ c₀ s c_lim (z₁ ^ 2) / 3)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨r, hr_pos, _, _, _, _, _, _, hlim⟩ := lem_limits hval hc0_eq hs hnot_pos hε_pos
  have hV_m0 : Tendsto (fun n => wellV0 b₀ c₀ s c_lim ((so n).m ^ 2)) atTop (𝓝 0) :=
    wellV0_sq_tendsto_zero hm0
  have hV_m_ev : ∀ᶠ n in atTop, |wellV0 b₀ c₀ s c_lim ((so n).m ^ 2)| < ε :=
    Eventually.mono (hV_m0 (Metric.ball_mem_nhds 0 hε_pos)) fun n hn => by simpa [Real.dist_eq] using hn
  have hm_lt_ce : ∀ᶠ n in atTop, (so n).m < Real.sqrt (P_lim / 2) / 2 :=
    hm0 (Iio_mem_nhds hc_e_pos)
  refine Filter.eventually_atTop.1 ?_
  filter_upwards [hp (Metric.ball_mem_nhds _ hr_pos), he_lo, hV_m_ev, hm_lt_ce] with n hn_r hn_lo hVm hm_ce
  obtain ⟨hk', wr_lim, _, _, _, _, hprop⟩ := hlim (p n) hn_r (havail n)
  obtain ⟨hso_lim⟩ := (wellLienard c₀ s hs (p n) hk').exists_single_oval_of_well wr_lim (hΓ n) (hside n)
  have hbr := singleOval_branches_eq (so n) hso_lim
  obtain ⟨_, _, hv_err, _, hdiff_V, _, _⟩ := hprop (Γ n) (hΓ n) (hside n) hso_lim
  have hV_eq := (hweq (havail n)).1
  rw [hV_eq, ← hbr.1, ← hbr.2.1] at hv_err hdiff_V
  have hn_lt_z1 : (so n).n < z₁ := by
    by_contra hge
    push_neg at hge
    have hz1_mem : z₁ ∈ Set.Icc (so n).m (so n).n :=
      ⟨hm_ce.le.trans (hc_e_lt.trans hz₁_gt).le, hge⟩
    have hz_v := (hv_err z₁ hz1_mem).1
    have hv_eq_z1 : hso_lim.v_pos z₁ = (so n).v_pos z₁ := (hbr.2.2 z₁ hz1_mem).1.symm
    rw [hv_eq_z1] at hz_v
    have hsq_nn : 0 ≤ (so n).v_pos z₁ ^ 2 := sq_nonneg _
    have h1 := (abs_lt.1 hz_v).2
    have h2 := (abs_lt.1 hVm).2
    have hε1 : ε ≤ wellV0 b₀ c₀ s c_lim (z₁ ^ 2) / 3 := min_le_right _ _
    linarith [hsq_nn, h1, h2, hε1]
  have hn_gt_lo : Z_lim - ε₁ < (so n).n := by
    by_contra hle
    push_neg at hle
    have hn_mem : (so n).n ∈ K_lo := ⟨hn_lo, hle⟩
    have hmin_le : -wellV0 b₀ c₀ s c_lim (z_min ^ 2) ≤ -wellV0 b₀ c₀ s c_lim ((so n).n ^ 2) :=
      (isMinOn_iff.1 hz_min) (so n).n hn_mem
    have h1 := (abs_lt.1 hdiff_V).2
    have h2 := (abs_lt.1 hVm).1
    have hε2 : ε ≤ -wellV0 b₀ c₀ s c_lim (z_min ^ 2) / 3 := min_le_left _ _
    linarith [hmin_le, h1, h2, hε2]
  rw [Real.dist_eq, abs_lt]
  have hz1_le : z₁ ≤ Z_lim + ε₁ := min_le_left _ _
  have hε1_le : ε₁ ≤ ε₀ := min_le_left _ _
  exact ⟨by linarith [hn_gt_lo, hε1_le], by linarith [hn_lt_z1, hz1_le, hε1_le]⟩

private lemma singleOval_v_sq_tendsto {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n))
    (hm0 : Tendsto (fun n => (so n).m) atTop (𝓝 0))
    (hnZ : Tendsto (fun n => (so n).n) atTop
      (𝓝 (Real.sqrt (wellZlim b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)))))
    {z : ℝ} (hz : z ∈ Set.Ioo 0 (Real.sqrt (wellZlim b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)))) :
    let c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
    Tendsto (fun n => (so n).v_pos z) atTop (𝓝 (Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2)))) ∧
    Tendsto (fun n => (so n).v_neg z) atTop (𝓝 (Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2)))) := by
  dsimp only
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  obtain ⟨_, hweq⟩ := wellParams_eq_clim (b₀ := b₀) hs hnot_pos
  have hV_m0 : Tendsto (fun n => wellV0 b₀ c₀ s c_lim ((so n).m ^ 2)) atTop (𝓝 0) :=
    wellV0_sq_tendsto_zero hm0
  have hsq_pos : Tendsto (fun n => (so n).v_pos z ^ 2) atTop (𝓝 (-wellV0 b₀ c₀ s c_lim (z ^ 2))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr_pos, _, _, _, _, _, _, hlim⟩ := lem_limits hval hc0_eq hs hnot_pos (half_pos hε)
    have hVm : ∀ᶠ n in atTop, |wellV0 b₀ c₀ s c_lim ((so n).m ^ 2)| < ε / 2 :=
      Eventually.mono (hV_m0 (Metric.ball_mem_nhds 0 (half_pos hε))) fun n hn => by
        simpa [Real.dist_eq] using hn
    refine Filter.eventually_atTop.1 ?_
    filter_upwards [hp (Metric.ball_mem_nhds _ hr_pos), hm0 (Iio_mem_nhds hz.1),
      hnZ (Ioi_mem_nhds hz.2), hVm] with n hn_r hmz hzn hVm_n
    obtain ⟨hk', wr_lim, _, _, _, _, hprop⟩ := hlim (p n) hn_r (havail n)
    obtain ⟨hso_lim⟩ := (wellLienard c₀ s hs (p n) hk').exists_single_oval_of_well wr_lim (hΓ n) (hside n)
    have hbr := singleOval_branches_eq (so n) hso_lim
    obtain ⟨_, _, hv_err, _, _, _, _⟩ := hprop (Γ n) (hΓ n) (hside n) hso_lim
    have hz_mem : z ∈ Set.Icc (so n).m (so n).n := ⟨hmz.le, hzn.le⟩
    have hz_lim_mem : z ∈ Set.Icc hso_lim.m hso_lim.n := ⟨hbr.1 ▸ hz_mem.1, hbr.2.1 ▸ hz_mem.2⟩
    have hv_p := (hv_err z hz_lim_mem).1
    have hv_eq_p : hso_lim.v_pos z = (so n).v_pos z := (hbr.2.2 z hz_mem).1.symm
    rw [hv_eq_p, (hweq (havail n)).1, ← hbr.1] at hv_p
    rw [Real.dist_eq]
    have h1 := abs_lt.1 hv_p
    have h2 := abs_lt.1 hVm_n
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hsq_neg : Tendsto (fun n => (so n).v_neg z ^ 2) atTop (𝓝 (-wellV0 b₀ c₀ s c_lim (z ^ 2))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr_pos, _, _, _, _, _, _, hlim⟩ := lem_limits hval hc0_eq hs hnot_pos (half_pos hε)
    have hVm : ∀ᶠ n in atTop, |wellV0 b₀ c₀ s c_lim ((so n).m ^ 2)| < ε / 2 :=
      Eventually.mono (hV_m0 (Metric.ball_mem_nhds 0 (half_pos hε))) fun n hn => by
        simpa [Real.dist_eq] using hn
    refine Filter.eventually_atTop.1 ?_
    filter_upwards [hp (Metric.ball_mem_nhds _ hr_pos), hm0 (Iio_mem_nhds hz.1),
      hnZ (Ioi_mem_nhds hz.2), hVm] with n hn_r hmz hzn hVm_n
    obtain ⟨hk', wr_lim, _, _, _, _, hprop⟩ := hlim (p n) hn_r (havail n)
    obtain ⟨hso_lim⟩ := (wellLienard c₀ s hs (p n) hk').exists_single_oval_of_well wr_lim (hΓ n) (hside n)
    have hbr := singleOval_branches_eq (so n) hso_lim
    obtain ⟨_, _, hv_err, _, _, _, _⟩ := hprop (Γ n) (hΓ n) (hside n) hso_lim
    have hz_mem : z ∈ Set.Icc (so n).m (so n).n := ⟨hmz.le, hzn.le⟩
    have hz_lim_mem : z ∈ Set.Icc hso_lim.m hso_lim.n := ⟨hbr.1 ▸ hz_mem.1, hbr.2.1 ▸ hz_mem.2⟩
    have hv_q := (hv_err z hz_lim_mem).2
    have hv_eq_q : hso_lim.v_neg z = (so n).v_neg z := (hbr.2.2 z hz_mem).2.symm
    rw [hv_eq_q, (hweq (havail n)).1, ← hbr.1] at hv_q
    rw [Real.dist_eq]
    have h1 := abs_lt.1 hv_q
    have h2 := abs_lt.1 hVm_n
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hp_t : Tendsto (fun n => (so n).v_pos z) atTop (𝓝 (Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2)))) := by
    refine Tendsto.congr' ?_ hsq_pos.sqrt
    filter_upwards [hm0 (Iio_mem_nhds hz.1), hnZ (Ioi_mem_nhds hz.2)] with n hmz hzn
    exact Real.sqrt_sq ((so n).hv_Ioo_pos z ⟨hmz, hzn⟩).1.le
  have hn_t : Tendsto (fun n => (so n).v_neg z) atTop (𝓝 (Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2)))) := by
    refine Tendsto.congr' ?_ hsq_neg.sqrt
    filter_upwards [hm0 (Iio_mem_nhds hz.1), hnZ (Ioi_mem_nhds hz.2)] with n hmz hzn
    exact Real.sqrt_sq ((so n).hv_Ioo_pos z ⟨hmz, hzn⟩).2.le
  exact ⟨hp_t, hn_t⟩

private lemma well_bnd_integrand_eq_cont' {b₀ c₀ s c : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hs : s = 1 ∨ s = -1) (havail : ¬ isUnavailableSide b₀ c₀ s c) (i : ℤ) (hi : 0 ≤ i) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 (wellZlim b₀ c₀ s c)) ∧
      (∀ q ∈ Set.Ioc 0 (wellZlim b₀ c₀ s c),
        q ^ ((i : ℝ) - 1 / 2) * Real.sqrt (-wellV0 b₀ c₀ s c q) = g q) := by
  by_cases hdist : s = -1 ∧ c₀ = 0 ∧ c < 0
  · refine ⟨fun q => q ^ ((i : ℝ) + 1 / 2) * Real.sqrt (1 - q / 3), ?_, ?_⟩
    · refine ContinuousOn.mul ?_ ((continuous_const.sub (continuous_id.div_const 3)).sqrt).continuousOn
      exact continuousOn_id.rpow_const fun q _ => Or.inr (by positivity)
    · intro q hq
      have hV : -wellV0 b₀ c₀ s c q = q ^ 2 * (1 - q / 3) := by rw [wellV0, if_pos hdist]; ring
      rw [hV, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.1.le]
      have hpow : q ^ ((i : ℝ) - 1 / 2) * q = q ^ ((i : ℝ) + 1 / 2) := by
        nth_rw 2 [← Real.rpow_one q]
        rw [← Real.rpow_add hq.1]; ring_nf
      rw [← mul_assoc, hpow]
  · refine ⟨fun q => q ^ (i : ℝ) * Real.sqrt (baseF (s * b₀) c₀ q), ?_, ?_⟩
    · refine ContinuousOn.mul ?_ (continuous_baseF (s * b₀) c₀).sqrt.continuousOn
      exact continuousOn_id.rpow_const fun q _ => Or.inr (by positivity)
    · intro q hq
      have hV : -wellV0 b₀ c₀ s c q = q * baseF (s * b₀) c₀ q := by rw [wellV0, if_neg hdist]; ring
      rw [hV, Real.sqrt_mul hq.1.le, show Real.sqrt q = q ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow q]
      have hpow : q ^ ((i : ℝ) - 1 / 2) * q ^ (1 / 2 : ℝ) = q ^ (i : ℝ) := by
        rw [← Real.rpow_add hq.1]; ring_nf
      rw [← mul_assoc, hpow]

private lemma boundary_J_area_nonneg_tendsto {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n))
    (hm0 : Tendsto (fun n => (so n).m) atTop (𝓝 0))
    (hnZ : Tendsto (fun n => (so n).n) atTop
      (𝓝 (Real.sqrt (wellZlim b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)))))
    {i : ℤ} (hi0 : i = 0 ∨ i = 1) :
    let c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
    Tendsto (fun n => J_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) i) atTop
      (𝓝 (wellJ_bnd b₀ c₀ s c_lim i)) := by
  dsimp only
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  obtain ⟨hnav_clim, _⟩ := wellParams_eq_clim (b₀ := b₀) hs hnot_pos
  set Z_lim := Real.sqrt (wellZlim b₀ c₀ s c_lim)
  have hZ_pos : 0 < wellZlim b₀ c₀ s c_lim :=
    (well_limit_props hval hs hnav_clim).1.trans (well_limit_props hval hs hnav_clim).2.1
  have hZlim_pos : 0 < Z_lim := Real.sqrt_pos.2 hZ_pos
  set R := Z_lim + 1
  have hR_pos : 0 < R := by linarith
  obtain ⟨r₁, hr₁_pos, C_S, _, _, hCS_pos, _, _, hlim1⟩ := lem_limits hval hc0_eq hs hnot_pos zero_lt_one
  obtain ⟨hk_lim, _, _, hc_lim, _, _, _⟩ := normalParams_tendsto_components hp
  let lp : ℕ → LienardParams := fun n => wellLienard c₀ s hs (p n) (hk n)
  let F_n : ℕ → ℝ → ℝ := fun n =>
    (Set.Icc (so n).m (so n).n).indicator fun z => z ^ ((lp n).k * (i : ℝ)) * ((so n).v_pos z + (so n).v_neg z)
  let F_lim : ℝ → ℝ :=
    (Set.Ioc 0 Z_lim).indicator fun z => z ^ (2 * (i : ℝ)) * (2 * Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2)))
  let M_bd : ℝ := (1 + R ^ 3) * (2 * C_S * R * Real.sqrt (2 + (1 + R ^ 3)))
  have hM_nn : 0 ≤ M_bd := by positivity
  have hσ_le2 : ∀ᶠ n in atTop, (lp n).σ ≤ 2 := by
    by_cases hdist : s = -1 ∧ c₀ = 0
    · have hc_neg : ∀ n, (p n).c < 0 := fun n => lt_of_not_ge fun hge =>
        havail n ⟨hdist.1, Or.inr ⟨hdist.2, hge⟩⟩
      have hc_lim0 : Tendsto (fun n => (p n).c) atTop (𝓝 (0 : ℝ)) := by
        simpa [hdist.2] using hc_lim
      filter_upwards [hc_lim0 (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with n hn_c
      have hδ : (lp n).δ = Real.sqrt (-(p n).c) := if_pos ⟨hdist.1, hdist.2, hc_neg n⟩
      have hσ : (lp n).σ = -(p n).c := by
        rw [LienardParams.σ, hδ, Real.sq_sqrt (neg_pos.2 (hc_neg n)).le]
      have hlt : |(p n).c| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hn_c
      linarith [(abs_lt.1 hlt).1]
    · refine Eventually.of_forall fun n => ?_
      have hδ : (lp n).δ = 1 := if_neg fun h => hdist ⟨h.1, h.2.1⟩
      rw [LienardParams.σ, hδ]; norm_num
  have hk_Icc : ∀ᶠ n in atTop, (lp n).k ∈ Set.Icc (1 : ℝ) 3 :=
    hk_lim (Icc_mem_nhds (by norm_num) (by norm_num))
  have hgood_ev : ∀ᶠ n in atTop,
      (0 < (so n).m ∧ (so n).m < (so n).n ∧ (so n).n ≤ R) ∧
      (∀ z ∈ Set.Ioc 0 R, ‖F_n n z‖ ≤ M_bd) ∧
      ∫ z in Set.Ioc 0 R, F_n n z = J_area (lp n) (wr n) (so n) i := by
    filter_upwards [hp (Metric.ball_mem_nhds _ hr₁_pos), hnZ (Iio_mem_nhds (by linarith : Z_lim < R)),
      hσ_le2, hk_Icc] with n hn_r hn_lt_R hσ_n hk_n
    obtain ⟨hk', wr_lim, _, _, _, _, hprop⟩ := hlim1 (p n) hn_r (havail n)
    obtain ⟨hso_lim⟩ := (wellLienard c₀ s hs (p n) hk').exists_single_oval_of_well wr_lim (hΓ n) (hside n)
    have hbr := singleOval_branches_eq (so n) hso_lim
    obtain ⟨_, hv_bd, _, _, _, _, _⟩ := hprop (Γ n) (hΓ n) (hside n) hso_lim
    have hm_pos := (so n).hm_pos
    have hmn : (so n).m < (so n).n := (so n).hm_lt_e.trans (so n).he_lt_n
    refine ⟨⟨hm_pos, hmn, hn_lt_R.le⟩, fun z hz => ?_, ?_⟩
    · dsimp [F_n]
      rw [Set.indicator_apply]
      split_ifs with hmem
      · have hz_lim : z ∈ Set.Icc hso_lim.m hso_lim.n := ⟨hbr.1 ▸ hmem.1, hbr.2.1 ▸ hmem.2⟩
        have hv12 := hv_bd z hz_lim
        have hvv := hbr.2.2 z hmem
        have hz_pos : 0 < z := hm_pos.trans_le hmem.1
        have hzk_le : z ^ (lp n).k ≤ 1 + R ^ 3 := by
          rcases le_or_gt z 1 with hz1 | hz1
          · have : z ^ (lp n).k ≤ 1 := Real.rpow_le_one hz.1.le hz1 hk'.le
            linarith [pow_nonneg hR_pos.le 3]
          · have : z ^ (lp n).k ≤ z ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1.le hk_n.2
            have hz3 : z ^ (3 : ℝ) ≤ R ^ 3 := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              exact pow_le_pow_left₀ hz.1.le hz.2 3
            linarith
        have hzki_le : z ^ ((lp n).k * (i : ℝ)) ≤ 1 + R ^ 3 := by
          rcases hi0 with rfl | rfl
          · simp only [Int.cast_zero, mul_zero, Real.rpow_zero]
            linarith [pow_nonneg hR_pos.le 3]
          · simpa using hzk_le
        have hv_sum_le : (so n).v_pos z + (so n).v_neg z ≤ 2 * C_S * R * Real.sqrt (2 + (1 + R ^ 3)) := by
          have hσ_eq : (wellLienard c₀ s hs (p n) hk').σ = (lp n).σ := rfl
          have hk_eq : (wellLienard c₀ s hs (p n) hk').k = (lp n).k := rfl
          have hσ_le : (lp n).σ ≤ 2 := hσ_n
          have hrt : Real.sqrt ((lp n).σ + z ^ (lp n).k) ≤ Real.sqrt (2 + (1 + R ^ 3)) :=
            Real.sqrt_le_sqrt (by linarith [hσ_le, hzk_le])
          have hCR : C_S * z * Real.sqrt ((lp n).σ + z ^ (lp n).k) ≤ C_S * R * Real.sqrt (2 + (1 + R ^ 3)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hz.2 hCS_pos.le) hrt (Real.sqrt_nonneg _)
              (mul_nonneg hCS_pos.le hR_pos.le)
          rw [hvv.1, hvv.2]
          linarith [hv12.1, hv12.2, hCR]
        have hnn_sum : 0 ≤ (so n).v_pos z + (so n).v_neg z := by
          rcases eq_or_lt_of_le hmem.1 with rfl | hmz
          · rw [(so n).hv_zero.1, (so n).hv_zero.2.2.1]; norm_num
          · rcases eq_or_lt_of_le hmem.2 with rfl | hzn
            · rw [(so n).hv_zero.2.1, (so n).hv_zero.2.2.2]; norm_num
            · have hv := (so n).hv_Ioo_pos z ⟨hmz, hzn⟩; linarith [hv.1, hv.2]
        have hprod_nn : 0 ≤ z ^ ((lp n).k * (i : ℝ)) * ((so n).v_pos z + (so n).v_neg z) :=
          mul_nonneg (Real.rpow_nonneg hz.1.le _) hnn_sum
        rw [abs_of_nonneg hprod_nn]
        exact mul_le_mul hzki_le hv_sum_le hnn_sum (by positivity)
      · simpa using hM_nn
    · have hsub : Set.Icc (so n).m (so n).n ⊆ Set.Ioc 0 R := fun z hz => ⟨hm_pos.trans_le hz.1, hz.2.trans hn_lt_R.le⟩
      rw [MeasureTheory.setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right hsub,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hmn.le]
      rfl
  have hmeas_ev : ∀ᶠ n in atTop, AEStronglyMeasurable (F_n n) (volume.restrict (Set.Ioc 0 R)) := by
    filter_upwards [hgood_ev] with n hgn
    have hcont : ContinuousOn (fun z => z ^ ((lp n).k * (i : ℝ)) * ((so n).v_pos z + (so n).v_neg z))
        (Set.Icc (so n).m (so n).n) :=
      (continuousOn_id.rpow_const fun (z : ℝ) (hz : z ∈ Set.Icc (so n).m (so n).n) =>
        Or.inl (hgn.1.1.trans_le hz.1).ne').mul ((so n).hv_pos_cont.add (so n).hv_neg_cont)
    have hsub_n : Set.Icc (so n).m (so n).n ⊆ Set.Ioc 0 R :=
      fun z hz => ⟨hgn.1.1.trans_le hz.1, hz.2.trans hgn.1.2.2⟩
    have heq_f : F_n n = (Set.Icc (so n).m (so n).n).indicator
        (fun z => z ^ ((lp n).k * (i : ℝ)) * ((so n).v_pos z + (so n).v_neg z)) := rfl
    rw [heq_f]
    exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).2 (by
      rw [MeasureTheory.Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.2 hsub_n]
      exact hcont.aestronglyMeasurable measurableSet_Icc)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hgood_ev.and hmeas_ev)
  have hpt : ∀ᵐ z ∂(volume.restrict (Set.Ioc 0 R)),
      Tendsto (fun m => F_n (m + N₀) z) atTop (𝓝 (F_lim z)) := by
    have hne_Z : ∀ᵐ z ∂(volume.restrict (Set.Ioc 0 R)), z ≠ Z_lim := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      have h0 : volume ({Z_lim} : Set ℝ) = 0 := MeasureTheory.measure_singleton Z_lim
      filter_upwards [compl_mem_ae_iff.2 h0] with z hz _
      exact hz
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc, hne_Z] with z hz hzne
    rcases lt_or_gt_of_ne hzne with hz_lt | hz_gt
    · have hz_Ioo : z ∈ Set.Ioo 0 Z_lim := ⟨hz.1, hz_lt⟩
      have hFl : F_lim z = z ^ (2 * (i : ℝ)) * (2 * Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2))) := by
        dsimp [F_lim]
        exact Set.indicator_of_mem (show z ∈ Set.Ioc 0 Z_lim from ⟨hz.1, hz_lt.le⟩) _
      rw [hFl]
      obtain ⟨hv_p, hv_n⟩ := singleOval_v_sq_tendsto hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hm0 hnZ hz_Ioo
      have hk_lim_i : Tendsto (fun n => z ^ ((lp n).k * (i : ℝ))) atTop (𝓝 (z ^ (2 * (i : ℝ)))) :=
        tendsto_const_nhds.rpow (hk_lim.mul tendsto_const_nhds) (Or.inl hz.1.ne')
      have hprod_t : Tendsto (fun n => z ^ ((lp n).k * (i : ℝ)) * ((so n).v_pos z + (so n).v_neg z)) atTop
          (𝓝 (z ^ (2 * (i : ℝ)) * (2 * Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2))))) := by
        convert hk_lim_i.mul (hv_p.add hv_n) using 2
        ring
      have heq_ev : (fun n => F_n n z) =ᶠ[atTop]
          fun n => z ^ ((lp n).k * (i : ℝ)) * ((so n).v_pos z + (so n).v_neg z) := by
        filter_upwards [hm0 (Iio_mem_nhds hz.1), hnZ (Ioi_mem_nhds hz_lt)] with n hmz hzn
        dsimp [F_n]
        exact Set.indicator_of_mem (show z ∈ Set.Icc (so n).m (so n).n from ⟨hmz.le, hzn.le⟩) _
      exact (hprod_t.congr' heq_ev.symm).comp (tendsto_add_atTop_nat N₀)
    · have hFl : F_lim z = 0 := by
        dsimp [F_lim]; exact Set.indicator_of_notMem (fun h => hzne (by linarith [h.2, hz_gt])) _
      rw [hFl]
      have heq_ev : (fun n => F_n n z) =ᶠ[atTop] fun _ => (0 : ℝ) := by
        filter_upwards [hnZ (Iio_mem_nhds hz_gt)] with n hnz
        dsimp [F_n]
        exact Set.indicator_of_notMem (fun (h : z ∈ Set.Icc (so n).m (so n).n) => hnz.not_ge h.2) _
      exact (tendsto_const_nhds.congr' heq_ev.symm).comp (tendsto_add_atTop_nat N₀)
  have hbound_int : MeasureTheory.Integrable (fun _ : ℝ => M_bd) (volume.restrict (Set.Ioc 0 R)) :=
    (MeasureTheory.integrableOn_const (C := M_bd) (hs := measure_Ioc_lt_top.ne)).integrable
  have hmeas_shift : ∀ m, AEStronglyMeasurable (F_n (m + N₀)) (volume.restrict (Set.Ioc 0 R)) :=
    fun m => (hN₀ (m + N₀) (Nat.le_add_left N₀ m)).2
  have hbound_shift : ∀ m, ∀ᵐ z ∂(volume.restrict (Set.Ioc 0 R)), ‖F_n (m + N₀) z‖ ≤ M_bd :=
    fun m => by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with z hz
      exact (hN₀ (m + N₀) (Nat.le_add_left N₀ m)).1.2.1 z hz
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => M_bd)
    hmeas_shift hbound_int hbound_shift hpt
  have hint_eq : (fun m => ∫ z in Set.Ioc 0 R, F_n (m + N₀) z) =
      fun m => J_area (lp (m + N₀)) (wr (m + N₀)) (so (m + N₀)) i :=
    funext fun m => (hN₀ (m + N₀) (Nat.le_add_left N₀ m)).1.2.2
  rw [hint_eq] at hdct
  have hlim_eq : ∫ z in Set.Ioc 0 R, F_lim z = wellJ_bnd b₀ c₀ s c_lim i := by
    have hsub : Set.Ioc 0 Z_lim ⊆ Set.Ioc 0 R := fun z hz => ⟨hz.1, hz.2.trans (by linarith)⟩
    dsimp [F_lim]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub,
      ← intervalIntegral.integral_of_le hZlim_pos.le]
    have hi_nn : 0 ≤ i := by rcases hi0 with rfl | rfl <;> omega
    obtain ⟨g, hg_cont, hg_eq⟩ := well_bnd_integrand_eq_cont' hval hs hnav_clim i hi_nn
    have hJ_g : wellJ_bnd b₀ c₀ s c_lim i = ∫ q in (0 : ℝ)..(wellZlim b₀ c₀ s c_lim), g q := by
      dsimp [wellJ_bnd]
      refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun q hq => ?_)
      rw [Set.uIoc_of_le hZ_pos.le] at hq
      exact hg_eq q hq
    have hcov : ∫ z in (0 : ℝ)..Z_lim, g (z ^ 2) * (2 * z) =
        ∫ q in ((0 : ℝ) ^ 2)..(Z_lim ^ 2), g q :=
      intervalIntegral.integral_comp_mul_deriv'
        (f := fun z : ℝ => z ^ 2) (f' := fun z : ℝ => 2 * z) (g := g)
        (fun z _ => (hasDerivAt_pow 2 z).congr_deriv (by simp))
        (continuous_const.mul continuous_id).continuousOn
        (hg_cont.mono (by
          rintro q ⟨z, hz, rfl⟩
          rw [Set.uIcc_of_le hZlim_pos.le] at hz
          have hsq_le : z ^ 2 ≤ wellZlim b₀ c₀ s c_lim := by
            rw [← Real.sq_sqrt hZ_pos.le]
            exact sq_le_sq' (by linarith [hz.1, hZlim_pos]) hz.2
          exact ⟨sq_nonneg z, hsq_le⟩))
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num,
      show Z_lim ^ 2 = wellZlim b₀ c₀ s c_lim from Real.sq_sqrt hZ_pos.le] at hcov
    rw [hJ_g, ← hcov]
    refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun z hz => ?_)
    rw [Set.uIoc_of_le hZlim_pos.le] at hz
    have hzq : z ^ 2 ∈ Set.Ioc 0 (wellZlim b₀ c₀ s c_lim) :=
      ⟨sq_pos_of_pos hz.1, by rw [← Real.sq_sqrt hZ_pos.le]; exact sq_le_sq' (by linarith [hz.1, hZlim_pos]) hz.2⟩
    rw [← hg_eq (z ^ 2) hzq]
    have hpow : (z ^ 2) ^ ((i : ℝ) - 1 / 2) * (2 * z) = z ^ (2 * (i : ℝ)) * 2 := by
      have h2 : z ^ (2 : ℕ) = z ^ (2 : ℝ) := by norm_cast
      have h1 : z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
      calc (z ^ 2) ^ ((i : ℝ) - 1 / 2) * (2 * z)
          = ((z ^ (2 : ℝ)) ^ ((i : ℝ) - 1 / 2) * z ^ (1 : ℝ)) * 2 := by rw [h2, ← h1]; ring
        _ = (z ^ (2 * ((i : ℝ) - 1 / 2)) * z ^ (1 : ℝ)) * 2 := by rw [← Real.rpow_mul hz.1.le]
        _ = z ^ (2 * ((i : ℝ) - 1 / 2) + 1) * 2 := by rw [← Real.rpow_add hz.1]
        _ = z ^ (2 * (i : ℝ)) * 2 := by ring_nf
    calc z ^ (2 * (i : ℝ)) * (2 * Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2)))
        = (z ^ (2 * (i : ℝ)) * 2) * Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2)) := by ring
      _ = ((z ^ 2) ^ ((i : ℝ) - 1 / 2) * (2 * z)) * Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2)) := by rw [hpow]
      _ = (z ^ 2) ^ ((i : ℝ) - 1 / 2) * Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2)) * (2 * z) := by ring
  rw [hlim_eq] at hdct
  exact (tendsto_add_atTop_iff_nat N₀).1 hdct

private lemma boundary_xi_area_tendsto {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n))
    (hm0 : Tendsto (fun n => (so n).m) atTop (𝓝 0))
    (hnZ : Tendsto (fun n => (so n).n) atTop
      (𝓝 (Real.sqrt (wellZlim b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀))))) :
    let c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
    Tendsto (fun n => ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n)) atTop
      (𝓝 (wellXiBnd b₀ c₀ s c_lim)) := by
  dsimp only
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  obtain ⟨hnav_clim, _⟩ := wellParams_eq_clim (b₀ := b₀) hs hnot_pos
  have hJ0 := boundary_J_area_nonneg_tendsto hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hm0 hnZ (Or.inl rfl)
  have hJ1 := boundary_J_area_nonneg_tendsto hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hm0 hnZ (Or.inr rfl)
  have hJ0_pos : wellJ_bnd b₀ c₀ s c_lim 0 ≠ 0 := (wellJ_bnd_tendsto hval hs hnav_clim).1.ne'
  exact hJ1.div hJ0 hJ0_pos

private lemma boundary_subinterval_J_area_neg1_lower {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n))
    (hm0 : Tendsto (fun n => (so n).m) atTop (𝓝 0))
    (hnZ : Tendsto (fun n => (so n).n) atTop
      (𝓝 (Real.sqrt (wellZlim b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)))))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < Real.sqrt (wellZlim b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀))) :
    let c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
    Tendsto (fun n => ∫ z in a..b, z ^ (-(wellLienard c₀ s hs (p n) (hk n)).k) * ((so n).v_pos z + (so n).v_neg z))
      atTop (𝓝 (∫ z in a..b, z ^ (-2 : ℝ) * (2 * Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2))))) ∧
    ∀ᶠ n in atTop, ∫ z in a..b, z ^ (-(wellLienard c₀ s hs (p n) (hk n)).k) * ((so n).v_pos z + (so n).v_neg z) ≤
      J_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) (-1) := by
  dsimp only
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  obtain ⟨hnav_clim, _⟩ := wellParams_eq_clim (b₀ := b₀) hs hnot_pos
  set Z_lim := Real.sqrt (wellZlim b₀ c₀ s c_lim)
  obtain ⟨r₁, hr₁_pos, C_S, _, _, hCS_pos, _, _, hlim1⟩ := lem_limits hval hc0_eq hs hnot_pos zero_lt_one
  obtain ⟨hk_lim, _, _, hc_lim, _, _, _⟩ := normalParams_tendsto_components hp
  let lp : ℕ → LienardParams := fun n => wellLienard c₀ s hs (p n) (hk n)
  let F_n : ℕ → ℝ → ℝ := fun n z => z ^ (-(lp n).k) * ((so n).v_pos z + (so n).v_neg z)
  let F_lim : ℝ → ℝ := fun z => z ^ (-2 : ℝ) * (2 * Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2)))
  let M_bd : ℝ := (a ^ (-3 : ℝ) + 1) * (2 * C_S * b * Real.sqrt (2 + (1 + b ^ 3)))
  have hσ_le2 : ∀ᶠ n in atTop, (lp n).σ ≤ 2 := by
    by_cases hdist : s = -1 ∧ c₀ = 0
    · have hc_neg : ∀ n, (p n).c < 0 := fun n => lt_of_not_ge fun hge =>
        havail n ⟨hdist.1, Or.inr ⟨hdist.2, hge⟩⟩
      have hc_lim0 : Tendsto (fun n => (p n).c) atTop (𝓝 (0 : ℝ)) := by
        simpa [hdist.2] using hc_lim
      filter_upwards [hc_lim0 (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with n hn_c
      have hδ : (lp n).δ = Real.sqrt (-(p n).c) := if_pos ⟨hdist.1, hdist.2, hc_neg n⟩
      have hσ : (lp n).σ = -(p n).c := by
        rw [LienardParams.σ, hδ, Real.sq_sqrt (neg_pos.2 (hc_neg n)).le]
      have hlt : |(p n).c| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hn_c
      linarith [(abs_lt.1 hlt).1]
    · refine Eventually.of_forall fun n => ?_
      have hδ : (lp n).δ = 1 := if_neg fun h => hdist ⟨h.1, h.2.1⟩
      rw [LienardParams.σ, hδ]; norm_num
  have hgood_ev : ∀ᶠ n in atTop,
      ((so n).m < a ∧ b < (so n).n) ∧
      AEStronglyMeasurable (F_n n) (volume.restrict (Set.Ioc a b)) ∧
      (∀ z ∈ Set.Ioc a b, ‖F_n n z‖ ≤ M_bd) := by
    filter_upwards [hp (Metric.ball_mem_nhds _ hr₁_pos), hm0 (Iio_mem_nhds ha),
      hnZ (Ioi_mem_nhds hb), hσ_le2, hk_lim (Icc_mem_nhds (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3))]
      with n hn_r hma hbn hσ_n hk_n
    obtain ⟨hk', wr_lim, _, _, _, _, hprop⟩ := hlim1 (p n) hn_r (havail n)
    obtain ⟨hso_lim⟩ := (wellLienard c₀ s hs (p n) hk').exists_single_oval_of_well wr_lim (hΓ n) (hside n)
    have hbr := singleOval_branches_eq (so n) hso_lim
    obtain ⟨_, hv_bd, _, _, _, _, _⟩ := hprop (Γ n) (hΓ n) (hside n) hso_lim
    have hsub_ab : Set.Icc a b ⊆ Set.Icc (so n).m (so n).n := fun z hz => ⟨hma.le.trans hz.1, hz.2.trans hbn.le⟩
    have hcont : ContinuousOn (F_n n) (Set.Icc a b) :=
      (continuousOn_id.rpow_const fun (z : ℝ) (hz : z ∈ Set.Icc a b) => Or.inl (ha.trans_le hz.1).ne').mul
        (((so n).hv_pos_cont.add (so n).hv_neg_cont).mono hsub_ab)
    refine ⟨⟨hma, hbn⟩, (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (MeasureTheory.Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl), fun z hz => ?_⟩
    have hz_ab : z ∈ Set.Icc a b := ⟨hz.1.le, hz.2⟩
    have hz_mem : z ∈ Set.Icc (so n).m (so n).n := hsub_ab hz_ab
    have hz_lim : z ∈ Set.Icc hso_lim.m hso_lim.n := ⟨hbr.1 ▸ hz_mem.1, hbr.2.1 ▸ hz_mem.2⟩
    have hv12 := hv_bd z hz_lim
    have hvv := hbr.2.2 z hz_mem
    have hz_pos : 0 < z := ha.trans hz.1
    have hk_n_ge : 1 ≤ (lp n).k := hk_n.1
    have hk_n_le : (lp n).k ≤ 3 := hk_n.2
    have hσ_le : (lp n).σ ≤ 2 := hσ_n
    have hzk_neg : z ^ (-(lp n).k) ≤ a ^ (-3 : ℝ) + 1 := by
      rcases le_or_gt z 1 with hz1 | hz1
      · have h1 : z ^ (-(lp n).k) ≤ a ^ (-(lp n).k) :=
          Real.rpow_le_rpow_of_nonpos ha hz.1.le (by linarith [hk_n_ge])
        have h2 : a ^ (-(lp n).k) ≤ a ^ (-3 : ℝ) + 1 := by
          rcases le_or_gt a 1 with ha1 | ha1
          · have := Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith [hk_n_le] : -(3 : ℝ) ≤ -(lp n).k)
            linarith [this]
          · have := Real.rpow_le_one_of_one_le_of_nonpos ha1.le (by linarith [hk_n_ge] : -(lp n).k ≤ 0)
            linarith [this, Real.rpow_nonneg ha.le (-3 : ℝ)]
        exact h1.trans h2
      · have := Real.rpow_le_one_of_one_le_of_nonpos hz1.le (by linarith [hk_n_ge] : -(lp n).k ≤ 0)
        linarith [this, Real.rpow_nonneg ha.le (-3 : ℝ)]
    have hzk_pos : z ^ (lp n).k ≤ 1 + b ^ 3 := by
      rcases le_or_gt z 1 with hz1 | hz1
      · have h1 := Real.rpow_le_one hz_pos.le hz1 hk'.le
        have h2 : (0 : ℝ) ≤ b ^ 3 := pow_nonneg (ha.trans hab).le 3
        exact h1.trans (le_add_of_nonneg_right h2)
      · have h1 := Real.rpow_le_rpow_of_exponent_le hz1.le hk_n_le
        have h2 : z ^ (3 : ℝ) ≤ b ^ 3 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_left₀ hz_pos.le hz.2 3
        linarith [h1, h2]
    have hv_sum : (so n).v_pos z + (so n).v_neg z ≤ 2 * C_S * b * Real.sqrt (2 + (1 + b ^ 3)) := by
      have hrt : Real.sqrt ((lp n).σ + z ^ (lp n).k) ≤ Real.sqrt (2 + (1 + b ^ 3)) :=
        Real.sqrt_le_sqrt (by linarith [hσ_le, hzk_pos])
      have hCR : C_S * z * Real.sqrt ((lp n).σ + z ^ (lp n).k) ≤ C_S * b * Real.sqrt (2 + (1 + b ^ 3)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hz.2 hCS_pos.le) hrt (Real.sqrt_nonneg _)
          (mul_nonneg hCS_pos.le (ha.trans hab).le)
      rw [hvv.1, hvv.2]
      linarith [hv12.1, hv12.2, hCR]
    have hv_oo := (so n).hv_Ioo_pos z ⟨hma.trans hz.1, hz.2.trans_lt hbn⟩
    have hnn : 0 ≤ F_n n z := mul_nonneg (Real.rpow_nonneg hz_pos.le _) (by linarith [hv_oo.1, hv_oo.2])
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul hzk_neg hv_sum (by linarith [hv_oo.1, hv_oo.2])
      (add_nonneg (Real.rpow_nonneg ha.le _) zero_le_one)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hgood_ev
  have hpt : ∀ᵐ z ∂(volume.restrict (Set.Ioc a b)),
      Tendsto (fun m => F_n (m + N₀) z) atTop (𝓝 (F_lim z)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with z hz
    have hz_Ioo : z ∈ Set.Ioo 0 Z_lim := ⟨ha.trans hz.1, hz.2.trans_lt hb⟩
    obtain ⟨hv_p, hv_n⟩ := singleOval_v_sq_tendsto hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hm0 hnZ hz_Ioo
    have hk_t : Tendsto (fun n => z ^ (-(lp n).k)) atTop (𝓝 (z ^ (-2 : ℝ))) :=
      tendsto_const_nhds.rpow hk_lim.neg (Or.inl (ha.trans hz.1).ne')
    have hprod : Tendsto (fun n => z ^ (-(lp n).k) * ((so n).v_pos z + (so n).v_neg z)) atTop (𝓝 (F_lim z)) := by
      convert hk_t.mul (hv_p.add hv_n) using 2
      dsimp [F_lim]; ring
    exact hprod.comp (tendsto_add_atTop_nat N₀)
  have hbound_int : MeasureTheory.Integrable (fun _ : ℝ => M_bd) (volume.restrict (Set.Ioc a b)) :=
    (MeasureTheory.integrableOn_const (C := M_bd) (hs := measure_Ioc_lt_top.ne)).integrable
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => M_bd)
    (fun m => (hN₀ (m + N₀) (Nat.le_add_left N₀ m)).2.1)
    hbound_int
    (fun m => by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with z hz
      exact (hN₀ (m + N₀) (Nat.le_add_left N₀ m)).2.2 z hz)
    hpt
  simp_rw [← intervalIntegral.integral_of_le hab.le] at hdct
  refine ⟨(tendsto_add_atTop_iff_nat N₀).1 hdct, ?_⟩
  filter_upwards [hgood_ev] with n hn
  obtain ⟨⟨hma, hbn⟩, _, _⟩ := hn
  have hmn : (so n).m < (so n).n := (so n).hm_lt_e.trans (so n).he_lt_n
  have heq_neg1 : ∀ z : ℝ, z ^ ((lp n).k * ((-1 : ℤ) : ℝ)) = z ^ (-(lp n).k) := fun z => by
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one]
  have hint_pos : IntervalIntegrable (fun z => z ^ (-(lp n).k) * ((so n).v_pos z + (so n).v_neg z))
      MeasureTheory.volume (so n).m (so n).n :=
    ((continuousOn_id.rpow_const fun (z : ℝ) (hz : z ∈ Set.Icc (so n).m (so n).n) =>
      Or.inl ((so n).hm_pos.trans_le hz.1).ne').mul
      ((so n).hv_pos_cont.add (so n).hv_neg_cont)).intervalIntegrable_of_Icc hmn.le
  have hJ_eq : J_area (lp n) (wr n) (so n) (-1) = ∫ z in (so n).m..(so n).n, F_n n z := by
    dsimp [J_area, F_n]
    simp_rw [heq_neg1]
  rw [hJ_eq]
  have h1 : 0 ≤ ∫ z in (so n).m..a, F_n n z := by
    refine intervalIntegral.integral_nonneg hma.le fun z hz => ?_
    rcases eq_or_lt_of_le hz.1 with rfl | hmz
    · dsimp [F_n]; rw [(so n).hv_zero.1, (so n).hv_zero.2.2.1]; simp
    · have hzn : z < (so n).n := hz.2.trans_lt (hab.trans hbn)
      have hv := (so n).hv_Ioo_pos z ⟨hmz, hzn⟩
      exact mul_nonneg (Real.rpow_nonneg ((so n).hm_pos.trans hmz).le _) (by linarith [hv.1, hv.2])
  have h2 : 0 ≤ ∫ z in b..(so n).n, F_n n z := by
    refine intervalIntegral.integral_nonneg hbn.le fun z hz => ?_
    rcases eq_or_lt_of_le hz.2 with rfl | hzn
    · dsimp [F_n]; rw [(so n).hv_zero.2.1, (so n).hv_zero.2.2.2]; simp
    · have hmz : (so n).m < z := (hma.trans hab).trans_le hz.1
      have hv := (so n).hv_Ioo_pos z ⟨hmz, hzn⟩
      exact mul_nonneg (Real.rpow_nonneg ((so n).hm_pos.trans hmz).le _) (by linarith [hv.1, hv.2])
  have hma_i : IntervalIntegrable (F_n n) MeasureTheory.volume (so n).m a :=
    hint_pos.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.2 (Or.inl ⟨hma.le, (hab.trans hbn).le⟩)))
  have han_i : IntervalIntegrable (F_n n) MeasureTheory.volume a (so n).n :=
    hint_pos.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.2 (Or.inl ⟨hma.le, (hab.trans hbn).le⟩)) Set.right_mem_uIcc)
  have hab_i : IntervalIntegrable (F_n n) MeasureTheory.volume a b :=
    han_i.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.2 (Or.inl ⟨hab.le, hbn.le⟩)))
  have hbn_i : IntervalIntegrable (F_n n) MeasureTheory.volume b (so n).n :=
    han_i.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.2 (Or.inl ⟨hab.le, hbn.le⟩)) Set.right_mem_uIcc)
  have hs1 := intervalIntegral.integral_add_adjacent_intervals hma_i han_i
  have hs2 := intervalIntegral.integral_add_adjacent_intervals hab_i hbn_i
  linarith [h1, h2, hs1, hs2]

private lemma boundary_eta_area_fin_tendsto {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    (hfin : ¬ (s = -1 ∧ c₀ = 0))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n))
    (hm0 : Tendsto (fun n => (so n).m) atTop (𝓝 0))
    (hnZ : Tendsto (fun n => (so n).n) atTop
      (𝓝 (Real.sqrt (wellZlim b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀))))) :
    Tendsto (fun n => η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n)) atTop atTop := by
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  obtain ⟨hnav_clim, _⟩ := wellParams_eq_clim (b₀ := b₀) hs hnot_pos
  set Z_lim := Real.sqrt (wellZlim b₀ c₀ s c_lim)
  have hZ_pos : 0 < wellZlim b₀ c₀ s c_lim :=
    (well_limit_props hval hs hnav_clim).1.trans (well_limit_props hval hs hnav_clim).2.1
  have hZlim_pos : 0 < Z_lim := Real.sqrt_pos.2 hZ_pos
  have hJ0_tend := boundary_J_area_nonneg_tendsto hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hm0 hnZ (Or.inl rfl)
  have hJ0_pos : 0 < wellJ_bnd b₀ c₀ s c_lim 0 := (wellJ_bnd_tendsto hval hs hnav_clim).1
  have hcont_F : ContinuousAt (fun z => baseF (s * b₀) c₀ (z ^ 2)) 0 :=
    ((continuous_baseF (s * b₀) c₀).comp (continuous_pow 2)).continuousAt
  have hF0 : baseF (s * b₀) c₀ ((0 : ℝ) ^ 2) = 1 := by simp [baseF]
  have hF0_gt : (1 / 2 : ℝ) < baseF (s * b₀) c₀ ((0 : ℝ) ^ 2) := by
    rw [hF0]; norm_num
  have hnhds : ∀ᶠ z in 𝓝 (0 : ℝ), 1 / 2 < baseF (s * b₀) c₀ (z ^ 2) :=
    hcont_F.tendsto (Ioi_mem_nhds hF0_gt)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.mem_nhds_iff.1 hnhds
  let δ := min (δ₀ / 2) (Z_lim / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hZlim_pos)
  have hδ_lt_Z : δ < Z_lim := (min_le_right _ _).trans_lt (half_lt_self hZlim_pos)
  rw [tendsto_atTop]
  intro M
  let M' := max M 0 + 1
  let K_int := 2 * M' * wellJ_bnd b₀ c₀ s c_lim 0 + 1
  let z₀ := δ * Real.exp (-K_int / Real.sqrt 2)
  have hz₀_pos : 0 < z₀ := mul_pos hδ_pos (Real.exp_pos _)
  have hz₀_lt_δ : z₀ < δ := mul_lt_of_lt_one_right hδ_pos
    (Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (neg_lt_zero.2 (by positivity)) (Real.sqrt_pos.2 two_pos)))
  obtain ⟨ht_sub, hle_sub⟩ :=
    boundary_subinterval_J_area_neg1_lower hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hm0 hnZ
      hz₀_pos hz₀_lt_δ hδ_lt_Z
  have hlim_lo : K_int ≤ ∫ z in z₀..δ, z ^ (-2 : ℝ) * (2 * Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2))) := by
    have hV_lo : ∀ z ∈ Set.Icc z₀ δ,
        Real.sqrt 2 * z⁻¹ ≤ z ^ (-2 : ℝ) * (2 * Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2))) := by
      intro z hz
      have hz_pos : 0 < z := hz₀_pos.trans_le hz.1
      have hdist : dist z 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hz_pos]
        exact hz.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀_pos))
      have hFz : 1 / 2 < baseF (s * b₀) c₀ (z ^ 2) := hδ₀_ball hdist
      have hV_eq : -wellV0 b₀ c₀ s c_lim (z ^ 2) = z ^ 2 * baseF (s * b₀) c₀ (z ^ 2) := by
        rw [wellV0, if_neg (fun h => hfin ⟨h.1, h.2.1⟩)]; ring
      have hrt : z / Real.sqrt 2 ≤ Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2)) := by
        rw [hV_eq, Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz_pos.le]
        have : 1 / Real.sqrt 2 ≤ Real.sqrt (baseF (s * b₀) c₀ (z ^ 2)) := by
          rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one 2]
          exact Real.sqrt_le_sqrt hFz.le
        have hm := mul_le_mul_of_nonneg_left this hz_pos.le
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hm
      have hz_inv : z ^ (-2 : ℝ) = (z ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz_pos.le, Real.rpow_natCast]
      rw [hz_inv]
      have h2eq : (z ^ 2)⁻¹ * (2 * (z / Real.sqrt 2)) = Real.sqrt 2 * z⁻¹ := by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [hz_pos.ne', Real.sqrt_ne_zero'.2 two_pos]
        nlinarith [hsq2]
      calc Real.sqrt 2 * z⁻¹ = (z ^ 2)⁻¹ * (2 * (z / Real.sqrt 2)) := h2eq.symm
        _ ≤ (z ^ 2)⁻¹ * (2 * Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2))) := by
            gcongr
    have hi1 : IntervalIntegrable (fun z => Real.sqrt 2 * z⁻¹) volume z₀ δ :=
      (continuousOn_const.mul (continuousOn_inv₀.mono fun (z : ℝ) (hz : z ∈ Set.Icc z₀ δ) =>
        (hz₀_pos.trans_le hz.1).ne')).intervalIntegrable_of_Icc hz₀_lt_δ.le
    have hi2 : IntervalIntegrable (fun z => z ^ (-2 : ℝ) * (2 * Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2))))
        volume z₀ δ :=
      ((continuousOn_id.rpow_const fun (z : ℝ) (hz : z ∈ Set.Icc z₀ δ) =>
        Or.inl (hz₀_pos.trans_le hz.1).ne').mul
        (continuous_const.mul ((wellV0_cont b₀ c₀ s c_lim).comp (continuous_pow 2)).neg.sqrt).continuousOn).intervalIntegrable_of_Icc
        hz₀_lt_δ.le
    have hmono := intervalIntegral.integral_mono_on hz₀_lt_δ.le hi1 hi2 hV_lo
    have hlog : ∫ z in z₀..δ, Real.sqrt 2 * z⁻¹ = K_int := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hz₀_pos hδ_pos]
      have hdiv : δ / z₀ = Real.exp (K_int / Real.sqrt 2) := by
        dsimp [z₀]
        rw [div_mul_eq_div_div, div_self hδ_pos.ne', one_div, neg_div, Real.exp_neg, inv_inv]
      rw [hdiv, Real.log_exp]
      field_simp [(Real.sqrt_pos.2 two_pos).ne']
    linarith [hmono, hlog]
  have hsub_gt : ∀ᶠ n in atTop, K_int - 1 / 2 <
      ∫ z in z₀..δ, z ^ (-(wellLienard c₀ s hs (p n) (hk n)).k) * ((so n).v_pos z + (so n).v_neg z) :=
    (ht_sub (Ioi_mem_nhds (by linarith : K_int - 1 / 2 <
      ∫ z in z₀..δ, z ^ (-2 : ℝ) * (2 * Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2))))))
  have hJ0_bd : ∀ᶠ n in atTop, 0 < J_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) 0 ∧
      J_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) 0 < 2 * wellJ_bnd b₀ c₀ s c_lim 0 := by
    filter_upwards [hJ0_tend (Iio_mem_nhds (by linarith : wellJ_bnd b₀ c₀ s c_lim 0 < 2 * wellJ_bnd b₀ c₀ s c_lim 0))]
      with n hlt
    exact ⟨J_area_pos _ _ _ 0, hlt⟩
  filter_upwards [hsub_gt, hle_sub, hJ0_bd] with n h1 h2 ⟨hJ0_p, hJ0_u⟩
  have hJneg_gt : 2 * M' * wellJ_bnd b₀ c₀ s c_lim 0 <
      J_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) (-1) := by
    dsimp [K_int] at h1; linarith
  have hdiv : M' < η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) := by
    dsimp [η_area]
    rw [lt_div_iff₀ hJ0_p]
    have hM'_nn : 0 ≤ M' := by positivity
    nlinarith
  exact (le_max_left M 0 |>.trans (by linarith : max M 0 ≤ M')).trans hdiv.le

private lemma boundary_eta_area_dist_lower {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    (hdist : s = -1 ∧ c₀ = 0)
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n))
    (hm0 : Tendsto (fun n => (so n).m) atTop (𝓝 0))
    (hnZ : Tendsto (fun n => (so n).n) atTop
      (𝓝 (Real.sqrt (wellZlim b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀))))) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      4 / 3 - ε < η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) := by
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  obtain ⟨hnav_clim, _⟩ := wellParams_eq_clim (b₀ := b₀) hs hnot_pos
  have hclim_neg : c_lim < 0 := by simp [c_lim, hdist]
  have hdist' : s = -1 ∧ c₀ = 0 ∧ c_lim < 0 := ⟨hdist.1, hdist.2, hclim_neg⟩
  obtain ⟨hJ0_eq, _, _⟩ := well_distant_limits hval hs hnav_clim hdist'
  have hJ0_pos : 0 < wellJ_bnd b₀ c₀ s c_lim 0 := (wellJ_bnd_tendsto hval hs hnav_clim).1
  have hJ0_tend := boundary_J_area_nonneg_tendsto hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hm0 hnZ (Or.inl rfl)
  have hZ_eq : Real.sqrt (wellZlim b₀ c₀ s c_lim) = Real.sqrt 3 := by
    rw [wellZlim, if_pos hdist']
  have hfull_eq : ∫ z in (0 : ℝ)..Real.sqrt 3, 2 * Real.sqrt (1 - z ^ 2 / 3) =
      (4 / 3) * wellJ_bnd b₀ c₀ s c_lim 0 := by
    have hcov : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (2 * Real.sqrt (1 - (Real.sqrt 3 * Real.sin θ) ^ 2 / 3)) * (Real.sqrt 3 * Real.cos θ) =
        ∫ z in (0 : ℝ)..Real.sqrt 3, 2 * Real.sqrt (1 - z ^ 2 / 3) := by
      have h1 := intervalIntegral.integral_comp_mul_deriv'
        (a := 0) (b := Real.pi / 2)
        (f := fun θ => Real.sqrt 3 * Real.sin θ) (f' := fun θ => Real.sqrt 3 * Real.cos θ)
        (g := fun z => 2 * Real.sqrt (1 - z ^ 2 / 3))
        (fun θ _ => (Real.hasDerivAt_sin θ).const_mul (Real.sqrt 3))
        (continuous_const.mul Real.continuous_cos).continuousOn
        (continuous_const.mul (continuous_const.sub ((continuous_pow 2).div_const 3)).sqrt).continuousOn
      simpa using h1
    have htrig : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (2 * Real.sqrt (1 - (Real.sqrt 3 * Real.sin θ) ^ 2 / 3)) * (Real.sqrt 3 * Real.cos θ) =
        Real.sqrt 3 * Real.pi / 2 := by
      have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (2 * Real.sqrt (1 - (Real.sqrt 3 * Real.sin θ) ^ 2 / 3)) * (Real.sqrt 3 * Real.cos θ) =
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt 3 * (1 + Real.cos (2 * θ)) := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
        have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
        have h1 : 1 - (Real.sqrt 3 * Real.sin θ) ^ 2 / 3 = Real.cos θ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith [Real.sin_sq_add_cos_sq θ]
        rw [h1, Real.sqrt_sq hcos_nn]
        have hcsq : 2 * Real.cos θ ^ 2 = 1 + Real.cos (2 * θ) := by
          rw [Real.cos_two_mul]; ring
        calc 2 * Real.cos θ * (Real.sqrt 3 * Real.cos θ)
            = Real.sqrt 3 * (2 * Real.cos θ ^ 2) := by ring
          _ = Real.sqrt 3 * (1 + Real.cos (2 * θ)) := by rw [hcsq]
      rw [hcongr]
      have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun t => Real.sqrt 3 * (t + Real.sin (2 * t) / 2))
            (Real.sqrt 3 * (1 + Real.cos (2 * θ))) θ := fun θ _ => by
        have h2 := ((Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).div_const 2
        have h3 := ((hasDerivAt_id θ).add h2).const_mul (Real.sqrt 3)
        exact h3.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _)]
      rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, mul_zero, Real.sin_zero]; ring
    rw [← hcov, htrig, hJ0_eq]; ring
  intro ε hε
  let ε' := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε one_pos
  let δ := min (Real.sqrt 3 / 8) (ε' * wellJ_bnd b₀ c₀ s c_lim 0 / 32)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt : δ < Real.sqrt 3 - δ := by
    have : δ ≤ Real.sqrt 3 / 8 := min_le_left _ _
    linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
  have hsub_lt : Real.sqrt 3 - δ < Real.sqrt (wellZlim b₀ c₀ s c_lim) := by
    rw [hZ_eq]; linarith
  obtain ⟨ht_sub, hle_sub⟩ :=
    boundary_subinterval_J_area_neg1_lower hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hm0 hnZ
      hδ_pos hδ_lt hsub_lt
  have hlim_eq_int : ∫ z in δ..(Real.sqrt 3 - δ), z ^ (-2 : ℝ) * (2 * Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2))) =
      ∫ z in δ..(Real.sqrt 3 - δ), 2 * Real.sqrt (1 - z ^ 2 / 3) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le hδ_lt.le] at hz
    have hz_pos : 0 < z := hδ_pos.trans_le hz.1
    have hV : -wellV0 b₀ c₀ s c_lim (z ^ 2) = z ^ 4 * (1 - z ^ 2 / 3) := by
      rw [wellV0, if_pos hdist']; ring
    rw [hV, Real.sqrt_mul (by positivity), show Real.sqrt (z ^ 4) = z ^ 2 by
      rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg z)]]
    have hz_inv : z ^ (-2 : ℝ) = (z ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz_pos.le, Real.rpow_natCast]
    rw [hz_inv]; field_simp [hz_pos.ne']
  have hcont_g : Continuous (fun z : ℝ => 2 * Real.sqrt (1 - z ^ 2 / 3)) :=
    continuous_const.mul (continuous_const.sub ((continuous_pow 2).div_const 3)).sqrt
  have hi_0d : IntervalIntegrable (fun z => 2 * Real.sqrt (1 - z ^ 2 / 3)) volume 0 δ :=
    hcont_g.intervalIntegrable _ _
  have hi_dn : IntervalIntegrable (fun z => 2 * Real.sqrt (1 - z ^ 2 / 3)) volume δ (Real.sqrt 3 - δ) :=
    hcont_g.intervalIntegrable _ _
  have hi_n3 : IntervalIntegrable (fun z => 2 * Real.sqrt (1 - z ^ 2 / 3)) volume (Real.sqrt 3 - δ) (Real.sqrt 3) :=
    hcont_g.intervalIntegrable _ _
  have hs1 := intervalIntegral.integral_add_adjacent_intervals hi_0d (hi_dn.trans hi_n3)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals hi_dn hi_n3
  have hbd_fn : ∀ z : ℝ, 2 * Real.sqrt (1 - z ^ 2 / 3) ≤ 2 := fun z => by
    have : Real.sqrt (1 - z ^ 2 / 3) ≤ 1 := Real.sqrt_le_one.2 (by linarith [sq_nonneg z])
    linarith
  have hbd1 : ∫ z in (0 : ℝ)..δ, 2 * Real.sqrt (1 - z ^ 2 / 3) ≤ 2 * δ := by
    calc ∫ z in (0 : ℝ)..δ, 2 * Real.sqrt (1 - z ^ 2 / 3)
        ≤ ∫ _ in (0 : ℝ)..δ, (2 : ℝ) := intervalIntegral.integral_mono_on hδ_pos.le hi_0d
          intervalIntegrable_const fun z _ => hbd_fn z
      _ = 2 * δ := by simp; ring
  have hbd2 : ∫ z in (Real.sqrt 3 - δ)..Real.sqrt 3, 2 * Real.sqrt (1 - z ^ 2 / 3) ≤ 2 * δ := by
    calc ∫ z in (Real.sqrt 3 - δ)..Real.sqrt 3, 2 * Real.sqrt (1 - z ^ 2 / 3)
        ≤ ∫ _ in (Real.sqrt 3 - δ)..Real.sqrt 3, (2 : ℝ) := intervalIntegral.integral_mono_on
          (by linarith : Real.sqrt 3 - δ ≤ Real.sqrt 3) hi_n3
          intervalIntegrable_const fun z _ => hbd_fn z
      _ = 2 * δ := by simp; ring
  have hlim_gt : (4 / 3 - ε' / 4) * wellJ_bnd b₀ c₀ s c_lim 0 <
      ∫ z in δ..(Real.sqrt 3 - δ), z ^ (-2 : ℝ) * (2 * Real.sqrt (-wellV0 b₀ c₀ s c_lim (z ^ 2))) := by
    rw [hlim_eq_int]
    have h4δ : 4 * δ < ε' * wellJ_bnd b₀ c₀ s c_lim 0 / 4 := by
      have : δ ≤ ε' * wellJ_bnd b₀ c₀ s c_lim 0 / 32 := min_le_right _ _
      have hw_pos : 0 < ε' * wellJ_bnd b₀ c₀ s c_lim 0 := mul_pos hε'_pos hJ0_pos
      linarith
    have hrew : (4 / 3 - ε' / 4) * wellJ_bnd b₀ c₀ s c_lim 0 =
        (4 / 3) * wellJ_bnd b₀ c₀ s c_lim 0 - ε' * wellJ_bnd b₀ c₀ s c_lim 0 / 4 := by ring
    rw [hrew]
    linarith [hs1, hs2, hbd1, hbd2, hfull_eq, h4δ]
  have hsub_ev := ht_sub (Ioi_mem_nhds hlim_gt)
  let t₀ := ε' / 4 * wellJ_bnd b₀ c₀ s c_lim 0
  have ht₀_pos : 0 < t₀ := by positivity
  have hJ0_ev : ∀ᶠ n in atTop, 0 < J_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) 0 ∧
      J_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) 0 <
        (1 + ε' / 4) * wellJ_bnd b₀ c₀ s c_lim 0 := by
    filter_upwards [hJ0_tend (Iio_mem_nhds (by nlinarith : wellJ_bnd b₀ c₀ s c_lim 0 < (1 + ε' / 4) * wellJ_bnd b₀ c₀ s c_lim 0))]
      with n hlt
    exact ⟨J_area_pos _ _ _ 0, hlt⟩
  filter_upwards [hsub_ev, hle_sub, hJ0_ev] with n h1 h2 ⟨hJ0_p, hJ0_u⟩
  have hJneg_gt : (4 / 3 - ε' / 4) * wellJ_bnd b₀ c₀ s c_lim 0 <
      J_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) (-1) := h1.trans_le h2
  have hratio : (4 / 3 - ε' / 4) / (1 + ε' / 4) < η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) := by
    dsimp [η_area]
    rw [lt_div_iff₀ hJ0_p]
    have hcoeff_nn : 0 ≤ (4 / 3 - ε' / 4) / (1 + ε' / 4) :=
      div_nonneg (by linarith [min_le_right ε 1]) (by positivity)
    calc ((4 / 3 - ε' / 4) / (1 + ε' / 4)) * J_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) 0
        ≤ ((4 / 3 - ε' / 4) / (1 + ε' / 4)) * ((1 + ε' / 4) * wellJ_bnd b₀ c₀ s c_lim 0) :=
          mul_le_mul_of_nonneg_left hJ0_u.le hcoeff_nn
      _ = (4 / 3 - ε' / 4) * wellJ_bnd b₀ c₀ s c_lim 0 := by field_simp [(by positivity : 1 + ε' / 4 ≠ 0)]
      _ < J_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) (-1) := hJneg_gt
  have halg : 4 / 3 - ε ≤ (4 / 3 - ε' / 4) / (1 + ε' / 4) := by
    have hε'_le : ε' ≤ ε := min_le_left _ _
    have hε'_le1 : ε' ≤ 1 := min_le_right _ _
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ε']
  exact halg.trans_lt hratio

theorem boundary_area_limits {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n))
    (hm0 : Tendsto (fun n => (so n).m) atTop (𝓝 0)) :
    let c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
    Tendsto (fun n => (so n).n) atTop (𝓝 (Real.sqrt (wellZlim b₀ c₀ s c_lim))) ∧
    Tendsto (fun n => J_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) 0) atTop
      (𝓝 (wellJ_bnd b₀ c₀ s c_lim 0)) ∧
    Tendsto (fun n => J_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) 1) atTop
      (𝓝 (wellJ_bnd b₀ c₀ s c_lim 1)) ∧
    Tendsto (fun n => ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n)) atTop
      (𝓝 (wellXiBnd b₀ c₀ s c_lim)) ∧
    (¬ (s = -1 ∧ c₀ = 0) →
      Tendsto (fun n => η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n)) atTop atTop) ∧
    (s = -1 ∧ c₀ = 0 → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      4 / 3 - ε < η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n)) := by
  have hnZ := boundary_right_turn_tendsto hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hm0
  exact ⟨hnZ,
    boundary_J_area_nonneg_tendsto hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hm0 hnZ (Or.inl rfl),
    boundary_J_area_nonneg_tendsto hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hm0 hnZ (Or.inr rfl),
    boundary_xi_area_tendsto hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hm0 hnZ,
    fun hfin => boundary_eta_area_fin_tendsto hval hc0_eq hs hnot_pos hfin hp havail hk hΓ hside so hm0 hnZ,
    fun hdist => boundary_eta_area_dist_lower hval hc0_eq hs hnot_pos hdist hp havail hk hΓ hside so hm0 hnZ⟩

theorem lem_one_two_below {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n))
    (hm0 : Tendsto (fun n => (so n).m) atTop (𝓝 0))
    {μ : ℕ → ℝ} (hμ_ne : ∀ n, μ n ≠ 0)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w₀))
    (hw_ne : w₀.1 ≠ 0 ∨ w₀.2.1 ≠ 0 ∨ w₀.2.2 ≠ 0)
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2)
    (S : Finset ℝ) (mult : ℝ → ℕ)
    (hS_mem : ∀ h ∈ S, h ∈ Set.Ico (wellHctr b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)) 0)
    (hw_pos : ∀ h ∈ S, 1 ≤ mult h ∧
      ∀ j < mult h, iteratedDeriv j (mRatio b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)
        w₀.1 w₀.2.1 w₀.2.2) h = 0)
    (hsum : 2 ≤ ∑ h ∈ S, min 3 (mult h)) : False := by
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  obtain ⟨hnav_clim, _⟩ := wellParams_eq_clim (b₀ := b₀) hs hnot_pos
  obtain ⟨hwC_ne, _, hdist_pos⟩ := m_lin_pos_at_bnd_of_two_zeros hval hs hnav_clim hw_ne S mult hS_mem hw_pos hsum
  obtain ⟨_, _, _, hxi_t, heta_fin, heta_dist⟩ :=
    boundary_area_limits hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hm0
  have hwA_t : Tendsto (fun n => (w n).1) atTop (𝓝 w₀.1) := (continuous_fst.tendsto w₀).comp hw
  have hwB_t : Tendsto (fun n => (w n).2.1) atTop (𝓝 w₀.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto w₀).comp hw
  have hwC_t : Tendsto (fun n => (w n).2.2) atTop (𝓝 w₀.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto w₀).comp hw
  have hwC_ev : ∀ᶠ n in atTop, (w n).2.2 ≠ 0 := hwC_t (isOpen_ne.mem_nhds hwC_ne)
  have hbal_div : ∀ᶠ n in atTop,
      (w n).1 / (w n).2.2 + ((w n).2.1 / (w n).2.2) * ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) +
        η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) = 0 := by
    filter_upwards [hwC_ev] with n hwnC
    have hbal := (area_balance (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n)).2
    rw [hA n, hB n, hC n] at hbal
    have hbal' : (w n).1 + (w n).2.1 * ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) +
        (w n).2.2 * η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) = 0 := by
      have hmul : μ n * ((w n).1 + (w n).2.1 * ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) +
          (w n).2.2 * η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n)) = 0 := by linarith
      exact (mul_eq_zero.1 hmul).resolve_left (hμ_ne n)
    field_simp [hwnC]; linarith
  have hlin_t : Tendsto (fun n => (w n).1 / (w n).2.2 + ((w n).2.1 / (w n).2.2) *
      ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n)) atTop
      (𝓝 (w₀.1 / w₀.2.2 + (w₀.2.1 / w₀.2.2) * wellXiBnd b₀ c₀ s c_lim)) :=
    (hwA_t.div hwC_t hwC_ne).add ((hwB_t.div hwC_t hwC_ne).mul hxi_t)
  by_cases hdist : s = -1 ∧ c₀ = 0
  · have hc_neg : c_lim < 0 := by simp [c_lim, hdist]
    have hpos := hdist_pos ⟨hdist.1, hdist.2, hc_neg⟩
    set c_pos := (w₀.1 + w₀.2.1 * (3 / 2) + w₀.2.2 * (4 / 3)) / w₀.2.2
    have hxi_eq : wellXiBnd b₀ c₀ s c_lim = 3 / 2 :=
      (well_distant_limits hval hs hnav_clim ⟨hdist.1, hdist.2, hc_neg⟩).2.1
    rw [hxi_eq] at hlin_t
    have hsum_eq : w₀.1 / w₀.2.2 + (w₀.2.1 / w₀.2.2) * (3 / 2) = c_pos - 4 / 3 := by
      dsimp [c_pos]; field_simp [hwC_ne]; ring
    rw [hsum_eq] at hlin_t
    have h1 : ∀ᶠ n in atTop, c_pos - 4 / 3 - c_pos / 4 < (w n).1 / (w n).2.2 + ((w n).2.1 / (w n).2.2) *
        ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) :=
      hlin_t (Ioi_mem_nhds (by linarith : c_pos - 4 / 3 - c_pos / 4 < c_pos - 4 / 3))
    have h2 := heta_dist hdist (c_pos / 4) (by positivity)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h1.and (h2.and hbal_div))
    obtain ⟨hn1, hn2, hbal⟩ := hN N le_rfl
    linarith
  · have heta_top := heta_fin hdist
    have h1 : ∀ᶠ n in atTop, (w₀.1 / w₀.2.2 + (w₀.2.1 / w₀.2.2) * wellXiBnd b₀ c₀ s c_lim) - 1 <
        (w n).1 / (w n).2.2 + ((w n).2.1 / (w n).2.2) * ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) :=
      hlin_t (Ioi_mem_nhds (sub_one_lt _))
    have h2 : ∀ᶠ n in atTop, 2 - (w₀.1 / w₀.2.2 + (w₀.2.1 / w₀.2.2) * wellXiBnd b₀ c₀ s c_lim) ≤
        η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) :=
      tendsto_atTop.1 heta_top (2 - (w₀.1 / w₀.2.2 + (w₀.2.1 / w₀.2.2) * wellXiBnd b₀ c₀ s c_lim))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h1.and (h2.and hbal_div))
    obtain ⟨hn1, hn2, hbal⟩ := hN N le_rfl
    linarith

theorem lem_one_BC_nonpos {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    {Γ : ℕ → Set (ℝ × ℝ)}
    (hΓ : ∀ n, IsPeriodicOrbit (normalField (p n)) (Γ n))
    (hside : ∀ n, ∀ q ∈ Γ n, 0 < s * q.1)
    (so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n))
    (hm0 : Tendsto (fun n => (so n).m) atTop (𝓝 0))
    {μ : ℕ → ℝ} (hμ_ne : ∀ n, μ n ≠ 0)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w₀))
    (hwne : w₀.2.1 ≠ 0 ∨ w₀.2.2 ≠ 0)
    (hBC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B * (wellLienard c₀ s hs (p n) (hk n)).C ≤ 0)
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2)
    {h₀ : ℝ} (hh₀ : h₀ ∈ Set.Ico (wellHctr b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)) 0)
    (hm0_eq : mRatio b₀ c₀ s (if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀) w₀.1 w₀.2.1 w₀.2.2 h₀ = 0) :
    False := by
  set c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  obtain ⟨hnav_clim, _⟩ := wellParams_eq_clim (b₀ := b₀) hs hnot_pos
  obtain ⟨_, _, _, hxi_t, heta_fin, heta_dist⟩ :=
    boundary_area_limits hval hc0_eq hs hnot_pos hp havail hk hΓ hside so hm0
  have hwA_t : Tendsto (fun n => (w n).1) atTop (𝓝 w₀.1) := (continuous_fst.tendsto w₀).comp hw
  have hwB_t : Tendsto (fun n => (w n).2.1) atTop (𝓝 w₀.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto w₀).comp hw
  have hwC_t : Tendsto (fun n => (w n).2.2) atTop (𝓝 w₀.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto w₀).comp hw
  have hwBC_n : ∀ n, (w n).2.1 * (w n).2.2 ≤ 0 := fun n => by
    have h1 := hBC n
    rw [hB n, hC n] at h1
    have h2 : (μ n) ^ 2 * ((w n).2.1 * (w n).2.2) ≤ 0 := by linarith [h1]
    rcases le_or_gt ((w n).2.1 * (w n).2.2) 0 with hle | hgt
    · exact hle
    · exfalso
      have : 0 < (μ n) ^ 2 * ((w n).2.1 * (w n).2.2) := mul_pos (sq_pos_of_ne_zero (hμ_ne n)) hgt
      linarith [h2]
  have hwBC_0 : w₀.2.1 * w₀.2.2 ≤ 0 := le_of_tendsto (hwB_t.mul hwC_t) (Eventually.of_forall hwBC_n)
  have hbal_w : ∀ n, (w n).1 + (w n).2.1 * ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) +
      (w n).2.2 * η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) = 0 := fun n => by
    have hbal := (area_balance (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n)).2
    rw [hA n, hB n, hC n] at hbal
    have hmul : μ n * ((w n).1 + (w n).2.1 * ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) +
        (w n).2.2 * η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n)) = 0 := by linarith
    exact (mul_eq_zero.1 hmul).resolve_left (hμ_ne n)
  have hxi_lt := (wellJ_bnd_tendsto hval hs hnav_clim).2.2.2.2.2 h₀ hh₀
  by_cases hC_ne : w₀.2.2 = 0
  · have hB_ne : w₀.2.1 ≠ 0 := by rcases hwne with h | h; exact h; exact absurd hC_ne h
    have hsum_ineq : (0 < w₀.2.1 → 0 ≤ w₀.1 + w₀.2.1 * wellXiBnd b₀ c₀ s c_lim) ∧
        (w₀.2.1 < 0 → w₀.1 + w₀.2.1 * wellXiBnd b₀ c₀ s c_lim ≤ 0) := by
      refine ⟨fun hBp => ?_, fun hBn => ?_⟩
      · have hle : ∀ᶠ n in atTop, 0 ≤ (w n).1 + (w n).2.1 *
            ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) := by
          filter_upwards [hwB_t (Ioi_mem_nhds hBp)] with n hwnB
          have hwnC : (w n).2.2 ≤ 0 := nonpos_of_mul_nonpos_right (hwBC_n n) hwnB
          have heta_pos : 0 < η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) :=
            div_pos (J_area_pos _ _ _ (-1)) (J_area_pos _ _ _ 0)
          have hmul : (w n).2.2 * η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hwnC heta_pos.le
          linarith [hbal_w n]
        exact ge_of_tendsto (hwA_t.add (hwB_t.mul hxi_t)) hle
      · have hge : ∀ᶠ n in atTop, (w n).1 + (w n).2.1 *
            ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) ≤ 0 := by
          filter_upwards [hwB_t (Iio_mem_nhds hBn)] with n hwnB
          have hwnC : 0 ≤ (w n).2.2 := nonneg_of_mul_nonpos_right (hwBC_n n) hwnB
          have heta_pos : 0 < η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) :=
            div_pos (J_area_pos _ _ _ (-1)) (J_area_pos _ _ _ 0)
          have hmul : 0 ≤ (w n).2.2 * η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) :=
            mul_nonneg hwnC heta_pos.le
          linarith [hbal_w n]
        exact le_of_tendsto (hwA_t.add (hwB_t.mul hxi_t)) hge
    dsimp [mRatio] at hm0_eq
    rw [hC_ne, zero_mul, add_zero] at hm0_eq
    rcases lt_or_gt_of_ne hB_ne with hBn | hBp
    · have h1 := hsum_ineq.2 hBn
      have hdiff : w₀.2.1 * (wellXiBnd b₀ c₀ s c_lim - wellXi b₀ c₀ s c_lim h₀) ≤ 0 := by linarith
      have : 0 < w₀.2.1 * (wellXiBnd b₀ c₀ s c_lim - wellXi b₀ c₀ s c_lim h₀) :=
        mul_pos_of_neg_of_neg hBn (sub_neg.2 hxi_lt)
      linarith
    · have h1 := hsum_ineq.1 hBp
      have hdiff : 0 ≤ w₀.2.1 * (wellXiBnd b₀ c₀ s c_lim - wellXi b₀ c₀ s c_lim h₀) := by linarith
      have : w₀.2.1 * (wellXiBnd b₀ c₀ s c_lim - wellXi b₀ c₀ s c_lim h₀) < 0 :=
        mul_neg_of_pos_of_neg hBp (sub_neg.2 hxi_lt)
      linarith
  · have hwC_ev : ∀ᶠ n in atTop, (w n).2.2 ≠ 0 := hwC_t (isOpen_ne.mem_nhds hC_ne)
    have hbal_div : ∀ᶠ n in atTop,
        (w n).1 / (w n).2.2 + ((w n).2.1 / (w n).2.2) * ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) +
          η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) = 0 := by
      filter_upwards [hwC_ev] with n hwnC
      have := hbal_w n
      field_simp [hwnC]; linarith
    have hlin_t : Tendsto (fun n => (w n).1 / (w n).2.2 + ((w n).2.1 / (w n).2.2) *
        ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n)) atTop
        (𝓝 (w₀.1 / w₀.2.2 + (w₀.2.1 / w₀.2.2) * wellXiBnd b₀ c₀ s c_lim)) :=
      (hwA_t.div hwC_t hC_ne).add ((hwB_t.div hwC_t hC_ne).mul hxi_t)
    by_cases hdist : s = -1 ∧ c₀ = 0
    · have hc_neg : c_lim < 0 := by simp [c_lim, hdist]
      have hdist_lim := well_distant_limits hval hs hnav_clim ⟨hdist.1, hdist.2, hc_neg⟩
      have hxi_eq : wellXiBnd b₀ c₀ s c_lim = 3 / 2 := hdist_lim.2.1
      have heta_lt : wellEta b₀ c₀ s c_lim h₀ < 4 / 3 := by
        have hmid_lt : h₀ / 2 ∈ Set.Ioo h₀ 0 := ⟨by linarith [hh₀.2], by linarith [hh₀.2]⟩
        have hstrict := (wellEta_strictMonoOn hval hs hnav_clim) hh₀ ⟨(hh₀.1.trans_lt hmid_lt.1).le, hmid_lt.2⟩ hmid_lt.1
        have hle_lim : wellEta b₀ c₀ s c_lim (h₀ / 2) ≤ 4 / 3 := by
          refine ge_of_tendsto hdist_lim.2.2 ?_
          filter_upwards [Ioo_mem_nhdsLT hmid_lt.2] with h hh
          exact (wellEta_strictMonoOn hval hs hnav_clim).monotoneOn
            ⟨(hh₀.1.trans_lt hmid_lt.1).le, hmid_lt.2⟩ ⟨(hh₀.1.trans_lt (hmid_lt.1.trans hh.1)).le, hh.2⟩ hh.1.le
        exact hstrict.trans_le hle_lim
      set c_pos := w₀.1 / w₀.2.2 + (w₀.2.1 / w₀.2.2) * (3 / 2) + 4 / 3
      have hpos : 0 < c_pos := by
        have hm_div : w₀.1 / w₀.2.2 + (w₀.2.1 / w₀.2.2) * wellEta b₀ c₀ s c_lim h₀ * 0 =
            w₀.1 / w₀.2.2 := by ring
        have hratio_zero : w₀.1 / w₀.2.2 + (w₀.2.1 / w₀.2.2) * wellXi b₀ c₀ s c_lim h₀ +
            wellEta b₀ c₀ s c_lim h₀ = 0 := by
          dsimp [mRatio] at hm0_eq; field_simp [hC_ne]; linarith
        have hdiff : c_pos = (w₀.2.1 / w₀.2.2) * (3 / 2 - wellXi b₀ c₀ s c_lim h₀) +
            (4 / 3 - wellEta b₀ c₀ s c_lim h₀) := by dsimp [c_pos]; linarith [hratio_zero]
        have hBC_div : w₀.2.1 / w₀.2.2 ≤ 0 := by
          rw [div_eq_mul_inv]
          rcases mul_nonpos_iff.1 hwBC_0 with ⟨hB, hC⟩ | ⟨hB, hC⟩
          · exact mul_nonpos_of_nonneg_of_nonpos hB (inv_nonpos.2 hC)
          · exact mul_nonpos_of_nonpos_of_nonneg hB (inv_nonneg.2 hC)
        have ht1 : 0 ≤ (w₀.2.1 / w₀.2.2) * (3 / 2 - wellXi b₀ c₀ s c_lim h₀) :=
          mul_nonneg_of_nonpos_of_nonpos hBC_div (by linarith [hxi_lt, hxi_eq])
        linarith [hdiff, ht1, heta_lt]
      rw [hxi_eq] at hlin_t
      have hsum_eq : w₀.1 / w₀.2.2 + (w₀.2.1 / w₀.2.2) * (3 / 2) = c_pos - 4 / 3 := by
        dsimp [c_pos]; ring
      rw [hsum_eq] at hlin_t
      have h1 : ∀ᶠ n in atTop, c_pos - 4 / 3 - c_pos / 4 < (w n).1 / (w n).2.2 + ((w n).2.1 / (w n).2.2) *
          ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) :=
        hlin_t (Ioi_mem_nhds (by linarith : c_pos - 4 / 3 - c_pos / 4 < c_pos - 4 / 3))
      have h2 := heta_dist hdist (c_pos / 4) (by positivity)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h1.and (h2.and hbal_div))
      obtain ⟨hn1, hn2, hbal⟩ := hN N le_rfl
      linarith
    · have heta_top := heta_fin hdist
      have h1 : ∀ᶠ n in atTop, (w₀.1 / w₀.2.2 + (w₀.2.1 / w₀.2.2) * wellXiBnd b₀ c₀ s c_lim) - 1 <
          (w n).1 / (w n).2.2 + ((w n).2.1 / (w n).2.2) * ξ_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) :=
        hlin_t (Ioi_mem_nhds (sub_one_lt _))
      have h2 : ∀ᶠ n in atTop, 2 - (w₀.1 / w₀.2.2 + (w₀.2.1 / w₀.2.2) * wellXiBnd b₀ c₀ s c_lim) ≤
          η_area (wellLienard c₀ s hs (p n) (hk n)) (wr n) (so n) :=
        tendsto_atTop.1 heta_top (2 - (w₀.1 / w₀.2.2 + (w₀.2.1 / w₀.2.2) * wellXiBnd b₀ c₀ s c_lim))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h1.and (h2.and hbal_div))
      obtain ⟨hn1, hn2, hbal⟩ := hN N le_rfl
      linarith

end AreaBalance

end TwoSaddlePairs
