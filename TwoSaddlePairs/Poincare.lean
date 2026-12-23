module

public import TwoSaddlePairs.Defs
public import TwoSaddlePairs.Flow
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

@[expose] public section

/-!
# Poincaré First-Return Maps, Multiplicity, and Floquet Multipliers

This module proves the local and analytic return-map infrastructure needed above
`Defs.lean` and `Flow.lean`:
- smooth local flow upgrade `ContDiffOn ℝ (⊤ : ℕ∞)` on open neighborhoods;
- existence and smooth parameter dependence of `IsFirstReturnMap`;
- Taylor / `isLittleO` characterization of `returnMultiplicity` and section
  independence of `deriv P 0` and `returnMultiplicity P`;
- Poincaré's formula `floquetMultiplier X Γ = Real.exp (∫ t in 0..T₀, X.div (γ t))`;
- equivalence between `IsLimitCycle` and isolated fixed points of a return map;
- repeated Rolle's theorem with multiplicity and adjacent-root opposite stability.
-/

namespace TwoSaddlePairs

open scoped Topology Interval Nat NNReal
open Filter Set

/-! ## Section 1: 2D linear algebra, invertible 1D maps, and smooth local flows -/

/-- Determinant of a linear map composed with two vectors. -/
lemma det2_map_eq_det2_mul (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (u v : ℝ × ℝ) :
    det2 (A u) (A v) = det2 (A (1, 0)) (A (0, 1)) * det2 u v := by
  have hu : u = u.1 • (1, 0) + u.2 • (0, 1) := by ext <;> simp
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hu, hv]
  simp only [map_add, map_smul, det2_apply, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Helper avoiding `whnf` blowup when composing `QuadField.eval` continuity. -/
lemma continuousAt_quadField_eval_comp {α : Type*} [TopologicalSpace α]
    {f : α → QuadField} {g : α → ℝ × ℝ} {a : α}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x => (f x).eval (g x)) a :=
  (contDiff_quadField_eval.continuous.continuousAt (x := (f a, g a))).comp
    (f := fun x => (f x, g x)) (g := fun p : QuadField × (ℝ × ℝ) => p.1.eval p.2) (hf.prodMk hg)

/-- A nonzero continuous linear map `ℝ →L[ℝ] ℝ` is invertible. -/
lemma isInvertible_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  let invL : ℝ →L[ℝ] ℝ := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have h1 : invL.comp L = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    calc invL (L x) = (L 1)⁻¹ * L (x • (1 : ℝ)) := by simp [invL]
      _ = (L 1)⁻¹ * (x * L 1) := by rw [L.map_smul, smul_eq_mul]
      _ = x := by field_simp [hL]
  have h2 : L.comp invL = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    calc L (invL x) = L (((L 1)⁻¹ * x) • (1 : ℝ)) := by simp [invL, smul_eq_mul]
      _ = ((L 1)⁻¹ * x) * L 1 := by rw [L.map_smul, smul_eq_mul]
      _ = x := by field_simp [hL]
  exact ContinuousLinearMap.IsInvertible.of_inverse h2 h1

/-- `n.1 ^ 2 + n.2 ^ 2 > 0` whenever `det2 v n ≠ 0`. -/
lemma sq_add_sq_pos_of_det2_ne_zero {v n : ℝ × ℝ} (h : det2 v n ≠ 0) :
    0 < n.1 ^ 2 + n.2 ^ 2 := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp [det2_apply] at h
  rcases lt_or_gt_of_ne (fun (h0 : n.1 ^ 2 + n.2 ^ 2 = 0) => by
    have : n.1 = 0 ∧ n.2 = 0 :=
      ⟨sq_eq_zero_iff.1 (by linarith [sq_nonneg n.1, sq_nonneg n.2]),
       sq_eq_zero_iff.1 (by linarith [sq_nonneg n.1, sq_nonneg n.2])⟩
    exact hn (Prod.ext this.1 this.2)) with hlt | hgt
  · linarith [sq_nonneg n.1, sq_nonneg n.2, hlt]
  · exact hgt

/-- Vector reconstruction on the line `{p₀ + s • n}` from `det2 (w - p₀) n = 0`. -/
lemma eq_add_smul_of_det2_sub_eq_zero {p₀ n w : ℝ × ℝ} (hn : n ≠ 0)
    (hdet : det2 (w - p₀) n = 0) :
    w = p₀ + ((n.1 * (w.1 - p₀.1) + n.2 * (w.2 - p₀.2)) / (n.1 ^ 2 + n.2 ^ 2)) • n := by
  have hden : n.1 ^ 2 + n.2 ^ 2 ≠ 0 := by
    intro h0
    have : n.1 = 0 ∧ n.2 = 0 :=
      ⟨sq_eq_zero_iff.1 (by linarith [sq_nonneg n.1, sq_nonneg n.2]),
       sq_eq_zero_iff.1 (by linarith [sq_nonneg n.1, sq_nonneg n.2])⟩
    exact hn (Prod.ext this.1 this.2)
  have hdet' : (w.1 - p₀.1) * n.2 = (w.2 - p₀.2) * n.1 := by
    simpa [det2_apply, sub_eq_zero] using hdet
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp [hden]
    linear_combination n.2 * hdet'
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp [hden]
    linear_combination -n.1 * hdet'

/-- Upgrade `QuadFlow` to `ContDiffOn ℝ (⊤ : ℕ∞)` on a fixed open neighborhood `Ioo a' b' ×ˢ U_X ×ˢ U_x`. -/
lemma quadFlow_contDiffOn_open {X₀ : QuadField} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {x₀ : ℝ × ℝ} {u₀ : ℝ → ℝ × ℝ} (qf : QuadFlow a b X₀ x₀ u₀)
    {a' b' : ℝ} (ha' : a < a') (ha'0 : a' < 0) (hb'0 : 0 < b') (hb' : b' < b) :
    ∃ UX : Set QuadField, IsOpen UX ∧ X₀ ∈ UX ∧
    ∃ Ux : Set (ℝ × ℝ), IsOpen Ux ∧ x₀ ∈ Ux ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × QuadField × (ℝ × ℝ) => qf.flow q.2 q.1)
      (Set.Ioo a' b' ×ˢ (UX ×ˢ Ux)) ∧
    (∀ p ∈ UX ×ˢ Ux, qf.flow p 0 = p.2) ∧
    (∀ p ∈ UX ×ˢ Ux, ∀ t ∈ Set.Ioo a b, HasDerivAt (qf.flow p) (p.1.eval (qf.flow p t)) t) := by
  obtain ⟨S₁, hS₁, h_imp⟩ := Filter.eventually_iff_exists_mem.1 (qf.flow_zero.and qf.flow_hasDerivAt)
  rcases mem_nhds_prod_iff.1 hS₁ with ⟨SX, hSX, Sx, hSx, hrect⟩
  rcases mem_nhds_iff.1 hSX with ⟨UX, hUX_sub, hUX_open, hUX_mem⟩
  rcases mem_nhds_iff.1 hSx with ⟨Ux, hUx_sub, hUx_open, hUx_mem⟩
  refine ⟨UX, hUX_open, hUX_mem, Ux, hUx_open, hUx_mem, ?_, ?_, ?_⟩
  · rw [(isOpen_Ioo.prod (hUX_open.prod hUx_open)).contDiffOn_iff]
    rintro ⟨t₁, X₁, x₁⟩ ⟨ht₁, hX₁, hx₁⟩
    have hmem_S₁ : (X₁, x₁) ∈ S₁ := hrect ⟨hUX_sub hX₁, hUx_sub hx₁⟩
    obtain ⟨h0_p, hode_p⟩ := h_imp (X₁, x₁) hmem_S₁
    have hode_Icc : ∀ t ∈ Set.Icc a' b',
        HasDerivAt (qf.flow (X₁, x₁)) (X₁.eval (qf.flow (X₁, x₁) t)) t := fun t ht =>
      hode_p t ⟨ha'.trans_le ht.1, ht.2.trans_lt hb'⟩
    obtain ⟨qf₁⟩ := exists_quadFlow ha'0 hb'0 h0_p hode_Icc
    have hev : (fun q : ℝ × QuadField × (ℝ × ℝ) => qf.flow q.2 q.1) =ᶠ[𝓝 (t₁, X₁, x₁)]
        (fun q : ℝ × QuadField × (ℝ × ℝ) => qf₁.flow q.2 q.1) := by
      have hW_mem : Set.Ioo a' b' ×ˢ (UX ×ˢ Ux) ∈ 𝓝 (t₁, X₁, x₁) :=
        (isOpen_Ioo.prod (hUX_open.prod hUx_open)).mem_nhds ⟨ht₁, hX₁, hx₁⟩
      have h1 : ∀ᶠ q : ℝ × QuadField × (ℝ × ℝ) in 𝓝 (t₁, X₁, x₁), q.1 ∈ Set.Ioo a' b' ∧ q.2 ∈ UX ×ˢ Ux :=
        hW_mem
      have h2 : ∀ᶠ q : ℝ × QuadField × (ℝ × ℝ) in 𝓝 (t₁, X₁, x₁),
          qf₁.flow q.2 0 = q.2.2 ∧
          ∀ t ∈ Set.Ioo a' b', HasDerivAt (qf₁.flow q.2) (q.2.1.eval (qf₁.flow q.2 t)) t :=
        (continuousAt_snd (p := (t₁, (X₁, x₁)))).tendsto.eventually (qf₁.flow_zero.and qf₁.flow_hasDerivAt)
      filter_upwards [h1, h2] with ⟨t, X, x⟩ ⟨ht_Ioo, hX_mem, hx_mem⟩ ⟨h1_0, h1_ode⟩
      have h_mem' : (X, x) ∈ S₁ := hrect ⟨hUX_sub hX_mem, hUx_sub hx_mem⟩
      obtain ⟨h0_0, h0_ode⟩ := h_imp (X, x) h_mem'
      refine quadField_ode_unique (X := X) isPreconnected_Ioo (⟨ha'0, hb'0⟩ : (0 : ℝ) ∈ Set.Ioo a' b')
        (fun s hs => (h0_ode s ⟨ha'.trans hs.1, hs.2.trans hb'⟩).hasDerivWithinAt)
        (fun s hs => (h1_ode s hs).hasDerivWithinAt)
        (by rw [h0_0, h1_0]) t ht_Ioo
    exact (qf₁.flow_joint_contDiffAt t₁ ht₁).congr_of_eventuallyEq hev
  · intro p hp
    exact (h_imp p (hrect ⟨hUX_sub hp.1, hUx_sub hp.2⟩)).1
  · intro p hp
    exact (h_imp p (hrect ⟨hUX_sub hp.1, hUx_sub hp.2⟩)).2

/-- Derivative of `t ↦ det2 (f t - p₀) n` at `t` when `HasDerivAt f v t`. -/
lemma hasDerivAt_det2_sub {f : ℝ → ℝ × ℝ} {v p₀ n : ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f v t) :
    HasDerivAt (fun r => det2 (f r - p₀) n) (det2 v n) t := by
  have hf1 : HasDerivAt (fun r => (f r).1 - p₀.1) v.1 t :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf).sub_const p₀.1
  have hf2 : HasDerivAt (fun r => (f r).2 - p₀.2) v.2 t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf).sub_const p₀.2
  convert (hf1.mul_const n.2).sub (hf2.mul_const n.1) using 1
  · funext r; rfl
  · simp [det2_apply]

/-- Tube-neighborhood lemma: nonzero continuous function on `{X₀} × {0} × [a, b]` stays nonzero
on a small rectangle `ball X₀ δX × Ioo (-δs) δs × Icc a b`. -/
lemma compact_Icc_tube_ne_zero {F : (QuadField × ℝ) × ℝ → ℝ}
    {X₀ : QuadField} {a b : ℝ} (hab : a ≤ b)
    (hcont : ∀ t ∈ Set.Icc a b, ContinuousAt F ((X₀, 0), t))
    (hne : ∀ t ∈ Set.Icc a b, F ((X₀, 0), t) ≠ 0) :
    ∃ δX > 0, ∃ δs > 0, ∀ X ∈ Metric.ball X₀ δX, ∀ s ∈ Set.Ioo (-δs) δs,
      ∀ t ∈ Set.Icc a b, F ((X, s), t) ≠ 0 := by
  have hcov : ∀ t : Set.Icc a b, ∃ rX > 0, ∃ rs > 0, ∃ rt > 0,
      ∀ X ∈ Metric.ball X₀ rX, ∀ s ∈ Set.Ioo (-rs) rs, ∀ t' ∈ Metric.ball (t : ℝ) rt,
        F ((X, s), t') ≠ 0 := by
    intro t
    have h0 : 0 < |F ((X₀, 0), t)| / 2 := half_pos (abs_pos.2 (hne t t.2))
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := Metric.continuousAt_iff.1 (hcont t t.2) (|F ((X₀, 0), t)| / 2) h0
    refine ⟨δ, hδ_pos, δ, hδ_pos, δ, hδ_pos, fun X hX s hs t' ht' heq => ?_⟩
    have hmem_U : dist ((X, s), (t' : ℝ)) ((X₀, 0), (t : ℝ)) < δ := by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_lt (max_lt (Metric.mem_ball.1 hX) (by simpa [Real.dist_eq, abs_lt] using hs))
        (Metric.mem_ball.1 ht')
    have hd := hδ_bound hmem_U
    rw [heq, Real.dist_eq, zero_sub, abs_neg] at hd
    linarith [abs_nonneg (F ((X₀, 0), t))]
  choose rX hrX rs hrs rt hrt hprop using hcov
  obtain ⟨fin, hfin⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Set.Icc a b => Metric.ball (t : ℝ) (rt t))
    (fun _ => Metric.isOpen_ball)
    (fun t ht => Set.mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hrt ⟨t, ht⟩)⟩)
  have hfin_ne : fin.Nonempty := by
    obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.1 (hfin (left_mem_Icc.2 hab))
    exact ⟨t, ht⟩
  refine ⟨fin.inf' hfin_ne rX, ?_, fin.inf' hfin_ne rs, ?_, fun X hX s hs t ht => ?_⟩
  · change 0 < fin.inf' hfin_ne rX
    rw [Finset.lt_inf'_iff]; intro i _; exact hrX i
  · change 0 < fin.inf' hfin_ne rs
    rw [Finset.lt_inf'_iff]; intro i _; exact hrs i
  · obtain ⟨i, hi_mem, hi_ball⟩ := Set.mem_iUnion₂.1 (hfin ht)
    exact hprop i X ((Metric.mem_ball.1 hX).trans_le (Finset.inf'_le rX hi_mem))
      s ⟨by linarith [Finset.inf'_le rs hi_mem, hs.1],
         hs.2.trans_le (Finset.inf'_le rs hi_mem)⟩
      t hi_ball

/-- Uniform distance tube lemma over a compact time interval `[a, b]`. -/
lemma compact_Icc_tube_dist {F : (QuadField × ℝ) × ℝ → ℝ × ℝ}
    {X₀ : QuadField} {a b : ℝ} (hab : a ≤ b)
    (hcont : ∀ t ∈ Set.Icc a b, ContinuousAt F ((X₀, 0), t))
    {η : ℝ} (hη : 0 < η) :
    ∃ δX > 0, ∃ δs > 0, ∀ X ∈ Metric.ball X₀ δX, ∀ s ∈ Set.Ioo (-δs) δs,
      ∀ t ∈ Set.Icc a b, dist (F ((X, s), t)) (F ((X₀, 0), t)) < η := by
  have hcov : ∀ t : Set.Icc a b, ∃ rX > 0, ∃ rs > 0, ∃ rt > 0,
      ∀ X ∈ Metric.ball X₀ rX, ∀ s ∈ Set.Ioo (-rs) rs, ∀ t' ∈ Metric.ball (t : ℝ) rt,
        dist (F ((X, s), t')) (F ((X₀, 0), t)) < η / 2 := by
    intro t
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := Metric.continuousAt_iff.1 (hcont t t.2) (η / 2) (half_pos hη)
    refine ⟨δ, hδ_pos, δ, hδ_pos, δ, hδ_pos, fun X hX s hs t' ht' => ?_⟩
    have hmem_U : dist ((X, s), (t' : ℝ)) ((X₀, 0), (t : ℝ)) < δ := by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_lt (max_lt (Metric.mem_ball.1 hX) (by simpa [Real.dist_eq, abs_lt] using hs))
        (Metric.mem_ball.1 ht')
    exact hδ_bound hmem_U
  choose rX hrX rs hrs rt hrt hprop using hcov
  obtain ⟨fin, hfin⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Set.Icc a b => Metric.ball (t : ℝ) (rt t))
    (fun _ => Metric.isOpen_ball)
    (fun t ht => Set.mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hrt ⟨t, ht⟩)⟩)
  have hfin_ne : fin.Nonempty := by
    obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.1 (hfin (left_mem_Icc.2 hab))
    exact ⟨t, ht⟩
  refine ⟨fin.inf' hfin_ne rX, ?_, fin.inf' hfin_ne rs, ?_, fun X hX s hs t ht => ?_⟩
  · change 0 < fin.inf' hfin_ne rX
    rw [Finset.lt_inf'_iff]; intro i _; exact hrX i
  · change 0 < fin.inf' hfin_ne rs
    rw [Finset.lt_inf'_iff]; intro i _; exact hrs i
  · obtain ⟨i, hi_mem, hi_ball⟩ := Set.mem_iUnion₂.1 (hfin ht)
    have hX_i : X ∈ Metric.ball X₀ (rX i) :=
      (Metric.mem_ball.1 hX).trans_le (Finset.inf'_le rX hi_mem)
    have hs_i : s ∈ Set.Ioo (-(rs i)) (rs i) :=
      ⟨by linarith [Finset.inf'_le rs hi_mem, hs.1], hs.2.trans_le (Finset.inf'_le rs hi_mem)⟩
    have h1 := hprop i X hX_i s hs_i t hi_ball
    have h2 := hprop i X₀ (Metric.mem_ball_self (hrX i)) 0
      ⟨neg_lt_zero.2 (hrs i), hrs i⟩ t hi_ball
    exact (dist_triangle_right _ _ _).trans_lt (by linarith)

set_option maxHeartbeats 1000000 in
/-- Smooth parametric existence of Poincaré return time `τ (X, s)` and return map `P (X, s)`
around a minimal periodic orbit `(Γ, γ, T₀)` at `p₀ = γ 0` with transverse section `p₀ + s • n`. -/
theorem exists_parametric_firstReturnMap {X₀ : QuadField} {Γ : Set (ℝ × ℝ)}
    {p₀ n : ℝ × ℝ} {T₀ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ₀ : γ 0 = p₀)
    (hmin : IsMinimalPeriodParam X₀ Γ γ T₀)
    (htrans : det2 (X₀.eval p₀) n ≠ 0) :
    ∃ (δ_X δ : ℝ) (P τ : QuadField × ℝ → ℝ),
      0 < δ_X ∧ 0 < δ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) P (Metric.ball X₀ δ_X ×ˢ Set.Ioo (-δ) δ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) τ (Metric.ball X₀ δ_X ×ˢ Set.Ioo (-δ) δ) ∧
      P (X₀, 0) = 0 ∧ τ (X₀, 0) = T₀ ∧
      ∀ X ∈ Metric.ball X₀ δ_X, ∀ s ∈ Set.Ioo (-δ) δ, ∃ γ_s : ℝ → ℝ × ℝ,
        (∀ t ∈ Set.Icc 0 (τ (X, s)), HasDerivAt γ_s (X.eval (γ_s t)) t) ∧
        γ_s 0 = p₀ + s • n ∧
        γ_s (τ (X, s)) = p₀ + P (X, s) • n ∧
        0 < τ (X, s) ∧
        ∀ t ∈ Set.Ioo 0 (τ (X, s)), γ_s t ∉ (fun u => p₀ + u • n) '' Set.Ioo (-δ) δ := by
  have hT₀ : 0 < T₀ := hmin.1
  have hode_γ : ∀ t, HasDerivAt γ (X₀.eval (γ t)) t := hmin.2.1
  have hper_γ : ∀ t, γ (t + T₀) = γ t := hmin.2.2.1
  have hno_earlier_γ : ∀ t ∈ Set.Ioo 0 T₀, γ t ≠ p₀ := by
    intro t ht heq
    have hshift : ∀ r, γ (r + t) = γ r := quadField_ode_unique_univ
      (fun r => (hode_γ (r + t)).comp_add_const r t)
      hode_γ (by rw [zero_add, heq, hγ₀])
    linarith [hmin.2.2.2.2.2 t ht.1 hshift, ht.2]
  have hn_ne : n ≠ 0 := by rintro rfl; simp [det2_apply] at htrans
  have hn2_pos : 0 < n.1 ^ 2 + n.2 ^ 2 := sq_add_sq_pos_of_det2_ne_zero htrans
  obtain ⟨qf⟩ := exists_quadFlow (X₀ := X₀) (a := -1) (b := T₀ + 1) (by linarith) (by linarith)
    hγ₀ (fun t _ => hode_γ t)
  obtain ⟨UX, hUX_open, hUX_mem, Ux, hUx_open, hUx_mem, hflow_cdOn, hflow_0, hflow_ode⟩ :=
    quadFlow_contDiffOn_open (by linarith : (-1 : ℝ) < 0) (by linarith : (0 : ℝ) < T₀ + 1) qf
      (a' := -(1 / 2)) (b' := T₀ + 1 / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  let Ψ : (QuadField × ℝ) × ℝ → ℝ :=
    fun q => det2 (qf.flow (q.1.1, p₀ + q.1.2 • n) q.2 - p₀) n
  have hopen_flow : IsOpen (Set.Ioo (-(1 / 2)) (T₀ + 1 / 2) ×ˢ (UX ×ˢ Ux)) :=
    isOpen_Ioo.prod (hUX_open.prod hUx_open)
  have hΨ_cd_on : ∀ q : (QuadField × ℝ) × ℝ,
      q.2 ∈ Set.Ioo (-(1 / 2)) (T₀ + 1 / 2) → q.1.1 ∈ UX → p₀ + q.1.2 • n ∈ Ux →
      ContDiffAt ℝ (⊤ : ℕ∞) Ψ q := by
    intro ⟨⟨X, s⟩, t⟩ ht hX hx
    have hsub_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (QuadField × ℝ) × ℝ =>
        (q.2, q.1.1, p₀ + q.1.2 • n)) ((X, s), t) := by fun_prop
    have hfl_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ × QuadField × (ℝ × ℝ) => qf.flow r.2 r.1)
        (t, X, p₀ + s • n) :=
      hflow_cdOn.contDiffAt (hopen_flow.mem_nhds ⟨ht, hX, hx⟩)
    have hcomp := hfl_at.comp ((X, s), t) hsub_cd
    have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (QuadField × ℝ) × ℝ =>
        (qf.flow (q.1.1, p₀ + q.1.2 • n) q.2).1) ((X, s), t) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt.comp _ hcomp
    have hc2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (QuadField × ℝ) × ℝ =>
        (qf.flow (q.1.1, p₀ + q.1.2 • n) q.2).2) ((X, s), t) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt.comp _ hcomp
    have hdiff1 := ((hc1.sub (contDiffAt_const (c := p₀.1))).mul (contDiffAt_const (c := n.2))).sub
      ((hc2.sub (contDiffAt_const (c := p₀.2))).mul (contDiffAt_const (c := n.1)))
    simpa [Ψ, det2_apply] using hdiff1
  have hΨ_cd₀ : ContDiffAt ℝ (⊤ : ℕ∞) Ψ ((X₀, 0), T₀) :=
    hΨ_cd_on ((X₀, 0), T₀) ⟨by linarith, by linarith⟩ hUX_mem (by simpa using hUx_mem)
  have hΨ_0 : Ψ ((X₀, 0), T₀) = 0 := by
    dsimp [Ψ]
    rw [zero_smul, add_zero, qf.flow_self T₀ ⟨by linarith, by linarith⟩]
    have hγT₀ : γ T₀ = p₀ := by simpa [hγ₀] using hper_γ 0
    rw [hγT₀]; simp [det2_apply]
  have hΨ_t_deriv : ∀ (X : QuadField) (s t : ℝ),
      X ∈ UX → p₀ + s • n ∈ Ux → t ∈ Set.Ioo (-(1 : ℝ)) (T₀ + 1) →
      HasDerivAt (fun r => Ψ ((X, s), r))
        (det2 (X.eval (qf.flow (X, p₀ + s • n) t)) n) t := fun X s t hX hx ht =>
    hasDerivAt_det2_sub (hflow_ode (X, p₀ + s • n) ⟨hX, hx⟩ t ht)
  have hΨ_inr_apply_one : ∀ (X : QuadField) (s t : ℝ),
      ContDiffAt ℝ (⊤ : ℕ∞) Ψ ((X, s), t) →
      X ∈ UX → p₀ + s • n ∈ Ux → t ∈ Set.Ioo (-(1 : ℝ)) (T₀ + 1) →
      (fderiv ℝ Ψ ((X, s), t) ∘L ContinuousLinearMap.inr ℝ (QuadField × ℝ) ℝ) 1 =
        det2 (X.eval (qf.flow (X, p₀ + s • n) t)) n := by
    intro X s t hcd hX hx ht
    have hfd_Ψ := (hcd.differentiableAt (by simp)).hasFDerivAt
    have hinr : HasFDerivAt (fun r : ℝ => ((X, s), r))
        (ContinuousLinearMap.inr ℝ (QuadField × ℝ) ℝ) t :=
      ((hasFDerivAt_const (X, s) t).prodMk (hasFDerivAt_id t)).congr_fderiv
        (ContinuousLinearMap.ext fun w => by simp)
    exact ((hfd_Ψ.comp t hinr).hasDerivAt).unique (hΨ_t_deriv X s t hX hx ht)
  have hInv₀ : (fderiv ℝ Ψ ((X₀, 0), T₀) ∘L ContinuousLinearMap.inr ℝ (QuadField × ℝ) ℝ).IsInvertible := by
    apply isInvertible_of_apply_one_ne_zero
    rw [hΨ_inr_apply_one X₀ 0 T₀ hΨ_cd₀ hUX_mem (by simpa using hUx_mem) ⟨by linarith, by linarith⟩]
    rw [zero_smul, add_zero, qf.flow_self T₀ ⟨by linarith, by linarith⟩]
    have hγT₀ : γ T₀ = p₀ := by simpa [hγ₀] using hper_γ 0
    rwa [hγT₀]
  have hpn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let τ : QuadField × ℝ → ℝ := hΨ_cd₀.implicitFunction hpn hInv₀
  have hτ_cd₀ : ContDiffAt ℝ (⊤ : ℕ∞) τ (X₀, 0) := hΨ_cd₀.contDiffAt_implicitFunction hpn hInv₀
  have hτ_0 : τ (X₀, 0) = T₀ := hΨ_cd₀.implicitFunction_apply_self hpn hInv₀
  have hτ_imp : ∀ᶠ q in 𝓝 (X₀, (0 : ℝ)), Ψ (q, τ q) = Ψ ((X₀, 0), T₀) :=
    hΨ_cd₀.eventually_apply_implicitFunction hpn hInv₀
  have hτ_cont_nbhd : ∀ᶠ q in 𝓝 (X₀, (0 : ℝ)), ContinuousAt τ q := by
    obtain ⟨Uτ, hUτ, hUτ_cd⟩ := (hτ_cd₀.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn le_rfl (by simp)
    rcases mem_nhds_iff.1 hUτ with ⟨Vτ, hVτ_sub, hVτ_open, hVτ_mem⟩
    refine Filter.eventually_of_mem (hVτ_open.mem_nhds hVτ_mem) fun q hq =>
      hUτ_cd.continuousOn.continuousAt (mem_nhds_iff.2 ⟨Vτ, hVτ_sub, hVτ_open, hq⟩)
  -- Local continuity of `flow_det` and `∂_t Ψ`
  let F_flow : (QuadField × ℝ) × ℝ → ℝ × ℝ := fun q => qf.flow (q.1.1, p₀ + q.1.2 • n) q.2
  let G_det : (QuadField × ℝ) × ℝ → ℝ := fun q => det2 (q.1.1.eval (F_flow q)) n
  have hF_flow_cont : ∀ t ∈ Set.Ioo (-(1 / 2)) (T₀ + 1 / 2), ContinuousAt F_flow ((X₀, 0), t) := by
    intro t ht
    let G_fl : ℝ × QuadField × (ℝ × ℝ) → ℝ × ℝ := fun r => qf.flow r.2 r.1
    let g_fl : (QuadField × ℝ) × ℝ → ℝ × QuadField × (ℝ × ℝ) := fun q => (q.2, q.1.1, p₀ + q.1.2 • n)
    have hfl_at : ContDiffAt ℝ (⊤ : ℕ∞) G_fl (t, X₀, p₀ + (0 : ℝ) • n) :=
      hflow_cdOn.contDiffAt (hopen_flow.mem_nhds ⟨ht, hUX_mem, by simpa using hUx_mem⟩)
    have hsub : ContinuousAt g_fl ((X₀, 0), t) := by fun_prop
    exact hfl_at.continuousAt.comp (f := g_fl) (g := G_fl) hsub
  have hG_det_cont : ∀ t ∈ Set.Ioo (-(1 / 2)) (T₀ + 1 / 2), ContinuousAt G_det ((X₀, 0), t) := by
    intro t ht
    have hev : ContinuousAt (fun q : (QuadField × ℝ) × ℝ => q.1.1.eval (F_flow q)) ((X₀, 0), t) :=
      continuousAt_quadField_eval_comp (continuousAt_fst.comp continuousAt_fst) (hF_flow_cont t ht)
    have hc1 : ContinuousAt (fun q => (q.1.1.eval (F_flow q)).1) ((X₀, 0), t) :=
      continuousAt_fst.comp hev
    have hc2 : ContinuousAt (fun q => (q.1.1.eval (F_flow q)).2) ((X₀, 0), t) :=
      continuousAt_snd.comp hev
    exact (hc1.mul continuousAt_const).sub (hc2.mul continuousAt_const)
  -- Choose `ε ∈ (0, min (T₀ / 3) (1 / 4))` where `G_det (X₀, 0, t) ≠ 0` on `[0, ε]` and `[T₀ - ε, T₀ + ε]`
  have hG0_ne : G_det ((X₀, 0), 0) ≠ 0 := by
    dsimp [G_det, F_flow]
    rw [zero_smul, add_zero, qf.flow_self 0 ⟨by linarith, by linarith⟩, hγ₀]
    exact htrans
  have hGT_ne : G_det ((X₀, 0), T₀) ≠ 0 := by
    dsimp [G_det, F_flow]
    rw [zero_smul, add_zero, qf.flow_self T₀ ⟨by linarith, by linarith⟩]
    have hγT₀ : γ T₀ = p₀ := by simpa [hγ₀] using hper_γ 0
    rwa [hγT₀]
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.mem_nhds_iff.1
    ((hG_det_cont 0 ⟨by linarith, by linarith⟩).eventually_ne hG0_ne)
  obtain ⟨εT, hεT_pos, hεT⟩ := Metric.mem_nhds_iff.1
    ((hG_det_cont T₀ ⟨by linarith, by linarith⟩).eventually_ne hGT_ne)
  let ε : ℝ := min (min (T₀ / 3) (1 / 4)) (min (ε₀ / 2) (εT / 2))
  have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by norm_num)) (lt_min (half_pos hε₀_pos) (half_pos hεT_pos))
  have hε_T₀ : ε ≤ T₀ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_14 : ε ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hG_0_Icc : ∀ t ∈ Set.Icc 0 ε, G_det ((X₀, 0), t) ≠ 0 := by
    intro t ht
    have hlt_ε₀ : t < ε₀ :=
      ht.2.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε₀_pos))
    have hdist : dist ((X₀, (0 : ℝ)), t) ((X₀, (0 : ℝ)), (0 : ℝ)) < ε₀ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hε₀_pos (by simpa [Real.dist_eq, abs_of_nonneg ht.1] using hlt_ε₀)
    exact hε₀ (Metric.mem_ball.mpr hdist)
  have hG_T_Icc : ∀ t ∈ Set.Icc (T₀ - ε) (T₀ + ε), G_det ((X₀, 0), t) ≠ 0 := by
    intro t ht
    have hlt_εT : |t - T₀| < εT := by
      rw [abs_lt]
      have hεT_half : ε < εT :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hεT_pos)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdist : dist ((X₀, (0 : ℝ)), t) ((X₀, (0 : ℝ)), T₀) < εT := by
      rw [Prod.dist_eq, dist_self]
      simpa [Real.dist_eq, max_eq_right (abs_nonneg (t - T₀))] using hlt_εT
    exact hεT (Metric.mem_ball.mpr hdist)
  obtain ⟨δX1, hδX1, δs1, hδs1, htube1⟩ :=
    compact_Icc_tube_ne_zero hε_pos.le
      (fun t ht => hG_det_cont t ⟨by linarith [ht.1], by linarith [ht.2]⟩) hG_0_Icc
  obtain ⟨δX2, hδX2, δs2, hδs2, htube2⟩ :=
    compact_Icc_tube_ne_zero (by linarith : T₀ - ε ≤ T₀ + ε)
      (fun t ht => hG_det_cont t ⟨by linarith [ht.1], by linarith [ht.2]⟩) hG_T_Icc
  -- Compact clearance on `[ε, T₀ - ε]`
  have hmid_le : ε ≤ T₀ - ε := by linarith
  have hdist_cont : ContinuousOn (fun t => dist (γ t) p₀) (Set.Icc ε (T₀ - ε)) :=
    ((continuous_iff_continuousAt.2 fun t => (hode_γ t).continuousAt).dist continuous_const).continuousOn
  obtain ⟨t_m, ht_m_mem, ht_m_min⟩ := isCompact_Icc.exists_isMinOn ⟨ε, le_rfl, hmid_le⟩ hdist_cont
  have hd₁_pos : 0 < dist (γ t_m) p₀ := dist_pos.2 (hno_earlier_γ t_m ⟨hε_pos.trans_le ht_m_mem.1, by linarith [ht_m_mem.2]⟩)
  set d₁ : ℝ := dist (γ t_m) p₀
  obtain ⟨δX3, hδX3, δs3, hδs3, htube3⟩ :=
    compact_Icc_tube_dist hmid_le
      (fun t ht => hF_flow_cont t ⟨by linarith [ht.1], by linarith [ht.2]⟩) (half_pos hd₁_pos)
  -- Neighborhood where `X ∈ UX`, `p₀ + s • n ∈ Ux`, `Ψ(q, τ q) = 0`, `ContinuousAt τ q`, `|τ q - T₀| < ε / 2`
  have hUX_ball : ∃ δX4 > 0, Metric.ball X₀ δX4 ⊆ UX := Metric.mem_nhds_iff.1 (hUX_open.mem_nhds hUX_mem)
  obtain ⟨δX4, hδX4, hUX_sub⟩ := hUX_ball
  have hUx_ball : ∃ δs4 : ℝ, 0 < δs4 ∧ ∀ s ∈ Set.Ioo (-δs4) δs4, p₀ + s • n ∈ Ux := by
    have hc : ContinuousAt (fun s : ℝ => p₀ + s • n) 0 := by fun_prop
    obtain ⟨δs4, hδs4, hsub⟩ := Metric.mem_nhds_iff.1 (hc (by simpa using hUx_open.mem_nhds hUx_mem))
    refine ⟨δs4, hδs4, fun s hs => hsub ?_⟩
    simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hs
  obtain ⟨δs4, hδs4, hUx_sub⟩ := hUx_ball
  have hq_nhds : ∀ᶠ q in 𝓝 (X₀, (0 : ℝ)),
      Ψ (q, τ q) = 0 ∧ ContinuousAt τ q ∧ |τ q - T₀| < ε / 2 := by
    have hτ_ball : ∀ᶠ q in 𝓝 (X₀, (0 : ℝ)), |τ q - T₀| < ε / 2 := by
      have h1 : ∀ᶠ q in 𝓝 (X₀, (0 : ℝ)), τ q ∈ Metric.ball T₀ (ε / 2) :=
        hτ_cd₀.continuousAt (hτ_0 ▸ Metric.ball_mem_nhds T₀ (half_pos hε_pos))
      filter_upwards [h1] with q hq
      simpa [Metric.mem_ball, Real.dist_eq] using hq
    filter_upwards [hτ_imp, hτ_cont_nbhd, hτ_ball] with q hq1 hq2 hq3
    exact ⟨hq1.trans hΨ_0, hq2, hq3⟩
  obtain ⟨W_q, hW_q_mem, hW_q_prop⟩ := Filter.eventually_iff_exists_mem.1 hq_nhds
  rcases mem_nhds_prod_iff.1 hW_q_mem with ⟨SX5, hSX5, Ss5, hSs5, hrect5⟩
  obtain ⟨δX5, hδX5, hSX5_sub⟩ := Metric.mem_nhds_iff.1 hSX5
  obtain ⟨δs5, hδs5, hSs5_sub⟩ := Metric.mem_nhds_iff.1 hSs5
  let δ_X : ℝ := min (min δX1 δX2) (min δX3 (min δX4 δX5))
  let δ : ℝ := min (min δs1 δs2) (min δs3 (min (min δs4 δs5) (d₁ / (2 * (‖n‖ + 1)))))
  have hδ_X_pos : 0 < δ_X := lt_min (lt_min hδX1 hδX2) (lt_min hδX3 (lt_min hδX4 hδX5))
  have hδ_pos : 0 < δ := lt_min (lt_min hδs1 hδs2)
    (lt_min hδs3 (lt_min (lt_min hδs4 hδs5) (div_pos hd₁_pos (by positivity))))
  let P : QuadField × ℝ → ℝ := fun q =>
    (n.1 * ((qf.flow (q.1, p₀ + q.2 • n) (τ q)).1 - p₀.1) +
     n.2 * ((qf.flow (q.1, p₀ + q.2 • n) (τ q)).2 - p₀.2)) / (n.1 ^ 2 + n.2 ^ 2)
  have hq_in : ∀ X ∈ Metric.ball X₀ δ_X, ∀ s ∈ Set.Ioo (-δ) δ,
      X ∈ Metric.ball X₀ δX1 ∧ X ∈ Metric.ball X₀ δX2 ∧ X ∈ Metric.ball X₀ δX3 ∧
      X ∈ UX ∧ X ∈ Metric.ball X₀ δX5 ∧
      s ∈ Set.Ioo (-δs1) δs1 ∧ s ∈ Set.Ioo (-δs2) δs2 ∧ s ∈ Set.Ioo (-δs3) δs3 ∧
      p₀ + s • n ∈ Ux ∧ s ∈ Set.Ioo (-δs5) δs5 ∧ |s| * ‖n‖ < d₁ / 2 := by
    intro X hX s hs
    have hdX := Metric.mem_ball.1 hX
    have hX1 : X ∈ Metric.ball X₀ δX1 := hdX.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hX2 : X ∈ Metric.ball X₀ δX2 := hdX.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hX3 : X ∈ Metric.ball X₀ δX3 := hdX.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hX4 : X ∈ UX := hUX_sub (hdX.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hX5 : X ∈ Metric.ball X₀ δX5 := hdX.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hs_abs : |s| < δ := abs_lt.2 hs
    have hs1 : s ∈ Set.Ioo (-δs1) δs1 := abs_lt.1 (hs_abs.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hs2 : s ∈ Set.Ioo (-δs2) δs2 := abs_lt.1 (hs_abs.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hs3 : s ∈ Set.Ioo (-δs3) δs3 := abs_lt.1 (hs_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hs4 : s ∈ Set.Ioo (-δs4) δs4 := abs_lt.1 (hs_abs.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))
    have hs5 : s ∈ Set.Ioo (-δs5) δs5 := abs_lt.1 (hs_abs.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
    have hs6 : |s| < d₁ / (2 * (‖n‖ + 1)) := hs_abs.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hsn : |s| * ‖n‖ < d₁ / 2 := by
      calc |s| * ‖n‖ ≤ |s| * (‖n‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (d₁ / (2 * (‖n‖ + 1))) * (‖n‖ + 1) := mul_lt_mul_of_pos_right hs6 (by positivity)
        _ = d₁ / 2 := by field_simp
    exact ⟨hX1, hX2, hX3, hX4, hX5, hs1, hs2, hs3, hUx_sub s hs4, hs5, hsn⟩
  have hWq_mem : ∀ X ∈ Metric.ball X₀ δ_X, ∀ s ∈ Set.Ioo (-δ) δ, (X, s) ∈ W_q := by
    intro X hX s hs
    obtain ⟨_, _, _, _, hX5, _, _, _, _, hs5, _⟩ := hq_in X hX s hs
    have hs_ball : s ∈ Metric.ball (0 : ℝ) δs5 := by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hs5
    exact hrect5 ⟨hSX5_sub hX5, hSs5_sub hs_ball⟩
  have hτ_cdOn : ContDiffOn ℝ (⊤ : ℕ∞) τ (Metric.ball X₀ δ_X ×ˢ Set.Ioo (-δ) δ) := by
    rw [(Metric.isOpen_ball.prod isOpen_Ioo).contDiffOn_iff]
    rintro ⟨X, s⟩ ⟨hX, hs⟩
    obtain ⟨hX1, hX2, _, hX4, _, _, hs2, _, hx4, _, _⟩ := hq_in X hX s hs
    obtain ⟨hΨ_eq, hτ_cont, hτ_ball⟩ := hW_q_prop (X, s) (hWq_mem X hX s hs)
    have hτ_Ioo : τ (X, s) ∈ Set.Ioo (-(1 / 2)) (T₀ + 1 / 2) := by
      have := abs_lt.1 hτ_ball
      exact ⟨by linarith [hε_T₀, hε_14], by linarith [hε_T₀, hε_14]⟩
    have hΨ_cd_xs : ContDiffAt ℝ (⊤ : ℕ∞) Ψ ((X, s), τ (X, s)) := hΨ_cd_on ((X, s), τ (X, s)) hτ_Ioo hX4 hx4
    have hInv_xs : (fderiv ℝ Ψ ((X, s), τ (X, s)) ∘L ContinuousLinearMap.inr ℝ (QuadField × ℝ) ℝ).IsInvertible := by
      apply isInvertible_of_apply_one_ne_zero
      rw [hΨ_inr_apply_one X s (τ (X, s)) hΨ_cd_xs hX4 hx4 ⟨by linarith [hτ_Ioo.1], by linarith [hτ_Ioo.2]⟩]
      have hτ_Icc : τ (X, s) ∈ Set.Icc (T₀ - ε) (T₀ + ε) := by
        have := abs_lt.1 hτ_ball
        exact ⟨by linarith, by linarith⟩
      exact htube2 X hX2 s hs2 (τ (X, s)) hτ_Icc
    let τ₁ := hΨ_cd_xs.implicitFunction hpn hInv_xs
    have hev_eq : τ =ᶠ[𝓝 (X, s)] τ₁ := by
      have hpair : Tendsto (fun q : QuadField × ℝ => (q, τ q)) (𝓝 (X, s)) (𝓝 ((X, s), τ (X, s))) :=
        continuousAt_id.prodMk hτ_cont
      have hiff := hpair.eventually (hΨ_cd_xs.eventually_apply_eq_iff_implicitFunction hpn hInv_xs)
      have hW_mem : W_q ∈ 𝓝 (X, s) := by
        have hopen_rect : IsOpen (Metric.ball X₀ δ_X ×ˢ Set.Ioo (-δ) δ) := Metric.isOpen_ball.prod isOpen_Ioo
        exact Filter.mem_of_superset (hopen_rect.mem_nhds ⟨hX, hs⟩) fun q hq => hWq_mem q.1 hq.1 q.2 hq.2
      filter_upwards [hW_mem, hiff] with q hq1 hq2
      have hΨ_q : Ψ (q, τ q) = 0 := (hW_q_prop q hq1).1
      exact ((hq2.1 (by rw [hΨ_q, hΨ_eq])).symm)
    exact (hΨ_cd_xs.contDiffAt_implicitFunction hpn hInv_xs).congr_of_eventuallyEq hev_eq
  have hP_cdOn : ContDiffOn ℝ (⊤ : ℕ∞) P (Metric.ball X₀ δ_X ×ˢ Set.Ioo (-δ) δ) := by
    rw [(Metric.isOpen_ball.prod isOpen_Ioo).contDiffOn_iff]
    rintro ⟨X, s⟩ ⟨hX, hs⟩
    obtain ⟨_, _, _, hX4, _, _, _, _, hx4, _, _⟩ := hq_in X hX s hs
    obtain ⟨_, _, hτ_ball⟩ := hW_q_prop (X, s) (hWq_mem X hX s hs)
    have hτ_Ioo : τ (X, s) ∈ Set.Ioo (-(1 / 2)) (T₀ + 1 / 2) := by
      have := abs_lt.1 hτ_ball
      exact ⟨by linarith [hε_T₀, hε_14], by linarith [hε_T₀, hε_14]⟩
    have hτ_at : ContDiffAt ℝ (⊤ : ℕ∞) τ (X, s) :=
      hτ_cdOn.contDiffAt ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hX, hs⟩)
    have hfl_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ × QuadField × (ℝ × ℝ) => qf.flow r.2 r.1)
        (τ (X, s), X, p₀ + s • n) :=
      hflow_cdOn.contDiffAt (hopen_flow.mem_nhds ⟨hτ_Ioo, hX4, hx4⟩)
    have hsub_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : QuadField × ℝ => (τ q, q.1, p₀ + q.2 • n)) (X, s) :=
      hτ_at.prodMk (contDiffAt_fst.prodMk (contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const)))
    have hcomp := hfl_at.comp (X, s) hsub_cd
    have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : QuadField × ℝ => (qf.flow (q.1, p₀ + q.2 • n) (τ q)).1) (X, s) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt.comp _ hcomp
    have hc2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : QuadField × ℝ => (qf.flow (q.1, p₀ + q.2 • n) (τ q)).2) (X, s) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt.comp _ hcomp
    have hnum : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : QuadField × ℝ =>
        n.1 * ((qf.flow (q.1, p₀ + q.2 • n) (τ q)).1 - p₀.1) +
        n.2 * ((qf.flow (q.1, p₀ + q.2 • n) (τ q)).2 - p₀.2)) (X, s) :=
      (contDiffAt_const.mul (hc1.sub contDiffAt_const)).add
        (contDiffAt_const.mul (hc2.sub contDiffAt_const))
    exact hnum.div_const (n.1 ^ 2 + n.2 ^ 2)
  have hP₀ : P (X₀, 0) = 0 := by
    dsimp [P]
    rw [hτ_0, zero_smul, add_zero, qf.flow_self T₀ ⟨by linarith, by linarith⟩]
    have hγT₀ : γ T₀ = p₀ := by simpa [hγ₀] using hper_γ 0
    simp [hγT₀]
  refine ⟨δ_X, δ, P, τ, hδ_X_pos, hδ_pos, hP_cdOn, hτ_cdOn, hP₀, hτ_0, fun X hX s hs => ?_⟩
  obtain ⟨hX1, hX2, hX3, hX4, _, hs1, hs2, hs3, hx4, _, hsn⟩ := hq_in X hX s hs
  obtain ⟨hΨ_eq, _, hτ_ball⟩ := hW_q_prop (X, s) (hWq_mem X hX s hs)
  have hτ_pos : 0 < τ (X, s) := by
    have := abs_lt.1 hτ_ball
    linarith [hε_T₀]
  have hτ_lt_top : τ (X, s) < T₀ + 1 := by
    have := abs_lt.1 hτ_ball
    linarith [hε_T₀, hε_14]
  refine ⟨qf.flow (X, p₀ + s • n), ?_, ?_, ?_, hτ_pos, ?_⟩
  · intro t ht
    exact hflow_ode (X, p₀ + s • n) ⟨hX4, hx4⟩ t ⟨by linarith [ht.1], ht.2.trans_lt hτ_lt_top⟩
  · exact hflow_0 (X, p₀ + s • n) ⟨hX4, hx4⟩
  · exact eq_add_smul_of_det2_sub_eq_zero hn_ne hΨ_eq
  · rintro t ht ⟨u, hu, hu_eq⟩
    have hΨ_t : Ψ ((X, s), t) = 0 := by
      dsimp only [Ψ]
      have hu_eq' : p₀ + u • n = qf.flow (X, p₀ + s • n) t := hu_eq
      rw [← hu_eq', add_sub_cancel_left]
      simp [det2_apply]
      ring
    have hΨ_0s : Ψ ((X, s), 0) = 0 := by
      dsimp only [Ψ]
      rw [hflow_0 (X, p₀ + s • n) ⟨hX4, hx4⟩, add_sub_cancel_left]
      simp [det2_apply]
      ring
    by_cases ht1 : t ≤ ε
    · have hcont_g : ContinuousOn (fun r => Ψ ((X, s), r)) (Set.Icc 0 t) := fun r hr =>
        (hΨ_t_deriv X s r hX4 hx4 ⟨by linarith [hr.1], by linarith [hr.2, ht.2, hτ_lt_top]⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero ht.1 hcont_g (by rw [hΨ_0s, hΨ_t])
      have hc_deriv_eq : deriv (fun r => Ψ ((X, s), r)) c = G_det ((X, s), c) :=
        (hΨ_t_deriv X s c hX4 hx4 ⟨by linarith [hc_mem.1], by linarith [hc_mem.2, ht.2, hτ_lt_top]⟩).deriv
      exact htube1 X hX1 s hs1 c ⟨hc_mem.1.le, hc_mem.2.le.trans ht1⟩ (by rw [← hc_deriv_eq, hc_deriv])
    · push_neg at ht1
      by_cases ht2 : t ≤ T₀ - ε
      · have hdist_fl : dist (qf.flow (X, p₀ + s • n) t) (γ t) < d₁ / 2 := by
          have hcl := qf.flow_self t ⟨by linarith [ht.1], by linarith [ht2]⟩
          simpa [F_flow, hcl] using htube3 X hX3 s hs3 t ⟨ht1.le, ht2⟩
        have hu_abs : |u| < δ := abs_lt.2 hu
        have hu_dist : dist (p₀ + u • n) p₀ < d₁ / 2 := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          have hs6 : |u| < d₁ / (2 * (‖n‖ + 1)) := hu_abs.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          calc |u| * ‖n‖ ≤ |u| * (‖n‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
            _ < (d₁ / (2 * (‖n‖ + 1))) * (‖n‖ + 1) := mul_lt_mul_of_pos_right hs6 (by positivity)
            _ = d₁ / 2 := by field_simp
        have hu_eq' : p₀ + u • n = qf.flow (X, p₀ + s • n) t := hu_eq
        rw [hu_eq'] at hu_dist
        have htri : dist (γ t) p₀ < d₁ := (dist_triangle_left (γ t) p₀ (qf.flow (X, p₀ + s • n) t)).trans_lt
          (by linarith)
        have hmin_le : d₁ ≤ dist (γ t) p₀ := ht_m_min ⟨ht1.le, ht2⟩
        linarith
      · push_neg at ht2
        have hcont_g : ContinuousOn (fun r => Ψ ((X, s), r)) (Set.Icc t (τ (X, s))) := fun r hr =>
          (hΨ_t_deriv X s r hX4 hx4 ⟨by linarith [hr.1, ht.1], hr.2.trans_lt hτ_lt_top⟩).continuousAt.continuousWithinAt
        obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero ht.2 hcont_g (by rw [hΨ_t, hΨ_eq])
        have hc_deriv_eq : deriv (fun r => Ψ ((X, s), r)) c = G_det ((X, s), c) :=
          (hΨ_t_deriv X s c hX4 hx4 ⟨by linarith [hc_mem.1, ht.1], hc_mem.2.le.trans_lt hτ_lt_top⟩).deriv
        have hc_Icc : c ∈ Set.Icc (T₀ - ε) (T₀ + ε) := by
          have := abs_lt.1 hτ_ball
          exact ⟨by linarith [hc_mem.1, ht2], by linarith [hc_mem.2]⟩
        exact htube2 X hX2 s hs2 c hc_Icc (by rw [← hc_deriv_eq, hc_deriv])

/-- Existence of a fixed-field `IsFirstReturnMap` around `(Γ, γ, T₀)`. -/
theorem exists_isFirstReturnMap {X : QuadField} {Γ : Set (ℝ × ℝ)}
    {p₀ n : ℝ × ℝ} {T₀ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ₀ : γ 0 = p₀)
    (hmin : IsMinimalPeriodParam X Γ γ T₀)
    (htrans : det2 (X.eval p₀) n ≠ 0) :
    ∃ P τ δ, IsFirstReturnMap X Γ p₀ n T₀ P τ δ := by
  obtain ⟨δ_X, δ, P, τ, hδX, hδ, hP_cd, hτ_cd, hP₀, hτ₀, hret⟩ :=
    exists_parametric_firstReturnMap hγ₀ hmin htrans
  have hcomp_s : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (X, s)) := by fun_prop
  have hP_cd1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => P (X, s)) (Set.Ioo (-δ) δ) :=
    hP_cd.comp hcomp_s.contDiffOn fun s hs => ⟨Metric.mem_ball_self hδX, hs⟩
  have hτ_cd1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => τ (X, s)) (Set.Ioo (-δ) δ) :=
    hτ_cd.comp hcomp_s.contDiffOn fun s hs => ⟨Metric.mem_ball_self hδX, hs⟩
  refine ⟨fun s => P (X, s), fun s => τ (X, s), δ, ?_, ?_, htrans, hδ, hP_cd1, hτ_cd1, hP₀, hτ₀,
    hret X (Metric.mem_ball_self hδX)⟩
  · rw [← hγ₀]
    have h_range : Γ = Set.range γ := hmin.2.2.2.1
    rw [h_range]
    exact ⟨0, rfl⟩
  · exact ⟨γ, hγ₀, hmin⟩

/-- Existence of an orthogonal transverse section and `IsFirstReturnMap` for any periodic orbit. -/
theorem exists_isFirstReturnMap_of_periodicOrbit {X : QuadField} {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPeriodicOrbit X Γ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Γ) :
    ∃ n T₀ P τ δ, IsFirstReturnMap X Γ p₀ n T₀ P τ δ := by
  obtain ⟨γ, T₀, hγ₀, hmin⟩ := exists_isMinimalPeriodParam hΓ p₀ hp₀
  let n : ℝ × ℝ := (-(X.eval p₀).2, (X.eval p₀).1)
  have hne : X.eval p₀ ≠ 0 := periodicOrbit_eval_ne_zero hΓ p₀ hp₀
  have htrans : det2 (X.eval p₀) n ≠ 0 := by
    intro h0
    dsimp [n, det2_apply] at h0
    rw [← sq, mul_neg, sub_neg_eq_add, ← sq] at h0
    have : (X.eval p₀).1 = 0 ∧ (X.eval p₀).2 = 0 :=
      ⟨sq_eq_zero_iff.1 (by linarith [sq_nonneg (X.eval p₀).1, sq_nonneg (X.eval p₀).2]),
       sq_eq_zero_iff.1 (by linarith [sq_nonneg (X.eval p₀).1, sq_nonneg (X.eval p₀).2])⟩
    exact hne (Prod.ext this.1 this.2)
  obtain ⟨P, τ, δ, hret⟩ := exists_isFirstReturnMap hγ₀ hmin htrans
  exact ⟨n, T₀, P, τ, δ, hret⟩

/-- Any two `IsFirstReturnMap`s on the same point `p₀` and normal `n` agree on a neighborhood of `0`. -/
lemma isFirstReturnMap_unique_near_zero {X : QuadField} {Γ : Set (ℝ × ℝ)} {p₀ n : ℝ × ℝ} {T₀ : ℝ}
    {P₁ τ₁ δ₁ P₂ τ₂ δ₂}
    (h₁ : IsFirstReturnMap X Γ p₀ n T₀ P₁ τ₁ δ₁)
    (h₂ : IsFirstReturnMap X Γ p₀ n T₀ P₂ τ₂ δ₂) :
    P₁ =ᶠ[𝓝 0] P₂ ∧ τ₁ =ᶠ[𝓝 0] τ₂ := by
  rcases h₁ with ⟨_, _, htrans, hδ₁, hP₁_cd, hτ₁_cd, hP₁0, hτ₁0, hret₁⟩
  rcases h₂ with ⟨_, _, _, hδ₂, hP₂_cd, hτ₂_cd, hP₂0, hτ₂0, hret₂⟩
  have hn_ne : n ≠ 0 := by rintro rfl; simp [det2_apply] at htrans
  have hP₁_cont : ContinuousAt P₁ 0 := (hP₁_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hδ₁⟩))
  have hP₂_cont : ContinuousAt P₂ 0 := (hP₂_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hδ₂⟩))
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ),
      s ∈ Set.Ioo (-min δ₁ δ₂) (min δ₁ δ₂) ∧ |P₁ s| < δ₂ ∧ |P₂ s| < δ₁ := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Set.Ioo (-min δ₁ δ₂) (min δ₁ δ₂) :=
      isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 (lt_min hδ₁ hδ₂), lt_min hδ₁ hδ₂⟩
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), |P₁ s| < δ₂ := by
      filter_upwards [hP₁_cont (hP₁0.symm ▸ Metric.ball_mem_nhds 0 hδ₂)] with s hs
      simpa [Metric.mem_ball, Real.dist_eq, hP₁0] using hs
    have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), |P₂ s| < δ₁ := by
      filter_upwards [hP₂_cont (hP₂0.symm ▸ Metric.ball_mem_nhds 0 hδ₁)] with s hs
      simpa [Metric.mem_ball, Real.dist_eq, hP₂0] using hs
    exact h1.and (h2.and h3)
  have hτ_eq : τ₁ =ᶠ[𝓝 0] τ₂ := by
    filter_upwards [hev] with s ⟨hs, hPs1, hPs2⟩
    obtain ⟨γ₁, hode₁, h0₁, hret_₁, hpos₁, hno₁⟩ := hret₁ s ⟨(neg_le_neg (min_le_left _ _)).trans_lt hs.1, hs.2.trans_le (min_le_left _ _)⟩
    obtain ⟨γ₂, hode₂, h0₂, hret_₂, hpos₂, hno₂⟩ := hret₂ s ⟨(neg_le_neg (min_le_right _ _)).trans_lt hs.1, hs.2.trans_le (min_le_right _ _)⟩
    rcases lt_trichotomy (τ₁ s) (τ₂ s) with hlt | heq | hgt
    · have huniq : γ₁ (τ₁ s) = γ₂ (τ₁ s) := quadField_ode_unique (X := X) isPreconnected_Icc
        (left_mem_Icc.2 hpos₁.le)
        (fun t ht => (hode₁ t ht).hasDerivWithinAt)
        (fun t ht => (hode₂ t ⟨ht.1, ht.2.trans hlt.le⟩).hasDerivWithinAt)
        (by rw [h0₁, h0₂]) (τ₁ s) (right_mem_Icc.2 hpos₁.le)
      exfalso
      refine hno₂ (τ₁ s) ⟨hpos₁, hlt⟩ ⟨P₁ s, abs_lt.1 hPs1, ?_⟩
      rw [← huniq, hret_₁]
    · exact heq
    · have huniq : γ₁ (τ₂ s) = γ₂ (τ₂ s) := quadField_ode_unique (X := X) isPreconnected_Icc
        (left_mem_Icc.2 hpos₂.le)
        (fun t ht => (hode₁ t ⟨ht.1, ht.2.trans hgt.le⟩).hasDerivWithinAt)
        (fun t ht => (hode₂ t ht).hasDerivWithinAt)
        (by rw [h0₁, h0₂]) (τ₂ s) (right_mem_Icc.2 hpos₂.le)
      exfalso
      refine hno₁ (τ₂ s) ⟨hpos₂, hgt⟩ ⟨P₂ s, abs_lt.1 hPs2, ?_⟩
      rw [huniq, hret_₂]
  have hP_eq : P₁ =ᶠ[𝓝 0] P₂ := by
    filter_upwards [hev, hτ_eq] with s ⟨hs, _, _⟩ hτs
    obtain ⟨γ₁, hode₁, h0₁, hret_₁, hpos₁, _⟩ := hret₁ s ⟨(neg_le_neg (min_le_left _ _)).trans_lt hs.1, hs.2.trans_le (min_le_left _ _)⟩
    obtain ⟨γ₂, hode₂, h0₂, hret_₂, hpos₂, _⟩ := hret₂ s ⟨(neg_le_neg (min_le_right _ _)).trans_lt hs.1, hs.2.trans_le (min_le_right _ _)⟩
    have huniq : γ₁ (τ₁ s) = γ₂ (τ₁ s) := quadField_ode_unique (X := X) isPreconnected_Icc
      (left_mem_Icc.2 hpos₁.le)
      (fun t ht => (hode₁ t ht).hasDerivWithinAt)
      (fun t ht => (hode₂ t (hτs ▸ ht)).hasDerivWithinAt)
      (by rw [h0₁, h0₂]) (τ₁ s) (right_mem_Icc.2 hpos₁.le)
    have hsmul : P₁ s • n = P₂ s • n := by
      have : p₀ + P₁ s • n = p₀ + P₂ s • n := by rw [← hret_₁, ← hret_₂, ← hτs, huniq]
      exact add_left_cancel this
    exact smul_left_injective ℝ hn_ne hsmul
  exact ⟨hP_eq, hτ_eq⟩

/-! ## Section 2: Taylor `isLittleO`, conjugacy invariance, and section independence -/

/-- If `f` is `C^∞` on `Ioo (-δ) δ` and `iteratedDeriv j f 0 = 0` for all `j < k`, then
`f x / x ^ k → iteratedDeriv k f 0 / k!` along `𝓝[≠] 0`. -/
lemma tendsto_div_pow_of_iteratedDeriv_eq_zero {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioo (-δ) δ)) {k : ℕ}
    (hzero : ∀ j < k, iteratedDeriv j f 0 = 0) :
    Tendsto (fun x => f x / x ^ k) (𝓝[≠] 0) (𝓝 (iteratedDeriv k f 0 / (k ! : ℝ))) := by
  let s : Set ℝ := Set.Ioo (-δ) δ
  have hs_mem : s ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩
  have hf_k : ContDiffOn ℝ k f s := hf.of_le (by simp)
  have hlo := taylor_isLittleO (convex_Ioo (-δ) δ) ⟨neg_lt_zero.2 hδ, hδ⟩ hf_k
  rw [nhdsWithin_eq_nhds.2 hs_mem] at hlo
  have htay : ∀ x : ℝ, taylorWithinEval f k s 0 x = (iteratedDeriv k f 0 / (k ! : ℝ)) * x ^ k := by
    intro x
    rw [taylor_within_apply, Finset.sum_range_succ]
    have hsum0 : ∑ i ∈ Finset.range k, ((i ! : ℝ)⁻¹ * (x - 0) ^ i) • iteratedDerivWithin i f s 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_lt : i < k := Finset.mem_range.1 hi
      have hcd_i : ContDiffAt ℝ i f 0 := (hf.of_le (by simp)).contDiffAt hs_mem
      rw [iteratedDerivWithin_eq_iteratedDeriv (𝕜 := ℝ) (s := s) isOpen_Ioo.uniqueDiffOn hcd_i
          (⟨neg_lt_zero.2 hδ, hδ⟩ : (0 : ℝ) ∈ s),
        hzero i hi_lt, smul_zero]
    rw [hsum0, zero_add]
    have hcd_k : ContDiffAt ℝ k f 0 := (hf.of_le (by simp)).contDiffAt hs_mem
    rw [iteratedDerivWithin_eq_iteratedDeriv (𝕜 := ℝ) (s := s) isOpen_Ioo.uniqueDiffOn hcd_k
        (⟨neg_lt_zero.2 hδ, hδ⟩ : (0 : ℝ) ∈ s)]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have hlo' : (fun x => f x - (iteratedDeriv k f 0 / (k ! : ℝ)) * x ^ k) =o[𝓝 0] (fun x => x ^ k) := by
    dsimp only [s] at htay
    simpa only [sub_zero, ← htay] using hlo
  have htend0 : Tendsto (fun x => (f x - (iteratedDeriv k f 0 / (k ! : ℝ)) * x ^ k) / x ^ k)
      (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hn := (hlo'.mono (nhdsWithin_le_nhds (s := {0}ᶜ))).norm_norm
    rw [Asymptotics.isLittleO_iff_tendsto'] at hn
    · simpa [norm_div, norm_pow, Real.norm_eq_abs] using hn
    · filter_upwards [self_mem_nhdsWithin] with x hx hx_norm
      exfalso
      exact (norm_ne_zero_iff.2 (pow_ne_zero k hx)) hx_norm
  have hcongr : (fun x => f x / x ^ k) =ᶠ[𝓝[≠] 0]
      fun x => (f x - (iteratedDeriv k f 0 / (k ! : ℝ)) * x ^ k) / x ^ k +
        iteratedDeriv k f 0 / (k ! : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hpow : x ^ k ≠ 0 := pow_ne_zero k hx
    field_simp [hpow]
    ring
  simpa using (htend0.add_const (iteratedDeriv k f 0 / (k ! : ℝ))).congr' hcongr.symm

/-- A `C^∞` function near `0` satisfies `∀ j ≤ k, iteratedDeriv j f 0 = 0` iff `f =o[𝓝 0] (· ^ k)`. -/
lemma forall_iteratedDeriv_eq_zero_iff_isLittleO {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioo (-δ) δ)) (k : ℕ) :
    (∀ j ≤ k, iteratedDeriv j f 0 = 0) ↔ (f =o[𝓝 0] fun x => x ^ k) := by
  constructor
  · intro hzero
    have h_tend := tendsto_div_pow_of_iteratedDeriv_eq_zero hδ hf (fun j hj => hzero j hj.le)
    rw [hzero k le_rfl, zero_div] at h_tend
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have ht' : ∀ᶠ x in 𝓝[≠] 0, ‖f x / x ^ k‖ < c := by
      filter_upwards [h_tend (Metric.ball_mem_nhds 0 hc)] with x hx
      simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [eventually_nhdsWithin_iff] at ht'
    filter_upwards [ht'] with x hx
    by_cases hx0 : x = 0
    · subst hx0
      have hf0 : f 0 = 0 := by simpa using hzero 0 (Nat.zero_le k)
      simp [hf0]
      positivity
    · have hbd := hx hx0
      rw [Real.norm_eq_abs, abs_div] at hbd
      have hpow : 0 < |x ^ k| := abs_pos.2 (pow_ne_zero k hx0)
      have := (div_lt_iff₀ hpow).1 hbd
      simpa [Real.norm_eq_abs, abs_pow] using this.le
  · intro hlo
    by_contra hnot
    push_neg at hnot
    let S : Finset ℕ := (Finset.range (k + 1)).filter (fun j => iteratedDeriv j f 0 ≠ 0)
    have hS_ne : S.Nonempty := by
      obtain ⟨j, hj_le, hj_ne⟩ := hnot
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hj_le), hj_ne⟩⟩
    let j₀ : ℕ := S.min' hS_ne
    have hj₀_mem := Finset.min'_mem S hS_ne
    have hj₀_le : j₀ ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hj₀_mem).1)
    have hj₀_ne : iteratedDeriv j₀ f 0 ≠ 0 := (Finset.mem_filter.1 hj₀_mem).2
    have hzero_lt : ∀ i < j₀, iteratedDeriv i f 0 = 0 := by
      intro i hi
      by_contra hi_ne
      have hi_mem : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hi.le.trans hj₀_le)), hi_ne⟩
      exact absurd (S.min'_le i hi_mem) (not_le.2 hi)
    have h_tend_nonzero := tendsto_div_pow_of_iteratedDeriv_eq_zero hδ hf hzero_lt
    have hpow_O : (fun x : ℝ => x ^ k) =O[𝓝 0] (fun x : ℝ => x ^ j₀) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
      have hx1 : |x| ≤ 1 := by simpa [Metric.mem_ball, Real.dist_eq] using (Metric.mem_ball.1 hx).le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow]
      exact pow_le_pow_of_le_one (abs_nonneg _) hx1 hj₀_le
    have hlo_j₀ : f =o[𝓝 0] (fun x => x ^ j₀) := hlo.trans_isBigO hpow_O
    have h_tend_zero : Tendsto (fun x => f x / x ^ j₀) (𝓝[≠] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hn := (hlo_j₀.mono (nhdsWithin_le_nhds (s := {0}ᶜ))).norm_norm
      rw [Asymptotics.isLittleO_iff_tendsto'] at hn
      · simpa [norm_div, norm_pow, Real.norm_eq_abs] using hn
      · filter_upwards [self_mem_nhdsWithin] with x hx hx_norm
        exfalso
        exact (norm_ne_zero_iff.2 (pow_ne_zero j₀ hx)) hx_norm
    have hlim_eq : iteratedDeriv j₀ f 0 / (j₀ ! : ℝ) = 0 :=
      tendsto_nhds_unique h_tend_nonzero h_tend_zero
    exact hj₀_ne (by simpa [Nat.factorial_ne_zero] using hlim_eq)

/-- Local bilipschitz bounds near `0` for `C^1` map `phi` with `deriv phi 0 ≠ 0`. -/
lemma strictDeriv_bilipschitz_bounds {phi : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hphi : ContDiffOn ℝ (⊤ : ℕ∞) phi (Set.Ioo (-δ) δ)) (hderiv : deriv phi 0 ≠ 0) :
    ∃ r > 0, ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ x ∈ Metric.ball (0 : ℝ) r, ∀ y ∈ Metric.ball (0 : ℝ) r,
        c₁ * |x - y| ≤ |phi x - phi y| ∧ |phi x - phi y| ≤ c₂ * |x - y| := by
  have hd_cont : ContinuousAt (deriv phi) 0 :=
    (hphi.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.1 hd_cont (|deriv phi 0| / 2)
    (half_pos (abs_pos.2 hderiv))
  let r : ℝ := min r₀ δ
  have hr : 0 < r := lt_min hr₀_pos hδ
  refine ⟨r, hr, |deriv phi 0| / 2, half_pos (abs_pos.2 hderiv), (3 / 2 : ℝ) * |deriv phi 0|,
    by positivity, fun x hx y hy => ?_⟩
  have hmem_ball_Ioo : ∀ z ∈ Metric.ball (0 : ℝ) r, z ∈ Set.Ioo (-δ) δ := fun z hz => by
    have hz' : |z| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hz
    exact abs_lt.1 (hz'.trans_le (min_le_right _ _))
  have hmvt_lt : ∀ {a b : ℝ}, a ∈ Metric.ball (0 : ℝ) r → b ∈ Metric.ball (0 : ℝ) r → a < b →
      |deriv phi 0| / 2 * (b - a) ≤ |phi b - phi a| ∧
      |phi b - phi a| ≤ (3 / 2 : ℝ) * |deriv phi 0| * (b - a) := by
    intro a b ha hb hab
    have hIcc_sub : Set.Icc a b ⊆ Set.Ioo (-δ) δ := fun z hz =>
      ⟨(hmem_ball_Ioo a ha).1.trans_le hz.1, hz.2.trans_lt (hmem_ball_Ioo b hb).2⟩
    have hcont_ab : ContinuousOn phi (Set.Icc a b) := hphi.continuousOn.mono hIcc_sub
    have hderiv_ab : ∀ z ∈ Set.Ioo a b, HasDerivAt phi (deriv phi z) z := fun z hz =>
      ((hphi.contDiffAt (isOpen_Ioo.mem_nhds (hIcc_sub ⟨hz.1.le, hz.2.le⟩))).differentiableAt
        (by simp)).hasDerivAt
    obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope phi (deriv phi) hab hcont_ab hderiv_ab
    have hdiff_eq : phi b - phi a = deriv phi c * (b - a) := by
      have hne : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
      field_simp [hne] at hc_slope
      linarith
    have hc_ball : c ∈ Metric.ball (0 : ℝ) r₀ := by
      have ha' : |a| < r₀ := (by simpa [Metric.mem_ball, Real.dist_eq] using ha : |a| < r).trans_le
        (min_le_left _ _)
      have hb' : |b| < r₀ := (by simpa [Metric.mem_ball, Real.dist_eq] using hb : |b| < r).trans_le
        (min_le_left _ _)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨(abs_lt.1 ha').1.trans hc_mem.1, hc_mem.2.trans (abs_lt.1 hb').2⟩
    have hcd : |deriv phi c - deriv phi 0| < |deriv phi 0| / 2 := by
      simpa [Real.dist_eq] using hr₀ hc_ball
    have h1 : |deriv phi 0| / 2 ≤ |deriv phi c| := by
      have htri := abs_sub_abs_le_abs_sub (deriv phi 0) (deriv phi c)
      rw [abs_sub_comm] at htri
      linarith
    have h2 : |deriv phi c| ≤ (3 / 2 : ℝ) * |deriv phi 0| := by
      have htri := abs_sub_abs_le_abs_sub (deriv phi c) (deriv phi 0)
      linarith
    rw [hdiff_eq, abs_mul, abs_of_pos (sub_pos.2 hab)]
    exact ⟨mul_le_mul_of_nonneg_right h1 (sub_pos.2 hab).le,
      mul_le_mul_of_nonneg_right h2 (sub_pos.2 hab).le⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have h := hmvt_lt hx hy hlt
    rwa [abs_sub_comm (phi x), abs_sub_comm x, abs_of_pos (sub_pos.2 hlt)]
  · simp
  · have h := hmvt_lt hy hx hgt
    rwa [abs_of_pos (sub_pos.2 hgt)]

/-- One direction of conjugacy invariance via `isLittleO`. -/
lemma isLittleO_of_conj_right {P₁ P₂ phi : ℝ → ℝ}
    (hP₁0 : P₁ 0 = 0) (hphi0 : phi 0 = 0)
    (hP₁_cont : ContinuousAt P₁ 0)
    (hphi_bilip : ∃ r > 0, ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ x ∈ Metric.ball (0 : ℝ) r, ∀ y ∈ Metric.ball (0 : ℝ) r,
        c₁ * |x - y| ≤ |phi x - phi y| ∧ |phi x - phi y| ≤ c₂ * |x - y|)
    (hconj : (fun s => phi (P₁ s)) =ᶠ[𝓝 0] (fun s => P₂ (phi s)))
    {k : ℕ}
    (hlo₂ : (fun u => P₂ u - u) =o[𝓝 0] (fun u => u ^ k)) :
    (fun s => P₁ s - s) =o[𝓝 0] (fun s => s ^ k) := by
  obtain ⟨r, hr, c₁, hc₁, c₂, hc₂, hbilip⟩ := hphi_bilip
  have hc₂_pos : 0 < c₂ := hc₂
  rw [Asymptotics.isLittleO_iff] at hlo₂ ⊢
  intro ε hε
  have hε₂ : 0 < (ε * c₁) / (c₂ ^ k + 1) := by positivity
  have h2 := hlo₂ hε₂
  have hphi_tend : Tendsto phi (𝓝 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds_nhds]
    intro μ hμ
    refine ⟨min r (μ / (c₂ + 1)), lt_min hr (by positivity), fun {x} hx => ?_⟩
    have hx_r : x ∈ Metric.ball (0 : ℝ) r := hx.trans_le (min_le_left _ _)
    have hx_mu : |x| < μ / (c₂ + 1) := by simpa [Real.dist_eq] using hx.trans_le (min_le_right _ _)
    have hbd := (hbilip x hx_r 0 (Metric.mem_ball_self hr)).2
    rw [hphi0, sub_zero, sub_zero] at hbd
    have : |phi x| ≤ c₂ * |x| := hbd
    have : |phi x| < μ := calc |phi x| ≤ c₂ * |x| := this
      _ ≤ (c₂ + 1) * |x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (c₂ + 1) * (μ / (c₂ + 1)) := mul_lt_mul_of_pos_left hx_mu (by positivity)
      _ = μ := by field_simp
    simpa [Real.dist_eq, hphi0] using this
  have hP₁_ball : ∀ᶠ s in 𝓝 (0 : ℝ), P₁ s ∈ Metric.ball (0 : ℝ) r :=
    hP₁_cont (hP₁0.symm ▸ Metric.ball_mem_nhds 0 hr)
  have hs_ball : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Metric.ball (0 : ℝ) r := Metric.ball_mem_nhds 0 hr
  filter_upwards [hP₁_ball, hs_ball, hconj, hphi_tend.eventually h2] with s hP₁s hs_b hcs hlo_phi
  have hlow := (hbilip (P₁ s) hP₁s s hs_b).1
  have hup := (hbilip s hs_b 0 (Metric.mem_ball_self hr)).2
  rw [hphi0, sub_zero, sub_zero] at hup
  have hphi_pow : |phi s| ^ k ≤ c₂ ^ k * |s| ^ k := by
    calc |phi s| ^ k ≤ (c₂ * |s|) ^ k := pow_le_pow_left₀ (abs_nonneg _) hup k
      _ = c₂ ^ k * |s| ^ k := mul_pow _ _ _
  have hc1_step : c₁ * |P₁ s - s| ≤ (ε * c₁ / (c₂ ^ k + 1)) * (c₂ ^ k * |s| ^ k) := by
    calc c₁ * |P₁ s - s| ≤ |phi (P₁ s) - phi s| := hlow
      _ = |P₂ (phi s) - phi s| := by rw [hcs]
      _ ≤ (ε * c₁ / (c₂ ^ k + 1)) * |phi s| ^ k := by simpa [Real.norm_eq_abs, abs_pow] using hlo_phi
      _ ≤ (ε * c₁ / (c₂ ^ k + 1)) * (c₂ ^ k * |s| ^ k) :=
        mul_le_mul_of_nonneg_left hphi_pow (by positivity)
  have hstep2 : c₁ * |P₁ s - s| ≤ c₁ * (ε * |s| ^ k) := by
    have : (ε * c₁ / (c₂ ^ k + 1)) * (c₂ ^ k * |s| ^ k) ≤ c₁ * (ε * |s| ^ k) := by
      have hmul : c₂ ^ k ≤ c₂ ^ k + 1 := by linarith
      calc (ε * c₁ / (c₂ ^ k + 1)) * (c₂ ^ k * |s| ^ k)
          = c₁ * (ε * (c₂ ^ k / (c₂ ^ k + 1)) * |s| ^ k) := by ring
        _ ≤ c₁ * (ε * 1 * |s| ^ k) := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
        _ = c₁ * (ε * |s| ^ k) := by ring
    exact hc1_step.trans this
  have hres : |P₁ s - s| ≤ ε * |s| ^ k := le_of_mul_le_mul_left hstep2 hc₁
  simpa [Real.norm_eq_abs, abs_pow] using hres

/-- Local `C^∞` inverse existence in 1D for `phi` with `phi 0 = 0` and `deriv phi 0 ≠ 0`. -/
lemma exists_local_inverse_1d {phi : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hphi : ContDiffOn ℝ (⊤ : ℕ∞) phi (Set.Ioo (-δ) δ)) (hphi0 : phi 0 = 0) (hderiv : deriv phi 0 ≠ 0) :
    ∃ (δ' : ℝ) (ψ : ℝ → ℝ), 0 < δ' ∧ ContDiffOn ℝ (⊤ : ℕ∞) ψ (Set.Ioo (-δ') δ') ∧
      ψ 0 = 0 ∧ deriv ψ 0 ≠ 0 ∧ (fun u => phi (ψ u)) =ᶠ[𝓝 0] id := by
  let F : ℝ × ℝ → ℝ := fun p => phi p.2 - p.1
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-δ) δ) := isOpen_univ.prod isOpen_Ioo
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-δ) δ) :=
    (hphi.comp contDiff_snd.contDiffOn
      (fun p (hp : p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-δ) δ) => hp.2)).sub contDiff_fst.contDiffOn
  have hF_cd₀ : ContDiffAt ℝ (⊤ : ℕ∞) F (0, 0) := hF_cd.contDiffAt (hopen.mem_nhds ⟨trivial, ⟨neg_lt_zero.2 hδ, hδ⟩⟩)
  have hInv : (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    apply isInvertible_of_apply_one_ne_zero
    have hfd_F := (hF_cd₀.differentiableAt (by simp)).hasFDerivAt
    have hinr : HasFDerivAt (fun y : ℝ => ((0 : ℝ), y)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
      ((hasFDerivAt_const (0 : ℝ) 0).prodMk (hasFDerivAt_id 0)).congr_fderiv
        (ContinuousLinearMap.ext fun w => by simp)
    have h_deriv_at : HasDerivAt (fun y => F (0, y)) (deriv phi 0) 0 := by
      have hphi_at : HasDerivAt phi (deriv phi 0) 0 :=
        (hphi.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩)).differentiableAt (by simp) |>.hasDerivAt
      simpa [F] using hphi_at.sub_const 0
    have hcomp := (hfd_F.comp 0 hinr).hasDerivAt
    rw [hcomp.unique h_deriv_at]
    exact hderiv
  have hpn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let ψ := hF_cd₀.implicitFunction hpn hInv
  have hψ0 : ψ 0 = 0 := hF_cd₀.implicitFunction_apply_self hpn hInv
  have hψ_cd₀ : ContDiffAt ℝ (⊤ : ℕ∞) ψ 0 := hF_cd₀.contDiffAt_implicitFunction hpn hInv
  have hψ_imp : ∀ᶠ u in 𝓝 (0 : ℝ), phi (ψ u) = u := by
    filter_upwards [hF_cd₀.eventually_apply_implicitFunction hpn hInv] with u hu
    dsimp [F] at hu
    rw [hphi0, sub_self, sub_eq_zero] at hu
    exact hu
  have hψ_cont : ∀ᶠ u in 𝓝 (0 : ℝ), ContinuousAt ψ u := by
    obtain ⟨Uψ, hUψ, hUψ_cd⟩ := (hψ_cd₀.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn le_rfl (by simp)
    rcases mem_nhds_iff.1 hUψ with ⟨Vψ, hVψ_sub, hVψ_open, hVψ_mem⟩
    refine Filter.eventually_of_mem (hVψ_open.mem_nhds hVψ_mem) fun u hu =>
      hUψ_cd.continuousOn.continuousAt (mem_nhds_iff.2 ⟨Vψ, hVψ_sub, hVψ_open, hu⟩)
  -- Upgrade `ContDiffAt ℝ (⊤ : ℕ∞) ψ` to an interval `Ioo (-δ') δ'`
  have hψ_good : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u ∈ Set.Ioo (-δ) δ ∧ deriv phi (ψ u) ≠ 0 ∧
      phi (ψ u) = u ∧ ContinuousAt ψ u := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u ∈ Set.Ioo (-δ) δ :=
      hψ_cd₀.continuousAt (hψ0.symm ▸ isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩)
    have h2 : ∀ᶠ u in 𝓝 (0 : ℝ), deriv phi (ψ u) ≠ 0 := by
      have hd_cont : ContinuousAt (deriv phi) 0 :=
        (hphi.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt
          (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩)
      have hd_cont' : ContinuousAt (deriv phi) (ψ 0) := by rwa [hψ0]
      exact (hd_cont'.comp hψ_cd₀.continuousAt).eventually_ne (by simpa [hψ0] using hderiv)
    exact h1.and (h2.and (hψ_imp.and hψ_cont))
  obtain ⟨Wψ, hWψ_mem, hWψ_prop⟩ := Filter.eventually_iff_exists_mem.1 hψ_good
  obtain ⟨δ', hδ', hδ'_sub⟩ := Metric.mem_nhds_iff.1 hWψ_mem
  have hψ_cdOn : ContDiffOn ℝ (⊤ : ℕ∞) ψ (Set.Ioo (-δ') δ') := by
    rw [isOpen_Ioo.contDiffOn_iff]
    intro u hu
    have hu_W : u ∈ Wψ := hδ'_sub (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hu)
    obtain ⟨hψu_Ioo, hderiv_u, hphiψu, hψ_cont_u⟩ := hWψ_prop u hu_W
    have hF_cd_u : ContDiffAt ℝ (⊤ : ℕ∞) F (u, ψ u) :=
      hF_cd.contDiffAt (hopen.mem_nhds ⟨trivial, hψu_Ioo⟩)
    have hInv_u : (fderiv ℝ F (u, ψ u) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
      apply isInvertible_of_apply_one_ne_zero
      have hfd_F := (hF_cd_u.differentiableAt (by simp)).hasFDerivAt
      have hinr : HasFDerivAt (fun y : ℝ => (u, y)) (ContinuousLinearMap.inr ℝ ℝ ℝ) (ψ u) :=
        ((hasFDerivAt_const u (ψ u)).prodMk (hasFDerivAt_id (ψ u))).congr_fderiv
          (ContinuousLinearMap.ext fun w => by simp)
      have h_deriv_at : HasDerivAt (fun y => F (u, y)) (deriv phi (ψ u)) (ψ u) := by
        have hphi_at : HasDerivAt phi (deriv phi (ψ u)) (ψ u) :=
          (hphi.contDiffAt (isOpen_Ioo.mem_nhds hψu_Ioo)).differentiableAt (by simp) |>.hasDerivAt
        simpa [F] using hphi_at.sub_const u
      rw [((hfd_F.comp (ψ u) hinr).hasDerivAt).unique h_deriv_at]
      exact hderiv_u
    let ψ₁ := hF_cd_u.implicitFunction hpn hInv_u
    have hev : ψ =ᶠ[𝓝 u] ψ₁ := by
      have hpair : Tendsto (fun v : ℝ => (v, ψ v)) (𝓝 u) (𝓝 (u, ψ u)) :=
        continuousAt_id.prodMk hψ_cont_u
      have hiff := hpair.eventually (hF_cd_u.eventually_apply_eq_iff_implicitFunction hpn hInv_u)
      have hU_mem : Set.Ioo (-δ') δ' ∈ 𝓝 u := isOpen_Ioo.mem_nhds hu
      filter_upwards [hU_mem, hiff] with v hv1 hv2
      have hv_W : v ∈ Wψ := hδ'_sub (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hv1)
      have hFv : F (v, ψ v) = F (u, ψ u) := by
        dsimp [F]; rw [(hWψ_prop v hv_W).2.2.1, hphiψu, sub_self, sub_self]
      exact (hv2.1 hFv).symm
    exact (hF_cd_u.contDiffAt_implicitFunction hpn hInv_u).congr_of_eventuallyEq hev
  have hderiv_ψ0 : deriv ψ 0 ≠ 0 := by
    have h1 : HasDerivAt (fun u => phi (ψ u)) (deriv phi 0 * deriv ψ 0) 0 := by
      have hphi_at : HasDerivAt phi (deriv phi 0) 0 :=
        (hphi.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩)).differentiableAt (by simp) |>.hasDerivAt
      have hψ_at : HasDerivAt ψ (deriv ψ 0) 0 :=
        (hψ_cd₀.differentiableAt (by simp)).hasDerivAt
      have hphi_at' : HasDerivAt phi (deriv phi 0) (ψ 0) := by rwa [hψ0]
      exact hphi_at'.comp 0 hψ_at
    have h2 : HasDerivAt (fun u => phi (ψ u)) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hψ_imp
    have hmul : deriv phi 0 * deriv ψ 0 = 1 := h1.unique h2
    intro hz
    rw [hz, mul_zero] at hmul
    exact one_ne_zero hmul.symm
  exact ⟨δ', ψ, hδ', hψ_cdOn, hψ0, hderiv_ψ0, hψ_imp⟩

/-- Conjugacy preserves `returnMultiplicity` completely (`C^∞` diffeomorphism invariance). -/
lemma returnMultiplicity_congr_conjugacy {P₁ P₂ phi : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hP₁ : ContDiffOn ℝ (⊤ : ℕ∞) P₁ (Set.Ioo (-δ) δ))
    (hP₂ : ContDiffOn ℝ (⊤ : ℕ∞) P₂ (Set.Ioo (-δ) δ))
    (hphi : ContDiffOn ℝ (⊤ : ℕ∞) phi (Set.Ioo (-δ) δ))
    (hP₁0 : P₁ 0 = 0) (hP₂0 : P₂ 0 = 0) (hphi0 : phi 0 = 0)
    (hderiv : deriv phi 0 ≠ 0)
    (hconj : (fun s => phi (P₁ s)) =ᶠ[𝓝 0] (fun s => P₂ (phi s))) :
    returnMultiplicity P₁ = returnMultiplicity P₂ := by
  have hP₁_sub : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => P₁ s - s) (Set.Ioo (-δ) δ) := hP₁.sub contDiff_id.contDiffOn
  have hP₂_sub : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => P₂ u - u) (Set.Ioo (-δ) δ) := hP₂.sub contDiff_id.contDiffOn
  have hphi_bilip := strictDeriv_bilipschitz_bounds hδ hphi hderiv
  have hP₁_cont : ContinuousAt P₁ 0 :=
    hP₁.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩)
  have hP₂_cont : ContinuousAt P₂ 0 :=
    hP₂.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩)
  obtain ⟨δ', ψ, hδ', hψ_cdOn, hψ0, hψ_deriv, hψ_inv⟩ :=
    exists_local_inverse_1d hδ hphi hphi0 hderiv
  have hψ_bilip := strictDeriv_bilipschitz_bounds hδ' hψ_cdOn hψ_deriv
  have hψ_cont : ContinuousAt ψ 0 :=
    hψ_cdOn.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ', hδ'⟩)
  have hconj_inv : (fun u => ψ (P₂ u)) =ᶠ[𝓝 0] (fun u => P₁ (ψ u)) := by
    have hP₂_tend : Tendsto P₂ (𝓝 0) (𝓝 0) := by simpa [hP₂0] using hP₂_cont.tendsto
    have hP₁_tend : Tendsto (fun u => P₁ (ψ u)) (𝓝 0) (𝓝 0) :=
      (show Tendsto P₁ (𝓝 0) (𝓝 0) from by simpa [hP₁0] using hP₁_cont.tendsto).comp
        (show Tendsto ψ (𝓝 0) (𝓝 0) from by simpa [hψ0] using hψ_cont.tendsto)
    have hψ_phi_id : (fun x => ψ (phi x)) =ᶠ[𝓝 0] id := by
      -- Since `ψ` is bilipschitz near `0`, `phi(ψ(phi x)) = phi x` implies `ψ(phi x) = x` near `0`!
      obtain ⟨r₀, hr₀, c₁₀, hc₁₀, _, _, hb⟩ := hphi_bilip
      have h1 := (hphi.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩)).tendsto
      have hphi0' : Tendsto phi (𝓝 0) (𝓝 0) := by simpa [hphi0] using h1
      have h2 := hphi0'.eventually hψ_inv
      have h3 : ∀ᶠ x in 𝓝 (0 : ℝ), ψ (phi x) ∈ Metric.ball (0 : ℝ) r₀ :=
        ((show Tendsto ψ (𝓝 0) (𝓝 0) from by simpa [hψ0] using hψ_cont.tendsto).comp hphi0')
          (Metric.ball_mem_nhds 0 hr₀)
      filter_upwards [h2, h3, Metric.ball_mem_nhds (0 : ℝ) hr₀] with x hx1 hx2 hx3
      have hlow := (hb (ψ (phi x)) hx2 x hx3).1
      rw [hx1, id_eq, sub_self, abs_zero] at hlow
      have h0 : |ψ (phi x) - x| ≤ 0 := by nlinarith [abs_nonneg (ψ (phi x) - x)]
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
    have hψ_tend_phi := (show Tendsto ψ (𝓝 0) (𝓝 0) from by simpa [hψ0] using hψ_cont.tendsto).eventually hψ_phi_id
    have hP₂_ψ : (fun u => P₂ (phi (ψ u))) =ᶠ[𝓝 0] P₂ := by
      filter_upwards [hψ_inv] with u hu; exact congrArg P₂ hu
    have hconj_ψ := (show Tendsto ψ (𝓝 0) (𝓝 0) from by simpa [hψ0] using hψ_cont.tendsto).eventually hconj
    have hleft : (fun u => ψ (P₂ u)) =ᶠ[𝓝 0] (fun u => ψ (phi (P₁ (ψ u)))) := by
      filter_upwards [hP₂_ψ, hconj_ψ] with u hu1 hu2
      rw [← hu1, ← hu2]
    have hright : (fun u => ψ (phi (P₁ (ψ u)))) =ᶠ[𝓝 0] (fun u => P₁ (ψ u)) :=
      hP₁_tend.eventually hψ_phi_id
    exact hleft.trans hright
  have hiff_zero : ∀ k : ℕ, (∀ j ≤ k, iteratedDeriv j (fun s => P₁ s - s) 0 = 0) ↔
      (∀ j ≤ k, iteratedDeriv j (fun u => P₂ u - u) 0 = 0) := by
    intro k
    rw [forall_iteratedDeriv_eq_zero_iff_isLittleO hδ hP₁_sub k,
        forall_iteratedDeriv_eq_zero_iff_isLittleO hδ hP₂_sub k]
    constructor
    · intro h1
      exact isLittleO_of_conj_right hP₂0 hψ0 hP₂_cont hψ_bilip hconj_inv h1
    · intro h2
      exact isLittleO_of_conj_right hP₁0 hphi0 hP₁_cont hphi_bilip hconj h2
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨k, rfl, hk⟩
    have hex : ∃ j ≤ k, iteratedDeriv j (fun s => P₁ s - s) 0 ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hk ((hiff_zero k).1 hall k le_rfl)
    obtain ⟨j, hj_le, hj_ne⟩ := hex
    exact (sInf_le (s := { m : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = m ∧ iteratedDeriv k (fun s => P₁ s - s) 0 ≠ 0 })
      ⟨j, rfl, hj_ne⟩).trans (Nat.cast_le.2 hj_le)
  · refine le_sInf ?_
    rintro _ ⟨k, rfl, hk⟩
    have hex : ∃ j ≤ k, iteratedDeriv j (fun u => P₂ u - u) 0 ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hk ((hiff_zero k).2 hall k le_rfl)
    obtain ⟨j, hj_le, hj_ne⟩ := hex
    exact (sInf_le (s := { m : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = m ∧ iteratedDeriv k (fun u => P₂ u - u) 0 ≠ 0 })
      ⟨j, rfl, hj_ne⟩).trans (Nat.cast_le.2 hj_le)

set_option maxHeartbeats 1000000 in
/-- Construct a local diffeomorphism `phi` conjugating `P₁` to `P₂` between any two transverse sections
of the same periodic orbit `Γ`. -/
lemma exists_section_conjugacy {X : QuadField} {Γ : Set (ℝ × ℝ)}
    {p₁ n₁ : ℝ × ℝ} {T₁ P₁ τ₁ δ₁}
    {p₂ n₂ : ℝ × ℝ} {T₂ P₂ τ₂ δ₂}
    (h₁ : IsFirstReturnMap X Γ p₁ n₁ T₁ P₁ τ₁ δ₁)
    (h₂ : IsFirstReturnMap X Γ p₂ n₂ T₂ P₂ τ₂ δ₂) :
    ∃ (δ : ℝ) (phi : ℝ → ℝ),
      0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) phi (Set.Ioo (-δ) δ) ∧
      phi 0 = 0 ∧ deriv phi 0 ≠ 0 ∧
      (fun s => phi (P₁ s)) =ᶠ[𝓝 0] (fun s => P₂ (phi s)) := by
  rcases h₁ with ⟨hp₁Γ, ⟨γ₁, hγ₁0, hmin₁⟩, htrans₁, hδ₁, hP₁_cd, hτ₁_cd, hP₁0, hτ₁0, hret₁⟩
  rcases h₂ with ⟨hp₂Γ, ⟨γ₂, hγ₂0, hmin₂⟩, htrans₂, hδ₂, hP₂_cd, hτ₂_cd, hP₂0, hτ₂0, hret₂⟩
  have hT₁ : 0 < T₁ := hmin₁.1
  have hT₂ : 0 < T₂ := hmin₂.1
  have hn₁_ne : n₁ ≠ 0 := by rintro rfl; simp [det2_apply] at htrans₁
  have hn₂_ne : n₂ ≠ 0 := by rintro rfl; simp [det2_apply] at htrans₂
  have hn₂2_pos : 0 < n₂.1 ^ 2 + n₂.2 ^ 2 := sq_add_sq_pos_of_det2_ne_zero htrans₂
  -- Pick `t₁₂ ∈ [0, T₁)` where `γ₁ t₁₂ = p₂`. Shift by `T₁` so `t₁₂ ∈ (0, T₁]`, then `0 < t₁₂ < T₁ + 1`.
  have hp₂_range : p₂ ∈ Set.range γ₁ := by rwa [← hmin₁.2.2.2.1]
  obtain ⟨t₀_raw, ht₀_raw⟩ := hp₂_range
  obtain ⟨k, hk_mem, _⟩ := existsUnique_add_zsmul_mem_Ico hT₁ t₀_raw 0
  let t₁₂ : ℝ := (t₀_raw + k • T₁) + T₁
  have ht₁₂_pos : 0 < t₁₂ := by dsimp [t₁₂]; linarith [hk_mem.1]
  have ht₁₂_eq : γ₁ t₁₂ = p₂ := by
    dsimp [t₁₂]
    have hper : Function.Periodic γ₁ T₁ := hmin₁.2.2.1
    calc γ₁ (t₀_raw + k • T₁ + T₁) = γ₁ (t₀_raw + k • T₁) := hper _
      _ = γ₁ t₀_raw := hper.zsmul k t₀_raw
      _ = p₂ := ht₀_raw
  -- Smooth flow around `γ₁` on `(-1, t₁₂ + 1)`
  obtain ⟨qf⟩ := exists_quadFlow (X₀ := X) (a := -1) (b := t₁₂ + 1) (by linarith) (by linarith)
    hγ₁0 (fun t _ => hmin₁.2.1 t)
  obtain ⟨UX, hUX_open, hUX_mem, Ux, hUx_open, hUx_mem, hflow_cdOn, hflow_0, hflow_ode⟩ :=
    quadFlow_contDiffOn_open (by linarith : (-1 : ℝ) < 0) (by linarith : (0 : ℝ) < t₁₂ + 1) qf
      (a' := -(1 / 2)) (b' := t₁₂ + 1 / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  have hopen_flow : IsOpen (Set.Ioo (-(1 / 2)) (t₁₂ + 1 / 2) ×ˢ (UX ×ˢ Ux)) :=
    isOpen_Ioo.prod (hUX_open.prod hUx_open)
  -- Transition time `σ(s)` solving `det2 (qf.flow (X, p₁ + s • n₁) t - p₂) n₂ = 0` near `(0, t₁₂)`
  let Ψ : ℝ × ℝ → ℝ := fun q => det2 (qf.flow (X, p₁ + q.1 • n₁) q.2 - p₂) n₂
  have hΨ_cd_on : ∀ q : ℝ × ℝ, q.2 ∈ Set.Ioo (-(1 / 2)) (t₁₂ + 1 / 2) → p₁ + q.1 • n₁ ∈ Ux →
      ContDiffAt ℝ (⊤ : ℕ∞) Ψ q := by
    intro ⟨s, t⟩ ht hx
    have hfl_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ × QuadField × (ℝ × ℝ) => qf.flow r.2 r.1) (t, X, p₁ + s • n₁) :=
      hflow_cdOn.contDiffAt (hopen_flow.mem_nhds ⟨ht, hUX_mem, hx⟩)
    have hcomp := hfl_at.comp (s, t) (by fun_prop : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (q.2, X, p₁ + q.1 • n₁)) (s, t))
    have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (qf.flow (X, p₁ + q.1 • n₁) q.2).1) (s, t) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt.comp _ hcomp
    have hc2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (qf.flow (X, p₁ + q.1 • n₁) q.2).2) (s, t) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt.comp _ hcomp
    have hdiff := ((hc1.sub (contDiffAt_const (c := p₂.1))).mul (contDiffAt_const (c := n₂.2))).sub
      ((hc2.sub (contDiffAt_const (c := p₂.2))).mul (contDiffAt_const (c := n₂.1)))
    simpa [Ψ, det2_apply] using hdiff
  have hΨ_cd₀ : ContDiffAt ℝ (⊤ : ℕ∞) Ψ (0, t₁₂) :=
    hΨ_cd_on (0, t₁₂) ⟨by linarith, by linarith⟩ (by simpa using hUx_mem)
  have hΨ_0 : Ψ (0, t₁₂) = 0 := by
    dsimp [Ψ]; rw [zero_smul, add_zero, qf.flow_self t₁₂ ⟨by linarith, by linarith⟩, ht₁₂_eq, sub_self]
    simp [det2_apply]
  have hΨ_t_deriv : ∀ (s t : ℝ), p₁ + s • n₁ ∈ Ux → t ∈ Set.Ioo (-(1 : ℝ)) (t₁₂ + 1) →
      HasDerivAt (fun r => Ψ (s, r)) (det2 (X.eval (qf.flow (X, p₁ + s • n₁) t)) n₂) t := fun s t hx ht =>
    hasDerivAt_det2_sub (hflow_ode (X, p₁ + s • n₁) ⟨hUX_mem, hx⟩ t ht)
  have hΨ_inr_one : ∀ (s t : ℝ), ContDiffAt ℝ (⊤ : ℕ∞) Ψ (s, t) →
      p₁ + s • n₁ ∈ Ux → t ∈ Set.Ioo (-(1 : ℝ)) (t₁₂ + 1) →
      (fderiv ℝ Ψ (s, t) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
        det2 (X.eval (qf.flow (X, p₁ + s • n₁) t)) n₂ := by
    intro s t hcd hx ht
    have hinr : HasFDerivAt (fun r : ℝ => (s, r)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
      ((hasFDerivAt_const s t).prodMk (hasFDerivAt_id t)).congr_fderiv
        (ContinuousLinearMap.ext fun w => by simp)
    exact (((hcd.differentiableAt (by simp)).hasFDerivAt.comp t hinr).hasDerivAt).unique (hΨ_t_deriv s t hx ht)
  have hInv₀ : (fderiv ℝ Ψ (0, t₁₂) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    apply isInvertible_of_apply_one_ne_zero
    rw [hΨ_inr_one 0 t₁₂ hΨ_cd₀ (by simpa using hUx_mem) ⟨by linarith, by linarith⟩]
    rw [zero_smul, add_zero, qf.flow_self t₁₂ ⟨by linarith, by linarith⟩, ht₁₂_eq]
    exact htrans₂
  have hpn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let σ : ℝ → ℝ := hΨ_cd₀.implicitFunction hpn hInv₀
  have hσ_0 : σ 0 = t₁₂ := hΨ_cd₀.implicitFunction_apply_self hpn hInv₀
  have hσ_cd₀ : ContDiffAt ℝ (⊤ : ℕ∞) σ 0 := hΨ_cd₀.contDiffAt_implicitFunction hpn hInv₀
  have hσ_imp : ∀ᶠ s in 𝓝 (0 : ℝ), Ψ (s, σ s) = 0 := by
    simpa [hΨ_0] using hΨ_cd₀.eventually_apply_implicitFunction hpn hInv₀
  have hσ_cont : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt σ s := by
    obtain ⟨Uσ, hUσ, hUσ_cd⟩ := (hσ_cd₀.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn le_rfl (by simp)
    rcases mem_nhds_iff.1 hUσ with ⟨Vσ, hVσ_sub, hVσ_open, hVσ_mem⟩
    refine Filter.eventually_of_mem (hVσ_open.mem_nhds hVσ_mem) fun s hs =>
      hUσ_cd.continuousOn.continuousAt (mem_nhds_iff.2 ⟨Vσ, hVσ_sub, hVσ_open, hs⟩)
  -- Define `phi s` as the `n₂`-coordinate of `qf.flow (X, p₁ + s • n₁) (σ s) - p₂`
  let phi : ℝ → ℝ := fun s =>
    (n₂.1 * ((qf.flow (X, p₁ + s • n₁) (σ s)).1 - p₂.1) +
     n₂.2 * ((qf.flow (X, p₁ + s • n₁) (σ s)).2 - p₂.2)) / (n₂.1 ^ 2 + n₂.2 ^ 2)
  have hphi0 : phi 0 = 0 := by
    dsimp [phi]; rw [hσ_0, zero_smul, add_zero, qf.flow_self t₁₂ ⟨by linarith, by linarith⟩, ht₁₂_eq]
    simp
  -- Neighborhood `Ioo (-δ) δ` where everything stays in domain and `σ` is `ContDiffOn ℝ (⊤ : ℕ∞)`
  have hgood_nhds : ∀ᶠ s in 𝓝 (0 : ℝ),
      s ∈ Set.Ioo (-min δ₁ δ₂) (min δ₁ δ₂) ∧
      p₁ + s • n₁ ∈ Ux ∧
      σ s ∈ Set.Ioo 0 (t₁₂ + 1 / 2) ∧
      Ψ (s, σ s) = 0 ∧
      ContinuousAt σ s ∧
      det2 (X.eval (qf.flow (X, p₁ + s • n₁) (σ s))) n₂ ≠ 0 := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Set.Ioo (-min δ₁ δ₂) (min δ₁ δ₂) :=
      isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 (lt_min hδ₁ hδ₂), lt_min hδ₁ hδ₂⟩
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), p₁ + s • n₁ ∈ Ux :=
      (by fun_prop : ContinuousAt (fun s : ℝ => p₁ + s • n₁) 0) (by simpa using hUx_open.mem_nhds hUx_mem)
    have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), σ s ∈ Set.Ioo 0 (t₁₂ + 1 / 2) :=
      hσ_cd₀.continuousAt (hσ_0.symm ▸ isOpen_Ioo.mem_nhds ⟨ht₁₂_pos, by linarith⟩)
    have h6 : ∀ᶠ s in 𝓝 (0 : ℝ), det2 (X.eval (qf.flow (X, p₁ + s • n₁) (σ s))) n₂ ≠ 0 := by
      have hfl_cont : ContinuousAt (fun s : ℝ => qf.flow (X, p₁ + s • n₁) (σ s)) 0 := by
        let G_fl : ℝ × QuadField × (ℝ × ℝ) → ℝ × ℝ := fun r => qf.flow r.2 r.1
        let g_fl : ℝ → ℝ × QuadField × (ℝ × ℝ) := fun s => (σ s, X, p₁ + s • n₁)
        have hfl_at : ContDiffAt ℝ (⊤ : ℕ∞) G_fl (σ 0, X, p₁ + (0 : ℝ) • n₁) :=
          hflow_cdOn.contDiffAt (hopen_flow.mem_nhds
            ⟨⟨by linarith [hσ_0], by linarith [hσ_0]⟩, hUX_mem, by simpa using hUx_mem⟩)
        have hsub : ContinuousAt g_fl 0 :=
          hσ_cd₀.continuousAt.prodMk (continuousAt_const.prodMk (by fun_prop))
        exact hfl_at.continuousAt.comp (f := g_fl) (g := G_fl) hsub
      have hdet_cont : ContinuousAt (fun s : ℝ => det2 (X.eval (qf.flow (X, p₁ + s • n₁) (σ s))) n₂) 0 := by
        have hev := continuousAt_quadField_eval_comp (continuousAt_const (y := X)) hfl_cont
        exact ((continuousAt_fst.comp hev).mul continuousAt_const).sub ((continuousAt_snd.comp hev).mul continuousAt_const)
      refine hdet_cont.eventually_ne ?_
      dsimp; rw [hσ_0, zero_smul, add_zero, qf.flow_self t₁₂ ⟨by linarith, by linarith⟩, ht₁₂_eq]
      exact htrans₂
    exact h1.and (h2.and (h3.and (hσ_imp.and (hσ_cont.and h6))))
  obtain ⟨W_s, hW_s_mem, hW_s_prop⟩ := Filter.eventually_iff_exists_mem.1 hgood_nhds
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1 hW_s_mem
  have hδ_le_min : δ ≤ min δ₁ δ₂ := by
    by_contra hlt
    push Not at hlt
    have hmem := (hW_s_prop ((min δ₁ δ₂ + δ) / 2) (hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith [lt_min hδ₁ hδ₂])]
      linarith))).1
    linarith [hmem.2]
  have hδ_le1 : δ ≤ δ₁ := hδ_le_min.trans (min_le_left _ _)
  have hδ_le2 : δ ≤ δ₂ := hδ_le_min.trans (min_le_right _ _)
  have hσ_cdOn : ContDiffOn ℝ (⊤ : ℕ∞) σ (Set.Ioo (-δ) δ) := by
    rw [isOpen_Ioo.contDiffOn_iff]
    intro s hs
    have hs_W : s ∈ W_s := hδ_sub (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hs)
    obtain ⟨_, hx_s, hσ_s, hΨ_s, hσ_cont_s, hdet_s⟩ := hW_s_prop s hs_W
    have hΨ_cd_s : ContDiffAt ℝ (⊤ : ℕ∞) Ψ (s, σ s) :=
      hΨ_cd_on (s, σ s) ⟨by linarith [hσ_s.1], hσ_s.2⟩ hx_s
    have hInv_s : (fderiv ℝ Ψ (s, σ s) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
      apply isInvertible_of_apply_one_ne_zero
      rw [hΨ_inr_one s (σ s) hΨ_cd_s hx_s ⟨by linarith [hσ_s.1], by linarith [hσ_s.2]⟩]
      exact hdet_s
    let σ₁ := hΨ_cd_s.implicitFunction hpn hInv_s
    have hev : σ =ᶠ[𝓝 s] σ₁ := by
      have hpair : Tendsto (fun u : ℝ => (u, σ u)) (𝓝 s) (𝓝 (s, σ s)) :=
        continuousAt_id.prodMk hσ_cont_s
      have hiff := hpair.eventually (hΨ_cd_s.eventually_apply_eq_iff_implicitFunction hpn hInv_s)
      filter_upwards [isOpen_Ioo.mem_nhds hs, hiff] with u hu1 hu2
      have hu_W : u ∈ W_s := hδ_sub (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hu1)
      have hΨ_u : Ψ (u, σ u) = 0 := (hW_s_prop u hu_W).2.2.2.1
      exact (hu2.1 (by rw [hΨ_u, hΨ_s])).symm
    exact (hΨ_cd_s.contDiffAt_implicitFunction hpn hInv_s).congr_of_eventuallyEq hev
  have hphi_cdOn : ContDiffOn ℝ (⊤ : ℕ∞) phi (Set.Ioo (-δ) δ) := by
    rw [isOpen_Ioo.contDiffOn_iff]
    intro s hs
    have hs_W : s ∈ W_s := hδ_sub (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hs)
    obtain ⟨_, hx_s, hσ_s, _, _, _⟩ := hW_s_prop s hs_W
    have hσ_at : ContDiffAt ℝ (⊤ : ℕ∞) σ s := hσ_cdOn.contDiffAt (isOpen_Ioo.mem_nhds hs)
    have hfl_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ × QuadField × (ℝ × ℝ) => qf.flow r.2 r.1)
        (σ s, X, p₁ + s • n₁) :=
      hflow_cdOn.contDiffAt (hopen_flow.mem_nhds ⟨⟨by linarith [hσ_s.1], hσ_s.2⟩, hUX_mem, hx_s⟩)
    have hcomp := hfl_at.comp s (hσ_at.prodMk (contDiffAt_const.prodMk (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))))
    have hc1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt.comp _ hcomp
    have hc2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt.comp _ hcomp
    exact ((contDiffAt_const.mul (hc1.sub contDiffAt_const)).add
      (contDiffAt_const.mul (hc2.sub contDiffAt_const))).div_const (n₂.1 ^ 2 + n₂.2 ^ 2)
  -- `deriv phi 0 ≠ 0` by differentiating `s ↦ qf.flow (X, p₁ + s • n₁) (σ s) = p₂ + phi s • n₂` at `s = 0`
  have hphi_eq_flow : ∀ s ∈ Set.Ioo (-δ) δ, qf.flow (X, p₁ + s • n₁) (σ s) = p₂ + phi s • n₂ := by
    intro s hs
    have hs_W : s ∈ W_s := hδ_sub (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hs)
    exact eq_add_smul_of_det2_sub_eq_zero hn₂_ne (hW_s_prop s hs_W).2.2.2.1
  have hderiv_phi0 : deriv phi 0 ≠ 0 := by
    have hσ_at : HasDerivAt σ (deriv σ 0) 0 :=
      (hσ_cdOn.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩)).differentiableAt (by simp) |>.hasDerivAt
    have hphi_at : HasDerivAt phi (deriv phi 0) 0 :=
      (hphi_cdOn.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩)).differentiableAt (by simp) |>.hasDerivAt
    have hfl_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ × QuadField × (ℝ × ℝ) => qf.flow r.2 r.1) (t₁₂, X, p₁) :=
      hflow_cdOn.contDiffAt (hopen_flow.mem_nhds ⟨⟨by linarith, by linarith⟩, hUX_mem, hUx_mem⟩)
    -- Partial derivatives of `(x, t) ↦ qf.flow (X, x) t` at `(p₁, t₁₂)`
    let Φ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q => qf.flow (X, q.1) q.2
    have hΦ_at : DifferentiableAt ℝ Φ (p₁, t₁₂) :=
      DifferentiableAt.comp (p₁, t₁₂) (g := fun r : ℝ × QuadField × (ℝ × ℝ) => qf.flow r.2 r.1)
        (hfl_at.differentiableAt (by simp))
        (by fun_prop : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ => (q.2, X, q.1)) (p₁, t₁₂))
    have hDx : fderiv ℝ (fun x => qf.flow (X, x) t₁₂) p₁ =
        fderiv ℝ Φ (p₁, t₁₂) ∘L ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ := by
      have hinl : HasFDerivAt (fun x : ℝ × ℝ => (x, t₁₂)) (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) p₁ :=
        ((hasFDerivAt_id p₁).prodMk (hasFDerivAt_const t₁₂ p₁)).congr_fderiv
          (ContinuousLinearMap.ext fun w => by simp)
      exact (hΦ_at.hasFDerivAt.comp p₁ hinl).fderiv
    have hDt : deriv (fun t => qf.flow (X, p₁) t) t₁₂ =
        (fderiv ℝ Φ (p₁, t₁₂) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) 1 := by
      have hinr : HasFDerivAt (fun t : ℝ => (p₁, t)) (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) t₁₂ :=
        ((hasFDerivAt_const p₁ t₁₂).prodMk (hasFDerivAt_id t₁₂)).congr_fderiv
          (ContinuousLinearMap.ext fun w => by simp)
      exact ((hΦ_at.hasFDerivAt.comp t₁₂ hinr).hasDerivAt).deriv
    have hDt_val : deriv (fun t => qf.flow (X, p₁) t) t₁₂ = X.eval p₂ := by
      have hd := hflow_ode (X, p₁) ⟨hUX_mem, hUx_mem⟩ t₁₂ ⟨by linarith, by linarith⟩
      rw [qf.flow_self t₁₂ ⟨by linarith, by linarith⟩, ht₁₂_eq] at hd
      exact hd.deriv
    have h_lhs_deriv : HasDerivAt (fun s => qf.flow (X, p₁ + s • n₁) (σ s))
        ((fderiv ℝ (fun x => qf.flow (X, x) t₁₂) p₁) n₁ + (deriv σ 0) • (X.eval p₂)) 0 := by
      have harg : HasDerivAt (fun s : ℝ => (p₁ + s • n₁, σ s)) (n₁, deriv σ 0) 0 := by
        have hlin : HasDerivAt (fun s : ℝ => p₁ + s • n₁) n₁ 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n₁).const_add p₁
        exact hlin.prodMk hσ_at
      have hΦ_fd : HasFDerivAt Φ (fderiv ℝ Φ (p₁, t₁₂)) (p₁ + (0 : ℝ) • n₁, σ 0) := by
        simpa [hσ_0] using hΦ_at.hasFDerivAt
      have hcomp := hΦ_fd.comp_hasDerivAt 0 harg
      have hsplit : (n₁, deriv σ 0) = ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ n₁ +
          (deriv σ 0) • ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ 1 := by
        ext <;> simp
      convert hcomp using 1
      · rfl
      · rw [hsplit, map_add, map_smul, hDx, ← ContinuousLinearMap.comp_apply,
            ← ContinuousLinearMap.comp_apply, ← hDt, hDt_val]
    have h_rhs_deriv : HasDerivAt (fun s => p₂ + phi s • n₂) ((deriv phi 0) • n₂) 0 := by
      simpa using (hphi_at.smul_const n₂).const_add p₂
    have hev_eq : (fun s => qf.flow (X, p₁ + s • n₁) (σ s)) =ᶠ[𝓝 0] (fun s => p₂ + phi s • n₂) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩) hphi_eq_flow
    have hvec_eq : (fderiv ℝ (fun x => qf.flow (X, x) t₁₂) p₁) n₁ + (deriv σ 0) • (X.eval p₂) =
        (deriv phi 0) • n₂ := (h_lhs_deriv.congr_of_eventuallyEq hev_eq.symm).unique h_rhs_deriv
    -- Also `(D_x qf.flow(X, ·, t₁₂))(p₁) (X.eval p₁) = X.eval p₂` by differentiating `qf.flow (X, γ₁ ε) t₁₂ = γ₁ (t₁₂ + ε)`
    have hDx_tan : (fderiv ℝ (fun x => qf.flow (X, x) t₁₂) p₁) (X.eval p₁) = X.eval p₂ := by
      have hLHS : HasDerivAt (fun ε => qf.flow (X, γ₁ ε) t₁₂)
          ((fderiv ℝ (fun x => qf.flow (X, x) t₁₂) p₁) (X.eval p₁)) 0 := by
        have hfl_x : HasFDerivAt (fun x => qf.flow (X, x) t₁₂)
            (fderiv ℝ (fun x => qf.flow (X, x) t₁₂) p₁) p₁ := by
          have hinl : HasFDerivAt (fun x : ℝ × ℝ => (x, t₁₂)) (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) p₁ :=
            ((hasFDerivAt_id p₁).prodMk (hasFDerivAt_const t₁₂ p₁)).congr_fderiv
              (ContinuousLinearMap.ext fun w => by simp)
          rw [hDx]
          exact hΦ_at.hasFDerivAt.comp p₁ hinl
        have hγ_at : HasDerivAt γ₁ (X.eval p₁) 0 := by simpa [hγ₁0] using hmin₁.2.1 0
        have hfl_x' : HasFDerivAt (fun x => qf.flow (X, x) t₁₂)
            (fderiv ℝ (fun x => qf.flow (X, x) t₁₂) p₁) (γ₁ 0) := by
          rw [hγ₁0]; exact hfl_x
        exact hfl_x'.comp_hasDerivAt (0 : ℝ) hγ_at
      have hRHS : HasDerivAt (fun ε => γ₁ (t₁₂ + ε)) (X.eval p₂) 0 := by
        have hd := (hmin₁.2.1 (t₁₂ + 0)).comp_const_add t₁₂ 0
        simpa [ht₁₂_eq] using hd
      have hev_shift : (fun ε => qf.flow (X, γ₁ ε) t₁₂) =ᶠ[𝓝 0] (fun ε => γ₁ (t₁₂ + ε)) := by
        have hγ_Ux : ∀ᶠ ε in 𝓝 (0 : ℝ), γ₁ ε ∈ Ux :=
          (hmin₁.2.1 0).continuousAt (by simpa [hγ₁0] using hUx_open.mem_nhds hUx_mem)
        filter_upwards [hγ_Ux] with ε hε_Ux
        refine quadField_ode_unique (X := X) isPreconnected_Icc (left_mem_Icc.2 ht₁₂_pos.le)
          (fun t ht => (hflow_ode (X, γ₁ ε) ⟨hUX_mem, hε_Ux⟩ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt)
          (fun t _ => ((hmin₁.2.1 (t + ε)).comp_add_const t ε).hasDerivWithinAt)
          (by rw [hflow_0 (X, γ₁ ε) ⟨hUX_mem, hε_Ux⟩, zero_add]) t₁₂ (right_mem_Icc.2 ht₁₂_pos.le)
      exact (hLHS.congr_of_eventuallyEq hev_shift.symm).unique hRHS
    -- Take `det2 (X.eval p₂) ·` on `hvec_eq` and apply `qf.flow_liouville t₁₂`!
    have hdet_eq : det2 (X.eval p₂) ((fderiv ℝ (fun x => qf.flow (X, x) t₁₂) p₁) n₁ + (deriv σ 0) • (X.eval p₂)) =
        det2 (X.eval p₂) ((deriv phi 0) • n₂) := congrArg (det2 (X.eval p₂)) hvec_eq
    have hdet_lhs : det2 (X.eval p₂) ((fderiv ℝ (fun x => qf.flow (X, x) t₁₂) p₁) n₁ + (deriv σ 0) • (X.eval p₂)) =
        Real.exp (∫ s in (0 : ℝ)..t₁₂, X.div (γ₁ s)) * det2 (X.eval p₁) n₁ := by
      have hlin : det2 (X.eval p₂) ((fderiv ℝ (fun x => qf.flow (X, x) t₁₂) p₁) n₁ + (deriv σ 0) • (X.eval p₂)) =
          det2 (X.eval p₂) ((fderiv ℝ (fun x => qf.flow (X, x) t₁₂) p₁) n₁) := by
        simp only [det2_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hlin, ← hDx_tan, det2_map_eq_det2_mul, qf.flow_liouville t₁₂ ⟨by linarith, by linarith⟩]
    have hdet_rhs : det2 (X.eval p₂) ((deriv phi 0) • n₂) = deriv phi 0 * det2 (X.eval p₂) n₂ := by
      simp only [det2_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hprod_eq : Real.exp (∫ s in (0 : ℝ)..t₁₂, X.div (γ₁ s)) * det2 (X.eval p₁) n₁ =
        deriv phi 0 * det2 (X.eval p₂) n₂ := by
      rw [← hdet_lhs, ← hdet_rhs, hdet_eq]
    intro h0
    rw [h0, zero_mul] at hprod_eq
    exact mul_ne_zero (Real.exp_ne_zero _) htrans₁ hprod_eq
  -- Finally prove the conjugacy `(fun s => phi (P₁ s)) =ᶠ[𝓝 0] (fun s => P₂ (phi s))`!
  have hconj : (fun s => phi (P₁ s)) =ᶠ[𝓝 0] (fun s => P₂ (phi s)) := by
    have hP₁_cont : ContinuousAt P₁ 0 :=
      hP₁_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ₁, hδ₁⟩)
    have hτ₁_cont : ContinuousAt τ₁ 0 :=
      hτ₁_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ₁, hδ₁⟩)
    have hP₂_cont : ContinuousAt P₂ 0 :=
      hP₂_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ₂, hδ₂⟩)
    have hτ₂_cont : ContinuousAt τ₂ 0 :=
      hτ₂_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ₂, hδ₂⟩)
    have hphi_cont : ContinuousAt phi 0 :=
      hphi_cdOn.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩)
    have hσ_cont0 : ContinuousAt σ 0 :=
      hσ_cdOn.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩)
    -- At `s = 0`, `σ(P₁ 0) + τ₁ 0 = t₁₂ + T₁` and `σ 0 + τ₂ (phi 0) = t₁₂ + T₂`; by uniqueness of returns to `(p₂, n₂)`!
    -- Even better: compare forward integral curves starting at `p₁ + s • n₁` along `γ₁_s`:
    -- Path A: `0 → τ₁ s → τ₁ s + σ (P₁ s)` hits `p₂ + phi(P₁ s) • n₂` at time `τ₁ s + σ (P₁ s)`.
    -- Path B: `0 → σ s → σ s + τ₂ (phi s)` hits `p₂ + P₂(phi s) • n₂` at time `σ s + τ₂ (phi s)`.
    -- Wait: we only know `σ s < τ₁ s + ...` — what if `t₁₂ > T₁` (we added `T₁` so `σ 0 = t₁₂ ≥ T₁`!)?
    -- Wait: `t₁₂ ≥ T₁` means at `s = 0`, the time `t₁₂` already crossed `p₁` once (Wait: we shifted `t₁₂` by `+ T₁` so `0 < t₁₂`!).
    -- Does the first-hit time `τ₂(phi s)` allow `σ s + τ₂(phi s)` to equal `τ₁ s + σ(P₁ s)`?
    -- YES! Look: along the orbit starting at `p₁ + s • n₁` at time `0`:
    -- At time `σ s`, it is at `p₂ + phi s • n₂`.
    -- From there, at time `σ s + τ₂(phi s)`, it returns to `p₂ + P₂(phi s) • n₂`, with NO hits to `(p₂, n₂)` in `(σ s, σ s + τ₂(phi s))`.
    -- Meanwhile, at time `τ₁ s`, it is at `p₁ + P₁ s • n₁`. From there, after time `σ(P₁ s)`, at total time `τ₁ s + σ(P₁ s)`, it hits `p₂ + phi(P₁ s) • n₂`!
    -- Wait: are `σ s + τ₂(phi s)` and `τ₁ s + σ(P₁ s)` near `t₁₂ + T₁`?
    -- Notice at `s = 0`: `T₂` is the MINIMAL period of `γ₂` (`p₂`) AND `T₁` is the MINIMAL period of `γ₁` (`p₁`), SO `T₁ = T₂`!!
    have hT₁₂_eq : T₁ = T₂ := by
      -- Both `T₁` and `T₂` are minimal positive periods of the SAME orbit `Γ`!
      have hper₁' : ∀ t, γ₂ (t + T₁) = γ₂ t := by
        obtain ⟨u, hu⟩ : ∃ u, γ₁ u = γ₂ 0 := by
          have : γ₂ 0 ∈ Set.range γ₁ := by rw [← hmin₁.2.2.2.1, hmin₂.2.2.2.1]; exact ⟨0, rfl⟩
          exact this
        intro t
        have heq : ∀ r, γ₂ r = γ₁ (r + u) := quadField_ode_unique_univ (t₀ := 0) hmin₂.2.1
          (fun x => (hmin₁.2.1 (x + u)).comp_add_const x u) (by rw [zero_add, hu])
        rw [heq (t + T₁), heq t, add_right_comm, hmin₁.2.2.1]
      have hper₂' : ∀ t, γ₁ (t + T₂) = γ₁ t := by
        obtain ⟨u, hu⟩ : ∃ u, γ₂ u = γ₁ 0 := by
          have : γ₁ 0 ∈ Set.range γ₂ := by rw [← hmin₂.2.2.2.1, hmin₁.2.2.2.1]; exact ⟨0, rfl⟩
          exact this
        intro t
        have heq : ∀ r, γ₁ r = γ₂ (r + u) := quadField_ode_unique_univ (t₀ := 0) hmin₁.2.1
          (fun x => (hmin₂.2.1 (x + u)).comp_add_const x u) (by rw [zero_add, hu])
        rw [heq (t + T₂), heq t, add_right_comm, hmin₂.2.2.1]
      -- Minimal period property `hmin₁.2.2.2.2` and `hmin₂.2.2.2.2` forces `T₁ = T₂`!
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hmin₂.2.2.2.2.2 T₁ hT₁ hper₁', hlt]
      · linarith [hmin₁.2.2.2.2.2 T₂ hT₂ hper₂', hgt]
    -- Also `σ 0 = t₁₂`. Near `0`, show `σ s < τ₁ s + σ (P₁ s)` AND `τ₂ (phi s)` is the FIRST return after `σ s`!
    -- Wait: what if `t₁₂ ≥ T₁` (`σ s ≥ τ₁ s`)? Doesn't matter! Look at `0 < τ₁ s` AND `0 < σ (P₁ s)`:
    -- Path 1 gives hit at `t_A := τ₁ s + σ (P₁ s)` with `|t_A - (T₁ + t₁₂)| < ...`.
    -- Path 2 gives hit at `t_B := σ s + τ₂ (phi s)` with `|t_B - (t₁₂ + T₂)| < ...` (`T₁ = T₂`!).
    -- Wait: at `s = 0`, `t_A(0) = t_B(0) = t₁₂ + T₁`!
    -- And EVERY `t` near `t₁₂ + T₁` where the forward flow hits `p₂ + ℝ • n₂` MUST equal `t_B`!
    -- Why? Because at `t_B = σ s + τ₂ (phi s)`, `∂_t|_{t=t_B} det2 (flow(p₁ + s n₁, t) - p₂) n₂ ≠ 0`!
    -- Even better: `t ↦ det2 (x_s(t) - p₂) n₂` has nonzero derivative along `[t₁₂ + T₁ - ε', t₁₂ + T₁ + ε']`, so ONLY ONE zero near `t₁₂ + T₁`!
    -- Let `x_s(t)` be the global forward ODE solution starting at `p₁ + s • n₁` (defined via `IsFirstReturnMap` + `qf`!).
    -- Actually, we can build `γ_s` on `[0, τ₁ s + σ(P₁ s) + 1]` by gluing `γ₁_s` on `[0, τ₁ s]` with `qf.flow(X, p₁ + P₁ s • n₁)` shifted by `τ₁ s`!
    -- AND compare with `qf.flow(X, p₁ + s • n₁)` glued with `γ₂_{phi s}` shifted by `σ s`!
    -- By ODE uniqueness, the glued curves agree everywhere on `[0, min t_A t_B]`!
    -- And since BOTH `t_A` and `t_B` approach `t₁₂ + T₁` as `s → 0`, near `s = 0` BOTH `t_A - σ s` and `τ₂(phi s)` are in `(0, τ₂(phi s) + ε')`? Even simpler: `|t_A - t_B| < ε'` where on `(t_B - ε', t_B + ε')`, `t ↦ det2 (γ(t) - p₂) n₂` has derivative `≠ 0`!
    -- Therefore by Rolle (`exists_deriv_eq_zero`), `t_A = t_B`, and `p₂ + phi(P₁ s) • n₂ = p₂ + P₂(phi s) • n₂`, so `phi(P₁ s) = P₂(phi s)`!!
    obtain ⟨qf_big⟩ := exists_quadFlow (X₀ := X) (a := -1) (b := t₁₂ + T₁ + 1)
      (by linarith) (by linarith) hγ₁0 (fun t _ => hmin₁.2.1 t)
    have hbig_cont : ∀ t ∈ Set.Icc (t₁₂ + T₁ - 1 / 2) (t₁₂ + T₁ + 1 / 2),
        ContinuousAt (fun q : (QuadField × ℝ) × ℝ =>
          det2 (q.1.1.eval (qf_big.flow (q.1.1, p₁ + q.1.2 • n₁) q.2)) n₂) ((X, 0), t) := by
      intro t ht
      let G_fl : ℝ × QuadField × (ℝ × ℝ) → ℝ × ℝ := fun r => qf_big.flow r.2 r.1
      let g_fl : (QuadField × ℝ) × ℝ → ℝ × QuadField × (ℝ × ℝ) := fun q => (q.2, q.1.1, p₁ + q.1.2 • n₁)
      have hfl := (qf_big.flow_joint_contDiffAt t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt
      have hfl₀ : ContinuousAt G_fl (t, X, p₁ + (0 : ℝ) • n₁) := by simpa using hfl
      have hsub : ContinuousAt g_fl ((X, 0), t) := by fun_prop
      have hfl' := hfl₀.comp (f := g_fl) (g := G_fl) hsub
      have hev := continuousAt_quadField_eval_comp (continuousAt_fst.comp continuousAt_fst) hfl'
      exact ((continuousAt_fst.comp hev).mul continuousAt_const).sub
        ((continuousAt_snd.comp hev).mul continuousAt_const)
    have hdet_at₀ : det2 (X.eval (qf_big.flow (X, p₁ + (0 : ℝ) • n₁) (t₁₂ + T₁))) n₂ ≠ 0 := by
      rw [zero_smul, add_zero, qf_big.flow_self (t₁₂ + T₁) ⟨by linarith, by linarith⟩,
        hmin₁.2.2.1, ht₁₂_eq]
      exact htrans₂
    obtain ⟨ε₀', hε₀', hball_ε₀'⟩ := Metric.continuousAt_iff.1
      (hbig_cont (t₁₂ + T₁) ⟨by linarith, by linarith⟩)
      (|det2 (X.eval (qf_big.flow (X, p₁ + (0 : ℝ) • n₁) (t₁₂ + T₁))) n₂| / 2)
      (half_pos (abs_pos.2 hdet_at₀))
    let ε' : ℝ := min (1 / 4) (ε₀' / 2)
    have hε'_pos : 0 < ε' := lt_min (by norm_num) (half_pos hε₀')
    have htube_big : ∀ t ∈ Set.Icc (t₁₂ + T₁ - ε') (t₁₂ + T₁ + ε'),
        det2 (X.eval (qf_big.flow (X, p₁ + (0 : ℝ) • n₁) t)) n₂ ≠ 0 := by
      intro t ht heq
      have hdist : dist ((X, (0 : ℝ)), t) ((X, (0 : ℝ)), t₁₂ + T₁) < ε₀' := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, abs_lt]
        have : ε' < ε₀' := (min_le_right _ _).trans_lt (half_lt_self hε₀')
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hbd := hball_ε₀' hdist
      rw [heq, Real.dist_eq, zero_sub, abs_neg] at hbd
      linarith [abs_nonneg (det2 (X.eval (qf_big.flow (X, p₁ + (0 : ℝ) • n₁) (t₁₂ + T₁))) n₂)]
    obtain ⟨δX_b, hδX_b, δs_b, hδs_b, htube_b⟩ :=
      compact_Icc_tube_ne_zero (by linarith : t₁₂ + T₁ - ε' ≤ t₁₂ + T₁ + ε')
        (fun t ht => hbig_cont t ⟨by linarith [ht.1, min_le_left (1 / 4 : ℝ) (ε₀' / 2)],
          by linarith [ht.2, min_le_left (1 / 4 : ℝ) (ε₀' / 2)]⟩)
        htube_big
    have hbig_0 : ∀ᶠ s in 𝓝 (0 : ℝ), qf_big.flow (X, p₁ + s • n₁) 0 = p₁ + s • n₁ :=
      (show Tendsto (fun s : ℝ => (X, p₁ + s • n₁)) (𝓝 0) (𝓝 (X, p₁)) from
        by simpa using (by fun_prop : ContinuousAt (fun s : ℝ => (X, p₁ + s • n₁)) 0).tendsto).eventually
        qf_big.flow_zero
    have hbig_ode : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Set.Ioo (-1 : ℝ) (t₁₂ + T₁ + 1),
        HasDerivAt (qf_big.flow (X, p₁ + s • n₁))
          (X.eval (qf_big.flow (X, p₁ + s • n₁) t)) t :=
      (show Tendsto (fun s : ℝ => (X, p₁ + s • n₁)) (𝓝 0) (𝓝 (X, p₁)) from
        by simpa using (by fun_prop : ContinuousAt (fun s : ℝ => (X, p₁ + s • n₁)) 0).tendsto).eventually
        qf_big.flow_hasDerivAt
    have hs_lim : ∀ᶠ s in 𝓝 (0 : ℝ),
        s ∈ Set.Ioo (-δ) δ ∧ s ∈ Set.Ioo (-δs_b) δs_b ∧
        P₁ s ∈ Set.Ioo (-δ) δ ∧ phi s ∈ Set.Ioo (-δ₂) δ₂ ∧
        |τ₁ s + σ (P₁ s) - (t₁₂ + T₁)| < ε' ∧
        |σ s + τ₂ (phi s) - (t₁₂ + T₁)| < ε' ∧
        max 0 (T₁ - 1 / 4) < τ₁ s ∧ 0 < σ (P₁ s) ∧ 0 < σ s ∧ max 0 (T₁ - 1 / 4) < τ₂ (phi s) := by
      have ht_A : Tendsto (fun s => τ₁ s + σ (P₁ s)) (𝓝 0) (𝓝 (T₁ + t₁₂)) := by
        simpa [hτ₁0, hP₁0, hσ_0] using hτ₁_cont.tendsto.add (hσ_cont0.tendsto.comp
          (by simpa [hP₁0] using hP₁_cont.tendsto))
      have ht_B : Tendsto (fun s => σ s + τ₂ (phi s)) (𝓝 0) (𝓝 (t₁₂ + T₂)) := by
        simpa [hσ_0, hphi0, hτ₂0] using hσ_cont0.tendsto.add (hτ₂_cont.tendsto.comp
          (by simpa [hphi0] using hphi_cont.tendsto))
      have ht_B' : Tendsto (fun s => σ s + τ₂ (phi s)) (𝓝 0) (𝓝 (t₁₂ + T₁)) := by
        rwa [← hT₁₂_eq] at ht_B
      have hP₁_t : Tendsto P₁ (𝓝 0) (𝓝 0) := by simpa [hP₁0] using hP₁_cont.tendsto
      have hphi_t : Tendsto phi (𝓝 0) (𝓝 0) := by simpa [hphi0] using hphi_cont.tendsto
      have hf1 : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Set.Ioo (-δ) δ := isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩
      have hf2 : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Set.Ioo (-δs_b) δs_b := isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδs_b, hδs_b⟩
      have hf3 : ∀ᶠ s in 𝓝 (0 : ℝ), P₁ s ∈ Set.Ioo (-δ) δ :=
        hP₁_t (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩)
      have hf4 : ∀ᶠ s in 𝓝 (0 : ℝ), phi s ∈ Set.Ioo (-δ₂) δ₂ :=
        hphi_t (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ₂, hδ₂⟩)
      have hf5 : ∀ᶠ s in 𝓝 (0 : ℝ), |τ₁ s + σ (P₁ s) - (t₁₂ + T₁)| < ε' := by
        filter_upwards [ht_A (Metric.ball_mem_nhds (T₁ + t₁₂) hε'_pos)] with s hs
        simpa [Metric.mem_ball, Real.dist_eq, add_comm] using hs
      have hf6 : ∀ᶠ s in 𝓝 (0 : ℝ), |σ s + τ₂ (phi s) - (t₁₂ + T₁)| < ε' := by
        filter_upwards [ht_B' (Metric.ball_mem_nhds (t₁₂ + T₁) hε'_pos)] with s hs
        simpa [Metric.mem_ball, Real.dist_eq] using hs
      have hT₁_lt : max 0 (T₁ - 1 / 4) < T₁ := max_lt hT₁ (by linarith)
      have hf7 : ∀ᶠ s in 𝓝 (0 : ℝ), max 0 (T₁ - 1 / 4) < τ₁ s :=
        hτ₁_cont.tendsto (by rw [hτ₁0]; exact Ioi_mem_nhds hT₁_lt)
      have hf8 : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < σ (P₁ s) :=
        (hσ_cont0.tendsto.comp hP₁_t) (by simpa [hσ_0] using Ioi_mem_nhds ht₁₂_pos)
      have hf9 : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < σ s :=
        hσ_cont0.tendsto (hσ_0.symm ▸ Ioi_mem_nhds ht₁₂_pos)
      have hf10 : ∀ᶠ s in 𝓝 (0 : ℝ), max 0 (T₁ - 1 / 4) < τ₂ (phi s) :=
        (hτ₂_cont.tendsto.comp hphi_t) (by rw [hτ₂0, ← hT₁₂_eq]; exact Ioi_mem_nhds hT₁_lt)
      exact hf1.and (hf2.and (hf3.and (hf4.and (hf5.and (hf6.and (hf7.and (hf8.and (hf9.and hf10))))))))
    filter_upwards [hbig_0, hbig_ode, hs_lim] with s hb0 hbode hs_all
    obtain ⟨hsδ, hsb, hP₁s_δ, hphis_δ₂, htA_b, htB_b, hτ₁_bd, hσPp, hσp, hτ₂_bd⟩ := hs_all
    have hτ₁p : 0 < τ₁ s := (le_max_left _ _).trans_lt hτ₁_bd
    have hτ₁_lo : T₁ - 1 / 4 < τ₁ s := (le_max_right _ _).trans_lt hτ₁_bd
    have hτ₂p : 0 < τ₂ (phi s) := (le_max_left _ _).trans_lt hτ₂_bd
    have hτ₂_lo : T₁ - 1 / 4 < τ₂ (phi s) := (le_max_right _ _).trans_lt hτ₂_bd
    have hP₁s_δ₁ : P₁ s ∈ Set.Ioo (-δ₁) δ₁ :=
      ⟨by linarith [hδ_le1, hP₁s_δ.1], by linarith [hδ_le1, hP₁s_δ.2]⟩
    have hs_δ₁ : s ∈ Set.Ioo (-δ₁) δ₁ :=
      ⟨by linarith [hδ_le1, hsδ.1], by linarith [hδ_le1, hsδ.2]⟩
    obtain ⟨γ₁s, hγ₁s_ode, hγ₁s_0, hγ₁s_ret, _, _⟩ := hret₁ s hs_δ₁
    obtain ⟨γ₂s, hγ₂s_ode, hγ₂s_0, hγ₂s_ret, _, _⟩ := hret₂ (phi s) hphis_δ₂
    have htA_lt : τ₁ s + σ (P₁ s) < t₁₂ + T₁ + 1 := by
      have := abs_lt.1 (by simpa [Real.dist_eq] using htA_b)
      linarith [min_le_left (1 / 4 : ℝ) (ε₀' / 2)]
    have htB_lt : σ s + τ₂ (phi s) < t₁₂ + T₁ + 1 := by
      have := abs_lt.1 (by simpa [Real.dist_eq] using htB_b)
      linarith [min_le_left (1 / 4 : ℝ) (ε₀' / 2)]
    have h_flow_τ₁ : qf_big.flow (X, p₁ + s • n₁) (τ₁ s) = p₁ + P₁ s • n₁ := by
      have huniq := quadField_ode_unique (X := X) isPreconnected_Icc (left_mem_Icc.2 hτ₁p.le)
        (fun t ht => (hbode t ⟨by linarith [ht.1], ht.2.trans_lt (by linarith)⟩).hasDerivWithinAt)
        (fun t ht => (hγ₁s_ode t ht).hasDerivWithinAt)
        (by rw [hb0, hγ₁s_0]) (τ₁ s) (right_mem_Icc.2 hτ₁p.le)
      rwa [hγ₁s_ret] at huniq
    have hP₁s_Ux : p₁ + P₁ s • n₁ ∈ Ux := (hW_s_prop (P₁ s) (hδ_sub
      (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hP₁s_δ))).2.1
    have hs_Ux : p₁ + s • n₁ ∈ Ux := (hW_s_prop s (hδ_sub
      (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hsδ))).2.1
    have hσP_lt : σ (P₁ s) < t₁₂ + 1 := by
      have := abs_lt.1 (by simpa [Real.dist_eq] using htA_b)
      linarith [min_le_left (1 / 4 : ℝ) (ε₀' / 2)]
    have hσ_lt : σ s < t₁₂ + 1 := by
      have := abs_lt.1 (by simpa [Real.dist_eq] using htB_b)
      linarith [min_le_left (1 / 4 : ℝ) (ε₀' / 2)]
    have h_flow_tA : qf_big.flow (X, p₁ + s • n₁) (τ₁ s + σ (P₁ s)) = p₂ + phi (P₁ s) • n₂ := by
      have huniq := quadField_ode_unique (X := X) isPreconnected_Icc (left_mem_Icc.2 hσPp.le)
        (fun t ht => ((hbode (τ₁ s + t) ⟨by linarith [hτ₁p, ht.1], by linarith [ht.2, htA_lt]⟩).comp_const_add (τ₁ s) t).hasDerivWithinAt)
        (fun t ht => (hflow_ode (X, p₁ + P₁ s • n₁) ⟨hUX_mem, hP₁s_Ux⟩ t
          ⟨by linarith [ht.1], ht.2.trans_lt hσP_lt⟩).hasDerivWithinAt)
        (by rw [add_zero, h_flow_τ₁, hflow_0 (X, p₁ + P₁ s • n₁) ⟨hUX_mem, hP₁s_Ux⟩])
        (σ (P₁ s)) (right_mem_Icc.2 hσPp.le)
      rw [huniq]
      exact hphi_eq_flow (P₁ s) hP₁s_δ
    have h_flow_σ : qf_big.flow (X, p₁ + s • n₁) (σ s) = p₂ + phi s • n₂ := by
      have huniq := quadField_ode_unique (X := X) isPreconnected_Icc (left_mem_Icc.2 hσp.le)
        (fun t ht => (hbode t ⟨by linarith [ht.1], ht.2.trans_lt (by linarith)⟩).hasDerivWithinAt)
        (fun t ht => (hflow_ode (X, p₁ + s • n₁) ⟨hUX_mem, hs_Ux⟩ t
          ⟨by linarith [ht.1], ht.2.trans_lt hσ_lt⟩).hasDerivWithinAt)
        (by rw [hb0, hflow_0 (X, p₁ + s • n₁) ⟨hUX_mem, hs_Ux⟩])
        (σ s) (right_mem_Icc.2 hσp.le)
      rw [huniq]
      exact hphi_eq_flow s hsδ
    have h_flow_tB : qf_big.flow (X, p₁ + s • n₁) (σ s + τ₂ (phi s)) = p₂ + P₂ (phi s) • n₂ := by
      have huniq := quadField_ode_unique (X := X) isPreconnected_Icc (left_mem_Icc.2 hτ₂p.le)
        (fun t ht => ((hbode (σ s + t) ⟨by linarith [hσp, ht.1], by linarith [ht.2, htB_lt]⟩).comp_const_add (σ s) t).hasDerivWithinAt)
        (fun t ht => (hγ₂s_ode t ht).hasDerivWithinAt)
        (by rw [add_zero, h_flow_σ, hγ₂s_0])
        (τ₂ (phi s)) (right_mem_Icc.2 hτ₂p.le)
      rwa [hγ₂s_ret] at huniq
    let tA : ℝ := τ₁ s + σ (P₁ s)
    let tB : ℝ := σ s + τ₂ (phi s)
    have htAB_eq : tA = tB := by
      let g : ℝ → ℝ := fun t => det2 (qf_big.flow (X, p₁ + s • n₁) t - p₂) n₂
      have hg_A : g tA = 0 := by dsimp only [g, tA]; rw [h_flow_tA, add_sub_cancel_left]; simp [det2_apply]; ring
      have hg_B : g tB = 0 := by dsimp only [g, tB]; rw [h_flow_tB, add_sub_cancel_left]; simp [det2_apply]; ring
      have htA_Icc : tA ∈ Set.Icc (t₁₂ + T₁ - ε') (t₁₂ + T₁ + ε') := by
        have := abs_lt.1 (by simpa [Real.dist_eq] using htA_b)
        exact ⟨by linarith, by linarith⟩
      have htB_Icc : tB ∈ Set.Icc (t₁₂ + T₁ - ε') (t₁₂ + T₁ + ε') := by
        have := abs_lt.1 (by simpa [Real.dist_eq] using htB_b)
        exact ⟨by linarith, by linarith⟩
      by_contra hne_t
      rcases lt_or_gt_of_ne hne_t with hlt | hgt
      · have hgc : ContinuousOn g (Set.Icc tA tB) := fun t ht =>
          (hasDerivAt_det2_sub (hbode t ⟨by linarith [hτ₁p, hσPp, ht.1], ht.2.trans_lt htB_lt⟩)).continuousAt.continuousWithinAt
        obtain ⟨c, hc_mem, hc_d⟩ := exists_deriv_eq_zero hlt hgc (by rw [hg_A, hg_B])
        have hcd : deriv g c = det2 (X.eval (qf_big.flow (X, p₁ + s • n₁) c)) n₂ :=
          (hasDerivAt_det2_sub (hbode c ⟨by linarith [hτ₁p, hσPp, hc_mem.1], lt_trans hc_mem.2 htB_lt⟩)).deriv
        exact htube_b X (Metric.mem_ball_self hδX_b) s hsb c
          ⟨htA_Icc.1.trans hc_mem.1.le, hc_mem.2.le.trans htB_Icc.2⟩ (by rw [← hcd, hc_d])
      · have hgc : ContinuousOn g (Set.Icc tB tA) := fun t ht =>
          (hasDerivAt_det2_sub (hbode t ⟨by linarith [hσp, hτ₂p, ht.1], ht.2.trans_lt htA_lt⟩)).continuousAt.continuousWithinAt
        obtain ⟨c, hc_mem, hc_d⟩ := exists_deriv_eq_zero hgt hgc (by rw [hg_B, hg_A])
        have hcd : deriv g c = det2 (X.eval (qf_big.flow (X, p₁ + s • n₁) c)) n₂ :=
          (hasDerivAt_det2_sub (hbode c ⟨by linarith [hσp, hτ₂p, hc_mem.1], lt_trans hc_mem.2 htA_lt⟩)).deriv
        exact htube_b X (Metric.mem_ball_self hδX_b) s hsb c
          ⟨htB_Icc.1.trans hc_mem.1.le, hc_mem.2.le.trans htA_Icc.2⟩ (by rw [← hcd, hc_d])
    have hsmul_eq : phi (P₁ s) • n₂ = P₂ (phi s) • n₂ := by
      have : p₂ + phi (P₁ s) • n₂ = p₂ + P₂ (phi s) • n₂ := by
        rw [← h_flow_tA, ← h_flow_tB, show τ₁ s + σ (P₁ s) = σ s + τ₂ (phi s) from htAB_eq]
      exact add_left_cancel this
    exact smul_left_injective ℝ hn₂_ne hsmul_eq
  exact ⟨δ, phi, hδ_pos, hδ_le1, hδ_le2, hphi_cdOn, hphi0, hderiv_phi0, hconj⟩

/-- Any two first-return maps on the same periodic orbit have the same multiplier `deriv P 0`. -/
lemma isFirstReturnMap_deriv_eq {X : QuadField} {Γ : Set (ℝ × ℝ)}
    {p₁ n₁ : ℝ × ℝ} {T₁ P₁ τ₁ δ₁}
    {p₂ n₂ : ℝ × ℝ} {T₂ P₂ τ₂ δ₂}
    (h₁ : IsFirstReturnMap X Γ p₁ n₁ T₁ P₁ τ₁ δ₁)
    (h₂ : IsFirstReturnMap X Γ p₂ n₂ T₂ P₂ τ₂ δ₂) :
    deriv P₁ 0 = deriv P₂ 0 := by
  obtain ⟨δ, phi, hδ, hle1, hle2, hphi_cd, hphi0, hphi_deriv, hconj⟩ := exists_section_conjugacy h₁ h₂
  have hP₁_at : HasDerivAt P₁ (deriv P₁ 0) 0 :=
    (h₁.2.2.2.2.1.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 h₁.2.2.2.1, h₁.2.2.2.1⟩)).differentiableAt (by simp) |>.hasDerivAt
  have hP₂_at : HasDerivAt P₂ (deriv P₂ 0) 0 :=
    (h₂.2.2.2.2.1.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 h₂.2.2.2.1, h₂.2.2.2.1⟩)).differentiableAt (by simp) |>.hasDerivAt
  have hphi_at : HasDerivAt phi (deriv phi 0) 0 :=
    (hphi_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩)).differentiableAt (by simp) |>.hasDerivAt
  have hL : HasDerivAt (fun s => phi (P₁ s)) (deriv phi 0 * deriv P₁ 0) 0 := by
    have hphi_at' : HasDerivAt phi (deriv phi 0) (P₁ 0) := by rwa [h₁.2.2.2.2.2.2.1]
    exact hphi_at'.comp 0 hP₁_at
  have hR : HasDerivAt (fun s => P₂ (phi s)) (deriv P₂ 0 * deriv phi 0) 0 := by
    have hP₂_at' : HasDerivAt P₂ (deriv P₂ 0) (phi 0) := by rwa [hphi0]
    exact hP₂_at'.comp 0 hphi_at
  have hmul : deriv phi 0 * deriv P₁ 0 = deriv P₂ 0 * deriv phi 0 :=
    (hL.congr_of_eventuallyEq hconj.symm).unique hR
  exact mul_right_cancel₀ hphi_deriv (by linarith)

/-- `floquetMultiplier X Γ = deriv P 0` for any `IsFirstReturnMap X Γ ... P τ δ`. -/
lemma floquetMultiplier_eq_deriv {X : QuadField} {Γ : Set (ℝ × ℝ)}
    {p₀ n : ℝ × ℝ} {T₀ P τ δ}
    (hret : IsFirstReturnMap X Γ p₀ n T₀ P τ δ) :
    floquetMultiplier X Γ = deriv P 0 := by
  have hex : ∃ μ : ℝ, ∃ p n T P' τ' δ', IsFirstReturnMap X Γ p n T P' τ' δ' ∧ μ = deriv P' 0 :=
    ⟨deriv P 0, p₀, n, T₀, P, τ, δ, hret, rfl⟩
  have hspec := Classical.epsilon_spec hex
  rcases hspec with ⟨p', n', T', P', τ', δ', hret', heq⟩
  dsimp [floquetMultiplier] at heq ⊢
  rw [heq]
  exact isFirstReturnMap_deriv_eq hret' hret

/-- Section independence of `returnMultiplicity`. -/
lemma isFirstReturnMap_returnMultiplicity_eq {X : QuadField} {Γ : Set (ℝ × ℝ)}
    {p₁ n₁ : ℝ × ℝ} {T₁ P₁ τ₁ δ₁}
    {p₂ n₂ : ℝ × ℝ} {T₂ P₂ τ₂ δ₂}
    (h₁ : IsFirstReturnMap X Γ p₁ n₁ T₁ P₁ τ₁ δ₁)
    (h₂ : IsFirstReturnMap X Γ p₂ n₂ T₂ P₂ τ₂ δ₂) :
    returnMultiplicity P₁ = returnMultiplicity P₂ := by
  obtain ⟨δ, phi, hδ, hle1, hle2, hphi_cd, hphi0, hphi_deriv, hconj⟩ := exists_section_conjugacy h₁ h₂
  have hP₁_sub : ContDiffOn ℝ (⊤ : ℕ∞) P₁ (Set.Ioo (-δ) δ) :=
    h₁.2.2.2.2.1.mono (Set.Ioo_subset_Ioo (neg_le_neg hle1) hle1)
  have hP₂_sub : ContDiffOn ℝ (⊤ : ℕ∞) P₂ (Set.Ioo (-δ) δ) :=
    h₂.2.2.2.2.1.mono (Set.Ioo_subset_Ioo (neg_le_neg hle2) hle2)
  exact returnMultiplicity_congr_conjugacy hδ hP₁_sub hP₂_sub hphi_cd
    h₁.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.1 hphi0 hphi_deriv hconj

/-- `limitCycleMultiplicity X Γ = returnMultiplicity P` for any `IsFirstReturnMap`. -/
lemma limitCycleMultiplicity_eq_returnMultiplicity {X : QuadField} {Γ : Set (ℝ × ℝ)}
    {p₀ n : ℝ × ℝ} {T₀ P τ δ}
    (hret : IsFirstReturnMap X Γ p₀ n T₀ P τ δ) :
    limitCycleMultiplicity X Γ = returnMultiplicity P := by
  refine le_antisymm ?_ ?_
  · exact sInf_le ⟨p₀, n, T₀, P, τ, δ, hret, rfl⟩
  · refine le_sInf ?_
    rintro m ⟨p', n', T', P', τ', δ', hret', rfl⟩
    exact (isFirstReturnMap_returnMultiplicity_eq hret hret').le

/-- Every periodic orbit has `1 ≤ limitCycleMultiplicity X Γ`. -/
lemma one_le_limitCycleMultiplicity {X : QuadField} {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPeriodicOrbit X Γ) :
    1 ≤ limitCycleMultiplicity X Γ := by
  obtain ⟨p₀, hp₀⟩ : Γ.Nonempty := by
    rcases hΓ with ⟨γ, _, _, _, _, rfl, _⟩
    exact ⟨γ 0, 0, rfl⟩
  obtain ⟨n, T₀, P, τ, δ, hret⟩ := exists_isFirstReturnMap_of_periodicOrbit hΓ hp₀
  rw [limitCycleMultiplicity_eq_returnMultiplicity hret]
  exact one_le_returnMultiplicity hret.2.2.2.2.2.2.1

/-- Hyperbolicity is equivalent to `limitCycleMultiplicity X Γ = 1`. -/
lemma isHyperbolic_iff_limitCycleMultiplicity_eq_one {X : QuadField} {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPeriodicOrbit X Γ) :
    IsHyperbolic X Γ ↔ limitCycleMultiplicity X Γ = 1 := by
  obtain ⟨p₀, hp₀⟩ : Γ.Nonempty := by
    rcases hΓ with ⟨γ, _, _, _, _, rfl, _⟩
    exact ⟨γ 0, 0, rfl⟩
  obtain ⟨n, T₀, P, τ, δ, hret⟩ := exists_isFirstReturnMap_of_periodicOrbit hΓ hp₀
  rw [IsHyperbolic, floquetMultiplier_eq_deriv hret, limitCycleMultiplicity_eq_returnMultiplicity hret]
  have hP0 := hret.2.2.2.2.2.2.1
  have h1 := one_le_returnMultiplicity hP0
  have hd_eq : iteratedDeriv 1 (fun s => P s - s) 0 = deriv P 0 - 1 := by
    rw [iteratedDeriv_one]
    have hP_at : DifferentiableAt ℝ P 0 :=
      (hret.2.2.2.2.1.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hret.2.2.2.1, hret.2.2.2.1⟩)).differentiableAt (by simp)
    exact (hP_at.hasDerivAt.sub (hasDerivAt_id 0)).deriv
  constructor
  · intro hne
    refine le_antisymm ?_ h1
    exact sInf_le ⟨1, rfl, by rwa [hd_eq, sub_ne_zero]⟩
  · intro heq h1_eq
    have hmem : (1 : ℕ∞) ∈ { m : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = m ∧ iteratedDeriv k (fun s => P s - s) 0 ≠ 0 } := by
      by_contra h1_not
      have h2 : 2 ≤ returnMultiplicity P := by
        refine le_sInf ?_
        rintro _ ⟨k, rfl, hk⟩
        rcases Nat.lt_trichotomy k 1 with h0 | rfl | hgt
        · rw [Nat.lt_one_iff.1 h0] at hk
          simp [iteratedDeriv_zero, hP0] at hk
        · exact False.elim (h1_not ⟨1, rfl, hk⟩)
        · exact_mod_cast hgt
      rw [heq] at h2
      norm_num at h2
    rcases hmem with ⟨k, hk_eq, hk_ne⟩
    have hk1 : k = 1 := by exact_mod_cast hk_eq
    subst hk1
    rw [hd_eq, h1_eq, sub_self] at hk_ne
    exact hk_ne rfl

/-! ## Section 3: Poincaré multiplier formula `floquetMultiplier = exp (∮ div X)` -/

/-- An `IsMinimalPeriodParam` induces `IsPeriodicOrbit X Γ`. -/
lemma isPeriodicOrbit_of_isMinimalPeriodParam {X : QuadField} {Γ : Set (ℝ × ℝ)}
    {γ : ℝ → ℝ × ℝ} {T₀ : ℝ} (hmin : IsMinimalPeriodParam X Γ γ T₀) :
    IsPeriodicOrbit X Γ :=
  ⟨γ, T₀, hmin.1, hmin.2.1, hmin.2.2.1, hmin.2.2.2.1, hmin.2.2.2.2.1⟩

/-- Poincaré's divergence formula for the Floquet multiplier of any periodic orbit. -/
theorem floquetMultiplier_eq_exp_integral_div {X : QuadField} {Γ : Set (ℝ × ℝ)}
    {γ : ℝ → ℝ × ℝ} {T₀ : ℝ}
    (hmin : IsMinimalPeriodParam X Γ γ T₀) :
    floquetMultiplier X Γ = Real.exp (∫ t in (0 : ℝ)..T₀, X.div (γ t)) := by
  have hT₀ : 0 < T₀ := hmin.1
  have hΓ := isPeriodicOrbit_of_isMinimalPeriodParam hmin
  let p₀ := γ 0
  have hp₀ : p₀ ∈ Γ := by rw [hmin.2.2.2.1]; exact ⟨0, rfl⟩
  have hne : X.eval p₀ ≠ 0 := periodicOrbit_eval_ne_zero hΓ p₀ hp₀
  let n : ℝ × ℝ := (-(X.eval p₀).2, (X.eval p₀).1)
  have htrans : det2 (X.eval p₀) n ≠ 0 := by
    intro h0
    dsimp [n, det2_apply] at h0
    rw [← sq, mul_neg, sub_neg_eq_add, ← sq] at h0
    have : (X.eval p₀).1 = 0 ∧ (X.eval p₀).2 = 0 :=
      ⟨sq_eq_zero_iff.1 (by linarith [sq_nonneg (X.eval p₀).1, sq_nonneg (X.eval p₀).2]),
       sq_eq_zero_iff.1 (by linarith [sq_nonneg (X.eval p₀).1, sq_nonneg (X.eval p₀).2])⟩
    exact hne (Prod.ext this.1 this.2)
  obtain ⟨P, τ, δ, hret⟩ := exists_isFirstReturnMap rfl hmin htrans
  rw [floquetMultiplier_eq_deriv hret]
  -- Smooth flow `qf` around `γ` on `(-1, T₀ + 1)`
  obtain ⟨qf⟩ := exists_quadFlow (X₀ := X) (a := -1) (b := T₀ + 1) (by linarith) (by linarith)
    rfl (fun t _ => hmin.2.1 t)
  obtain ⟨UX, hUX_open, hUX_mem, Ux, hUx_open, hUx_mem, hflow_cdOn, hflow_0, hflow_ode⟩ :=
    quadFlow_contDiffOn_open (by linarith : (-1 : ℝ) < 0) (by linarith : (0 : ℝ) < T₀ + 1) qf
      (a' := -(1 / 2)) (b' := T₀ + 1 / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  have hopen_flow : IsOpen (Set.Ioo (-(1 / 2)) (T₀ + 1 / 2) ×ˢ (UX ×ˢ Ux)) :=
    isOpen_Ioo.prod (hUX_open.prod hUx_open)
  have hfl_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ × QuadField × (ℝ × ℝ) => qf.flow r.2 r.1) (T₀, X, p₀) :=
    hflow_cdOn.contDiffAt (hopen_flow.mem_nhds ⟨⟨by linarith, by linarith⟩, hUX_mem, hUx_mem⟩)
  let Φ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q => qf.flow (X, q.1) q.2
  have hΦ_at : DifferentiableAt ℝ Φ (p₀, T₀) :=
    DifferentiableAt.comp (p₀, T₀) (g := fun r : ℝ × QuadField × (ℝ × ℝ) => qf.flow r.2 r.1)
      (hfl_at.differentiableAt (by simp))
      (by fun_prop : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ => (q.2, X, q.1)) (p₀, T₀))
  have hDx : fderiv ℝ (fun x => qf.flow (X, x) T₀) p₀ =
      fderiv ℝ Φ (p₀, T₀) ∘L ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ := by
    have hinl : HasFDerivAt (fun x : ℝ × ℝ => (x, T₀)) (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) p₀ :=
      ((hasFDerivAt_id p₀).prodMk (hasFDerivAt_const T₀ p₀)).congr_fderiv
        (ContinuousLinearMap.ext fun w => by simp)
    exact (hΦ_at.hasFDerivAt.comp p₀ hinl).fderiv
  have hDt : deriv (fun t => qf.flow (X, p₀) t) T₀ =
      (fderiv ℝ Φ (p₀, T₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) 1 := by
    have hinr : HasFDerivAt (fun t : ℝ => (p₀, t)) (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) T₀ :=
      ((hasFDerivAt_const p₀ T₀).prodMk (hasFDerivAt_id T₀)).congr_fderiv
        (ContinuousLinearMap.ext fun w => by simp)
    exact ((hΦ_at.hasFDerivAt.comp T₀ hinr).hasDerivAt).deriv
  have hγT₀ : γ T₀ = p₀ := by simpa [p₀] using hmin.2.2.1 0
  have hDt_val : deriv (fun t => qf.flow (X, p₀) t) T₀ = X.eval p₀ := by
    have hd := hflow_ode (X, p₀) ⟨hUX_mem, hUx_mem⟩ T₀ ⟨by linarith, by linarith⟩
    rw [qf.flow_self T₀ ⟨by linarith, by linarith⟩, hγT₀] at hd
    exact hd.deriv
  have hP_at : HasDerivAt P (deriv P 0) 0 :=
    (hret.2.2.2.2.1.contDiffAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hret.2.2.2.1, hret.2.2.2.1⟩)).differentiableAt (by simp) |>.hasDerivAt
  have hτ_at : HasDerivAt τ (deriv τ 0) 0 :=
    (hret.2.2.2.2.2.1.contDiffAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hret.2.2.2.1, hret.2.2.2.1⟩)).differentiableAt (by simp) |>.hasDerivAt
  have hτ0 : τ 0 = T₀ := hret.2.2.2.2.2.2.2.1
  have hev_eq : (fun s => qf.flow (X, p₀ + s • n) (τ s)) =ᶠ[𝓝 0] (fun s => p₀ + P s • n) := by
    have hs1 : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Set.Ioo (-δ) δ :=
      isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hret.2.2.2.1, hret.2.2.2.1⟩
    have hs2 : ∀ᶠ s in 𝓝 (0 : ℝ), p₀ + s • n ∈ Ux :=
      (by fun_prop : ContinuousAt (fun s : ℝ => p₀ + s • n) 0) (by simpa using hUx_open.mem_nhds hUx_mem)
    have hs3 : ∀ᶠ s in 𝓝 (0 : ℝ), τ s < T₀ + 1 :=
      hτ_at.continuousAt.tendsto (by simpa [hτ0] using Iio_mem_nhds (by linarith : T₀ < T₀ + 1))
    filter_upwards [hs1, hs2, hs3] with s hs_δ hs_Ux hτ_top
    obtain ⟨γ_s, hγs_ode, hγs_0, hγs_ret, hτ_pos, _⟩ := hret.2.2.2.2.2.2.2.2 s hs_δ
    have huniq := quadField_ode_unique (X := X) isPreconnected_Icc (left_mem_Icc.2 hτ_pos.le)
      (fun t ht => (hflow_ode (X, p₀ + s • n) ⟨hUX_mem, hs_Ux⟩ t
        ⟨by linarith [ht.1], ht.2.trans_lt hτ_top⟩).hasDerivWithinAt)
      (fun t ht => (hγs_ode t ht).hasDerivWithinAt)
      (by rw [hflow_0 (X, p₀ + s • n) ⟨hUX_mem, hs_Ux⟩, hγs_0])
      (τ s) (right_mem_Icc.2 hτ_pos.le)
    rw [huniq, hγs_ret]
  have h_lhs_deriv : HasDerivAt (fun s => qf.flow (X, p₀ + s • n) (τ s))
      ((fderiv ℝ (fun x => qf.flow (X, x) T₀) p₀) n + (deriv τ 0) • (X.eval p₀)) 0 := by
    have harg : HasDerivAt (fun s : ℝ => (p₀ + s • n, τ s)) (n, deriv τ 0) 0 := by
      have hlin : HasDerivAt (fun s : ℝ => p₀ + s • n) n 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add p₀
      exact hlin.prodMk hτ_at
    have hcomp := (by simpa [hτ0] using hΦ_at.hasFDerivAt :
        HasFDerivAt Φ (fderiv ℝ Φ (p₀, T₀)) (p₀ + (0 : ℝ) • n, τ 0)).comp_hasDerivAt 0 harg
    have hsplit : (n, deriv τ 0) = ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ n +
        (deriv τ 0) • ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ 1 := by ext <;> simp
    convert hcomp using 1
    · rfl
    · rw [hsplit, map_add, map_smul, hDx, ← ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.comp_apply, ← hDt, hDt_val]
  have h_rhs_deriv : HasDerivAt (fun s => p₀ + P s • n) ((deriv P 0) • n) 0 := by
    simpa using (hP_at.smul_const n).const_add p₀
  have hvec_eq : (fderiv ℝ (fun x => qf.flow (X, x) T₀) p₀) n + (deriv τ 0) • (X.eval p₀) =
      (deriv P 0) • n := (h_lhs_deriv.congr_of_eventuallyEq hev_eq.symm).unique h_rhs_deriv
  have hDx_tan : (fderiv ℝ (fun x => qf.flow (X, x) T₀) p₀) (X.eval p₀) = X.eval p₀ := by
    have hLHS : HasDerivAt (fun ε => qf.flow (X, γ ε) T₀)
        ((fderiv ℝ (fun x => qf.flow (X, x) T₀) p₀) (X.eval p₀)) 0 := by
      have hfl_x : HasFDerivAt (fun x => qf.flow (X, x) T₀)
          (fderiv ℝ (fun x => qf.flow (X, x) T₀) p₀) p₀ := by
        have hinl : HasFDerivAt (fun x : ℝ × ℝ => (x, T₀)) (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) p₀ :=
          ((hasFDerivAt_id p₀).prodMk (hasFDerivAt_const T₀ p₀)).congr_fderiv
            (ContinuousLinearMap.ext fun w => by simp)
        rw [hDx]; exact hΦ_at.hasFDerivAt.comp p₀ hinl
      exact hfl_x.comp_hasDerivAt 0 (hmin.2.1 0)
    have hRHS : HasDerivAt (fun ε => γ (T₀ + ε)) (X.eval p₀) 0 :=
      (by simpa [hγT₀, p₀] using hmin.2.1 T₀ : HasDerivAt γ (X.eval p₀) (T₀ + 0)).comp_const_add T₀ 0
    have hev_shift : (fun ε => qf.flow (X, γ ε) T₀) =ᶠ[𝓝 0] (fun ε => γ (T₀ + ε)) := by
      have hγ_Ux : ∀ᶠ ε in 𝓝 (0 : ℝ), γ ε ∈ Ux :=
        (hmin.2.1 0).continuousAt (by simpa [p₀] using hUx_open.mem_nhds hUx_mem)
      filter_upwards [hγ_Ux] with ε hε_Ux
      refine quadField_ode_unique (X := X) isPreconnected_Icc (left_mem_Icc.2 hT₀.le)
        (fun t ht => (hflow_ode (X, γ ε) ⟨hUX_mem, hε_Ux⟩ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt)
        (fun t ht => ((hmin.2.1 (t + ε)).comp_add_const t ε).hasDerivWithinAt)
        (by rw [hflow_0 (X, γ ε) ⟨hUX_mem, hε_Ux⟩]; simp) T₀ (right_mem_Icc.2 hT₀.le)
    exact (hLHS.congr_of_eventuallyEq hev_shift.symm).unique hRHS
  have hdet_eq : det2 (X.eval p₀) ((fderiv ℝ (fun x => qf.flow (X, x) T₀) p₀) n + (deriv τ 0) • (X.eval p₀)) =
      det2 (X.eval p₀) ((deriv P 0) • n) := congrArg (det2 (X.eval p₀)) hvec_eq
  have hdet_lhs : det2 (X.eval p₀) ((fderiv ℝ (fun x => qf.flow (X, x) T₀) p₀) n + (deriv τ 0) • (X.eval p₀)) =
      Real.exp (∫ t in (0 : ℝ)..T₀, X.div (γ t)) * det2 (X.eval p₀) n := by
    have hlin : det2 (X.eval p₀) ((fderiv ℝ (fun x => qf.flow (X, x) T₀) p₀) n + (deriv τ 0) • (X.eval p₀)) =
        det2 (X.eval p₀) ((fderiv ℝ (fun x => qf.flow (X, x) T₀) p₀) n) := by
      simp only [det2_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hlin]
    conv_lhs => rw [← hDx_tan]
    rw [det2_map_eq_det2_mul, qf.flow_liouville T₀ ⟨by linarith, by linarith⟩]
  have hdet_rhs : det2 (X.eval p₀) ((deriv P 0) • n) = deriv P 0 * det2 (X.eval p₀) n := by
    simp only [det2_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hmul : Real.exp (∫ t in (0 : ℝ)..T₀, X.div (γ t)) * det2 (X.eval p₀) n =
      deriv P 0 * det2 (X.eval p₀) n := by rw [← hdet_lhs, ← hdet_rhs, hdet_eq]
  exact (mul_right_cancel₀ htrans hmul).symm

/-- Every periodic orbit has strictly positive Floquet multiplier. -/
lemma floquetMultiplier_pos {X : QuadField} {Γ : Set (ℝ × ℝ)} (hΓ : IsPeriodicOrbit X Γ) :
    0 < floquetMultiplier X Γ := by
  obtain ⟨p₀, hp₀⟩ : Γ.Nonempty := by
    rcases hΓ with ⟨γ, _, _, _, _, rfl, _⟩
    exact ⟨γ 0, 0, rfl⟩
  obtain ⟨γ, T₀, _, hmin⟩ := exists_isMinimalPeriodParam hΓ p₀ hp₀
  rw [floquetMultiplier_eq_exp_integral_div hmin]
  exact Real.exp_pos _

/-- Hyperbolic cycles are either attracting or repelling. -/
lemma isHyperbolic_iff_isAttracting_or_isRepelling {X : QuadField} {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPeriodicOrbit X Γ) :
    IsHyperbolic X Γ ↔ IsAttracting X Γ ∨ IsRepelling X Γ := by
  have hpos := floquetMultiplier_pos hΓ
  constructor
  · intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hpos, hlt⟩
    · exact Or.inr hgt
  · rintro (⟨_, hlt⟩ | hgt)
    · exact hlt.ne
    · exact hgt.ne'

/-! ## Section 4: Limit cycle isolation equivalence -/

/-- Extend a return segment `γ_s` with `γ_s T = γ_s 0` on `[0, T]` to a global periodic orbit. -/
lemma periodicOrbit_of_return_segment {X : QuadField} {p₀ n : ℝ × ℝ} {T s δ : ℝ}
    (hT : 0 < T) (hs_ne : s ≠ 0) (hs_δ : s ∈ Set.Ioo (-δ) δ) (hn : n ≠ 0)
    {γ_s : ℝ → ℝ × ℝ}
    (hode : ∀ t ∈ Set.Icc 0 T, HasDerivAt γ_s (X.eval (γ_s t)) t)
    (h0 : γ_s 0 = p₀ + s • n) (hret : γ_s T = p₀ + s • n)
    (hno : ∀ t ∈ Set.Ioo 0 T, γ_s t ∉ (fun u => p₀ + u • n) '' Set.Ioo (-δ) δ) :
    ∃ γ' : ℝ → ℝ × ℝ, IsPeriodicOrbit X (Set.range γ') ∧
      Set.range γ' = γ_s '' Set.Icc 0 T ∧ p₀ ∉ Set.range γ' := by
  let γ' : ℝ → ℝ × ℝ := fun t => γ_s (t - (Int.floor (t / T) : ℝ) * T)
  have hper : ∀ t : ℝ, γ' (t + T) = γ' t := by
    intro t
    dsimp [γ']
    have hdiv : (t + T) / T = t / T + 1 := by field_simp [hT.ne']
    rw [hdiv, Int.floor_add_one]
    push_cast
    congr 1
    ring
  have hmem_Ico : ∀ t : ℝ, t - (Int.floor (t / T) : ℝ) * T ∈ Set.Ico 0 T := by
    intro t
    have h1 := Int.floor_le (t / T)
    have h2 := Int.lt_floor_add_one (t / T)
    constructor
    · have : (Int.floor (t / T) : ℝ) * T ≤ (t / T) * T := mul_le_mul_of_nonneg_right h1 hT.le
      have hTT : (t / T) * T = t := by field_simp [hT.ne']
      linarith
    · have : (t / T) * T < ((Int.floor (t / T) : ℝ) + 1) * T := mul_lt_mul_of_pos_right h2 hT
      have hTT : (t / T) * T = t := by field_simp [hT.ne']
      linarith
  have hode' : ∀ t : ℝ, HasDerivAt γ' (X.eval (γ' t)) t := by
    intro t
    let k : ℤ := Int.floor (t / T)
    let u : ℝ := t - (k : ℝ) * T
    have hu_Ico : u ∈ Set.Ico 0 T := hmem_Ico t
    rcases eq_or_lt_of_le hu_Ico.1 with hu0 | hu_pos
    · have ht_eq : t = (k : ℝ) * T := by linarith
      have hval : γ' t = γ_s 0 := by dsimp [γ']; change γ_s u = _; rw [← hu0]
      have hderivR : HasDerivWithinAt γ' (X.eval (γ' t)) (Set.Ici t) t := by
        have hd0 := hode 0 ⟨le_rfl, hT.le⟩
        have hm : HasDerivAt (fun r : ℝ => r - (k : ℝ) * T) 1 t := by
          simpa using (hasDerivAt_id t).sub_const ((k : ℝ) * T)
        have hd0' : HasDerivAt γ_s (X.eval (γ_s (t - (k : ℝ) * T))) (t - (k : ℝ) * T) := by
          have hu0 : t - (k : ℝ) * T = 0 := by linarith [ht_eq]
          rw [hu0]; exact hd0
        have hcomp := hd0'.scomp t hm
        rw [one_smul] at hcomp
        refine (hcomp.hasDerivWithinAt).congr_of_eventuallyEq_of_mem ?_ (Set.mem_Ici.2 le_rfl)
        filter_upwards [Ico_mem_nhdsGE (by linarith : t < t + T)] with r hr
        have hdiv_ge : (k : ℝ) ≤ r / T := (le_div_iff₀ hT).2 (by linarith [hr.1, ht_eq])
        have hdiv_lt : r / T < (k : ℝ) + 1 := (div_lt_iff₀ hT).2 (by linarith [hr.2, ht_eq])
        have hfl : Int.floor (r / T) = k := Int.floor_eq_iff.2 ⟨hdiv_ge, hdiv_lt⟩
        change γ_s (r - (Int.floor (r / T) : ℝ) * T) = γ_s (r - (k : ℝ) * T)
        rw [hfl]
      have hderivL : HasDerivWithinAt γ' (X.eval (γ' t)) (Set.Iic t) t := by
        have hdT := hode T ⟨hT.le, le_rfl⟩
        have hm : HasDerivAt (fun r : ℝ => r - ((k - 1 : ℤ) : ℝ) * T) 1 t := by
          simpa using (hasDerivAt_id t).sub_const (((k - 1 : ℤ) : ℝ) * T)
        have hsubT : t - ((k - 1 : ℤ) : ℝ) * T = T := by
          push_cast; rw [ht_eq]; ring
        have hdT' : HasDerivAt γ_s (X.eval (γ_s (t - ((k - 1 : ℤ) : ℝ) * T)))
            (t - ((k - 1 : ℤ) : ℝ) * T) := by
          rw [hsubT]; exact hdT
        have hcomp := hdT'.scomp t hm
        rw [one_smul] at hcomp
        rw [hsubT, hret, ← h0, ← hval] at hcomp
        refine (hcomp.hasDerivWithinAt).congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.2 le_rfl)
        rw [eventuallyEq_iff_exists_mem]
        refine ⟨Set.Ioc (t - T) t, Ioc_mem_nhdsLE (by linarith : t - T < t), fun r hr => ?_⟩
        by_cases hrt : r = t
        · subst hrt
          dsimp [Function.comp]
          rw [hsubT, hret, ← h0, hval]
        · have hr_lt : r < t := lt_of_le_of_ne hr.2 hrt
          have hdiv_ge : ((k - 1 : ℤ) : ℝ) ≤ r / T := (le_div_iff₀ hT).2 (by push_cast; linarith [hr.1, ht_eq])
          have hdiv_lt : r / T < ((k - 1 : ℤ) : ℝ) + 1 := (div_lt_iff₀ hT).2 (by push_cast; linarith [hr_lt, ht_eq])
          have hfl : Int.floor (r / T) = k - 1 := Int.floor_eq_iff.2 ⟨hdiv_ge, by exact_mod_cast hdiv_lt⟩
          change γ_s (r - (Int.floor (r / T) : ℝ) * T) = γ_s (r - ((k - 1 : ℤ) : ℝ) * T)
          rw [hfl]
      exact (hderivL.union hderivR).hasDerivAt (by simp)
    · have hu_Ioo : u ∈ Set.Ioo 0 T := ⟨hu_pos, hu_Ico.2⟩
      have hdu := hode u ⟨hu_Ioo.1.le, hu_Ioo.2.le⟩
      have hm : HasDerivAt (fun r : ℝ => r - (k : ℝ) * T) 1 t := by
        simpa using (hasDerivAt_id t).sub_const ((k : ℝ) * T)
      have hcomp := hdu.scomp t hm
      rw [one_smul] at hcomp
      refine hcomp.congr_of_eventuallyEq ?_
      have ht_Ioo : t ∈ Set.Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T) :=
        ⟨by dsimp [u] at hu_pos; linarith, by dsimp [u] at hu_Ioo; linarith [hu_Ioo.2]⟩
      filter_upwards [isOpen_Ioo.mem_nhds (s := Set.Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T)) ht_Ioo] with r hr
      have hdiv_ge : (k : ℝ) ≤ r / T := (le_div_iff₀ hT).2 (by linarith [hr.1])
      have hdiv_lt : r / T < (k : ℝ) + 1 := (div_lt_iff₀ hT).2 (by linarith [hr.2])
      have hfl : Int.floor (r / T) = k := Int.floor_eq_iff.2 ⟨hdiv_ge, hdiv_lt⟩
      change γ_s (r - (Int.floor (r / T) : ℝ) * T) = γ_s (r - (k : ℝ) * T)
      rw [hfl]
  have hrange : Set.range γ' = γ_s '' Set.Icc 0 T := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      have hu := hmem_Ico t
      exact ⟨_, ⟨hu.1, hu.2.le⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
      · refine ⟨0, ?_⟩
        dsimp [γ']
        rw [zero_div, Int.floor_zero, Int.cast_zero, zero_mul, sub_zero, h0, ← hret]
      · refine ⟨u, ?_⟩
        dsimp [γ']
        have hfl : Int.floor (u / T) = 0 := Int.floor_eq_iff.2
          ⟨by simpa using div_nonneg hu.1 hT.le, by simpa using (div_lt_one hT).2 hu_lt⟩
        rw [hfl, Int.cast_zero, zero_mul, sub_zero]
  have hne_pt : ∃ t, γ' t ≠ γ' 0 := by
    refine ⟨T / 2, ?_⟩
    have hfl0 : Int.floor ((0 : ℝ) / T) = 0 := by simp
    have hfl1 : Int.floor ((T / 2) / T) = 0 := Int.floor_eq_iff.2
      ⟨by simpa only [Int.cast_zero] using (div_nonneg (half_pos hT).le hT.le), by field_simp [hT.ne']; norm_num⟩
    have h0_eq : γ' 0 = p₀ + s • n := by
      dsimp [γ']; rw [hfl0, Int.cast_zero, zero_mul, sub_zero, h0]
    have hT2_eq : γ' (T / 2) = γ_s (T / 2) := by
      dsimp [γ']; rw [hfl1, Int.cast_zero, zero_mul, sub_zero]
    intro heq
    rw [h0_eq, hT2_eq] at heq
    exact hno (T / 2) ⟨half_pos hT, half_lt_self hT⟩ ⟨s, hs_δ, heq.symm⟩
  have hp₀_notin : p₀ ∉ Set.range γ' := by
    rw [hrange]
    rintro ⟨u, hu, hu_eq⟩
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · rw [h0] at hu_eq
      have hsm : s • n = 0 := by
        have : p₀ + s • n = p₀ + 0 := by simpa using hu_eq
        exact add_left_cancel this
      rcases smul_eq_zero.1 hsm with rfl | hn0
      · exact hs_ne rfl
      · exact hn hn0
    · rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
      · rw [hret] at hu_eq
        have hsm : s • n = 0 := by
          have : p₀ + s • n = p₀ + 0 := by simpa using hu_eq
          exact add_left_cancel this
        rcases smul_eq_zero.1 hsm with rfl | hn0
        · exact hs_ne rfl
        · exact hn hn0
      · have hδ_pos : 0 < δ := by linarith [hs_δ.1, hs_δ.2]
        exact hno u ⟨hu_pos, hu_lt⟩ ⟨0, ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩, by simpa using hu_eq.symm⟩
  exact ⟨γ', ⟨γ', T, hT, hode', hper, rfl, hne_pt⟩, hrange, hp₀_notin⟩

/-- A periodic orbit `Γ` is a limit cycle iff `0` is an isolated fixed point of any `IsFirstReturnMap`. -/
theorem isLimitCycle_iff_returnMap_isolated {X : QuadField} {Γ : Set (ℝ × ℝ)}
    {p₀ n : ℝ × ℝ} {T₀ P τ δ}
    (hret : IsFirstReturnMap X Γ p₀ n T₀ P τ δ) :
    IsLimitCycle X Γ ↔ ∃ δ' ∈ Set.Ioc 0 δ, ∀ s ∈ Set.Ioo (-δ') δ', s ≠ 0 → P s ≠ s := by
  rcases hret with ⟨hp₀Γ, ⟨γ, hγ₀, hmin⟩, htrans, hδ, hP_cd, hτ_cd, hP0, hτ0, hret_pt⟩
  have hΓ := isPeriodicOrbit_of_isMinimalPeriodParam hmin
  have hT₀ : 0 < T₀ := hmin.1
  have hn_ne : n ≠ 0 := by rintro rfl; simp [det2_apply] at htrans
  obtain ⟨qf⟩ := exists_quadFlow (X₀ := X) (a := -1) (b := T₀ + 1) (by linarith) (by linarith)
    hγ₀ (fun t _ => hmin.2.1 t)
  obtain ⟨UX, hUX_open, hUX_mem, Ux, hUx_open, hUx_mem, hflow_cdOn, hflow_0, hflow_ode⟩ :=
    quadFlow_contDiffOn_open (by linarith : (-1 : ℝ) < 0) (by linarith : (0 : ℝ) < T₀ + 1) qf
      (a' := -(1 / 2)) (b' := T₀ + 1 / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  have hopen_flow : IsOpen (Set.Ioo (-(1 / 2)) (T₀ + 1 / 2) ×ˢ (UX ×ˢ Ux)) :=
    isOpen_Ioo.prod (hUX_open.prod hUx_open)
  have hτ_cont : ContinuousAt τ 0 :=
    hτ_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩)
  have hP_cont : ContinuousAt P 0 :=
    hP_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩)
  constructor
  · rintro ⟨_, W, hW_nhds, hW_uniq⟩
    have hW_int : ∀ t ∈ Set.Icc 0 (T₀ + 1 / 4), ∃ r > 0, Metric.ball (γ t) r ⊆ interior W := by
      intro t ht
      have hγt_Γ : γ t ∈ Γ := by rw [hmin.2.2.2.1]; exact ⟨t, rfl⟩
      have hint := mem_interior_iff_mem_nhds.2 (mem_nhdsSet_iff_forall.1 hW_nhds (γ t) hγt_Γ)
      exact Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hint)
    choose r_w hr_w_pos hr_w_sub using hW_int
    obtain ⟨finW, hfinW⟩ := isCompact_Icc.elim_finite_subcover
      (fun t : Set.Icc 0 (T₀ + 1 / 4) => Metric.ball (t : ℝ) 1) -- Wait: use uniform continuity of `γ`!
      (fun _ => Metric.isOpen_ball)
      (fun t ht => Set.mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self one_pos⟩)
    -- Simpler: use `IsCompact.exists_thickening_subset_open` on compact `Γ ⊆ interior W`!
    have hΓ_compact : IsCompact Γ := periodicOrbit_isCompact hΓ
    have hΓ_sub_int : Γ ⊆ interior W := fun x hx =>
      mem_interior_iff_mem_nhds.2 (mem_nhdsSet_iff_forall.1 hW_nhds x hx)
    have hcov_Γ : ∀ x : Γ, ∃ η > 0, Metric.ball (x : ℝ × ℝ) (2 * η) ⊆ interior W := fun x => by
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds (hΓ_sub_int x.2))
      exact ⟨r / 2, half_pos hr, by rwa [show 2 * (r / 2) = r by ring]⟩
    choose η_x hη_x_pos hη_x_sub using hcov_Γ
    obtain ⟨finΓ, hfinΓ⟩ := hΓ_compact.elim_finite_subcover
      (fun x : Γ => Metric.ball (x : ℝ × ℝ) (η_x x))
      (fun _ => Metric.isOpen_ball)
      (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hη_x_pos ⟨x, hx⟩)⟩)
    have hfinΓ_ne : finΓ.Nonempty := by
      obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.1 (hfinΓ hp₀Γ)
      exact ⟨x, hx⟩
    set η : ℝ := finΓ.inf' hfinΓ_ne η_x
    have hη_pos : 0 < η := by rw [Finset.lt_inf'_iff]; intro x _; exact hη_x_pos x
    have hthick : ∀ x ∈ Γ, ∀ y, dist y x < η → y ∈ W := by
      intro x hx y hyx
      obtain ⟨i, hi_mem, hi_ball⟩ := Set.mem_iUnion₂.1 (hfinΓ hx)
      have hηi : η ≤ η_x i := Finset.inf'_le η_x hi_mem
      have h2 : y ∈ Metric.ball (i : ℝ × ℝ) (2 * η_x i) := by
        calc dist y (i : ℝ × ℝ) ≤ dist y x + dist x i := dist_triangle _ _ _
          _ < η + η_x i := add_lt_add hyx hi_ball
          _ ≤ η_x i + η_x i := add_le_add_left hηi _
          _ = 2 * η_x i := by ring
      exact interior_subset (hη_x_sub i h2)
    have hF_cont : ∀ t ∈ Set.Icc 0 (T₀ + 1 / 4), ContinuousAt
        (fun q : (QuadField × ℝ) × ℝ => qf.flow (q.1.1, p₀ + q.1.2 • n) q.2) ((X, 0), t) := by
      intro t ht
      let G_fl : ℝ × QuadField × (ℝ × ℝ) → ℝ × ℝ := fun r => qf.flow r.2 r.1
      let g_fl : (QuadField × ℝ) × ℝ → ℝ × QuadField × (ℝ × ℝ) := fun q => (q.2, q.1.1, p₀ + q.1.2 • n)
      have hr₀ : (t, X, p₀ + (0 : ℝ) • n) ∈ Set.Ioo (-(1 / 2)) (T₀ + 1 / 2) ×ˢ (UX ×ˢ Ux) :=
        ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hUX_mem, by simpa using hUx_mem⟩
      have hfl := hflow_cdOn.contDiffAt (hopen_flow.mem_nhds hr₀)
      have hsub : ContinuousAt g_fl ((X, 0), t) := by fun_prop
      exact hfl.continuousAt.comp (f := g_fl) (g := G_fl) hsub
    obtain ⟨δX_tube, hδX_tube, δs_tube, hδs_tube, htube⟩ :=
      compact_Icc_tube_dist (by linarith : (0 : ℝ) ≤ T₀ + 1 / 4) hF_cont hη_pos
    have hs_good : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Set.Ioo (-δ) δ ∧ s ∈ Set.Ioo (-δs_tube) δs_tube ∧
        p₀ + s • n ∈ Ux ∧ τ s < T₀ + 1 / 4 := by
      have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Set.Ioo (-δ) δ := isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩
      have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Set.Ioo (-δs_tube) δs_tube :=
        isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδs_tube, hδs_tube⟩
      have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), p₀ + s • n ∈ Ux :=
        (by fun_prop : ContinuousAt (fun s : ℝ => p₀ + s • n) 0) (by simpa using hUx_open.mem_nhds hUx_mem)
      have h4 : ∀ᶠ s in 𝓝 (0 : ℝ), τ s < T₀ + 1 / 4 :=
        hτ_cont.tendsto (show Set.Iio (T₀ + 1 / 4) ∈ 𝓝 (τ 0) from by
          rw [hτ0]; exact Iio_mem_nhds (by linarith))
      exact h1.and (h2.and (h3.and h4))
    obtain ⟨W₀, hW₀_mem, hW₀_prop⟩ := Filter.eventually_iff_exists_mem.1 hs_good
    obtain ⟨δ', hδ', hδ'_sub⟩ := Metric.mem_nhds_iff.1 hW₀_mem
    have hδ'_le : δ' ≤ δ := by
      by_contra hlt
      push Not at hlt
      have hmem := (hW₀_prop ((δ + δ') / 2) (hδ'_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith))).1
      linarith [hmem.2]
    refine ⟨δ', ⟨hδ', hδ'_le⟩, fun s hs hs0 hPs => ?_⟩
    obtain ⟨hsδ, hstube, hsUx, hτ_top⟩ := hW₀_prop s
      (hδ'_sub (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hs))
    obtain ⟨γ_s, hγs_ode, hγs_0, hγs_ret, hτs_pos, hγs_no⟩ := hret_pt s hsδ
    have hγs_ret' : γ_s (τ s) = p₀ + s • n := by rwa [hPs] at hγs_ret
    obtain ⟨γ', hΓ', hrange', hp₀_notin⟩ :=
      periodicOrbit_of_return_segment hτs_pos hs0 hsδ hn_ne hγs_ode hγs_0 hγs_ret' hγs_no
    have hΓ'_sub_W : Set.range γ' ⊆ W := by
      rw [hrange']
      rintro _ ⟨t, ht, rfl⟩
      have huniq : γ_s t = qf.flow (X, p₀ + s • n) t := quadField_ode_unique (X := X) isPreconnected_Icc
        (left_mem_Icc.2 hτs_pos.le)
        (fun r hr => (hγs_ode r hr).hasDerivWithinAt)
        (fun r hr => (hflow_ode (X, p₀ + s • n) ⟨hUX_mem, hsUx⟩ r
          ⟨by linarith [hr.1], hr.2.trans_lt (by linarith)⟩).hasDerivWithinAt)
        (by rw [hγs_0, hflow_0 (X, p₀ + s • n) ⟨hUX_mem, hsUx⟩]) t ht
      rw [huniq]
      have hdist_γ := htube X (Metric.mem_ball_self hδX_tube) s hstube t
        ⟨ht.1, ht.2.trans hτ_top.le⟩
      dsimp at hdist_γ
      rw [zero_smul, add_zero, qf.flow_self t ⟨by linarith [ht.1], by linarith [ht.2, hτ_top]⟩] at hdist_γ
      exact hthick (γ t) (by rw [hmin.2.2.2.1]; exact ⟨t, rfl⟩) _ hdist_γ
    have hΓ'_eq := hW_uniq (Set.range γ') hΓ' hΓ'_sub_W
    exact hp₀_notin (hΓ'_eq.symm ▸ hp₀Γ)
  · -- `(←)` direction using Gronwall + cone bound + `StrictMonoOn`
    rintro ⟨δ', hδ'_mem, hP_no⟩
    have hδ'_pos : 0 < δ' := hδ'_mem.1
    have hδ'_le : δ' ≤ δ := hδ'_mem.2
    -- 1. Choose `δ₃ ∈ (0, δ']` such that `P` is `StrictMonoOn` on `Ioo (-δ₃) δ₃` and `P '' Ioo (-δ₃) δ₃ ⊆ ...`
    have hP_deriv0 : 0 < deriv P 0 := by
      rw [← floquetMultiplier_eq_deriv ⟨hp₀Γ, ⟨γ, hγ₀, hmin⟩, htrans, hδ, hP_cd, hτ_cd, hP0, hτ0, hret_pt⟩]
      exact floquetMultiplier_pos hΓ
    have hderiv_cont : ContinuousAt (deriv P) 0 :=
      (hP_cd.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt
        (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩)
    obtain ⟨δ_m, hδ_m_pos, hδ_m⟩ := Metric.mem_nhds_iff.1 (hderiv_cont (Ioi_mem_nhds hP_deriv0))
    have hτ_pos_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), T₀ / 2 < τ s :=
      hτ_cont.tendsto (by simpa [hτ0] using Ioi_mem_nhds (half_lt_self hT₀))
    obtain ⟨δ_τ, hδ_τ_pos, hδ_τ⟩ := Metric.mem_nhds_iff.1 hτ_pos_nhds
    -- 2. Cone lower bound on `dist (γ t) (p₀ + u • n)` for `t ∈ [0, ε] ∪ [T₀ - ε, T₀]` and `|u| ≥ δ₃`
    let v₀ : ℝ × ℝ := X.eval p₀
    have hdet_v₀n : det2 v₀ n ≠ 0 := htrans
    have hdet_cont : Continuous fun t => det2 v₀ (γ t - p₀) := by
      have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hmin.2.1 t).continuousAt
      refine (continuous_const.mul (continuous_snd.comp (hγc.sub continuous_const))).sub
        (continuous_const.mul (continuous_fst.comp (hγc.sub continuous_const)))
    have hdet_0 : det2 v₀ (γ 0 - p₀) = 0 := by rw [hγ₀, sub_self]; simp [det2_apply]
    have hγT₀ : γ T₀ = p₀ := by simpa [hγ₀] using hmin.2.2.1 0
    have hdet_T₀ : det2 v₀ (γ T₀ - p₀) = 0 := by rw [hγT₀, sub_self]; simp [det2_apply]
    let δ₃ : ℝ := min (δ / 2) (min δ' (min δ_m δ_τ))
    have hδ₃_pos : 0 < δ₃ := lt_min (half_pos hδ) (lt_min hδ'_pos (lt_min hδ_m_pos hδ_τ_pos))
    have hδ₃_le_half : δ₃ ≤ δ / 2 := min_le_left _ _
    have hδ₃_le' : δ₃ ≤ δ' := (min_le_right _ _).trans (min_le_left _ _)
    have hδ₃_le_m : δ₃ ≤ δ_m := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ₃_le_τ : δ₃ ≤ δ_τ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hδ₃_lt_δ : δ₃ < δ := hδ₃_le_half.trans_lt (half_lt_self hδ)
    have hP_mono : StrictMonoOn P (Set.Ioo (-δ₃) δ₃) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo (-δ₃) δ₃) ?_ ?_
      · exact hP_cd.continuousOn.mono (Set.Ioo_subset_Ioo (neg_le_neg hδ₃_lt_δ.le) hδ₃_lt_δ.le)
      · intro s hs
        rw [interior_Ioo] at hs
        exact hδ_m (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          exact ⟨by linarith [hs.1, hδ₃_le_m], hs.2.trans_le hδ₃_le_m⟩)
    obtain ⟨δ_back, hδ_back_mem, hδ_back⟩ : ∃ db ∈ Set.Ioc 0 δ₃,
        ∀ s ∈ Set.Ioo (-db) db, P s ∈ Set.Ioo (-δ₃) δ₃ := by
      obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.1
        (hP_cont (hP0.symm ▸ isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ₃_pos, hδ₃_pos⟩))
      refine ⟨min r δ₃, ⟨lt_min hr hδ₃_pos, min_le_right _ _⟩, fun s hs => hr_sub ?_⟩
      simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using
        ⟨by linarith [hs.1, min_le_left r δ₃], hs.2.trans_le (min_le_left _ _)⟩
    have hδ_back_pos : 0 < δ_back := hδ_back_mem.1
    -- Compact collar `K_seg` on the section: closed and disjoint from `Γ` directly by `hret_pt 0`
    let seg_set : Set ℝ := Set.Icc (-δ₃) δ₃ \ Set.Ioo (-δ_back) δ_back
    let K_seg : Set (ℝ × ℝ) := (fun u : ℝ => p₀ + u • n) '' seg_set
    have hK_seg_closed : IsClosed K_seg := by
      have hcomp : IsCompact seg_set := isCompact_Icc.diff isOpen_Ioo
      exact (hcomp.image (by fun_prop : Continuous fun u : ℝ => p₀ + u • n)).isClosed
    have hΓ_disj_K_seg : Disjoint Γ K_seg := by
      rw [Set.disjoint_left]
      rintro x hxΓ ⟨u, ⟨hu_Icc, hu_not⟩, hu_eq⟩
      have hu_ne : u ≠ 0 := by
        rintro rfl
        exact hu_not ⟨neg_lt_zero.2 hδ_back_pos, hδ_back_pos⟩
      have hΓ_eq : Γ = γ '' Set.Icc 0 T₀ := by
        ext y
        rw [hmin.2.2.2.1]
        constructor
        · rintro ⟨t, rfl⟩
          obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ico hT₀ t 0
          refine ⟨t + k • T₀, ⟨hk.1, by linarith [hk.2]⟩, ?_⟩
          have hper : Function.Periodic γ T₀ := hmin.2.2.1
          simpa using (hper.zsmul k t)
        · rintro ⟨t, _, rfl⟩
          exact ⟨t, rfl⟩
      rw [hΓ_eq] at hxΓ
      rcases hxΓ with ⟨t, ht_Icc, rfl⟩
      rcases eq_or_lt_of_le ht_Icc.1 with rfl | ht_pos
      · rw [hγ₀] at hu_eq
        have hsm : u • n = 0 := by
          have : p₀ + u • n = p₀ := hu_eq
          exact add_left_cancel (this.trans (by simp : p₀ = p₀ + 0))
        rcases smul_eq_zero.1 hsm with rfl | hn0
        · exact hu_ne rfl
        · exact hn_ne hn0
      · rcases eq_or_lt_of_le ht_Icc.2 with ht_eq | ht_lt
        · have hγT₀ : γ T₀ = p₀ := by simpa [hγ₀] using hmin.2.2.1 0
          rw [ht_eq, hγT₀] at hu_eq
          have hsm : u • n = 0 := by
            have : p₀ + u • n = p₀ := hu_eq
            exact add_left_cancel (this.trans (by simp : p₀ = p₀ + 0))
          rcases smul_eq_zero.1 hsm with rfl | hn0
          · exact hu_ne rfl
          · exact hn_ne hn0
        · obtain ⟨γ₀, hγ₀_ode, hγ₀_0, _, _, hγ₀_no⟩ := hret_pt 0 ⟨neg_lt_zero.2 hδ, hδ⟩
          have huniq : γ t = γ₀ t := quadField_ode_unique (X := X) isPreconnected_Icc
            (left_mem_Icc.2 hT₀.le)
            (fun r hr => (hmin.2.1 r).hasDerivWithinAt)
            (fun r hr => (hγ₀_ode r (hτ0.symm ▸ hr)).hasDerivWithinAt)
            (by rw [hγ₀, hγ₀_0, zero_smul, add_zero]) t ht_Icc
          have hu_Ioo : u ∈ Set.Ioo (-δ) δ :=
            ⟨by linarith [hu_Icc.1, hδ₃_lt_δ], hu_Icc.2.trans_lt hδ₃_lt_δ⟩
          exact hγ₀_no t ⟨ht_pos, hτ0.symm ▸ ht_lt⟩ ⟨u, hu_Ioo, by rw [← huniq, hu_eq]⟩
    -- Crossing tube `ball p₀ r₀` producing a point `p₀ + s₀ • n` with `s₀ ∈ Ioo (-δ_back) δ_back`
    let δ_coord : ℝ := δ_back * (n.1 ^ 2 + n.2 ^ 2) / (|n.1| + |n.2| + 1)
    have hδ_coord_pos : 0 < δ_coord :=
      div_pos (mul_pos hδ_back_pos (sq_add_sq_pos_of_det2_ne_zero htrans)) (by positivity)
    let G_q : (ℝ × ℝ) × ℝ → ℝ := fun q => det2 (qf.flow (X, q.1) q.2 - p₀) n
    have hG_q_cont : ∀ t ∈ Set.Ioo (-(1 / 2)) (T₀ + 1 / 2), ContinuousAt G_q (p₀, t) := by
      intro t ht
      let G_fl : ℝ × QuadField × (ℝ × ℝ) → ℝ × ℝ := fun r => qf.flow r.2 r.1
      let g_fl : (ℝ × ℝ) × ℝ → ℝ × QuadField × (ℝ × ℝ) := fun q => (q.2, X, q.1)
      have hfl := hflow_cdOn.contDiffAt (hopen_flow.mem_nhds (x := (t, X, p₀)) ⟨ht, hUX_mem, hUx_mem⟩)
      have hsub : ContinuousAt g_fl (p₀, t) := by fun_prop
      have hfl' := hfl.continuousAt.comp (f := g_fl) (g := G_fl) hsub
      exact (((continuousAt_fst.comp (hfl'.sub continuousAt_const)).mul continuousAt_const).sub
        ((continuousAt_snd.comp (hfl'.sub continuousAt_const)).mul continuousAt_const))
    have hG0_deriv : HasDerivAt (fun t => G_q (p₀, t)) (det2 v₀ n) 0 := by
      have hd := hasDerivAt_det2_sub (p₀ := p₀) (n := n)
        (hflow_ode (X, p₀) ⟨hUX_mem, hUx_mem⟩ 0 ⟨by linarith, by linarith⟩)
      simpa [G_q, qf.flow_self 0 ⟨by linarith, by linarith⟩, hγ₀, v₀] using hd
    obtain ⟨ε_c, hε_c_pos, hε_c_sign, hε_c_norm⟩ : ∃ ec ∈ Set.Ioo 0 (1 / 4 : ℝ),
        G_q (p₀, -ec) * G_q (p₀, ec) < 0 ∧ ∀ t ∈ Set.Icc (-ec) ec, ‖γ t - p₀‖ < δ_coord / 2 := by
      have hG00 : G_q (p₀, 0) = 0 := by
        dsimp [G_q]; rw [qf.flow_self 0 ⟨by linarith, by linarith⟩, hγ₀, sub_self]; simp
      have hpos_r : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * G_q (p₀, t) * det2 v₀ n := by
        have h1 : Tendsto (fun t => t⁻¹ • (G_q (p₀, 0 + t) - G_q (p₀, 0)) * det2 v₀ n) (𝓝[≠] 0)
            (𝓝 (det2 v₀ n * det2 v₀ n)) := (hG0_deriv.tendsto_slope_zero).mul_const _
        have h2 : 0 < det2 v₀ n * det2 v₀ n := mul_self_pos.2 hdet_v₀n
        have h3 := (h1.mono_left (nhdsWithin_mono 0 fun _ (hx : _ ∈ Set.Ioi 0) => ne_of_gt hx)) (Ioi_mem_nhds h2)
        filter_upwards [h3, self_mem_nhdsWithin] with t ht _
        simpa [smul_eq_mul, zero_add, hG00, sub_zero] using ht
      have hneg_l : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * G_q (p₀, -t) * det2 v₀ n < 0 := by
        have hcomp : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.2 ⟨by simpa only [neg_zero] using ((show ContinuousAt (fun t : ℝ => -t) (0 : ℝ) from continuous_neg.continuousAt).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))),
            eventually_mem_nhdsWithin.mono fun t (ht : t ∈ Set.Ioi 0) => neg_ne_zero.2 (ne_of_gt ht)⟩
        have h1 := ((hG0_deriv.tendsto_slope_zero).mul_const (det2 v₀ n)).comp hcomp
        have h2 : 0 < det2 v₀ n * det2 v₀ n := mul_self_pos.2 hdet_v₀n
        filter_upwards [h1 (Ioi_mem_nhds h2)] with t ht
        have hlim : (-t)⁻¹ * G_q (p₀, -t) * det2 v₀ n = -(t⁻¹ * G_q (p₀, -t) * det2 v₀ n) := by ring
        have ht' : (-t)⁻¹ * G_q (p₀, -t) * det2 v₀ n > 0 := by
          simpa [Function.comp_def, smul_eq_mul, zero_add, hG00, sub_zero] using ht
        linarith
      have hγ_cont0 : ContinuousAt (fun t => ‖γ t - p₀‖) 0 := ((hmin.2.1 0).continuousAt.sub continuousAt_const).norm
      obtain ⟨rγ, hrγ, hrγ_sub⟩ := Metric.mem_nhds_iff.1
        (hγ_cont0 (by simpa [hγ₀] using Iio_mem_nhds (half_pos hδ_coord_pos)))
      have hIoo : Set.Ioo (0 : ℝ) (min (1 / 4) rγ) ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT (lt_min (by norm_num) hrγ)
      obtain ⟨ec, ⟨hec_pos, hec_neg, hec_Ioo⟩, _⟩ := ((hpos_r.and (hneg_l.and hIoo)).and self_mem_nhdsWithin).exists
      refine ⟨ec, ⟨hec_Ioo.1, hec_Ioo.2.trans_le (min_le_left _ _)⟩, ?_, fun t ht => ?_⟩
      · have hmul : (ec⁻¹ * G_q (p₀, ec) * det2 v₀ n) * (ec⁻¹ * G_q (p₀, -ec) * det2 v₀ n) < 0 :=
          mul_neg_of_pos_of_neg hec_pos hec_neg
        have hfactor : (ec⁻¹ * G_q (p₀, ec) * det2 v₀ n) * (ec⁻¹ * G_q (p₀, -ec) * det2 v₀ n) =
            (ec⁻¹ * det2 v₀ n) ^ 2 * (G_q (p₀, -ec) * G_q (p₀, ec)) := by ring
        rw [hfactor] at hmul
        exact neg_of_mul_neg_right hmul (sq_nonneg _)
      · have ht_ball : t ∈ Metric.ball (0 : ℝ) rγ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          have hec_r : ec < rγ := hec_Ioo.2.trans_le (min_le_right _ _)
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact hrγ_sub ht_ball
    obtain ⟨r_ux, hr_ux, hux_sub⟩ := Metric.mem_nhds_iff.1 (hUx_open.mem_nhds hUx_mem)
    obtain ⟨r_sg, hr_sg, hsg_sub⟩ : ∃ r_sg > 0, ∀ q ∈ Metric.ball p₀ r_sg, G_q (q, -ε_c) * G_q (q, ε_c) < 0 := by
      have h1 : ContinuousAt (fun q => G_q (q, -ε_c)) p₀ :=
        (hG_q_cont (-ε_c) ⟨by linarith [hε_c_pos.2], by linarith [hε_c_pos.1]⟩).comp
          (f := fun q : ℝ × ℝ => (q, -ε_c)) (g := G_q) (continuousAt_id.prodMk continuousAt_const)
      have h2 : ContinuousAt (fun q => G_q (q, ε_c)) p₀ :=
        (hG_q_cont ε_c ⟨by linarith [hε_c_pos.1], by linarith [hε_c_pos.2]⟩).comp
          (f := fun q : ℝ × ℝ => (q, ε_c)) (g := G_q) (continuousAt_id.prodMk continuousAt_const)
      exact Metric.mem_nhds_iff.1 ((h1.mul h2) (Iio_mem_nhds hε_c_sign))
    obtain ⟨r_nm, hr_nm, hnm_sub⟩ : ∃ r_nm > 0, ∀ q ∈ Metric.ball p₀ r_nm, ∀ t ∈ Set.Icc (-ε_c) ε_c,
        ‖qf.flow (X, q) t - p₀‖ < δ_coord := by
      have hcov : ∀ t : Set.Icc (-ε_c) ε_c, ∃ rt > 0, ∃ rq > 0,
          ∀ q ∈ Metric.ball p₀ rq, ∀ t' ∈ Metric.ball (t : ℝ) rt,
            ‖qf.flow (X, q) t' - γ (t : ℝ)‖ < δ_coord / 2 := by
        intro t
        have ht_Ioo : (t : ℝ) ∈ Set.Ioo (-(1 / 2)) (T₀ + 1 / 2) :=
          ⟨by linarith [t.2.1, hε_c_pos.2], by linarith [t.2.2, hε_c_pos.2]⟩
        let G_fl : ℝ × QuadField × (ℝ × ℝ) → ℝ × ℝ := fun r => qf.flow r.2 r.1
        let g_fl : (ℝ × ℝ) × ℝ → ℝ × QuadField × (ℝ × ℝ) := fun q => (q.2, X, q.1)
        have hfl := hflow_cdOn.contDiffAt (hopen_flow.mem_nhds (x := ((t : ℝ), X, p₀)) ⟨ht_Ioo, hUX_mem, hUx_mem⟩)
        have hc : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => ‖qf.flow (X, q.1) q.2 - γ (t : ℝ)‖) (p₀, t) := by
          have hfl' := hfl.continuousAt.comp (f := g_fl) (g := G_fl)
            (by fun_prop : ContinuousAt g_fl (p₀, t))
          exact (hfl'.sub continuousAt_const).norm
        have hc0 : ‖qf.flow (X, p₀) t - γ (t : ℝ)‖ = 0 := by
          rw [qf.flow_self t ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩, sub_self, norm_zero]
        have hev_t : ∀ᶠ x : (ℝ × ℝ) × ℝ in 𝓝 (p₀, (t : ℝ)),
            ‖qf.flow (X, x.1) x.2 - γ (t : ℝ)‖ < δ_coord / 2 :=
          hc (show Set.Iio (δ_coord / 2) ∈ 𝓝 ‖qf.flow (X, p₀) (t : ℝ) - γ (t : ℝ)‖ from by
            rw [hc0]; exact Iio_mem_nhds (half_pos hδ_coord_pos))
        obtain ⟨U, hU_mem, hU_sub⟩ := Filter.eventually_iff_exists_mem.1 hev_t
        rcases mem_nhds_prod_iff.1 hU_mem with ⟨Uq, hUq, Ut, hUt, hrect⟩
        obtain ⟨rq, hrq, hUq_sub⟩ := Metric.mem_nhds_iff.1 hUq
        obtain ⟨rt, hrt, hUt_sub⟩ := Metric.mem_nhds_iff.1 hUt
        exact ⟨rt, hrt, rq, hrq, fun q hq t' ht' => hU_sub (q, t') (hrect ⟨hUq_sub hq, hUt_sub ht'⟩)⟩
      choose rt hrt rq hrq hprop using hcov
      obtain ⟨fin, hfin⟩ := isCompact_Icc.elim_finite_subcover
        (fun t : Set.Icc (-ε_c) ε_c => Metric.ball (t : ℝ) (rt t))
        (fun _ => Metric.isOpen_ball)
        (fun t ht => Set.mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hrt ⟨t, ht⟩)⟩)
      have hfin_ne : fin.Nonempty := by
        obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.1 (hfin (left_mem_Icc.2 (by linarith [hε_c_pos.1])))
        exact ⟨t, ht⟩
      refine ⟨fin.inf' hfin_ne rq, ?_, fun q hq t ht => ?_⟩
      · change 0 < fin.inf' hfin_ne rq
        rw [Finset.lt_inf'_iff]; intro i _; exact hrq i
      · obtain ⟨i, hi_mem, hi_ball⟩ := Set.mem_iUnion₂.1 (hfin ht)
        have h1 := hprop i q ((Metric.mem_ball.1 hq).trans_le (Finset.inf'_le rq hi_mem)) t hi_ball
        have h2 := hε_c_norm (i : ℝ) i.2
        calc ‖qf.flow (X, q) t - p₀‖
            ≤ ‖qf.flow (X, q) t - γ (i : ℝ)‖ + ‖γ (i : ℝ) - p₀‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (qf.flow (X, q) t - γ (i : ℝ)) (γ (i : ℝ) - p₀)
          _ < δ_coord / 2 + δ_coord / 2 := add_lt_add h1 h2
          _ = δ_coord := add_halves _
    -- Global Lipschitz constant for `X.eval` on `closedBall 0 (R_Γ + 1)`
    have hγ_bnd : ∃ R_Γ : ℝ, 0 < R_Γ ∧ ∀ t ∈ Set.Icc 0 T₀, ‖γ t‖ ≤ R_Γ := by
      have hc : ContinuousOn (fun t => ‖γ t‖) (Set.Icc 0 T₀) :=
        (continuous_iff_continuousAt.2 fun t => (hmin.2.1 t).continuousAt).norm.continuousOn
      obtain ⟨tm, _, htm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hT₀.le⟩ hc
      refine ⟨max 1 (‖γ tm‖), by positivity, fun t ht => (htm_max ht).trans (le_max_right _ _)⟩
    obtain ⟨R_Γ, hR_Γ_pos, hγ_le_R⟩ := hγ_bnd
    have hLip_X : ∃ K : ℝ≥0, LipschitzOnWith K X.eval (Metric.closedBall (0 : ℝ × ℝ) (R_Γ + 1)) := by
      have hcd_X : ContinuousOn (fun y : ℝ × ℝ => fderiv ℝ X.eval y) (Metric.closedBall (0 : ℝ × ℝ) (R_Γ + 1)) :=
        (((contDiff_quadField_eval.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
          (contDiff_const.prodMk contDiff_id)).continuous_fderiv (by simp)).continuousOn
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ) (R_Γ + 1)).exists_bound_of_continuousOn hcd_X
      set K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
      refine ⟨K, Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (𝕜 := ℝ)
        (f' := fun y => fderiv ℝ X.eval y) ?_ ?_ (convex_closedBall _ _)⟩
      · intro y _
        exact ((contDiff_quadField_eval.comp (contDiff_const.prodMk contDiff_id)).differentiable
          (by simp) y).hasFDerivAt.hasFDerivWithinAt
      · intro y hy
        rw [← NNReal.coe_le_coe]
        exact (hC y hy).trans (le_max_left _ _)
    obtain ⟨K_lip, hLip_X⟩ := hLip_X
    -- Combine all radii cleanly into `r₀`, `r_W`, and open neighborhood `W`
    let r₀ : ℝ := min (min r_ux r_sg) r_nm
    have hr₀_pos : 0 < r₀ := lt_min (lt_min hr_ux hr_sg) hr_nm
    let r_W : ℝ := min (r₀ * Real.exp (-(K_lip : ℝ) * T₀)) 1
    have hr_W_pos : 0 < r_W := lt_min (mul_pos hr₀_pos (Real.exp_pos _)) one_pos
    let W_tube : Set (ℝ × ℝ) := ⋃ t ∈ Set.Icc 0 T₀, Metric.ball (γ t) r_W
    let W : Set (ℝ × ℝ) := W_tube ∩ K_segᶜ
    have hW_open : IsOpen W :=
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball).inter hK_seg_closed.isOpen_compl
    have hΓ_sub_W : Γ ⊆ W := by
      intro x hx
      refine ⟨?_, Set.disjoint_left.1 hΓ_disj_K_seg hx⟩
      have hx_rng : x ∈ Set.range γ := by rwa [← hmin.2.2.2.1]
      rcases hx_rng with ⟨t, rfl⟩
      obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ico hT₀ t 0
      refine Set.mem_iUnion₂.2 ⟨t + k • T₀, ⟨hk.1, by linarith [hk.2]⟩, ?_⟩
      have hper : Function.Periodic γ T₀ := hmin.2.2.1
      have heq : γ (t + k • T₀) = γ t := by simpa using (hper.zsmul k t)
      rw [heq]
      exact Metric.mem_ball_self hr_W_pos
    refine ⟨hΓ, W, hW_open.mem_nhdsSet.2 hΓ_sub_W, fun Γ' hΓ' hΓ'_sub_W => ?_⟩
    rcases hΓ' with ⟨γ', T', hT', hode', hper', rfl, _⟩
    have hz₀_W : γ' 0 ∈ W_tube := (hΓ'_sub_W ⟨0, rfl⟩).1
    obtain ⟨t_st, ht_st_Icc, ht_st_ball⟩ := Set.mem_iUnion₂.1 hz₀_W
    have hq_ball : γ' (T₀ - t_st) ∈ Metric.ball p₀ r₀ := by
      let f1 : ℝ → ℝ × ℝ := fun s => γ' s
      let f2 : ℝ → ℝ × ℝ := fun s => γ (t_st + s)
      have hT_diff : 0 ≤ T₀ - t_st := sub_nonneg.2 ht_st_Icc.2
      have hf1_cont : ContinuousOn f1 (Set.Icc 0 (T₀ - t_st)) :=
        (continuous_iff_continuousAt.2 fun t => (hode' t).continuousAt).continuousOn
      have hf2_cont : ContinuousOn f2 (Set.Icc 0 (T₀ - t_st)) :=
        (continuous_iff_continuousAt.2 fun s => ((hmin.2.1 (t_st + s)).comp_const_add t_st s).continuousAt).continuousOn
      have hf1_ode : ∀ s ∈ Set.Ico 0 (T₀ - t_st), HasDerivWithinAt f1 (X.eval (f1 s)) (Set.Ici s) s :=
        fun s _ => (hode' s).hasDerivWithinAt
      have hf2_ode : ∀ s ∈ Set.Ico 0 (T₀ - t_st), HasDerivWithinAt f2 (X.eval (f2 s)) (Set.Ici s) s :=
        fun s _ => ((hmin.2.1 (t_st + s)).comp_const_add t_st s).hasDerivWithinAt
      have hf1_mem : ∀ s ∈ Set.Ico 0 (T₀ - t_st), f1 s ∈ Metric.closedBall (0 : ℝ × ℝ) (R_Γ + 1) := by
        intro s _
        obtain ⟨ts, hts_Icc, hts_ball⟩ := Set.mem_iUnion₂.1 (hΓ'_sub_W ⟨s, rfl⟩).1
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖f1 s‖ ≤ ‖f1 s - γ ts‖ + ‖γ ts‖ := by simpa [sub_add_cancel] using norm_add_le (f1 s - γ ts) (γ ts)
          _ ≤ 1 + R_Γ := add_le_add ((Metric.mem_ball.1 hts_ball).le.trans (min_le_right _ _)) (hγ_le_R ts hts_Icc)
          _ = R_Γ + 1 := add_comm _ _
      have hf2_mem : ∀ s ∈ Set.Ico 0 (T₀ - t_st), f2 s ∈ Metric.closedBall (0 : ℝ × ℝ) (R_Γ + 1) := by
        intro s hs
        rw [Metric.mem_closedBall, dist_zero_right]
        have hts_Icc : t_st + s ∈ Set.Icc 0 T₀ := ⟨by linarith [ht_st_Icc.1, hs.1], by linarith [hs.2]⟩
        exact (hγ_le_R _ hts_Icc).trans (by linarith)
      have hgron := dist_le_of_trajectories_ODE_of_mem (a := 0) (b := T₀ - t_st)
        (fun _ _ => hLip_X) hf1_cont hf1_ode hf1_mem hf2_cont hf2_ode hf2_mem
        (le_rfl : dist (f1 0) (f2 0) ≤ dist (f1 0) (f2 0)) (T₀ - t_st) (right_mem_Icc.2 hT_diff)
      have hf2_end : f2 (T₀ - t_st) = p₀ := by
        dsimp [f2]; rw [add_sub_cancel]; simpa [hγ₀] using hmin.2.2.1 0
      have hf10 : f1 0 = γ' 0 := rfl
      have hf20 : f2 0 = γ t_st := by dsimp only [f2]; rw [add_zero]
      rw [Metric.mem_ball, ← hf2_end]
      calc dist (γ' (T₀ - t_st)) (f2 (T₀ - t_st))
          ≤ dist (f1 0) (f2 0) * Real.exp ((K_lip : ℝ) * (T₀ - t_st - 0)) := hgron
        _ = dist (γ' 0) (γ t_st) * Real.exp ((K_lip : ℝ) * (T₀ - t_st - 0)) := by rw [hf10, hf20]
        _ < r_W * Real.exp ((K_lip : ℝ) * T₀) := by
          have hexp_le : Real.exp ((K_lip : ℝ) * (T₀ - t_st - 0)) ≤ Real.exp ((K_lip : ℝ) * T₀) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht_st_Icc.1]) K_lip.coe_nonneg)
          calc dist (γ' 0) (γ t_st) * Real.exp ((K_lip : ℝ) * (T₀ - t_st - 0))
              ≤ dist (γ' 0) (γ t_st) * Real.exp ((K_lip : ℝ) * T₀) :=
                mul_le_mul_of_nonneg_left hexp_le dist_nonneg
            _ < r_W * Real.exp ((K_lip : ℝ) * T₀) :=
                mul_lt_mul_of_pos_right (Metric.mem_ball.1 ht_st_ball) (Real.exp_pos _)
        _ ≤ (r₀ * Real.exp (-(K_lip : ℝ) * T₀)) * Real.exp ((K_lip : ℝ) * T₀) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
        _ = r₀ := by rw [mul_assoc, ← Real.exp_add]; simp
    let q : ℝ × ℝ := γ' (T₀ - t_st)
    have hq_ux : q ∈ Ux := hux_sub (Metric.mem_ball.2 ((Metric.mem_ball.1 hq_ball).trans_le ((min_le_left _ _).trans (min_le_left _ _))))
    have hq_sg : G_q (q, -ε_c) * G_q (q, ε_c) < 0 := hsg_sub q (Metric.mem_ball.2 ((Metric.mem_ball.1 hq_ball).trans_le ((min_le_left _ _).trans (min_le_right _ _))))
    have hq_nm : q ∈ Metric.ball p₀ r_nm := Metric.mem_ball.2 ((Metric.mem_ball.1 hq_ball).trans_le (min_le_right _ _))
    have hGq_cont_t : ContinuousOn (fun t => G_q (q, t)) (Set.Icc (-ε_c) ε_c) := fun t ht =>
      (hasDerivAt_det2_sub (hflow_ode (X, q) ⟨hUX_mem, hq_ux⟩ t
        ⟨by linarith [ht.1, hε_c_pos.2], by linarith [ht.2, hε_c_pos.2]⟩)).continuousAt.continuousWithinAt
    obtain ⟨r_cross, hr_cross_mem, hr_cross_eq⟩ : ∃ rc ∈ Set.Icc (-ε_c) ε_c, G_q (q, rc) = 0 := by
      have h_le : -ε_c ≤ ε_c := by linarith [hε_c_pos.1]
      rcases lt_or_gt_of_ne (by intro h0; rw [h0, zero_mul] at hq_sg; exact lt_irrefl 0 hq_sg : G_q (q, -ε_c) ≠ 0) with hneg | hpos
      · have hpos' : 0 < G_q (q, ε_c) := by nlinarith
        exact intermediate_value_Icc h_le hGq_cont_t ⟨hneg.le, hpos'.le⟩
      · have hneg' : G_q (q, ε_c) < 0 := by nlinarith
        exact intermediate_value_Icc' h_le hGq_cont_t ⟨hneg'.le, hpos.le⟩
    have hflow_q_eq : qf.flow (X, q) r_cross = γ' (T₀ - t_st + r_cross) := by
      rcases le_total 0 r_cross with hr0 | hr0
      · exact quadField_ode_unique (X := X) isPreconnected_Icc (left_mem_Icc.2 hr0)
          (fun t ht => (hflow_ode (X, q) ⟨hUX_mem, hq_ux⟩ t
            ⟨by linarith [ht.1], by linarith [ht.2, hr_cross_mem.2, hε_c_pos.2]⟩).hasDerivWithinAt)
          (fun t _ => ((hode' (T₀ - t_st + t)).comp_const_add (T₀ - t_st) t).hasDerivWithinAt)
          (by rw [hflow_0 (X, q) ⟨hUX_mem, hq_ux⟩, add_zero]) r_cross (right_mem_Icc.2 hr0)
      · exact quadField_ode_unique (X := X) isPreconnected_Icc (right_mem_Icc.2 hr0)
          (fun t ht => (hflow_ode (X, q) ⟨hUX_mem, hq_ux⟩ t
            ⟨by linarith [ht.1, hr_cross_mem.1, hε_c_pos.2], by linarith [ht.2]⟩).hasDerivWithinAt)
          (fun t _ => ((hode' (T₀ - t_st + t)).comp_const_add (T₀ - t_st) t).hasDerivWithinAt)
          (by rw [hflow_0 (X, q) ⟨hUX_mem, hq_ux⟩, add_zero]) r_cross (left_mem_Icc.2 hr0)
    let w_cross : ℝ × ℝ := qf.flow (X, q) r_cross
    let s₀ : ℝ := (n.1 * (w_cross.1 - p₀.1) + n.2 * (w_cross.2 - p₀.2)) / (n.1 ^ 2 + n.2 ^ 2)
    have hs₀_pt : w_cross = p₀ + s₀ • n := eq_add_smul_of_det2_sub_eq_zero hn_ne hr_cross_eq
    have hs₀_Ioo : s₀ ∈ Set.Ioo (-δ_back) δ_back := by
      have hnorm := hnm_sub q hq_nm r_cross hr_cross_mem
      have h1 : |w_cross.1 - p₀.1| ≤ ‖w_cross - p₀‖ := by rw [Prod.norm_def]; exact le_max_left _ _
      have h2 : |w_cross.2 - p₀.2| ≤ ‖w_cross - p₀‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      have habs : |s₀| < δ_back := by
        rw [show s₀ = (n.1 * (w_cross.1 - p₀.1) + n.2 * (w_cross.2 - p₀.2)) / (n.1 ^ 2 + n.2 ^ 2) from rfl,
          abs_div, abs_of_pos (sq_add_sq_pos_of_det2_ne_zero htrans)]
        have hnum : |n.1 * (w_cross.1 - p₀.1) + n.2 * (w_cross.2 - p₀.2)| ≤
            (|n.1| + |n.2| + 1) * ‖w_cross - p₀‖ := by
          calc |n.1 * (w_cross.1 - p₀.1) + n.2 * (w_cross.2 - p₀.2)|
              ≤ |n.1| * |w_cross.1 - p₀.1| + |n.2| * |w_cross.2 - p₀.2| := by
                exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
            _ ≤ |n.1| * ‖w_cross - p₀‖ + |n.2| * ‖w_cross - p₀‖ := by gcongr
            _ ≤ (|n.1| + |n.2| + 1) * ‖w_cross - p₀‖ := by nlinarith [norm_nonneg (w_cross - p₀)]
        have hnum_lt : |n.1 * (w_cross.1 - p₀.1) + n.2 * (w_cross.2 - p₀.2)| < δ_back * (n.1 ^ 2 + n.2 ^ 2) := by
          calc |n.1 * (w_cross.1 - p₀.1) + n.2 * (w_cross.2 - p₀.2)|
              ≤ (|n.1| + |n.2| + 1) * ‖w_cross - p₀‖ := hnum
            _ < (|n.1| + |n.2| + 1) * δ_coord := mul_lt_mul_of_pos_left hnorm (by positivity)
            _ = δ_back * (n.1 ^ 2 + n.2 ^ 2) := by
              dsimp [δ_coord]
              have hden_pos : (0 : ℝ) < |n.1| + |n.2| + 1 := by positivity
              field_simp [hden_pos.ne']
        exact (div_lt_iff₀ (sq_add_sq_pos_of_det2_ne_zero htrans)).2 hnum_lt
      exact abs_lt.1 habs
    let t_shift : ℝ := T₀ - t_st + r_cross
    let γ'' : ℝ → ℝ × ℝ := fun t => γ' (t_shift + t)
    have hγ''_ode : ∀ t, HasDerivAt γ'' (X.eval (γ'' t)) t := fun t =>
      (hode' (t_shift + t)).comp_const_add t_shift t
    have hγ''_per : ∀ t, γ'' (t + T') = γ'' t := fun t => by
      dsimp only [γ'']; rw [← add_assoc]; exact hper' (t_shift + t)
    have hγ''_0 : γ'' 0 = p₀ + s₀ • n := by
      dsimp only [γ'']; rw [add_zero]; dsimp only [t_shift]; rw [← hflow_q_eq]; exact hs₀_pt
    have hγ''_range : Set.range γ'' = Set.range γ' := by
      ext x; constructor
      · rintro ⟨t, rfl⟩; exact ⟨t_shift + t, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨t - t_shift, by dsimp [γ'']; ring_nf⟩
    by_cases hs₀_0 : s₀ = 0
    · rw [hs₀_0, zero_smul, add_zero] at hγ''_0
      have heq := quadField_ode_unique_univ hγ''_ode hmin.2.1 (by rw [hγ''_0, hγ₀])
      have h_eq_rng : Set.range γ'' = Set.range γ := by
        ext x; constructor
        · rintro ⟨t, rfl⟩; exact ⟨t, (heq t).symm⟩
        · rintro ⟨t, rfl⟩; exact ⟨t, heq t⟩
      exact hγ''_range.symm.trans (h_eq_rng.trans hmin.2.2.2.1.symm)
    · exfalso
      let step : ℝ × ℝ → ℝ × ℝ := fun ⟨s, t⟩ => (P s, t + τ s)
      let seq : ℕ → ℝ × ℝ := fun k => step^[k] (s₀, 0)
      let s_seq : ℕ → ℝ := fun k => (seq k).1
      let t_seq : ℕ → ℝ := fun k => (seq k).2
      have hseq_core : ∀ k : ℕ, s_seq k ∈ Set.Ioo (-δ_back) δ_back ∧
          γ'' (t_seq k) = p₀ + s_seq k • n ∧
          (k : ℝ) * (T₀ / 2) ≤ t_seq k := by
        intro k
        induction k with
        | zero =>
          refine ⟨hs₀_Ioo, ?_, by simp [t_seq, seq]⟩
          simpa [t_seq, s_seq, seq] using hγ''_0
        | succ k ih =>
          obtain ⟨hsk_back, hγk_eq, htk_ge⟩ := ih
          have hsk_δ₃ : s_seq k ∈ Set.Ioo (-δ₃) δ₃ :=
            ⟨by linarith [hsk_back.1, hδ_back_mem.2], hsk_back.2.trans_le hδ_back_mem.2⟩
          have hsk_δ : s_seq k ∈ Set.Ioo (-δ) δ :=
            ⟨by linarith [hsk_δ₃.1, hδ₃_lt_δ], lt_trans hsk_δ₃.2 hδ₃_lt_δ⟩
          have hPsk_δ₃ : P (s_seq k) ∈ Set.Ioo (-δ₃) δ₃ := hδ_back (s_seq k) hsk_back
          obtain ⟨γk, hγk_ode, hγk_0, hγk_ret, hτk_pos, _⟩ := hret_pt (s_seq k) hsk_δ
          have hnext_s : s_seq (k + 1) = P (s_seq k) := by
            simp [s_seq, seq, Function.iterate_succ_apply', step]
          have hnext_t : t_seq (k + 1) = t_seq k + τ (s_seq k) := by
            simp [t_seq, s_seq, seq, Function.iterate_succ_apply', step]
          have huniq : γk (τ (s_seq k)) = γ'' (t_seq k + τ (s_seq k)) := quadField_ode_unique (X := X)
            isPreconnected_Icc (left_mem_Icc.2 hτk_pos.le)
            (fun r hr => (hγk_ode r hr).hasDerivWithinAt)
            (fun r _ => ((hγ''_ode (t_seq k + r)).comp_const_add (t_seq k) r).hasDerivWithinAt)
            (by rw [add_zero, hγk_0, hγk_eq]) (τ (s_seq k)) (right_mem_Icc.2 hτk_pos.le)
          have hnext_γ : γ'' (t_seq (k + 1)) = p₀ + s_seq (k + 1) • n := by
            rw [hnext_t, hnext_s, ← huniq, hγk_ret]
          have hnext_W : p₀ + s_seq (k + 1) • n ∈ W := by
            rw [← hnext_γ]
            exact hΓ'_sub_W (hγ''_range ▸ ⟨t_seq (k + 1), rfl⟩)
          have hnext_back : s_seq (k + 1) ∈ Set.Ioo (-δ_back) δ_back := by
            by_contra hnot
            rw [hnext_s] at hnext_W hnot
            exact hnext_W.2 ⟨P (s_seq k), ⟨⟨hPsk_δ₃.1.le, hPsk_δ₃.2.le⟩, hnot⟩, rfl⟩
          have hτk_gt : T₀ / 2 < τ (s_seq k) := hδ_τ (by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
            exact ⟨by linarith [hsk_δ₃.1, hδ₃_le_τ], lt_of_lt_of_le hsk_δ₃.2 hδ₃_le_τ⟩)
          have hnext_t_ge : ((k + 1 : ℕ) : ℝ) * (T₀ / 2) ≤ t_seq (k + 1) := by
            rw [hnext_t]; push_cast; linarith
          exact ⟨hnext_back, hnext_γ, hnext_t_ge⟩
      have hsk_δ₃ : ∀ k : ℕ, s_seq k ∈ Set.Ioo (-δ₃) δ₃ := fun k =>
        ⟨by linarith [(hseq_core k).1.1, hδ_back_mem.2], lt_of_lt_of_le (hseq_core k).1.2 hδ_back_mem.2⟩
      have hs_ne : ∀ k ≥ 1, s_seq k ≠ s₀ := by
        have hs₀_δ' : s₀ ∈ Set.Ioo (-δ') δ' :=
          ⟨by linarith [hs₀_Ioo.1, hδ_back_mem.2, hδ₃_le'],
           lt_of_lt_of_le (lt_of_lt_of_le hs₀_Ioo.2 hδ_back_mem.2) hδ₃_le'⟩
        have hs1_ne : P s₀ ≠ s₀ := hP_no s₀ hs₀_δ' hs₀_0
        have hsucc_eq : ∀ k : ℕ, s_seq (k + 1) = P (s_seq k) := fun k => by
          simp [s_seq, seq, Function.iterate_succ_apply', step]
        have hs₀_eq : s_seq 0 = s₀ := by simp [s_seq, seq]
        rcases lt_or_gt_of_ne hs1_ne with hlt | hgt
        · have hdec : ∀ k : ℕ, s_seq (k + 1) < s_seq k := by
            intro k; induction k with
            | zero => simpa [hsucc_eq 0, hs₀_eq] using hlt
            | succ k ih =>
              exact calc s_seq (k + 2) = P (s_seq (k + 1)) := hsucc_eq (k + 1)
                _ < P (s_seq k) := hP_mono (hsk_δ₃ (k + 1)) (hsk_δ₃ k) ih
                _ = s_seq (k + 1) := (hsucc_eq k).symm
          intro k hk
          have : s_seq k < s_seq 0 := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
            clear hk
            induction m with
            | zero => simpa using hdec 0
            | succ m ihm => exact (hdec (m + 1)).trans ihm
          rw [hs₀_eq] at this; exact this.ne
        · have hinc : ∀ k : ℕ, s_seq k < s_seq (k + 1) := by
            intro k; induction k with
            | zero => simpa [hsucc_eq 0, hs₀_eq] using hgt
            | succ k ih =>
              exact calc s_seq (k + 1) = P (s_seq k) := hsucc_eq k
                _ < P (s_seq (k + 1)) := hP_mono (hsk_δ₃ k) (hsk_δ₃ (k + 1)) ih
                _ = s_seq (k + 2) := (hsucc_eq (k + 1)).symm
          intro k hk
          have : s_seq 0 < s_seq k := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
            clear hk
            induction m with
            | zero => simpa using hinc 0
            | succ m ihm => exact ihm.trans (hinc (m + 1))
          rw [hs₀_eq] at this; exact this.ne'
      obtain ⟨N, hN⟩ := exists_nat_gt (T' / (T₀ / 2))
      have hN_gt : T' < t_seq N := by
        have h1 : T' < (N : ℝ) * (T₀ / 2) := (div_lt_iff₀ (half_pos hT₀)).1 hN
        exact h1.trans_le (hseq_core N).2.2
      let k_set : Finset ℕ := (Finset.range (N + 1)).filter (fun k => T' < t_seq k)
      have hk_ne : k_set.Nonempty := ⟨N, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self N), hN_gt⟩⟩
      let k1 : ℕ := k_set.min' hk_ne
      have hk1_mem := Finset.min'_mem k_set hk_ne
      have hk1_gt : T' < t_seq k1 := (Finset.mem_filter.1 hk1_mem).2
      have hk1_pos : 0 < k1 := by
        rcases Nat.eq_zero_or_pos k1 with hk0 | hpos
        · exfalso; rw [hk0] at hk1_gt; simp [t_seq, seq] at hk1_gt; linarith
        · exact hpos
      let k : ℕ := k1 - 1
      have hk_succ : k + 1 = k1 := Nat.sub_add_cancel hk1_pos
      have hk_le : t_seq k ≤ T' := by
        by_contra hlt
        push Not at hlt
        have hk1_lt : k1 < N + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hk1_mem).1
        have hk_lt_N1 : k < N + 1 := by omega
        have hmem : k ∈ k_set := Finset.mem_filter.2 ⟨Finset.mem_range.2 hk_lt_N1, hlt⟩
        have := Finset.min'_le k_set k hmem
        omega
      have hk1_gt' : T' < t_seq (k + 1) := hk_succ.symm ▸ hk1_gt
      have h_t_next : t_seq (k + 1) = t_seq k + τ (s_seq k) := by
        simp [t_seq, s_seq, seq, Function.iterate_succ_apply', step]
      have hγ_ret_T' : γ'' T' = p₀ + s₀ • n := by simpa [zero_add, hγ''_0] using hγ''_per 0
      rcases eq_or_lt_of_le hk_le with h_eq | h_lt
      · have hk_pos : 0 < k := by
          rcases Nat.eq_zero_or_pos k with hk0 | hpos
          · exfalso; rw [hk0] at h_eq; simp [t_seq, seq] at h_eq; linarith
          · exact hpos
        have hpts : p₀ + s_seq k • n = p₀ + s₀ • n := by rw [← (hseq_core k).2.1, h_eq, hγ_ret_T']
        exact hs_ne k hk_pos (smul_left_injective ℝ hn_ne (add_left_cancel hpts))
      · have hsk_δ : s_seq k ∈ Set.Ioo (-δ) δ :=
          ⟨by linarith [(hsk_δ₃ k).1, hδ₃_lt_δ], lt_trans (hsk_δ₃ k).2 hδ₃_lt_δ⟩
        obtain ⟨γk, hγk_ode, hγk_0, _, hτk_pos, hγk_no⟩ := hret_pt (s_seq k) hsk_δ
        have hdiff_Ioo : T' - t_seq k ∈ Set.Ioo 0 (τ (s_seq k)) := ⟨sub_pos.2 h_lt, by linarith⟩
        have huniq : γk (T' - t_seq k) = γ'' (t_seq k + (T' - t_seq k)) :=
          quadField_ode_unique (X := X) isPreconnected_Icc (left_mem_Icc.2 hτk_pos.le)
            (fun r hr => (hγk_ode r hr).hasDerivWithinAt)
            (fun r _ => ((hγ''_ode (t_seq k + r)).comp_const_add (t_seq k) r).hasDerivWithinAt)
            (by rw [add_zero, hγk_0, (hseq_core k).2.1]) (T' - t_seq k) (Set.Ioo_subset_Icc_self hdiff_Ioo)
        have hhit : γk (T' - t_seq k) = p₀ + s₀ • n := by
          rw [huniq, add_sub_cancel, hγ_ret_T']
        have hs₀_δ : s₀ ∈ Set.Ioo (-δ) δ :=
          ⟨by linarith [hs₀_Ioo.1, hδ_back_mem.2, hδ₃_lt_δ],
           lt_trans (lt_of_lt_of_le hs₀_Ioo.2 hδ_back_mem.2) hδ₃_lt_δ⟩
        exact hγk_no (T' - t_seq k) hdiff_Ioo ⟨s₀, hs₀_δ, hhit.symm⟩

/-- Finite return multiplicity implies `IsLimitCycle`. -/
lemma isLimitCycle_of_returnMultiplicity_lt_top {X : QuadField} {Γ : Set (ℝ × ℝ)}
    {p₀ n : ℝ × ℝ} {T₀ P τ δ}
    (hret : IsFirstReturnMap X Γ p₀ n T₀ P τ δ)
    (hlt : returnMultiplicity P < ⊤) :
    IsLimitCycle X Γ := by
  rw [isLimitCycle_iff_returnMap_isolated hret]
  have hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => P s - s) (Set.Ioo (-δ) δ) :=
    hret.2.2.2.2.1.sub contDiff_id.contDiffOn
  have hδ : 0 < δ := hret.2.2.2.1
  have hS_nat : ∃ k : ℕ, iteratedDeriv k (fun s => P s - s) 0 ≠ 0 := by
    by_contra h_empty
    push_neg at h_empty
    have htop : returnMultiplicity P = ⊤ := by
      simp [returnMultiplicity, h_empty]
    rw [htop] at hlt
    exact lt_irrefl _ hlt
  classical
  let k : ℕ := Nat.find hS_nat
  have hk_ne : iteratedDeriv k (fun s => P s - s) 0 ≠ 0 := Nat.find_spec hS_nat
  have hk_min : ∀ j < k, iteratedDeriv j (fun s => P s - s) 0 = 0 := fun j hj => by
    by_contra hj_ne
    exact Nat.find_min hS_nat hj hj_ne
  have htend := tendsto_div_pow_of_iteratedDeriv_eq_zero hδ hP_cd hk_min
  have hlim_ne : iteratedDeriv k (fun s => P s - s) 0 / (k ! : ℝ) ≠ 0 :=
    div_ne_zero hk_ne (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))
  have hnbhd : ∀ᶠ s in 𝓝[≠] (0 : ℝ), (P s - s) / s ^ k ≠ 0 := htend.eventually_ne hlim_ne
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnbhd
  obtain ⟨r, hr, hsub⟩ := hnbhd
  refine ⟨min r δ, ⟨lt_min hr hδ, min_le_right _ _⟩, fun s hs hs0 hPs => ?_⟩
  have hs_ball : s ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hs.1, min_le_left r δ], hs.2.trans_le (min_le_left _ _)⟩
  have hnz := hsub hs_ball hs0
  rw [hPs, sub_self, zero_div] at hnz
  exact hnz rfl

/-- If `P = id` in a neighborhood of `0`, then `Γ` is NOT a limit cycle. -/
lemma not_isLimitCycle_of_eventually_eq_id {X : QuadField} {Γ : Set (ℝ × ℝ)}
    {p₀ n : ℝ × ℝ} {T₀ P τ δ}
    (hret : IsFirstReturnMap X Γ p₀ n T₀ P τ δ)
    (hid : P =ᶠ[𝓝 0] id) :
    ¬ IsLimitCycle X Γ := by
  intro hlc
  rw [isLimitCycle_iff_returnMap_isolated hret] at hlc
  obtain ⟨δ', hδ', hno⟩ := hlc
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.1 hid
  let s : ℝ := min (r / 2) (δ' / 2)
  have hs_pos : 0 < s := lt_min (half_pos hr) (half_pos hδ'.1)
  have hs_Ioo : s ∈ Set.Ioo (-δ') δ' := ⟨by linarith [hs_pos, hδ'.1], (min_le_right _ _).trans_lt (half_lt_self hδ'.1)⟩
  have hs_ball : s ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  exact hno s hs_Ioo hs_pos.ne' (hsub hs_ball)

/-! ## Section 5: Repeated Rolle with multiplicity and adjacent-root opposite stability -/

private lemma getElem_le_of_pairwise {L : List ℝ} (hL : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i ≤ j) :
    L[i] ≤ L[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.1 hL) i j hi hj hlt

/-- Auxiliary induction on `k` (`M = k + 1`) for `exists_iteratedDeriv_eq_zero_of_multiplicity_sum`. -/
private lemma exists_iteratedDeriv_eq_zero_aux : ∀ (k : ℕ) {a b : ℝ} {f : ℝ → ℝ}
    {S : Finset ℝ} {w : ℝ → ℕ},
    a < b →
    ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (Set.Ioo a b) →
    (∀ x ∈ S, x ∈ Set.Ioo a b) →
    (∀ x ∈ S, 1 ≤ w x ∧ ∀ j < w x, iteratedDeriv j f x = 0) →
    k + 1 ≤ ∑ x ∈ S, w x →
    ∃ ξ ∈ Set.Ioo a b, iteratedDeriv k f ξ = 0
  | 0, a, b, f, S, w, _, _, hmem, hw, hsum => by
    have hS_ne : S.Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      simp [h_empty] at hsum
    obtain ⟨x, hx⟩ := hS_ne
    refine ⟨x, hmem x hx, ?_⟩
    simpa [iteratedDeriv_zero] using (hw x hx).2 0 (hw x hx).1
  | k + 1, a, b, f, S, w, hab, hf, hmem, hw, hsum => by
    classical
    have hS_ne : S.Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      simp [h_empty] at hsum
    let L : List ℝ := S.sort (· ≤ ·)
    have hL_len : L.length = S.card := S.length_sort _
    have hL_sorted : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
    have hL_nodup : L.Nodup := S.sort_nodup _
    have hL_strict : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] := by
      intro i j hi hj hij
      exact (List.pairwise_iff_getElem.1 hL_sorted) i j hi hj hij |>.lt_of_ne
        (fun heq => Nat.ne_of_lt hij (hL_nodup.getElem_inj_iff.1 heq))
    have hL_mem_S : ∀ (i : ℕ) (hi : i < L.length), L[i] ∈ S := fun i hi =>
      (S.mem_sort (· ≤ ·)).1 (List.getElem_mem hi)
    have hRolle : ∀ i : Fin (L.length - 1),
        ∃ y ∈ Set.Ioo L[i.1] L[i.1 + 1], deriv f y = 0 := by
      intro i
      have hi1 : i.1 < L.length := lt_of_lt_of_le i.2 (Nat.sub_le _ _)
      have hi2 : i.1 + 1 < L.length := by omega
      have hlt : L[i.1] < L[i.1 + 1] := hL_strict i.1 (i.1 + 1) hi1 hi2 (Nat.lt_succ_self _)
      have hsub : Set.Icc L[i.1] L[i.1 + 1] ⊆ Set.Ioo a b := fun t ht =>
        ⟨(hmem _ (hL_mem_S i.1 hi1)).1.trans_le ht.1, ht.2.trans_lt (hmem _ (hL_mem_S (i.1 + 1) hi2)).2⟩
      have hcont : ContinuousOn f (Set.Icc L[i.1] L[i.1 + 1]) := hf.continuousOn.mono hsub
      have hfa : f L[i.1] = 0 := by
        simpa [iteratedDeriv_zero] using (hw _ (hL_mem_S i.1 hi1)).2 0 (hw _ (hL_mem_S i.1 hi1)).1
      have hfb : f L[i.1 + 1] = 0 := by
        simpa [iteratedDeriv_zero] using (hw _ (hL_mem_S (i.1 + 1) hi2)).2 0 (hw _ (hL_mem_S (i.1 + 1) hi2)).1
      exact exists_deriv_eq_zero hlt hcont (by rw [hfa, hfb])
    choose y hy_Ioo hy_deriv using hRolle
    have hy_notin_S : ∀ i : Fin (L.length - 1), y i ∉ S := by
      intro i hyS
      obtain ⟨j, hj_len, hj_eq⟩ := List.getElem_of_mem ((S.mem_sort (· ≤ ·)).2 hyS)
      have hi1 : i.1 < L.length := lt_of_lt_of_le i.2 (Nat.sub_le _ _)
      have hi2 : i.1 + 1 < L.length := by omega
      rcases le_or_gt j i.1 with hle | hgt
      · have hle' : L[j] ≤ L[i.1] := getElem_le_of_pairwise hL_sorted hj_len hi1 hle
        rw [hj_eq] at hle'
        exact absurd (hy_Ioo i).1 (not_lt.2 hle')
      · have hge' : i.1 + 1 ≤ j := hgt
        have hle' : L[i.1 + 1] ≤ L[j] := getElem_le_of_pairwise hL_sorted hi2 hj_len hge'
        rw [hj_eq] at hle'
        exact absurd (hy_Ioo i).2 (not_lt.2 hle')
    have hy_inj : Function.Injective y := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 : i.1 + 1 ≤ j.1 := hlt
        have hi2 : i.1 + 1 < L.length := by omega
        have hj1 : j.1 < L.length := by omega
        have hle : L[i.1 + 1] ≤ L[j.1] := getElem_le_of_pairwise hL_sorted hi2 hj1 h1
        have : y i < y j := (hy_Ioo i).2.trans (hle.trans_lt (hy_Ioo j).1)
        exact this.ne hij
      · have h1 : j.1 + 1 ≤ i.1 := hgt
        have hj2 : j.1 + 1 < L.length := by omega
        have hi1 : i.1 < L.length := by omega
        have hle : L[j.1 + 1] ≤ L[i.1] := getElem_le_of_pairwise hL_sorted hj2 hi1 h1
        have : y j < y i := (hy_Ioo j).2.trans (hle.trans_lt (hy_Ioo i).1)
        exact this.ne hij.symm
    let S₁ : Finset ℝ := S.filter (fun x => 2 ≤ w x)
    let S₂ : Finset ℝ := Finset.univ.image y
    let S' : Finset ℝ := S₁ ∪ S₂
    let w' : ℝ → ℕ := fun z => if z ∈ S then w z - 1 else 1
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      rintro z hz₁ hz₂
      rw [Finset.mem_image] at hz₂
      obtain ⟨i, _, rfl⟩ := hz₂
      exact hy_notin_S i (Finset.mem_filter.1 hz₁).1
    have hmem' : ∀ z ∈ S', z ∈ Set.Ioo a b := by
      intro z hz
      rcases Finset.mem_union.1 hz with hz₁ | hz₂
      · exact hmem z (Finset.mem_filter.1 hz₁).1
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz₂
        have hi1 : i.1 < L.length := lt_of_lt_of_le i.2 (Nat.sub_le _ _)
        have hi2 : i.1 + 1 < L.length := by omega
        exact ⟨(hmem _ (hL_mem_S i.1 hi1)).1.trans (hy_Ioo i).1,
          (hy_Ioo i).2.trans (hmem _ (hL_mem_S (i.1 + 1) hi2)).2⟩
    have hw' : ∀ z ∈ S', 1 ≤ w' z ∧ ∀ j < w' z, iteratedDeriv j (deriv f) z = 0 := by
      intro z hz
      rcases Finset.mem_union.1 hz with hz₁ | hz₂
      · have hzS := (Finset.mem_filter.1 hz₁).1
        have hw2 := (Finset.mem_filter.1 hz₁).2
        refine ⟨by dsimp [w']; rw [if_pos hzS]; omega, fun j hj => ?_⟩
        dsimp [w'] at hj; rw [if_pos hzS] at hj
        rw [← iteratedDeriv_succ']
        exact (hw z hzS).2 (j + 1) (by omega)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz₂
        refine ⟨by dsimp [w']; rw [if_neg (hy_notin_S i)], fun j hj => ?_⟩
        dsimp [w'] at hj; rw [if_neg (hy_notin_S i)] at hj
        rw [Nat.lt_one_iff.1 hj, iteratedDeriv_zero]
        exact hy_deriv i
    have hsum' : k + 1 ≤ ∑ z ∈ S', w' z := by
      rw [Finset.sum_union hdisj]
      have hS₁_sum : ∑ z ∈ S₁, w' z = ∑ x ∈ S, (w x - 1) := by
        have heq1 : ∑ z ∈ S₁, w' z = ∑ z ∈ S₁, (w z - 1) :=
          Finset.sum_congr rfl fun z hz => by dsimp [w']; rw [if_pos (Finset.mem_filter.1 hz).1]
        rw [heq1]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x hxS hx_not => ?_
        have h1 : 1 ≤ w x := (hw x hxS).1
        have hlt2 : ¬ 2 ≤ w x := fun h2 => hx_not (Finset.mem_filter.2 ⟨hxS, h2⟩)
        omega
      have hS₂_sum : ∑ z ∈ S₂, w' z = S.card - 1 := by
        have heq2 : ∑ z ∈ S₂, w' z = ∑ _ ∈ S₂, (1 : ℕ) :=
          Finset.sum_congr rfl fun z hz => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
            dsimp [w']; rw [if_neg (hy_notin_S i)]
        rw [heq2, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_image_of_injective _ hy_inj, Finset.card_fin, hL_len]
      have h_sub_sum : (∑ x ∈ S, w x) = (∑ x ∈ S, (w x - 1)) + S.card := by
        calc ∑ x ∈ S, w x = ∑ x ∈ S, ((w x - 1) + 1) :=
              Finset.sum_congr rfl fun x hx => (Nat.sub_add_cancel (hw x hx).1).symm
          _ = ∑ x ∈ S, (w x - 1) + ∑ _ ∈ S, 1 := Finset.sum_add_distrib
          _ = ∑ x ∈ S, (w x - 1) + S.card := by simp
      have hcard_pos : 1 ≤ S.card := Finset.card_pos.2 hS_ne
      omega
    have hdf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (deriv f) (Set.Ioo a b) := by
      rw [isOpen_Ioo.contDiffOn_iff]
      intro x hx
      have hf_at : ContDiffAt ℝ (((k + 1 : ℕ) + 1 : ℕ) : WithTop ℕ∞) f x :=
        hf.contDiffAt (isOpen_Ioo.mem_nhds hx)
      exact hf_at.derivWithin le_rfl
    obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := exists_iteratedDeriv_eq_zero_aux k hab hdf hmem' hw' hsum'
    refine ⟨ξ, hξ_mem, ?_⟩
    rwa [iteratedDeriv_succ']

/-- Repeated Rolle's theorem with multiplicities on an open interval `(a, b)`. -/
theorem exists_iteratedDeriv_eq_zero_of_multiplicity_sum {a b : ℝ} {m : ℕ} {f : ℝ → ℝ}
    {S : Finset ℝ} {w : ℝ → ℕ}
    (hab : a < b)
    (hf : ContDiffOn ℝ (m : WithTop ℕ∞) f (Set.Ioo a b))
    (hmem : ∀ x ∈ S, x ∈ Set.Ioo a b)
    (hw : ∀ x ∈ S, 1 ≤ w x ∧ ∀ j < w x, iteratedDeriv j f x = 0)
    {M : ℕ} (hM1 : 1 ≤ M) (hMm : M ≤ m) (hsum : M ≤ ∑ x ∈ S, w x) :
    ∃ ξ ∈ Set.Ioo a b, iteratedDeriv (M - 1) f ξ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hM1)
  have hf_k : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (Set.Ioo a b) :=
    hf.of_le (Nat.cast_le.2 hMm)
  exact exists_iteratedDeriv_eq_zero_aux k hab hf_k hmem hw hsum

/-- Adjacent isolated fixed points of a 1D return map with hyperbolic multipliers have
opposite stability signs `(d_a - 1) * (d_b - 1) < 0`. -/
theorem adjacent_hyperbolic_roots_opposite_sign {a b d_a d_b : ℝ} {P : ℝ → ℝ}
    (hab : a < b)
    (hcont : ContinuousOn P (Set.Icc a b))
    (hPa : P a = a) (hPb : P b = b)
    (hno : ∀ s ∈ Set.Ioo a b, P s ≠ s)
    (hda : HasDerivAt P d_a a) (hdb : HasDerivAt P d_b b)
    (hne_a : d_a ≠ 1) (hne_b : d_b ≠ 1) :
    (d_a - 1) * (d_b - 1) < 0 := by
  let g : ℝ → ℝ := fun s => P s - s
  have hg_cont : ContinuousOn g (Set.Icc a b) := hcont.sub continuousOn_id
  have hg_a : g a = 0 := by simp [g, hPa]
  have hg_b : g b = 0 := by simp [g, hPb]
  have hg_no : ∀ s ∈ Set.Ioo a b, g s ≠ 0 := fun s hs h0 => hno s hs (sub_eq_zero.1 h0)
  let c : ℝ := (a + b) / 2
  have hc_mem : c ∈ Set.Ioo a b := ⟨by dsimp [c]; linarith [hab], by dsimp [c]; linarith [hab]⟩
  have hg_da : HasDerivAt g (d_a - 1) a := hda.sub (hasDerivAt_id a)
  have hg_db : HasDerivAt g (d_b - 1) b := hdb.sub (hasDerivAt_id b)
  have hsign : (∀ s ∈ Set.Ioo a b, 0 < g s) ∨ (∀ s ∈ Set.Ioo a b, g s < 0) := by
    rcases lt_or_gt_of_ne (hg_no c hc_mem) with hc_neg | hc_pos
    · right
      intro s hs
      by_contra hge
      push_neg at hge
      rcases lt_or_gt_of_ne (hg_no s hs) with hs_neg | hs_pos
      · linarith
      · rcases le_total s c with hsc | hcs
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hsc
            (hg_cont.mono (Set.Icc_subset_Icc hs.1.le hc_mem.2.le)) ⟨hc_neg.le, hs_pos.le⟩
          exact hg_no z ⟨hs.1.trans_le hz.1, hz.2.trans_lt hc_mem.2⟩ hz0
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hcs
            (hg_cont.mono (Set.Icc_subset_Icc hc_mem.1.le hs.2.le)) ⟨hc_neg.le, hs_pos.le⟩
          exact hg_no z ⟨hc_mem.1.trans_le hz.1, hz.2.trans_lt hs.2⟩ hz0
    · left
      intro s hs
      by_contra hle
      push_neg at hle
      rcases lt_or_gt_of_ne (hg_no s hs) with hs_neg | hs_pos
      · rcases le_total s c with hsc | hcs
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hsc
            (hg_cont.mono (Set.Icc_subset_Icc hs.1.le hc_mem.2.le)) ⟨hs_neg.le, hc_pos.le⟩
          exact hg_no z ⟨hs.1.trans_le hz.1, hz.2.trans_lt hc_mem.2⟩ hz0
        · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hcs
            (hg_cont.mono (Set.Icc_subset_Icc hc_mem.1.le hs.2.le)) ⟨hs_neg.le, hc_pos.le⟩
          exact hg_no z ⟨hc_mem.1.trans_le hz.1, hz.2.trans_lt hs.2⟩ hz0
      · linarith
  rcases hsign with hpos | hneg
  · have hda_ge : 0 ≤ d_a - 1 := by
      have htend : Tendsto (slope g a) (𝓝[>] a) (𝓝 (d_a - 1)) :=
        hg_da.tendsto_slope.mono_left (nhdsWithin_mono a fun _ hx => ne_of_gt hx)
      have hIoo : Set.Ioo a b ∈ 𝓝[>] a := Ioo_mem_nhdsGT hab
      refine ge_of_tendsto htend ?_
      filter_upwards [hIoo, self_mem_nhdsWithin] with s hs _
      rw [slope_def_field, hg_a, sub_zero]
      exact div_nonneg (hpos s hs).le (sub_pos.2 hs.1).le
    have hdb_le : d_b - 1 ≤ 0 := by
      have htend : Tendsto (slope g b) (𝓝[<] b) (𝓝 (d_b - 1)) :=
        hg_db.tendsto_slope.mono_left (nhdsWithin_mono b fun _ hx => ne_of_lt hx)
      have hIoo : Set.Ioo a b ∈ 𝓝[<] b := Ioo_mem_nhdsLT hab
      refine le_of_tendsto htend ?_
      filter_upwards [hIoo, self_mem_nhdsWithin] with s hs _
      rw [slope_def_field, hg_b, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (hpos s hs).le (sub_neg.2 hs.2).le
    have hda_pos : 0 < d_a - 1 := lt_of_le_of_ne hda_ge (sub_ne_zero.2 hne_a).symm
    have hdb_neg : d_b - 1 < 0 := lt_of_le_of_ne hdb_le (sub_ne_zero.2 hne_b)
    exact mul_neg_of_pos_of_neg hda_pos hdb_neg
  · have hda_le : d_a - 1 ≤ 0 := by
      have htend : Tendsto (slope g a) (𝓝[>] a) (𝓝 (d_a - 1)) :=
        hg_da.tendsto_slope.mono_left (nhdsWithin_mono a fun _ hx => ne_of_gt hx)
      have hIoo : Set.Ioo a b ∈ 𝓝[>] a := Ioo_mem_nhdsGT hab
      refine le_of_tendsto htend ?_
      filter_upwards [hIoo, self_mem_nhdsWithin] with s hs _
      rw [slope_def_field, hg_a, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (hneg s hs).le (sub_pos.2 hs.1).le
    have hdb_ge : 0 ≤ d_b - 1 := by
      have htend : Tendsto (slope g b) (𝓝[<] b) (𝓝 (d_b - 1)) :=
        hg_db.tendsto_slope.mono_left (nhdsWithin_mono b fun _ hx => ne_of_lt hx)
      have hIoo : Set.Ioo a b ∈ 𝓝[<] b := Ioo_mem_nhdsLT hab
      refine ge_of_tendsto htend ?_
      filter_upwards [hIoo, self_mem_nhdsWithin] with s hs _
      rw [slope_def_field, hg_b, sub_zero]
      exact div_nonneg_of_nonpos (hneg s hs).le (sub_neg.2 hs.2).le
    have hda_neg : d_a - 1 < 0 := lt_of_le_of_ne hda_le (sub_ne_zero.2 hne_a)
    have hdb_pos : 0 < d_b - 1 := lt_of_le_of_ne hdb_ge (sub_ne_zero.2 hne_b).symm
    exact mul_neg_of_neg_of_pos hda_neg hdb_pos

end TwoSaddlePairs





