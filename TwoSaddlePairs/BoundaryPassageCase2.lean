module

public import TwoSaddlePairs.BoundaryPassage

@[expose] public section

/-!
# Boundary Passage Case 2 (`prop:slope` Case 2, `prop:slope`, `no_three_boundary_cycles`)

This module proves:
1. Case 2 (`a / m → 1`) asymptotics via the shifted rescaling `z = a + (m - a) r`,
   explicit variation `ZTilde`, weighted derivative formula `case2_weighted_T_hasDerivAt`,
   bounds on `P₀`, `H₁`, `J`, `R₁`, and `prop_slope_case2`.
2. Global `prop_slope` combining Case 1 (`prop_slope_case1`) and Case 2 (`prop_slope_case2`).
3. `no_two_zeros_of_deriv_pos_at_zeros` and `no_three_boundary_cycles`.
-/

namespace TwoSaddlePairs

open Filter Topology Set MeasureTheory

section CaseTwo

/-! ## 1. Case 2 Sequence and Context -/

structure Case2Seq where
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
  ha_lim : Tendsto (fun n => (if (wellLienard c₀ s hs (p n) (hk n)).d = 0 then 0
    else (wr n).L ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k)) / m n) atTop (𝓝 1)

namespace Case2Seq

noncomputable def lp (cs : Case2Seq) (n : ℕ) : LienardParams :=
  wellLienard cs.c₀ cs.s cs.hs (cs.p n) (cs.hk n)

noncomputable def a (cs : Case2Seq) (n : ℕ) : ℝ :=
  if (cs.lp n).d = 0 then 0 else (cs.wr n).L ^ (1 / (cs.lp n).k)

noncomputable def eps (cs : Case2Seq) (n : ℕ) : ℝ :=
  cs.m n / cs.a n - 1

lemma a_nn (cs : Case2Seq) (n : ℕ) : 0 ≤ cs.a n := by
  dsimp [Case2Seq.a]; split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (cs.wr n).hL_nonneg _

lemma m_pos (cs : Case2Seq) (n : ℕ) : 0 < cs.m n :=
  (cs.a_nn n).trans_lt (cs.hm_gt n)

lemma p_comps_tendsto (cs : Case2Seq) :
    Tendsto (fun n => (cs.p n).k) atTop (𝓝 2) ∧
    Tendsto (fun n => (cs.p n).ρ) atTop (𝓝 1) ∧
    Tendsto (fun n => (cs.p n).b) atTop (𝓝 cs.b₀) ∧
    Tendsto (fun n => (cs.p n).c) atTop (𝓝 cs.c₀) ∧
    Tendsto (fun n => (cs.p n).d) atTop (𝓝 0) ∧
    Tendsto (fun n => (cs.p n).α) atTop (𝓝 0) ∧
    Tendsto (fun n => (cs.p n).β) atTop (𝓝 0) := by
  have hk := continuous_apply (0 : Fin 7) |>.continuousAt.tendsto.comp
    (NormalParams.toFinCLE.continuous.continuousAt.tendsto.comp cs.hp)
  have hρ := continuous_apply (1 : Fin 7) |>.continuousAt.tendsto.comp
    (NormalParams.toFinCLE.continuous.continuousAt.tendsto.comp cs.hp)
  have hb := continuous_apply (2 : Fin 7) |>.continuousAt.tendsto.comp
    (NormalParams.toFinCLE.continuous.continuousAt.tendsto.comp cs.hp)
  have hc := continuous_apply (3 : Fin 7) |>.continuousAt.tendsto.comp
    (NormalParams.toFinCLE.continuous.continuousAt.tendsto.comp cs.hp)
  have hd := continuous_apply (4 : Fin 7) |>.continuousAt.tendsto.comp
    (NormalParams.toFinCLE.continuous.continuousAt.tendsto.comp cs.hp)
  have hα := continuous_apply (5 : Fin 7) |>.continuousAt.tendsto.comp
    (NormalParams.toFinCLE.continuous.continuousAt.tendsto.comp cs.hp)
  have hβ := continuous_apply (6 : Fin 7) |>.continuousAt.tendsto.comp
    (NormalParams.toFinCLE.continuous.continuousAt.tendsto.comp cs.hp)
  exact ⟨hk, hρ, hb, hc, hd, hα, hβ⟩

lemma a_pos_and_d_ne_ev (cs : Case2Seq) :
    ∀ᶠ n in atTop, 0 < cs.a n ∧ (cs.lp n).d ≠ 0 ∧ (cs.wr n).L = cs.a n ^ (cs.lp n).k ∧
      0 < cs.eps n := by
  filter_upwards [cs.ha_lim (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n ha
  have hdiv : 1 / 2 < cs.a n / cs.m n := ha
  have ha_pos : 0 < cs.a n := by
    by_contra hle
    have h0 : cs.a n = 0 := le_antisymm (not_lt.1 hle) (cs.a_nn n)
    rw [h0, zero_div] at hdiv; linarith
  have hd_ne : (cs.lp n).d ≠ 0 := by
    intro hd0; have ha0 : cs.a n = 0 := if_pos hd0; linarith
  have hL_eq : (cs.wr n).L = cs.a n ^ (cs.lp n).k := by
    have ha_def : cs.a n = (cs.wr n).L ^ (1 / (cs.lp n).k) := if_neg hd_ne
    rw [ha_def, ← Real.rpow_mul (cs.wr n).hL_nonneg,
      one_div_mul_cancel (cs.lp n).hk_pos.ne', Real.rpow_one]
  have heps_pos : 0 < cs.eps n := by
    dsimp [Case2Seq.eps]; rw [sub_pos, lt_div_iff₀ ha_pos, one_mul]; exact cs.hm_gt n
  exact ⟨ha_pos, hd_ne, hL_eq, heps_pos⟩

lemma eps_tendsto_zero (cs : Case2Seq) : Tendsto cs.eps atTop (𝓝 0) := by
  have h : Tendsto (fun n => 1 / (cs.a n / cs.m n) - 1) atTop (𝓝 0) := by
    have h0 := ((tendsto_const_nhds (x := (1 : ℝ))).div cs.ha_lim one_ne_zero).sub_const (1 : ℝ)
    have h0' : Tendsto (fun n => 1 / (cs.a n / cs.m n) - 1) atTop (𝓝 (1 / 1 - 1)) :=
      h0.congr (fun _ => rfl)
    rwa [div_one, sub_self] at h0'
  refine h.congr' ?_
  filter_upwards [cs.a_pos_and_d_ne_ev] with n ⟨_, _, _, _⟩
  dsimp [Case2Seq.eps]; rw [one_div_div]

lemma sigma_le_one_ev (cs : Case2Seq) : ∀ᶠ n in atTop, (cs.lp n).σ ≤ 1 := by
  by_cases hdt : cs.s = -1 ∧ cs.c₀ = 0
  · filter_upwards [cs.p_comps_tendsto.2.2.2.1 (Ioo_mem_nhds (by linarith [hdt.2] : (-1 : ℝ) < cs.c₀)
      (by linarith [hdt.2] : cs.c₀ < 1))] with n hcn
    by_cases hneg : (cs.p n).c < 0
    · have hc : cs.s = -1 ∧ cs.c₀ = 0 ∧ (cs.p n).c < 0 := ⟨hdt.1, hdt.2, hneg⟩
      rw [show cs.lp n = wellLienard cs.c₀ cs.s cs.hs (cs.p n) (cs.hk n) from rfl,
        wellLienard_sigma_dist hc]
      linarith [hcn.1]
    · rw [show cs.lp n = wellLienard cs.c₀ cs.s cs.hs (cs.p n) (cs.hk n) from rfl,
        wellLienard_sigma_fin (fun h => hneg h.2.2)]
  · refine Eventually.of_forall fun n => ?_
    rw [show cs.lp n = wellLienard cs.c₀ cs.s cs.hs (cs.p n) (cs.hk n) from rfl,
      wellLienard_sigma_fin (fun h => hdt ⟨h.1, h.2.1⟩)]

lemma delta_le_one_ev (cs : Case2Seq) : ∀ᶠ n in atTop, (cs.lp n).δ ≤ 1 := by
  filter_upwards [cs.sigma_le_one_ev] with n hσ
  have hsq : (cs.lp n).δ ^ 2 ≤ 1 ^ 2 := by simpa [LienardParams.σ] using hσ
  nlinarith [(cs.lp n).hδ_pos]

lemma a_tendsto_zero (cs : Case2Seq) : Tendsto cs.a atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cs.hm0
    (Eventually.of_forall cs.a_nn) (Eventually.of_forall fun n => (cs.hm_gt n).le)

end Case2Seq

structure Case2Ctx where
  seq : Case2Seq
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

/-! ## 2. Explicit Second-Derivative Bound for `F` and `DF_rescaled2` -/

noncomputable def lpFDerivExpr (lp : LienardParams) (z : ℝ) : ℝ :=
  lp.σ * lp.R + (lp.k + 1) * lp.b_s * z ^ lp.k +
    (2 * lp.k + 1) * lp.c_s * (z ^ lp.k) ^ 2 +
    (lp.k - 1) * lp.A * lp.D / z ^ lp.k +
    (2 * lp.k - 1) * lp.D ^ 2 / (z ^ lp.k) ^ 2

noncomputable def lpFSecondExpr (lp : LienardParams) (z : ℝ) : ℝ :=
  lp.k * (lp.k + 1) * lp.b_s * z ^ (lp.k - 1) +
    2 * lp.k * (2 * lp.k + 1) * lp.c_s * z ^ (2 * lp.k - 1) -
    lp.k * (lp.k - 1) * lp.A * lp.D / z ^ (lp.k + 1) -
    2 * lp.k * (2 * lp.k - 1) * lp.D ^ 2 / z ^ (2 * lp.k + 1)

lemma hasDerivAt_F_pos_case2 (lp : LienardParams) {z : ℝ} (hz : 0 < z) :
    HasDerivAt lp.F (lpFDerivExpr lp z) z := by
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
    convert hd using 1; ring
  have heqF : lp.F = id * fun x : ℝ => lp.U (x ^ lp.k) := by ext x; simp [LienardParams.F]
  rw [heqF]
  refine ((hasDerivAt_id z).mul hU_der).congr_deriv ?_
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
    have heq : z * (lp.A * lp.D * (-(lp.k * z ^ (lp.k - 1)) / (z ^ lp.k) ^ 2)) =
        -(lp.A * lp.D * (z * (lp.k * z ^ (lp.k - 1))) / (z ^ lp.k) ^ 2) := by ring
    rw [heq, hz_mul]; field_simp [hq_pos.ne']
  have hmul4 : z * (lp.D ^ 2 * (-(2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1))) / ((z ^ lp.k) ^ 2) ^ 2)) =
      -(2 * lp.k * lp.D ^ 2 / (z ^ lp.k) ^ 2) := by
    have heq : z * (lp.D ^ 2 * (-(2 * z ^ lp.k * (lp.k * z ^ (lp.k - 1))) / ((z ^ lp.k) ^ 2) ^ 2)) =
        -(2 * lp.D ^ 2 * z ^ lp.k * (z * (lp.k * z ^ (lp.k - 1))) / ((z ^ lp.k) ^ 2) ^ 2) := by ring
    rw [heq, hz_mul]; field_simp [hq_pos.ne']
  dsimp [lpFDerivExpr, id]
  have hU_eq : lp.U (z ^ lp.k) = lp.σ * lp.R + lp.b_s * z ^ lp.k + lp.c_s * (z ^ lp.k) ^ 2 -
      lp.A * lp.D / z ^ lp.k - lp.D ^ 2 / (z ^ lp.k) ^ 2 := rfl
  simp only [one_mul, mul_sub, mul_add]
  rw [hmul1, hmul2, hmul3, hmul4, hU_eq]; ring

lemma hasDerivAt_FDerivExpr_pos (lp : LienardParams) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (lpFDerivExpr lp) (lpFSecondExpr lp z) z := by
  have hz_ne : z ≠ 0 := hz.ne'
  have h1 : HasDerivAt (fun x : ℝ => x ^ lp.k) (lp.k * z ^ (lp.k - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz_ne)
  have h2 : HasDerivAt (fun x : ℝ => (x ^ lp.k) ^ 2)
      (2 * lp.k * z ^ (2 * lp.k - 1)) z := by
    have hpow : (fun x : ℝ => (x ^ lp.k) ^ 2) =ᶠ[𝓝 z] fun x : ℝ => x ^ (2 * lp.k) := by
      filter_upwards [Ioi_mem_nhds hz] with x hx
      rw [← Real.rpow_natCast (x ^ lp.k) 2, ← Real.rpow_mul hx.le]
      norm_num; rw [mul_comm]
    have hd := Real.hasDerivAt_rpow_const (p := 2 * lp.k) (Or.inl hz_ne)
    exact hd.congr_of_eventuallyEq hpow
  have h3 : HasDerivAt (fun x : ℝ => (x ^ lp.k)⁻¹) (-lp.k / z ^ (lp.k + 1)) z := by
    have hpow : (fun x : ℝ => (x ^ lp.k)⁻¹) =ᶠ[𝓝 z] fun x : ℝ => x ^ (-lp.k) := by
      filter_upwards [Ioi_mem_nhds hz] with x hx
      exact (Real.rpow_neg hx.le lp.k).symm
    have hd := Real.hasDerivAt_rpow_const (p := -lp.k) (Or.inl hz_ne)
    refine (hd.congr_of_eventuallyEq hpow).congr_deriv ?_
    rw [show -lp.k - 1 = -(lp.k + 1) by ring, Real.rpow_neg hz.le]; ring
  have h4 : HasDerivAt (fun x : ℝ => ((x ^ lp.k) ^ 2)⁻¹) (-(2 * lp.k) / z ^ (2 * lp.k + 1)) z := by
    have hpow : (fun x : ℝ => ((x ^ lp.k) ^ 2)⁻¹) =ᶠ[𝓝 z] fun x : ℝ => x ^ (-(2 * lp.k)) := by
      filter_upwards [Ioi_mem_nhds hz] with x hx
      rw [← Real.rpow_natCast (x ^ lp.k) 2, ← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le]
      norm_num; rw [mul_comm]
    have hd := Real.hasDerivAt_rpow_const (p := -(2 * lp.k)) (Or.inl hz_ne)
    refine (hd.congr_of_eventuallyEq hpow).congr_deriv ?_
    rw [show -(2 * lp.k) - 1 = -(2 * lp.k + 1) by ring, Real.rpow_neg hz.le]; ring
  have hsum := (((((hasDerivAt_const z (lp.σ * lp.R)).add (h1.const_mul ((lp.k + 1) * lp.b_s))).add
    (h2.const_mul ((2 * lp.k + 1) * lp.c_s))).add
    (h3.const_mul ((lp.k - 1) * lp.A * lp.D))).add
    (h4.const_mul ((2 * lp.k - 1) * lp.D ^ 2)))
  have heq : lpFDerivExpr lp = fun x =>
      lp.σ * lp.R + (lp.k + 1) * lp.b_s * x ^ lp.k + (2 * lp.k + 1) * lp.c_s * (x ^ lp.k) ^ 2 +
        (lp.k - 1) * lp.A * lp.D * (x ^ lp.k)⁻¹ + (2 * lp.k - 1) * lp.D ^ 2 * ((x ^ lp.k) ^ 2)⁻¹ := by
    ext x; simp [lpFDerivExpr, div_eq_mul_inv]
  rw [heq]
  refine hsum.congr_deriv ?_
  dsimp [lpFSecondExpr]; ring

private lemma case2_F_second_point_bound {lp : LienardParams} {L a b₀ c₀ z : ℝ}
    (ha_pos : 0 < a) (hL_pos : 0 < L) (hL_eq : L = a ^ lp.k)
    (hk_lp : lp.k ∈ Set.Icc (7 / 4 : ℝ) (9 / 4))
    (hbs_bd : |lp.b_s| ≤ |b₀| + 1) (hc_bd : |lp.c_s * lp.σ| ≤ |c₀| + 1)
    (hL_hi : L ≤ 2 * lp.σ * (1 / 4 : ℝ)) (hd_le : L ≤ lp.σ / 2)
    (hD2_bd : lp.D ^ 2 / (lp.σ * L ^ 2) ≤ 4) (hAD_bd : |lp.A * lp.D| / (lp.σ * L) ≤ 1)
    (hz : z ∈ Set.Icc a (2 * a)) :
    |lpFSecondExpr lp z| ≤ (128 * (|b₀| + 1) + 8192 * (|c₀| + 1) + 1280) * lp.σ / a := by
  have hσ_pos := lp.hσ_pos
  have hz_pos : 0 < z := ha_pos.trans_le hz.1
  have hzk_le : z ^ lp.k ≤ 8 * L := by
    have h1 := Real.rpow_le_rpow hz_pos.le hz.2 (by linarith [hk_lp.1] : 0 ≤ lp.k)
    rw [Real.mul_rpow two_pos.le ha_pos.le, ← hL_eq] at h1
    have h2 : (2 : ℝ) ^ lp.k ≤ 8 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (hk_lp.2.trans (by norm_num : (9 / 4 : ℝ) ≤ 3))).trans (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hL_pos.le)
  have hzk_ge : L ≤ z ^ lp.k := by
    rw [hL_eq]; exact Real.rpow_le_rpow ha_pos.le hz.1 (by linarith [hk_lp.1])
  have hzk_pos : 0 < z ^ lp.k := lt_of_lt_of_le hL_pos hzk_ge
  have ht1 : |lp.k * (lp.k + 1) * lp.b_s * z ^ (lp.k - 1)| ≤ 128 * (|b₀| + 1) * lp.σ / a := by
    have hk_bd : |lp.k * (lp.k + 1)| ≤ 8 := by
      rw [abs_of_pos (by nlinarith [hk_lp.1])]; nlinarith [hk_lp.1, hk_lp.2]
    have hpow : z ^ (lp.k - 1) ≤ 8 * L / a := by
      rw [Real.rpow_sub hz_pos, Real.rpow_one]
      exact div_le_div₀ (by positivity) hzk_le ha_pos hz.1
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hz_pos _),
      show lp.k * (lp.k + 1) * lp.b_s = (lp.k * (lp.k + 1)) * lp.b_s by ring, abs_mul]
    calc |lp.k * (lp.k + 1)| * |lp.b_s| * z ^ (lp.k - 1)
        ≤ 8 * (|b₀| + 1) * (8 * L / a) := by gcongr
      _ ≤ 8 * (|b₀| + 1) * (8 * (lp.σ / 2) / a) := by gcongr
      _ = 32 * (|b₀| + 1) * lp.σ / a := by ring
      _ ≤ 128 * (|b₀| + 1) * lp.σ / a := by
          rw [div_le_div_iff_of_pos_right ha_pos]; nlinarith [hσ_pos, abs_nonneg b₀]
  have ht2 : |2 * lp.k * (2 * lp.k + 1) * lp.c_s * z ^ (2 * lp.k - 1)| ≤
      8192 * (|c₀| + 1) * lp.σ / a := by
    have hk_bd : |2 * lp.k * (2 * lp.k + 1)| ≤ 32 := by
      rw [abs_of_pos (by nlinarith [hk_lp.1])]; nlinarith [hk_lp.1, hk_lp.2]
    have hpow_eq : z ^ (2 * lp.k - 1) = (z ^ lp.k) ^ 2 / z := by
      rw [Real.rpow_sub hz_pos, Real.rpow_one, ← Real.rpow_natCast (z ^ lp.k) 2,
        ← Real.rpow_mul hz_pos.le]; norm_num; rw [mul_comm]
    have hpow2 : (z ^ lp.k) ^ 2 / lp.σ ≤ 256 * lp.σ := by
      have h1 : z ^ lp.k ≤ 16 * lp.σ := by linarith [hzk_le, hL_hi]
      have hsq : (z ^ lp.k) ^ 2 ≤ (16 * lp.σ) ^ 2 := pow_le_pow_left₀ hzk_pos.le h1 2
      rw [div_le_iff₀ hσ_pos]; nlinarith [hσ_pos]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hz_pos _), hpow_eq,
      show 2 * lp.k * (2 * lp.k + 1) * lp.c_s = (2 * lp.k * (2 * lp.k + 1)) * lp.c_s by ring, abs_mul]
    have hcs_rew : |lp.c_s| * ((z ^ lp.k) ^ 2 / z) =
        |lp.c_s * lp.σ| * ((z ^ lp.k) ^ 2 / lp.σ) / z := by
      rw [abs_mul, abs_of_pos hσ_pos]; field_simp [hσ_pos.ne', hz_pos.ne']
    calc |2 * lp.k * (2 * lp.k + 1)| * |lp.c_s| * ((z ^ lp.k) ^ 2 / z)
        = |2 * lp.k * (2 * lp.k + 1)| * (|lp.c_s * lp.σ| * ((z ^ lp.k) ^ 2 / lp.σ) / z) := by
          rw [mul_assoc, hcs_rew]
      _ ≤ 32 * ((|c₀| + 1) * (256 * lp.σ) / a) := by
          gcongr; exact hz.1
      _ = 8192 * (|c₀| + 1) * lp.σ / a := by ring
  have ht3 : |lp.k * (lp.k - 1) * lp.A * lp.D / z ^ (lp.k + 1)| ≤ 640 * lp.σ / a := by
    have hk_bd : |lp.k * (lp.k - 1)| ≤ 4 := by
      rw [abs_of_pos (by nlinarith [hk_lp.1])]; nlinarith [hk_lp.1, hk_lp.2]
    have hpow_eq : z ^ (lp.k + 1) = z ^ lp.k * z := by
      rw [Real.rpow_add hz_pos, Real.rpow_one]
    have hAD_q : |lp.A * lp.D| / z ^ lp.k ≤ lp.σ := by
      calc |lp.A * lp.D| / z ^ lp.k ≤ |lp.A * lp.D| / L :=
            div_le_div_of_nonneg_left (abs_nonneg _) hL_pos hzk_ge
        _ = (|lp.A * lp.D| / (lp.σ * L)) * lp.σ := by field_simp [hσ_pos.ne', hL_pos.ne']
        _ ≤ 1 * lp.σ := by gcongr
        _ = lp.σ := one_mul _
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hz_pos _), hpow_eq]
    calc |lp.k * (lp.k - 1) * lp.A * lp.D| / (z ^ lp.k * z)
        = |lp.k * (lp.k - 1)| * (|lp.A * lp.D| / z ^ lp.k) / z := by
          rw [show lp.k * (lp.k - 1) * lp.A * lp.D = (lp.k * (lp.k - 1)) * (lp.A * lp.D) by ring,
            abs_mul]; ring
      _ ≤ 4 * lp.σ / a := by
          gcongr; exact hz.1
      _ ≤ 640 * lp.σ / a := by rw [div_le_div_iff_of_pos_right ha_pos]; linarith [hσ_pos]
  have ht4 : |2 * lp.k * (2 * lp.k - 1) * lp.D ^ 2 / z ^ (2 * lp.k + 1)| ≤ 640 * lp.σ / a := by
    have hk_bd : |2 * lp.k * (2 * lp.k - 1)| ≤ 16 := by
      rw [abs_of_pos (by nlinarith [hk_lp.1])]; nlinarith [hk_lp.1, hk_lp.2]
    have hpow_eq : z ^ (2 * lp.k + 1) = (z ^ lp.k) ^ 2 * z := by
      rw [Real.rpow_add hz_pos, Real.rpow_one, ← Real.rpow_natCast (z ^ lp.k) 2,
        ← Real.rpow_mul hz_pos.le, Nat.cast_ofNat, mul_comm lp.k 2]
    have hD2_q : lp.D ^ 2 / (z ^ lp.k) ^ 2 ≤ 4 * lp.σ := by
      calc lp.D ^ 2 / (z ^ lp.k) ^ 2 ≤ lp.D ^ 2 / L ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hL_pos 2) (pow_le_pow_left₀ hL_pos.le hzk_ge 2)
        _ = (lp.D ^ 2 / (lp.σ * L ^ 2)) * lp.σ := by field_simp [hσ_pos.ne', hL_pos.ne']
        _ ≤ 4 * lp.σ := by gcongr
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hz_pos _), hpow_eq,
      show 2 * lp.k * (2 * lp.k - 1) * lp.D ^ 2 = (2 * lp.k * (2 * lp.k - 1)) * lp.D ^ 2 by ring,
      abs_mul, abs_of_nonneg (sq_nonneg lp.D)]
    calc |2 * lp.k * (2 * lp.k - 1)| * lp.D ^ 2 / ((z ^ lp.k) ^ 2 * z)
        = |2 * lp.k * (2 * lp.k - 1)| * (lp.D ^ 2 / (z ^ lp.k) ^ 2) / z := by ring
      _ ≤ 16 * (4 * lp.σ) / a := by
          gcongr; exact hz.1
      _ ≤ 640 * lp.σ / a := by rw [div_le_div_iff_of_pos_right ha_pos]; linarith [hσ_pos]
  dsimp [lpFSecondExpr]
  have tri1 := abs_sub (lp.k * (lp.k + 1) * lp.b_s * z ^ (lp.k - 1) +
    2 * lp.k * (2 * lp.k + 1) * lp.c_s * z ^ (2 * lp.k - 1) -
    lp.k * (lp.k - 1) * lp.A * lp.D / z ^ (lp.k + 1))
    (2 * lp.k * (2 * lp.k - 1) * lp.D ^ 2 / z ^ (2 * lp.k + 1))
  have tri2 := abs_sub (lp.k * (lp.k + 1) * lp.b_s * z ^ (lp.k - 1) +
    2 * lp.k * (2 * lp.k + 1) * lp.c_s * z ^ (2 * lp.k - 1))
    (lp.k * (lp.k - 1) * lp.A * lp.D / z ^ (lp.k + 1))
  have tri3 := abs_add_le (lp.k * (lp.k + 1) * lp.b_s * z ^ (lp.k - 1))
    (2 * lp.k * (2 * lp.k + 1) * lp.c_s * z ^ (2 * lp.k - 1))
  have hcomb : 128 * (|b₀| + 1) * lp.σ / a + 8192 * (|c₀| + 1) * lp.σ / a +
      640 * lp.σ / a + 640 * lp.σ / a =
      (128 * (|b₀| + 1) + 8192 * (|c₀| + 1) + 1280) * lp.σ / a := by ring
  linarith

lemma case2_F_second_bound_ev (cs : Case2Seq) :
    ∃ C_F2 > (0 : ℝ), ∀ᶠ n in atTop,
      (cs.lp n).k ∈ Set.Icc (7 / 4 : ℝ) (9 / 4) ∧
      |(cs.lp n).b_s| ≤ |cs.b₀| + 1 ∧
      (cs.wr n).L ≤ 2 * (cs.lp n).σ * |(cs.p n).d| ∧
      (cs.lp n).D ^ 2 / ((cs.lp n).σ * (cs.wr n).L ^ 2) ≤ 4 ∧
      |(cs.lp n).A * (cs.lp n).D| / ((cs.lp n).σ * (cs.wr n).L) ≤ 1 ∧
      ∀ z ∈ Set.Icc (cs.a n) (2 * cs.a n),
        |lpFSecondExpr (cs.lp n) z| ≤ C_F2 * (cs.lp n).σ / cs.a n := by
  let C_F2 : ℝ := 128 * (|cs.b₀| + 1) + 8192 * (|cs.c₀| + 1) + 1280
  have hCF2_pos : 0 < C_F2 := by dsimp [C_F2]; positivity
  refine ⟨C_F2, hCF2_pos, ?_⟩
  have hcomp := cs.p_comps_tendsto
  filter_upwards [cs.a_pos_and_d_ne_ev, cs.delta_le_one_ev, cs.sigma_le_one_ev,
    hcomp.1 (Icc_mem_nhds (by norm_num : (7 / 4 : ℝ) < 2) (by norm_num : (2 : ℝ) < 9 / 4)),
    hcomp.2.2.1 (Ioo_mem_nhds (sub_one_lt cs.b₀) (lt_add_one cs.b₀)),
    hcomp.2.2.2.1 (Ioo_mem_nhds (sub_one_lt cs.c₀) (lt_add_one cs.c₀)),
    hcomp.2.2.2.2.1 (Ioo_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 4)),
    hcomp.2.2.2.2.2.1 (Ioo_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 4))] with
    n ⟨ha_pos, hd_ne, hL_eq, _⟩ _ _ hk_icc hb_ioo hc_ioo hd_ioo hα_ioo
  have hk_lp : (cs.lp n).k ∈ Set.Icc (7 / 4 : ℝ) (9 / 4) := hk_icc
  have hbs_bd : |(cs.lp n).b_s| ≤ |cs.b₀| + 1 := by
    have hs1 : |(cs.lp n).s| = 1 := by rcases cs.hs with h | h <;> simp [Case2Seq.lp, wellLienard, h]
    change |(cs.lp n).s * (cs.p n).b| ≤ |cs.b₀| + 1
    rw [abs_mul, hs1, one_mul, abs_le]
    constructor <;> linarith [hb_ioo.1, hb_ioo.2, neg_le_abs cs.b₀, le_abs_self cs.b₀]
  have hc_bd : |(cs.lp n).c_s * (cs.lp n).σ| ≤ |cs.c₀| + 1 := by
    have hcs_eq : (cs.lp n).c_s * (cs.lp n).σ = (cs.p n).c := by
      change ((cs.p n).c / (cs.lp n).σ) * (cs.lp n).σ = (cs.p n).c
      field_simp [(cs.lp n).hσ_pos.ne']
    rw [hcs_eq, abs_le]
    constructor <;> linarith [hc_ioo.1, hc_ioo.2, neg_le_abs cs.c₀, le_abs_self cs.c₀]
  have hL_pos : 0 < (cs.wr n).L := by rw [hL_eq]; exact Real.rpow_pos_of_pos ha_pos _
  have hL_hi : (cs.wr n).L ≤ 2 * (cs.lp n).σ * |(cs.p n).d| := ((cs.wr n).hL_hi hd_ne).le
  have hL_lo : (cs.lp n).σ * |(cs.p n).d| / 2 < (cs.wr n).L := (cs.wr n).hL_lo hd_ne
  have hD_abs : |(cs.lp n).D| = (cs.lp n).δ ^ 3 * |(cs.p n).d| := by
    have hs1 : |(cs.lp n).s| = 1 := by rcases cs.hs with h | h <;> simp [Case2Seq.lp, wellLienard, h]
    change |(cs.lp n).s * (cs.lp n).δ ^ 3 * (cs.p n).d| = (cs.lp n).δ ^ 3 * |(cs.p n).d|
    rw [abs_mul, abs_mul, hs1, one_mul, abs_of_pos (pow_pos (cs.lp n).hδ_pos 3)]
  have hσ_pos := (cs.lp n).hσ_pos
  have hD2_bd : (cs.lp n).D ^ 2 / ((cs.lp n).σ * (cs.wr n).L ^ 2) ≤ 4 := by
    have hD2_eq : (cs.lp n).D ^ 2 = (cs.lp n).σ ^ 3 * (cs.p n).d ^ 2 := by
      calc (cs.lp n).D ^ 2 = |(cs.lp n).D| ^ 2 := (sq_abs _).symm
        _ = ((cs.lp n).δ ^ 3 * |(cs.p n).d|) ^ 2 := by rw [hD_abs]
        _ = ((cs.lp n).δ ^ 2) ^ 3 * |(cs.p n).d| ^ 2 := by ring
        _ = (cs.lp n).σ ^ 3 * (cs.p n).d ^ 2 := by rw [sq_abs]; rfl
    rw [hD2_eq, div_le_iff₀ (mul_pos hσ_pos (sq_pos_of_ne_zero hL_pos.ne'))]
    have h1 : (cs.lp n).σ * |(cs.p n).d| ≤ 2 * (cs.wr n).L := by linarith [hL_lo]
    have h2 : (cs.lp n).σ ^ 2 * (cs.p n).d ^ 2 ≤ 4 * (cs.wr n).L ^ 2 := by
      have hp := pow_le_pow_left₀ (mul_nonneg hσ_pos.le (abs_nonneg _)) h1 2
      calc (cs.lp n).σ ^ 2 * (cs.p n).d ^ 2 = ((cs.lp n).σ * |(cs.p n).d|) ^ 2 := by
            rw [← sq_abs (cs.p n).d]; ring
        _ ≤ (2 * (cs.wr n).L) ^ 2 := hp
        _ = 4 * (cs.wr n).L ^ 2 := by ring
    calc (cs.lp n).σ ^ 3 * (cs.p n).d ^ 2 = (cs.lp n).σ * ((cs.lp n).σ ^ 2 * (cs.p n).d ^ 2) := by ring
      _ ≤ (cs.lp n).σ * (4 * (cs.wr n).L ^ 2) := mul_le_mul_of_nonneg_left h2 hσ_pos.le
      _ = 4 * ((cs.lp n).σ * (cs.wr n).L ^ 2) := by ring
  have hAD_bd : |(cs.lp n).A * (cs.lp n).D| / ((cs.lp n).σ * (cs.wr n).L) ≤ 1 := by
    have hA_eq : |(cs.lp n).A| = (cs.lp n).δ * |(cs.p n).α| := by
      change |(cs.lp n).δ * (cs.p n).α| = _; rw [abs_mul, abs_of_pos (cs.lp n).hδ_pos]
    rw [abs_mul, hA_eq, hD_abs]
    have hσ_eq : (cs.lp n).δ ^ 4 = (cs.lp n).σ ^ 2 := by dsimp [LienardParams.σ]; ring
    have hnum : (cs.lp n).δ * |(cs.p n).α| * ((cs.lp n).δ ^ 3 * |(cs.p n).d|) =
        |(cs.p n).α| * (cs.lp n).σ * ((cs.lp n).σ * |(cs.p n).d|) := by
      calc (cs.lp n).δ * |(cs.p n).α| * ((cs.lp n).δ ^ 3 * |(cs.p n).d|)
          = |(cs.p n).α| * (cs.lp n).δ ^ 4 * |(cs.p n).d| := by ring
        _ = |(cs.p n).α| * (cs.lp n).σ * ((cs.lp n).σ * |(cs.p n).d|) := by rw [hσ_eq]; ring
    rw [hnum, div_le_one (mul_pos hσ_pos hL_pos)]
    have hα_le : |(cs.p n).α| ≤ 1 / 4 :=
      (abs_lt.2 ⟨by linarith [hα_ioo.1], by linarith [hα_ioo.2]⟩).le
    calc |(cs.p n).α| * (cs.lp n).σ * ((cs.lp n).σ * |(cs.p n).d|)
        ≤ (1 / 4 : ℝ) * (cs.lp n).σ * (2 * (cs.wr n).L) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hα_le hσ_pos.le) (by linarith [hL_lo])
            (mul_nonneg hσ_pos.le (abs_nonneg _)) (by positivity)
      _ = (1 / 2 : ℝ) * ((cs.lp n).σ * (cs.wr n).L) := by ring
      _ ≤ (cs.lp n).σ * (cs.wr n).L := by linarith [mul_pos hσ_pos hL_pos]
  have hd_le : |(cs.p n).d| ≤ 1 / 4 :=
    (abs_lt.2 ⟨by linarith [hd_ioo.1], by linarith [hd_ioo.2]⟩).le
  have hL_hi' : (cs.wr n).L ≤ 2 * (cs.lp n).σ * (1 / 4 : ℝ) := hL_hi.trans (by gcongr)
  have hL_s2 : (cs.wr n).L ≤ (cs.lp n).σ / 2 := by linarith [hL_hi']
  exact ⟨hk_lp, hbs_bd, hL_hi, hD2_bd, hAD_bd, fun z hz =>
    case2_F_second_point_bound ha_pos hL_pos hL_eq hk_lp hbs_bd hc_bd hL_hi' hL_s2 hD2_bd hAD_bd hz⟩

lemma DF_rescaled2_bound {lp : LienardParams} {wr : WellRootData lp} {a m r C_F2 : ℝ}
    (ha_pos : 0 < a) (hd_ne : lp.d ≠ 0) (hL_eq : wr.L = a ^ lp.k)
    (ham : a < m) (hr1 : 1 ≤ r) (hz_le : a + (m - a) * r ≤ 2 * a)
    (hF2 : ∀ z ∈ Set.Icc a (2 * a), |lpFSecondExpr lp z| ≤ C_F2 * lp.σ / a) :
    let z := a + (m - a) * r
    |r * deriv lp.F z - lp.F z / (m - a)| ≤ C_F2 * lp.σ * (m / a - 1) * r ^ 2 := by
  intro z
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hza_ge : a ≤ z := by dsimp [z]; nlinarith
  have hFa : lp.F a = 0 := by
    dsimp [LienardParams.F]; rw [← hL_eq, wr.hUL hd_ne, mul_zero]
  have hF_diff : ∀ t ∈ Set.Icc a z, HasDerivAt lp.F (lpFDerivExpr lp t) t := fun t ht =>
    hasDerivAt_F_pos_case2 lp (ha_pos.trans_le ht.1)
  have hF_int : IntervalIntegrable (lpFDerivExpr lp) volume a z := by
    have hcont : ContinuousOn (lpFDerivExpr lp) (Set.Icc a z) := fun t ht =>
      ((hasDerivAt_FDerivExpr_pos lp (ha_pos.trans_le ht.1)).continuousAt).continuousWithinAt
    rw [← Set.uIcc_of_le hza_ge] at hcont
    exact hcont.intervalIntegrable
  have hFTC : lp.F z = ∫ t in a..z, lpFDerivExpr lp t := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hF_diff t (by rwa [Set.uIcc_of_le hza_ge] at ht)) hF_int
    linarith [hFa, h1]
  have hconst_int : ∫ t in a..z, lpFDerivExpr lp z = (z - a) * lpFDerivExpr lp z := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hsub_eq : (z - a) * lpFDerivExpr lp z - lp.F z =
      ∫ t in a..z, (lpFDerivExpr lp z - lpFDerivExpr lp t) := by
    rw [hFTC, ← hconst_int, ← intervalIntegral.integral_sub intervalIntegrable_const hF_int]
  have hderiv_diff : ∀ t ∈ Set.uIoc a z, ‖lpFDerivExpr lp z - lpFDerivExpr lp t‖ ≤
      (C_F2 * lp.σ / a) * (z - a) := fun t ht => by
    rw [Set.uIoc_of_le hza_ge] at ht
    have htz : t ≤ z := ht.2
    have hdiff : ∀ u ∈ Set.uIcc t z, HasDerivAt (lpFDerivExpr lp) (lpFSecondExpr lp u) u := fun u hu => by
      rw [Set.uIcc_of_le htz] at hu
      exact hasDerivAt_FDerivExpr_pos lp (ha_pos.trans_le (ht.1.le.trans hu.1))
    have hint2 : IntervalIntegrable (lpFSecondExpr lp) volume t z := by
      have hpos_icc : ∀ u ∈ Set.Icc t z, u ≠ 0 := fun u hu => (ha_pos.trans_le (ht.1.le.trans hu.1)).ne'
      have hc1 : ContinuousOn (fun u => lp.k * (lp.k + 1) * lp.b_s * u ^ (lp.k - 1)) (Set.Icc t z) :=
        continuousOn_const.mul (continuousOn_id.rpow_const fun u hu => Or.inl (hpos_icc u hu))
      have hc2 : ContinuousOn (fun u => 2 * lp.k * (2 * lp.k + 1) * lp.c_s * u ^ (2 * lp.k - 1)) (Set.Icc t z) :=
        continuousOn_const.mul (continuousOn_id.rpow_const fun u hu => Or.inl (hpos_icc u hu))
      have hc3 : ContinuousOn (fun u => lp.k * (lp.k - 1) * lp.A * lp.D / u ^ (lp.k + 1)) (Set.Icc t z) :=
        continuousOn_const.div (continuousOn_id.rpow_const fun u hu => Or.inl (hpos_icc u hu))
          fun u hu => (Real.rpow_pos_of_pos (ha_pos.trans_le (ht.1.le.trans hu.1)) _).ne'
      have hc4 : ContinuousOn (fun u => 2 * lp.k * (2 * lp.k - 1) * lp.D ^ 2 / u ^ (2 * lp.k + 1)) (Set.Icc t z) :=
        continuousOn_const.div (continuousOn_id.rpow_const fun u hu => Or.inl (hpos_icc u hu))
          fun u hu => (Real.rpow_pos_of_pos (ha_pos.trans_le (ht.1.le.trans hu.1)) _).ne'
      have hc : ContinuousOn (lpFSecondExpr lp) (Set.Icc t z) := ((hc1.add hc2).sub hc3).sub hc4
      rw [← Set.uIcc_of_le htz] at hc
      exact hc.intervalIntegrable
    have hftc2 : lpFDerivExpr lp z - lpFDerivExpr lp t = ∫ u in t..z, lpFSecondExpr lp u :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint2).symm
    have hbd2 : ∀ u ∈ Set.uIoc t z, ‖lpFSecondExpr lp u‖ ≤ C_F2 * lp.σ / a := fun u hu => by
      rw [Set.uIoc_of_le htz] at hu
      rw [Real.norm_eq_abs]
      exact hF2 u ⟨ht.1.le.trans hu.1.le, hu.2.trans hz_le⟩
    have hn2 := intervalIntegral.norm_integral_le_of_norm_le_const hbd2
    rw [← hftc2, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 htz)] at hn2
    have hCF2_nn : 0 ≤ C_F2 * lp.σ / a :=
      (abs_nonneg (lpFSecondExpr lp a)).trans (hF2 a ⟨le_rfl, by linarith⟩)
    exact hn2.trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hCF2_nn)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hderiv_diff
  rw [← hsub_eq] at hnorm
  simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hza_ge)] at hnorm
  have hder_eq : deriv lp.F z = lpFDerivExpr lp z :=
    (hasDerivAt_F_pos_case2 lp (ha_pos.trans_le hza_ge)).deriv
  have hza_eq : z - a = (m - a) * r := by dsimp [z]; ring
  have hrew : r * deriv lp.F z - lp.F z / (m - a) =
      ((z - a) * lpFDerivExpr lp z - lp.F z) / (m - a) := by
    rw [hder_eq, hza_eq]; field_simp [hma_pos.ne']
  rw [hrew, abs_div, abs_of_pos hma_pos, div_le_iff₀ hma_pos]
  calc |(z - a) * lpFDerivExpr lp z - lp.F z|
      ≤ (C_F2 * lp.σ / a) * (z - a) * (z - a) := hnorm
    _ = C_F2 * lp.σ * (m / a - 1) * r ^ 2 * (m - a) := by
        rw [hza_eq]; field_simp [ha_pos.ne']

/-! ## 3. Shifted Rescaling `vTilde`, `ZTilde`, Speed Bounds, and FTC Bound -/

noncomputable def vTilde (lp : LienardParams) (σ_s a r m : ℝ) : ℝ :=
  vBranch lp σ_s (a + (m - a) * r) m / (m - a)

noncomputable def ZTilde (lp : LienardParams) (σ_s a r m : ℝ) : ℝ :=
  (r * (lp.F (a + (m - a) * r) +
      σ_s * lp.G (a + (m - a) * r) * vBranch lp σ_s (a + (m - a) * r) m) +
    deriv (fun x => thetaBranch lp σ_s (a + (m - a) * r) x) m) / (m - a) -
    vTilde lp σ_s a r m ^ 2

lemma vTilde_pos {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hz_le : a + (m - a) * r ≤ z₀) :
    0 < vTilde lp σ_s a r m := by
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hmz : m < a + (m - a) * r := by nlinarith [hma_pos, hr1]
  exact div_pos (vBranch_pos ib hσs ham hmz hz_le) hma_pos

lemma vBranch_case2_bounds {lp : LienardParams} {σ_s a z₀ L m z : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ha_pos : 0 < a) (hL_eq : L = a ^ lp.k) (hL_le : L ≤ lp.σ / 2)
    (ham : a < m) (hmz : m < z) (hz2a : z ≤ 2 * a) (hzz₀ : z ≤ z₀) :
    Real.sqrt (ib.c_F / 512) * lp.δ * Real.sqrt ((z - m) * (z - a)) ≤ vBranch lp σ_s z m ∧
    vBranch lp σ_s z m ≤ 3 * Real.sqrt (3 * ib.C_F) * lp.δ * Real.sqrt ((z - m) * (z - a)) := by
  have hvas := vBranch_asymptotic ib hσs ham hmz hzz₀
  have hz_pos : 0 < z := ha_pos.trans (ham.trans hmz)
  have hω_lo : lp.δ ≤ omega lp z := by
    have h1 : lp.σ ≤ lp.σ + z ^ lp.k := le_add_of_nonneg_right (Real.rpow_nonneg hz_pos.le _)
    have h2 : Real.sqrt lp.σ ≤ omega lp z := Real.sqrt_le_sqrt h1
    rwa [LienardParams.σ, Real.sqrt_sq lp.hδ_pos.le] at h2
  have hω_hi : omega lp z ≤ 3 * lp.δ := by
    have hzk_le : z ^ lp.k ≤ 8 * L := by
      have h1 := Real.rpow_le_rpow hz_pos.le hz2a lp.hk_pos.le
      rw [Real.mul_rpow two_pos.le ha_pos.le, ← hL_eq] at h1
      have h2 : (2 : ℝ) ^ lp.k ≤ 8 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two
          (ib.hk_hi.trans (by norm_num : (9 / 4 : ℝ) ≤ 3))).trans (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (hL_eq ▸ Real.rpow_nonneg ha_pos.le lp.k))
    have hsq : lp.σ + z ^ lp.k ≤ 9 * lp.σ := by linarith [lp.hσ_pos, hzk_le, hL_le]
    calc omega lp z = Real.sqrt (lp.σ + z ^ lp.k) := rfl
      _ ≤ Real.sqrt (9 * lp.σ) := Real.sqrt_le_sqrt hsq
      _ = 3 * lp.δ := by
          rw [show 9 * lp.σ = (3 * lp.δ) ^ 2 by dsimp [LienardParams.σ]; ring,
            Real.sqrt_sq (by linarith [lp.hδ_pos])]
  have hrt_nn : 0 ≤ Real.sqrt ((z - m) * (z - a)) := Real.sqrt_nonneg _
  refine ⟨?_, ?_⟩
  · have hmul : Real.sqrt (ib.c_F / 512) * Real.sqrt ((z - m) * (z - a)) * lp.δ ≤
        Real.sqrt (ib.c_F / 512) * Real.sqrt ((z - m) * (z - a)) * omega lp z :=
      mul_le_mul_of_nonneg_left hω_lo (mul_nonneg (Real.sqrt_nonneg _) hrt_nn)
    exact (by ring_nf : Real.sqrt (ib.c_F / 512) * lp.δ * Real.sqrt ((z - m) * (z - a)) =
      Real.sqrt (ib.c_F / 512) * Real.sqrt ((z - m) * (z - a)) * lp.δ).trans_le (hmul.trans hvas.1)
  · have hmul : Real.sqrt (3 * ib.C_F) * Real.sqrt ((z - m) * (z - a)) * omega lp z ≤
        Real.sqrt (3 * ib.C_F) * Real.sqrt ((z - m) * (z - a)) * (3 * lp.δ) :=
      mul_le_mul_of_nonneg_left hω_hi (mul_nonneg (Real.sqrt_nonneg _) hrt_nn)
    exact hvas.2.trans (hmul.trans_eq (by ring))

lemma vTilde_case2_bounds {lp : LienardParams} {σ_s a z₀ L m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ha_pos : 0 < a) (hL_eq : L = a ^ lp.k) (hL_le : L ≤ lp.σ / 2)
    (ham : a < m) (hr1 : 1 < r) (hz2a : a + (m - a) * r ≤ 2 * a) (hzz₀ : a + (m - a) * r ≤ z₀) :
    Real.sqrt (ib.c_F / 512) * lp.δ * Real.sqrt ((r - 1) * r) ≤ vTilde lp σ_s a r m ∧
    vTilde lp σ_s a r m ≤ 3 * Real.sqrt (3 * ib.C_F) * lp.δ * Real.sqrt ((r - 1) * r) := by
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hmz : m < a + (m - a) * r := by nlinarith [hma_pos, hr1]
  have hvb := vBranch_case2_bounds ib hσs ha_pos hL_eq hL_le ham hmz hz2a hzz₀
  have hrt_eq : Real.sqrt ((a + (m - a) * r - m) * (a + (m - a) * r - a)) / (m - a) =
      Real.sqrt ((r - 1) * r) := by
    have hmul : (a + (m - a) * r - m) * (a + (m - a) * r - a) = (m - a) ^ 2 * ((r - 1) * r) := by
      ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hma_pos.le]
    field_simp [hma_pos.ne']
  dsimp [vTilde]
  refine ⟨?_, ?_⟩
  · have h1 := div_le_div_of_nonneg_right hvb.1 hma_pos.le
    calc Real.sqrt (ib.c_F / 512) * lp.δ * Real.sqrt ((r - 1) * r)
        = (Real.sqrt (ib.c_F / 512) * lp.δ * Real.sqrt ((a + (m - a) * r - m) * (a + (m - a) * r - a))) / (m - a) := by
          rw [← hrt_eq]; ring
      _ ≤ vBranch lp σ_s (a + (m - a) * r) m / (m - a) := h1
  · have h2 := div_le_div_of_nonneg_right hvb.2 hma_pos.le
    calc vBranch lp σ_s (a + (m - a) * r) m / (m - a)
        ≤ (3 * Real.sqrt (3 * ib.C_F) * lp.δ * Real.sqrt ((a + (m - a) * r - m) * (a + (m - a) * r - a))) / (m - a) := h2
      _ = 3 * Real.sqrt (3 * ib.C_F) * lp.δ * Real.sqrt ((r - 1) * r) := by
          rw [← hrt_eq]; ring

private lemma hasDerivAt_vTilde_sq_m {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hz_lt : a + (m - a) * r < z₀) :
    HasDerivAt (fun x => vTilde lp σ_s a r x ^ 2 / 2) (ZTilde lp σ_s a r m / (m - a)) m := by
  have hma_pos : 0 < m - a := sub_pos.2 ham
  let z : ℝ := a + (m - a) * r
  have hmz : m < z := by dsimp [z]; nlinarith [hma_pos, hr1]
  have hcd := (innerBranch_joint_contDiffAt ib hσs ham hmz hz_lt.le).2.2
  have hzr_der : HasDerivAt (fun x : ℝ => a + (x - a) * r) r m := by
    simpa using (hasDerivAt_const m a).fun_add (((hasDerivAt_id m).sub_const a).mul_const r)
  have hcomp := hasDerivAt_comp_of_contDiffAt_prod hcd (z₀ := z) (m₀ := m) rfl rfl
    hzr_der (hasDerivAt_id m)
  dsimp only at hcomp
  have hdz : deriv (fun y => thetaBranch lp σ_s y m) z =
      lp.F z + σ_s * lp.G z * vBranch lp σ_s z m :=
    (hasDerivAt_vBranch_and_thetaBranch_z ib hσs ham hmz hz_lt.le).2.2.deriv
  rw [hdz] at hcomp
  have hsq_der : HasDerivAt (fun x : ℝ => (x - a) ^ 2) (2 * (m - a)) m := by
    simpa using (((hasDerivAt_id m).sub_const a).fun_pow 2).congr_deriv (by simp)
  have hdiv := hcomp.div hsq_der (pow_ne_zero 2 hma_pos.ne')
  have hev : (fun x => vTilde lp σ_s a r x ^ 2 / 2) =ᶠ[𝓝 m]
      fun x => thetaBranch lp σ_s (a + (x - a) * r) x / (x - a) ^ 2 := by
    filter_upwards [Ioi_mem_nhds ham] with x hx
    have hx_ne : (x - a) ≠ 0 := (sub_pos.2 hx).ne'
    dsimp [vTilde, thetaBranch]; field_simp [hx_ne]
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  have hth_eq : thetaBranch lp σ_s z m = ((m - a) * vTilde lp σ_s a r m) ^ 2 / 2 := by
    dsimp [vTilde, thetaBranch, z]; field_simp [hma_pos.ne']
  dsimp [ZTilde, z]
  rw [hth_eq]
  field_simp [hma_pos.ne']

lemma hasDerivAt_inv_vTilde_m {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hz_lt : a + (m - a) * r < z₀) :
    HasDerivAt (fun x => 1 / vTilde lp σ_s a r x)
      (-ZTilde lp σ_s a r m / ((m - a) * vTilde lp σ_s a r m ^ 3)) m := by
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hv_pos := vTilde_pos ib hσs ham hr1 hz_lt.le
  have hsq := hasDerivAt_vTilde_sq_m ib hσs ham hr1 hz_lt
  have hmz : m < a + (m - a) * r := by nlinarith [hma_pos, hr1]
  have h_ca : ContinuousAt (fun x => vTilde lp σ_s a r x) m := by
    have hcd := (innerBranch_joint_contDiffAt ib hσs ham hmz hz_lt.le).2.1.continuousAt
    have h1 : ContinuousAt (fun x : ℝ => vBranch lp σ_s (a + (x - a) * r) x) m :=
      hcd.comp (f := fun x : ℝ => (a + (x - a) * r, x))
        (((continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul continuousAt_const))).prodMk continuousAt_id)
    exact h1.div (continuousAt_id.sub continuousAt_const) hma_pos.ne'
  have hev_v : (fun x => vTilde lp σ_s a r x) =ᶠ[𝓝 m]
      fun x => Real.sqrt (2 * (vTilde lp σ_s a r x ^ 2 / 2)) := by
    filter_upwards [h_ca.eventually (Ioi_mem_nhds hv_pos)] with x hx
    rw [show 2 * (vTilde lp σ_s a r x ^ 2 / 2) = vTilde lp σ_s a r x ^ 2 by ring, Real.sqrt_sq hx.le]
  have hv_der : HasDerivAt (fun x => vTilde lp σ_s a r x)
      (ZTilde lp σ_s a r m / ((m - a) * vTilde lp σ_s a r m)) m := by
    have h2 : 2 * (vTilde lp σ_s a r m ^ 2 / 2) ≠ 0 := by positivity
    refine ((hsq.const_mul 2).sqrt h2 |>.congr_of_eventuallyEq hev_v).congr_deriv ?_
    rw [show 2 * (vTilde lp σ_s a r m ^ 2 / 2) = vTilde lp σ_s a r m ^ 2 by ring,
      Real.sqrt_sq hv_pos.le]
    field_simp [hma_pos.ne', hv_pos.ne']
  refine ((hasDerivAt_const m (1 : ℝ)).div hv_der hv_pos.ne').congr_deriv ?_
  field_simp [hma_pos.ne', hv_pos.ne']; ring

private lemma case2_E_G_intervalIntegrable {lp : LienardParams} {σ_s a z₀ m z : ℝ}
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
  dsimp only; rw [Real.norm_eq_abs, abs_div, abs_of_pos (vBranch_pos ib hσs ham hx.1 (hx.2.trans hzz₀))]

private lemma deriv_G_div_v_wrt_r_case2 {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hz_lt : a + (m - a) * r < z₀) :
    HasDerivAt (fun u => ∫ x in m..(a + (m - a) * u), lp.G x / vBranch lp σ_s x m)
      (lp.G (a + (m - a) * r) / vTilde lp σ_s a r m) r := by
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hmz : m < a + (m - a) * r := by nlinarith [hma_pos, hr1]
  let f : ℝ → ℝ := fun x => lp.G x / vBranch lp σ_s x m
  have hf_cont : ContinuousOn f (Set.Ioo m z₀) := by
    have hG_c : ContinuousOn lp.G (Set.Ioo m z₀) :=
      lp.contDiffOn_F_G.2.continuousOn.mono fun x hx => hm_pos.trans hx.1
    have hv_c := (vBranch_continuousOn_z ib hσs ham le_rfl).mono Set.Ioo_subset_Ioc_self
    exact hG_c.div hv_c fun x hx => (vBranch_pos ib hσs ham hx.1 hx.2.le).ne'
  have hcont_at : ContinuousAt f (a + (m - a) * r) := hf_cont.continuousAt (Ioo_mem_nhds hmz hz_lt)
  have hmeas_at : StronglyMeasurableAtFilter f (𝓝 (a + (m - a) * r)) volume :=
    hf_cont.stronglyMeasurableAtFilter isOpen_Ioo (a + (m - a) * r) ⟨hmz, hz_lt⟩
  have hint_mr := case2_E_G_intervalIntegrable ib hσs ham hmz hz_lt.le
  have hFTC := intervalIntegral.integral_hasDerivAt_right hint_mr hmeas_at hcont_at
  have hzu_der : HasDerivAt (fun u : ℝ => a + (m - a) * u) (m - a) r := by
    simpa using (hasDerivAt_const r a).fun_add ((hasDerivAt_id r).const_mul (m - a))
  refine (hFTC.comp r hzu_der).congr_deriv ?_
  dsimp [f, vTilde]; field_simp [hma_pos.ne']

lemma hasDerivAt_E_mul_ZTilde_r {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hz_lt : a + (m - a) * r < z₀) :
    let z := fun u => a + (m - a) * u
    let E : ℝ → ℝ := fun u => Real.exp (-σ_s * ∫ x in m..(z u), lp.G x / vBranch lp σ_s x m)
    HasDerivAt (fun u => E u * ZTilde lp σ_s a u m)
      (E r * ((r * deriv lp.F (z r) - lp.F (z r) / (m - a)) +
        r * σ_s * ((m - a) * deriv lp.G (z r)) * vTilde lp σ_s a r m)) r := by
  dsimp only
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hma_pos : 0 < m - a := sub_pos.2 ham
  let z : ℝ → ℝ := fun u => a + (m - a) * u
  have hmz : m < z r := by dsimp [z]; nlinarith [hma_pos, hr1]
  have hz_pos : 0 < z r := hm_pos.trans hmz
  let I : ℝ → ℝ := fun u => ∫ x in m..(z u), lp.G x / vBranch lp σ_s x m
  let E : ℝ → ℝ := fun u => Real.exp (-σ_s * I u)
  have hI_der : HasDerivAt I (lp.G (z r) / vTilde lp σ_s a r m) r :=
    deriv_G_div_v_wrt_r_case2 ib hσs ham hr1 hz_lt
  have hE_der : HasDerivAt E (E r * (-σ_s * (lp.G (z r) / vTilde lp σ_s a r m))) r :=
    ((hI_der.const_mul (-σ_s)).exp).congr_deriv (by ring)
  have hzr_der : HasDerivAt z (m - a) r := by
    simpa [z] using (hasDerivAt_const r a).fun_add ((hasDerivAt_id r).const_mul (m - a))
  have hF_der : HasDerivAt (fun u => lp.F (z u)) ((m - a) * deriv lp.F (z r)) r := by
    have h1 : DifferentiableAt ℝ lp.F (z r) :=
      (lp.contDiffOn_F_G.1.contDiffAt (Ioi_mem_nhds hz_pos)).differentiableAt (by simp)
    exact (h1.hasDerivAt.comp r hzr_der).congr_deriv (by ring)
  have hG_der : HasDerivAt (fun u => lp.G (z u)) ((m - a) * deriv lp.G (z r)) r := by
    have h1 : DifferentiableAt ℝ lp.G (z r) :=
      (lp.contDiffOn_F_G.2.contDiffAt (Ioi_mem_nhds hz_pos)).differentiableAt (by simp)
    exact (h1.hasDerivAt.comp r hzr_der).congr_deriv (by ring)
  have hv_pos := vTilde_pos ib hσs ham hr1 hz_lt.le
  have hv_der : HasDerivAt (fun u => vTilde lp σ_s a u m)
      ((lp.F (z r) / (m - a) + σ_s * lp.G (z r) * vTilde lp σ_s a r m) / vTilde lp σ_s a r m) r := by
    have hz := (hasDerivAt_vBranch_and_thetaBranch_z ib hσs ham hmz hz_lt.le).2.1
    refine ((hz.comp r hzr_der).div_const (m - a)).congr_deriv ?_
    dsimp [vTilde, z]; field_simp [hma_pos.ne']
  have hth_eq_ev : (fun u => deriv (fun x => thetaBranch lp σ_s (z u) x) m / (m - a)) =ᶠ[𝓝 r]
      fun u => -(lp.F m / (m - a)) * Real.exp (σ_s * I u) := by
    let r_top : ℝ := (z₀ - a) / (m - a)
    have hr_top : r < r_top := (lt_div_iff₀ hma_pos).2 (by linarith [mul_comm (m - a) r, hz_lt])
    filter_upwards [Ioo_mem_nhds hr1 hr_top] with u hu
    have hmu : m < z u := by
      have := mul_pos hma_pos (sub_pos.2 hu.1)
      dsimp [z]; linarith
    have hmuz : z u < z₀ := by
      have h1 : u * (m - a) < z₀ - a := (lt_div_iff₀ hma_pos).1 hu.2
      dsimp [z]; linarith [mul_comm (m - a) u]
    rw [(eq_var_thetaBranch ib hσs ham hmu hmuz.le).deriv]
    dsimp [I, z]; ring
  have hth_der : HasDerivAt (fun u => deriv (fun x => thetaBranch lp σ_s (z u) x) m / (m - a))
      ((σ_s * (lp.G (z r) / vTilde lp σ_s a r m)) *
        (deriv (fun x => thetaBranch lp σ_s (z r) x) m / (m - a))) r := by
    have h1 := (hI_der.const_mul σ_s).exp.const_mul (-(lp.F m / (m - a)))
    refine (h1.congr_of_eventuallyEq hth_eq_ev).congr_deriv ?_
    rw [(eq_var_thetaBranch ib hσs ham hmz hz_lt.le).deriv]
    dsimp [I]; ring
  have hZ_eq : (fun u => ZTilde lp σ_s a u m) =
      fun u => (u * lp.F (z u) / (m - a) + σ_s * u * lp.G (z u) * vTilde lp σ_s a u m) +
        deriv (fun x => thetaBranch lp σ_s (z u) x) m / (m - a) - vTilde lp σ_s a u m ^ 2 := by
    ext u; dsimp [ZTilde, vTilde, z]; field_simp [hma_pos.ne']
  have ht1 : HasDerivAt (fun u => u * lp.F (z u) / (m - a))
      (lp.F (z r) / (m - a) + r * deriv lp.F (z r)) r := by
    refine (((hasDerivAt_id r).fun_mul hF_der).div_const (m - a)).congr_deriv ?_
    simp only [id_eq, one_mul]; field_simp [hma_pos.ne']
  have ht2 : HasDerivAt (fun u => σ_s * u * lp.G (z u) * vTilde lp σ_s a u m)
      (σ_s * (lp.G (z r) + r * ((m - a) * deriv lp.G (z r))) * vTilde lp σ_s a r m +
        σ_s * r * lp.G (z r) * ((lp.F (z r) / (m - a) + σ_s * lp.G (z r) * vTilde lp σ_s a r m) /
          vTilde lp σ_s a r m)) r := by
    have hG1 := ((hasDerivAt_id r).const_mul σ_s).fun_mul hG_der
    refine (hG1.fun_mul hv_der).congr_deriv ?_
    simp only [id_eq, mul_one]; field_simp [hma_pos.ne', hv_pos.ne']
  have ht4 : HasDerivAt (fun u => vTilde lp σ_s a u m ^ 2)
      (2 * (lp.F (z r) / (m - a) + σ_s * lp.G (z r) * vTilde lp σ_s a r m)) r := by
    refine (hv_der.fun_pow 2).congr_deriv ?_; norm_num; field_simp [hv_pos.ne']
  have hZ_der : HasDerivAt (fun u => ZTilde lp σ_s a u m)
      ((r * deriv lp.F (z r) - lp.F (z r) / (m - a)) +
        r * σ_s * ((m - a) * deriv lp.G (z r)) * vTilde lp σ_s a r m +
        σ_s * (lp.G (z r) / vTilde lp σ_s a r m) * ZTilde lp σ_s a r m) r := by
    rw [hZ_eq]
    have hvr_eq : vBranch lp σ_s (z r) m = (m - a) * vTilde lp σ_s a r m := by
      dsimp [vTilde, z]; field_simp [hma_pos.ne']
    refine (((ht1.fun_add ht2).fun_add hth_der).fun_sub ht4).congr_deriv ?_
    dsimp [ZTilde]
    rw [show a + (m - a) * r = z r from rfl, hvr_eq]
    field_simp [hma_pos.ne', hv_pos.ne']; ring
  exact (hE_der.fun_mul hZ_der).congr_deriv (by ring)

lemma vTilde_tendsto_zero_at_one {lp : LienardParams} {σ_s a z₀ m : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hmz : m < z₀) :
    Tendsto (fun r => vTilde lp σ_s a r m) (𝓝[>] 1) (𝓝 0) := by
  have hma_pos : 0 < m - a := sub_pos.2 ham
  let r_top := (z₀ - a) / (m - a)
  have hr_top : 1 < r_top := (one_lt_div hma_pos).2 (by linarith)
  have hhi : ∀ᶠ r in 𝓝[>] 1,
      0 ≤ vTilde lp σ_s a r m ∧
      vTilde lp σ_s a r m ≤ Real.sqrt (3 * ib.C_F) * Real.sqrt ((r - 1) * r) * omega lp z₀ := by
    filter_upwards [Ioo_mem_nhdsGT hr_top] with r hr
    have hzr_le : a + (m - a) * r ≤ z₀ := by
      have h1 : r * (m - a) < z₀ - a := (lt_div_iff₀ hma_pos).1 hr.2
      linarith [mul_comm (m - a) r]
    have hmz' : m < a + (m - a) * r := by nlinarith [hma_pos, hr.1]
    have hpos := vTilde_pos ib hσs ham hr.1 hzr_le
    have hvb := (vBranch_asymptotic ib hσs ham hmz' hzr_le).2
    have hrt_eq : Real.sqrt ((a + (m - a) * r - m) * (a + (m - a) * r - a)) / (m - a) =
        Real.sqrt ((r - 1) * r) := by
      rw [show (a + (m - a) * r - m) * (a + (m - a) * r - a) = (m - a) ^ 2 * ((r - 1) * r) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hma_pos.le]
      field_simp [hma_pos.ne']
    have hω_le : omega lp (a + (m - a) * r) ≤ omega lp z₀ :=
      Real.sqrt_le_sqrt (add_le_add le_rfl (Real.rpow_le_rpow
        ((ib.ha_nn.trans_lt ham).trans hmz').le hzr_le lp.hk_pos.le))
    refine ⟨hpos.le, ?_⟩
    have h1 := div_le_div_of_nonneg_right hvb hma_pos.le
    calc vTilde lp σ_s a r m
        ≤ (Real.sqrt (3 * ib.C_F) * Real.sqrt ((a + (m - a) * r - m) * (a + (m - a) * r - a)) *
            omega lp (a + (m - a) * r)) / (m - a) := h1
      _ = Real.sqrt (3 * ib.C_F) * Real.sqrt ((r - 1) * r) * omega lp (a + (m - a) * r) := by
          rw [← hrt_eq]; ring
      _ ≤ Real.sqrt (3 * ib.C_F) * Real.sqrt ((r - 1) * r) * omega lp z₀ :=
          mul_le_mul_of_nonneg_left hω_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h0 : Tendsto (fun r => Real.sqrt (3 * ib.C_F) * Real.sqrt ((r - 1) * r) * omega lp z₀)
      (𝓝[>] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ =>
        Real.sqrt (3 * ib.C_F) * Real.sqrt ((r - 1) * r) * omega lp z₀) 1 := by fun_prop
    have hval : Real.sqrt (3 * ib.C_F) * Real.sqrt (((1 : ℝ) - 1) * 1) * omega lp z₀ = 0 := by simp
    rw [← hval]; exact hc.continuousWithinAt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (hhi.mono fun _ h => h.1) (hhi.mono fun _ h => h.2)

lemma vTilde_continuousOn_r {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hz_le : a + (m - a) * r ≤ z₀) :
    ContinuousOn (fun u => vTilde lp σ_s a u m) (Set.Icc 1 r) := by
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hmz : m < z₀ := lt_of_lt_of_le (by nlinarith [hma_pos, hr1]) hz_le
  have hv1 : vTilde lp σ_s a 1 m = 0 := by
    dsimp [vTilde]; rw [mul_one, add_sub_cancel, vBranch_self_eq_zero, zero_div]
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hu1
  · have hlim := vTilde_tendsto_zero_at_one ib hσs ham hmz
    rw [← hv1] at hlim
    have hlim_ioc : Tendsto (fun u => vTilde lp σ_s a u m) (𝓝[Set.Ioc 1 r] 1)
        (𝓝 (vTilde lp σ_s a 1 m)) :=
      hlim.mono_left (by rw [← nhdsWithin_Ioc_eq_nhdsGT hr1])
    have h_eq_ins : Set.Icc (1 : ℝ) r = insert 1 (Set.Ioc 1 r) := by
      ext x; simp [Set.mem_Icc, Set.mem_Ioc]; constructor <;> intro h
      · exact (eq_or_lt_of_le h.1).imp (fun heq => heq.symm) (fun hlt => ⟨hlt, h.2⟩)
      · rcases h with rfl | h; exact ⟨le_rfl, hr1.le⟩; exact ⟨h.1.le, h.2⟩
    rw [h_eq_ins]; exact continuousWithinAt_insert_self.2 hlim_ioc
  · have hmu : m < a + (m - a) * u := by nlinarith [hma_pos, hu1]
    have hmuz : a + (m - a) * u ≤ z₀ := le_trans (by nlinarith [hma_pos, hu.2]) hz_le
    have hcd := (innerBranch_joint_contDiffAt ib hσs ham hmu hmuz).2.1.continuousAt
    exact ((hcd.comp (f := fun x : ℝ => (a + (m - a) * x, m))
      ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).prodMk
        continuousAt_const)).div_const (m - a)).continuousWithinAt

lemma ZTilde_tendsto_zero_at_one {lp : LienardParams} {σ_s a z₀ m : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hmz : m < z₀) :
    let z := fun u => a + (m - a) * u
    Tendsto (fun r => Real.exp (-σ_s * ∫ x in m..(z r), lp.G x / vBranch lp σ_s x m) *
      ZTilde lp σ_s a r m) (𝓝[>] 1) (𝓝 0) := by
  dsimp only
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hv_lim := vTilde_tendsto_zero_at_one ib hσs ham hmz
  let z : ℝ → ℝ := fun u => a + (m - a) * u
  have hI_lim : Tendsto (fun r => ∫ x in m..(z r), lp.G x / vBranch lp σ_s x m) (𝓝[>] 1) (𝓝 0) := by
    have hint_gv := case2_E_G_intervalIntegrable ib hσs ham hmz le_rfl
    have hcont : ContinuousOn (fun w => ∫ x in m..w, lp.G x / vBranch lp σ_s x m) (Set.Icc m z₀) :=
      (intervalIntegral.continuousOn_primitive_interval' hint_gv Set.left_mem_uIcc).mono
        (by rw [Set.uIcc_of_le hmz.le])
    have h0 : ∫ x in m..m, lp.G x / vBranch lp σ_s x m = 0 := intervalIntegral.integral_same
    have hca : Tendsto (fun w => ∫ x in m..w, lp.G x / vBranch lp σ_s x m) (𝓝[Set.Icc m z₀] m) (𝓝 0) := by
      rw [← h0]; exact hcont m ⟨le_rfl, hmz.le⟩
    have hz_gt : Tendsto z (𝓝[>] 1) (𝓝[>] m) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto z (𝓝 1) (𝓝 (a + (m - a) * 1)) :=
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).tendsto
        rw [mul_one, add_sub_cancel] at h1; exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have hr1 : 1 < r := hr
        have hdiff : 0 < (m - a) * (r - 1) := mul_pos hma_pos (sub_pos.2 hr1)
        have h_id : m + (m - a) * (r - 1) = z r := by dsimp [z]; ring
        change m < z r; linarith
    exact (hca.mono_left (by rw [← nhdsWithin_Ioo_eq_nhdsGT hmz]; exact nhdsWithin_mono _ Set.Ioo_subset_Icc_self)).comp hz_gt
  have hE_lim : Tendsto (fun r => Real.exp (-σ_s * ∫ x in m..(z r), lp.G x / vBranch lp σ_s x m))
      (𝓝[>] 1) (𝓝 1) := by
    have h1 := Real.continuous_exp.continuousAt.tendsto.comp (hI_lim.const_mul (-σ_s))
    rwa [mul_zero, Real.exp_zero] at h1
  have hz1 : Tendsto z (𝓝[>] 1) (𝓝 m) := by
    have h1 : Tendsto z (𝓝 1) (𝓝 (a + (m - a) * 1)) :=
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).tendsto
    rw [mul_one, add_sub_cancel] at h1; exact h1.mono_left nhdsWithin_le_nhds
  have hF_lim : Tendsto (fun r => lp.F (z r)) (𝓝[>] 1) (𝓝 (lp.F m)) :=
    ((lp.contDiffOn_F_G.1.contDiffAt (Ioi_mem_nhds hm_pos)).continuousAt.tendsto).comp hz1
  have hG_lim : Tendsto (fun r => lp.G (z r)) (𝓝[>] 1) (𝓝 (lp.G m)) :=
    ((lp.contDiffOn_F_G.2.contDiffAt (Ioi_mem_nhds hm_pos)).continuousAt.tendsto).comp hz1
  have hth_eq : ∀ᶠ r in 𝓝[>] 1,
      deriv (fun x => thetaBranch lp σ_s (z r) x) m =
        -lp.F m * Real.exp (σ_s * ∫ x in m..(z r), lp.G x / vBranch lp σ_s x m) := by
    let r_hi : ℝ := (z₀ - a) / (m - a)
    have hr_hi : 1 < r_hi := (one_lt_div hma_pos).2 (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hr_hi] with r hr
    have hmu : m < z r := by
      have hr1 : 1 < r := hr.1
      have hdiff : 0 < (m - a) * (r - 1) := mul_pos hma_pos (sub_pos.2 hr1)
      have h_id : a + (m - a) * r - m = (m - a) * (r - 1) := by ring
      dsimp [z]; linarith
    have hmuz : z r ≤ z₀ := by
      have h1 : r * (m - a) < z₀ - a := (lt_div_iff₀ hma_pos).1 hr.2
      dsimp [z]; linarith [mul_comm (m - a) r]
    exact (eq_var_thetaBranch ib hσs ham hmu hmuz).deriv
  have hth_lim : Tendsto (fun r => deriv (fun x => thetaBranch lp σ_s (z r) x) m)
      (𝓝[>] 1) (𝓝 (-lp.F m)) := by
    have h1 : Tendsto (fun r => -lp.F m * Real.exp (σ_s * ∫ x in m..(z r), lp.G x / vBranch lp σ_s x m))
        (𝓝[>] 1) (𝓝 (-lp.F m)) := by
      simpa using (Real.continuous_exp.continuousAt.tendsto.comp (hI_lim.const_mul σ_s)).const_mul (-lp.F m)
    exact h1.congr' (hth_eq.mono fun _ h => h.symm)
  have hZ_lim : Tendsto (fun r => ZTilde lp σ_s a r m) (𝓝[>] 1) (𝓝 0) := by
    have hvb_lim : Tendsto (fun r => vBranch lp σ_s (z r) m) (𝓝[>] 1) (𝓝 0) := by
      have heq : (fun r => vBranch lp σ_s (z r) m) = fun r => (m - a) * vTilde lp σ_s a r m := by
        ext r; dsimp [vTilde, z]; field_simp [hma_pos.ne']
      rw [heq]; simpa using hv_lim.const_mul (m - a)
    have hnum := ((tendsto_id.mono_left nhdsWithin_le_nhds).mul
      (hF_lim.add ((hG_lim.const_mul σ_s).mul hvb_lim))).add hth_lim
    have hsub := (hnum.div_const (m - a)).sub (hv_lim.pow 2)
    have h0 : (1 * (lp.F m + σ_s * lp.G m * 0) + -lp.F m) / (m - a) - 0 ^ 2 = 0 := by ring
    simpa [ZTilde, z, h0] using hsub
  simpa using hE_lim.mul hZ_lim

private lemma ZTilde_rhs_continuousOn {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hz_le : a + (m - a) * r ≤ z₀) :
    let z : ℝ → ℝ := fun u => a + (m - a) * u
    let E : ℝ → ℝ := fun u => Real.exp (-σ_s * ∫ x in m..(z u), lp.G x / vBranch lp σ_s x m)
    ContinuousOn (fun u => E u * ((u * deriv lp.F (z u) - lp.F (z u) / (m - a)) +
      u * σ_s * ((m - a) * deriv lp.G (z u)) * vTilde lp σ_s a u m)) (Set.Icc 1 r) := by
  dsimp only
  have hm_pos : 0 < m := ib.ha_nn.trans_lt ham
  have hma_pos : 0 < m - a := sub_pos.2 ham
  let z : ℝ → ℝ := fun u => a + (m - a) * u
  have hmz : m < z r := by dsimp [z]; nlinarith [hma_pos, hr1]
  have hE_cont : ContinuousOn (fun u => Real.exp (-σ_s * ∫ x in m..(z u), lp.G x / vBranch lp σ_s x m))
      (Set.Icc 1 r) := by
    have hint := case2_E_G_intervalIntegrable ib hσs ham hmz hz_le
    have hc : ContinuousOn (fun w => ∫ x in m..w, lp.G x / vBranch lp σ_s x m) (Set.Icc m (z r)) :=
      (intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc).mono
        (by rw [Set.uIcc_of_le hmz.le])
    have hmap : Set.MapsTo z (Set.Icc 1 r) (Set.Icc m (z r)) := fun u hu => by
      dsimp [z]; exact ⟨by nlinarith [hma_pos, hu.1], by nlinarith [hma_pos, hu.2]⟩
    exact Real.continuous_exp.comp_continuousOn
      ((hc.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) hmap).const_mul (-σ_s))
  have hz_pos_icc : ∀ u ∈ Set.Icc (1 : ℝ) r, 0 < z u := fun u hu => by
    dsimp [z]; exact hm_pos.trans_le (by nlinarith [hma_pos, hu.1])
  have hz_c : ContinuousOn z (Set.Icc 1 r) := continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hF_c : ContinuousOn (fun u => lp.F (z u)) (Set.Icc 1 r) :=
    lp.contDiffOn_F_G.1.continuousOn.comp hz_c hz_pos_icc
  have hdF_c : ContinuousOn (fun u => deriv lp.F (z u)) (Set.Icc 1 r) :=
    ((lp.contDiffOn_F_G.1.deriv_of_isOpen isOpen_Ioi (m := (0 : WithTop ℕ∞)) (by simp)).continuousOn).comp
      hz_c hz_pos_icc
  have hdG_c : ContinuousOn (fun u => deriv lp.G (z u)) (Set.Icc 1 r) :=
    ((lp.contDiffOn_F_G.2.deriv_of_isOpen isOpen_Ioi (m := (0 : WithTop ℕ∞)) (by simp)).continuousOn).comp
      hz_c hz_pos_icc
  have hv_c := vTilde_continuousOn_r ib hσs ham hr1 hz_le
  exact hE_cont.mul (((continuousOn_id.mul hdF_c).sub (hF_c.div_const (m - a))).add
    ((((continuousOn_id.mul continuousOn_const).mul (continuousOn_const.mul hdG_c))).mul hv_c))

lemma ZTilde_integral_rep {lp : LienardParams} {σ_s a z₀ m r : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr1 : 1 < r) (hz_lt : a + (m - a) * r < z₀) :
    let z := fun u => a + (m - a) * u
    let E : ℝ → ℝ := fun u => Real.exp (-σ_s * ∫ x in m..(z u), lp.G x / vBranch lp σ_s x m)
    let rhs : ℝ → ℝ := fun u => E u * ((u * deriv lp.F (z u) - lp.F (z u) / (m - a)) +
      u * σ_s * ((m - a) * deriv lp.G (z u)) * vTilde lp σ_s a u m)
    IntervalIntegrable rhs volume 1 r ∧
      E r * ZTilde lp σ_s a r m = ∫ u in (1 : ℝ)..r, rhs u := by
  dsimp only
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hmz : m < z₀ := lt_of_lt_of_le (by nlinarith [hma_pos, hr1]) hz_lt.le
  let z : ℝ → ℝ := fun u => a + (m - a) * u
  let E : ℝ → ℝ := fun u => Real.exp (-σ_s * ∫ x in m..(z u), lp.G x / vBranch lp σ_s x m)
  let rhs : ℝ → ℝ := fun u => E u * ((u * deriv lp.F (z u) - lp.F (z u) / (m - a)) +
    u * σ_s * ((m - a) * deriv lp.G (z u)) * vTilde lp σ_s a u m)
  have hrhs_cont := ZTilde_rhs_continuousOn ib hσs ham hr1 hz_lt.le
  have hint_rhs : IntervalIntegrable rhs volume 1 r := by
    rw [← Set.uIcc_of_le hr1.le] at hrhs_cont; exact hrhs_cont.intervalIntegrable
  refine ⟨hint_rhs, ?_⟩
  let Φ : ℝ → ℝ := fun u => E u * ZTilde lp σ_s a u m
  have hΦ_eq_ev : ∀ δ ∈ Set.Ioo (1 : ℝ) r, Φ r - Φ δ = ∫ u in δ..r, rhs u := fun δ hδ => by
    have hder : ∀ u ∈ Set.uIcc δ r, HasDerivAt Φ (rhs u) u := fun u hu => by
      rw [Set.uIcc_of_le hδ.2.le] at hu
      exact hasDerivAt_E_mul_ZTilde_r ib hσs ham (hδ.1.trans_le hu.1)
        (lt_of_le_of_lt (by nlinarith [hma_pos, hu.2]) hz_lt)
    have hint_δ := hint_rhs.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.2 (Or.inl ⟨hδ.1.le, hδ.2.le⟩)) Set.right_mem_uIcc)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_δ).symm
  have hLHS_lim : Tendsto (fun δ => Φ r - Φ δ) (𝓝[>] 1) (𝓝 (Φ r)) := by
    have hZ0 : Tendsto Φ (𝓝[>] 1) (𝓝 0) := by
      simpa [Φ, E, neg_mul] using ZTilde_tendsto_zero_at_one ib hσs ham hmz
    simpa [Φ] using (tendsto_const_nhds (x := Φ r)).sub hZ0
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

private lemma ZTilde_case2_pt_bound {lp : LienardParams} {wr : WellRootData lp}
    {σ_s a z₀ m r u C_F2 : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ha_pos : 0 < a) (hd_ne : lp.d ≠ 0) (hL_eq : wr.L = a ^ lp.k)
    (hL_le : wr.L ≤ lp.σ / 2) (ham : a < m)
    (hr1 : 1 < r) (hz2a : a + (m - a) * r ≤ 2 * a) (hz_lt : a + (m - a) * r < z₀)
    (hF2 : ∀ z ∈ Set.Icc a (2 * a), |lpFSecondExpr lp z| ≤ C_F2 * lp.σ / a)
    (hu : u ∈ Set.uIoc 1 r) :
    let zu := a + (m - a) * u
    let Eu := Real.exp (-σ_s * ∫ x in m..zu, lp.G x / vBranch lp σ_s x m)
    ‖Eu * ((u * deriv lp.F zu - lp.F zu / (m - a)) +
      u * σ_s * ((m - a) * deriv lp.G zu) * vTilde lp σ_s a u m)‖ ≤
      Real.exp (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ) * r ^ 2 *
        (C_F2 + 9 * ib.e * Real.sqrt (3 * ib.C_F)) * lp.σ * (m / a - 1) := by
  dsimp only
  rw [Set.uIoc_of_le hr1.le] at hu
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have heps_pos : 0 < m / a - 1 := by rw [sub_pos, lt_div_iff₀ ha_pos, one_mul]; exact ham
  have hu1 : 1 < u := hu.1
  have hur : u ≤ r := hu.2
  let zu := a + (m - a) * u
  have hmu : m < zu := by dsimp [zu]; nlinarith [hma_pos, hu1]
  have hzu2a : zu ≤ 2 * a := le_trans (by dsimp [zu]; nlinarith [hma_pos, hur]) hz2a
  have hzu_lt : zu < z₀ := lt_of_le_of_lt (by dsimp [zu]; nlinarith [hma_pos, hur]) hz_lt
  have hzu_pos : 0 < zu := ha_pos.trans (ham.trans hmu)
  have hEu : Real.exp (-σ_s * ∫ x in m..zu, lp.G x / vBranch lp σ_s x m) ≤
      Real.exp (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ) := by
    have h1 := exp_neg_integral_G_div_v_bound ib hσs he_bd ham hmu hzu_lt.le
    have hrat : (zu - a) / (m - a) = u := by
      rw [show zu - a = (m - a) * u by dsimp [zu]; ring]; field_simp [hma_pos.ne']
    rw [hrat] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) hur (by norm_num)) (Real.exp_pos _).le)
  have hDF := DF_rescaled2_bound ha_pos hd_ne hL_eq ham hu1.le hzu2a hF2
  have hDF_r : |u * deriv lp.F zu - lp.F zu / (m - a)| ≤ C_F2 * lp.σ * (m / a - 1) * r ^ 2 := by
    refine hDF.trans ?_
    have hCF2_nn : 0 ≤ C_F2 := by
      have h1 := div_nonneg (mul_nonneg ((abs_nonneg _).trans (hF2 a ⟨le_rfl, by linarith [ha_pos]⟩))
        ha_pos.le) lp.hσ_pos.le
      simpa [ha_pos.ne', lp.hσ_pos.ne'] using h1
    have := lp.hσ_pos
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hur 2) (by positivity)
  have hDG : |(m - a) * deriv lp.G zu| ≤ 3 * ib.e * lp.δ * (m / a - 1) := by
    have hG := ib.hG_bd zu ⟨ham.trans hmu, hzu_lt.le⟩
    have hG' : zu * |deriv lp.G zu| ≤ ib.e * omega lp zu := (le_add_of_nonneg_left (abs_nonneg _)).trans hG
    have hω_hi : omega lp zu ≤ 3 * lp.δ := by
      have hzk_le : zu ^ lp.k ≤ 8 * wr.L := by
        have ha_zk := Real.rpow_le_rpow hzu_pos.le hzu2a lp.hk_pos.le
        rw [Real.mul_rpow two_pos.le ha_pos.le, ← hL_eq] at ha_zk
        have h2k : (2 : ℝ) ^ lp.k ≤ 8 :=
          (Real.rpow_le_rpow_of_exponent_le one_le_two
            (ib.hk_hi.trans (by norm_num : (9 / 4 : ℝ) ≤ 3))).trans (by norm_num)
        exact ha_zk.trans (mul_le_mul_of_nonneg_right h2k (hL_eq ▸ Real.rpow_nonneg ha_pos.le lp.k))
      have hsq : lp.σ + zu ^ lp.k ≤ 9 * lp.σ := by linarith [lp.hσ_pos, hzk_le, hL_le]
      calc omega lp zu = Real.sqrt (lp.σ + zu ^ lp.k) := rfl
        _ ≤ Real.sqrt (9 * lp.σ) := Real.sqrt_le_sqrt hsq
        _ = 3 * lp.δ := by
            rw [show 9 * lp.σ = (3 * lp.δ) ^ 2 by dsimp [LienardParams.σ]; ring,
              Real.sqrt_sq (by linarith [lp.hδ_pos])]
    have hzm : (m - a) / zu ≤ m / a - 1 :=
      (div_le_div_of_nonneg_left hma_pos.le ha_pos (ham.trans hmu).le).trans_eq (by field_simp [ha_pos.ne'])
    have := ib.he_nn; have := lp.hδ_pos
    rw [abs_mul, abs_of_pos hma_pos]
    calc (m - a) * |deriv lp.G zu| = ((m - a) / zu) * (zu * |deriv lp.G zu|) := by field_simp [hzu_pos.ne']
      _ ≤ (m / a - 1) * (ib.e * (3 * lp.δ)) :=
          mul_le_mul hzm (hG'.trans (mul_le_mul_of_nonneg_left hω_hi ib.he_nn)) (by positivity) heps_pos.le
      _ = 3 * ib.e * lp.δ * (m / a - 1) := by ring
  have hv_bd := (vTilde_case2_bounds ib hσs ha_pos hL_eq hL_le ham hu1 hzu2a hzu_lt.le).2
  have hrt_le : Real.sqrt ((u - 1) * u) ≤ r :=
    (Real.sqrt_le_sqrt (by nlinarith [hu1, hur] : (u - 1) * u ≤ r ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
  have hv_r : vTilde lp σ_s a u m ≤ 3 * Real.sqrt (3 * ib.C_F) * lp.δ * r := by
    have := lp.hδ_pos; have := ib.hCF_pos
    exact hv_bd.trans (mul_le_mul_of_nonneg_left hrt_le (by positivity))
  have hs1 : |σ_s| = 1 := by rcases hσs with rfl | rfl <;> simp
  have hv_nn : 0 ≤ vTilde lp σ_s a u m := (vTilde_pos ib hσs ham hu1 hzu_lt.le).le
  have hG_term : |u * σ_s * ((m - a) * deriv lp.G zu) * vTilde lp σ_s a u m| ≤
      9 * ib.e * Real.sqrt (3 * ib.C_F) * lp.σ * (m / a - 1) * r ^ 2 := by
    rw [show u * σ_s * ((m - a) * deriv lp.G zu) * vTilde lp σ_s a u m =
          u * σ_s * (((m - a) * deriv lp.G zu) * vTilde lp σ_s a u m) by ring,
      abs_mul, abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans hu1), hs1, mul_one,
      abs_of_nonneg hv_nn]
    have hδ2 : lp.δ * lp.δ = lp.σ := by dsimp [LienardParams.σ]; ring
    have := ib.he_nn; have := ib.hCF_pos; have := lp.hδ_pos
    calc u * (|(m - a) * deriv lp.G zu| * vTilde lp σ_s a u m)
        ≤ r * ((3 * ib.e * lp.δ * (m / a - 1)) * (3 * Real.sqrt (3 * ib.C_F) * lp.δ * r)) := by gcongr
      _ = 9 * ib.e * Real.sqrt (3 * ib.C_F) * (lp.δ * lp.δ) * (m / a - 1) * r ^ 2 := by ring
      _ = _ := by rw [hδ2]
  have hsum : |(u * deriv lp.F zu - lp.F zu / (m - a)) +
      u * σ_s * ((m - a) * deriv lp.G zu) * vTilde lp σ_s a u m| ≤
      r ^ 2 * (C_F2 + 9 * ib.e * Real.sqrt (3 * ib.C_F)) * lp.σ * (m / a - 1) := by
    refine (abs_add_le _ _).trans ?_; linarith
  have := ib.he_nn; have := ib.hCF_pos; have := lp.hσ_pos
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-σ_s * ∫ x in m..zu, lp.G x / vBranch lp σ_s x m) *
        |(u * deriv lp.F zu - lp.F zu / (m - a)) +
          u * σ_s * ((m - a) * deriv lp.G zu) * vTilde lp σ_s a u m|
      ≤ (Real.exp (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ)) *
          (r ^ 2 * (C_F2 + 9 * ib.e * Real.sqrt (3 * ib.C_F)) * lp.σ * (m / a - 1)) :=
        mul_le_mul hEu hsum (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma ZTilde_case2_bound {lp : LienardParams} {wr : WellRootData lp}
    {σ_s a z₀ m r C_F2 : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ha_pos : 0 < a) (hd_ne : lp.d ≠ 0) (hL_eq : wr.L = a ^ lp.k)
    (hL_le : wr.L ≤ lp.σ / 2) (ham : a < m)
    (hr1 : 1 < r) (hz2a : a + (m - a) * r ≤ 2 * a) (hz_lt : a + (m - a) * r < z₀)
    (hF2 : ∀ z ∈ Set.Icc a (2 * a), |lpFSecondExpr lp z| ≤ C_F2 * lp.σ / a) :
    |ZTilde lp σ_s a r m| ≤
      Real.exp (1 / 2 : ℝ) * r ^ (5 / 2 : ℝ) * (r - 1) *
        (C_F2 + 9 * ib.e * Real.sqrt (3 * ib.C_F)) * lp.σ * (m / a - 1) := by
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hmz : m < a + (m - a) * r := by nlinarith [hma_pos, hr1]
  have hrep := ZTilde_integral_rep ib hσs ham hr1 hz_lt
  let E : ℝ → ℝ := fun u => Real.exp (-σ_s * ∫ x in m..(a + (m - a) * u), lp.G x / vBranch lp σ_s x m)
  have hEr_pos : 0 < E r := Real.exp_pos _
  have hinv_Er : (E r)⁻¹ ≤ Real.exp (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ) := by
    have h1 := exp_integral_G_div_v_bound ib hσs he_bd ham hmz hz_lt.le
    have hrat : (a + (m - a) * r - a) / (m - a) = r := by
      rw [show a + (m - a) * r - a = (m - a) * r by ring]; field_simp [hma_pos.ne']
    rw [hrat] at h1; dsimp [E]; rwa [← Real.exp_neg, neg_mul, neg_neg]
  have h_eq : |ZTilde lp σ_s a r m| = (E r)⁻¹ * |∫ u in (1 : ℝ)..r,
      E u * ((u * deriv lp.F (a + (m - a) * u) - lp.F (a + (m - a) * u) / (m - a)) +
        u * σ_s * ((m - a) * deriv lp.G (a + (m - a) * u)) * vTilde lp σ_s a u m)| := by
    calc |ZTilde lp σ_s a r m| = |(E r)⁻¹ * (E r * ZTilde lp σ_s a r m)| := by
          rw [← mul_assoc, inv_mul_cancel₀ hEr_pos.ne', one_mul]
      _ = (E r)⁻¹ * |E r * ZTilde lp σ_s a r m| := by rw [abs_mul, abs_of_pos (inv_pos.2 hEr_pos)]
      _ = _ := by rw [hrep.2]
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu =>
    ZTilde_case2_pt_bound ib hσs he_bd ha_pos hd_ne hL_eq hL_le ham hr1 hz2a hz_lt hF2 hu)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hr1.le)] at hint_le
  have hexp : Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) = Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  have hr_pow : r ^ (1 / 4 : ℝ) * (r ^ (1 / 4 : ℝ) * r ^ 2) = r ^ (5 / 2 : ℝ) := by
    calc r ^ (1 / 4 : ℝ) * (r ^ (1 / 4 : ℝ) * r ^ 2)
        = r ^ (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ) * r ^ (2 : ℝ) := by simp only [← Real.rpow_two]; ring
      _ = r ^ ((1 / 4 : ℝ) + 1 / 4 + 2) := by
          rw [← Real.rpow_add (zero_lt_one.trans hr1), ← Real.rpow_add (zero_lt_one.trans hr1)]
      _ = r ^ (5 / 2 : ℝ) := by norm_num
  calc |ZTilde lp σ_s a r m| = (E r)⁻¹ * |∫ u in (1 : ℝ)..r, _| := h_eq
    _ ≤ (Real.exp (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ)) * _ :=
        mul_le_mul hinv_Er hint_le (abs_nonneg _) (by positivity)
    _ = _ := by
        calc (Real.exp (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ)) *
              (Real.exp (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ) * r ^ 2 *
                (C_F2 + 9 * ib.e * Real.sqrt (3 * ib.C_F)) * lp.σ * (m / a - 1) * (r - 1))
            = (Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ)) *
                (r ^ (1 / 4 : ℝ) * (r ^ (1 / 4 : ℝ) * r ^ 2)) * (r - 1) *
                (C_F2 + 9 * ib.e * Real.sqrt (3 * ib.C_F)) * lp.σ * (m / a - 1) := by ring
          _ = _ := by rw [hexp, hr_pow]

lemma case2_ZTilde_integral_bound {lp : LienardParams} {wr : WellRootData lp}
    {σ_s a z₀ m r₁ C_F2 : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ha_pos : 0 < a) (hd_ne : lp.d ≠ 0) (hL_eq : wr.L = a ^ lp.k)
    (hL_le : wr.L ≤ lp.σ / 2) (ham : a < m)
    (hr1 : 1 < r₁) (hz2a : a + (m - a) * r₁ ≤ 2 * a) (hz_lt : a + (m - a) * r₁ < z₀)
    (hF2 : ∀ z ∈ Set.Icc a (2 * a), |lpFSecondExpr lp z| ≤ C_F2 * lp.σ / a) :
    let K_Z : ℝ := 3 * (Real.exp (1 / 2 : ℝ) * (C_F2 + 9 * ib.e * Real.sqrt (3 * ib.C_F))) /
      (ib.c_F / 512) ^ (3 / 2 : ℝ)
    IntervalIntegrable (fun r => |ZTilde lp σ_s a r m| / vTilde lp σ_s a r m ^ 3) volume 1 r₁ ∧
    lp.δ * ∫ r in (1 : ℝ)..r₁, |ZTilde lp σ_s a r m| / vTilde lp σ_s a r m ^ 3 ≤
      K_Z * (m / a - 1) * r₁ ^ (3 / 2 : ℝ) := by
  dsimp only
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hcF_pos : 0 < ib.c_F / 512 := div_pos ib.hcF_pos (by norm_num)
  let C_Z : ℝ := Real.exp (1 / 2 : ℝ) * (C_F2 + 9 * ib.e * Real.sqrt (3 * ib.C_F)) /
    (ib.c_F / 512) ^ (3 / 2 : ℝ)
  have hCF2_nn : 0 ≤ C_F2 := by
    have h1 := div_nonneg (mul_nonneg ((abs_nonneg _).trans (hF2 a ⟨le_rfl, by linarith [ha_pos]⟩))
      ha_pos.le) lp.hσ_pos.le
    simpa [ha_pos.ne', lp.hσ_pos.ne'] using h1
  have heps_pos : 0 < m / a - 1 := by rw [sub_pos, lt_div_iff₀ ha_pos, one_mul]; exact ham
  let coeff : ℝ := C_Z / lp.δ * (m / a - 1)
  have := ib.he_nn; have := ib.hCF_pos; have := lp.hσ_pos; have := lp.hδ_pos
  have hCZ_nn : 0 ≤ C_Z := by dsimp [C_Z]; positivity
  have hcoeff_nn : 0 ≤ coeff := by have := lp.hδ_pos; dsimp [coeff]; positivity
  have h_rpow_int : IntervalIntegrable (fun r : ℝ =>
      coeff * ((r - 1) ^ (1 / 2 : ℝ) + (r - 1) ^ (-1 / 2 : ℝ))) volume 1 r₁ := by
    have hi1 : IntervalIntegrable (fun t : ℝ => t ^ (1 / 2 : ℝ)) volume ((1 : ℝ) - 1) (r₁ - 1) := by
      rw [sub_self]; exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hi2 : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume ((1 : ℝ) - 1) (r₁ - 1) := by
      rw [sub_self]; exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    simpa using ((hi1.comp_sub_right 1).add (hi2.comp_sub_right 1)).const_mul coeff
  have hpt : ∀ r ∈ Set.Ioc 1 r₁,
      |ZTilde lp σ_s a r m| / vTilde lp σ_s a r m ^ 3 ≤
        coeff * ((r - 1) ^ (1 / 2 : ℝ) + (r - 1) ^ (-1 / 2 : ℝ)) := fun r hr => by
    have hzr2a : a + (m - a) * r ≤ 2 * a := le_trans (by nlinarith [hma_pos, hr.2]) hz2a
    have hzr_lt : a + (m - a) * r < z₀ := lt_of_le_of_lt (by nlinarith [hma_pos, hr.2]) hz_lt
    have hZ := ZTilde_case2_bound ib hσs he_bd ha_pos hd_ne hL_eq hL_le ham hr.1 hzr2a hzr_lt hF2
    have hv_lo := (vTilde_case2_bounds ib hσs ha_pos hL_eq hL_le ham hr.1 hzr2a hzr_lt.le).1
    have hr_pos : 0 < r := zero_lt_one.trans hr.1
    have hr1_pos : 0 < r - 1 := sub_pos.2 hr.1
    have hv3_lo : (ib.c_F / 512) ^ (3 / 2 : ℝ) * lp.δ ^ 3 * (r - 1) ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) ≤
        vTilde lp σ_s a r m ^ 3 := by
      have hpow := pow_le_pow_left₀ (by positivity) hv_lo 3
      have hc3 : (Real.sqrt (ib.c_F / 512)) ^ 3 = (ib.c_F / 512) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (_ ^ _) 3, ← Real.rpow_mul hcF_pos.le]; norm_num
      have hrt3 : (Real.sqrt ((r - 1) * r)) ^ 3 = (r - 1) ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (_ ^ _) 3,
          ← Real.rpow_mul (mul_nonneg hr1_pos.le hr_pos.le),
          show (1 / 2 : ℝ) * (3 : ℕ) = 3 / 2 by norm_num, Real.mul_rpow hr1_pos.le hr_pos.le]
      calc (ib.c_F / 512) ^ (3 / 2 : ℝ) * lp.δ ^ 3 * (r - 1) ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ)
          = (Real.sqrt (ib.c_F / 512) * lp.δ * Real.sqrt ((r - 1) * r)) ^ 3 := by
            rw [mul_pow, mul_pow, hc3, hrt3]; ring
        _ ≤ vTilde lp σ_s a r m ^ 3 := hpow
    have hden_pos : 0 < (ib.c_F / 512) ^ (3 / 2 : ℝ) * lp.δ ^ 3 * (r - 1) ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) := by
      have := lp.hδ_pos; positivity
    have hr_alg1 : r ^ (5 / 2 : ℝ) / r ^ (3 / 2 : ℝ) = r := by rw [← Real.rpow_sub hr_pos]; norm_num
    have hr_alg2 : (r - 1) / (r - 1) ^ (3 / 2 : ℝ) = (r - 1) ^ (-1 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (r - 1)]
      rw [← Real.rpow_sub hr1_pos]; norm_num
    have hr_alg3 : r * (r - 1) ^ (-1 / 2 : ℝ) = (r - 1) ^ (1 / 2 : ℝ) + (r - 1) ^ (-1 / 2 : ℝ) := by
      have hmul : (r - 1) * (r - 1) ^ (-1 / 2 : ℝ) = (r - 1) ^ (1 / 2 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (r - 1)]
        rw [← Real.rpow_add hr1_pos]; norm_num
      calc r * (r - 1) ^ (-1 / 2 : ℝ) = ((r - 1) + 1) * (r - 1) ^ (-1 / 2 : ℝ) := by ring
        _ = (r - 1) * (r - 1) ^ (-1 / 2 : ℝ) + (r - 1) ^ (-1 / 2 : ℝ) := by ring
        _ = (r - 1) ^ (1 / 2 : ℝ) + (r - 1) ^ (-1 / 2 : ℝ) := by rw [hmul]
    have hσ_div : lp.σ / lp.δ ^ 3 = 1 / lp.δ := by dsimp [LienardParams.σ]; field_simp [lp.hδ_pos.ne']
    calc |ZTilde lp σ_s a r m| / vTilde lp σ_s a r m ^ 3
        ≤ (Real.exp (1 / 2 : ℝ) * r ^ (5 / 2 : ℝ) * (r - 1) *
            (C_F2 + 9 * ib.e * Real.sqrt (3 * ib.C_F)) * lp.σ * (m / a - 1)) /
            ((ib.c_F / 512) ^ (3 / 2 : ℝ) * lp.δ ^ 3 * (r - 1) ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ)) :=
          div_le_div₀ (by positivity) hZ hden_pos hv3_lo
      _ = (Real.exp (1 / 2 : ℝ) * (C_F2 + 9 * ib.e * Real.sqrt (3 * ib.C_F)) /
            (ib.c_F / 512) ^ (3 / 2 : ℝ)) * (lp.σ / lp.δ ^ 3) * (m / a - 1) *
            ((r ^ (5 / 2 : ℝ) / r ^ (3 / 2 : ℝ)) * ((r - 1) / (r - 1) ^ (3 / 2 : ℝ))) := by ring
      _ = coeff * ((r - 1) ^ (1 / 2 : ℝ) + (r - 1) ^ (-1 / 2 : ℝ)) := by
          rw [hσ_div, hr_alg1, hr_alg2, hr_alg3]; dsimp [coeff, C_Z]; ring
  have hmeas : AEStronglyMeasurable (fun r => |ZTilde lp σ_s a r m| / vTilde lp σ_s a r m ^ 3)
      (volume.restrict (Set.uIoc 1 r₁)) := by
    rw [Set.uIoc_of_le hr1.le]
    have hmz₁ : m < a + (m - a) * r₁ := by nlinarith [hma_pos, hr1]
    have hI_cont : ContinuousOn (fun r => ∫ x in m..(a + (m - a) * r), lp.G x / vBranch lp σ_s x m)
        (Set.Icc 1 r₁) := by
      have hint := case2_E_G_intervalIntegrable ib hσs ham hmz₁ hz_lt.le
      have hc := (intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc).mono
        (by rw [Set.uIcc_of_le hmz₁.le])
      exact hc.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun r hr => ⟨by nlinarith [hma_pos, hr.1], by nlinarith [hma_pos, hr.2]⟩
    have hZ_cont : ContinuousOn (fun r => |ZTilde lp σ_s a r m|) (Set.Ioc 1 r₁) := by
      have hc_rep : ContinuousOn (fun r => Real.exp (σ_s * ∫ x in m..(a + (m - a) * r), lp.G x / vBranch lp σ_s x m) *
          (∫ u in (1 : ℝ)..r, Real.exp (-σ_s * ∫ x in m..(a + (m - a) * u), lp.G x / vBranch lp σ_s x m) *
            ((u * deriv lp.F (a + (m - a) * u) - lp.F (a + (m - a) * u) / (m - a)) +
              u * σ_s * ((m - a) * deriv lp.G (a + (m - a) * u)) * vTilde lp σ_s a u m))) (Set.Icc 1 r₁) := by
        have hint_all := (ZTilde_integral_rep ib hσs ham hr1 hz_lt).1
        have hprim := (intervalIntegral.continuousOn_primitive_interval' hint_all Set.left_mem_uIcc).mono
          (by rw [Set.uIcc_of_le hr1.le])
        exact (Real.continuous_exp.comp_continuousOn (hI_cont.const_mul σ_s)).mul hprim
      refine (continuous_abs.comp_continuousOn (hc_rep.mono Set.Ioc_subset_Icc_self)).congr fun r hr => ?_
      have hrep_r := (ZTilde_integral_rep ib hσs ham hr.1
        (lt_of_le_of_lt (by nlinarith [hma_pos, hr.2]) hz_lt)).2
      dsimp only at hrep_r; simp only [Function.comp_apply]
      rw [← hrep_r]
      rw [← mul_assoc, ← Real.exp_add, show σ_s * _ + -σ_s * _ = 0 by ring, Real.exp_zero, one_mul]
    have hv_cont : ContinuousOn (fun r => vTilde lp σ_s a r m ^ 3) (Set.Ioc 1 r₁) :=
      ((vTilde_continuousOn_r ib hσs ham hr1 hz_lt.le).mono Set.Ioc_subset_Icc_self).pow 3
    refine (hZ_cont.div hv_cont fun r hr => pow_ne_zero 3
      (vTilde_pos ib hσs ham hr.1 (lt_of_le_of_lt (by nlinarith [hma_pos, hr.2]) hz_lt).le).ne').aestronglyMeasurable
        measurableSet_Ioc
  have hint_Z : IntervalIntegrable (fun r => |ZTilde lp σ_s a r m| / vTilde lp σ_s a r m ^ 3) volume 1 r₁ := by
    refine h_rpow_int.mono_fun' hmeas ?_
    rw [Set.uIoc_of_le hr1.le]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
    have hv_pos := vTilde_pos ib hσs ham hr.1 (lt_of_le_of_lt (by nlinarith [hma_pos, hr.2]) hz_lt).le
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (pow_nonneg hv_pos.le 3))]
    exact hpt r hr
  refine ⟨hint_Z, ?_⟩
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hr1.le hint_Z h_rpow_int fun r hr => hpt r ⟨hr.1, hr.2.le⟩
  have hint_val1 : ∫ r in (1 : ℝ)..r₁, (r - 1) ^ (1 / 2 : ℝ) = (2 / 3 : ℝ) * (r₁ - 1) ^ (3 / 2 : ℝ) := by
    rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ (1 / 2 : ℝ)) 1, sub_self,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2)), Real.zero_rpow (by norm_num), sub_zero]
    norm_num; ring
  have hint_val2 : ∫ r in (1 : ℝ)..r₁, (r - 1) ^ (-1 / 2 : ℝ) = 2 * (r₁ - 1) ^ (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ (-1 / 2 : ℝ)) 1, sub_self,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2)), Real.zero_rpow (by norm_num), sub_zero]
    norm_num; ring
  have hi_add : ∫ r in (1 : ℝ)..r₁, coeff * ((r - 1) ^ (1 / 2 : ℝ) + (r - 1) ^ (-1 / 2 : ℝ)) =
      coeff * ((2 / 3 : ℝ) * (r₁ - 1) ^ (3 / 2 : ℝ) + 2 * (r₁ - 1) ^ (1 / 2 : ℝ)) := by
    have ha1 : IntervalIntegrable (fun r : ℝ => (r - 1) ^ (1 / 2 : ℝ)) volume 1 r₁ := by
      have h0 : IntervalIntegrable (fun t : ℝ => t ^ (1 / 2 : ℝ)) volume ((1 : ℝ) - 1) (r₁ - 1) := by
        rw [sub_self]; exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      simpa using h0.comp_sub_right 1
    have ha2 : IntervalIntegrable (fun r : ℝ => (r - 1) ^ (-1 / 2 : ℝ)) volume 1 r₁ := by
      have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume ((1 : ℝ) - 1) (r₁ - 1) := by
        rw [sub_self]; exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      simpa using h0.comp_sub_right 1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ha1 ha2, hint_val1, hint_val2]
  have hr1_bd1 : (r₁ - 1) ^ (3 / 2 : ℝ) ≤ r₁ ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (sub_pos.2 hr1).le (by linarith) (by norm_num)
  have hr1_bd2 : (r₁ - 1) ^ (1 / 2 : ℝ) ≤ r₁ ^ (3 / 2 : ℝ) :=
    (Real.rpow_le_rpow (sub_pos.2 hr1).le (by linarith) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hr1.le (by norm_num))
  have hsum_bd : (2 / 3 : ℝ) * (r₁ - 1) ^ (3 / 2 : ℝ) + 2 * (r₁ - 1) ^ (1 / 2 : ℝ) ≤ 3 * r₁ ^ (3 / 2 : ℝ) := by
    have hr1_nn := Real.rpow_nonneg (zero_lt_one.trans hr1).le (3 / 2 : ℝ)
    linarith [hr1_bd1, hr1_bd2]
  have hfin := hmono.trans (hi_add ▸ mul_le_mul_of_nonneg_left hsum_bd hcoeff_nn)
  calc lp.δ * ∫ r in (1 : ℝ)..r₁, |ZTilde lp σ_s a r m| / vTilde lp σ_s a r m ^ 3
      ≤ lp.δ * (coeff * (3 * r₁ ^ (3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hfin lp.hδ_pos.le
    _ = (3 * (Real.exp (1 / 2 : ℝ) * (C_F2 + 9 * ib.e * Real.sqrt (3 * ib.C_F))) /
          (ib.c_F / 512) ^ (3 / 2 : ℝ)) * (m / a - 1) * r₁ ^ (3 / 2 : ℝ) := by
        dsimp [coeff, C_Z]; field_simp [lp.hδ_pos.ne']

/-! ## 4. Unified Weighted Time-Derivative Formula (`case2_weighted_T_hasDerivAt`) -/

private lemma case2_tail_hasDerivAt {lp : LienardParams} {σ_s a z₀ m₀ z₁ : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ham : a < m₀) (hmz₁ : m₀ < z₁) (hz₁z₀ : z₁ < z₀)
    {p : ℝ → ℝ} (hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) p (Set.Ioi 0)) :
    IntervalIntegrable (fun z => -(p z * deriv (fun x => thetaBranch lp σ_s z x) m₀ /
      vBranch lp σ_s z m₀ ^ 3)) volume z₁ z₀ ∧
    HasDerivAt (fun m => ∫ z in z₁..z₀, p z / vBranch lp σ_s z m)
      (∫ z in z₁..z₀, -(p z * deriv (fun x => thetaBranch lp σ_s z x) m₀ /
        vBranch lp σ_s z m₀ ^ 3)) m₀ := by
  let δ : ℝ := min ((m₀ - a) / 2) ((z₁ - m₀) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  let s : Set ℝ := Set.Ioo (m₀ - δ) (m₀ + δ)
  have hs : s ∈ 𝓝 m₀ := Ioo_mem_nhds (by linarith) (by linarith)
  let m_lo : ℝ := m₀ - δ
  let m_hi : ℝ := m₀ + δ
  have ham_lo : a < m_lo := by have : δ ≤ (m₀ - a) / 2 := min_le_left _ _; dsimp [m_lo]; linarith
  have hm_hi_z₁ : m_hi < z₁ := by have : δ ≤ (z₁ - m₀) / 2 := min_le_right _ _; dsimp [m_hi]; linarith
  have hm_lo_pos : 0 < m_lo := ib.ha_nn.trans_lt ham_lo
  let g : ℝ → ℝ → ℝ := fun m z => p z / vBranch lp σ_s z m
  let g' : ℝ → ℝ → ℝ := fun m z =>
    -(p z * deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m ^ 3)
  have hm_lo_hi : m_lo < m_hi := by dsimp [m_lo, m_hi]; linarith
  have hz_pos_icc : ∀ z ∈ Set.Icc z₁ z₀, 0 < z := fun z hz =>
    (hm_lo_pos.trans (hm_lo_hi.trans hm_hi_z₁)).trans_le hz.1
  have hp_bd : ∃ M_p ≥ (0 : ℝ), ∀ z ∈ Set.Icc z₁ z₀, |p z| ≤ M_p := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (hp_cd.continuousOn.mono fun z hz => hz_pos_icc z hz)).isBounded.subset_closedBall 0
    refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
    exact (mem_closedBall_zero_iff.1 (hM ⟨z, hz, rfl⟩)).trans (le_max_left _ _)
  obtain ⟨M_p, hMp_nn, hMp⟩ := hp_bd
  have hdiff_pt : ∀ z ∈ Set.uIoc z₁ z₀, ∀ m ∈ s, HasDerivAt (fun x => g x z) (g' m z) m := by
    intro z hz m hm
    rw [Set.uIoc_of_le hz₁z₀.le] at hz
    have ham_m : a < m := ham_lo.trans hm.1
    have hmz : m < z := hm.2.trans (hm_hi_z₁.trans hz.1)
    have hcd := (innerBranch_joint_contDiffAt ib hσs ham_m hmz hz.2).2.2
    have hth_der : HasDerivAt (fun x => thetaBranch lp σ_s z x)
        (deriv (fun x => thetaBranch lp σ_s z x) m) m :=
      ((hcd.comp m (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
    have hv_pos := vBranch_pos ib hσs ham_m hmz hz.2
    have hv_cd := (innerBranch_joint_contDiffAt ib hσs ham_m hmz hz.2).2.1
    have hv_ca : ContinuousAt (fun x => vBranch lp σ_s z x) m :=
      (hv_cd.comp m (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
    have hev_v : (fun x => vBranch lp σ_s z x) =ᶠ[𝓝 m]
        fun x => Real.sqrt (2 * thetaBranch lp σ_s z x) := by
      filter_upwards [hv_ca.eventually (Ioi_mem_nhds hv_pos)] with x hx
      dsimp [thetaBranch]; rw [show 2 * (vBranch lp σ_s z x ^ 2 / 2) = vBranch lp σ_s z x ^ 2 by ring,
        Real.sqrt_sq hx.le]
    have hv_der : HasDerivAt (fun x => vBranch lp σ_s z x)
        (deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m) m := by
      have h2 : 2 * thetaBranch lp σ_s z m ≠ 0 := by dsimp [thetaBranch]; positivity
      refine ((hth_der.const_mul 2).sqrt h2 |>.congr_of_eventuallyEq hev_v).congr_deriv ?_
      dsimp [thetaBranch]; rw [show 2 * (vBranch lp σ_s z m ^ 2 / 2) = vBranch lp σ_s z m ^ 2 by ring,
        Real.sqrt_sq hv_pos.le]; field_simp [hv_pos.ne']
    have hinv := (hasDerivAt_const m (p z)).div hv_der hv_pos.ne'
    refine hinv.congr_deriv ?_; dsimp [g, g']; field_simp [hv_pos.ne']; ring
  let F_max : ℝ := ib.C_F * z₀ * omega lp z₀ ^ 2
  let v_min : ℝ := Real.sqrt (ib.c_F / 512) * Real.sqrt ((z₁ - m_hi) * (z₁ - a)) * Real.sqrt lp.σ
  have hv_min_pos : 0 < v_min := by
    have hcF : 0 < ib.c_F / 512 := div_pos ib.hcF_pos (by norm_num)
    have hz1m : 0 < z₁ - m_hi := sub_pos.2 hm_hi_z₁
    have hz1a : 0 < z₁ - a := sub_pos.2 (ham_lo.trans (hm_lo_hi.trans hm_hi_z₁))
    have hσ := lp.hσ_pos; positivity
  let C_tail : ℝ := M_p * (Real.exp (1 / 4 : ℝ) * F_max * (z₀ / (m_lo - a)) ^ (1 / 4 : ℝ)) / v_min ^ 3
  have hbound : ∀ᵐ z ∂volume, z ∈ Set.uIoc z₁ z₀ → ∀ m ∈ s, ‖g' m z‖ ≤ C_tail := by
    refine Filter.Eventually.of_forall fun z hz m hm => ?_
    rw [Set.uIoc_of_le hz₁z₀.le] at hz
    have ham_m : a < m := ham_lo.trans hm.1
    have hmz : m < z := hm.2.trans (hm_hi_z₁.trans hz.1)
    have hth := (deriv_thetaBranch_z_wrt_m_eq_and_bound ib hσs he_bd ham_m hmz hz.2).2
    have hFm : lp.F m ≤ F_max := by
      have hm_le : m ≤ z₀ := hmz.le.trans hz.2
      have h1 := (ib.hF_bd m ⟨ham_m, hm_le⟩).2
      have hω_le : omega lp m ≤ omega lp z₀ :=
        Real.sqrt_le_sqrt (add_le_add le_rfl (Real.rpow_le_rpow (ib.ha_nn.trans_lt ham_m).le hm_le lp.hk_pos.le))
      have hω2 : omega lp m ^ 2 ≤ omega lp z₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hω_le 2
      calc lp.F m ≤ ib.C_F * (m - a) * omega lp m ^ 2 := h1
        _ ≤ ib.C_F * z₀ * omega lp z₀ ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [ib.ha_nn]) ib.hCF_pos.le)
              hω2 (sq_nonneg _) (mul_nonneg ib.hCF_pos.le (hm_lo_pos.trans (hm_lo_hi.trans (hm_hi_z₁.trans hz₁z₀))).le)
    have hv_ge : v_min ≤ vBranch lp σ_s z m := by
      have hv_lo := (vBranch_asymptotic ib hσs ham_m hmz hz.2).1
      have hrt : Real.sqrt ((z₁ - m_hi) * (z₁ - a)) ≤ Real.sqrt ((z - m) * (z - a)) :=
        Real.sqrt_le_sqrt (mul_le_mul (by linarith [hm.2, hz.1]) (by linarith [hz.1]) (by linarith) (by linarith))
      have hω : Real.sqrt lp.σ ≤ omega lp z :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (Real.rpow_nonneg (hz_pos_icc z ⟨hz.1.le, hz.2⟩).le _))
      calc v_min = Real.sqrt (ib.c_F / 512) * Real.sqrt ((z₁ - m_hi) * (z₁ - a)) * Real.sqrt lp.σ := rfl
        _ ≤ Real.sqrt (ib.c_F / 512) * Real.sqrt ((z - m) * (z - a)) * omega lp z := by gcongr
        _ ≤ vBranch lp σ_s z m := hv_lo
    have hratio : (z - a) / (m - a) ≤ z₀ / (m_lo - a) :=
      div_le_div₀ (hz_pos_icc z ⟨hz.1.le, hz.2⟩ |>.le.trans hz.2)
        (by linarith [ib.ha_nn, hz.2]) (sub_pos.2 ham_lo) (by linarith [hm.1])
    have hFmax_nn : 0 ≤ F_max := by
      have := ib.hCF_pos; have := (hm_lo_pos.trans (hm_lo_hi.trans (hm_hi_z₁.trans hz₁z₀))).le
      dsimp [F_max]; positivity
    have hth_bd : |deriv (fun x => thetaBranch lp σ_s z x) m| ≤
        Real.exp (1 / 4 : ℝ) * F_max * (z₀ / (m_lo - a)) ^ (1 / 4 : ℝ) := by
      have hza_nn : 0 ≤ (z - a) / (m - a) := div_nonneg (by linarith) (sub_pos.2 ham_m).le
      have hpow_le : ((z - a) / (m - a)) ^ (1 / 4 : ℝ) ≤ (z₀ / (m_lo - a)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hza_nn hratio (by norm_num)
      calc |deriv (fun x => thetaBranch lp σ_s z x) m|
          ≤ Real.exp (1 / 4 : ℝ) * lp.F m * ((z - a) / (m - a)) ^ (1 / 4 : ℝ) := hth
        _ ≤ Real.exp (1 / 4 : ℝ) * F_max * (z₀ / (m_lo - a)) ^ (1 / 4 : ℝ) := by gcongr
    have hv3_ge : v_min ^ 3 ≤ vBranch lp σ_s z m ^ 3 := pow_le_pow_left₀ hv_min_pos.le hv_ge 3
    have hpz := hMp z ⟨hz.1.le, hz.2⟩
    simp only [g', Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
      abs_of_pos (pow_pos (vBranch_pos ib hσs ham_m hmz hz.2) 3)]
    have hnum_nn : 0 ≤ M_p * (Real.exp (1 / 4 : ℝ) * F_max * (z₀ / (m_lo - a)) ^ (1 / 4 : ℝ)) :=
      mul_nonneg hMp_nn (mul_nonneg (mul_nonneg (Real.exp_pos _).le hFmax_nn) (Real.rpow_nonneg
        (div_nonneg (by linarith [ib.ha_nn, hz.2]) (sub_pos.2 ham_lo).le) _))
    exact div_le_div₀ hnum_nn (mul_le_mul hpz hth_bd (abs_nonneg _) hMp_nn)
      (pow_pos hv_min_pos 3) hv3_ge
  have hmeas_g : ∀ᶠ m in 𝓝 m₀, AEStronglyMeasurable (g m) (volume.restrict (Set.uIoc z₁ z₀)) := by
    filter_upwards [hs] with m hm
    rw [Set.uIoc_of_le hz₁z₀.le]
    have hcont_p : ContinuousOn p (Set.Ioc z₁ z₀) := hp_cd.continuousOn.mono fun z hz => hz_pos_icc z ⟨hz.1.le, hz.2⟩
    have hcont_v : ContinuousOn (fun z => vBranch lp σ_s z m) (Set.Ioc z₁ z₀) :=
      (vBranch_continuousOn_z ib hσs (ham_lo.trans hm.1) le_rfl).mono
        fun z hz => ⟨hm.2.trans (hm_hi_z₁.trans hz.1), hz.2⟩
    exact (hcont_p.div hcont_v fun z hz =>
      (vBranch_pos ib hσs (ham_lo.trans hm.1) (hm.2.trans (hm_hi_z₁.trans hz.1)) hz.2).ne').aestronglyMeasurable
        measurableSet_Ioc
  have hint_g0 : IntervalIntegrable (g m₀) volume z₁ z₀ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hz₁z₀.le]
    have hcont_p : ContinuousOn p (Set.Icc z₁ z₀) := hp_cd.continuousOn.mono fun z hz => hz_pos_icc z hz
    have hcont_v : ContinuousOn (fun z => vBranch lp σ_s z m₀) (Set.Icc z₁ z₀) :=
      (vBranch_continuousOn_z ib hσs ham le_rfl).mono (fun z hz => ⟨hmz₁.trans_le hz.1, hz.2⟩)
    exact (hcont_p.div hcont_v fun z hz =>
      (vBranch_pos ib hσs ham (hmz₁.trans_le hz.1) hz.2).ne').integrableOn_Icc
  have hmeas_g' : AEStronglyMeasurable (g' m₀) (volume.restrict (Set.uIoc z₁ z₀)) := by
    rw [Set.uIoc_of_le hz₁z₀.le]
    have hcont_p : ContinuousOn p (Set.Icc z₁ z₀) := hp_cd.continuousOn.mono fun z hz => hz_pos_icc z hz
    have hcont_v : ContinuousOn (fun z => vBranch lp σ_s z m₀) (Set.Icc z₁ z₀) :=
      (vBranch_continuousOn_z ib hσs ham le_rfl).mono (fun z hz => ⟨hmz₁.trans_le hz.1, hz.2⟩)
    have hcont_th : ContinuousOn (fun z => deriv (fun x => thetaBranch lp σ_s z x) m₀) (Set.Icc z₁ z₀) := by
      have hint_all := case2_E_G_intervalIntegrable ib hσs ham (hmz₁.trans hz₁z₀) le_rfl
      have hI_c : ContinuousOn (fun z => ∫ x in m₀..z, lp.G x / vBranch lp σ_s x m₀) (Set.Icc m₀ z₀) :=
        (intervalIntegral.continuousOn_primitive_interval' hint_all Set.left_mem_uIcc).mono
          (by rw [Set.uIcc_of_le (hmz₁.trans hz₁z₀).le])
      have hExp_c : ContinuousOn (fun z => -lp.F m₀ * Real.exp (σ_s * ∫ x in m₀..z, lp.G x / vBranch lp σ_s x m₀))
          (Set.Icc z₁ z₀) :=
        continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          ((hI_c.mono (t := Set.Icc z₁ z₀) fun z hz => ⟨hmz₁.le.trans hz.1, hz.2⟩).const_mul σ_s))
      refine hExp_c.congr fun z hz => ?_
      exact (eq_var_thetaBranch ib hσs ham (hmz₁.trans_le hz.1) hz.2).deriv
    have htot := ((hcont_p.mul hcont_th).div (hcont_v.pow 3) fun z hz =>
      pow_ne_zero 3 (vBranch_pos ib hσs ham (hmz₁.trans_le hz.1) hz.2).ne').neg
    exact (htot.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas_g hint_g0 hmeas_g'
    hbound intervalIntegrable_const (Filter.Eventually.of_forall hdiff_pt)

private lemma case2_inner_rhs_box {lp : LienardParams} {σ_s a z₀ m_lo m_hi r_hi : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham_lo : a < m_lo) (hm_le : m_lo ≤ m_hi) (hr_hi : 1 < r_hi)
    (hz_lt : a + (m_hi - a) * r_hi < z₀) :
    ∃ C_rhs ≥ (0 : ℝ), ∀ m ∈ Set.Icc m_lo m_hi, ∀ u ∈ Set.Ioc 1 r_hi,
      ‖Real.exp (-σ_s * ∫ x in m..(a + (m - a) * u), lp.G x / vBranch lp σ_s x m) *
        ((u * deriv lp.F (a + (m - a) * u) - lp.F (a + (m - a) * u) / (m - a)) +
          u * σ_s * ((m - a) * deriv lp.G (a + (m - a) * u)) * vTilde lp σ_s a u m)‖ ≤ C_rhs := by
  have hm_lo_pos : 0 < m_lo := ib.ha_nn.trans_lt ham_lo
  have hma_lo_pos : 0 < m_lo - a := sub_pos.2 ham_lo
  have hsub_z : Set.Icc m_lo z₀ ⊆ Set.Ioi 0 := fun z hz => hm_lo_pos.trans_le hz.1
  obtain ⟨MF, hMF⟩ := (isCompact_Icc.image_of_continuousOn
    (lp.contDiffOn_F_G.1.continuousOn.mono hsub_z)).isBounded.subset_closedBall 0
  obtain ⟨MdF, hMdF⟩ := (isCompact_Icc.image_of_continuousOn
    ((lp.contDiffOn_F_G.1.deriv_of_isOpen (m := (0 : WithTop ℕ∞)) isOpen_Ioi (by simp)).continuousOn.mono hsub_z)).isBounded.subset_closedBall 0
  obtain ⟨MdG, hMdG⟩ := (isCompact_Icc.image_of_continuousOn
    ((lp.contDiffOn_F_G.2.deriv_of_isOpen (m := (0 : WithTop ℕ∞)) isOpen_Ioi (by simp)).continuousOn.mono hsub_z)).isBounded.subset_closedBall 0
  let A_F := max MF 0
  let A_dF := max MdF 0
  let A_dG := max MdG 0
  have hAF_nn : 0 ≤ A_F := le_max_right _ _
  have hAdF_nn : 0 ≤ A_dF := le_max_right _ _
  have hAdG_nn : 0 ≤ A_dG := le_max_right _ _
  let C_exp : ℝ := Real.exp ((ib.e / Real.sqrt (ib.c_F / 512)) * (2 + Real.sqrt 2 * max 0 (Real.log r_hi)))
  let C_vhi : ℝ := 3 * Real.sqrt (3 * ib.C_F) * Real.sqrt (r_hi * r_hi) * omega lp z₀
  let C_rhs : ℝ := C_exp * (r_hi * A_dF + A_F / (m_lo - a) + r_hi * ((m_hi - a) * A_dG) * C_vhi)
  have hC_rhs_nn : 0 ≤ C_rhs := by
    have := ib.hcF_pos; have := ib.hCF_pos; have := lp.hσ_pos; have := ib.he_nn
    have : 0 ≤ C_vhi := by dsimp [C_vhi, omega]; positivity
    have : 0 ≤ C_exp := (Real.exp_pos _).le
    have : 0 ≤ m_hi - a := by linarith [hma_lo_pos, hm_le]
    have : 0 ≤ r_hi := (zero_lt_one.trans hr_hi).le
    dsimp [C_rhs]; positivity
  refine ⟨C_rhs, hC_rhs_nn, fun m hm u hu => ?_⟩
  have ham_m : a < m := ham_lo.trans_le hm.1
  have hma_pos : 0 < m - a := sub_pos.2 ham_m
  let zu := a + (m - a) * u
  have hmu : m < zu := by dsimp [zu]; nlinarith [hma_pos, hu.1]
  have hzu_lt : zu < z₀ := (by dsimp [zu]; nlinarith [hm.2, hu.2] : zu ≤ a + (m_hi - a) * r_hi).trans_lt hz_lt
  have hzu_icc : zu ∈ Set.Icc m_lo z₀ := ⟨hm.1.trans hmu.le, hzu_lt.le⟩
  have hF_bd : |lp.F zu| ≤ A_F := (mem_closedBall_zero_iff.1 (hMF ⟨zu, hzu_icc, rfl⟩)).trans (le_max_left _ _)
  have hdF_bd : |deriv lp.F zu| ≤ A_dF := (mem_closedBall_zero_iff.1 (hMdF ⟨zu, hzu_icc, rfl⟩)).trans (le_max_left _ _)
  have hdG_bd : |deriv lp.G zu| ≤ A_dG := (mem_closedBall_zero_iff.1 (hMdG ⟨zu, hzu_icc, rfl⟩)).trans (le_max_left _ _)
  have hG_int := integral_G_div_v_bound ib hσs ham_m hmu hzu_lt.le
  have hEu : Real.exp (-σ_s * ∫ x in m..zu, lp.G x / vBranch lp σ_s x m) ≤ C_exp := by
    have hs1 : |σ_s| = 1 := by rcases hσs with rfl | rfl <;> simp
    have habs : |-σ_s * ∫ x in m..zu, lp.G x / vBranch lp σ_s x m| ≤
        ∫ x in m..zu, |lp.G x| / vBranch lp σ_s x m := by
      rw [abs_mul, abs_neg, hs1, one_mul]
      have h1 := intervalIntegral.norm_integral_le_integral_norm hmu.le
        (f := fun x => lp.G x / vBranch lp σ_s x m) (μ := volume)
      rw [Real.norm_eq_abs] at h1
      refine h1.trans_eq (intervalIntegral.integral_congr_ae ?_)
      rw [Set.uIoc_of_le hmu.le]
      exact Filter.Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (vBranch_pos ib hσs ham_m hx.1 (hx.2.trans hzu_lt.le))]
    have hrat_eq : (zu - a) / (m - a) = u := by
      rw [show zu - a = (m - a) * u by dsimp [zu]; ring]; field_simp [hma_pos.ne']
    have hlog : Real.log u ≤ max 0 (Real.log r_hi) :=
      (Real.log_le_log (zero_lt_one.trans hu.1) hu.2).trans (le_max_right _ _)
    have hmax : max 0 (Real.log ((zu - a) / (m - a))) ≤ max 0 (Real.log r_hi) := by
      rw [hrat_eq]; exact max_le (le_max_left _ _) hlog
    have hc_pos : 0 < Real.sqrt (ib.c_F / 512) := Real.sqrt_pos.2 (div_pos ib.hcF_pos (by norm_num))
    have := ib.he_nn
    have hbd1 : -σ_s * ∫ x in m..zu, lp.G x / vBranch lp σ_s x m ≤
        (ib.e / Real.sqrt (ib.c_F / 512)) * (2 + Real.sqrt 2 * max 0 (Real.log r_hi)) := by
      calc -σ_s * ∫ x in m..zu, lp.G x / vBranch lp σ_s x m
          ≤ |-σ_s * ∫ x in m..zu, lp.G x / vBranch lp σ_s x m| := le_abs_self _
        _ ≤ (ib.e / Real.sqrt (ib.c_F / 512)) * (2 + Real.sqrt 2 * max 0 (Real.log ((zu - a) / (m - a)))) :=
            habs.trans hG_int.2
        _ ≤ _ := by gcongr
    exact Real.exp_le_exp.2 hbd1
  have hv_bd : vTilde lp σ_s a u m ≤ C_vhi := by
    have hvb := (vBranch_asymptotic ib hσs ham_m hmu hzu_lt.le).2
    have hrt : Real.sqrt ((zu - m) * (zu - a)) / (m - a) = Real.sqrt ((u - 1) * u) := by
      rw [show (zu - m) * (zu - a) = (m - a) ^ 2 * ((u - 1) * u) by dsimp [zu]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hma_pos.le]; field_simp [hma_pos.ne']
    have hrt2 : Real.sqrt ((u - 1) * u) ≤ Real.sqrt (r_hi * r_hi) :=
      Real.sqrt_le_sqrt (mul_le_mul (by linarith [hu.2]) hu.2 (by linarith [hu.1]) (zero_lt_one.trans hr_hi).le)
    have hω : omega lp zu ≤ omega lp z₀ :=
      Real.sqrt_le_sqrt (add_le_add le_rfl (Real.rpow_le_rpow (hm_lo_pos.trans_le (hm.1.trans hmu.le)).le hzu_lt.le lp.hk_pos.le))
    have hω_nn : 0 ≤ omega lp zu := Real.sqrt_nonneg _
    have hCF_nn : 0 ≤ Real.sqrt (3 * ib.C_F) := Real.sqrt_nonneg _
    have hrt_nn : 0 ≤ Real.sqrt (r_hi * r_hi) := Real.sqrt_nonneg _
    have hωz0_nn : 0 ≤ omega lp z₀ := Real.sqrt_nonneg _
    dsimp [vTilde]
    calc vBranch lp σ_s zu m / (m - a)
        ≤ Real.sqrt (3 * ib.C_F) * Real.sqrt ((u - 1) * u) * omega lp zu := by
          have h1 := div_le_div_of_nonneg_right hvb hma_pos.le
          calc vBranch lp σ_s zu m / (m - a)
              ≤ (Real.sqrt (3 * ib.C_F) * Real.sqrt ((zu - m) * (zu - a)) * omega lp zu) / (m - a) := h1
            _ = Real.sqrt (3 * ib.C_F) * (Real.sqrt ((zu - m) * (zu - a)) / (m - a)) * omega lp zu := by ring
            _ = _ := by rw [hrt]
      _ ≤ Real.sqrt (3 * ib.C_F) * Real.sqrt (r_hi * r_hi) * omega lp z₀ := by gcongr
      _ ≤ C_vhi := by
          have hprod_nn : 0 ≤ Real.sqrt (3 * ib.C_F) * Real.sqrt (r_hi * r_hi) * omega lp z₀ := by positivity
          dsimp [C_vhi]; linarith
  have hs1 : |σ_s| = 1 := by rcases hσs with rfl | rfl <;> simp
  have hu_nn : 0 ≤ u := (zero_lt_one.trans hu.1).le
  have hv_nn : 0 ≤ vTilde lp σ_s a u m := (vTilde_pos ib hσs ham_m hu.1 hzu_lt.le).le
  have hnorm1 : |u * deriv lp.F zu - lp.F zu / (m - a)| ≤ r_hi * A_dF + A_F / (m_lo - a) := by
    calc |u * deriv lp.F zu - lp.F zu / (m - a)| ≤ |u * deriv lp.F zu| + |lp.F zu / (m - a)| := abs_sub _ _
      _ = u * |deriv lp.F zu| + |lp.F zu| / (m - a) := by
          rw [abs_mul, abs_of_nonneg hu_nn, abs_div, abs_of_pos hma_pos]
      _ ≤ r_hi * A_dF + A_F / (m_lo - a) :=
          add_le_add (mul_le_mul hu.2 hdF_bd (abs_nonneg _) (zero_lt_one.trans hr_hi).le)
            (div_le_div₀ hAF_nn hF_bd hma_lo_pos (by linarith [hm.1]))
  have hnorm2 : |u * σ_s * ((m - a) * deriv lp.G zu) * vTilde lp σ_s a u m| ≤
      r_hi * ((m_hi - a) * A_dG) * C_vhi := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hu_nn, hs1, mul_one,
      abs_of_pos hma_pos, abs_of_nonneg hv_nn]
    have hma_hi : m - a ≤ m_hi - a := by linarith [hm.2]
    have hmahi_nn : 0 ≤ m_hi - a := by linarith [hma_lo_pos, hm_le]
    gcongr; exact hu.2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-σ_s * ∫ x in m..zu, lp.G x / vBranch lp σ_s x m) *
        |(u * deriv lp.F zu - lp.F zu / (m - a)) +
          u * σ_s * ((m - a) * deriv lp.G zu) * vTilde lp σ_s a u m|
      ≤ C_exp * (r_hi * A_dF + A_F / (m_lo - a) + r_hi * ((m_hi - a) * A_dG) * C_vhi) := by
        gcongr; exact (abs_add_le _ _).trans (add_le_add hnorm1 hnorm2)
    _ = C_rhs := rfl

private lemma case2_inner_deriv_dom {lp : LienardParams} {σ_s a z₀ m_lo m_hi r_hi M_p M_p' C_rhs : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham_lo : a < m_lo) (hm_le : m_lo ≤ m_hi) (hr_hi : 1 < r_hi)
    (hz_lt : a + (m_hi - a) * r_hi < z₀)
    {p : ℝ → ℝ} (hMp_nn : 0 ≤ M_p) (hMp'_nn : 0 ≤ M_p')
    (hMp_bd : ∀ z ∈ Set.Icc m_lo z₀, |p z| ≤ M_p ∧ |deriv p z| ≤ M_p')
    (hCrhs_nn : 0 ≤ C_rhs)
    (hCrhs : ∀ m ∈ Set.Icc m_lo m_hi, ∀ u ∈ Set.Ioc 1 r_hi,
      ‖Real.exp (-σ_s * ∫ x in m..(a + (m - a) * u), lp.G x / vBranch lp σ_s x m) *
        ((u * deriv lp.F (a + (m - a) * u) - lp.F (a + (m - a) * u) / (m - a)) +
          u * σ_s * ((m - a) * deriv lp.G (a + (m - a) * u)) * vTilde lp σ_s a u m)‖ ≤ C_rhs) :
    let v_c : ℝ := Real.sqrt (ib.c_F / 512) * Real.sqrt lp.σ
    let C_E_inv : ℝ := Real.exp ((ib.e / Real.sqrt (ib.c_F / 512)) * (2 + Real.sqrt 2 * max 0 (Real.log r_hi)))
    let C_dom : ℝ := (r_hi * M_p') / v_c + M_p * (C_E_inv * C_rhs) / ((m_lo - a) * v_c ^ 3)
    (∀ (m r : ℝ), m ∈ Set.Icc m_lo m_hi → r ∈ Set.Ioc 1 r_hi → v_c * Real.sqrt (r - 1) ≤ vTilde lp σ_s a r m) ∧
    (∀ m ∈ Set.Icc m_lo m_hi, ∀ r ∈ Set.Ioc 1 r_hi,
      ‖(r * deriv p (a + (m - a) * r)) / vTilde lp σ_s a r m -
        p (a + (m - a) * r) * ZTilde lp σ_s a r m / ((m - a) * vTilde lp σ_s a r m ^ 3)‖ ≤
      C_dom * (r - 1) ^ (-1 / 2 : ℝ)) := by
  dsimp only
  have hm_lo_pos : 0 < m_lo := ib.ha_nn.trans_lt ham_lo
  have hma_lo_pos : 0 < m_lo - a := sub_pos.2 ham_lo
  let v_c : ℝ := Real.sqrt (ib.c_F / 512) * Real.sqrt lp.σ
  have hv_c_pos : 0 < v_c := mul_pos (Real.sqrt_pos.2 (div_pos ib.hcF_pos (by norm_num))) (Real.sqrt_pos.2 lp.hσ_pos)
  let C_E_inv : ℝ := Real.exp ((ib.e / Real.sqrt (ib.c_F / 512)) * (2 + Real.sqrt 2 * max 0 (Real.log r_hi)))
  let C_dom : ℝ := (r_hi * M_p') / v_c + M_p * (C_E_inv * C_rhs) / ((m_lo - a) * v_c ^ 3)
  have hv_lo_fn : ∀ (m r : ℝ), m ∈ Set.Icc m_lo m_hi → r ∈ Set.Ioc 1 r_hi →
      v_c * Real.sqrt (r - 1) ≤ vTilde lp σ_s a r m := fun m r hm hr => by
    have ham_m : a < m := ham_lo.trans_le hm.1
    have hma_pos : 0 < m - a := sub_pos.2 ham_m
    let zr := a + (m - a) * r
    have hmz : m < zr := by have := mul_pos hma_pos (sub_pos.2 hr.1); dsimp [zr]; linarith [show a + (m - a) * r - m = (m - a) * (r - 1) by ring]
    have hzr_lt : zr < z₀ := by
      have hm_hi_le : m - a ≤ m_hi - a := by linarith [hm.2]
      have hmahi_nn : 0 ≤ m_hi - a := by linarith [hma_lo_pos, hm_le]
      have h1 : zr ≤ a + (m_hi - a) * r_hi :=
        add_le_add le_rfl (mul_le_mul hm_hi_le hr.2 (zero_lt_one.trans hr.1).le hmahi_nn)
      exact h1.trans_lt hz_lt
    have hvb := (vBranch_asymptotic ib hσs ham_m hmz hzr_lt.le).1
    have hrt_eq : Real.sqrt ((zr - m) * (zr - a)) / (m - a) = Real.sqrt ((r - 1) * r) := by
      rw [show (zr - m) * (zr - a) = (m - a) ^ 2 * ((r - 1) * r) by dsimp [zr]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hma_pos.le]; field_simp [hma_pos.ne']
    have hrt_ge : Real.sqrt (r - 1) ≤ Real.sqrt ((r - 1) * r) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right (sub_pos.2 hr.1).le hr.1.le)
    have hω_ge : Real.sqrt lp.σ ≤ omega lp zr :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (Real.rpow_nonneg (hm_lo_pos.trans (hm.1.trans_lt hmz)).le _))
    have := ib.hcF_pos
    calc v_c * Real.sqrt (r - 1) = Real.sqrt (ib.c_F / 512) * Real.sqrt (r - 1) * Real.sqrt lp.σ := by
          dsimp [v_c]; ring
      _ ≤ Real.sqrt (ib.c_F / 512) * Real.sqrt ((r - 1) * r) * omega lp zr := by gcongr
      _ = (Real.sqrt (ib.c_F / 512) * Real.sqrt ((zr - m) * (zr - a)) * omega lp zr) / (m - a) := by
          rw [← hrt_eq]; ring
      _ ≤ vTilde lp σ_s a r m := div_le_div_of_nonneg_right hvb hma_pos.le
  refine ⟨hv_lo_fn, fun m hm r hr => ?_⟩
  have ham_m : a < m := ham_lo.trans_le hm.1
  have hma_pos : 0 < m - a := sub_pos.2 ham_m
  have hr_pos : 0 < r := zero_lt_one.trans hr.1; have hr1_pos : 0 < r - 1 := sub_pos.2 hr.1
  let zr := a + (m - a) * r
  have hmz : m < zr := by have := mul_pos hma_pos (sub_pos.2 hr.1); dsimp [zr]; linarith [show a + (m - a) * r - m = (m - a) * (r - 1) by ring]
  have hzr_lt : zr < z₀ := by
    have hm_hi_le : m - a ≤ m_hi - a := by linarith [hm.2]
    have hmahi_nn : 0 ≤ m_hi - a := by linarith [hma_lo_pos, hm_le]
    exact (add_le_add le_rfl (mul_le_mul hm_hi_le hr.2 hr_pos.le hmahi_nn)).trans_lt hz_lt
  have hzr_icc : zr ∈ Set.Icc m_lo z₀ := ⟨(hm.1.trans_lt hmz).le, hzr_lt.le⟩
  have hv_pos := vTilde_pos ib hσs ham_m hr.1 hzr_lt.le
  have hv_lo := hv_lo_fn m r hm hr
  have hZ_bd : |ZTilde lp σ_s a r m| ≤ C_E_inv * C_rhs * (r - 1) := by
    have hrep := ZTilde_integral_rep ib hσs ham_m hr.1 hzr_lt
    let E : ℝ → ℝ := fun u => Real.exp (-σ_s * ∫ x in m..(a + (m - a) * u), lp.G x / vBranch lp σ_s x m)
    have hEr_inv : (E r)⁻¹ ≤ C_E_inv := by
      have hG_int := integral_G_div_v_bound ib hσs ham_m hmz hzr_lt.le
      have hs1 : |σ_s| = 1 := by rcases hσs with rfl | rfl <;> simp
      have habs : |σ_s * ∫ x in m..zr, lp.G x / vBranch lp σ_s x m| ≤
          ∫ x in m..zr, |lp.G x| / vBranch lp σ_s x m := by
        rw [abs_mul, hs1, one_mul]
        have h1 := intervalIntegral.norm_integral_le_integral_norm hmz.le (f := fun x => lp.G x / vBranch lp σ_s x m) (μ := volume)
        rw [Real.norm_eq_abs] at h1
        refine h1.trans_eq (intervalIntegral.integral_congr_ae ?_); rw [Set.uIoc_of_le hmz.le]
        exact Filter.Eventually.of_forall fun x hx => by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (vBranch_pos ib hσs ham_m hx.1 (hx.2.trans hzr_lt.le))]
      have hrat_eq : (zr - a) / (m - a) = r := by
        rw [show zr - a = (m - a) * r by dsimp [zr]; ring]; field_simp [hma_pos.ne']
      have hlog : Real.log r ≤ max 0 (Real.log r_hi) := (Real.log_le_log hr_pos hr.2).trans (le_max_right _ _)
      have hmax : max 0 (Real.log ((zr - a) / (m - a))) ≤ max 0 (Real.log r_hi) := by
        rw [hrat_eq]; exact max_le (le_max_left _ _) hlog
      have := ib.he_nn; have := ib.hcF_pos
      have hle1 : σ_s * ∫ x in m..zr, lp.G x / vBranch lp σ_s x m ≤
          (ib.e / Real.sqrt (ib.c_F / 512)) * (2 + Real.sqrt 2 * max 0 (Real.log r_hi)) := by
        calc σ_s * ∫ x in m..zr, lp.G x / vBranch lp σ_s x m
            ≤ |σ_s * ∫ x in m..zr, lp.G x / vBranch lp σ_s x m| := le_abs_self _
          _ ≤ (ib.e / Real.sqrt (ib.c_F / 512)) * (2 + Real.sqrt 2 * max 0 (Real.log ((zr - a) / (m - a)))) :=
              habs.trans hG_int.2
          _ ≤ _ := by gcongr
      dsimp [E, C_E_inv]; rw [← Real.exp_neg, neg_mul, neg_neg]; exact Real.exp_le_exp.2 hle1
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_rhs) fun u hu => by
      rw [Set.uIoc_of_le hr.1.le] at hu; exact hCrhs m hm u ⟨hu.1, hu.2.trans hr.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hr1_pos.le] at hint
    have hCE_nn : 0 ≤ C_E_inv := (Real.exp_pos _).le
    calc |ZTilde lp σ_s a r m| = (E r)⁻¹ * |E r * ZTilde lp σ_s a r m| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
      _ = (E r)⁻¹ * |∫ u in (1 : ℝ)..r, _| := by rw [hrep.2]
      _ ≤ C_E_inv * (C_rhs * (r - 1)) := mul_le_mul hEr_inv hint (abs_nonneg _) hCE_nn
      _ = C_E_inv * C_rhs * (r - 1) := by ring
  have hpow_m12 : (Real.sqrt (r - 1))⁻¹ = (r - 1) ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hr1_pos.le]; norm_num
  have h_t1 : |r * deriv p zr / vTilde lp σ_s a r m| ≤ (r_hi * M_p' / v_c) * (r - 1) ^ (-1 / 2 : ℝ) := by
    have hdr_bd := (hMp_bd zr hzr_icc).2
    have hr_hi_pos : 0 < r_hi := zero_lt_one.trans hr_hi
    rw [abs_div, abs_mul, abs_of_pos hr_pos, abs_of_pos hv_pos]
    calc r * |deriv p zr| / vTilde lp σ_s a r m
        ≤ (r_hi * M_p') / (v_c * Real.sqrt (r - 1)) :=
          div_le_div₀ (mul_nonneg hr_hi_pos.le hMp'_nn) (mul_le_mul hr.2 hdr_bd (abs_nonneg _) hr_hi_pos.le)
            (mul_pos hv_c_pos (Real.sqrt_pos.2 hr1_pos)) hv_lo
      _ = (r_hi * M_p' / v_c) * (r - 1) ^ (-1 / 2 : ℝ) := by rw [← hpow_m12]; ring
  have h_t2 : |p zr * ZTilde lp σ_s a r m / ((m - a) * vTilde lp σ_s a r m ^ 3)| ≤
      (M_p * (C_E_inv * C_rhs) / ((m_lo - a) * v_c ^ 3)) * (r - 1) ^ (-1 / 2 : ℝ) := by
    have hp_bd' := (hMp_bd zr hzr_icc).1
    have hv3_lo : v_c ^ 3 * (r - 1) ^ (3 / 2 : ℝ) ≤ vTilde lp σ_s a r m ^ 3 := by
      have h1 := pow_le_pow_left₀ (by positivity) hv_lo 3
      have h2 : (Real.sqrt (r - 1)) ^ 3 = (r - 1) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (_ ^ _) 3, ← Real.rpow_mul hr1_pos.le]; norm_num
      rw [mul_pow, h2] at h1; exact h1
    have h_alg : (r - 1) / (r - 1) ^ (3 / 2 : ℝ) = (r - 1) ^ (-1 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (r - 1)]
      rw [← Real.rpow_sub hr1_pos]; norm_num
    have hCE_nn : 0 ≤ C_E_inv := (Real.exp_pos _).le
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hma_pos, abs_of_pos (pow_pos hv_pos 3)]
    calc |p zr| * |ZTilde lp σ_s a r m| / ((m - a) * vTilde lp σ_s a r m ^ 3)
        ≤ M_p * (C_E_inv * C_rhs * (r - 1)) / ((m_lo - a) * (v_c ^ 3 * (r - 1) ^ (3 / 2 : ℝ))) :=
          div_le_div₀ (mul_nonneg hMp_nn (mul_nonneg (mul_nonneg hCE_nn hCrhs_nn) hr1_pos.le))
            (mul_le_mul hp_bd' hZ_bd (abs_nonneg _) hMp_nn)
            (mul_pos hma_lo_pos (mul_pos (pow_pos hv_c_pos 3) (Real.rpow_pos_of_pos hr1_pos _)))
            (mul_le_mul (by linarith [hm.1]) hv3_lo (by positivity) hma_pos.le)
      _ = (M_p * (C_E_inv * C_rhs) / ((m_lo - a) * v_c ^ 3)) * ((r - 1) / (r - 1) ^ (3 / 2 : ℝ)) := by
          field_simp [hma_lo_pos.ne', hv_c_pos.ne', (Real.rpow_pos_of_pos hr1_pos (3 / 2 : ℝ)).ne']
      _ = _ := by rw [h_alg]
  rw [Real.norm_eq_abs]
  calc |r * deriv p (a + (m - a) * r) / vTilde lp σ_s a r m -
          p (a + (m - a) * r) * ZTilde lp σ_s a r m / ((m - a) * vTilde lp σ_s a r m ^ 3)|
      ≤ |r * deriv p zr / vTilde lp σ_s a r m| +
          |p zr * ZTilde lp σ_s a r m / ((m - a) * vTilde lp σ_s a r m ^ 3)| := abs_sub _ _
    _ ≤ (r_hi * M_p' / v_c) * (r - 1) ^ (-1 / 2 : ℝ) +
          (M_p * (C_E_inv * C_rhs) / ((m_lo - a) * v_c ^ 3)) * (r - 1) ^ (-1 / 2 : ℝ) :=
        add_le_add h_t1 h_t2
    _ = C_dom * (r - 1) ^ (-1 / 2 : ℝ) := by dsimp [C_dom]; ring

private lemma case2_inner_hasDerivAt {lp : LienardParams} {σ_s a z₀ m₀ z₁ : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m₀) (hmz₁ : m₀ < z₁) (hz₁z₀ : z₁ < z₀)
    {p : ℝ → ℝ} (hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) p (Set.Ioi 0)) :
    let r₁ : ℝ → ℝ := fun m => (z₁ - a) / (m - a)
    let g' : ℝ → ℝ → ℝ := fun m r =>
      (r * deriv p (a + (m - a) * r)) / vTilde lp σ_s a r m -
        p (a + (m - a) * r) * ZTilde lp σ_s a r m / ((m - a) * vTilde lp σ_s a r m ^ 3)
    IntervalIntegrable (g' m₀) volume 1 (r₁ m₀) ∧
    HasDerivAt (fun m => ∫ z in m..z₁, p z / vBranch lp σ_s z m)
      ((∫ r in (1 : ℝ)..(r₁ m₀), g' m₀ r) - (z₁ - a) * p z₁ / ((m₀ - a) * vBranch lp σ_s z₁ m₀)) m₀ := by
  dsimp only
  have hm₀_pos : 0 < m₀ := ib.ha_nn.trans_lt ham
  have hma₀_pos : 0 < m₀ - a := sub_pos.2 ham
  let r₁ : ℝ → ℝ := fun m => (z₁ - a) / (m - a)
  have hr₁_gt : 1 < r₁ m₀ := (one_lt_div hma₀_pos).2 (by linarith)
  let r_mid : ℝ := (1 + r₁ m₀) / 2
  have hr_mid : 1 < r_mid := by dsimp [r_mid]; linarith
  have hr_mid_lt : r_mid < r₁ m₀ := by dsimp [r_mid]; linarith
  let R_hi : ℝ := r₁ m₀ + (z₀ - z₁) / (4 * (m₀ - a))
  have hr1_hi : r₁ m₀ < R_hi := by dsimp [R_hi]; linarith [div_pos (sub_pos.2 hz₁z₀) (by positivity : 0 < 4 * (m₀ - a))]
  have hz_Rhi_lt : a + (m₀ - a) * R_hi < z₀ := by
    have heq : a + (m₀ - a) * R_hi = z₁ + (z₀ - z₁) / 4 := by
      dsimp [R_hi, r₁]; field_simp [hma₀_pos.ne']; ring
    rw [heq]; linarith
  have hr₁_der : HasDerivAt r₁ (-(z₁ - a) / (m₀ - a) ^ 2) m₀ := by
    have hsub : HasDerivAt (fun m => m - a) 1 m₀ := by simpa using (hasDerivAt_id m₀).sub_const a
    refine ((hasDerivAt_const m₀ (z₁ - a)).div hsub hma₀_pos.ne').congr_deriv ?_; ring
  have hRhi_ca : ContinuousAt (fun m => a + (m - a) * R_hi) m₀ := by fun_prop
  have hs_all : ∀ᶠ m in 𝓝 m₀, a < m ∧ m < z₁ ∧ r₁ m ∈ Set.Icc r_mid R_hi ∧
      a + (m - a) * R_hi < z₀ := by
    have h1 := Ioo_mem_nhds ham hmz₁
    have h2 := hr₁_der.continuousAt.eventually (Icc_mem_nhds hr_mid_lt hr1_hi)
    have h3 := hRhi_ca.eventually (Iio_mem_nhds hz_Rhi_lt)
    filter_upwards [h1, h2, h3] with m hm1 hm2 hm3
    exact ⟨hm1.1, hm1.2, hm2, hm3⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1 hs_all
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  let s : Set ℝ := Set.Ioo (m₀ - δ') (m₀ + δ')
  have hs : s ∈ 𝓝 m₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hs_sub : ∀ m ∈ Set.Icc (m₀ - δ') (m₀ + δ'),
      a < m ∧ m < z₁ ∧ r₁ m ∈ Set.Icc r_mid R_hi ∧ a + (m - a) * R_hi < z₀ := fun m hm => by
    apply hδ_sub; dsimp [δ'] at hm; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  let m_lo := m₀ - δ'
  let m_hi := m₀ + δ'
  have hm_lo_prop := hs_sub m_lo ⟨by linarith, by linarith⟩
  have hm_hi_prop := hs_sub m_hi ⟨by linarith, by linarith⟩
  have ham_lo : a < m_lo := hm_lo_prop.1
  have hma_lo_pos : 0 < m_lo - a := sub_pos.2 ham_lo
  have hm_lo_pos : 0 < m_lo := ib.ha_nn.trans_lt ham_lo
  have hr1m0_lt : a + (m_hi - a) * r₁ m₀ < z₀ :=
    lt_of_le_of_lt (by nlinarith [sub_pos.2 hm_hi_prop.1, hr1_hi]) hm_hi_prop.2.2.2
  let g : ℝ → ℝ → ℝ := fun m r => p (a + (m - a) * r) / vTilde lp σ_s a r m
  let g' : ℝ → ℝ → ℝ := fun m r =>
    (r * deriv p (a + (m - a) * r)) / vTilde lp σ_s a r m -
      p (a + (m - a) * r) * ZTilde lp σ_s a r m / ((m - a) * vTilde lp σ_s a r m ^ 3)
  have hg_cont : ContinuousOn (Function.uncurry g) (s ×ˢ Set.Icc r_mid R_hi) := by
    have hc_prod : ContinuousOn (fun q : ℝ × ℝ => (a + (q.1 - a) * q.2, q.1))
        (s ×ˢ Set.Icc r_mid R_hi) :=
      (continuousOn_const.add ((continuousOn_fst.sub continuousOn_const).mul continuousOn_snd)).prodMk
        continuousOn_fst
    have hv_prod : ContinuousOn (fun q : ℝ × ℝ => vTilde lp σ_s a q.2 q.1) (s ×ˢ Set.Icc r_mid R_hi) := by
      have hv_on : ContinuousOn (fun q : ℝ × ℝ => vBranch lp σ_s (a + (q.1 - a) * q.2) q.1)
          (s ×ˢ Set.Icc r_mid R_hi) := fun q hq => by
        have hqp := hs_sub q.1 ⟨hq.1.1.le, hq.1.2.le⟩
        have hmz : q.1 < a + (q.1 - a) * q.2 := by nlinarith [sub_pos.2 hqp.1, hr_mid.trans_le hq.2.1]
        have hzz₀ : a + (q.1 - a) * q.2 ≤ z₀ :=
          (by nlinarith [sub_pos.2 hqp.1, hq.2.2] : a + (q.1 - a) * q.2 ≤ a + (q.1 - a) * R_hi).trans hqp.2.2.2.le
        exact (ContinuousWithinAt.comp (t := Set.univ)
          (g := fun p : ℝ × ℝ => vBranch lp σ_s p.1 p.2)
          (f := fun q : ℝ × ℝ => (a + (q.1 - a) * q.2, q.1))
          (innerBranch_joint_contDiffAt ib hσs hqp.1 hmz hzz₀).2.1.continuousAt.continuousWithinAt
          (hc_prod q hq) (fun _ _ => Set.mem_univ _))
      exact hv_on.div (continuousOn_fst.sub continuousOn_const) fun q hq =>
        (sub_pos.2 (hs_sub q.1 ⟨hq.1.1.le, hq.1.2.le⟩).1).ne'
    have hp_on : ContinuousOn (fun q : ℝ × ℝ => p (a + (q.1 - a) * q.2)) (s ×ˢ Set.Icc r_mid R_hi) :=
      hp_cd.continuousOn.comp (continuousOn_const.add ((continuousOn_fst.sub continuousOn_const).mul continuousOn_snd))
        fun q hq => by
          have hqp := hs_sub q.1 ⟨hq.1.1.le, hq.1.2.le⟩
          have hq2_gt1 : 1 ≤ q.2 := (hr_mid.trans_le hq.2.1).le
          have hz_ge_q1 : q.1 ≤ a + (q.1 - a) * q.2 := by nlinarith [sub_pos.2 hqp.1, hq2_gt1]
          exact (ib.ha_nn.trans_lt hqp.1).trans_le hz_ge_q1
    exact hp_on.div hv_prod fun q hq => by
      have hqp := hs_sub q.1 ⟨hq.1.1.le, hq.1.2.le⟩
      have hzz₀ : a + (q.1 - a) * q.2 ≤ z₀ :=
        (by nlinarith [sub_pos.2 hqp.1, hq.2.2] : a + (q.1 - a) * q.2 ≤ a + (q.1 - a) * R_hi).trans hqp.2.2.2.le
      exact (vTilde_pos ib hσs hqp.1 (hr_mid.trans_le hq.2.1) hzz₀).ne'
  have hsub_eq : ∀ m ∈ s, ∫ z in m..z₁, p z / vBranch lp σ_s z m = ∫ r in (1 : ℝ)..(r₁ m), g m r := fun m hm => by
    have hmp := hs_sub m ⟨hm.1.le, hm.2.le⟩
    have hma_pos : 0 < m - a := sub_pos.2 hmp.1
    have heq_f : (fun r => g m r) = fun r => (m - a) * (p (a + (m - a) * r) /
        vBranch lp σ_s (a + (m - a) * r) m) := by
      ext r; dsimp [g, vTilde]; field_simp [hma_pos.ne']
    rw [heq_f, intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_add (f := fun z => p z / vBranch lp σ_s z m)
      (c := m - a) (d := a) hma_pos.ne' (a := 1) (b := r₁ m)
    have hcomp2 : (m - a) * ∫ r in (1 : ℝ)..(r₁ m), p ((m - a) * r + a) / vBranch lp σ_s ((m - a) * r + a) m =
        ∫ z in m..z₁, p z / vBranch lp σ_s z m := by
      rw [hcomp, smul_eq_mul, mul_one, sub_add_cancel]
      have h1 : (m - a) * r₁ m + a = z₁ := by dsimp [r₁]; field_simp [hma_pos.ne']; ring
      rw [h1, mul_inv_cancel_left₀ hma_pos.ne']
    rw [← hcomp2]
    refine congrArg ((m - a) * ·) (intervalIntegral.integral_congr fun r _ => by rw [add_comm a ((m - a) * r)])
  have hp_box_bd : ∃ M_p ≥ (0 : ℝ), ∃ M_p' ≥ (0 : ℝ), ∀ z ∈ Set.Icc m_lo z₀, |p z| ≤ M_p ∧ |deriv p z| ≤ M_p' := by
    have hsub_loi : Set.Icc m_lo z₀ ⊆ Set.Ioi 0 := fun z hz => hm_lo_pos.trans_le hz.1
    obtain ⟨M1, hM1⟩ := (isCompact_Icc.image_of_continuousOn
      (hp_cd.continuousOn.mono hsub_loi)).isBounded.subset_closedBall 0
    have hd_cont : ContinuousOn (deriv p) (Set.Icc m_lo z₀) :=
      ((hp_cd.deriv_of_isOpen (m := (0 : WithTop ℕ∞)) isOpen_Ioi (by simp)).continuousOn).mono hsub_loi
    obtain ⟨M2, hM2⟩ := (isCompact_Icc.image_of_continuousOn hd_cont).isBounded.subset_closedBall 0
    refine ⟨max M1 0, le_max_right _ _, max M2 0, le_max_right _ _, fun z hz =>
      ⟨(mem_closedBall_zero_iff.1 (hM1 ⟨z, hz, rfl⟩)).trans (le_max_left _ _),
       (mem_closedBall_zero_iff.1 (hM2 ⟨z, hz, rfl⟩)).trans (le_max_left _ _)⟩⟩
  obtain ⟨M_p, hMp_nn, M_p', hMp'_nn, hMp_bd⟩ := hp_box_bd
  obtain ⟨C_rhs, hCrhs_nn, hCrhs⟩ :=
    case2_inner_rhs_box ib hσs ham_lo (by dsimp [m_lo, m_hi]; linarith) hr₁_gt hr1m0_lt
  let v_c : ℝ := Real.sqrt (ib.c_F / 512) * Real.sqrt lp.σ
  have hv_c_pos : 0 < v_c := mul_pos (Real.sqrt_pos.2 (div_pos ib.hcF_pos (by norm_num))) (Real.sqrt_pos.2 lp.hσ_pos)
  let C_E_inv : ℝ := Real.exp ((ib.e / Real.sqrt (ib.c_F / 512)) * (2 + Real.sqrt 2 * max 0 (Real.log (r₁ m₀))))
  let C_dom : ℝ := (r₁ m₀ * M_p') / v_c + M_p * (C_E_inv * C_rhs) / ((m_lo - a) * v_c ^ 3)
  obtain ⟨hv_lo_fn, hbound_pt⟩ :=
    case2_inner_deriv_dom ib hσs ham_lo (by dsimp [m_lo, m_hi]; linarith) hr₁_gt hr1m0_lt hMp_nn hMp'_nn hMp_bd hCrhs_nn hCrhs
  have hdiff_pt : ∀ r ∈ Set.uIoc 1 (r₁ m₀), ∀ m ∈ s, HasDerivAt (fun y => g y r) (g' m r) m := by
    intro r hr m hm
    rw [Set.uIoc_of_le hr₁_gt.le] at hr
    have hmp := hs_sub m ⟨hm.1.le, hm.2.le⟩; have hma_pos := sub_pos.2 hmp.1
    let zr := a + (m - a) * r
    have hmz : m < zr := by have := mul_pos hma_pos (sub_pos.2 hr.1); dsimp [zr]; linarith [show a + (m - a) * r - m = (m - a) * (r - 1) by ring]
    have hzr_lt : zr < z₀ := by
      have h1 : zr ≤ a + (m_hi - a) * r₁ m₀ := by
        have hma_hi : m - a ≤ m_hi - a := by linarith [hm.2]
        have hr_nn : 0 ≤ r := (zero_lt_one.trans hr.1).le
        have hmahi_nn : 0 ≤ m_hi - a := by linarith [hma_lo_pos, hm.1, hm.2]
        dsimp [zr]; gcongr; exact hr.2
      exact h1.trans_lt hr1m0_lt
    have hp_at : DifferentiableAt ℝ p zr :=
      (hp_cd.contDiffAt (Ioi_mem_nhds ((ib.ha_nn.trans_lt hmp.1).trans hmz))).differentiableAt (by simp)
    have hzr_der : HasDerivAt (fun y => a + (y - a) * r) r m := by
      simpa using (hasDerivAt_const m a).fun_add (((hasDerivAt_id m).sub_const a).mul_const r)
    have hp_der : HasDerivAt (fun y => p (a + (y - a) * r)) (r * deriv p zr) m :=
      (hp_at.hasDerivAt.comp m hzr_der).congr_deriv (mul_comm _ r)
    have hinv := hasDerivAt_inv_vTilde_m ib hσs hmp.1 hr.1 hzr_lt
    have heq : (fun y => g y r) = fun y => p (a + (y - a) * r) * (1 / vTilde lp σ_s a r y) := by
      ext y; dsimp [g]; ring
    rw [heq]; refine (hp_der.fun_mul hinv).congr_deriv ?_; dsimp [g']; ring
  have hg_int_on : ∀ m ∈ s, IntervalIntegrable (g m) volume 1 (r₁ m₀) := fun m hm => by
    have hmp := hs_sub m ⟨hm.1.le, hm.2.le⟩; have hma_pos := sub_pos.2 hmp.1
    have hbound_g : IntervalIntegrable (fun r => (M_p / v_c) * (r - 1) ^ (-1 / 2 : ℝ)) volume 1 (r₁ m₀) := by
      have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume ((1 : ℝ) - 1) (r₁ m₀ - 1) := by
        rw [sub_self]; exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      simpa using (h0.comp_sub_right 1).const_mul (M_p / v_c)
    have hmeas_g : AEStronglyMeasurable (g m) (volume.restrict (Set.uIoc 1 (r₁ m₀))) := by
      rw [Set.uIoc_of_le hr₁_gt.le]
      have hcont_p : ContinuousOn (fun r => p (a + (m - a) * r)) (Set.Ioc 1 (r₁ m₀)) :=
        hp_cd.continuousOn.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          fun r hr => by
            have hle : m ≤ a + (m - a) * r := by
              have h1 := mul_pos hma_pos (sub_pos.2 hr.1)
              have h2 : m + (m - a) * (r - 1) = a + (m - a) * r := by ring
              linarith
            exact (ib.ha_nn.trans_lt hmp.1).trans_le hle
      have hm_hi_le : m - a ≤ m_hi - a := by linarith [hm.2]
      have hrm0_nn : 0 ≤ r₁ m₀ := (zero_lt_one.trans hr₁_gt).le
      have hmahi_nn : 0 ≤ m_hi - a := by linarith [hma_lo_pos, hm.1, hm.2]
      have hcont_v := (vTilde_continuousOn_r ib hσs hmp.1 hr₁_gt
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hm_hi_le hrm0_nn)).trans hr1m0_lt.le)).mono
          Set.Ioc_subset_Icc_self
      exact (hcont_p.div hcont_v fun r hr => (vTilde_pos ib hσs hmp.1 hr.1
        ((add_le_add le_rfl (mul_le_mul hm_hi_le hr.2 (zero_lt_one.trans hr.1).le hmahi_nn)).trans
          hr1m0_lt.le)).ne').aestronglyMeasurable
          measurableSet_Ioc
    refine hbound_g.mono_fun' hmeas_g ?_; rw [Set.uIoc_of_le hr₁_gt.le]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
    let zr := a + (m - a) * r
    have hmz : m < zr := by have := mul_pos hma_pos (sub_pos.2 hr.1); dsimp [zr]; linarith [show a + (m - a) * r - m = (m - a) * (r - 1) by ring]
    have hzr_lt : zr < z₀ := by
      have h1 : zr ≤ a + (m_hi - a) * r₁ m₀ := by
        have hma_hi : m - a ≤ m_hi - a := by linarith [hm.2]
        have hr_nn : 0 ≤ r := (zero_lt_one.trans hr.1).le
        have hmahi_nn : 0 ≤ m_hi - a := by linarith [hma_lo_pos, hm.1, hm.2]
        dsimp [zr]; gcongr; exact hr.2
      exact h1.trans_lt hr1m0_lt
    have hv_pos := vTilde_pos ib hσs hmp.1 hr.1 hzr_lt.le
    have hv_lo := hv_lo_fn m r ⟨hm.1.le, hm.2.le⟩ hr
    have hpow_m12 : (Real.sqrt (r - 1))⁻¹ = (r - 1) ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (sub_pos.2 hr.1).le]; norm_num
    have hm1 : m_lo < m := hm.1
    have hp_zr := (hMp_bd zr ⟨(hm1.trans hmz).le, hzr_lt.le⟩).1
    dsimp [g]; rw [abs_div, abs_of_pos hv_pos]
    calc |p zr| / vTilde lp σ_s a r m
        ≤ M_p / (v_c * Real.sqrt (r - 1)) :=
          div_le_div₀ hMp_nn hp_zr (mul_pos hv_c_pos (Real.sqrt_pos.2 (sub_pos.2 hr.1))) hv_lo
      _ = (M_p / v_c) * (r - 1) ^ (-1 / 2 : ℝ) := by rw [← hpow_m12]; ring
  have hg_int_ev : ∀ᶠ m in 𝓝 m₀, IntervalIntegrable (g m) volume 1 (r₁ m₀) :=
    Filter.eventually_of_mem hs hg_int_on
  have hmeas_g' : AEStronglyMeasurable (g' m₀) (volume.restrict (Set.uIoc 1 (r₁ m₀))) := by
    let s_seq : ℕ → ℝ := fun n => m₀ + δ' / ((n : ℝ) + 2)
    have hF_meas : ∀ n, AEStronglyMeasurable (fun r => slope (fun y => g y r) m₀ (s_seq n))
        (volume.restrict (Set.uIoc 1 (r₁ m₀))) := fun n => by
      have hm_n : s_seq n ∈ s := ⟨by linarith [div_pos hδ'_pos (by positivity : (0 : ℝ) < n + 2)],
        by have : δ' / ((n : ℝ) + 2) < δ' := div_lt_self hδ'_pos (by linarith); dsimp [s_seq]; linarith⟩
      have h1 := (hg_int_on (s_seq n) hm_n).1
      have h2 := (hg_int_on m₀ (mem_of_mem_nhds hs)).1
      rw [Set.uIoc_of_le hr₁_gt.le]
      exact ((h1.sub h2).div_const (s_seq n - m₀)).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun r => by simp only [slope_def_field, Pi.sub_apply])
    refine aestronglyMeasurable_of_tendsto_ae atTop hF_meas ?_
    refine (ae_restrict_mem measurableSet_uIoc).mono fun r hr => ?_
    have hs_lim : Tendsto s_seq atTop (𝓝[≠] m₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => δ' / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [s_seq] using (tendsto_const_nhds (x := m₀)).add h0
      · exact ne_of_gt (by dsimp [s_seq]; linarith [div_pos hδ'_pos (by positivity : (0 : ℝ) < n + 2)])
    exact (hasDerivAt_iff_tendsto_slope.1 (hdiff_pt r hr m₀ (mem_of_mem_nhds hs))).comp hs_lim
  have hbound_int : IntervalIntegrable (fun r => C_dom * (r - 1) ^ (-1 / 2 : ℝ)) volume 1 (r₁ m₀) := by
    have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume ((1 : ℝ) - 1) (r₁ m₀ - 1) := by
      rw [sub_self]; exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    simpa using (h0.comp_sub_right 1).const_mul C_dom
  have hbound : ∀ᵐ r ∂volume, r ∈ Set.uIoc 1 (r₁ m₀) → ∀ m ∈ s, ‖g' m r‖ ≤ C_dom * (r - 1) ^ (-1 / 2 : ℝ) :=
    Filter.Eventually.of_forall fun r hr m hm =>
      hbound_pt m ⟨hm.1.le, hm.2.le⟩ r (by rwa [Set.uIoc_of_le hr₁_gt.le] at hr)
  obtain ⟨hint_g', hder⟩ := hasDerivAt_integral_upper_moving hr₁_der hr_mid_lt hr1_hi hs
    (fun m hm => (hs_sub m ⟨hm.1.le, hm.2.le⟩).2.2.1) hg_int_ev hmeas_g' hbound_int hbound
    (Filter.Eventually.of_forall hdiff_pt) hg_cont
  refine ⟨hint_g', ?_⟩
  have hder' := hder.congr_of_eventuallyEq (Filter.eventually_of_mem hs hsub_eq)
  refine hder'.congr_deriv ?_
  have hrm0 : a + (m₀ - a) * r₁ m₀ = z₁ := by dsimp [r₁]; field_simp [hma₀_pos.ne']; ring
  have hterm : -(z₁ - a) / (m₀ - a) ^ 2 * g m₀ (r₁ m₀) =
      -((z₁ - a) * p z₁ / ((m₀ - a) * vBranch lp σ_s z₁ m₀)) := by
    dsimp [g, vTilde]; rw [hrm0]
    field_simp [hma₀_pos.ne', (vBranch_pos ib hσs ham hmz₁ hz₁z₀.le).ne']
  rw [hterm]; ring

lemma case2_weighted_T_hasDerivAt {lp : LienardParams} {a z₀ m₀ z₁ : ℝ}
    (ib : InnerBounds lp a z₀) (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ham : a < m₀) (hmz₁ : m₀ < z₁) (hz₁z₀ : z₁ < z₀)
    {p : ℝ → ℝ} (hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) p (Set.Ioi 0)) :
    let d_br (σ_s : ℝ) : ℝ :=
      -(z₁ - a) * p z₁ / vBranch lp σ_s z₁ m₀ +
      (∫ r in (1 : ℝ)..((z₁ - a) / (m₀ - a)),
        ((m₀ - a) * r * deriv p (a + (m₀ - a) * r)) / vTilde lp σ_s a r m₀ -
          p (a + (m₀ - a) * r) * ZTilde lp σ_s a r m₀ / vTilde lp σ_s a r m₀ ^ 3) +
      (m₀ - a) * ∫ z in z₁..z₀,
        -(p z * deriv (fun x => thetaBranch lp σ_s z x) m₀ / vBranch lp σ_s z m₀ ^ 3)
    HasDerivAt (fun m => ∫ z in m..z₀, p z * (1 / vPos lp z m + 1 / vNeg lp z m))
      ((d_br 1 + d_br (-1)) / (m₀ - a)) m₀ := by
  dsimp only
  have hma₀_pos : 0 < m₀ - a := sub_pos.2 ham
  have hbr : ∀ σ_s, σ_s = 1 ∨ σ_s = -1 →
      HasDerivAt (fun m => ∫ z in m..z₀, p z / vBranch lp σ_s z m)
        ((-(z₁ - a) * p z₁ / vBranch lp σ_s z₁ m₀ +
          (∫ r in (1 : ℝ)..((z₁ - a) / (m₀ - a)),
            ((m₀ - a) * r * deriv p (a + (m₀ - a) * r)) / vTilde lp σ_s a r m₀ -
              p (a + (m₀ - a) * r) * ZTilde lp σ_s a r m₀ / vTilde lp σ_s a r m₀ ^ 3) +
          (m₀ - a) * ∫ z in z₁..z₀,
            -(p z * deriv (fun x => thetaBranch lp σ_s z x) m₀ / vBranch lp σ_s z m₀ ^ 3)) / (m₀ - a)) m₀ := by
    intro σ_s hσs
    obtain ⟨_, hin⟩ := case2_inner_hasDerivAt ib hσs ham hmz₁ hz₁z₀ hp_cd
    obtain ⟨_, htl⟩ := case2_tail_hasDerivAt ib hσs he_bd ham hmz₁ hz₁z₀ hp_cd
    have hev : (fun m => ∫ z in m..z₀, p z / vBranch lp σ_s z m) =ᶠ[𝓝 m₀]
        fun m => (∫ z in m..z₁, p z / vBranch lp σ_s z m) + ∫ z in z₁..z₀, p z / vBranch lp σ_s z m := by
      filter_upwards [Ioo_mem_nhds ham hmz₁] with m hm
      have ham_m : a < m := hm.1
      have hmz₁_m : m < z₁ := hm.2
      have hm_pos : 0 < m := ib.ha_nn.trans_lt ham_m
      have hp_int1 : IntervalIntegrable (fun z => p z / vBranch lp σ_s z m) volume m z₁ := by
        have hbase := (innerTime_eq_integral ib hσs ham_m hmz₁_m hz₁z₀.le).1
        have hp_c : ContinuousOn p (Set.uIcc m z₁) := by
          rw [Set.uIcc_of_le hmz₁_m.le]
          exact hp_cd.continuousOn.mono fun z hz => hm_pos.trans_le hz.1
        simpa [div_eq_mul_inv, mul_comm] using hbase.continuousOn_mul hp_c
      have hp_int2 : IntervalIntegrable (fun z => p z / vBranch lp σ_s z m) volume z₁ z₀ := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hz₁z₀.le]
        have hp_c : ContinuousOn p (Set.Icc z₁ z₀) :=
          hp_cd.continuousOn.mono fun z hz => (hm_pos.trans hmz₁_m).trans_le hz.1
        have hv_c : ContinuousOn (fun z => vBranch lp σ_s z m) (Set.Icc z₁ z₀) :=
          (vBranch_continuousOn_z ib hσs ham_m le_rfl).mono
            fun z hz => ⟨hmz₁_m.trans_le hz.1, hz.2⟩
        exact (hp_c.div hv_c fun z hz =>
          (vBranch_pos ib hσs ham_m (hmz₁_m.trans_le hz.1) hz.2).ne').integrableOn_Icc
      exact (intervalIntegral.integral_add_adjacent_intervals hp_int1 hp_int2).symm
    refine (hin.add htl).congr_of_eventuallyEq hev |>.congr_deriv ?_
    have hint_mul : (∫ r in (1 : ℝ)..((z₁ - a) / (m₀ - a)),
        ((m₀ - a) * r * deriv p (a + (m₀ - a) * r)) / vTilde lp σ_s a r m₀ -
          p (a + (m₀ - a) * r) * ZTilde lp σ_s a r m₀ / vTilde lp σ_s a r m₀ ^ 3) / (m₀ - a) =
        ∫ r in (1 : ℝ)..((z₁ - a) / (m₀ - a)),
          (r * deriv p (a + (m₀ - a) * r)) / vTilde lp σ_s a r m₀ -
            p (a + (m₀ - a) * r) * ZTilde lp σ_s a r m₀ / ((m₀ - a) * vTilde lp σ_s a r m₀ ^ 3) := by
      rw [div_eq_mul_inv, mul_comm _ (m₀ - a)⁻¹, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      field_simp [hma₀_pos.ne']
    rw [add_div, add_div, hint_mul]
    have hmul_c : ((m₀ - a) * ∫ z in z₁..z₀,
        -(p z * deriv (fun x => thetaBranch lp σ_s z x) m₀ / vBranch lp σ_s z m₀ ^ 3)) / (m₀ - a) =
        ∫ z in z₁..z₀, -(p z * deriv (fun x => thetaBranch lp σ_s z x) m₀ / vBranch lp σ_s z m₀ ^ 3) := by
      field_simp [hma₀_pos.ne']
    rw [hmul_c]
    have h1 : -(z₁ - a) * p z₁ / vBranch lp σ_s z₁ m₀ / (m₀ - a) =
        -(z₁ - a) * p z₁ / ((m₀ - a) * vBranch lp σ_s z₁ m₀) := by
      rw [div_div, mul_comm (vBranch lp σ_s z₁ m₀) (m₀ - a)]
    rw [h1]; ring
  have hev_sum : (fun m => ∫ z in m..z₀, p z * (1 / vPos lp z m + 1 / vNeg lp z m)) =ᶠ[𝓝 m₀]
      fun m => (∫ z in m..z₀, p z / vBranch lp 1 z m) + (∫ z in m..z₀, p z / vBranch lp (-1) z m) := by
    filter_upwards [Ioo_mem_nhds ham (hmz₁.trans hz₁z₀)] with m hm
    have ham_m : a < m := hm.1
    have hmz₀_m : m < z₀ := hm.2
    have hm_pos : 0 < m := ib.ha_nn.trans_lt ham_m
    have h_int : ∀ σ_s, σ_s = 1 ∨ σ_s = -1 →
        IntervalIntegrable (fun z => p z / vBranch lp σ_s z m) volume m z₀ := fun σ_s hσs => by
      have hbase := (innerTime_eq_integral ib hσs ham_m hmz₀_m le_rfl).1
      have hp_c : ContinuousOn p (Set.uIcc m z₀) := by
        rw [Set.uIcc_of_le hmz₀_m.le]
        exact hp_cd.continuousOn.mono fun z hz => hm_pos.trans_le hz.1
      simpa [div_eq_mul_inv, mul_comm] using hbase.continuousOn_mul hp_c
    rw [← intervalIntegral.integral_add (h_int 1 (Or.inl rfl)) (h_int (-1) (Or.inr rfl))]
    refine intervalIntegral.integral_congr fun z _ => ?_
    dsimp [vPos, vNeg]; ring
  refine ((hbr 1 (Or.inl rfl)).add (hbr (-1) (Or.inr rfl))).congr_of_eventuallyEq hev_sum |>.congr_deriv ?_
  ring

/-! ## 4. Tail Derivative Bound and Undifferentiated `P₀`, `H₁`, `J` Estimates -/

noncomputable def P0_val (lp : LienardParams) (wr : WellRootData lp) (z₀ m : ℝ) : ℝ :=
  wr.L * T_int lp z₀ m (-1)

noncomputable def H1_val (lp : LienardParams) (wr : WellRootData lp) (z₀ m : ℝ) : ℝ :=
  T_int lp z₀ m 0 - P0_val lp wr z₀ m

noncomputable def J_val (lp : LienardParams) (wr : WellRootData lp) (z₀ m : ℝ) : ℝ :=
  T_int lp z₀ m 1 - wr.L * P0_val lp wr z₀ m

lemma case2_L_div_sigma_tendsto_zero (cs : Case2Seq) :
    Tendsto (fun n => (cs.wr n).L / (cs.lp n).σ) atTop (𝓝 0) ∧
    Tendsto (fun n => cs.a n ^ (cs.lp n).k / (cs.lp n).σ) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, (cs.wr n).L ≤ (cs.lp n).σ / 2) := by
  have h1 : Tendsto (fun n => (cs.wr n).L / (cs.lp n).σ) atTop (𝓝 0) := by
    have hd0 : Tendsto (fun n => 2 * |(cs.p n).d|) atTop (𝓝 0) := by
      simpa using cs.p_comps_tendsto.2.2.2.2.1.abs.const_mul (2 : ℝ)
    have hbd : ∀ᶠ n in atTop, 0 ≤ (cs.wr n).L / (cs.lp n).σ ∧
        (cs.wr n).L / (cs.lp n).σ ≤ 2 * |(cs.p n).d| := by
      filter_upwards [cs.a_pos_and_d_ne_ev] with n ⟨_, hd_ne, _, _⟩
      have hL_hi' : (cs.wr n).L ≤ 2 * (cs.lp n).σ * |(cs.p n).d| := ((cs.wr n).hL_hi hd_ne).le
      have hσ := (cs.lp n).hσ_pos
      refine ⟨div_nonneg (cs.wr n).hL_nonneg hσ.le, (div_le_iff₀ hσ).2 ?_⟩
      exact hL_hi'.trans_eq (by ring)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd0
      (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)
  have h2 : Tendsto (fun n => cs.a n ^ (cs.lp n).k / (cs.lp n).σ) atTop (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [cs.a_pos_and_d_ne_ev] with n ⟨_, _, hL_eq, _⟩
    rw [hL_eq]
  have h3 : ∀ᶠ n in atTop, (cs.wr n).L ≤ (cs.lp n).σ / 2 := by
    filter_upwards [h1 (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    have hle := (div_le_iff₀ (cs.lp n).hσ_pos).1 hn.le
    calc (cs.wr n).L ≤ (1 / 2 : ℝ) * (cs.lp n).σ := hle
      _ = (cs.lp n).σ / 2 := by ring
  exact ⟨h1, h2, h3⟩

lemma case2_tail_deriv_bound {lp : LienardParams} {σ_s a z₀ L m z₁ : ℝ} {p : ℝ → ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ha_pos : 0 < a) (hL_eq : L = a ^ lp.k) (hL_le : L ≤ lp.σ / 2)
    (ham : a < m) (hmz₁ : m < z₁) (hz₁z₀ : z₁ < z₀)
    (hz₁_eq : z₁ = a * (1 + Real.sqrt (m / a - 1)))
    (hε_le : m / a - 1 ≤ 1 / 4)
    (hp_bd : ∀ z ∈ Set.Icc z₁ z₀, |p z| ≤ 1)
    (hint : IntervalIntegrable (fun z => -(p z * deriv (fun x => thetaBranch lp σ_s z x) m /
      vBranch lp σ_s z m ^ 3)) volume z₁ z₀) :
    lp.δ * |(m - a) * ∫ z in z₁..z₀,
        -(p z * deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m ^ 3)| ≤
      (4 * 9 * Real.exp (1 / 4 : ℝ) * ib.C_F / (ib.c_F / 1024) ^ (3 / 2 : ℝ)) *
        (m / a - 1) ^ (7 / 8 : ℝ) := by
  set ε := m / a - 1
  have hε_pos : 0 < ε := by dsimp [ε]; rw [sub_pos, lt_div_iff₀ ha_pos, one_mul]; exact ham
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hma_eq : m - a = a * ε := by dsimp [ε]; field_simp [ha_pos.ne']
  have hz₁_sub : z₁ - a = a * Real.sqrt ε := by rw [hz₁_eq]; ring
  have hrt_le : Real.sqrt ε ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hε_le_rt : ε ≤ (1 / 2) * Real.sqrt ε := by
    calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
      _ ≤ (1 / 2) * Real.sqrt ε := mul_le_mul_of_nonneg_right hrt_le (Real.sqrt_nonneg _)
  have hz₁_2a : z₁ ≤ 2 * a := by nlinarith [hz₁_sub, hrt_le, ha_pos]
  have hm_2a : m ≤ 2 * a := hmz₁.le.trans hz₁_2a
  have hma_half : m - a ≤ (1 / 2) * (z₁ - a) := by rw [hma_eq, hz₁_sub]; nlinarith [ha_pos, hε_le_rt]
  have hFm_le : lp.F m ≤ 9 * ib.C_F * (m - a) * lp.δ ^ 2 := by
    have h1 := (ib.hF_bd m ⟨ham, (hmz₁.trans hz₁z₀).le⟩).2
    have hzk : m ^ lp.k ≤ 8 * L := by
      have hm_pos : 0 < m := ha_pos.trans ham
      have ha1 := Real.rpow_le_rpow hm_pos.le hm_2a lp.hk_pos.le
      rw [Real.mul_rpow two_pos.le ha_pos.le, ← hL_eq] at ha1
      have hk3 : (2 : ℝ) ^ lp.k ≤ 8 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two (ib.hk_hi.trans (by norm_num : (9 / 4 : ℝ) ≤ 3))).trans
          (by norm_num)
      exact ha1.trans (mul_le_mul_of_nonneg_right hk3 (hL_eq ▸ Real.rpow_nonneg ha_pos.le _))
    have hω2 : omega lp m ^ 2 ≤ 9 * lp.δ ^ 2 := by
      have hsq : omega lp m ^ 2 = lp.σ + m ^ lp.k := by
        dsimp [omega]; exact Real.sq_sqrt (add_nonneg lp.hσ_pos.le (Real.rpow_nonneg (ha_pos.trans ham).le _))
      rw [hsq, ← LienardParams.σ]; linarith [lp.hσ_pos]
    calc lp.F m ≤ ib.C_F * (m - a) * omega lp m ^ 2 := h1
      _ ≤ ib.C_F * (m - a) * (9 * lp.δ ^ 2) :=
          mul_le_mul_of_nonneg_left hω2 (mul_nonneg ib.hCF_pos.le hma_pos.le)
      _ = 9 * ib.C_F * (m - a) * lp.δ ^ 2 := by ring
  let c_tail_v : ℝ := Real.sqrt (ib.c_F / 1024)
  have hctv_pos : 0 < c_tail_v := Real.sqrt_pos.2 (div_pos ib.hcF_pos (by norm_num))
  have hc1024_3 : c_tail_v ^ 3 = (ib.c_F / 1024) ^ (3 / 2 : ℝ) := by
    dsimp [c_tail_v]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (_ ^ _) 3, ← Real.rpow_mul (div_pos ib.hcF_pos (by norm_num)).le]
    norm_num
  let C_num : ℝ := 9 * Real.exp (1 / 4 : ℝ) * ib.C_F / (ib.c_F / 1024) ^ (3 / 2 : ℝ)
  have := ib.hcF_pos; have := ib.hCF_pos; have := lp.hδ_pos
  have hCnum_nn : 0 ≤ C_num := by dsimp [C_num]; positivity
  have hpt : ∀ z ∈ Set.Icc z₁ z₀,
      ‖-(p z * deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m ^ 3)‖ ≤
        (C_num / lp.δ) * (m - a) ^ (3 / 4 : ℝ) * (z - a) ^ (-11 / 4 : ℝ) := fun z hz => by
    have hmz : m < z := hmz₁.trans_le hz.1
    have hza_ge : z₁ - a ≤ z - a := by linarith [hz.1]
    have hza_pos : 0 < z - a := by linarith [hz₁_sub, Real.sqrt_pos.2 hε_pos, ha_pos]
    have hzm_ge : (1 / 2 : ℝ) * (z - a) ≤ z - m := by linarith [hma_half, hza_ge]
    have hv_lo : c_tail_v * lp.δ * (z - a) ≤ vBranch lp σ_s z m := by
      have hvas := (vBranch_asymptotic ib hσs ham hmz hz.2).1
      have hω : lp.δ ≤ omega lp z := by
        have hsq : lp.σ ≤ lp.σ + z ^ lp.k := le_add_of_nonneg_right (Real.rpow_nonneg (ha_pos.trans (ham.trans hmz)).le lp.k)
        have := Real.sqrt_le_sqrt hsq
        rwa [LienardParams.σ, Real.sqrt_sq lp.hδ_pos.le] at this
      have hrt : Real.sqrt ((1 / 2) * (z - a) ^ 2) ≤ Real.sqrt ((z - m) * (z - a)) :=
        Real.sqrt_le_sqrt (by rw [show (1 / 2 : ℝ) * (z - a) ^ 2 = ((1 / 2) * (z - a)) * (z - a) by ring]; gcongr)
      have hrt2 : Real.sqrt (ib.c_F / 512) * Real.sqrt ((1 / 2) * (z - a) ^ 2) = c_tail_v * (z - a) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hza_pos.le, ← mul_assoc, ← Real.sqrt_mul (div_pos ib.hcF_pos (by norm_num)).le]
        congr 2; ring
      calc c_tail_v * lp.δ * (z - a) = c_tail_v * (z - a) * lp.δ := by ring
        _ = Real.sqrt (ib.c_F / 512) * Real.sqrt ((1 / 2) * (z - a) ^ 2) * lp.δ := by rw [hrt2]
        _ ≤ Real.sqrt (ib.c_F / 512) * Real.sqrt ((z - m) * (z - a)) * omega lp z := by gcongr
        _ ≤ vBranch lp σ_s z m := hvas
    have hv3_lo : (ib.c_F / 1024) ^ (3 / 2 : ℝ) * lp.δ ^ 3 * (z - a) ^ (3 : ℝ) ≤ vBranch lp σ_s z m ^ 3 := by
      have h1 := pow_le_pow_left₀ (by positivity) hv_lo 3
      rw [mul_pow, mul_pow, hc1024_3] at h1
      rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hth := (deriv_thetaBranch_z_wrt_m_eq_and_bound ib hσs he_bd ham hmz hz.2).2
    have hpz := hp_bd z ⟨hz.1, hz.2⟩
    have hv_pos := vBranch_pos ib hσs ham hmz hz.2
    have hrat_rpow : ((z - a) / (m - a)) ^ (1 / 4 : ℝ) = (z - a) ^ (1 / 4 : ℝ) * (m - a) ^ (-1 / 4 : ℝ) := by
      rw [Real.div_rpow hza_pos.le hma_pos.le, div_eq_mul_inv, ← Real.rpow_neg hma_pos.le,
        show -(1 / 4 : ℝ) = -1 / 4 by norm_num]
    have hm_alg : (m - a) * (m - a) ^ (-1 / 4 : ℝ) = (m - a) ^ (3 / 4 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (m - a)]
      rw [← Real.rpow_add hma_pos]; norm_num
    have hz_alg : (z - a) ^ (1 / 4 : ℝ) / (z - a) ^ (3 : ℝ) = (z - a) ^ (-11 / 4 : ℝ) := by
      rw [← Real.rpow_sub hza_pos]; norm_num
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_pos (pow_pos hv_pos 3)]
    calc |p z| * |deriv (fun x => thetaBranch lp σ_s z x) m| / vBranch lp σ_s z m ^ 3
        ≤ 1 * (Real.exp (1 / 4 : ℝ) * (9 * ib.C_F * (m - a) * lp.δ ^ 2) *
            ((z - a) ^ (1 / 4 : ℝ) * (m - a) ^ (-1 / 4 : ℝ))) /
            ((ib.c_F / 1024) ^ (3 / 2 : ℝ) * lp.δ ^ 3 * (z - a) ^ (3 : ℝ)) := by
          refine div_le_div₀ (by positivity) (mul_le_mul hpz ?_ (abs_nonneg _) zero_le_one) (by positivity) hv3_lo
          rw [← hrat_rpow]
          exact hth.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFm_le (Real.exp_pos _).le) (by positivity))
      _ = (C_num / lp.δ) * ((m - a) * (m - a) ^ (-1 / 4 : ℝ)) * ((z - a) ^ (1 / 4 : ℝ) / (z - a) ^ (3 : ℝ)) := by
          dsimp [C_num]; field_simp [lp.hδ_pos.ne']
      _ = (C_num / lp.δ) * (m - a) ^ (3 / 4 : ℝ) * (z - a) ^ (-11 / 4 : ℝ) := by rw [hm_alg, hz_alg]
  have hz1a_pos : 0 < z₁ - a := by rw [hz₁_sub]; exact mul_pos ha_pos (Real.sqrt_pos.2 hε_pos)
  have hint_bnd : IntervalIntegrable (fun z => (C_num / lp.δ) * (m - a) ^ (3 / 4 : ℝ) * (z - a) ^ (-11 / 4 : ℝ))
      volume z₁ z₀ := by
    have hcont : ContinuousOn (fun z : ℝ => (z - a) ^ (-11 / 4 : ℝ)) (Set.Icc z₁ z₀) :=
      (continuousOn_id.sub continuousOn_const).rpow_const fun z hz =>
        Or.inl (show (0 : ℝ) < z - a by have hz1 : z₁ ≤ z := hz.1; linarith [hz1, hz1a_pos]).ne'
    exact (hcont.const_mul _).intervalIntegrable_of_Icc hz₁z₀.le
  have hnorm_le : ‖∫ z in z₁..z₀, -(p z * deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m ^ 3)‖ ≤
      (C_num / lp.δ) * (m - a) ^ (3 / 4 : ℝ) * ∫ z in z₁..z₀, (z - a) ^ (-11 / 4 : ℝ) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun z => -(p z * deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m ^ 3)) hz₁z₀.le
    have h2 := intervalIntegral.integral_mono_on hz₁z₀.le hint.norm hint_bnd hpt
    rw [intervalIntegral.integral_const_mul] at h2
    exact h1.trans h2
  have hz_int : ∫ z in z₁..z₀, (z - a) ^ (-11 / 4 : ℝ) ≤ 4 * (z₁ - a) ^ (-7 / 4 : ℝ) := by
    have hsub : ∫ z in z₁..z₀, (z - a) ^ (-11 / 4 : ℝ) = ∫ t in (z₁ - a)..(z₀ - a), t ^ (-11 / 4 : ℝ) := by
      simpa using intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ (-11 / 4 : ℝ)) a (a := z₁) (b := z₀)
    have hIcc : 0 ∉ Set.uIcc (z₁ - a) (z₀ - a) := by
      rw [Set.uIcc_of_le (by linarith [hz₁z₀])]; intro h0; linarith [h0.1, hz1a_pos]
    have heval := integral_rpow (a := z₁ - a) (b := z₀ - a) (r := (-11 / 4 : ℝ)) (Or.inr ⟨by norm_num, hIcc⟩)
    rw [hsub, heval]
    have hexp : (-11 / 4 : ℝ) + 1 = -7 / 4 := by norm_num
    rw [hexp]
    have hnn : 0 ≤ (z₀ - a) ^ (-7 / 4 : ℝ) := Real.rpow_nonneg (by linarith [hz1a_pos, hz₁z₀]) _
    have hle : ((z₀ - a) ^ (-7 / 4 : ℝ) - (z₁ - a) ^ (-7 / 4 : ℝ)) / (-7 / 4 : ℝ) ≤
        (z₁ - a) ^ (-7 / 4 : ℝ) / (7 / 4 : ℝ) := by
      have : ((z₀ - a) ^ (-7 / 4 : ℝ) - (z₁ - a) ^ (-7 / 4 : ℝ)) / (-7 / 4 : ℝ) =
          (4 / 7 : ℝ) * (z₁ - a) ^ (-7 / 4 : ℝ) - (4 / 7 : ℝ) * (z₀ - a) ^ (-7 / 4 : ℝ) := by ring
      rw [this]; have h2 : (z₁ - a) ^ (-7 / 4 : ℝ) / (7 / 4 : ℝ) = (4 / 7 : ℝ) * (z₁ - a) ^ (-7 / 4 : ℝ) := by ring
      rw [h2]; linarith
    exact hle.trans (by
      have hpos1 : 0 ≤ (z₁ - a) ^ (-7 / 4 : ℝ) := Real.rpow_nonneg hz1a_pos.le _
      linarith [show (z₁ - a) ^ (-7 / 4 : ℝ) / (7 / 4 : ℝ) = (4 / 7 : ℝ) * (z₁ - a) ^ (-7 / 4 : ℝ) by ring])
  have hpows : (m - a) * (m - a) ^ (3 / 4 : ℝ) * (z₁ - a) ^ (-7 / 4 : ℝ) = ε ^ (7 / 8 : ℝ) := by
    have hm1 : (m - a) * (m - a) ^ (3 / 4 : ℝ) = (m - a) ^ (7 / 4 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (m - a)]
      rw [← Real.rpow_add hma_pos]; norm_num
    rw [hm1, show (-7 / 4 : ℝ) = -(7 / 4) by norm_num, Real.rpow_neg hz1a_pos.le,
      ← div_eq_mul_inv, ← Real.div_rpow hma_pos.le hz1a_pos.le,
      show (m - a) / (z₁ - a) = ε ^ (1 / 2 : ℝ) by
        rw [hma_eq, hz₁_sub, mul_div_mul_left _ _ ha_pos.ne', Real.sqrt_eq_rpow]
        conv_lhs => arg 1; rw [← Real.rpow_one ε]
        rw [← Real.rpow_sub hε_pos]; norm_num,
      ← Real.rpow_mul hε_pos.le]
    norm_num
  rw [Real.norm_eq_abs] at hnorm_le
  rw [abs_mul, abs_of_pos hma_pos]
  calc lp.δ * ((m - a) * |∫ z in z₁..z₀, -(p z * deriv (fun x => thetaBranch lp σ_s z x) m /
          vBranch lp σ_s z m ^ 3)|)
      ≤ lp.δ * ((m - a) * ((C_num / lp.δ) * (m - a) ^ (3 / 4 : ℝ) * ∫ z in z₁..z₀, (z - a) ^ (-11 / 4 : ℝ))) := by
        gcongr
    _ ≤ lp.δ * ((m - a) * ((C_num / lp.δ) * (m - a) ^ (3 / 4 : ℝ) * (4 * (z₁ - a) ^ (-7 / 4 : ℝ)))) := by
        gcongr
    _ = (4 * C_num) * ((m - a) * (m - a) ^ (3 / 4 : ℝ) * (z₁ - a) ^ (-7 / 4 : ℝ)) := by
        field_simp [lp.hδ_pos.ne']
    _ = (4 * 9 * Real.exp (1 / 4 : ℝ) * ib.C_F / (ib.c_F / 1024) ^ (3 / 2 : ℝ)) * ε ^ (7 / 8 : ℝ) := by
        rw [hpows]; dsimp [C_num]; ring

private lemma case2_P0_inner_le {lp : LienardParams} {wr : WellRootData lp}
    {σ_s a z₀ m : ℝ} (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ha_pos : 0 < a) (hL_eq : wr.L = a ^ lp.k) (hL_le : wr.L ≤ lp.σ / 2)
    (ham : a < m) (h2a_lt : 2 * a < z₀) (hε_lt : m / a - 1 ≤ 1 / 4) :
    let c_v := Real.sqrt (ib.c_F / 512)
    lp.δ * (wr.L * ∫ z in m..(2 * a), z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m) ≤
      (2 + Real.sqrt 2) / c_v * (1 + |Real.log (m / a - 1)|) := by
  dsimp only
  set c_v := Real.sqrt (ib.c_F / 512)
  set ε := m / a - 1
  have hc_v_pos : 0 < c_v := Real.sqrt_pos.2 (div_pos ib.hcF_pos (by norm_num))
  have hε_pos : 0 < ε := by dsimp [ε]; rw [sub_pos, lt_div_iff₀ ha_pos, one_mul]; exact ham
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hma_eq : m - a = a * ε := by dsimp [ε]; field_simp [ha_pos.ne']
  have hm_2a : m < 2 * a := by nlinarith [ha_pos, hma_eq, hε_lt]
  have hL_pos : 0 < wr.L := by rw [hL_eq]; exact Real.rpow_pos_of_pos ha_pos _
  have hε_inv_gt2 : 2 < ε⁻¹ := by rw [← one_div, lt_div_iff₀ hε_pos]; linarith
  have hi1 : IntervalIntegrable (fun z => z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m) volume m (2 * a) :=
    T_int_weight_integrable ib hσs ham hm_2a h2a_lt.le (-1)
  let φ : ℝ → ℝ := fun r => wr.L * (a + (m - a) * r) ^ (lp.k * ((-1 : ℤ) : ℝ)) / vTilde lp σ_s a r m
  have hφ_eq : lp.δ * (wr.L * ∫ z in m..(2 * a), z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m) =
      ∫ r in (1 : ℝ)..ε⁻¹, lp.δ * φ r := by
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun z => z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m)
      (c := m - a) (d := a) hma_pos.ne' (a := 1) (b := ε⁻¹)
    have hhi : (m - a) * ε⁻¹ + a = 2 * a := by
      rw [hma_eq, mul_assoc, mul_inv_cancel₀ hε_pos.ne', mul_one]; ring
    rw [mul_one, sub_add_cancel, hhi, smul_eq_mul] at hcomp
    have hcongr : ∫ r in (1 : ℝ)..ε⁻¹, lp.δ * φ r =
        lp.δ * (wr.L * ((m - a) * ∫ r in (1 : ℝ)..ε⁻¹,
          ((m - a) * r + a) ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s ((m - a) * r + a) m)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      dsimp [φ, vTilde]; rw [add_comm a ((m - a) * r)]; field_simp [hma_pos.ne']
    rw [hcongr, hcomp]; field_simp [hma_pos.ne']
  have hi_φ : IntervalIntegrable (fun r => lp.δ * φ r) volume 1 ε⁻¹ := by
    have hi_comp : IntervalIntegrable (fun r => (m - a) * ((a + (m - a) * r) ^ (lp.k * ((-1 : ℤ) : ℝ)) /
        vBranch lp σ_s (a + (m - a) * r) m)) volume 1 ε⁻¹ := by
      have hcomp := (hi1.comp_add_right a).comp_mul_left (c := m - a)
      have hhi : (2 * a - a) / (m - a) = ε⁻¹ := by
        rw [hma_eq, show 2 * a - a = a by ring, div_mul_eq_div_div, div_self ha_pos.ne', one_div]
      rw [div_self hma_pos.ne', hhi] at hcomp
      simpa [add_comm ((m - a) * _) a] using hcomp.const_mul (m - a)
    exact ((hi_comp.const_mul wr.L).const_mul lp.δ).congr fun r _ => by
      dsimp [φ, vTilde]; field_simp [hma_pos.ne']
  have hi_a := hi_φ.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
    (Set.mem_uIcc.2 (Or.inl ⟨by norm_num, hε_inv_gt2.le⟩)))
  have hi_b := hi_φ.mono_set (Set.uIcc_subset_uIcc
    (Set.mem_uIcc.2 (Or.inl ⟨by norm_num, hε_inv_gt2.le⟩)) Set.right_mem_uIcc)
  have hbd_φ : ∀ r ∈ Set.Ioc 1 ε⁻¹, lp.δ * φ r ≤ 1 / (c_v * Real.sqrt ((r - 1) * r)) := fun r hr => by
    have hr_pos : 0 < r := zero_lt_one.trans hr.1
    have hzr_ge : a ≤ a + (m - a) * r := by linarith [mul_pos hma_pos hr_pos]
    have hzr2a : a + (m - a) * r ≤ 2 * a := by
      calc a + (m - a) * r ≤ a + (m - a) * ε⁻¹ := by gcongr; exact hr.2
        _ = 2 * a := by rw [hma_eq, mul_assoc, mul_inv_cancel₀ hε_pos.ne', mul_one]; ring
    have hzr_z0 : a + (m - a) * r ≤ z₀ := hzr2a.trans h2a_lt.le
    have hv := (vTilde_case2_bounds ib hσs ha_pos hL_eq hL_le ham hr.1 hzr2a hzr_z0).1
    have hv_ok : c_v * lp.δ * Real.sqrt ((r - 1) * r) ≤ vTilde lp σ_s a r m := by simpa [c_v] using hv
    have hL_zr : wr.L * (a + (m - a) * r) ^ (lp.k * ((-1 : ℤ) : ℝ)) ≤ 1 := by
      have hzp : 0 < a + (m - a) * r := ha_pos.trans_le hzr_ge
      rw [Int.cast_neg, Int.cast_one, mul_neg_one, Real.rpow_neg hzp.le, ← div_eq_mul_inv, hL_eq,
        div_le_one (Real.rpow_pos_of_pos hzp _)]
      exact Real.rpow_le_rpow ha_pos.le hzr_ge lp.hk_pos.le
    have hden_pos : 0 < c_v * lp.δ * Real.sqrt ((r - 1) * r) :=
      mul_pos (mul_pos hc_v_pos lp.hδ_pos) (Real.sqrt_pos.2 (mul_pos (sub_pos.2 hr.1) hr_pos))
    dsimp [φ]; rw [mul_div_assoc', mul_comm lp.δ _]
    calc wr.L * (a + (m - a) * r) ^ (lp.k * ((-1 : ℤ) : ℝ)) * lp.δ / vTilde lp σ_s a r m
        ≤ (1 * lp.δ) / (c_v * lp.δ * Real.sqrt ((r - 1) * r)) :=
          div_le_div₀ (mul_nonneg zero_le_one lp.hδ_pos.le)
            (mul_le_mul_of_nonneg_right hL_zr lp.hδ_pos.le) hden_pos hv_ok
      _ = 1 / (c_v * Real.sqrt ((r - 1) * r)) := by field_simp [lp.hδ_pos.ne']
  have hint_A : ∫ r in (1 : ℝ)..2, lp.δ * φ r ≤ 2 / c_v := by
    have hi_dom : IntervalIntegrable (fun r : ℝ => (1 / c_v) * (r - 1) ^ (-1 / 2 : ℝ)) volume 1 2 := by
      have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume ((1 : ℝ) - 1) (2 - 1) := by
        rw [sub_self]; exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      simpa using (h0.comp_sub_right 1).const_mul (1 / c_v)
    have h_eq1 : ∫ r in (1 : ℝ)..2, lp.δ * φ r = ∫ r in Set.Ioc (1 : ℝ) 2, lp.δ * φ r :=
      intervalIntegral.integral_of_le (by norm_num)
    have h_eq2 : ∫ r in (1 : ℝ)..2, (1 / c_v) * (r - 1) ^ (-1 / 2 : ℝ) =
        ∫ r in Set.Ioc (1 : ℝ) 2, (1 / c_v) * (r - 1) ^ (-1 / 2 : ℝ) :=
      intervalIntegral.integral_of_le (by norm_num)
    rw [h_eq1]
    have hmono : ∫ r in Set.Ioc (1 : ℝ) 2, lp.δ * φ r ≤
        ∫ r in Set.Ioc (1 : ℝ) 2, (1 / c_v) * (r - 1) ^ (-1 / 2 : ℝ) := by
      refine setIntegral_mono_on hi_a.1 hi_dom.1 measurableSet_Ioc fun r hr => ?_
      have hbd1 := hbd_φ r ⟨hr.1, hr.2.trans hε_inv_gt2.le⟩
      have hr1_pos : 0 < r - 1 := sub_pos.2 hr.1
      have hrt : Real.sqrt (r - 1) ≤ Real.sqrt ((r - 1) * r) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_right hr1_pos.le hr.1.le)
      have hpow : (Real.sqrt (r - 1))⁻¹ = (r - 1) ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hr1_pos.le]; norm_num
      calc lp.δ * φ r ≤ 1 / (c_v * Real.sqrt ((r - 1) * r)) := hbd1
        _ ≤ 1 / (c_v * Real.sqrt (r - 1)) :=
            div_le_div_of_nonneg_left zero_le_one (mul_pos hc_v_pos (Real.sqrt_pos.2 hr1_pos))
              (mul_le_mul_of_nonneg_left hrt hc_v_pos.le)
        _ = (1 / c_v) * (r - 1) ^ (-1 / 2 : ℝ) := by rw [← hpow]; ring
    have heval : ∫ r in Set.Ioc (1 : ℝ) 2, (1 / c_v) * (r - 1) ^ (-1 / 2 : ℝ) = 2 / c_v := by
      rw [← h_eq2, intervalIntegral.integral_const_mul]
      have hsub : ∫ r in (1 : ℝ)..2, (r - 1) ^ (-1 / 2 : ℝ) = ∫ t in (0 : ℝ)..1, t ^ (-1 / 2 : ℝ) := by
        convert intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (1 : ℝ) (a := 1) (b := 2) using 2 <;> norm_num
      rw [hsub, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
      norm_num; ring
    exact hmono.trans_eq heval
  have hint_B : ∫ r in (2 : ℝ)..ε⁻¹, lp.δ * φ r ≤ (Real.sqrt 2 / c_v) * |Real.log ε| := by
    have hi_dom : IntervalIntegrable (fun r : ℝ => (Real.sqrt 2 / c_v) * r⁻¹) volume 2 ε⁻¹ := by
      have hcont : ContinuousOn (fun r : ℝ => (Real.sqrt 2 / c_v) * r⁻¹) (Set.Icc 2 ε⁻¹) :=
        continuousOn_const.mul (continuousOn_id.inv₀ fun r hr => (by linarith [hr.1] : r ≠ 0))
      exact hcont.intervalIntegrable_of_Icc hε_inv_gt2.le
    have h_eq1 : ∫ r in (2 : ℝ)..ε⁻¹, lp.δ * φ r = ∫ r in Set.Ioc (2 : ℝ) ε⁻¹, lp.δ * φ r :=
      intervalIntegral.integral_of_le hε_inv_gt2.le
    have h_eq2 : ∫ r in (2 : ℝ)..ε⁻¹, (Real.sqrt 2 / c_v) * r⁻¹ =
        ∫ r in Set.Ioc (2 : ℝ) ε⁻¹, (Real.sqrt 2 / c_v) * r⁻¹ :=
      intervalIntegral.integral_of_le hε_inv_gt2.le
    rw [h_eq1]
    have hmono : ∫ r in Set.Ioc (2 : ℝ) ε⁻¹, lp.δ * φ r ≤
        ∫ r in Set.Ioc (2 : ℝ) ε⁻¹, (Real.sqrt 2 / c_v) * r⁻¹ := by
      refine setIntegral_mono_on hi_b.1 hi_dom.1 measurableSet_Ioc fun r hr => ?_
      have hr1 : 1 < r := by linarith [hr.1]
      have hr_pos : 0 < r := zero_lt_one.trans hr1
      have hbd1 := hbd_φ r ⟨hr1, hr.2⟩
      have hrt : r / Real.sqrt 2 ≤ Real.sqrt ((r - 1) * r) := by
        have h1 : (r / Real.sqrt 2) ^ 2 ≤ (r - 1) * r := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; nlinarith [hr.1]
        rw [← Real.sqrt_sq (div_nonneg hr_pos.le (Real.sqrt_nonneg 2))]
        exact Real.sqrt_le_sqrt h1
      calc lp.δ * φ r ≤ 1 / (c_v * Real.sqrt ((r - 1) * r)) := hbd1
        _ ≤ 1 / (c_v * (r / Real.sqrt 2)) :=
            div_le_div_of_nonneg_left zero_le_one (mul_pos hc_v_pos (div_pos hr_pos (Real.sqrt_pos.2 (by norm_num))))
              (mul_le_mul_of_nonneg_left hrt hc_v_pos.le)
        _ = (Real.sqrt 2 / c_v) * r⁻¹ := by
            field_simp [hc_v_pos.ne', hr_pos.ne']
    have heval : ∫ r in Set.Ioc (2 : ℝ) ε⁻¹, (Real.sqrt 2 / c_v) * r⁻¹ =
        (Real.sqrt 2 / c_v) * Real.log (ε⁻¹ / 2) := by
      rw [← h_eq2, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by norm_num) (inv_pos.2 hε_pos)]
    have hlog_le : Real.log (ε⁻¹ / 2) ≤ |Real.log ε| := by
      calc Real.log (ε⁻¹ / 2) ≤ Real.log ε⁻¹ :=
            Real.log_le_log (div_pos (inv_pos.2 hε_pos) two_pos) (div_le_self (inv_pos.2 hε_pos).le one_le_two)
        _ = -Real.log ε := Real.log_inv ε
        _ ≤ |Real.log ε| := neg_le_abs _
    exact hmono.trans (heval ▸ mul_le_mul_of_nonneg_left hlog_le (by positivity))
  rw [hφ_eq, ← intervalIntegral.integral_add_adjacent_intervals hi_a hi_b]
  have h1 : (2 : ℝ) / c_v ≤ (2 + Real.sqrt 2) / c_v := by
    gcongr; linarith [Real.sqrt_nonneg 2]
  have h2 : Real.sqrt 2 / c_v ≤ (2 + Real.sqrt 2) / c_v := by gcongr; norm_num
  have habs_nn : 0 ≤ |Real.log ε| := abs_nonneg _
  linarith [hint_A, hint_B, mul_le_mul_of_nonneg_right h2 habs_nn,
    show (2 + Real.sqrt 2) / c_v * (1 + |Real.log ε|) = (2 + Real.sqrt 2) / c_v + (2 + Real.sqrt 2) / c_v * |Real.log ε| by ring]

private lemma case2_P0_outer_le {lp : LienardParams} {wr : WellRootData lp}
    {σ_s a z₀ m : ℝ} (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ha_pos : 0 < a) (hL_eq : wr.L = a ^ lp.k) (hk_lo : 7 / 4 ≤ lp.k)
    (ham : a < m) (h2a_lt : 2 * a < z₀) (hε_lt : m / a - 1 ≤ 1 / 4) :
    let c_v := Real.sqrt (ib.c_F / 512)
    lp.δ * (wr.L * ∫ z in (2 * a)..z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m) ≤
      2 * Real.sqrt 2 / c_v := by
  dsimp only
  set c_v := Real.sqrt (ib.c_F / 512)
  set ε := m / a - 1
  have hc_v_pos : 0 < c_v := Real.sqrt_pos.2 (div_pos ib.hcF_pos (by norm_num))
  have hma_eq : m - a = a * ε := by dsimp [ε]; field_simp [ha_pos.ne']
  have hm_2a : m < 2 * a := by nlinarith [ha_pos, hma_eq, hε_lt]
  have hm_z0 : m < z₀ := hm_2a.trans h2a_lt
  have hL_pos : 0 < wr.L := by rw [hL_eq]; exact Real.rpow_pos_of_pos ha_pos _
  have hi2 : IntervalIntegrable (fun z => z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m) volume (2 * a) z₀ :=
    (T_int_weight_integrable ib hσs ham hm_z0 le_rfl (-1)).mono_set
      (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hm_2a.le, h2a_lt.le⟩)) Set.right_mem_uIcc)
  let C_o := 2 * Real.sqrt 2 / c_v * wr.L
  have hCo_nn : 0 ≤ C_o := by positivity
  have hi_dom : IntervalIntegrable (fun z : ℝ => C_o * z ^ (-lp.k - 1)) volume (2 * a) z₀ := by
    have hcont : ContinuousOn (fun z : ℝ => C_o * z ^ (-lp.k - 1)) (Set.Icc (2 * a) z₀) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun z hz =>
        Or.inl (show (0 : ℝ) < z by have hz1 : 2 * a ≤ z := hz.1; linarith [hz1, ha_pos]).ne')
    exact hcont.intervalIntegrable_of_Icc h2a_lt.le
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have h_eq1 : ∫ z in (2 * a)..z₀, lp.δ * (wr.L * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m)) =
      ∫ z in Set.Ioc (2 * a) z₀, lp.δ * (wr.L * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m)) :=
    intervalIntegral.integral_of_le h2a_lt.le
  have h_eq2 : ∫ z in (2 * a)..z₀, C_o * z ^ (-lp.k - 1) = ∫ z in Set.Ioc (2 * a) z₀, C_o * z ^ (-lp.k - 1) :=
    intervalIntegral.integral_of_le h2a_lt.le
  rw [h_eq1]
  have hmono : ∫ z in Set.Ioc (2 * a) z₀, lp.δ * (wr.L * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m)) ≤
      ∫ z in Set.Ioc (2 * a) z₀, C_o * z ^ (-lp.k - 1) := by
    refine setIntegral_mono_on ((hi2.const_mul wr.L).const_mul lp.δ).1 hi_dom.1 measurableSet_Ioc fun z hz => ?_
    have hz_pos : 0 < z := by linarith [hz.1, ha_pos]
    have hmz : m < z := hm_2a.trans hz.1
    have hza : z / 2 ≤ z - a := by linarith [hz.1]
    have hzm : z / 4 ≤ z - m := by
      have hma_le : m - a ≤ a / 4 := by rw [hma_eq]; nlinarith [ha_pos, hε_lt]
      linarith [hz.1, hma_le]
    have hv_lo : (c_v / (2 * Real.sqrt 2)) * lp.δ * z ≤ vBranch lp σ_s z m := by
      have hvas := (vBranch_asymptotic ib hσs ham hmz hz.2).1
      have hω : lp.δ ≤ omega lp z := by
        have hsq : lp.σ ≤ lp.σ + z ^ lp.k := le_add_of_nonneg_right (Real.rpow_nonneg hz_pos.le lp.k)
        have := Real.sqrt_le_sqrt hsq
        rwa [LienardParams.σ, Real.sqrt_sq lp.hδ_pos.le] at this
      have hrt : z / (2 * Real.sqrt 2) ≤ Real.sqrt ((z - m) * (z - a)) := by
        have h1 : (z / (2 * Real.sqrt 2)) ^ 2 ≤ (z - m) * (z - a) := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num; nlinarith [hzm, hza, hz_pos]
        rw [← Real.sqrt_sq (div_nonneg hz_pos.le (by positivity))]
        exact Real.sqrt_le_sqrt h1
      calc (c_v / (2 * Real.sqrt 2)) * lp.δ * z = c_v * (z / (2 * Real.sqrt 2)) * lp.δ := by ring
        _ ≤ c_v * Real.sqrt ((z - m) * (z - a)) * omega lp z := by
            have := lp.hδ_pos; have := Real.sqrt_nonneg ((z - m) * (z - a)); gcongr
        _ ≤ vBranch lp σ_s z m := hvas
    have hpow_eq : z ^ (lp.k * ((-1 : ℤ) : ℝ)) / z = z ^ (-lp.k - 1) := by
      rw [Int.cast_neg, Int.cast_one, mul_neg_one]
      conv_lhs => rhs; rw [← Real.rpow_one z]
      rw [← Real.rpow_sub hz_pos]
    calc lp.δ * (wr.L * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m))
        = (lp.δ * wr.L * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp σ_s z m := by ring
      _ ≤ (lp.δ * wr.L * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / ((c_v / (2 * Real.sqrt 2)) * lp.δ * z) :=
          div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg lp.hδ_pos.le hL_pos.le) (Real.rpow_nonneg hz_pos.le _))
            (mul_pos (mul_pos (div_pos hc_v_pos (by positivity)) lp.hδ_pos) hz_pos) hv_lo
      _ = C_o * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / z) := by dsimp [C_o]; field_simp [lp.hδ_pos.ne']
      _ = C_o * z ^ (-lp.k - 1) := by rw [hpow_eq]
  have heval : ∫ z in Set.Ioc (2 * a) z₀, C_o * z ^ (-lp.k - 1) ≤ 2 * Real.sqrt 2 / c_v := by
    rw [← h_eq2, intervalIntegral.integral_const_mul]
    have hIcc : 0 ∉ Set.uIcc (2 * a) z₀ := by
      rw [Set.uIcc_of_le h2a_lt.le]; intro h0; linarith [h0.1, ha_pos]
    rw [integral_rpow (Or.inr ⟨by linarith [hk_lo], hIcc⟩)]
    have hexp : -lp.k - 1 + 1 = -lp.k := by ring
    rw [hexp]
    have hnn : 0 ≤ z₀ ^ (-lp.k) := Real.rpow_nonneg (by linarith [ha_pos, h2a_lt]) _
    have hle1 : (z₀ ^ (-lp.k) - (2 * a) ^ (-lp.k)) / (-lp.k) ≤ (2 * a) ^ (-lp.k) / lp.k := by
      rw [show (z₀ ^ (-lp.k) - (2 * a) ^ (-lp.k)) / (-lp.k) = (2 * a) ^ (-lp.k) / lp.k - z₀ ^ (-lp.k) / lp.k by ring]
      linarith [div_nonneg hnn lp.hk_pos.le]
    have hle2 : (2 * a) ^ (-lp.k) / lp.k ≤ (wr.L)⁻¹ := by
      rw [Real.rpow_neg (by linarith [ha_pos]), Real.mul_rpow two_pos.le ha_pos.le, ← hL_eq]
      have h2k : 1 ≤ (2 : ℝ) ^ lp.k := Real.one_le_rpow one_le_two lp.hk_pos.le
      have hk1 : 1 ≤ lp.k := by linarith
      calc ((2 : ℝ) ^ lp.k * wr.L)⁻¹ / lp.k = (wr.L)⁻¹ / ((2 : ℝ) ^ lp.k * lp.k) := by ring
        _ ≤ (wr.L)⁻¹ / (1 * 1) := div_le_div_of_nonneg_left (inv_nonneg.2 hL_pos.le) (mul_pos one_pos one_pos)
            (mul_le_mul h2k hk1 zero_le_one (by positivity))
        _ = (wr.L)⁻¹ := by norm_num
    calc C_o * ((z₀ ^ (-lp.k) - (2 * a) ^ (-lp.k)) / (-lp.k))
        ≤ C_o * (wr.L)⁻¹ := mul_le_mul_of_nonneg_left (hle1.trans hle2) hCo_nn
      _ = 2 * Real.sqrt 2 / c_v := by dsimp [C_o]; field_simp [hL_pos.ne']
  exact hmono.trans heval

private lemma case2_P0_branch_le {lp : LienardParams} {wr : WellRootData lp}
    {σ_s a z₀ m : ℝ} (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ha_pos : 0 < a) (hL_eq : wr.L = a ^ lp.k) (hL_le : wr.L ≤ lp.σ / 2)
    (hk_lo : 7 / 4 ≤ lp.k)
    (ham : a < m) (h2a_lt : 2 * a < z₀) (hε_lt : m / a - 1 ≤ 1 / 4) :
    let c_v := Real.sqrt (ib.c_F / 512)
    lp.δ * (wr.L * ∫ z in m..z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m) ≤
      ((2 + Real.sqrt 2) / c_v + 2 * Real.sqrt 2 / c_v) * (1 + |Real.log (m / a - 1)|) := by
  dsimp only
  set c_v := Real.sqrt (ib.c_F / 512)
  have hc_v_pos : 0 < c_v := Real.sqrt_pos.2 (div_pos ib.hcF_pos (by norm_num))
  have hma_eq : m - a = a * (m / a - 1) := by field_simp [ha_pos.ne']
  have hm_2a : m < 2 * a := by nlinarith [ha_pos, hma_eq, hε_lt]
  have hm_z0 : m < z₀ := hm_2a.trans h2a_lt
  have hi1 : IntervalIntegrable (fun z => z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m) volume m (2 * a) :=
    T_int_weight_integrable ib hσs ham hm_2a h2a_lt.le (-1)
  have hi2 : IntervalIntegrable (fun z => z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m) volume (2 * a) z₀ :=
    (T_int_weight_integrable ib hσs ham hm_z0 le_rfl (-1)).mono_set
      (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hm_2a.le, h2a_lt.le⟩)) Set.right_mem_uIcc)
  have hsplit : ∫ z in m..z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m =
      (∫ z in m..(2 * a), z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m) +
      (∫ z in (2 * a)..z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m) :=
    (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hpart1 := case2_P0_inner_le ib hσs ha_pos hL_eq hL_le ham h2a_lt hε_lt
  have hpart2 := case2_P0_outer_le ib hσs ha_pos hL_eq hk_lo ham h2a_lt hε_lt
  have h1 : 1 ≤ 1 + |Real.log (m / a - 1)| := le_add_of_nonneg_right (abs_nonneg _)
  have h2le : 2 * Real.sqrt 2 / c_v ≤ (2 * Real.sqrt 2 / c_v) * (1 + |Real.log (m / a - 1)|) :=
    le_mul_of_one_le_right (by positivity) h1
  rw [hsplit]
  linarith [hpart1, hpart2, h2le,
    show lp.δ * (wr.L * ((∫ z in m..(2 * a), z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m) +
        (∫ z in (2 * a)..z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m))) =
      lp.δ * (wr.L * ∫ z in m..(2 * a), z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m) +
      lp.δ * (wr.L * ∫ z in (2 * a)..z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp σ_s z m) by ring]

lemma case2_P0_bound (ctx : Case2Ctx) :
    ∃ C_P0 > (0 : ℝ), ∀ᶠ n in atTop,
      0 < (ctx.seq.lp n).δ * P0_val (ctx.seq.lp n) (ctx.seq.wr n) ctx.z₀ (ctx.seq.m n) ∧
      (ctx.seq.lp n).δ * P0_val (ctx.seq.lp n) (ctx.seq.wr n) ctx.z₀ (ctx.seq.m n) ≤
        C_P0 * (1 + |Real.log (ctx.seq.eps n)|) := by
  let cs := ctx.seq
  let c_v := Real.sqrt (ctx.c_F / 512)
  have hc_v_pos : 0 < c_v := Real.sqrt_pos.2 (div_pos ctx.hcF_pos (by norm_num))
  let C_P0 : ℝ := 2 * ((2 + Real.sqrt 2) / c_v + 2 * Real.sqrt 2 / c_v) + 1
  have hCP0_pos : 0 < C_P0 := by dsimp [C_P0]; positivity
  refine ⟨C_P0, hCP0_pos, ?_⟩
  obtain ⟨_, _, hL_le_ev⟩ := case2_L_div_sigma_tendsto_zero cs
  filter_upwards [cs.a_pos_and_d_ne_ev,
    cs.p_comps_tendsto.1 (Icc_mem_nhds (by norm_num : (7 / 4 : ℝ) < 2) (by norm_num : (2 : ℝ) < 9 / 4)),
    cs.eps_tendsto_zero (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    cs.a_tendsto_zero (Iio_mem_nhds (half_pos ctx.hz0_pos)), hL_le_ev] with
    n ⟨ha_pos, hd_ne, hL_eq, hε_pos⟩ hk_icc hε_lt ha_2 hL_le
  have ham : cs.a n < cs.m n := cs.hm_gt n
  have hmz₀ : cs.m n < ctx.z₀ := ctx.hm_z0 n
  have hP0_pos : 0 < (cs.lp n).δ * P0_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n) :=
    mul_pos (cs.lp n).hδ_pos (mul_pos (by rw [hL_eq]; exact Real.rpow_pos_of_pos ha_pos _)
      (T_int_pos (ctx.ib n) ham hmz₀ (-1)))
  have ha2' : cs.a n < ctx.z₀ / 2 := ha_2
  have h2a_lt : 2 * cs.a n < ctx.z₀ := by linarith [ha2']
  have hε_le' : cs.m n / cs.a n - 1 ≤ 1 / 4 := LT.lt.le hε_lt
  have hb1 := case2_P0_branch_le (ctx.ib n) (Or.inl rfl) ha_pos hL_eq hL_le hk_icc.1
    ham h2a_lt hε_le'
  have hb2 := case2_P0_branch_le (ctx.ib n) (Or.inr rfl) ha_pos hL_eq hL_le hk_icc.1
    ham h2a_lt hε_le'
  rw [ctx.hcF_eq n] at hb1 hb2
  have hsum : P0_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n) =
      (cs.wr n).L * (∫ z in (cs.m n)..ctx.z₀, z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) 1 z (cs.m n)) +
      (cs.wr n).L * (∫ z in (cs.m n)..ctx.z₀, z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) (-1) z (cs.m n)) := by
    dsimp [P0_val]; rw [T_int_eq_add (ctx.ib n) ham hmz₀ (-1)]; dsimp [vPos, vNeg]; ring
  refine ⟨hP0_pos, ?_⟩
  rw [hsum, mul_add]
  have hge0 : 0 ≤ 1 + |Real.log (cs.eps n)| := add_nonneg zero_le_one (abs_nonneg _)
  have hsum_le : (cs.lp n).δ * ((cs.wr n).L * ∫ z in (cs.m n)..ctx.z₀, z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) 1 z (cs.m n)) +
      (cs.lp n).δ * ((cs.wr n).L * ∫ z in (cs.m n)..ctx.z₀, z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) (-1) z (cs.m n)) ≤
      (2 * ((2 + Real.sqrt 2) / c_v + 2 * Real.sqrt 2 / c_v)) * (1 + |Real.log (cs.eps n)|) := by
    change _ ≤ ((2 + Real.sqrt 2) / c_v + 2 * Real.sqrt 2 / c_v) * (1 + |Real.log (cs.eps n)|) at hb1 hb2
    linarith [hb1, hb2]
  exact hsum_le.trans (mul_le_mul_of_nonneg_right (by dsimp [C_P0]; linarith) hge0)

private lemma case2_H1_ratio_atTop (ctx : Case2Ctx) :
    Tendsto (fun n => min ctx.z₀ ((ctx.seq.lp n).σ ^ (1 / (ctx.seq.lp n).k)) / (2 * ctx.seq.a n))
      atTop atTop := by
  let cs := ctx.seq
  obtain ⟨_, hak_sig0, _⟩ := case2_L_div_sigma_tendsto_zero cs
  have h1 : Tendsto (fun n => ctx.z₀ / (2 * cs.a n)) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    let B := max b 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [cs.a_pos_and_d_ne_ev,
      cs.a_tendsto_zero (Iio_mem_nhds (div_pos ctx.hz0_pos (mul_pos two_pos hB_pos)))] with
      n ⟨ha_pos, _, _, _⟩ ha_lt
    have h2 : 2 * cs.a n * B < ctx.z₀ := by
      have ha_lt' : cs.a n < ctx.z₀ / (2 * B) := ha_lt
      rw [lt_div_iff₀ (mul_pos two_pos hB_pos)] at ha_lt'
      linarith
    exact (le_max_left b 1).trans ((le_div_iff₀ (mul_pos two_pos ha_pos)).2 (by nlinarith [h2]))
  have h2 : Tendsto (fun n => (cs.lp n).σ ^ (1 / (cs.lp n).k) / (2 * cs.a n)) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    let B := max b 1
    have hB_ge1 : 1 ≤ B := le_max_right _ _
    have hthr_pos : 0 < (2 * B) ^ (-9 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    filter_upwards [cs.a_pos_and_d_ne_ev,
      cs.p_comps_tendsto.1 (Icc_mem_nhds (by norm_num : (7 / 4 : ℝ) < 2) (by norm_num : (2 : ℝ) < 9 / 4)),
      hak_sig0 (Iio_mem_nhds hthr_pos)] with n ⟨ha_pos, _, _, _⟩ hk_icc hrat_lt
    have h2B_gt1 : 1 ≤ 2 * B := by linarith
    have hk_le : (cs.lp n).k ≤ 9 / 4 := hk_icc.2
    have hpow_le : (2 * B) ^ (-9 / 4 : ℝ) ≤ (2 * B) ^ (-(cs.lp n).k) :=
      Real.rpow_le_rpow_of_exponent_le h2B_gt1 (by linarith [hk_le])
    have hrat2 : cs.a n ^ (cs.lp n).k / (cs.lp n).σ ≤ (2 * B) ^ (-(cs.lp n).k) :=
      (LT.lt.le hrat_lt).trans hpow_le
    have hk_pos := (cs.lp n).hk_pos
    have hinv_le : (2 * B) ^ (cs.lp n).k ≤ (cs.lp n).σ / cs.a n ^ (cs.lp n).k := by
      rw [Real.rpow_neg (by linarith), le_div_iff₀ (Real.rpow_pos_of_pos ha_pos _)] at *
      have h1' : cs.a n ^ (cs.lp n).k ≤ (cs.lp n).σ * ((2 * B) ^ (cs.lp n).k)⁻¹ := by
        calc cs.a n ^ (cs.lp n).k = (cs.a n ^ (cs.lp n).k / (cs.lp n).σ) * (cs.lp n).σ := by
              field_simp [(cs.lp n).hσ_pos.ne']
          _ ≤ ((2 * B) ^ (cs.lp n).k)⁻¹ * (cs.lp n).σ :=
              mul_le_mul_of_nonneg_right hrat2 (cs.lp n).hσ_pos.le
          _ = (cs.lp n).σ * ((2 * B) ^ (cs.lp n).k)⁻¹ := mul_comm _ _
      have hmul := mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * B) (cs.lp n).k)
      rwa [mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos (by linarith) _).ne', mul_one, mul_comm] at hmul
    have hpow_rpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos (by linarith) _).le hinv_le
      (one_div_pos.2 hk_pos).le
    rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hk_pos.ne', Real.rpow_one,
      Real.div_rpow (cs.lp n).hσ_pos.le (Real.rpow_nonneg ha_pos.le _),
      ← Real.rpow_mul ha_pos.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hpow_rpow
    have hdiv : B ≤ (cs.lp n).σ ^ (1 / (cs.lp n).k) / (2 * cs.a n) := by
      rw [le_div_iff₀ (mul_pos two_pos ha_pos)]
      calc B * (2 * cs.a n) = (2 * B) * cs.a n := by ring
        _ ≤ ((cs.lp n).σ ^ (1 / (cs.lp n).k) / cs.a n) * cs.a n := mul_le_mul_of_nonneg_right hpow_rpow ha_pos.le
        _ = (cs.lp n).σ ^ (1 / (cs.lp n).k) := div_mul_cancel₀ _ ha_pos.ne'
    exact (le_max_left b 1).trans hdiv
  rw [tendsto_atTop]
  intro b
  filter_upwards [h1.eventually (Ici_mem_atTop b), h2.eventually (Ici_mem_atTop b),
    cs.a_pos_and_d_ne_ev] with n hn1 hn2 ⟨ha_pos, _, _, _⟩
  change 0 < ctx.seq.a n at ha_pos
  change b ≤ ctx.z₀ / (2 * ctx.seq.a n) at hn1
  change b ≤ (ctx.seq.lp n).σ ^ (1 / (ctx.seq.lp n).k) / (2 * ctx.seq.a n) at hn2
  rw [← min_div_div_right (mul_pos two_pos ha_pos).le] at *
  exact le_min hn1 hn2

lemma case2_H1_tendsto_top (ctx : Case2Ctx) :
    Tendsto (fun n => (ctx.seq.lp n).δ * H1_val (ctx.seq.lp n) (ctx.seq.wr n) ctx.z₀ (ctx.seq.m n))
      atTop atTop := by
  let cs := ctx.seq
  let z_hi : ℕ → ℝ := fun n => min ctx.z₀ ((cs.lp n).σ ^ (1 / (cs.lp n).k))
  let C_den : ℝ := 2 * Real.sqrt (6 * ctx.C_F)
  have hCden_pos : 0 < C_den := by have := ctx.hCF_pos; dsimp [C_den]; positivity
  have hratio_top := case2_H1_ratio_atTop ctx
  have hlog_top : Tendsto (fun n => Real.log (z_hi n / (2 * cs.a n)) / C_den) atTop atTop :=
    (Real.tendsto_log_atTop.comp hratio_top).atTop_div_const hCden_pos
  refine tendsto_atTop_mono' _ ?_ hlog_top
  filter_upwards [cs.a_pos_and_d_ne_ev,
    cs.p_comps_tendsto.1 (Icc_mem_nhds (by norm_num : (7 / 4 : ℝ) < 2) (by norm_num : (2 : ℝ) < 9 / 4)),
    cs.eps_tendsto_zero (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hratio_top.eventually (Ioi_mem_atTop 2)] with
    n ⟨ha_pos, hd_ne, hL_eq, hε_pos⟩ hk_icc hε_lt hrat2
  let lp := cs.lp n
  let a := cs.a n
  let m := cs.m n
  have ham : a < m := cs.hm_gt n
  have hmz₀ : m < ctx.z₀ := ctx.hm_z0 n
  have hm_2a : m < 2 * a := by
    have hε_lt' : cs.eps n < 1 / 4 := hε_lt
    have hma_eq : m - a = a * cs.eps n := by dsimp [m, a, Case2Seq.eps]; field_simp [ha_pos.ne']
    nlinarith [ha_pos, hma_eq, hε_lt']
  have h2a_zhi : 2 * a < z_hi n := by
    have h1 := (lt_div_iff₀ (mul_pos two_pos ha_pos)).1 hrat2
    linarith [mul_pos two_pos ha_pos]
  have hzhi_le : z_hi n ≤ ctx.z₀ := min_le_left _ _
  have hzhi_sig : z_hi n ^ lp.k ≤ lp.σ := by
    have hle := min_le_right ctx.z₀ (lp.σ ^ (1 / lp.k))
    have hpos : 0 < z_hi n := (mul_pos two_pos ha_pos).trans h2a_zhi
    calc z_hi n ^ lp.k ≤ (lp.σ ^ (1 / lp.k)) ^ lp.k := Real.rpow_le_rpow hpos.le hle lp.hk_pos.le
      _ = lp.σ := by rw [← Real.rpow_mul lp.hσ_pos.le, one_div_mul_cancel lp.hk_pos.ne', Real.rpow_one]
  have hp_pos_integrable : ∀ σ_s, σ_s = 1 ∨ σ_s = -1 →
      IntervalIntegrable (fun z => (1 - (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp σ_s z m)
        volume m ctx.z₀ := fun σ_s hσs => by
    refine ((T_int_weight_integrable (ctx.ib n) hσs ham hmz₀ le_rfl 0).sub
      ((T_int_weight_integrable (ctx.ib n) hσs ham hmz₀ le_rfl (-1)).const_mul (cs.wr n).L)).congr
      fun z _ => ?_
    dsimp [lp]; simp [sub_div, mul_div_assoc]; ring
  have hneg_nn : 0 ≤ ∫ z in m..ctx.z₀, (1 - (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp (-1) z m := by
    rw [intervalIntegral.integral_of_le hmz₀.le]
    refine setIntegral_nonneg measurableSet_Ioc fun z hz => ?_
    have hz_pos : 0 < z := ha_pos.trans (ham.trans hz.1)
    have hL_le1 : (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ)) ≤ 1 := by
      rw [Int.cast_neg, Int.cast_one, mul_neg_one, Real.rpow_neg hz_pos.le, ← div_eq_mul_inv, hL_eq,
        div_le_one (Real.rpow_pos_of_pos hz_pos _)]
      exact Real.rpow_le_rpow ha_pos.le (ham.trans hz.1).le lp.hk_pos.le
    exact div_nonneg (sub_nonneg.2 hL_le1) (vBranch_pos (ctx.ib n) (Or.inr rfl) ham hz.1 hz.2).le
  have hH1_eq : H1_val lp (cs.wr n) ctx.z₀ m =
      (∫ z in m..ctx.z₀, (1 - (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp 1 z m) +
      (∫ z in m..ctx.z₀, (1 - (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp (-1) z m) := by
    dsimp [H1_val, P0_val]
    rw [T_int_eq_add (ctx.ib n) ham hmz₀ 0, T_int_eq_add (ctx.ib n) ham hmz₀ (-1)]
    have hsub1 : (∫ z in m..ctx.z₀, z ^ (lp.k * ((0 : ℤ) : ℝ)) / vBranch lp 1 z m) -
        (cs.wr n).L * (∫ z in m..ctx.z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp 1 z m) =
        ∫ z in m..ctx.z₀, (1 - (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp 1 z m := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (T_int_weight_integrable (ctx.ib n) (Or.inl rfl) ham hmz₀ le_rfl 0)
          ((T_int_weight_integrable (ctx.ib n) (Or.inl rfl) ham hmz₀ le_rfl (-1)).const_mul _)]
      refine intervalIntegral.integral_congr fun z _ => ?_
      dsimp [lp]; simp [sub_div, mul_div_assoc]; ring
    have hsub2 : (∫ z in m..ctx.z₀, z ^ (lp.k * ((0 : ℤ) : ℝ)) / vBranch lp (-1) z m) -
        (cs.wr n).L * (∫ z in m..ctx.z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp (-1) z m) =
        ∫ z in m..ctx.z₀, (1 - (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp (-1) z m := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (T_int_weight_integrable (ctx.ib n) (Or.inr rfl) ham hmz₀ le_rfl 0)
          ((T_int_weight_integrable (ctx.ib n) (Or.inr rfl) ham hmz₀ le_rfl (-1)).const_mul _)]
      refine intervalIntegral.integral_congr fun z _ => ?_
      dsimp [lp]; simp [sub_div, mul_div_assoc]; ring
    dsimp [vPos, vNeg]; linarith
  have hi_pos := hp_pos_integrable 1 (Or.inl rfl)
  have hi_12 : IntervalIntegrable (fun z => (1 - (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp 1 z m)
      volume m (z_hi n) :=
    hi_pos.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.2 (Or.inl ⟨(hm_2a.trans h2a_zhi).le, hzhi_le⟩)))
  have hi_23 : IntervalIntegrable (fun z => (1 - (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp 1 z m)
      volume (z_hi n) ctx.z₀ :=
    hi_pos.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨(hm_2a.trans h2a_zhi).le, hzhi_le⟩)) Set.right_mem_uIcc)
  have hi_1a : IntervalIntegrable (fun z => (1 - (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp 1 z m)
      volume m (2 * a) :=
    hi_12.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hm_2a.le, h2a_zhi.le⟩)))
  have hi_ab : IntervalIntegrable (fun z => (1 - (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp 1 z m)
      volume (2 * a) (z_hi n) :=
    hi_12.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hm_2a.le, h2a_zhi.le⟩)) Set.right_mem_uIcc)
  have hpiece_nn : ∀ {x y : ℝ}, m ≤ x → x ≤ y → y ≤ ctx.z₀ →
      0 ≤ ∫ z in x..y, (1 - (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp 1 z m := fun hmx hxy hyz => by
    rw [intervalIntegral.integral_of_le hxy]
    refine setIntegral_nonneg measurableSet_Ioc fun z hz => ?_
    have hz_pos : 0 < z := ha_pos.trans (ham.trans (hmx.trans_lt hz.1))
    have hL_le1 : (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ)) ≤ 1 := by
      rw [Int.cast_neg, Int.cast_one, mul_neg_one, Real.rpow_neg hz_pos.le, ← div_eq_mul_inv, hL_eq,
        div_le_one (Real.rpow_pos_of_pos hz_pos _)]
      exact Real.rpow_le_rpow ha_pos.le (ham.trans (hmx.trans_lt hz.1)).le lp.hk_pos.le
    exact div_nonneg (sub_nonneg.2 hL_le1) (vBranch_pos (ctx.ib n) (Or.inl rfl) ham (hmx.trans_lt hz.1) (hz.2.trans hyz)).le
  have hH1_ge : ∫ z in (2 * a)..(z_hi n), (1 - (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp 1 z m ≤
      H1_val lp (cs.wr n) ctx.z₀ m := by
    rw [hH1_eq, ← intervalIntegral.integral_add_adjacent_intervals hi_12 hi_23,
      ← intervalIntegral.integral_add_adjacent_intervals hi_1a hi_ab]
    linarith [hneg_nn, hpiece_nn le_rfl hm_2a.le (h2a_zhi.le.trans hzhi_le),
      hpiece_nn (hm_2a.trans h2a_zhi).le hzhi_le le_rfl]
  have hlog_piece : Real.log (z_hi n / (2 * a)) / C_den ≤
      lp.δ * ∫ z in (2 * a)..(z_hi n), (1 - (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp 1 z m := by
    let c_lo := 1 / (C_den * lp.δ)
    have hi_dom : IntervalIntegrable (fun z : ℝ => c_lo * z⁻¹) volume (2 * a) (z_hi n) := by
      have hcont : ContinuousOn (fun z : ℝ => c_lo * z⁻¹) (Set.Icc (2 * a) (z_hi n)) :=
        continuousOn_const.mul (continuousOn_id.inv₀ fun z hz => (by linarith [hz.1, ha_pos] : z ≠ 0))
      exact hcont.intervalIntegrable_of_Icc h2a_zhi.le
    have hle_int : ∫ z in (2 * a)..(z_hi n), c_lo * z⁻¹ ≤
        ∫ z in (2 * a)..(z_hi n), (1 - (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp 1 z m := by
      rw [intervalIntegral.integral_of_le h2a_zhi.le, intervalIntegral.integral_of_le h2a_zhi.le]
      refine setIntegral_mono_on hi_dom.1 hi_ab.1 measurableSet_Ioc fun z hz => ?_
      have hz_pos : 0 < z := by linarith [hz.1, ha_pos]
      have hmz : m < z := hm_2a.trans hz.1
      have hnum : 1 / 2 ≤ 1 - (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ)) := by
        rw [Int.cast_neg, Int.cast_one, mul_neg_one, Real.rpow_neg hz_pos.le, ← div_eq_mul_inv, hL_eq,
          ← Real.div_rpow ha_pos.le hz_pos.le]
        have h1 : (a / z) ^ lp.k ≤ (1 / 2 : ℝ) ^ lp.k :=
          Real.rpow_le_rpow (by positivity) (by rw [div_le_iff₀ hz_pos]; linarith [hz.1]) lp.hk_pos.le
        have h2 : (1 / 2 : ℝ) ^ lp.k ≤ (1 / 2 : ℝ) := by
          have hk1 : (1 : ℝ) ≤ lp.k := by linarith [show (7 / 4 : ℝ) ≤ lp.k from hk_icc.1]
          simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hk1
        linarith
      have hv_hi : vBranch lp 1 z m ≤ Real.sqrt (6 * ctx.C_F) * lp.δ * z := by
        have hvas := (vBranch_asymptotic (ctx.ib n) (Or.inl rfl) ham hmz (hz.2.trans hzhi_le)).2
        rw [ctx.hCF_eq n] at hvas
        have hzk : z ^ lp.k ≤ lp.σ := (Real.rpow_le_rpow hz_pos.le hz.2 lp.hk_pos.le).trans hzhi_sig
        have hω : omega lp z ≤ Real.sqrt 2 * lp.δ := by
          calc omega lp z = Real.sqrt (lp.σ + z ^ lp.k) := rfl
            _ ≤ Real.sqrt (2 * lp.σ) := Real.sqrt_le_sqrt (by linarith)
            _ = Real.sqrt 2 * lp.δ := by
                rw [Real.sqrt_mul two_pos.le, LienardParams.σ, Real.sqrt_sq lp.hδ_pos.le]
        have hrt : Real.sqrt ((z - m) * (z - a)) ≤ z := by
          have h1 : (z - m) * (z - a) ≤ z ^ 2 := by
            have hzm : 0 ≤ z - m := sub_nonneg.2 hmz.le
            have hza : 0 ≤ z - a := sub_nonneg.2 (ham.trans hmz).le
            nlinarith [ha_pos, ham]
          calc Real.sqrt ((z - m) * (z - a)) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt h1
            _ = z := Real.sqrt_sq hz_pos.le
        calc vBranch lp 1 z m ≤ Real.sqrt (3 * ctx.C_F) * Real.sqrt ((z - m) * (z - a)) * omega lp z := hvas
          _ ≤ Real.sqrt (3 * ctx.C_F) * z * (Real.sqrt 2 * lp.δ) := by
              have hω_nn : 0 ≤ omega lp z := Real.sqrt_nonneg _
              have := Real.sqrt_nonneg (3 * ctx.C_F)
              gcongr
          _ = Real.sqrt (6 * ctx.C_F) * lp.δ * z := by
              have h6 : Real.sqrt (3 * ctx.C_F) * Real.sqrt 2 = Real.sqrt (6 * ctx.C_F) := by
                rw [← Real.sqrt_mul (by linarith [ctx.hCF_pos])]; ring_nf
              rw [← h6]; ring
      have hv_pos := vBranch_pos (ctx.ib n) (Or.inl rfl) ham hmz (hz.2.trans hzhi_le)
      calc c_lo * z⁻¹ = (1 / 2) / (Real.sqrt (6 * ctx.C_F) * lp.δ * z) := by
            dsimp [c_lo, C_den]; field_simp [hz_pos.ne', lp.hδ_pos.ne']
        _ ≤ (1 - (cs.wr n).L * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp 1 z m :=
            div_le_div₀ (le_trans (by norm_num) hnum) hnum hv_pos hv_hi
    have heval : ∫ z in (2 * a)..(z_hi n), c_lo * z⁻¹ = Real.log (z_hi n / (2 * a)) / (C_den * lp.δ) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (mul_pos two_pos ha_pos) ((mul_pos two_pos ha_pos).trans h2a_zhi)]
      dsimp [c_lo]; change 1 / (C_den * lp.δ) * Real.log (z_hi n / (2 * a)) = Real.log (z_hi n / (2 * a)) / (C_den * lp.δ); ring
    calc Real.log (z_hi n / (2 * a)) / C_den
        = lp.δ * (Real.log (z_hi n / (2 * a)) / (C_den * lp.δ)) := by field_simp [lp.hδ_pos.ne']
      _ = lp.δ * ∫ z in (2 * a)..(z_hi n), c_lo * z⁻¹ := by rw [heval]
      _ ≤ lp.δ * ∫ z in (2 * a)..(z_hi n), _ := mul_le_mul_of_nonneg_left hle_int lp.hδ_pos.le
  exact hlog_piece.trans (mul_le_mul_of_nonneg_left hH1_ge lp.hδ_pos.le)

private lemma case2_J_num_inner {lp : LienardParams} {wr : WellRootData lp} {a z : ℝ}
    (ha_pos : 0 < a) (hL_eq : wr.L = a ^ lp.k) (hk_lo : 7 / 4 ≤ lp.k) (hk_hi : lp.k ≤ 9 / 4)
    (haz : a < z) (hz2a : z ≤ 2 * a) :
    z ^ lp.k - wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ)) ≤ 80 * a ^ (lp.k - 1) * (z - a) := by
  have hz_pos : 0 < z := ha_pos.trans haz
  have hdiff_id : z ^ lp.k - wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ)) =
      (z ^ (2 * lp.k) - a ^ (2 * lp.k)) / z ^ lp.k := by
    have h2a_pow : (a ^ lp.k) ^ 2 = a ^ (2 * lp.k) := by
      rw [← Real.rpow_natCast (a ^ lp.k) 2, ← Real.rpow_mul ha_pos.le,
        show lp.k * (2 : ℕ) = 2 * lp.k by norm_num; ring]
    have hz2_pow : (z ^ lp.k) ^ 2 = z ^ (2 * lp.k) := by
      rw [← Real.rpow_natCast (z ^ lp.k) 2, ← Real.rpow_mul hz_pos.le,
        show lp.k * (2 : ℕ) = 2 * lp.k by norm_num; ring]
    rw [Int.cast_neg, Int.cast_one, mul_neg_one, Real.rpow_neg hz_pos.le, hL_eq, h2a_pow, ← div_eq_mul_inv]
    field_simp [(Real.rpow_pos_of_pos hz_pos lp.k).ne']
    rw [hz2_pow]
  have hmvt : z ^ (2 * lp.k) - a ^ (2 * lp.k) ≤ 80 * a ^ (2 * lp.k - 1) * (z - a) := by
    have hcont : ContinuousOn (fun t : ℝ => t ^ (2 * lp.k)) (Set.Icc a z) :=
      continuousOn_id.rpow_const fun t ht => Or.inl (ha_pos.trans_le ht.1).ne'
    have hder : ∀ t ∈ Set.Ioo a z, HasDerivAt (fun t : ℝ => t ^ (2 * lp.k))
        (2 * lp.k * t ^ (2 * lp.k - 1)) t := fun t ht =>
      Real.hasDerivAt_rpow_const (p := 2 * lp.k) (Or.inl (ha_pos.trans ht.1).ne')
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (2 * lp.k))
      (fun t => 2 * lp.k * t ^ (2 * lp.k - 1)) haz hcont hder
    have hξ_pos : 0 < ξ := ha_pos.trans hξ.1
    have h2k_ge : 0 ≤ 2 * lp.k - 1 := by linarith [hk_lo]
    have h2k_le4 : 2 * lp.k - 1 ≤ 4 := by linarith [hk_hi]
    have hξ_pow : ξ ^ (2 * lp.k - 1) ≤ (2 * a) ^ (2 * lp.k - 1) :=
      Real.rpow_le_rpow hξ_pos.le (hξ.2.le.trans hz2a) h2k_ge
    have h2pow : (2 : ℝ) ^ (2 * lp.k - 1) ≤ 16 := by
      have := Real.rpow_le_rpow_of_exponent_le one_le_two h2k_le4
      norm_num at this; exact this
    have hslope : 2 * lp.k * ξ ^ (2 * lp.k - 1) ≤ 80 * a ^ (2 * lp.k - 1) := by
      calc 2 * lp.k * ξ ^ (2 * lp.k - 1)
          ≤ 2 * (9 / 4 : ℝ) * (2 * a) ^ (2 * lp.k - 1) :=
            mul_le_mul (by linarith [hk_hi]) hξ_pow (Real.rpow_nonneg hξ_pos.le _) (by norm_num)
        _ = 2 * (9 / 4 : ℝ) * ((2 : ℝ) ^ (2 * lp.k - 1) * a ^ (2 * lp.k - 1)) := by
            rw [Real.mul_rpow two_pos.le ha_pos.le]
        _ ≤ 2 * (9 / 4 : ℝ) * (16 * a ^ (2 * lp.k - 1)) := by gcongr
        _ ≤ 80 * a ^ (2 * lp.k - 1) := by linarith [Real.rpow_nonneg ha_pos.le (2 * lp.k - 1)]
    have heq2 : z ^ (2 * lp.k) - a ^ (2 * lp.k) = (2 * lp.k * ξ ^ (2 * lp.k - 1)) * (z - a) :=
      (div_eq_iff (sub_pos.2 haz).ne').1 hξ_eq.symm
    rw [heq2]; exact mul_le_mul_of_nonneg_right hslope (sub_pos.2 haz).le
  have hzk_ge : a ^ lp.k ≤ z ^ lp.k := Real.rpow_le_rpow ha_pos.le haz.le lp.hk_pos.le
  have hpow_div : a ^ (2 * lp.k - 1) / a ^ lp.k = a ^ (lp.k - 1) := by
    rw [← Real.rpow_sub ha_pos, show 2 * lp.k - 1 - lp.k = lp.k - 1 by ring]
  rw [hdiff_id]
  calc (z ^ (2 * lp.k) - a ^ (2 * lp.k)) / z ^ lp.k
      ≤ (80 * a ^ (2 * lp.k - 1) * (z - a)) / a ^ lp.k :=
        div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ha_pos.le _)) (sub_nonneg.2 haz.le))
          hmvt (Real.rpow_pos_of_pos ha_pos _) hzk_ge
    _ = 80 * (a ^ (2 * lp.k - 1) / a ^ lp.k) * (z - a) := by ring
    _ = 80 * a ^ (lp.k - 1) * (z - a) := by rw [hpow_div]

private lemma case2_J_inner_le {lp : LienardParams} {wr : WellRootData lp}
    {σ_s a z₀ m : ℝ} (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ha_pos : 0 < a) (hL_eq : wr.L = a ^ lp.k) (hk_lo : 7 / 4 ≤ lp.k) (hk_hi : lp.k ≤ 9 / 4)
    (ham : a < m) (h2a_lt : 2 * a < z₀) (hε_lt : m / a - 1 ≤ 1 / 4)
    (hak_sig : a ^ lp.k / lp.σ ≤ 1) (hδ_le1 : lp.δ ≤ 1) :
    let c_v := Real.sqrt (ib.c_F / 512)
    ∫ z in m..(2 * a), (z ^ lp.k - wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp σ_s z m ≤
      240 / c_v := by
  dsimp only
  set c_v := Real.sqrt (ib.c_F / 512)
  set ε := m / a - 1
  have hc_v_pos : 0 < c_v := Real.sqrt_pos.2 (div_pos ib.hcF_pos (by norm_num))
  have hε_pos : 0 < ε := by dsimp [ε]; rw [sub_pos, lt_div_iff₀ ha_pos, one_mul]; exact ham
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hma_eq : m - a = a * ε := by dsimp [ε]; field_simp [ha_pos.ne']
  have hm_2a : m < 2 * a := by nlinarith [ha_pos, hma_eq, hε_lt]
  have hm_z0 : m < z₀ := hm_2a.trans h2a_lt
  have hε_inv_gt1 : 1 < ε⁻¹ := by rw [← one_div, lt_div_iff₀ hε_pos]; linarith
  have hi1 : IntervalIntegrable
      (fun z => (z ^ lp.k - wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp σ_s z m) volume m (2 * a) :=
    ((T_int_weight_integrable ib hσs ham hm_2a h2a_lt.le 1).sub
      ((T_int_weight_integrable ib hσs ham hm_2a h2a_lt.le (-1)).const_mul (wr.L ^ 2))).congr
      fun z _ => by simp [sub_div, mul_div_assoc]
  let φ : ℝ → ℝ := fun r =>
    ((a + (m - a) * r) ^ lp.k - wr.L ^ 2 * (a + (m - a) * r) ^ (lp.k * ((-1 : ℤ) : ℝ))) /
      vTilde lp σ_s a r m
  have hφ_eq : ∫ z in m..(2 * a), (z ^ lp.k - wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp σ_s z m =
      ∫ r in (1 : ℝ)..ε⁻¹, φ r := by
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun z => (z ^ lp.k - wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp σ_s z m)
      (c := m - a) (d := a) hma_pos.ne' (a := 1) (b := ε⁻¹)
    have hhi : (m - a) * ε⁻¹ + a = 2 * a := by
      rw [hma_eq, mul_assoc, mul_inv_cancel₀ hε_pos.ne', mul_one]; ring
    rw [mul_one, sub_add_cancel, hhi, smul_eq_mul] at hcomp
    have hcongr : ∫ r in (1 : ℝ)..ε⁻¹, φ r =
        (m - a) * ∫ r in (1 : ℝ)..ε⁻¹,
          (((m - a) * r + a) ^ lp.k - wr.L ^ 2 * ((m - a) * r + a) ^ (lp.k * ((-1 : ℤ) : ℝ))) /
            vBranch lp σ_s ((m - a) * r + a) m := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      dsimp [φ, vTilde]; rw [add_comm a ((m - a) * r)]; field_simp [hma_pos.ne']
    rw [hcongr, hcomp]; field_simp [hma_pos.ne']
  have hi_φ : IntervalIntegrable φ volume 1 ε⁻¹ := by
    have hi_comp : IntervalIntegrable (fun r => (m - a) *
        (((a + (m - a) * r) ^ lp.k - wr.L ^ 2 * (a + (m - a) * r) ^ (lp.k * ((-1 : ℤ) : ℝ))) /
          vBranch lp σ_s (a + (m - a) * r) m)) volume 1 ε⁻¹ := by
      have hcomp := (hi1.comp_add_right a).comp_mul_left (c := m - a)
      have hhi : (2 * a - a) / (m - a) = ε⁻¹ := by
        rw [hma_eq, show 2 * a - a = a by ring, div_mul_eq_div_div, div_self ha_pos.ne', one_div]
      rw [div_self hma_pos.ne', hhi] at hcomp
      simpa [add_comm ((m - a) * _) a] using hcomp.const_mul (m - a)
    exact hi_comp.congr fun r _ => by dsimp [φ, vTilde]; field_simp [hma_pos.ne']
  let C_in := 80 * a ^ (lp.k - 1) * (m - a) / (c_v * lp.δ)
  have hCin_nn : 0 ≤ C_in := by
    have := Real.rpow_nonneg ha_pos.le (lp.k - 1)
    have := hc_v_pos; have := lp.hδ_pos; have := hma_pos
    dsimp [C_in]; positivity
  have hi_dom : IntervalIntegrable (fun r : ℝ => C_in * (1 + (r - 1) ^ (-1 / 2 : ℝ))) volume 1 ε⁻¹ := by
    have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume ((1 : ℝ) - 1) (ε⁻¹ - 1) := by
      rw [sub_self]; exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    simpa using (intervalIntegrable_const.add (h0.comp_sub_right 1)).const_mul C_in
  have hmono : ∫ r in (1 : ℝ)..ε⁻¹, φ r ≤ ∫ r in (1 : ℝ)..ε⁻¹, C_in * (1 + (r - 1) ^ (-1 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_of_le hε_inv_gt1.le, intervalIntegral.integral_of_le hε_inv_gt1.le]
    refine setIntegral_mono_on hi_φ.1 hi_dom.1 measurableSet_Ioc fun r hr => ?_
    let zr := a + (m - a) * r
    have hmz : m < zr := by nlinarith [hma_pos, hr.1]
    have hza : a < zr := ham.trans hmz
    have hzr2a : zr ≤ 2 * a := by
      calc zr = a + (m - a) * r := rfl
        _ ≤ a + (m - a) * ε⁻¹ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hr.2 hma_pos.le)
        _ = 2 * a := by rw [hma_eq, mul_assoc, mul_inv_cancel₀ hε_pos.ne', mul_one]; ring
    have hnum := case2_J_num_inner ha_pos hL_eq hk_lo hk_hi hza hzr2a
    have hvas := (vBranch_asymptotic ib hσs ham hmz (hzr2a.trans h2a_lt.le)).1
    have hω : lp.δ ≤ omega lp zr := by
      have hsq : lp.σ ≤ lp.σ + zr ^ lp.k :=
        le_add_of_nonneg_right (Real.rpow_nonneg (ha_pos.trans hza).le lp.k)
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [LienardParams.σ, Real.sqrt_sq lp.hδ_pos.le] at hrt
    have hv_lo : c_v * lp.δ * Real.sqrt ((r - 1) * r) ≤ vTilde lp σ_s a r m := by
      have hrt : Real.sqrt ((zr - m) * (zr - a)) / (m - a) = Real.sqrt ((r - 1) * r) := by
        rw [show (zr - m) * (zr - a) = (m - a) ^ 2 * ((r - 1) * r) by dsimp [zr]; ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hma_pos.le]; field_simp [hma_pos.ne']
      dsimp [vTilde, c_v]
      calc Real.sqrt (ib.c_F / 512) * lp.δ * Real.sqrt ((r - 1) * r)
          = (Real.sqrt (ib.c_F / 512) * Real.sqrt ((zr - m) * (zr - a)) * lp.δ) / (m - a) := by
            rw [← hrt]; ring
        _ ≤ (Real.sqrt (ib.c_F / 512) * Real.sqrt ((zr - m) * (zr - a)) * omega lp zr) / (m - a) := by
            have := Real.sqrt_nonneg (ib.c_F / 512)
            have := Real.sqrt_nonneg ((zr - m) * (zr - a))
            gcongr
        _ ≤ vBranch lp σ_s zr m / (m - a) := div_le_div_of_nonneg_right hvas hma_pos.le
    have hr_pos : 0 < r := zero_lt_one.trans hr.1
    have hr1_pos : 0 < r - 1 := sub_pos.2 hr.1
    have hden_pos : 0 < c_v * lp.δ * Real.sqrt ((r - 1) * r) :=
      mul_pos (mul_pos hc_v_pos lp.hδ_pos) (Real.sqrt_pos.2 (mul_pos hr1_pos hr_pos))
    have hrt_le : r / Real.sqrt ((r - 1) * r) ≤ 1 + (r - 1) ^ (-1 / 2 : ℝ) := by
      have hsq : r / Real.sqrt ((r - 1) * r) = Real.sqrt (r / (r - 1)) := by
        rw [Real.sqrt_div hr_pos.le, Real.sqrt_mul hr1_pos.le]
        have : r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr_pos.le).symm
        conv_lhs => arg 1; rw [this]
        field_simp [(Real.sqrt_pos.2 hr_pos).ne']
      have hsum_rt : Real.sqrt (r / (r - 1)) ≤ 1 + (r - 1) ^ (-1 / 2 : ℝ) := by
        have hid : r / (r - 1) = 1 + (r - 1)⁻¹ := by field_simp [hr1_pos.ne']; ring
        have hsqrt_add : Real.sqrt (1 + (r - 1)⁻¹) ≤ Real.sqrt 1 + Real.sqrt (r - 1)⁻¹ := by
          rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
          exact Real.sqrt_le_sqrt (by
            rw [add_sq, Real.sq_sqrt zero_le_one, Real.sq_sqrt (inv_nonneg.2 hr1_pos.le)]
            linarith [mul_nonneg (Real.sqrt_nonneg (1 : ℝ)) (Real.sqrt_nonneg (r - 1)⁻¹)])
        have hr1_pow : Real.sqrt (r - 1)⁻¹ = (r - 1) ^ (-1 / 2 : ℝ) := by
          rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hr1_pos.le]; norm_num
        calc Real.sqrt (r / (r - 1)) = Real.sqrt (1 + (r - 1)⁻¹) := by rw [hid]
          _ ≤ Real.sqrt 1 + Real.sqrt (r - 1)⁻¹ := hsqrt_add
          _ = 1 + (r - 1) ^ (-1 / 2 : ℝ) := by rw [Real.sqrt_one, hr1_pow]
      exact hsq.symm ▸ hsum_rt
    have hzra_eq : zr - a = (m - a) * r := by dsimp [zr]; ring
    dsimp [φ]
    calc (zr ^ lp.k - wr.L ^ 2 * zr ^ (lp.k * ((-1 : ℤ) : ℝ))) / vTilde lp σ_s a r m
        ≤ (80 * a ^ (lp.k - 1) * ((m - a) * r)) / (c_v * lp.δ * Real.sqrt ((r - 1) * r)) := by
          have := Real.rpow_nonneg ha_pos.le (lp.k - 1); have := hma_pos.le
          exact div_le_div₀ (by positivity) (hzra_eq ▸ hnum) hden_pos hv_lo
      _ = C_in * (r / Real.sqrt ((r - 1) * r)) := by dsimp [C_in]; ring
      _ ≤ C_in * (1 + (r - 1) ^ (-1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hrt_le hCin_nn
  have hint_eval : ∫ r in (1 : ℝ)..ε⁻¹, C_in * (1 + (r - 1) ^ (-1 / 2 : ℝ)) ≤ 240 / c_v := by
    have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume ((1 : ℝ) - 1) (ε⁻¹ - 1) := by
      rw [sub_self]; exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h0' : IntervalIntegrable (fun r : ℝ => (r - 1) ^ (-1 / 2 : ℝ)) volume 1 ε⁻¹ := by
      simpa using h0.comp_sub_right 1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const h0',
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hsub : ∫ x in (1 : ℝ)..ε⁻¹, (x - 1) ^ (-1 / 2 : ℝ) = ∫ t in (0 : ℝ)..(ε⁻¹ - 1), t ^ (-1 / 2 : ℝ) := by
      simpa using intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (1 : ℝ) (a := 1) (b := ε⁻¹)
    rw [hsub, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
    norm_num
    have hrt1 : (ε⁻¹ - 1) ^ (1 / 2 : ℝ) ≤ ε⁻¹ := by
      have h4 : 4 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε_pos]; linarith
      have h1 : (ε⁻¹ - 1) ^ (1 / 2 : ℝ) ≤ (ε⁻¹ - 1) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h1; linarith
    have hsum_le : ε⁻¹ - 1 + 2 * (ε⁻¹ - 1) ^ (1 / 2 : ℝ) ≤ 3 * ε⁻¹ := by linarith
    have hCin_eq : C_in * (3 * ε⁻¹) = (240 / c_v) * ((a ^ lp.k / lp.σ) * lp.δ) := by
      dsimp [C_in]
      have hak : a ^ (lp.k - 1) * a = a ^ lp.k := by
        conv_lhs => rhs; rw [← Real.rpow_one a]
        rw [← Real.rpow_add ha_pos]; ring_nf
      rw [hma_eq, show 80 * a ^ (lp.k - 1) * (a * ε) / (c_v * lp.δ) * (3 * ε⁻¹) =
          (240 / c_v) * ((a ^ (lp.k - 1) * a) / lp.δ) * (ε * ε⁻¹) by ring, hak,
        mul_inv_cancel₀ hε_pos.ne', mul_one, LienardParams.σ]
      field_simp [lp.hδ_pos.ne', hc_v_pos.ne']
    calc C_in * (ε⁻¹ - 1 + (ε⁻¹ - 1) ^ (1 / 2 : ℝ) / (1 / 2))
        = C_in * (ε⁻¹ - 1 + 2 * (ε⁻¹ - 1) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ C_in * (3 * ε⁻¹) := mul_le_mul_of_nonneg_left hsum_le hCin_nn
      _ = (240 / c_v) * ((a ^ lp.k / lp.σ) * lp.δ) := hCin_eq
      _ ≤ (240 / c_v) * (1 * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul hak_sig hδ_le1 lp.hδ_pos.le zero_le_one) (by positivity)
      _ = 240 / c_v := by ring
  rw [hφ_eq]; exact hmono.trans hint_eval

private lemma case2_J_outer_le {lp : LienardParams} {wr : WellRootData lp}
    {σ_s a z₀ m : ℝ} (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ha_pos : 0 < a) (_hL_eq : wr.L = a ^ lp.k)
    (hk_lo : 7 / 4 ≤ lp.k) (hz0_le1 : z₀ ≤ 1)
    (ham : a < m) (h2a_lt : 2 * a < z₀) (hε_lt : m / a - 1 ≤ 1 / 4) :
    let c_v := Real.sqrt (ib.c_F / 512)
    ∫ z in (2 * a)..z₀, (z ^ lp.k - wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp σ_s z m ≤
      4 * Real.sqrt 2 / c_v := by
  dsimp only
  set c_v := Real.sqrt (ib.c_F / 512)
  have hc_v_pos : 0 < c_v := Real.sqrt_pos.2 (div_pos ib.hcF_pos (by norm_num))
  have hma_eq : m - a = a * (m / a - 1) := by field_simp [ha_pos.ne']
  have hm_2a : m < 2 * a := by nlinarith [ha_pos, hma_eq, hε_lt]
  have hm_z0 : m < z₀ := hm_2a.trans h2a_lt
  have hi2 : IntervalIntegrable
      (fun z => (z ^ lp.k - wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp σ_s z m) volume (2 * a) z₀ :=
    (((T_int_weight_integrable ib hσs ham hm_z0 le_rfl 1).sub
      ((T_int_weight_integrable ib hσs ham hm_z0 le_rfl (-1)).const_mul (wr.L ^ 2))).congr
      fun z _ => by simp [sub_div, mul_div_assoc]).mono_set
      (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hm_2a.le, h2a_lt.le⟩)) Set.right_mem_uIcc)
  let C_o := 2 * Real.sqrt 2 / c_v
  have hCo_nn : 0 ≤ C_o := by positivity
  have hi_dom : IntervalIntegrable (fun z : ℝ => C_o * z ^ (-1 / 8 : ℝ)) volume (2 * a) z₀ := by
    have hcont : ContinuousOn (fun z : ℝ => C_o * z ^ (-1 / 8 : ℝ)) (Set.Icc (2 * a) z₀) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun z hz =>
        Or.inl (show (0 : ℝ) < z by have hz1 : 2 * a ≤ z := hz.1; linarith [hz1, ha_pos]).ne')
    exact hcont.intervalIntegrable_of_Icc h2a_lt.le
  have h_eq1 : ∫ z in (2 * a)..z₀, (z ^ lp.k - wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp σ_s z m =
      ∫ z in Set.Ioc (2 * a) z₀, (z ^ lp.k - wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp σ_s z m :=
    intervalIntegral.integral_of_le h2a_lt.le
  have h_eq2 : ∫ z in (2 * a)..z₀, C_o * z ^ (-1 / 8 : ℝ) =
      ∫ z in Set.Ioc (2 * a) z₀, C_o * z ^ (-1 / 8 : ℝ) :=
    intervalIntegral.integral_of_le h2a_lt.le
  rw [h_eq1]
  have hmono : ∫ z in Set.Ioc (2 * a) z₀, (z ^ lp.k - wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp σ_s z m ≤
      ∫ z in Set.Ioc (2 * a) z₀, C_o * z ^ (-1 / 8 : ℝ) := by
    refine setIntegral_mono_on hi2.1 hi_dom.1 measurableSet_Ioc fun z hz => ?_
    have hz_pos : 0 < z := by linarith [hz.1, ha_pos]
    have hmz : m < z := hm_2a.trans hz.1
    have hz_le1 : z ≤ 1 := hz.2.trans hz0_le1
    have hnum : z ^ lp.k - wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ)) ≤ z ^ lp.k := by
      have : 0 ≤ wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ)) := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hz_pos.le _)
      linarith
    have hza : z / 2 ≤ z - a := by linarith [hz.1]
    have hzm : z / 4 ≤ z - m := by
      have hma_le : m - a ≤ a / 4 := by rw [hma_eq]; nlinarith [ha_pos, hε_lt]
      linarith [hz.1, hma_le]
    have hv_lo : (c_v / (2 * Real.sqrt 2)) * (z * z ^ (lp.k / 2)) ≤ vBranch lp σ_s z m := by
      have hvas := (vBranch_asymptotic ib hσs ham hmz hz.2).1
      have hω : z ^ (lp.k / 2) ≤ omega lp z := by
        have hsq : (z ^ (lp.k / 2)) ^ 2 = z ^ lp.k := by
          rw [← Real.rpow_natCast (z ^ (lp.k / 2)) 2, ← Real.rpow_mul hz_pos.le]; ring_nf
        calc z ^ (lp.k / 2) = Real.sqrt ((z ^ (lp.k / 2)) ^ 2) := (Real.sqrt_sq (Real.rpow_nonneg hz_pos.le _)).symm
          _ = Real.sqrt (z ^ lp.k) := by rw [hsq]
          _ ≤ Real.sqrt (lp.σ + z ^ lp.k) := Real.sqrt_le_sqrt (le_add_of_nonneg_left lp.hσ_pos.le)
      have hrt : z / (2 * Real.sqrt 2) ≤ Real.sqrt ((z - m) * (z - a)) := by
        have h1 : (z / (2 * Real.sqrt 2)) ^ 2 ≤ (z - m) * (z - a) := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num; nlinarith [hzm, hza, hz_pos]
        rw [← Real.sqrt_sq (div_nonneg hz_pos.le (by positivity))]
        exact Real.sqrt_le_sqrt h1
      calc (c_v / (2 * Real.sqrt 2)) * (z * z ^ (lp.k / 2))
          = c_v * (z / (2 * Real.sqrt 2)) * z ^ (lp.k / 2) := by ring
        _ ≤ c_v * Real.sqrt ((z - m) * (z - a)) * omega lp z := by
            have := Real.rpow_nonneg hz_pos.le (lp.k / 2); gcongr
        _ ≤ vBranch lp σ_s z m := hvas
    have hzk_div : z ^ lp.k / (z * z ^ (lp.k / 2)) = z ^ (lp.k / 2 - 1) := by
      rw [mul_comm z _, div_mul_eq_div_div, ← Real.rpow_sub hz_pos,
        show lp.k - lp.k / 2 = lp.k / 2 by ring]
      conv_lhs => rhs; rw [← Real.rpow_one z]
      rw [← Real.rpow_sub hz_pos]
    have hz_pow_le : z ^ (lp.k / 2 - 1) ≤ z ^ (-1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hz_pos hz_le1 (by linarith [hk_lo])
    have hden_pos : 0 < (c_v / (2 * Real.sqrt 2)) * (z * z ^ (lp.k / 2)) :=
      mul_pos (div_pos hc_v_pos (by positivity)) (mul_pos hz_pos (Real.rpow_pos_of_pos hz_pos _))
    calc (z ^ lp.k - wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp σ_s z m
        ≤ z ^ lp.k / ((c_v / (2 * Real.sqrt 2)) * (z * z ^ (lp.k / 2))) :=
          div_le_div₀ (Real.rpow_nonneg hz_pos.le _) hnum hden_pos hv_lo
      _ = C_o * (z ^ lp.k / (z * z ^ (lp.k / 2))) := by
          dsimp [C_o]; field_simp [hc_v_pos.ne']
      _ = C_o * z ^ (lp.k / 2 - 1) := by rw [hzk_div]
      _ ≤ C_o * z ^ (-1 / 8 : ℝ) := mul_le_mul_of_nonneg_left hz_pow_le hCo_nn
  have heval : ∫ z in Set.Ioc (2 * a) z₀, C_o * z ^ (-1 / 8 : ℝ) ≤ 4 * Real.sqrt 2 / c_v := by
    rw [← h_eq2, intervalIntegral.integral_const_mul]
    have hIcc : 0 ∉ Set.uIcc (2 * a) z₀ := by
      rw [Set.uIcc_of_le h2a_lt.le]; intro h0; linarith [h0.1, ha_pos]
    rw [integral_rpow (Or.inr ⟨by norm_num, hIcc⟩)]
    norm_num
    have hz_pow1 : z₀ ^ (7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one (by linarith [ha_pos, h2a_lt]) hz0_le1 (by norm_num)
    have ha_nn : 0 ≤ (2 * a) ^ (7 / 8 : ℝ) := Real.rpow_nonneg (by linarith [ha_pos]) _
    have hfrac : (z₀ ^ (7 / 8 : ℝ) - (2 * a) ^ (7 / 8 : ℝ)) / (7 / 8 : ℝ) ≤ 2 := by linarith
    calc C_o * ((z₀ ^ (7 / 8 : ℝ) - (2 * a) ^ (7 / 8 : ℝ)) / (7 / 8 : ℝ))
        ≤ C_o * 2 := mul_le_mul_of_nonneg_left hfrac hCo_nn
      _ = 4 * Real.sqrt 2 / c_v := by dsimp [C_o]; ring
  exact hmono.trans heval

private lemma case2_J_branch_le {lp : LienardParams} {wr : WellRootData lp}
    {σ_s a z₀ m : ℝ} (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ha_pos : 0 < a) (hL_eq : wr.L = a ^ lp.k)
    (hk_lo : 7 / 4 ≤ lp.k) (hk_hi : lp.k ≤ 9 / 4) (hz0_le1 : z₀ ≤ 1)
    (ham : a < m) (h2a_lt : 2 * a < z₀) (hε_lt : m / a - 1 ≤ 1 / 4)
    (hak_sig : a ^ lp.k / lp.σ ≤ 1) (hδ_le1 : lp.δ ≤ 1) :
    let c_v := Real.sqrt (ib.c_F / 512)
    0 ≤ ∫ z in m..z₀, (z ^ lp.k - wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp σ_s z m ∧
    ∫ z in m..z₀, (z ^ lp.k - wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp σ_s z m ≤
      240 / c_v + 4 * Real.sqrt 2 / c_v := by
  dsimp only
  have hma_eq : m - a = a * (m / a - 1) := by field_simp [ha_pos.ne']
  have hm_2a : m < 2 * a := by nlinarith [ha_pos, hma_eq, hε_lt]
  have hm_z0 : m < z₀ := hm_2a.trans h2a_lt
  have h_all : IntervalIntegrable
      (fun z => (z ^ lp.k - wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp σ_s z m) volume m z₀ :=
    ((T_int_weight_integrable ib hσs ham hm_z0 le_rfl 1).sub
      ((T_int_weight_integrable ib hσs ham hm_z0 le_rfl (-1)).const_mul (wr.L ^ 2))).congr
      fun z _ => by simp [sub_div, mul_div_assoc]
  have hnn : 0 ≤ ∫ z in m..z₀, (z ^ lp.k - wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ))) / vBranch lp σ_s z m := by
    rw [intervalIntegral.integral_of_le hm_z0.le]
    refine setIntegral_nonneg measurableSet_Ioc fun z hz => ?_
    have hz_pos : 0 < z := ha_pos.trans (ham.trans hz.1)
    have haz : a ≤ z := (ham.trans hz.1).le
    have hL_le_zk : wr.L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ)) ≤ z ^ lp.k := by
      rw [Int.cast_neg, Int.cast_one, mul_neg_one, Real.rpow_neg hz_pos.le, hL_eq, ← div_eq_mul_inv,
        div_le_iff₀ (Real.rpow_pos_of_pos hz_pos _)]
      have hpow2 : (a ^ lp.k) ^ 2 ≤ (z ^ lp.k) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg ha_pos.le _) (Real.rpow_le_rpow ha_pos.le haz lp.hk_pos.le) 2
      have hzz : z ^ lp.k * z ^ lp.k = (z ^ lp.k) ^ 2 := by ring
      simpa only [hzz] using hpow2
    exact div_nonneg (sub_nonneg.2 hL_le_zk) (vBranch_pos ib hσs ham hz.1 hz.2).le
  refine ⟨hnn, ?_⟩
  have hi1 := h_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hm_2a.le, h2a_lt.le⟩)))
  have hi2 := h_all.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hm_2a.le, h2a_lt.le⟩)) Set.right_mem_uIcc)
  have hp1 := case2_J_inner_le ib hσs ha_pos hL_eq hk_lo hk_hi ham h2a_lt hε_lt hak_sig hδ_le1
  have hp2 := case2_J_outer_le ib hσs ha_pos hL_eq hk_lo hz0_le1 ham h2a_lt hε_lt
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  exact add_le_add hp1 hp2

lemma case2_J_bound (ctx : Case2Ctx) :
    ∃ C_J > (0 : ℝ), ∀ᶠ n in atTop,
      0 ≤ J_val (ctx.seq.lp n) (ctx.seq.wr n) ctx.z₀ (ctx.seq.m n) ∧
      J_val (ctx.seq.lp n) (ctx.seq.wr n) ctx.z₀ (ctx.seq.m n) ≤ C_J := by
  let cs := ctx.seq
  let c_v := Real.sqrt (ctx.c_F / 512)
  have hc_v_pos : 0 < c_v := Real.sqrt_pos.2 (div_pos ctx.hcF_pos (by norm_num))
  let C_J : ℝ := 2 * (240 / c_v + 4 * Real.sqrt 2 / c_v) + 1
  have hCJ_pos : 0 < C_J := by dsimp [C_J]; positivity
  refine ⟨C_J, hCJ_pos, ?_⟩
  obtain ⟨_, hak_sig0, _⟩ := case2_L_div_sigma_tendsto_zero cs
  filter_upwards [cs.a_pos_and_d_ne_ev,
    cs.p_comps_tendsto.1 (Icc_mem_nhds (by norm_num : (7 / 4 : ℝ) < 2) (by norm_num : (2 : ℝ) < 9 / 4)),
    cs.eps_tendsto_zero (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    cs.a_tendsto_zero (Iio_mem_nhds (half_pos ctx.hz0_pos)),
    hak_sig0 (Iio_mem_nhds one_pos), cs.delta_le_one_ev] with
    n ⟨ha_pos, hd_ne, hL_eq, hε_pos⟩ hk_icc hε_lt ha_2 hak_sig hδ1
  have ham : cs.a n < cs.m n := cs.hm_gt n
  have hmz₀ : cs.m n < ctx.z₀ := ctx.hm_z0 n
  have ha2' : cs.a n < ctx.z₀ / 2 := ha_2
  have h2a_lt : 2 * cs.a n < ctx.z₀ := by linarith [ha2']
  have hε_le' : cs.m n / cs.a n - 1 ≤ 1 / 4 := LT.lt.le hε_lt
  have hb1 := case2_J_branch_le (ctx.ib n) (Or.inl rfl) ha_pos hL_eq hk_icc.1 hk_icc.2
    ctx.hz0_le1 ham h2a_lt hε_le' (LT.lt.le hak_sig) hδ1
  have hb2 := case2_J_branch_le (ctx.ib n) (Or.inr rfl) ha_pos hL_eq hk_icc.1 hk_icc.2
    ctx.hz0_le1 ham h2a_lt hε_le' (LT.lt.le hak_sig) hδ1
  rw [ctx.hcF_eq n] at hb1 hb2
  have hsum : J_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n) =
      (∫ z in (cs.m n)..ctx.z₀, (z ^ (cs.lp n).k - (cs.wr n).L ^ 2 * z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ))) /
        vBranch (cs.lp n) 1 z (cs.m n)) +
      (∫ z in (cs.m n)..ctx.z₀, (z ^ (cs.lp n).k - (cs.wr n).L ^ 2 * z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ))) /
        vBranch (cs.lp n) (-1) z (cs.m n)) := by
    dsimp [J_val, P0_val]
    rw [T_int_eq_add (ctx.ib n) ham hmz₀ 1, T_int_eq_add (ctx.ib n) ham hmz₀ (-1)]
    have hbranch : ∀ σ_s, σ_s = 1 ∨ σ_s = -1 →
        (∫ z in (cs.m n)..ctx.z₀, z ^ ((cs.lp n).k * ((1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s z (cs.m n)) -
        (cs.wr n).L * ((cs.wr n).L * ∫ z in (cs.m n)..ctx.z₀, z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ)) / vBranch (cs.lp n) σ_s z (cs.m n)) =
        ∫ z in (cs.m n)..ctx.z₀, (z ^ (cs.lp n).k - (cs.wr n).L ^ 2 * z ^ ((cs.lp n).k * ((-1 : ℤ) : ℝ))) /
          vBranch (cs.lp n) σ_s z (cs.m n) := fun σ_s hσs => by
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (T_int_weight_integrable (ctx.ib n) hσs ham hmz₀ le_rfl 1)
          ((T_int_weight_integrable (ctx.ib n) hσs ham hmz₀ le_rfl (-1)).const_mul _)]
      refine intervalIntegral.integral_congr fun z _ => ?_
      dsimp [Case2Seq.lp]; simp [sub_div, mul_div_assoc, sq]; ring
    dsimp [vPos, vNeg]; linarith [hbranch 1 (Or.inl rfl), hbranch (-1) (Or.inr rfl)]
  rw [hsum]
  change _ ∧ _ at hb1 hb2
  exact ⟨add_nonneg hb1.1 hb2.1, by dsimp [C_J, c_v] at *; linarith [hb1.2, hb2.2]⟩

/-! ## 5. Derivative Bounds for `P₀`, `H₁`, `J`, `R₁` and `prop_slope_case2` -/

private lemma case2_inv_vTilde_integrable {lp : LienardParams} {σ_s a z₀ m r₁ : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ham : a < m) (hr₁ : 1 < r₁) (hz₁_le : a + (m - a) * r₁ ≤ z₀) :
    IntervalIntegrable (fun r => 1 / vTilde lp σ_s a r m) volume 1 r₁ := by
  have hma_pos : 0 < m - a := sub_pos.2 ham
  let z₁ := a + (m - a) * r₁
  have hmz₁ : m < z₁ := by dsimp [z₁]; nlinarith [hma_pos, hr₁]
  have hbase := (innerTime_eq_integral ib hσs ham hmz₁ hz₁_le).1
  have hcomp := (hbase.comp_add_right a).comp_mul_left (c := m - a)
  have hlo : (m - a) / (m - a) = 1 := div_self hma_pos.ne'
  have hhi : (z₁ - a) / (m - a) = r₁ := by
    dsimp [z₁]; field_simp [hma_pos.ne']; ring
  rw [hlo, hhi] at hcomp
  refine (hcomp.const_mul (m - a)).congr fun r _ => ?_
  dsimp [vTilde]; rw [add_comm ((m - a) * r) a]; field_simp [hma_pos.ne']

private lemma case2_vBranch_at_z1_bounds {lp : LienardParams} {σ_s a z₀ m z₁ : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ha_pos : 0 < a) (ham : a < m) (hz₁_eq : z₁ = a * (1 + Real.sqrt (m / a - 1)))
    (hε_le : m / a - 1 ≤ 1 / 4) (hz₁z₀ : z₁ < z₀) (hzk_sig : z₁ ^ lp.k ≤ lp.σ) :
    Real.sqrt (ib.c_F / 1024) * lp.δ * (z₁ - a) ≤ vBranch lp σ_s z₁ m ∧
    vBranch lp σ_s z₁ m ≤ Real.sqrt (6 * ib.C_F) * lp.δ * (z₁ - a) := by
  set ε := m / a - 1
  have hε_pos : 0 < ε := by dsimp [ε]; rw [sub_pos, lt_div_iff₀ ha_pos, one_mul]; exact ham
  have hma_eq : m - a = a * ε := by dsimp [ε]; field_simp [ha_pos.ne']
  have hz₁_sub : z₁ - a = a * Real.sqrt ε := by rw [hz₁_eq]; ring
  have hza_pos : 0 < z₁ - a := by rw [hz₁_sub]; exact mul_pos ha_pos (Real.sqrt_pos.2 hε_pos)
  have hrt_le : Real.sqrt ε ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith : ε ≤ (1 / 2) ^ 2)
  have hε_le_rt : ε ≤ (1 / 2) * Real.sqrt ε := by
    calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
      _ ≤ (1 / 2) * Real.sqrt ε := mul_le_mul_of_nonneg_right hrt_le (Real.sqrt_nonneg _)
  have hzm_ge : (1 / 2 : ℝ) * (z₁ - a) ≤ z₁ - m := by
    rw [show z₁ - m = (z₁ - a) - (m - a) by ring, hma_eq, hz₁_sub]; nlinarith [ha_pos, hε_le_rt]
  have hmz₁ : m < z₁ := by linarith [hzm_ge, hza_pos]
  have hz₁_pos : 0 < z₁ := by linarith [ha_pos, hza_pos]
  have hvas := vBranch_asymptotic ib hσs ham hmz₁ hz₁z₀.le
  have hω_lo : lp.δ ≤ omega lp z₁ := by
    have hsq : lp.σ ≤ lp.σ + z₁ ^ lp.k := le_add_of_nonneg_right (Real.rpow_nonneg hz₁_pos.le _)
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [LienardParams.σ, Real.sqrt_sq lp.hδ_pos.le] at hrt
  have hω_hi : omega lp z₁ ≤ Real.sqrt 2 * lp.δ := by
    calc omega lp z₁ = Real.sqrt (lp.σ + z₁ ^ lp.k) := rfl
      _ ≤ Real.sqrt (2 * lp.σ) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 2 * lp.δ := by rw [Real.sqrt_mul two_pos.le, LienardParams.σ, Real.sqrt_sq lp.hδ_pos.le]
  have hrt_lo : Real.sqrt ((1 / 2) * (z₁ - a) ^ 2) ≤ Real.sqrt ((z₁ - m) * (z₁ - a)) :=
    Real.sqrt_le_sqrt (by rw [show (1 / 2 : ℝ) * (z₁ - a) ^ 2 = ((1 / 2) * (z₁ - a)) * (z₁ - a) by ring]; gcongr)
  have hrt_lo2 : Real.sqrt (ib.c_F / 512) * Real.sqrt ((1 / 2) * (z₁ - a) ^ 2) =
      Real.sqrt (ib.c_F / 1024) * (z₁ - a) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hza_pos.le, ← mul_assoc,
      ← Real.sqrt_mul (div_pos ib.hcF_pos (by norm_num)).le]
    congr 2; ring
  have hrt_hi : Real.sqrt ((z₁ - m) * (z₁ - a)) ≤ z₁ - a := by
    have h1 : (z₁ - m) * (z₁ - a) ≤ (z₁ - a) ^ 2 := by
      have hzm : 0 ≤ z₁ - m := sub_nonneg.2 hmz₁.le
      nlinarith [sub_nonneg.2 ham.le, hza_pos]
    calc Real.sqrt ((z₁ - m) * (z₁ - a)) ≤ Real.sqrt ((z₁ - a) ^ 2) := Real.sqrt_le_sqrt h1
      _ = z₁ - a := Real.sqrt_sq hza_pos.le
  constructor
  · calc Real.sqrt (ib.c_F / 1024) * lp.δ * (z₁ - a)
        = Real.sqrt (ib.c_F / 1024) * (z₁ - a) * lp.δ := by ring
      _ = Real.sqrt (ib.c_F / 512) * Real.sqrt ((1 / 2) * (z₁ - a) ^ 2) * lp.δ := by rw [hrt_lo2]
      _ ≤ Real.sqrt (ib.c_F / 512) * Real.sqrt ((z₁ - m) * (z₁ - a)) * omega lp z₁ := by
          have := Real.sqrt_nonneg (ib.c_F / 512)
          have := Real.sqrt_nonneg ((1 / 2) * (z₁ - a) ^ 2)
          have := lp.hδ_pos.le
          gcongr
      _ ≤ vBranch lp σ_s z₁ m := hvas.1
  · calc vBranch lp σ_s z₁ m
        ≤ Real.sqrt (3 * ib.C_F) * Real.sqrt ((z₁ - m) * (z₁ - a)) * omega lp z₁ := hvas.2
      _ ≤ Real.sqrt (3 * ib.C_F) * (z₁ - a) * (Real.sqrt 2 * lp.δ) := by
          have := Real.sqrt_nonneg (3 * ib.C_F)
          have := Real.sqrt_nonneg ((z₁ - m) * (z₁ - a))
          have : 0 ≤ omega lp z₁ := Real.sqrt_nonneg _
          have := hza_pos.le
          gcongr
      _ = Real.sqrt (6 * ib.C_F) * lp.δ * (z₁ - a) := by
          have h6 : Real.sqrt (3 * ib.C_F) * Real.sqrt 2 = Real.sqrt (6 * ib.C_F) := by
            rw [← Real.sqrt_mul (by linarith [ib.hCF_pos])]; ring_nf
          rw [← h6]; ring

private lemma case2_z1_deriv_inv_vTilde_bound {lp : LienardParams} {wr : WellRootData lp}
    {σ_s a z₀ m z₁ M_d : ℝ} (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (ha_pos : 0 < a) (hL_eq : wr.L = a ^ lp.k) (hL_le : wr.L ≤ lp.σ / 2)
    (ham : a < m) (hz₁_eq : z₁ = a * (1 + Real.sqrt (m / a - 1)))
    (hε_le : m / a - 1 ≤ 1 / 4) (hz₁z₀ : z₁ < z₀)
    {p : ℝ → ℝ} (hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) p (Set.Ioi 0))
    (hMd_nn : 0 ≤ M_d) (hMd : ∀ z ∈ Set.Icc m z₁, |deriv p z| ≤ M_d) :
    let r₁ := (z₁ - a) / (m - a)
    IntervalIntegrable (fun r => ((m - a) * r * deriv p (a + (m - a) * r)) / vTilde lp σ_s a r m)
      volume 1 r₁ ∧
    lp.δ * |∫ r in (1 : ℝ)..r₁, ((m - a) * r * deriv p (a + (m - a) * r)) / vTilde lp σ_s a r m| ≤
      (2 * (a * M_d) / Real.sqrt (ib.c_F / 512)) * (m / a - 1) ^ (1 / 2 : ℝ) := by
  set ε := m / a - 1
  have hε_pos : 0 < ε := by dsimp [ε]; rw [sub_pos, lt_div_iff₀ ha_pos, one_mul]; exact ham
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hma_eq : m - a = a * ε := by dsimp [ε]; field_simp [ha_pos.ne']
  have hz₁_sub : z₁ - a = a * Real.sqrt ε := by rw [hz₁_eq]; ring
  have hrt_le : Real.sqrt ε ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith : ε ≤ (1 / 2) ^ 2)
  have hε_le_rt : ε ≤ (1 / 2) * Real.sqrt ε := by
    calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
      _ ≤ (1 / 2) * Real.sqrt ε := mul_le_mul_of_nonneg_right hrt_le (Real.sqrt_nonneg _)
  have hmz₁ : m < z₁ := sub_pos.1 (by
    rw [show z₁ - m = (z₁ - a) - (m - a) by ring, hma_eq, hz₁_sub]; nlinarith [ha_pos, hε_le_rt])
  have hz₁_2a : z₁ ≤ 2 * a := by nlinarith [hz₁_sub, hrt_le, ha_pos]
  let r₁ := (z₁ - a) / (m - a)
  have hr₁_eq : r₁ = ε ^ (-1 / 2 : ℝ) := by
    dsimp [r₁]; rw [hz₁_sub, hma_eq, mul_div_mul_left _ _ ha_pos.ne']
    calc Real.sqrt ε / ε = ε ^ (1 / 2 : ℝ) * ε ^ (-1 : ℝ) := by
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv, Real.rpow_neg_one]
      _ = ε ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hε_pos]; norm_num
  have hr₁_gt : 1 < r₁ := by dsimp [r₁]; rw [one_lt_div hma_pos]; linarith [hmz₁]
  have hr₁_end : a + (m - a) * r₁ = z₁ := by dsimp [r₁]; field_simp [hma_pos.ne']; ring
  have hi_v := case2_inv_vTilde_integrable ib hσs ham hr₁_gt (hr₁_end ▸ hz₁z₀.le)
  have hcont_num : ContinuousOn (fun r => (m - a) * r * deriv p (a + (m - a) * r)) (Set.uIcc 1 r₁) := by
    rw [Set.uIcc_of_le hr₁_gt.le]
    have hd_cont : ContinuousOn (deriv p) (Set.Ioi 0) :=
      (hp_cd.deriv_of_isOpen (m := (0 : WithTop ℕ∞)) isOpen_Ioi (by simp)).continuousOn
    refine (continuousOn_const.mul continuousOn_id).mul (hd_cont.comp
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun r hr => ?_)
    have hr1 : 1 ≤ r := hr.1
    exact add_pos ha_pos (mul_pos hma_pos (zero_lt_one.trans_le hr1))
  have hi_tot : IntervalIntegrable
      (fun r => ((m - a) * r * deriv p (a + (m - a) * r)) / vTilde lp σ_s a r m) volume 1 r₁ := by
    simpa [div_eq_mul_inv] using hi_v.continuousOn_mul hcont_num
  refine ⟨hi_tot, ?_⟩
  let c_v := Real.sqrt (ib.c_F / 512)
  have hc_v_pos : 0 < c_v := Real.sqrt_pos.2 (div_pos ib.hcF_pos (by norm_num))
  let C_m : ℝ := ((a * M_d) * ε * Real.sqrt r₁) / (c_v * lp.δ)
  have := lp.hδ_pos
  have hCm_nn : 0 ≤ C_m := by dsimp [C_m]; positivity
  have hi_dom : IntervalIntegrable (fun r => C_m * (r - 1) ^ (-1 / 2 : ℝ)) volume 1 r₁ := by
    have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume ((1 : ℝ) - 1) (r₁ - 1) := by
      rw [sub_self]; exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    simpa using (h0.comp_sub_right 1).const_mul C_m
  have hpt : ∀ r ∈ Set.Ioc 1 r₁,
      ‖((m - a) * r * deriv p (a + (m - a) * r)) / vTilde lp σ_s a r m‖ ≤
        C_m * (r - 1) ^ (-1 / 2 : ℝ) := fun r hr => by
    have hzr_lo : m ≤ a + (m - a) * r := by have := mul_le_mul_of_nonneg_left hr.1.le hma_pos.le; linarith
    have hzr_hi : a + (m - a) * r ≤ z₁ := by
      calc a + (m - a) * r ≤ a + (m - a) * r₁ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hr.2 hma_pos.le)
        _ = z₁ := hr₁_end
    have hv_lo := (vTilde_case2_bounds ib hσs ha_pos hL_eq hL_le ham hr.1 (hzr_hi.trans hz₁_2a) (hzr_hi.trans hz₁z₀.le)).1
    have hv_pos := vTilde_pos ib hσs ham hr.1 (hzr_hi.trans hz₁z₀.le)
    have hr_pos : 0 < r := zero_lt_one.trans hr.1
    have hr1_pos : 0 < r - 1 := sub_pos.2 hr.1
    have hder_bd : |deriv p (a + (m - a) * r)| ≤ M_d := hMd _ ⟨hzr_lo, hzr_hi⟩
    have hrt_r : Real.sqrt r ≤ Real.sqrt r₁ := Real.sqrt_le_sqrt hr.2
    have hrt_alg : r / Real.sqrt ((r - 1) * r) = Real.sqrt r * (r - 1) ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_mul hr1_pos.le, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hr1_pos.le, ← Real.sqrt_eq_rpow]
      have hs1 : 0 < Real.sqrt (r - 1) := Real.sqrt_pos.2 hr1_pos
      have hs2 : 0 < Real.sqrt r := Real.sqrt_pos.2 hr_pos
      calc r / (Real.sqrt (r - 1) * Real.sqrt r)
          = (Real.sqrt r * Real.sqrt r) / (Real.sqrt (r - 1) * Real.sqrt r) := by rw [Real.mul_self_sqrt hr_pos.le]
        _ = Real.sqrt r * (Real.sqrt (r - 1))⁻¹ := by field_simp [hs1.ne', hs2.ne']
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hma_pos, abs_of_pos hr_pos, abs_of_pos hv_pos]
    calc (m - a) * r * |deriv p (a + (m - a) * r)| / vTilde lp σ_s a r m
        ≤ ((a * ε) * r * M_d) / (c_v * lp.δ * Real.sqrt ((r - 1) * r)) := by
          rw [show (m - a) * r * |deriv p (a + (m - a) * r)| = (a * ε) * r * |deriv p (a + (m - a) * r)| by rw [hma_eq]]
          refine div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg ha_pos.le hε_pos.le) hr_pos.le) hMd_nn)
            (by gcongr) (by positivity) hv_lo
      _ = ((a * M_d) * ε / (c_v * lp.δ)) * (r / Real.sqrt ((r - 1) * r)) := by ring
      _ = ((a * M_d) * ε / (c_v * lp.δ)) * (Real.sqrt r * (r - 1) ^ (-1 / 2 : ℝ)) := by rw [hrt_alg]
      _ ≤ ((a * M_d) * ε / (c_v * lp.δ)) * (Real.sqrt r₁ * (r - 1) ^ (-1 / 2 : ℝ)) := by gcongr
      _ = C_m * (r - 1) ^ (-1 / 2 : ℝ) := by dsimp [C_m]; ring
  have hnorm_le : |∫ r in (1 : ℝ)..r₁, ((m - a) * r * deriv p (a + (m - a) * r)) / vTilde lp σ_s a r m| ≤
      C_m * ∫ r in (1 : ℝ)..r₁, (r - 1) ^ (-1 / 2 : ℝ) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun r => ((m - a) * r * deriv p (a + (m - a) * r)) / vTilde lp σ_s a r m) hr₁_gt.le
    have h2 := setIntegral_mono_on (hi_tot.norm).1 hi_dom.1 measurableSet_Ioc hpt
    simp_rw [← intervalIntegral.integral_of_le hr₁_gt.le] at h2
    rw [intervalIntegral.integral_const_mul] at h2
    simpa only [Real.norm_eq_abs] using h1.trans h2
  have hint_eval : ∫ r in (1 : ℝ)..r₁, (r - 1) ^ (-1 / 2 : ℝ) ≤ 2 * Real.sqrt r₁ := by
    have hsub : ∫ r in (1 : ℝ)..r₁, (r - 1) ^ (-1 / 2 : ℝ) = ∫ t in (0 : ℝ)..(r₁ - 1), t ^ (-1 / 2 : ℝ) := by
      simpa using intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ (-1 / 2 : ℝ)) 1 (a := (1 : ℝ)) (b := r₁)
    rw [hsub, _root_.integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2)),
      Real.zero_rpow (by norm_num), sub_zero]
    have h12 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [h12, show (r₁ - 1) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) = 2 * Real.sqrt (r₁ - 1) by rw [← Real.sqrt_eq_rpow]; ring]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two
  have hr₁_sq : Real.sqrt r₁ * Real.sqrt r₁ = r₁ := Real.mul_self_sqrt (zero_lt_one.trans hr₁_gt).le
  have heps_mul : ε * r₁ = ε ^ (1 / 2 : ℝ) := by
    calc ε * r₁ = ε ^ (1 : ℝ) * ε ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one, hr₁_eq]
      _ = ε ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hε_pos]; norm_num
  calc lp.δ * |∫ r in (1 : ℝ)..r₁, ((m - a) * r * deriv p (a + (m - a) * r)) / vTilde lp σ_s a r m|
      ≤ lp.δ * (C_m * ∫ r in (1 : ℝ)..r₁, (r - 1) ^ (-1 / 2 : ℝ)) := by gcongr
    _ ≤ lp.δ * (C_m * (2 * Real.sqrt r₁)) := by gcongr
    _ = (2 * (a * M_d) / c_v) * (ε * (Real.sqrt r₁ * Real.sqrt r₁)) := by
        dsimp [C_m]; field_simp [lp.hδ_pos.ne', hc_v_pos.ne']
    _ = (2 * (a * M_d) / c_v) * ε ^ (1 / 2 : ℝ) := by rw [hr₁_sq, heps_mul]

private lemma case2_inner_B_bound {lp : LienardParams} {wr : WellRootData lp}
    {σ_s a z₀ m z₁ M_p C_F2 : ℝ} (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ha_pos : 0 < a) (hd_ne : lp.d ≠ 0) (hL_eq : wr.L = a ^ lp.k) (hL_le : wr.L ≤ lp.σ / 2)
    (ham : a < m) (hz₁_eq : z₁ = a * (1 + Real.sqrt (m / a - 1)))
    (hε_le : m / a - 1 ≤ 1 / 4) (hz₁z₀ : z₁ < z₀)
    (hF2 : ∀ z ∈ Set.Icc a (2 * a), |lpFSecondExpr lp z| ≤ C_F2 * lp.σ / a)
    {p : ℝ → ℝ} (hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) p (Set.Ioi 0))
    (hMp_nn : 0 ≤ M_p) (hMp : ∀ z ∈ Set.Icc m z₁, |p z| ≤ M_p) :
    let r₁ := (z₁ - a) / (m - a)
    let K_Z : ℝ := 3 * (Real.exp (1 / 2 : ℝ) * (C_F2 + 9 * ib.e * Real.sqrt (3 * ib.C_F))) /
      (ib.c_F / 512) ^ (3 / 2 : ℝ)
    IntervalIntegrable (fun r => p (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3)
      volume 1 r₁ ∧
    lp.δ * |∫ r in (1 : ℝ)..r₁, p (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3| ≤
      M_p * K_Z * (m / a - 1) ^ (1 / 4 : ℝ) := by
  set ε := m / a - 1
  have hε_pos : 0 < ε := by dsimp [ε]; rw [sub_pos, lt_div_iff₀ ha_pos, one_mul]; exact ham
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hma_eq : m - a = a * ε := by dsimp [ε]; field_simp [ha_pos.ne']
  have hz₁_sub : z₁ - a = a * Real.sqrt ε := by rw [hz₁_eq]; ring
  have hrt_le : Real.sqrt ε ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith : ε ≤ (1 / 2) ^ 2)
  have hε_le_rt : ε ≤ (1 / 2) * Real.sqrt ε := by
    calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
      _ ≤ (1 / 2) * Real.sqrt ε := mul_le_mul_of_nonneg_right hrt_le (Real.sqrt_nonneg _)
  have hmz₁ : m < z₁ := sub_pos.1 (by
    rw [show z₁ - m = (z₁ - a) - (m - a) by ring, hma_eq, hz₁_sub]; nlinarith [ha_pos, hε_le_rt])
  have hz₁_2a : z₁ ≤ 2 * a := by nlinarith [hz₁_sub, hrt_le, ha_pos]
  let r₁ := (z₁ - a) / (m - a)
  have hr₁_eq : r₁ = ε ^ (-1 / 2 : ℝ) := by
    dsimp [r₁]; rw [hz₁_sub, hma_eq, mul_div_mul_left _ _ ha_pos.ne']
    calc Real.sqrt ε / ε = ε ^ (1 / 2 : ℝ) * ε ^ (-1 : ℝ) := by
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv, Real.rpow_neg_one]
      _ = ε ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hε_pos]; norm_num
  have hr₁_gt : 1 < r₁ := by dsimp [r₁]; rw [one_lt_div hma_pos]; linarith [hmz₁]
  have hr₁_end : a + (m - a) * r₁ = z₁ := by dsimp [r₁]; field_simp [hma_pos.ne']; ring
  obtain ⟨hi_Z, hZ_bd⟩ := case2_ZTilde_integral_bound ib hσs he_bd ha_pos hd_ne hL_eq hL_le ham hr₁_gt
    (hr₁_end ▸ hz₁_2a) (hr₁_end ▸ hz₁z₀) hF2
  have hi_B_raw : IntervalIntegrable
      (fun r => p (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3) volume 1 r₁ := by
    have hint_diff := (case2_inner_hasDerivAt ib hσs ham hmz₁ hz₁z₀ hp_cd).1
    have hcont_d : ContinuousOn (fun r => (m - a) * r * deriv p (a + (m - a) * r)) (Set.uIcc 1 r₁) := by
      rw [Set.uIcc_of_le hr₁_gt.le]
      exact (continuousOn_const.mul continuousOn_id).mul
        (((hp_cd.deriv_of_isOpen (m := (0 : WithTop ℕ∞)) isOpen_Ioi (by simp)).continuousOn).comp
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun r hr => by
            have hr1 : 1 ≤ r := hr.1
            exact add_pos ha_pos (mul_pos hma_pos (zero_lt_one.trans_le hr1)))
    have hi_A := (case2_inv_vTilde_integrable ib hσs ham hr₁_gt (hr₁_end ▸ hz₁z₀.le)).continuousOn_mul hcont_d
    refine (hi_A.sub (hint_diff.const_mul (m - a))).congr fun r _ => ?_
    have hm_inv : (m - a) * ((m - a) * vTilde lp σ_s a r m ^ 3)⁻¹ = (vTilde lp σ_s a r m ^ 3)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hma_pos.ne', one_mul]
    dsimp only; simp only [div_eq_mul_inv]; rw [mul_sub]
    rw [show (m - a) * (p (a + (m - a) * r) * ZTilde lp σ_s a r m * ((m - a) * vTilde lp σ_s a r m ^ 3)⁻¹) =
        p (a + (m - a) * r) * ZTilde lp σ_s a r m * ((m - a) * ((m - a) * vTilde lp σ_s a r m ^ 3)⁻¹) by ring, hm_inv]
    ring
  refine ⟨hi_B_raw, ?_⟩
  have hnorm_le : |∫ r in (1 : ℝ)..r₁, p (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3| ≤
      M_p * ∫ r in (1 : ℝ)..r₁, |ZTilde lp σ_s a r m| / vTilde lp σ_s a r m ^ 3 := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun r => p (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3) hr₁_gt.le
    have h2 := setIntegral_mono_on (hi_B_raw.norm).1
      (hi_Z.const_mul M_p).1 measurableSet_Ioc fun r hr => by
      have hzr_lo : m ≤ a + (m - a) * r := by have := mul_le_mul_of_nonneg_left hr.1.le hma_pos.le; linarith
      have hzr_hi : a + (m - a) * r ≤ z₁ := by
        calc a + (m - a) * r ≤ a + (m - a) * r₁ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hr.2 hma_pos.le)
          _ = z₁ := hr₁_end
      have hp_bd : |p (a + (m - a) * r)| ≤ M_p := hMp _ ⟨hzr_lo, hzr_hi⟩
      have hv_pos := vTilde_pos ib hσs ham hr.1 (hzr_hi.trans hz₁z₀.le)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hv_pos]
      calc |p (a + (m - a) * r)| * |ZTilde lp σ_s a r m| / vTilde lp σ_s a r m ^ 3
          ≤ M_p * |ZTilde lp σ_s a r m| / vTilde lp σ_s a r m ^ 3 := by gcongr
        _ = M_p * (|ZTilde lp σ_s a r m| / vTilde lp σ_s a r m ^ 3) := by ring
    simp_rw [← intervalIntegral.integral_of_le hr₁_gt.le] at h2
    rw [intervalIntegral.integral_const_mul] at h2
    simpa only [Real.norm_eq_abs] using h1.trans h2
  have heps_pow : ε * r₁ ^ (3 / 2 : ℝ) = ε ^ (1 / 4 : ℝ) := by
    calc ε * r₁ ^ (3 / 2 : ℝ)
        = ε ^ (1 : ℝ) * (ε ^ (-1 / 2 : ℝ)) ^ (3 / 2 : ℝ) := by rw [Real.rpow_one, hr₁_eq]
      _ = ε ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul hε_pos.le, ← Real.rpow_add hε_pos]; norm_num
  have := hZ_bd
  calc lp.δ * |∫ r in (1 : ℝ)..r₁, p (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3|
      ≤ lp.δ * (M_p * ∫ r in (1 : ℝ)..r₁, |ZTilde lp σ_s a r m| / vTilde lp σ_s a r m ^ 3) := by
        exact mul_le_mul_of_nonneg_left hnorm_le lp.hδ_pos.le
    _ = M_p * (lp.δ * ∫ r in (1 : ℝ)..r₁, |ZTilde lp σ_s a r m| / vTilde lp σ_s a r m ^ 3) := by ring
    _ ≤ M_p * ((3 * (Real.exp (1 / 2 : ℝ) * (C_F2 + 9 * ib.e * Real.sqrt (3 * ib.C_F))) /
          (ib.c_F / 512) ^ (3 / 2 : ℝ)) * ε * r₁ ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hZ_bd hMp_nn
    _ = M_p * (3 * (Real.exp (1 / 2 : ℝ) * (C_F2 + 9 * ib.e * Real.sqrt (3 * ib.C_F))) /
          (ib.c_F / 512) ^ (3 / 2 : ℝ)) * ε ^ (1 / 4 : ℝ) := by rw [mul_assoc M_p _ (ε ^ (1 / 4 : ℝ)), ← heps_pow]; ring

private lemma case2_branch_abs_bound {lp : LienardParams} {wr : WellRootData lp}
    {σ_s a z₀ m z₁ C_F2 M_1 C_d M_in : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ha_pos : 0 < a) (hd_ne : lp.d ≠ 0) (hL_eq : wr.L = a ^ lp.k) (hL_le : wr.L ≤ lp.σ / 2)
    (ham : a < m) (hz₁_eq : z₁ = a * (1 + Real.sqrt (m / a - 1)))
    (hε_le : m / a - 1 ≤ 1 / 4) (hz₁z₀ : z₁ < z₀) (hzk_sig : z₁ ^ lp.k ≤ lp.σ)
    (hF2 : ∀ z ∈ Set.Icc a (2 * a), |lpFSecondExpr lp z| ≤ C_F2 * lp.σ / a)
    {p : ℝ → ℝ} (hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) p (Set.Ioi 0))
    (hM1_nn : 0 ≤ M_1) (hCd_nn : 0 ≤ C_d) (hMin_nn : 0 ≤ M_in)
    (hp_z1 : |p z₁| ≤ M_1 * Real.sqrt (m / a - 1))
    (hp_der : ∀ z ∈ Set.Icc m z₁, |deriv p z| ≤ C_d / a)
    (hp_in : ∀ z ∈ Set.Icc m z₁, |p z| ≤ M_in)
    (hp_tail : ∀ z ∈ Set.Icc z₁ z₀, |p z| ≤ 1) :
    let ε := m / a - 1
    let c_tail_v := Real.sqrt (ib.c_F / 1024)
    let c_v := Real.sqrt (ib.c_F / 512)
    let K_Z := 3 * (Real.exp (1 / 2 : ℝ) * (C_F2 + 9 * ib.e * Real.sqrt (3 * ib.C_F))) /
      (ib.c_F / 512) ^ (3 / 2 : ℝ)
    let C_tail := 4 * 9 * Real.exp (1 / 4 : ℝ) * ib.C_F / (ib.c_F / 1024) ^ (3 / 2 : ℝ)
    lp.δ * |-(z₁ - a) * p z₁ / vBranch lp σ_s z₁ m +
      (∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
        ((m - a) * r * deriv p (a + (m - a) * r)) / vTilde lp σ_s a r m -
          p (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3) +
      (m - a) * ∫ z in z₁..z₀,
        -(p z * deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m ^ 3)| ≤
      (M_1 / c_tail_v + 2 * C_d / c_v + M_in * K_Z + C_tail) * ε ^ (1 / 4 : ℝ) := by
  set ε := m / a - 1
  have hε_pos : 0 < ε := by dsimp [ε]; rw [sub_pos, lt_div_iff₀ ha_pos, one_mul]; exact ham
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hma_eq : m - a = a * ε := by dsimp [ε]; field_simp [ha_pos.ne']
  have hz₁_sub : z₁ - a = a * Real.sqrt ε := by rw [hz₁_eq]; ring
  have hrt_le : Real.sqrt ε ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith : ε ≤ (1 / 2) ^ 2)
  have hε_le_rt : ε ≤ (1 / 2) * Real.sqrt ε := by
    calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
      _ ≤ (1 / 2) * Real.sqrt ε := mul_le_mul_of_nonneg_right hrt_le (Real.sqrt_nonneg _)
  have hmz₁ : m < z₁ := sub_pos.1 (by
    rw [show z₁ - m = (z₁ - a) - (m - a) by ring, hma_eq, hz₁_sub]; nlinarith [ha_pos, hε_le_rt])
  have hza_pos : 0 < z₁ - a := by linarith [hma_pos, hmz₁]
  have heps_12 : ε ^ (1 / 2 : ℝ) ≤ ε ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hε_pos (by linarith [hε_le]) (by norm_num)
  have heps_78 : ε ^ (7 / 8 : ℝ) ≤ ε ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hε_pos (by linarith [hε_le]) (by norm_num)
  have hvb_lo := (case2_vBranch_at_z1_bounds ib hσs ha_pos ham hz₁_eq hε_le hz₁z₀ hzk_sig).1
  have hv_pos := vBranch_pos ib hσs ham hmz₁ hz₁z₀.le
  have hctv_pos : 0 < Real.sqrt (ib.c_F / 1024) := Real.sqrt_pos.2 (div_pos ib.hcF_pos (by norm_num))
  have hterm1 : lp.δ * |-(z₁ - a) * p z₁ / vBranch lp σ_s z₁ m| ≤ (M_1 / Real.sqrt (ib.c_F / 1024)) * ε ^ (1 / 4 : ℝ) := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hza_pos, abs_of_pos hv_pos]
    have := hza_pos.le; have := Real.sqrt_nonneg ε; have := hM1_nn; have := hctv_pos; have := lp.hδ_pos.le
    have := mul_pos (mul_pos hctv_pos lp.hδ_pos) hza_pos
    have hrt_eps : Real.sqrt ε = ε ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow ε
    calc lp.δ * ((z₁ - a) * |p z₁| / vBranch lp σ_s z₁ m)
        ≤ lp.δ * ((z₁ - a) * (M_1 * Real.sqrt ε) / (Real.sqrt (ib.c_F / 1024) * lp.δ * (z₁ - a))) := by gcongr
      _ = (M_1 / Real.sqrt (ib.c_F / 1024)) * Real.sqrt ε := by
          field_simp [lp.hδ_pos.ne', hza_pos.ne', hctv_pos.ne']
      _ = (M_1 / Real.sqrt (ib.c_F / 1024)) * ε ^ (1 / 2 : ℝ) := by rw [hrt_eps]
      _ ≤ (M_1 / Real.sqrt (ib.c_F / 1024)) * ε ^ (1 / 4 : ℝ) := by gcongr
  have hA := case2_z1_deriv_inv_vTilde_bound (wr := wr) ib hσs ha_pos hL_eq hL_le ham hz₁_eq hε_le hz₁z₀ hp_cd
    (div_nonneg hCd_nn ha_pos.le) hp_der
  have hB := case2_inner_B_bound ib hσs he_bd ha_pos hd_ne hL_eq hL_le ham hz₁_eq hε_le hz₁z₀ hF2 hp_cd hMin_nn hp_in
  have hA_14 : lp.δ * |∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
      ((m - a) * r * deriv p (a + (m - a) * r)) / vTilde lp σ_s a r m| ≤ (2 * C_d / Real.sqrt (ib.c_F / 512)) * ε ^ (1 / 4 : ℝ) := by
    have h1 := hA.2; rw [show a * (C_d / a) = C_d by field_simp [ha_pos.ne']] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left heps_12 (by positivity))
  have hi_tl := (case2_tail_hasDerivAt ib hσs he_bd ham hmz₁ hz₁z₀ hp_cd).1
  have htb := case2_tail_deriv_bound ib hσs he_bd ha_pos hL_eq hL_le ham hmz₁ hz₁z₀ hz₁_eq hε_le hp_tail hi_tl
  have htb_14 : lp.δ * |(m - a) * ∫ z in z₁..z₀,
      -(p z * deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m ^ 3)| ≤
      (4 * 9 * Real.exp (1 / 4 : ℝ) * ib.C_F / (ib.c_F / 1024) ^ (3 / 2 : ℝ)) * ε ^ (1 / 4 : ℝ) :=
    htb.trans (mul_le_mul_of_nonneg_left heps_78 (by have := ib.hCF_pos; have := ib.hcF_pos; positivity))
  rw [intervalIntegral.integral_sub hA.1 hB.1]
  have htri1 := abs_add_le (-(z₁ - a) * p z₁ / vBranch lp σ_s z₁ m +
    ((∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
      ((m - a) * r * deriv p (a + (m - a) * r)) / vTilde lp σ_s a r m) -
     ∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
      p (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3))
    ((m - a) * ∫ z in z₁..z₀, -(p z * deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m ^ 3))
  have htri2 := abs_add_le (-(z₁ - a) * p z₁ / vBranch lp σ_s z₁ m)
    ((∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
      ((m - a) * r * deriv p (a + (m - a) * r)) / vTilde lp σ_s a r m) -
     ∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
      p (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3)
  have htri3 := abs_sub (∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
      ((m - a) * r * deriv p (a + (m - a) * r)) / vTilde lp σ_s a r m)
    (∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
      p (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3)
  have htot := mul_le_mul_of_nonneg_left (htri1.trans (add_le_add (htri2.trans (add_le_add le_rfl htri3)) le_rfl)) lp.hδ_pos.le
  dsimp only
  calc lp.δ * |-(z₁ - a) * p z₁ / vBranch lp σ_s z₁ m +
        ((∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
          ((m - a) * r * deriv p (a + (m - a) * r)) / vTilde lp σ_s a r m) -
         ∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
          p (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3) +
        (m - a) * ∫ z in z₁..z₀,
          -(p z * deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m ^ 3)|
      ≤ lp.δ * |-(z₁ - a) * p z₁ / vBranch lp σ_s z₁ m| +
        lp.δ * |∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
          ((m - a) * r * deriv p (a + (m - a) * r)) / vTilde lp σ_s a r m| +
        lp.δ * |∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
          p (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3| +
        lp.δ * |(m - a) * ∫ z in z₁..z₀,
          -(p z * deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m ^ 3)| := by linarith [htot]
    _ ≤ (M_1 / Real.sqrt (ib.c_F / 1024)) * ε ^ (1 / 4 : ℝ) +
        (2 * C_d / Real.sqrt (ib.c_F / 512)) * ε ^ (1 / 4 : ℝ) +
        (M_in * (3 * (Real.exp (1 / 2 : ℝ) * (C_F2 + 9 * ib.e * Real.sqrt (3 * ib.C_F))) /
          (ib.c_F / 512) ^ (3 / 2 : ℝ)) * ε ^ (1 / 4 : ℝ)) +
        (4 * 9 * Real.exp (1 / 4 : ℝ) * ib.C_F / (ib.c_F / 1024) ^ (3 / 2 : ℝ)) * ε ^ (1 / 4 : ℝ) :=
        add_le_add (add_le_add (add_le_add hterm1 hA_14) hB.2) htb_14
    _ = _ := by ring

private lemma case2_P0_branch_upper {lp : LienardParams} {wr : WellRootData lp}
    {σ_s a z₀ m z₁ C_F2 K_Z_bd C_tail c_edge : ℝ}
    (ib : InnerBounds lp a z₀) (hσs : σ_s = 1 ∨ σ_s = -1)
    (he_bd : ib.e ≤ Real.sqrt (ib.c_F / 512) / 8)
    (ha_pos : 0 < a) (hd_ne : lp.d ≠ 0) (hL_eq : wr.L = a ^ lp.k) (hL_le : wr.L ≤ lp.σ / 2)
    (hk_icc : lp.k ∈ Set.Icc (7 / 4 : ℝ) (9 / 4))
    (ham : a < m) (hz₁_eq : z₁ = a * (1 + Real.sqrt (m / a - 1)))
    (hε_le : m / a - 1 ≤ 1 / 4) (hz₁z₀ : z₁ < z₀) (hzk_sig : z₁ ^ lp.k ≤ lp.σ)
    (hF2 : ∀ z ∈ Set.Icc a (2 * a), |lpFSecondExpr lp z| ≤ C_F2 * lp.σ / a)
    (hc_edge_eq : c_edge = (3 / 2 : ℝ) ^ (-9 / 4 : ℝ) / Real.sqrt (6 * ib.C_F))
    (hKZ_ge : 3 * (Real.exp (1 / 2 : ℝ) * (C_F2 + 9 * ib.e * Real.sqrt (3 * ib.C_F))) /
      (ib.c_F / 512) ^ (3 / 2 : ℝ) ≤ K_Z_bd)
    (hCtail_eq : C_tail = 4 * 9 * Real.exp (1 / 4 : ℝ) * ib.C_F / (ib.c_F / 1024) ^ (3 / 2 : ℝ))
    (hK_sm : K_Z_bd * (m / a - 1) ^ (1 / 4 : ℝ) ≤ c_edge / 4)
    (hT_sm : C_tail * (m / a - 1) ^ (7 / 8 : ℝ) ≤ c_edge / 4) :
    let p_P0 : ℝ → ℝ := fun z => wr.L * z ^ (-lp.k)
    lp.δ * (-(z₁ - a) * p_P0 z₁ / vBranch lp σ_s z₁ m +
      (∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
        ((m - a) * r * deriv p_P0 (a + (m - a) * r)) / vTilde lp σ_s a r m -
          p_P0 (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3) +
      (m - a) * ∫ z in z₁..z₀,
        -(p_P0 z * deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m ^ 3)) ≤ -c_edge / 2 := by
  set ε := m / a - 1
  have hε_pos : 0 < ε := by dsimp [ε]; rw [sub_pos, lt_div_iff₀ ha_pos, one_mul]; exact ham
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hma_eq : m - a = a * ε := by dsimp [ε]; field_simp [ha_pos.ne']
  have hz₁_sub : z₁ - a = a * Real.sqrt ε := by rw [hz₁_eq]; ring
  have hrt_le : Real.sqrt ε ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith : ε ≤ (1 / 2) ^ 2)
  have hε_le_rt : ε ≤ (1 / 2) * Real.sqrt ε := by
    calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
      _ ≤ (1 / 2) * Real.sqrt ε := mul_le_mul_of_nonneg_right hrt_le (Real.sqrt_nonneg _)
  have hmz₁ : m < z₁ := sub_pos.1 (by
    rw [show z₁ - m = (z₁ - a) - (m - a) by ring, hma_eq, hz₁_sub]; nlinarith [ha_pos, hε_le_rt])
  have hza_pos : 0 < z₁ - a := by linarith [hma_pos, hmz₁]
  have hz₁_pos : 0 < z₁ := by linarith [ha_pos, hza_pos]
  have hr₁_gt : 1 < (z₁ - a) / (m - a) := by rw [one_lt_div hma_pos]; linarith [hmz₁]
  have hr₁_end : a + (m - a) * ((z₁ - a) / (m - a)) = z₁ := by field_simp [hma_pos.ne']; ring
  let p_P0 : ℝ → ℝ := fun z => wr.L * z ^ (-lp.k)
  have hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) p_P0 (Set.Ioi 0) :=
    contDiffOn_const.mul fun x hx => (Real.contDiffAt_rpow_const_of_ne hx.ne').contDiffWithinAt
  have hp_bd : ∀ z ∈ Set.Icc m z₀, |p_P0 z| ≤ 1 := fun z hz => by
    have hz_pos : 0 < z := ha_pos.trans (ham.trans_le hz.1)
    have hnn : 0 ≤ p_P0 z := mul_nonneg wr.hL_nonneg (Real.rpow_nonneg hz_pos.le _)
    have hle : p_P0 z ≤ 1 := by
      dsimp [p_P0]; rw [hL_eq, Real.rpow_neg hz_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hz_pos _)]
      exact Real.rpow_le_rpow ha_pos.le (ham.trans_le hz.1).le lp.hk_pos.le
    rw [abs_of_nonneg hnn]; exact hle
  have hp_z1_lo : (3 / 2 : ℝ) ^ (-9 / 4 : ℝ) ≤ p_P0 z₁ := by
    dsimp [p_P0]; rw [hL_eq, Real.rpow_neg hz₁_pos.le, ← div_eq_mul_inv, ← Real.div_rpow ha_pos.le hz₁_pos.le]
    have hrat_eq : a / z₁ = (1 + Real.sqrt ε)⁻¹ := by
      rw [hz₁_eq]; field_simp [ha_pos.ne']
    rw [hrat_eq, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    have h1 : (3 / 2 : ℝ) ^ (-lp.k) ≤ (1 + Real.sqrt ε) ^ (-lp.k) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (by linarith [hrt_le]) lp.hk_pos.le)
    have h2 : (3 / 2 : ℝ) ^ (-9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ (-lp.k) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2) (by linarith [hk_icc.2])
    exact h2.trans h1
  have hvb_hi := (case2_vBranch_at_z1_bounds ib hσs ha_pos ham hz₁_eq hε_le hz₁z₀ hzk_sig).2
  have hv_pos := vBranch_pos ib hσs ham hmz₁ hz₁z₀.le
  have hterm1 : lp.δ * (-(z₁ - a) * p_P0 z₁ / vBranch lp σ_s z₁ m) ≤ -c_edge := by
    rw [show lp.δ * (-(z₁ - a) * p_P0 z₁ / vBranch lp σ_s z₁ m) = -(lp.δ * (z₁ - a) * p_P0 z₁ / vBranch lp σ_s z₁ m) by ring]
    have hpos_edge : c_edge ≤ lp.δ * (z₁ - a) * p_P0 z₁ / vBranch lp σ_s z₁ m := by
      have hdz_nn : 0 ≤ lp.δ * (z₁ - a) := mul_nonneg lp.hδ_pos.le hza_pos.le
      have hrp_nn : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (-9 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
      calc c_edge = (lp.δ * (z₁ - a) * (3 / 2 : ℝ) ^ (-9 / 4 : ℝ)) / (Real.sqrt (6 * ib.C_F) * lp.δ * (z₁ - a)) := by
            rw [hc_edge_eq]; field_simp [lp.hδ_pos.ne', hza_pos.ne']
        _ ≤ (lp.δ * (z₁ - a) * p_P0 z₁) / vBranch lp σ_s z₁ m :=
          div_le_div₀ (mul_nonneg hdz_nn (hrp_nn.trans hp_z1_lo)) (mul_le_mul_of_nonneg_left hp_z1_lo hdz_nn) hv_pos hvb_hi
    linarith
  have hi_B := case2_inner_B_bound ib hσs he_bd ha_pos hd_ne hL_eq hL_le ham hz₁_eq hε_le hz₁z₀ hF2 hp_cd
    zero_le_one fun z hz => hp_bd z ⟨hz.1, hz.2.trans hz₁z₀.le⟩
  have hi_diff := (case2_inner_hasDerivAt ib hσs ham hmz₁ hz₁z₀ hp_cd).1
  have hi_A : IntervalIntegrable
      (fun r => ((m - a) * r * deriv p_P0 (a + (m - a) * r)) / vTilde lp σ_s a r m)
      volume 1 ((z₁ - a) / (m - a)) := by
    refine ((hi_diff.const_mul (m - a)).add hi_B.1).congr fun r _ => ?_
    have hm_inv : (m - a) * ((m - a) * vTilde lp σ_s a r m ^ 3)⁻¹ = (vTilde lp σ_s a r m ^ 3)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hma_pos.ne', one_mul]
    dsimp only; simp only [div_eq_mul_inv]; rw [mul_sub]
    rw [show (m - a) * (p_P0 (a + (m - a) * r) * ZTilde lp σ_s a r m * ((m - a) * vTilde lp σ_s a r m ^ 3)⁻¹) =
        p_P0 (a + (m - a) * r) * ZTilde lp σ_s a r m * ((m - a) * ((m - a) * vTilde lp σ_s a r m ^ 3)⁻¹) by ring, hm_inv]
    ring
  have hA_nonpos : ∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
      ((m - a) * r * deriv p_P0 (a + (m - a) * r)) / vTilde lp σ_s a r m ≤ 0 := by
    rw [intervalIntegral.integral_of_le hr₁_gt.le]
    refine setIntegral_nonpos measurableSet_Ioc fun r hr => ?_
    have hr_pos : 0 < r := zero_lt_one.trans hr.1
    have hzr_pos : 0 < a + (m - a) * r := by nlinarith [ha_pos, hma_pos, hr.1]
    have hd_neg : deriv p_P0 (a + (m - a) * r) ≤ 0 := by
      have hd_eq := (Real.hasDerivAt_rpow_const (p := -lp.k) (Or.inl hzr_pos.ne')).const_mul wr.L
      rw [hd_eq.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos wr.hL_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 lp.hk_pos.le) (Real.rpow_nonneg hzr_pos.le _))
    have hzr_le : a + (m - a) * r ≤ z₀ := by
      calc a + (m - a) * r ≤ a + (m - a) * ((z₁ - a) / (m - a)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hr.2 hma_pos.le)
        _ = z₁ := hr₁_end
        _ ≤ z₀ := hz₁z₀.le
    have hv_nn : 0 ≤ vTilde lp σ_s a r m := (vTilde_pos ib hσs ham hr.1 hzr_le).le
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hma_pos.le hr_pos.le) hd_neg) hv_nn
  have hB_abs : lp.δ * |∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
      p_P0 (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3| ≤ c_edge / 4 := by
    calc lp.δ * |∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
            p_P0 (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3|
        ≤ 1 * _ * ε ^ (1 / 4 : ℝ) := hi_B.2
      _ ≤ K_Z_bd * ε ^ (1 / 4 : ℝ) := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hKZ_ge (Real.rpow_nonneg hε_pos.le _)
      _ ≤ c_edge / 4 := hK_sm
  have htail_abs : lp.δ * |(m - a) * ∫ z in z₁..z₀,
      -(p_P0 z * deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m ^ 3)| ≤ c_edge / 4 := by
    have hi_tl := (case2_tail_hasDerivAt ib hσs he_bd ham hmz₁ hz₁z₀ hp_cd).1
    have htb := case2_tail_deriv_bound ib hσs he_bd ha_pos hL_eq hL_le ham hmz₁ hz₁z₀ hz₁_eq
      hε_le (fun z hz => hp_bd z ⟨hmz₁.le.trans hz.1, hz.2⟩) hi_tl
    rw [← hCtail_eq] at htb; exact htb.trans hT_sm
  dsimp only
  rw [mul_add, mul_add, intervalIntegral.integral_sub hi_A hi_B.1, mul_sub]
  have hA_lp := mul_nonpos_of_nonneg_of_nonpos lp.hδ_pos.le hA_nonpos
  have hB_lp : -(lp.δ * ∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
      p_P0 (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3) ≤ c_edge / 4 := by
    have := mul_le_mul_of_nonneg_left (neg_le_abs (∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
      p_P0 (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3)) lp.hδ_pos.le
    linarith
  have hT_lp := (mul_le_mul_of_nonneg_left (le_abs_self _) lp.hδ_pos.le).trans htail_abs
  linarith

lemma case2_P0_deriv_upper (ctx : Case2Ctx) :
    ∃ c_P0' > (0 : ℝ), ∀ᶠ n in atTop,
      DifferentiableAt ℝ (P0_val (ctx.seq.lp n) (ctx.seq.wr n) ctx.z₀) (ctx.seq.m n) ∧
      (ctx.seq.m n - ctx.seq.a n) * (ctx.seq.lp n).δ *
        deriv (P0_val (ctx.seq.lp n) (ctx.seq.wr n) ctx.z₀) (ctx.seq.m n) ≤ -c_P0' := by
  let cs := ctx.seq
  obtain ⟨C_F2, hCF2_pos, hF2_ev⟩ := case2_F_second_bound_ev cs
  obtain ⟨_, hak_sig0, hL_half_ev⟩ := case2_L_div_sigma_tendsto_zero cs
  let c_edge : ℝ := (3 / 2 : ℝ) ^ (-9 / 4 : ℝ) / Real.sqrt (6 * ctx.C_F)
  have hc_edge_pos : 0 < c_edge := div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.sqrt_pos.2 (mul_pos (by norm_num) ctx.hCF_pos))
  let K_Z_bd : ℝ := 3 * (Real.exp (1 / 2 : ℝ) * (C_F2 + 9 * Real.sqrt (3 * ctx.C_F))) /
    (ctx.c_F / 512) ^ (3 / 2 : ℝ)
  let C_tail : ℝ := 4 * 9 * Real.exp (1 / 4 : ℝ) * ctx.C_F / (ctx.c_F / 1024) ^ (3 / 2 : ℝ)
  have := ctx.hcF_pos; have := ctx.hCF_pos
  refine ⟨c_edge, hc_edge_pos, ?_⟩
  have h14 : ∀ᶠ n in atTop, K_Z_bd * (cs.eps n) ^ (1 / 4 : ℝ) < c_edge / 4 := by
    have h0 : Tendsto (fun n => K_Z_bd * (cs.eps n) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
      simpa using (cs.eps_tendsto_zero.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))).const_mul K_Z_bd
    exact h0 (Iio_mem_nhds (div_pos hc_edge_pos (by norm_num : (0 : ℝ) < 4)))
  have h78 : ∀ᶠ n in atTop, C_tail * (cs.eps n) ^ (7 / 8 : ℝ) < c_edge / 4 := by
    have h0 : Tendsto (fun n => C_tail * (cs.eps n) ^ (7 / 8 : ℝ)) atTop (𝓝 0) := by
      simpa using (cs.eps_tendsto_zero.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 7 / 8))).const_mul C_tail
    exact h0 (Iio_mem_nhds (div_pos hc_edge_pos (by norm_num : (0 : ℝ) < 4)))
  filter_upwards [cs.a_pos_and_d_ne_ev, hF2_ev, hL_half_ev,
    hak_sig0 (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    cs.eps_tendsto_zero (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    cs.a_tendsto_zero (Iio_mem_nhds (half_pos ctx.hz0_pos)),
    ctx.he0 (Iio_mem_nhds (lt_min (div_pos (Real.sqrt_pos.2 (div_pos ctx.hcF_pos (by norm_num : (0 : ℝ) < 512))) (by norm_num : (0 : ℝ) < 8)) one_pos)),
    h14, h78] with n ⟨ha_pos, hd_ne, hL_eq, hε_pos⟩ ⟨hk_icc, _, _, _, _, hF2⟩ hL_le hak_sig hε_lt ha_2 he_sm hK_sm hT_sm
  let lp := cs.lp n; let a := cs.a n; let m := cs.m n; let ε := cs.eps n
  change a < ctx.z₀ / 2 at ha_2; change ε < 1 / 4 at hε_lt
  change lp.k ∈ Set.Icc (7 / 4 : ℝ) (9 / 4) at hk_icc
  let z₁ := a * (1 + Real.sqrt ε)
  have ham : a < m := cs.hm_gt n
  have hmz₀ : m < ctx.z₀ := ctx.hm_z0 n
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hma_eq : m - a = a * ε := by dsimp [ε, Case2Seq.eps, a, m]; field_simp [ha_pos.ne']
  have hz₁_sub : z₁ - a = a * Real.sqrt ε := by dsimp [z₁]; ring
  have hrt_le : Real.sqrt ε ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith : ε ≤ (1 / 2) ^ 2)
  have hε_le_rt : ε ≤ (1 / 2) * Real.sqrt ε := by
    calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
      _ ≤ (1 / 2) * Real.sqrt ε := mul_le_mul_of_nonneg_right hrt_le (Real.sqrt_nonneg _)
  have hmz₁ : m < z₁ := sub_pos.1 (by
    rw [show z₁ - m = (z₁ - a) - (m - a) by ring, hma_eq, hz₁_sub]; nlinarith [ha_pos, hε_le_rt])
  have hz₁_2a : z₁ ≤ 2 * a := by nlinarith [hz₁_sub, hrt_le, ha_pos]
  have ha2' : a < ctx.z₀ / 2 := ha_2
  have hz₁z₀ : z₁ < ctx.z₀ := hz₁_2a.trans_lt (by linarith [ha2'])
  have hzk_sig : z₁ ^ lp.k ≤ lp.σ := by
    have h1 := Real.rpow_le_rpow (by linarith [ha_pos, hma_pos, hmz₁]) hz₁_2a lp.hk_pos.le
    have h2 : (2 : ℝ) ^ lp.k ≤ 8 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (hk_icc.2.trans (by norm_num : (9 / 4 : ℝ) ≤ 3))).trans (by norm_num)
    rw [Real.mul_rpow two_pos.le ha_pos.le] at h1
    have h3 : a ^ lp.k ≤ lp.σ / 8 := by
      change a ^ lp.k / lp.σ < (1 / 8 : ℝ) at hak_sig
      have hdiv := (div_lt_iff₀ lp.hσ_pos).1 hak_sig
      linarith
    calc z₁ ^ lp.k ≤ (2 : ℝ) ^ lp.k * a ^ lp.k := h1
      _ ≤ 8 * (lp.σ / 8) := mul_le_mul h2 h3 (Real.rpow_nonneg ha_pos.le _) (by norm_num)
      _ = lp.σ := by ring
  let p_P0 : ℝ → ℝ := fun z => (cs.wr n).L * z ^ (-lp.k)
  have hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) p_P0 (Set.Ioi 0) :=
    contDiffOn_const.mul fun x hx => (Real.contDiffAt_rpow_const_of_ne hx.ne').contDiffWithinAt
  have hev_P0 : P0_val lp (cs.wr n) ctx.z₀ =ᶠ[𝓝 m]
      fun x => ∫ z in x..ctx.z₀, p_P0 z * (1 / vPos lp z x + 1 / vNeg lp z x) := by
    filter_upwards [Ioo_mem_nhds ham hmz₀] with x hx
    dsimp [P0_val]; rw [T_int_eq_add (ctx.ib n) hx.1 hx.2 (-1)]
    have hi1 := (T_int_weight_integrable (ctx.ib n) (Or.inl rfl) hx.1 hx.2 le_rfl (-1)).const_mul (cs.wr n).L
    have hi2 := (T_int_weight_integrable (ctx.ib n) (Or.inr rfl) hx.1 hx.2 le_rfl (-1)).const_mul (cs.wr n).L
    have he1 : (cs.wr n).L * ∫ z in x..ctx.z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vPos lp z x =
        ∫ z in x..ctx.z₀, (cs.wr n).L * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vPos lp z x) :=
      (intervalIntegral.integral_const_mul _ _).symm
    have he2 : (cs.wr n).L * ∫ z in x..ctx.z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vNeg lp z x =
        ∫ z in x..ctx.z₀, (cs.wr n).L * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vNeg lp z x) :=
      (intervalIntegral.integral_const_mul _ _).symm
    change (cs.wr n).L * ((∫ z in x..ctx.z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vPos lp z x) +
      (∫ z in x..ctx.z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vNeg lp z x)) = _
    dsimp only [vPos, vNeg] at *
    rw [mul_add, he1, he2, ← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun z _ => ?_
    dsimp [p_P0]; rw [Int.cast_neg, Int.cast_one, mul_neg_one]; ring
  have he_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by
    rw [ctx.hcF_eq n]; exact (lt_of_lt_of_le he_sm (min_le_left _ _)).le
  have hder_P0 := (case2_weighted_T_hasDerivAt (ctx.ib n) he_bd' ham hmz₁ hz₁z₀ hp_cd).congr_of_eventuallyEq hev_P0
  have he1 : (ctx.ib n).e ≤ 1 := (lt_of_lt_of_le he_sm (min_le_right _ _)).le
  have hKZ_ge : 3 * (Real.exp (1 / 2 : ℝ) * (C_F2 + 9 * (ctx.ib n).e * Real.sqrt (3 * (ctx.ib n).C_F))) /
      ((ctx.ib n).c_F / 512) ^ (3 / 2 : ℝ) ≤ K_Z_bd := by
    rw [ctx.hcF_eq n, ctx.hCF_eq n]; dsimp [K_Z_bd]
    have h9 : 9 * (ctx.ib n).e * Real.sqrt (3 * ctx.C_F) ≤ 9 * Real.sqrt (3 * ctx.C_F) := by
      have := Real.sqrt_nonneg (3 * ctx.C_F); nlinarith [he1]
    have := ctx.hcF_pos
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le) (by norm_num)) (by positivity)
  have hCtail_eq : C_tail = 4 * 9 * Real.exp (1 / 4 : ℝ) * (ctx.ib n).C_F / ((ctx.ib n).c_F / 1024) ^ (3 / 2 : ℝ) := by
    rw [ctx.hcF_eq n, ctx.hCF_eq n]
  have hc_edge_eq : c_edge = (3 / 2 : ℝ) ^ (-9 / 4 : ℝ) / Real.sqrt (6 * (ctx.ib n).C_F) := by
    rw [ctx.hCF_eq n]
  have hb1 := case2_P0_branch_upper (ctx.ib n) (Or.inl rfl) he_bd' ha_pos hd_ne hL_eq hL_le hk_icc
    ham rfl hε_lt.le hz₁z₀ hzk_sig hF2 hc_edge_eq hKZ_ge hCtail_eq hK_sm.le hT_sm.le
  have hb2 := case2_P0_branch_upper (ctx.ib n) (Or.inr rfl) he_bd' ha_pos hd_ne hL_eq hL_le hk_icc
    ham rfl hε_lt.le hz₁z₀ hzk_sig hF2 hc_edge_eq hKZ_ge hCtail_eq hK_sm.le hT_sm.le
  let d_br (σ_s : ℝ) : ℝ :=
    -(z₁ - a) * p_P0 z₁ / vBranch lp σ_s z₁ m +
    (∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
      ((m - a) * r * deriv p_P0 (a + (m - a) * r)) / vTilde lp σ_s a r m -
        p_P0 (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3) +
    (m - a) * ∫ z in z₁..ctx.z₀,
      -(p_P0 z * deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m ^ 3)
  have hm_der : (m - a) * lp.δ * deriv (P0_val lp (cs.wr n) ctx.z₀) m = lp.δ * d_br 1 + lp.δ * d_br (-1) := by
    rw [hder_P0.deriv]; dsimp only [d_br]
    rw [mul_assoc, mul_comm lp.δ, ← mul_assoc, mul_div_cancel₀ _ hma_pos.ne']; ring
  change lp.δ * d_br 1 ≤ -c_edge / 2 at hb1
  change lp.δ * d_br (-1) ≤ -c_edge / 2 at hb2
  exact ⟨hder_P0.differentiableAt, by linarith [hb1, hb2, hm_der]⟩

lemma case2_H1_deriv_bound (ctx : Case2Ctx) :
    ∃ C_H1' > (0 : ℝ), ∀ᶠ n in atTop,
      DifferentiableAt ℝ (H1_val (ctx.seq.lp n) (ctx.seq.wr n) ctx.z₀) (ctx.seq.m n) ∧
      (ctx.seq.m n - ctx.seq.a n) * (ctx.seq.lp n).δ *
        |deriv (H1_val (ctx.seq.lp n) (ctx.seq.wr n) ctx.z₀) (ctx.seq.m n)| ≤
        C_H1' * (ctx.seq.eps n) ^ (1 / 4 : ℝ) := by
  let cs := ctx.seq
  obtain ⟨C_F2, _, hF2_ev⟩ := case2_F_second_bound_ev cs
  obtain ⟨_, hak_sig0, hL_half_ev⟩ := case2_L_div_sigma_tendsto_zero cs
  let c_tv := Real.sqrt (ctx.c_F / 1024); let c_v := Real.sqrt (ctx.c_F / 512)
  let K_Z_bd : ℝ := 3 * (Real.exp (1 / 2 : ℝ) * (C_F2 + 9 * Real.sqrt (3 * ctx.C_F))) /
    (ctx.c_F / 512) ^ (3 / 2 : ℝ)
  let C_tail : ℝ := 4 * 9 * Real.exp (1 / 4 : ℝ) * ctx.C_F / (ctx.c_F / 1024) ^ (3 / 2 : ℝ)
  let C_br : ℝ := 3 / c_tv + 2 * 3 / c_v + 1 * K_Z_bd + C_tail
  have := ctx.hcF_pos; have := ctx.hCF_pos
  have hc_v_pos : 0 < c_v := Real.sqrt_pos.2 (div_pos ctx.hcF_pos (by norm_num))
  refine ⟨2 * C_br, by dsimp [C_br, c_tv, c_v, K_Z_bd, C_tail]; positivity, ?_⟩
  filter_upwards [cs.a_pos_and_d_ne_ev, hF2_ev, hL_half_ev,
    hak_sig0 (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    cs.eps_tendsto_zero (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    cs.a_tendsto_zero (Iio_mem_nhds (half_pos ctx.hz0_pos)),
    ctx.he0 (Iio_mem_nhds (lt_min (div_pos hc_v_pos (by norm_num : (0 : ℝ) < 8)) one_pos))] with
    n ⟨ha_pos, hd_ne, hL_eq, hε_pos⟩ ⟨hk_icc, _, _, _, _, hF2⟩ hL_le hak_sig hε_lt ha_2 he_sm
  let lp := cs.lp n; let a := cs.a n; let m := cs.m n; let ε := cs.eps n
  change a < ctx.z₀ / 2 at ha_2; change ε < 1 / 4 at hε_lt
  change lp.k ∈ Set.Icc (7 / 4 : ℝ) (9 / 4) at hk_icc
  let z₁ := a * (1 + Real.sqrt ε)
  have ham : a < m := cs.hm_gt n
  have hmz₀ : m < ctx.z₀ := ctx.hm_z0 n
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hma_eq : m - a = a * ε := by dsimp [ε, Case2Seq.eps, a, m]; field_simp [ha_pos.ne']
  have hz₁_sub : z₁ - a = a * Real.sqrt ε := by dsimp [z₁]; ring
  have hrt_le : Real.sqrt ε ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith : ε ≤ (1 / 2) ^ 2)
  have hε_le_rt : ε ≤ (1 / 2) * Real.sqrt ε := by
    calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
      _ ≤ (1 / 2) * Real.sqrt ε := mul_le_mul_of_nonneg_right hrt_le (Real.sqrt_nonneg _)
  have hmz₁ : m < z₁ := sub_pos.1 (by
    rw [show z₁ - m = (z₁ - a) - (m - a) by ring, hma_eq, hz₁_sub]; nlinarith [ha_pos, hε_le_rt])
  have hz₁_2a : z₁ ≤ 2 * a := by nlinarith [hz₁_sub, hrt_le, ha_pos]
  have ha2' : a < ctx.z₀ / 2 := ha_2
  have hz₁z₀ : z₁ < ctx.z₀ := hz₁_2a.trans_lt (by linarith [ha2'])
  have hzk_sig : z₁ ^ lp.k ≤ lp.σ := by
    have h1 := Real.rpow_le_rpow (by linarith [ha_pos, hma_pos, hmz₁]) hz₁_2a lp.hk_pos.le
    have h2 : (2 : ℝ) ^ lp.k ≤ 8 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (hk_icc.2.trans (by norm_num : (9 / 4 : ℝ) ≤ 3))).trans (by norm_num)
    rw [Real.mul_rpow two_pos.le ha_pos.le] at h1
    have h3 : a ^ lp.k ≤ lp.σ / 8 := by
      change a ^ lp.k / lp.σ < (1 / 8 : ℝ) at hak_sig
      have hdiv := (div_lt_iff₀ lp.hσ_pos).1 hak_sig
      linarith
    calc z₁ ^ lp.k ≤ (2 : ℝ) ^ lp.k * a ^ lp.k := h1
      _ ≤ 8 * (lp.σ / 8) := mul_le_mul h2 h3 (Real.rpow_nonneg ha_pos.le _) (by norm_num)
      _ = lp.σ := by ring
  let p_H1 : ℝ → ℝ := fun z => 1 - (cs.wr n).L * z ^ (-lp.k)
  have hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) p_H1 (Set.Ioi 0) :=
    contDiffOn_const.sub (contDiffOn_const.mul fun x hx => (Real.contDiffAt_rpow_const_of_ne hx.ne').contDiffWithinAt)
  have hev_H1 : H1_val lp (cs.wr n) ctx.z₀ =ᶠ[𝓝 m]
      fun x => ∫ z in x..ctx.z₀, p_H1 z * (1 / vPos lp z x + 1 / vNeg lp z x) := by
    filter_upwards [Ioo_mem_nhds ham hmz₀] with x hx
    dsimp [H1_val, P0_val]; rw [T_int_eq_add (ctx.ib n) hx.1 hx.2 0, T_int_eq_add (ctx.ib n) hx.1 hx.2 (-1)]
    have h_p0 := T_int_weight_integrable (ctx.ib n) (Or.inl rfl) hx.1 hx.2 le_rfl 0
    have h_n0 := T_int_weight_integrable (ctx.ib n) (Or.inr rfl) hx.1 hx.2 le_rfl 0
    have h_pm := (T_int_weight_integrable (ctx.ib n) (Or.inl rfl) hx.1 hx.2 le_rfl (-1)).const_mul (cs.wr n).L
    have h_nm := (T_int_weight_integrable (ctx.ib n) (Or.inr rfl) hx.1 hx.2 le_rfl (-1)).const_mul (cs.wr n).L
    have he1 : (cs.wr n).L * ∫ z in x..ctx.z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vPos lp z x =
        ∫ z in x..ctx.z₀, (cs.wr n).L * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vPos lp z x) :=
      (intervalIntegral.integral_const_mul _ _).symm
    have he2 : (cs.wr n).L * ∫ z in x..ctx.z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vNeg lp z x =
        ∫ z in x..ctx.z₀, (cs.wr n).L * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vNeg lp z x) :=
      (intervalIntegral.integral_const_mul _ _).symm
    change ((∫ z in x..ctx.z₀, z ^ (lp.k * ((0 : ℤ) : ℝ)) / vPos lp z x) +
        (∫ z in x..ctx.z₀, z ^ (lp.k * ((0 : ℤ) : ℝ)) / vNeg lp z x)) -
      (cs.wr n).L * ((∫ z in x..ctx.z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vPos lp z x) +
        (∫ z in x..ctx.z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vNeg lp z x)) = _
    rw [mul_add, he1, he2]
    dsimp only [vPos, vNeg] at *
    have hall := intervalIntegral.integral_add (h_p0.sub h_pm) (h_n0.sub h_nm)
    rw [intervalIntegral.integral_sub h_p0 h_pm, intervalIntegral.integral_sub h_n0 h_nm] at hall
    rw [show (∫ z in x..ctx.z₀, z ^ (lp.k * ((0 : ℤ) : ℝ)) / vBranch lp 1 z x) +
        (∫ z in x..ctx.z₀, z ^ (lp.k * ((0 : ℤ) : ℝ)) / vBranch lp (-1) z x) -
        ((∫ z in x..ctx.z₀, (cs.wr n).L * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp 1 z x)) +
         (∫ z in x..ctx.z₀, (cs.wr n).L * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp (-1) z x))) =
      ((∫ z in x..ctx.z₀, z ^ (lp.k * ((0 : ℤ) : ℝ)) / vBranch lp 1 z x) -
        ∫ z in x..ctx.z₀, (cs.wr n).L * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp 1 z x)) +
      ((∫ z in x..ctx.z₀, z ^ (lp.k * ((0 : ℤ) : ℝ)) / vBranch lp (-1) z x) -
        ∫ z in x..ctx.z₀, (cs.wr n).L * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp (-1) z x)) by ring, ← hall]
    refine intervalIntegral.integral_congr fun z _ => ?_
    dsimp [p_H1]; simp only [Int.cast_zero, mul_zero, Real.rpow_zero, Int.cast_neg, Int.cast_one, mul_neg_one]; ring
  have he_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by
    rw [ctx.hcF_eq n]; exact (lt_of_lt_of_le he_sm (min_le_left _ _)).le
  have hder_H1 := (case2_weighted_T_hasDerivAt (ctx.ib n) he_bd' ham hmz₁ hz₁z₀ hp_cd).congr_of_eventuallyEq hev_H1
  have hp_bd : ∀ z ∈ Set.Icc m ctx.z₀, |p_H1 z| ≤ 1 := fun z hz => by
    have hz_pos : 0 < z := ha_pos.trans (ham.trans_le hz.1)
    have hL1 : (cs.wr n).L * z ^ (-lp.k) ≤ 1 := by
      rw [hL_eq, Real.rpow_neg hz_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hz_pos _)]
      exact Real.rpow_le_rpow ha_pos.le (ham.trans_le hz.1).le lp.hk_pos.le
    rw [abs_of_nonneg (by dsimp [p_H1]; linarith)]; dsimp [p_H1]; linarith [mul_nonneg (cs.wr n).hL_nonneg (Real.rpow_nonneg hz_pos.le (-lp.k))]
  have hp_z1_le : |p_H1 z₁| ≤ 3 * Real.sqrt ε := by
    have hz₁_pos : 0 < z₁ := ha_pos.trans (ham.trans hmz₁)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ lp.k)
      (fun t => lp.k * t ^ (lp.k - 1)) (ham.trans hmz₁)
      (continuousOn_id.rpow_const fun t ht => Or.inl (ha_pos.trans_le ht.1).ne')
      fun t ht => Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans ht.1).ne')
    have hξk : ξ ^ (lp.k - 1) ≤ z₁ ^ (lp.k - 1) :=
      Real.rpow_le_rpow (ha_pos.trans hξ.1).le hξ.2.le (by linarith [hk_icc.1])
    have hzk_sub : z₁ ^ lp.k - a ^ lp.k ≤ 3 * z₁ ^ (lp.k - 1) * (z₁ - a) := by
      have hslope' : z₁ ^ lp.k - a ^ lp.k = lp.k * ξ ^ (lp.k - 1) * (z₁ - a) :=
        ((eq_div_iff (sub_pos.2 (ham.trans hmz₁)).ne').1 hslope).symm
      rw [hslope']
      have hk3 : lp.k ≤ 3 := by dsimp [lp] at hk_icc ⊢; linarith [hk_icc.2]
      nlinarith [mul_le_mul hk3 hξk (Real.rpow_nonneg (ha_pos.trans hξ.1).le _) zero_le_three]
    have hp_z1_nn : 0 ≤ p_H1 z₁ := by
      have hL1 : (cs.wr n).L * z₁ ^ (-lp.k) ≤ 1 := by
        rw [hL_eq, Real.rpow_neg hz₁_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hz₁_pos _)]
        exact Real.rpow_le_rpow ha_pos.le (ham.trans hmz₁).le lp.hk_pos.le
      dsimp [p_H1]; linarith
    rw [abs_of_nonneg hp_z1_nn]
    have hzk_prod : z₁ ^ (lp.k - 1) / z₁ ^ lp.k = z₁⁻¹ := by
      rw [← Real.rpow_sub hz₁_pos, show lp.k - 1 - lp.k = -1 by ring, Real.rpow_neg hz₁_pos.le, Real.rpow_one]
    have ha_ne : a ≠ 0 := ha_pos.ne'
    calc p_H1 z₁ = (z₁ ^ lp.k - a ^ lp.k) / z₁ ^ lp.k := by
          dsimp [p_H1, a, lp]; rw [hL_eq, Real.rpow_neg hz₁_pos.le]; field_simp [(Real.rpow_pos_of_pos hz₁_pos _).ne']
      _ ≤ 3 * (z₁ ^ (lp.k - 1) / z₁ ^ lp.k) * (z₁ - a) :=
          (div_le_div_of_nonneg_right hzk_sub (Real.rpow_pos_of_pos hz₁_pos _).le).trans_eq (by ring)
      _ = 3 * (z₁ - a) / z₁ := by rw [hzk_prod]; ring
      _ ≤ 3 * (a * Real.sqrt ε) / a := by
          rw [hz₁_sub]
          exact div_le_div_of_nonneg_left (by positivity) ha_pos (by nlinarith [hz₁_sub, Real.sqrt_pos.2 hε_pos, ha_pos])
      _ = 3 * Real.sqrt ε := by field_simp [ha_ne]
  have hMd_bd : ∀ z ∈ Set.Icc m z₁, |deriv p_H1 z| ≤ 3 / a := fun z hz => by
    have hz_pos : 0 < z := ha_pos.trans (ham.trans_le hz.1)
    have hd_eq : HasDerivAt p_H1 (-((cs.wr n).L * (-lp.k * z ^ (-lp.k - 1)))) z :=
      ((hasDerivAt_const z 1).sub ((Real.hasDerivAt_rpow_const (p := -lp.k) (Or.inl hz_pos.ne')).const_mul (cs.wr n).L)).congr_deriv (by ring)
    have := lp.hk_pos; have := (cs.wr n).hL_nonneg
    rw [hd_eq.deriv, show -((cs.wr n).L * (-lp.k * z ^ (-lp.k - 1))) = lp.k * (a ^ lp.k / z ^ lp.k) / z by
      rw [hL_eq, show (-lp.k - 1 : ℝ) = -lp.k - 1 by rfl, Real.rpow_sub hz_pos, Real.rpow_neg hz_pos.le, Real.rpow_one]; ring,
      abs_of_nonneg (by positivity)]
    have hrat1 : a ^ lp.k / z ^ lp.k ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hz_pos _)).2
      (Real.rpow_le_rpow ha_pos.le (ham.trans_le hz.1).le lp.hk_pos.le)
    have hk3 : lp.k ≤ 3 := by dsimp [lp] at hk_icc ⊢; linarith [hk_icc.2]
    calc lp.k * (a ^ lp.k / z ^ lp.k) / z ≤ 3 * 1 / a :=
          div_le_div₀ (by norm_num) (mul_le_mul hk3 hrat1 (by positivity) (by norm_num)) ha_pos (ham.trans_le hz.1).le
      _ = 3 / a := by ring
  have he1 : (ctx.ib n).e ≤ 1 := (lt_of_lt_of_le he_sm (min_le_right _ _)).le
  have hKZ_le : 3 * (Real.exp (1 / 2 : ℝ) * (C_F2 + 9 * (ctx.ib n).e * Real.sqrt (3 * (ctx.ib n).C_F))) /
      ((ctx.ib n).c_F / 512) ^ (3 / 2 : ℝ) ≤ K_Z_bd := by
    rw [ctx.hcF_eq n, ctx.hCF_eq n]; dsimp [K_Z_bd]
    have h9 : 9 * (ctx.ib n).e * Real.sqrt (3 * ctx.C_F) ≤ 9 * Real.sqrt (3 * ctx.C_F) := by
      have := Real.sqrt_nonneg (3 * ctx.C_F); nlinarith [he1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le) (by norm_num)) (by positivity)
  have hb1 := case2_branch_abs_bound (ctx.ib n) (Or.inl rfl) he_bd' ha_pos hd_ne hL_eq hL_le ham rfl hε_lt.le
    hz₁z₀ hzk_sig hF2 hp_cd (by norm_num) (by norm_num) zero_le_one hp_z1_le hMd_bd
    (fun z hz => hp_bd z ⟨hz.1, hz.2.trans hz₁z₀.le⟩) (fun z hz => hp_bd z ⟨hmz₁.le.trans hz.1, hz.2⟩)
  have hb2 := case2_branch_abs_bound (ctx.ib n) (Or.inr rfl) he_bd' ha_pos hd_ne hL_eq hL_le ham rfl hε_lt.le
    hz₁z₀ hzk_sig hF2 hp_cd (by norm_num) (by norm_num) zero_le_one hp_z1_le hMd_bd
    (fun z hz => hp_bd z ⟨hz.1, hz.2.trans hz₁z₀.le⟩) (fun z hz => hp_bd z ⟨hmz₁.le.trans hz.1, hz.2⟩)
  rw [ctx.hcF_eq n, ctx.hCF_eq n] at hb1 hb2 hKZ_le
  let d_br (σ_s : ℝ) : ℝ :=
    -(z₁ - a) * p_H1 z₁ / vBranch lp σ_s z₁ m +
    (∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
      ((m - a) * r * deriv p_H1 (a + (m - a) * r)) / vTilde lp σ_s a r m -
        p_H1 (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3) +
    (m - a) * ∫ z in z₁..ctx.z₀,
      -(p_H1 z * deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m ^ 3)
  have hm_der : (m - a) * lp.δ * |deriv (H1_val lp (cs.wr n) ctx.z₀) m| = lp.δ * |d_br 1 + d_br (-1)| := by
    rw [hder_H1.deriv, abs_div, abs_of_pos hma_pos]; dsimp only [d_br]
    calc (m - a) * lp.δ * (|d_br 1 + d_br (-1)| / (m - a))
        = lp.δ * ((m - a) * (|d_br 1 + d_br (-1)| / (m - a))) := by ring
      _ = lp.δ * |d_br 1 + d_br (-1)| := by rw [mul_div_cancel₀ _ hma_pos.ne']
  refine ⟨hder_H1.differentiableAt, ?_⟩
  calc (m - a) * lp.δ * |deriv (H1_val lp (cs.wr n) ctx.z₀) m|
      ≤ lp.δ * |d_br 1| + lp.δ * |d_br (-1)| := by
        rw [hm_der]
        calc lp.δ * |d_br 1 + d_br (-1)| ≤ lp.δ * (|d_br 1| + |d_br (-1)|) :=
              mul_le_mul_of_nonneg_left (abs_add_le _ _) lp.hδ_pos.le
          _ = lp.δ * |d_br 1| + lp.δ * |d_br (-1)| := by ring
    _ ≤ C_br * ε ^ (1 / 4 : ℝ) + C_br * ε ^ (1 / 4 : ℝ) := add_le_add
        (hb1.trans (mul_le_mul_of_nonneg_right (by dsimp [C_br, c_tv, c_v, C_tail]; linarith [hKZ_le]) (Real.rpow_nonneg hε_pos.le _)))
        (hb2.trans (mul_le_mul_of_nonneg_right (by dsimp [C_br, c_tv, c_v, C_tail]; linarith [hKZ_le]) (Real.rpow_nonneg hε_pos.le _)))
    _ = (2 * C_br) * ε ^ (1 / 4 : ℝ) := by ring

lemma case2_J_deriv_bound (ctx : Case2Ctx) :
    ∃ C_J' > (0 : ℝ), ∀ᶠ n in atTop,
      DifferentiableAt ℝ (J_val (ctx.seq.lp n) (ctx.seq.wr n) ctx.z₀) (ctx.seq.m n) ∧
      (ctx.seq.m n - ctx.seq.a n) * (ctx.seq.lp n).δ *
        |deriv (J_val (ctx.seq.lp n) (ctx.seq.wr n) ctx.z₀) (ctx.seq.m n)| ≤
        C_J' * (ctx.seq.eps n) ^ (1 / 4 : ℝ) := by
  let cs := ctx.seq
  obtain ⟨C_F2, _, hF2_ev⟩ := case2_F_second_bound_ev cs
  obtain ⟨_, hak_sig0, hL_half_ev⟩ := case2_L_div_sigma_tendsto_zero cs
  let c_tv := Real.sqrt (ctx.c_F / 1024); let c_v := Real.sqrt (ctx.c_F / 512)
  let K_Z_bd : ℝ := 3 * (Real.exp (1 / 2 : ℝ) * (C_F2 + 9 * Real.sqrt (3 * ctx.C_F))) /
    (ctx.c_F / 512) ^ (3 / 2 : ℝ)
  let C_tail : ℝ := 4 * 9 * Real.exp (1 / 4 : ℝ) * ctx.C_F / (ctx.c_F / 1024) ^ (3 / 2 : ℝ)
  let C_br : ℝ := 80 / c_tv + 2 * 12 / c_v + 80 * K_Z_bd + C_tail
  have := ctx.hcF_pos; have := ctx.hCF_pos
  have hc_v_pos : 0 < c_v := Real.sqrt_pos.2 (div_pos ctx.hcF_pos (by norm_num))
  refine ⟨2 * C_br, by dsimp [C_br, c_tv, c_v, K_Z_bd, C_tail]; positivity, ?_⟩
  filter_upwards [cs.a_pos_and_d_ne_ev, hF2_ev, hL_half_ev,
    hak_sig0 (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    cs.sigma_le_one_ev, cs.eps_tendsto_zero (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    cs.a_tendsto_zero (Iio_mem_nhds (half_pos ctx.hz0_pos)),
    ctx.he0 (Iio_mem_nhds (lt_min (div_pos hc_v_pos (by norm_num : (0 : ℝ) < 8)) one_pos))] with
    n ⟨ha_pos, hd_ne, hL_eq, hε_pos⟩ ⟨hk_icc, _, _, _, _, hF2⟩ hL_le hak_sig hσ_le1 hε_lt ha_2 he_sm
  let lp := cs.lp n; let a := cs.a n; let m := cs.m n; let ε := cs.eps n
  change a < ctx.z₀ / 2 at ha_2; change ε < 1 / 4 at hε_lt
  change lp.k ∈ Set.Icc (7 / 4 : ℝ) (9 / 4) at hk_icc; change lp.σ ≤ 1 at hσ_le1
  let z₁ := a * (1 + Real.sqrt ε)
  have ham : a < m := cs.hm_gt n
  have hmz₀ : m < ctx.z₀ := ctx.hm_z0 n
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hma_eq : m - a = a * ε := by dsimp [ε, Case2Seq.eps, a, m]; field_simp [ha_pos.ne']
  have hz₁_sub : z₁ - a = a * Real.sqrt ε := by dsimp [z₁]; ring
  have hrt_le : Real.sqrt ε ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith : ε ≤ (1 / 2) ^ 2)
  have hε_le_rt : ε ≤ (1 / 2) * Real.sqrt ε := by
    calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
      _ ≤ (1 / 2) * Real.sqrt ε := mul_le_mul_of_nonneg_right hrt_le (Real.sqrt_nonneg _)
  have hmz₁ : m < z₁ := sub_pos.1 (by
    rw [show z₁ - m = (z₁ - a) - (m - a) by ring, hma_eq, hz₁_sub]; nlinarith [ha_pos, hε_le_rt])
  have hz₁_2a : z₁ ≤ 2 * a := by nlinarith [hz₁_sub, hrt_le, ha_pos]
  have ha2' : a < ctx.z₀ / 2 := ha_2
  have hz₁z₀ : z₁ < ctx.z₀ := hz₁_2a.trans_lt (by linarith [ha2'])
  have hak_le1 : a ^ lp.k ≤ 1 := by
    have hdiv := (div_lt_iff₀ lp.hσ_pos).1 hak_sig
    dsimp only [lp, a] at *; linarith [hdiv, hσ_le1]
  have hzk_sig : z₁ ^ lp.k ≤ lp.σ := by
    have h1 := Real.rpow_le_rpow (by linarith [ha_pos, hma_pos, hmz₁]) hz₁_2a lp.hk_pos.le
    have h2 : (2 : ℝ) ^ lp.k ≤ 8 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (hk_icc.2.trans (by norm_num : (9 / 4 : ℝ) ≤ 3))).trans (by norm_num)
    rw [Real.mul_rpow two_pos.le ha_pos.le] at h1
    have h3 : a ^ lp.k ≤ lp.σ / 8 := by
      change a ^ lp.k / lp.σ < (1 / 8 : ℝ) at hak_sig
      have hdiv := (div_lt_iff₀ lp.hσ_pos).1 hak_sig
      linarith
    calc z₁ ^ lp.k ≤ (2 : ℝ) ^ lp.k * a ^ lp.k := h1
      _ ≤ 8 * (lp.σ / 8) := mul_le_mul h2 h3 (Real.rpow_nonneg ha_pos.le _) (by norm_num)
      _ = lp.σ := by ring
  let p_J : ℝ → ℝ := fun z => z ^ lp.k - (cs.wr n).L ^ 2 * z ^ (-lp.k)
  have hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) p_J (Set.Ioi 0) :=
    ContDiffOn.sub (f := fun x : ℝ => x ^ lp.k)
      (fun x hx => (Real.contDiffAt_rpow_const_of_ne hx.ne').contDiffWithinAt)
      (contDiffOn_const.mul fun x hx => (Real.contDiffAt_rpow_const_of_ne hx.ne').contDiffWithinAt)
  have hev_J : J_val lp (cs.wr n) ctx.z₀ =ᶠ[𝓝 m]
      fun x => ∫ z in x..ctx.z₀, p_J z * (1 / vPos lp z x + 1 / vNeg lp z x) := by
    filter_upwards [Ioo_mem_nhds ham hmz₀] with x hx
    dsimp [J_val, P0_val]; rw [T_int_eq_add (ctx.ib n) hx.1 hx.2 1, T_int_eq_add (ctx.ib n) hx.1 hx.2 (-1)]
    have h_p1 := T_int_weight_integrable (ctx.ib n) (Or.inl rfl) hx.1 hx.2 le_rfl 1
    have h_n1 := T_int_weight_integrable (ctx.ib n) (Or.inr rfl) hx.1 hx.2 le_rfl 1
    have h_pm := (T_int_weight_integrable (ctx.ib n) (Or.inl rfl) hx.1 hx.2 le_rfl (-1)).const_mul ((cs.wr n).L ^ 2)
    have h_nm := (T_int_weight_integrable (ctx.ib n) (Or.inr rfl) hx.1 hx.2 le_rfl (-1)).const_mul ((cs.wr n).L ^ 2)
    have he1 : (cs.wr n).L * ((cs.wr n).L * ∫ z in x..ctx.z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vPos lp z x) =
        ∫ z in x..ctx.z₀, (cs.wr n).L ^ 2 * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vPos lp z x) := by
      rw [← mul_assoc, ← sq, ← intervalIntegral.integral_const_mul]
    have he2 : (cs.wr n).L * ((cs.wr n).L * ∫ z in x..ctx.z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vNeg lp z x) =
        ∫ z in x..ctx.z₀, (cs.wr n).L ^ 2 * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vNeg lp z x) := by
      rw [← mul_assoc, ← sq, ← intervalIntegral.integral_const_mul]
    change ((∫ z in x..ctx.z₀, z ^ (lp.k * ((1 : ℤ) : ℝ)) / vPos lp z x) +
        (∫ z in x..ctx.z₀, z ^ (lp.k * ((1 : ℤ) : ℝ)) / vNeg lp z x)) -
      (cs.wr n).L * ((cs.wr n).L * ((∫ z in x..ctx.z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vPos lp z x) +
        (∫ z in x..ctx.z₀, z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vNeg lp z x))) = _
    rw [mul_add, mul_add, he1, he2]
    dsimp only [vPos, vNeg] at *
    have hall := intervalIntegral.integral_add (h_p1.sub h_pm) (h_n1.sub h_nm)
    rw [intervalIntegral.integral_sub h_p1 h_pm, intervalIntegral.integral_sub h_n1 h_nm] at hall
    rw [show (∫ z in x..ctx.z₀, z ^ (lp.k * ((1 : ℤ) : ℝ)) / vBranch lp 1 z x) +
        (∫ z in x..ctx.z₀, z ^ (lp.k * ((1 : ℤ) : ℝ)) / vBranch lp (-1) z x) -
        ((∫ z in x..ctx.z₀, (cs.wr n).L ^ 2 * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp 1 z x)) +
         (∫ z in x..ctx.z₀, (cs.wr n).L ^ 2 * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp (-1) z x))) =
      ((∫ z in x..ctx.z₀, z ^ (lp.k * ((1 : ℤ) : ℝ)) / vBranch lp 1 z x) -
        ∫ z in x..ctx.z₀, (cs.wr n).L ^ 2 * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp 1 z x)) +
      ((∫ z in x..ctx.z₀, z ^ (lp.k * ((1 : ℤ) : ℝ)) / vBranch lp (-1) z x) -
        ∫ z in x..ctx.z₀, (cs.wr n).L ^ 2 * (z ^ (lp.k * ((-1 : ℤ) : ℝ)) / vBranch lp (-1) z x)) by ring, ← hall]
    refine intervalIntegral.integral_congr fun z _ => ?_
    dsimp [p_J]; simp only [Int.cast_one, mul_one, Int.cast_neg, mul_neg_one]; ring
  have he_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by
    rw [ctx.hcF_eq n]; exact (lt_of_lt_of_le he_sm (min_le_left _ _)).le
  have hder_J := (case2_weighted_T_hasDerivAt (ctx.ib n) he_bd' ham hmz₁ hz₁z₀ hp_cd).congr_of_eventuallyEq hev_J
  have hak1 : a ^ (lp.k - 1) * a = a ^ lp.k := by
    calc a ^ (lp.k - 1) * a = a ^ (lp.k - 1) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = a ^ ((lp.k - 1) + 1) := (Real.rpow_add ha_pos (lp.k - 1) 1).symm
      _ = a ^ lp.k := by ring_nf
  have hp_in_bd : ∀ z ∈ Set.Icc m z₁, |p_J z| ≤ 80 := fun z hz => by
    have hza : a < z := ham.trans_le hz.1
    have hz_pos : 0 < z := ha_pos.trans hza
    have hnn : 0 ≤ p_J z := by
      dsimp [p_J]; rw [hL_eq, Real.rpow_neg hz_pos.le, ← div_eq_mul_inv, sub_nonneg, div_le_iff₀ (Real.rpow_pos_of_pos hz_pos _)]
      calc (a ^ lp.k) ^ 2 ≤ (z ^ lp.k) ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg ha_pos.le _)
            (Real.rpow_le_rpow ha_pos.le hza.le lp.hk_pos.le) 2
        _ = z ^ lp.k * z ^ lp.k := by ring
    have hnum := case2_J_num_inner ha_pos hL_eq hk_icc.1 hk_icc.2 hza (hz.2.trans hz₁_2a)
    rw [abs_of_nonneg hnn]
    calc p_J z = z ^ lp.k - (cs.wr n).L ^ 2 * z ^ (lp.k * ((-1 : ℤ) : ℝ)) := by
          dsimp [p_J]; simp only [Int.cast_neg, Int.cast_one, mul_neg_one]
      _ ≤ 80 * a ^ (lp.k - 1) * (z - a) := hnum
      _ ≤ 80 * a ^ (lp.k - 1) * a := mul_le_mul_of_nonneg_left (by linarith [hz.2, hz₁_2a]) (by positivity)
      _ = 80 * (a ^ (lp.k - 1) * a) := by ring
      _ = 80 * a ^ lp.k := by rw [hak1]
      _ ≤ 80 * 1 := mul_le_mul_of_nonneg_left hak_le1 (by norm_num)
      _ = 80 := by ring
  have hp_z1_le : |p_J z₁| ≤ 80 * Real.sqrt ε := by
    have hza : a < z₁ := ham.trans hmz₁
    have hz₁_pos : 0 < z₁ := ha_pos.trans hza
    have hnn : 0 ≤ p_J z₁ := by
      dsimp [p_J]; rw [hL_eq, Real.rpow_neg hz₁_pos.le, ← div_eq_mul_inv, sub_nonneg, div_le_iff₀ (Real.rpow_pos_of_pos hz₁_pos _)]
      calc (a ^ lp.k) ^ 2 ≤ (z₁ ^ lp.k) ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg ha_pos.le _)
            (Real.rpow_le_rpow ha_pos.le hza.le lp.hk_pos.le) 2
        _ = z₁ ^ lp.k * z₁ ^ lp.k := by ring
    have hnum := case2_J_num_inner ha_pos hL_eq hk_icc.1 hk_icc.2 hza hz₁_2a
    rw [abs_of_nonneg hnn]
    calc p_J z₁ = z₁ ^ lp.k - (cs.wr n).L ^ 2 * z₁ ^ (lp.k * ((-1 : ℤ) : ℝ)) := by
          dsimp [p_J]; simp only [Int.cast_neg, Int.cast_one, mul_neg_one]
      _ ≤ 80 * a ^ (lp.k - 1) * (z₁ - a) := hnum
      _ = 80 * (a ^ (lp.k - 1) * a) * Real.sqrt ε := by rw [hz₁_sub]; ring
      _ = 80 * a ^ lp.k * Real.sqrt ε := by rw [hak1]
      _ ≤ 80 * 1 * Real.sqrt ε := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hak_le1 (by norm_num)) (Real.sqrt_nonneg _)
      _ = 80 * Real.sqrt ε := by ring
  have hp_tail_bd : ∀ z ∈ Set.Icc z₁ ctx.z₀, |p_J z| ≤ 1 := fun z hz => by
    have hz_pos : 0 < z := ha_pos.trans ((ham.trans hmz₁).trans_le hz.1)
    have hza : a ≤ z := (ham.trans hmz₁).le.trans hz.1
    have hnn : 0 ≤ p_J z := by
      dsimp [p_J]; rw [hL_eq, Real.rpow_neg hz_pos.le, ← div_eq_mul_inv, sub_nonneg, div_le_iff₀ (Real.rpow_pos_of_pos hz_pos _)]
      calc (a ^ lp.k) ^ 2 ≤ (z ^ lp.k) ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg ha_pos.le _)
            (Real.rpow_le_rpow ha_pos.le hza lp.hk_pos.le) 2
        _ = z ^ lp.k * z ^ lp.k := by ring
    rw [abs_of_nonneg hnn]
    have hzk1 : z ^ lp.k ≤ 1 := Real.rpow_le_one hz_pos.le (hz.2.trans ctx.hz0_le1) lp.hk_pos.le
    dsimp [p_J]; linarith [mul_nonneg (sq_nonneg (cs.wr n).L) (Real.rpow_nonneg hz_pos.le (-lp.k))]
  have hMd_bd : ∀ z ∈ Set.Icc m z₁, |deriv p_J z| ≤ 12 / a := fun z hz => by
    have hz_pos : 0 < z := ha_pos.trans (ham.trans_le hz.1)
    have haz : a ≤ z := (ham.trans_le hz.1).le
    have hz2a : z ≤ 2 * a := hz.2.trans hz₁_2a
    have hd_eq : HasDerivAt p_J (lp.k * z ^ (lp.k - 1) - (cs.wr n).L ^ 2 * (-lp.k * z ^ (-lp.k - 1))) z :=
      (Real.hasDerivAt_rpow_const (p := lp.k) (Or.inl hz_pos.ne')).sub
        ((Real.hasDerivAt_rpow_const (p := -lp.k) (Or.inl hz_pos.ne')).const_mul ((cs.wr n).L ^ 2))
    have := lp.hk_pos; have := (cs.wr n).hL_nonneg
    rw [hd_eq.deriv, show lp.k * z ^ (lp.k - 1) - (cs.wr n).L ^ 2 * (-lp.k * z ^ (-lp.k - 1)) =
        lp.k * (z ^ (lp.k - 1) + (cs.wr n).L ^ 2 * z ^ (-lp.k - 1)) by ring,
      abs_of_nonneg (by positivity)]
    have hz_k1 : z ^ (lp.k - 1) ≤ 4 * a ^ (lp.k - 1) := by
      calc z ^ (lp.k - 1) ≤ (2 * a) ^ (lp.k - 1) := Real.rpow_le_rpow hz_pos.le hz2a (by linarith [hk_icc.1])
        _ = (2 : ℝ) ^ (lp.k - 1) * a ^ (lp.k - 1) := Real.mul_rpow two_pos.le ha_pos.le
        _ ≤ (2 : ℝ) ^ (2 : ℝ) * a ^ (lp.k - 1) := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by dsimp [lp] at hk_icc ⊢; linarith [hk_icc.2]))
            (Real.rpow_nonneg ha_pos.le _)
        _ = 4 * a ^ (lp.k - 1) := by norm_num
    have hL2_bd : (cs.wr n).L ^ 2 * z ^ (-lp.k - 1) ≤ a ^ (lp.k - 1) := by
      rw [hL_eq, ← Real.rpow_natCast (a ^ lp.k) 2, ← Real.rpow_mul ha_pos.le,
        show lp.k * ((2 : ℕ) : ℝ) = 2 * lp.k by norm_num; ring,
        show (-lp.k - 1 : ℝ) = -(lp.k + 1) by ring, Real.rpow_neg hz_pos.le, ← div_eq_mul_inv,
        div_le_iff₀ (Real.rpow_pos_of_pos hz_pos _)]
      calc a ^ (2 * lp.k) = a ^ ((lp.k - 1) + (lp.k + 1)) := by ring_nf
        _ = a ^ (lp.k - 1) * a ^ (lp.k + 1) := Real.rpow_add ha_pos _ _
        _ ≤ a ^ (lp.k - 1) * z ^ (lp.k + 1) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ha_pos.le haz (by linarith [lp.hk_pos])) (Real.rpow_nonneg ha_pos.le _)
    have hak1_div : a ^ lp.k / a = a ^ (lp.k - 1) := by
      have ha_ne : a ≠ 0 := ha_pos.ne'
      calc a ^ lp.k / a = (a ^ (lp.k - 1) * a) / a := by rw [hak1]
        _ = a ^ (lp.k - 1) := mul_div_cancel_right₀ _ ha_ne
    have hk94 : lp.k ≤ 9 / 4 := by dsimp [lp] at hk_icc ⊢; exact hk_icc.2
    calc lp.k * (z ^ (lp.k - 1) + (cs.wr n).L ^ 2 * z ^ (-lp.k - 1))
        ≤ (9 / 4 : ℝ) * (5 * a ^ (lp.k - 1)) := mul_le_mul hk94 (by linarith) (by positivity) (by norm_num)
      _ ≤ 12 * a ^ (lp.k - 1) := by nlinarith [Real.rpow_nonneg ha_pos.le (lp.k - 1)]
      _ = 12 * (a ^ lp.k / a) := by rw [hak1_div]
      _ ≤ 12 * (1 / a) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hak_le1 ha_pos.le) (by norm_num)
      _ = 12 / a := by ring
  have he1 : (ctx.ib n).e ≤ 1 := (lt_of_lt_of_le he_sm (min_le_right _ _)).le
  have hKZ_le : 3 * (Real.exp (1 / 2 : ℝ) * (C_F2 + 9 * (ctx.ib n).e * Real.sqrt (3 * (ctx.ib n).C_F))) /
      ((ctx.ib n).c_F / 512) ^ (3 / 2 : ℝ) ≤ K_Z_bd := by
    rw [ctx.hcF_eq n, ctx.hCF_eq n]; dsimp [K_Z_bd]
    have h9 : 9 * (ctx.ib n).e * Real.sqrt (3 * ctx.C_F) ≤ 9 * Real.sqrt (3 * ctx.C_F) := by
      have := Real.sqrt_nonneg (3 * ctx.C_F); nlinarith [he1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le) (by norm_num)) (by positivity)
  have hb1 := case2_branch_abs_bound (ctx.ib n) (Or.inl rfl) he_bd' ha_pos hd_ne hL_eq hL_le ham rfl hε_lt.le
    hz₁z₀ hzk_sig hF2 hp_cd (by norm_num) (by norm_num) (by norm_num) hp_z1_le hMd_bd hp_in_bd hp_tail_bd
  have hb2 := case2_branch_abs_bound (ctx.ib n) (Or.inr rfl) he_bd' ha_pos hd_ne hL_eq hL_le ham rfl hε_lt.le
    hz₁z₀ hzk_sig hF2 hp_cd (by norm_num) (by norm_num) (by norm_num) hp_z1_le hMd_bd hp_in_bd hp_tail_bd
  rw [ctx.hcF_eq n, ctx.hCF_eq n] at hb1 hb2 hKZ_le
  let d_br (σ_s : ℝ) : ℝ :=
    -(z₁ - a) * p_J z₁ / vBranch lp σ_s z₁ m +
    (∫ r in (1 : ℝ)..((z₁ - a) / (m - a)),
      ((m - a) * r * deriv p_J (a + (m - a) * r)) / vTilde lp σ_s a r m -
        p_J (a + (m - a) * r) * ZTilde lp σ_s a r m / vTilde lp σ_s a r m ^ 3) +
    (m - a) * ∫ z in z₁..ctx.z₀,
      -(p_J z * deriv (fun x => thetaBranch lp σ_s z x) m / vBranch lp σ_s z m ^ 3)
  have hm_der : (m - a) * lp.δ * |deriv (J_val lp (cs.wr n) ctx.z₀) m| = lp.δ * |d_br 1 + d_br (-1)| := by
    rw [hder_J.deriv, abs_div, abs_of_pos hma_pos]; dsimp only [d_br]
    calc (m - a) * lp.δ * (|d_br 1 + d_br (-1)| / (m - a))
        = lp.δ * ((m - a) * (|d_br 1 + d_br (-1)| / (m - a))) := by ring
      _ = lp.δ * |d_br 1 + d_br (-1)| := by rw [mul_div_cancel₀ _ hma_pos.ne']
  refine ⟨hder_J.differentiableAt, ?_⟩
  calc (m - a) * lp.δ * |deriv (J_val lp (cs.wr n) ctx.z₀) m|
      ≤ lp.δ * |d_br 1| + lp.δ * |d_br (-1)| := by
        rw [hm_der]
        calc lp.δ * |d_br 1 + d_br (-1)| ≤ lp.δ * (|d_br 1| + |d_br (-1)|) :=
              mul_le_mul_of_nonneg_left (abs_add_le _ _) lp.hδ_pos.le
          _ = lp.δ * |d_br 1| + lp.δ * |d_br (-1)| := by ring
    _ ≤ C_br * ε ^ (1 / 4 : ℝ) + C_br * ε ^ (1 / 4 : ℝ) := add_le_add
        (hb1.trans (mul_le_mul_of_nonneg_right (by dsimp [C_br, c_tv, c_v, C_tail]; linarith [hKZ_le]) (Real.rpow_nonneg hε_pos.le _)))
        (hb2.trans (mul_le_mul_of_nonneg_right (by dsimp [C_br, c_tv, c_v, C_tail]; linarith [hKZ_le]) (Real.rpow_nonneg hε_pos.le _)))
    _ = (2 * C_br) * ε ^ (1 / 4 : ℝ) := by ring

lemma case2_R1_deriv_bound (ctx : Case2Ctx) :
    ∃ C_R' > (0 : ℝ), ∀ᶠ n in atTop, ∃ r₁' : ℝ,
      HasDerivAt (R_1 ctx.op (ctx.seq.lp n)) r₁' (ctx.seq.m n) ∧
      (ctx.seq.m n - ctx.seq.a n) * (ctx.seq.lp n).δ * |r₁'| ≤
        C_R' * ‖((ctx.seq.lp n).A, (ctx.seq.lp n).B, (ctx.seq.lp n).C)‖ *
          (ctx.seq.eps n) ^ (7 / 4 : ℝ) := by
  let cs := ctx.seq
  obtain ⟨_, _, hL_half_ev⟩ := case2_L_div_sigma_tendsto_zero cs
  let C_R' : ℝ := 9 * Real.exp (1 / 4 : ℝ) * ctx.op.C_P * ctx.C_F
  have := ctx.op.hC_P_pos; have := ctx.hCF_pos
  refine ⟨C_R', by positivity, ?_⟩
  filter_upwards [cs.a_pos_and_d_ne_ev, hL_half_ev,
    cs.p_comps_tendsto.1 (Icc_mem_nhds (by norm_num : (7 / 4 : ℝ) < 2) (by norm_num : (2 : ℝ) < 9 / 4)),
    cs.sigma_le_one_ev, cs.delta_le_one_ev,
    cs.eps_tendsto_zero (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    cs.a_tendsto_zero (Iio_mem_nhds (half_pos ctx.hz0_pos)),
    ctx.he0 (Iio_mem_nhds (div_pos (Real.sqrt_pos.2 (div_pos ctx.hcF_pos (by norm_num : (0 : ℝ) < 512))) (by norm_num : (0 : ℝ) < 8)))] with
    n ⟨ha_pos, _, hL_eq, hε_pos⟩ hL_le hk_icc hσ1 hδ1 hε_lt ha_2 he_sm
  let lp := cs.lp n; let a := cs.a n; let m := cs.m n; let ε := cs.eps n
  change a < ctx.z₀ / 2 at ha_2; change ε < 1 / 4 at hε_lt
  change lp.k ∈ Set.Icc (7 / 4 : ℝ) (9 / 4) at hk_icc; change lp.σ ≤ 1 at hσ1; change lp.δ ≤ 1 at hδ1
  have ham : a < m := cs.hm_gt n
  have hmz₀ : m < ctx.z₀ := ctx.hm_z0 n
  have hma_pos : 0 < m - a := sub_pos.2 ham
  have hma_eq : m - a = a * ε := by dsimp [ε, Case2Seq.eps, a, m]; field_simp [ha_pos.ne']
  have hm_2a : m ≤ 2 * a := by
    have : ε ≤ 1 / 4 := hε_lt.le; nlinarith [ha_pos, hma_eq]
  have ha_le1 : a ≤ 1 := by
    have ha2' : a < ctx.z₀ / 2 := ha_2
    linarith [ha2', ctx.hz0_le1, ctx.hz0_pos]
  have hma_le_eps : m - a ≤ ε := by rw [hma_eq]; exact mul_le_of_le_one_left hε_pos.le ha_le1
  have he_bd' : (ctx.ib n).e ≤ Real.sqrt ((ctx.ib n).c_F / 512) / 8 := by rw [ctx.hcF_eq n]; exact he_sm.le
  obtain ⟨r₁', hr₁', hr₁'_bd⟩ := hasDerivAt_R_1_bound ctx.op (ctx.ib n) ham hmz₀ (ctx.hdom n)
  refine ⟨r₁', hr₁', ?_⟩
  have hθ_bd := (deriv_thetaBranch_z_wrt_m_eq_and_bound (ctx.ib n) (Or.inl rfl) he_bd' ham hmz₀ le_rfl).2
  have hzk : m ^ lp.k ≤ 8 * (cs.wr n).L := by
    have hm_pos : 0 < m := ha_pos.trans ham
    have h1 := Real.rpow_le_rpow hm_pos.le hm_2a lp.hk_pos.le
    rw [Real.mul_rpow two_pos.le ha_pos.le, ← hL_eq] at h1
    have h2 : (2 : ℝ) ^ lp.k ≤ 8 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (hk_icc.2.trans (by norm_num : (9 / 4 : ℝ) ≤ 3))).trans (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (cs.wr n).hL_nonneg)
  have hFm_le : lp.F m ≤ 9 * ctx.C_F * (m - a) := by
    have h1 := ((ctx.ib n).hF_bd m ⟨ham, hmz₀.le⟩).2
    rw [ctx.hCF_eq n] at h1
    have hω2 : omega lp m ^ 2 ≤ 9 := by
      have hsq : omega lp m ^ 2 = lp.σ + m ^ lp.k :=
        Real.sq_sqrt (add_nonneg lp.hσ_pos.le (Real.rpow_nonneg (ha_pos.trans ham).le _))
      rw [hsq]; linarith [hL_le, hσ1, hzk]
    calc lp.F m ≤ ctx.C_F * (m - a) * omega lp m ^ 2 := h1
      _ ≤ ctx.C_F * (m - a) * 9 := mul_le_mul_of_nonneg_left hω2 (mul_nonneg ctx.hCF_pos.le hma_pos.le)
      _ = 9 * ctx.C_F * (m - a) := by ring
  have hz₀_le1 : ctx.z₀ - a ≤ 1 := by linarith [ctx.hz0_le1, ha_pos]
  have hrat14 : ((ctx.z₀ - a) / (m - a)) ^ (1 / 4 : ℝ) ≤ (m - a) ^ (-1 / 4 : ℝ) := by
    rw [Real.div_rpow (sub_nonneg.2 (ham.trans hmz₀).le) hma_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hma_pos.le, show -(1 / 4 : ℝ) = -1 / 4 by norm_num]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hma_pos.le _)
      (Real.rpow_le_one (sub_nonneg.2 (ham.trans hmz₀).le) hz₀_le1 (by norm_num))
  have hma_pows : (m - a) * ((m - a) * (m - a) ^ (-1 / 4 : ℝ)) = (m - a) ^ (7 / 4 : ℝ) := by
    have h1 : (m - a) * (m - a) ^ (-1 / 4 : ℝ) = (m - a) ^ (3 / 4 : ℝ) := by
      calc (m - a) * (m - a) ^ (-1 / 4 : ℝ) = (m - a) ^ (1 : ℝ) * (m - a) ^ (-1 / 4 : ℝ) := by rw [Real.rpow_one]
        _ = (m - a) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hma_pos]; norm_num
    rw [h1]
    calc (m - a) * (m - a) ^ (3 / 4 : ℝ) = (m - a) ^ (1 : ℝ) * (m - a) ^ (3 / 4 : ℝ) := by rw [Real.rpow_one]
      _ = (m - a) ^ (7 / 4 : ℝ) := by rw [← Real.rpow_add hma_pos]; norm_num
  have hθ_eq : (fun x => thetaPos lp ctx.z₀ x) = fun x => thetaBranch lp 1 ctx.z₀ x := rfl
  rw [hθ_eq] at hr₁'_bd
  calc (m - a) * lp.δ * |r₁'|
      ≤ (m - a) * lp.δ * (ctx.op.C_P * ‖(lp.A, lp.B, lp.C)‖ * |deriv (fun x => thetaBranch lp 1 ctx.z₀ x) m|) := by
        have := mul_nonneg hma_pos.le lp.hδ_pos.le; exact mul_le_mul_of_nonneg_left hr₁'_bd this
    _ ≤ (m - a) * 1 * (ctx.op.C_P * ‖(lp.A, lp.B, lp.C)‖ *
          (Real.exp (1 / 4 : ℝ) * (9 * ctx.C_F * (m - a)) * (m - a) ^ (-1 / 4 : ℝ))) := by
        have := norm_nonneg (lp.A, lp.B, lp.C)
        have := ctx.op.hC_P_pos.le
        have := hma_pos.le
        have := Real.rpow_nonneg hma_pos.le (-1 / 4 : ℝ)
        gcongr
        exact hθ_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hFm_le (Real.exp_pos _).le) hrat14
          (Real.rpow_nonneg (div_nonneg (sub_nonneg.2 (ham.trans hmz₀).le) hma_pos.le) _) (by positivity))
    _ = C_R' * ‖(lp.A, lp.B, lp.C)‖ * ((m - a) * ((m - a) * (m - a) ^ (-1 / 4 : ℝ))) := by
        dsimp [C_R']; ring
    _ = C_R' * ‖(lp.A, lp.B, lp.C)‖ * (m - a) ^ (7 / 4 : ℝ) := by rw [hma_pows]
    _ ≤ C_R' * ‖(lp.A, lp.B, lp.C)‖ * ε ^ (7 / 4 : ℝ) := by
        have := norm_nonneg (lp.A, lp.B, lp.C)
        have := mul_nonneg (by positivity : 0 ≤ C_R') this
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hma_pos.le hma_le_eps (by norm_num)) this

private lemma case2_Ga_ratio_lower (ctx : Case2Ctx) (μ : ℕ → ℝ) (hμ_ne : ∀ n, μ n ≠ 0)
    (w : ℕ → ℝ × ℝ × ℝ) (w₀ : ℝ × ℝ × ℝ) (hw : Tendsto w atTop (𝓝 w₀)) (hwA : w₀.1 ≠ 0)
    (hA : ∀ n, (ctx.seq.lp n).A = μ n * (w n).1)
    (hB : ∀ n, (ctx.seq.lp n).B = μ n * (w n).2.1)
    (hC : ∀ n, (ctx.seq.lp n).C = μ n * (w n).2.2) :
    ∃ c_G > (0 : ℝ), ∀ᶠ n in atTop,
      (ctx.seq.lp n).A ≠ 0 ∧ (ctx.seq.wr n).L ≠ 0 ∧
      let G_a := (ctx.seq.lp n).A + (ctx.seq.lp n).B * (ctx.seq.wr n).L + (ctx.seq.lp n).C / (ctx.seq.wr n).L
      ((ctx.seq.lp n).δ * H1_val (ctx.seq.lp n) (ctx.seq.wr n) ctx.z₀ (ctx.seq.m n)) /
        (c_G * (1 + |Real.log (ctx.seq.eps n)|)) ≤ -(G_a / (ctx.seq.lp n).A) := by
  let cs := ctx.seq
  obtain ⟨C_P0, hCP0_pos, hP0_ev⟩ := case2_P0_bound ctx
  have hH1_top := case2_H1_tendsto_top ctx
  obtain ⟨C_J, hCJ_pos, hJ_ev⟩ := case2_J_bound ctx
  have hw1_t : Tendsto (fun n => (w n).1) atTop (𝓝 w₀.1) := (continuous_fst.tendsto w₀).comp hw
  have hw2_t : Tendsto (fun n => (w n).2.1) atTop (𝓝 w₀.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto w₀).comp hw
  have hBA_t : Tendsto (fun n => (cs.lp n).B / (cs.lp n).A) atTop (𝓝 (w₀.2.1 / w₀.1)) := by
    refine (hw2_t.div hw1_t hwA).congr' ?_
    filter_upwards [hw1_t.eventually_ne hwA] with n hw1
    dsimp only [Pi.div_apply]; rw [hA n, hB n]; field_simp [hμ_ne n, hw1]
  have hinv_w1_t : Tendsto (fun n => ‖w n‖ / |(w n).1|) atTop (𝓝 (‖w₀‖ / |w₀.1|)) :=
    hw.norm.div hw1_t.abs (abs_ne_zero.2 hwA)
  let M_B : ℝ := |w₀.2.1 / w₀.1| + 1
  let M_R : ℝ := ctx.op.C_P * (‖w₀‖ / |w₀.1| + 1)
  let M_tot : ℝ := M_B * C_J + M_R
  have hMB_nn : 0 ≤ M_B := by dsimp [M_B]; positivity
  have hMR_nn : 0 ≤ M_R := mul_nonneg ctx.op.hC_P_pos.le (by positivity)
  have hMtot_pos : 0 < M_tot + 1 := by dsimp [M_tot]; linarith [mul_nonneg hMB_nn hCJ_pos.le, hMR_nn]
  have hMtot_nn : 0 ≤ M_tot := add_nonneg (mul_nonneg hMB_nn hCJ_pos.le) hMR_nn
  refine ⟨2 * C_P0, by positivity, ?_⟩
  filter_upwards [cs.a_pos_and_d_ne_ev, hw1_t.eventually_ne hwA, cs.delta_le_one_ev,
    hP0_ev, hJ_ev,
    hBA_t (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _)),
    hinv_w1_t (Iio_mem_nhds (lt_add_one _)),
    tendsto_atTop.1 hH1_top (2 * M_tot + 1)] with
    n ⟨ha_pos, hd_ne, hL_eq, _⟩ hw1 hδ1 hP0 hJ hBA hW hH1_big
  have hA_ne : (cs.lp n).A ≠ 0 := by rw [hA n]; exact mul_ne_zero (hμ_ne n) hw1
  have hL_pos : 0 < (cs.wr n).L := by rw [hL_eq]; exact Real.rpow_pos_of_pos ha_pos _
  refine ⟨hA_ne, hL_pos.ne', ?_⟩
  have hL0 := ctx.hL0 n
  let P0 := P0_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n)
  let H1 := H1_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n)
  let J := J_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n)
  let G_a := (cs.lp n).A + (cs.lp n).B * (cs.wr n).L + (cs.lp n).C / (cs.wr n).L
  have hH1_gt : 2 * M_tot < (cs.lp n).δ * H1 := by dsimp [H1]; linarith [hH1_big]
  have hL_decomp : G_a * P0 + (cs.lp n).A * H1 + (cs.lp n).B * J + R_1 ctx.op (cs.lp n) (cs.m n) = 0 := by
    have hLL : ((cs.lp n).C / (cs.wr n).L) * ((cs.wr n).L * T_int (cs.lp n) ctx.z₀ (cs.m n) (-1)) =
        (cs.lp n).C * T_int (cs.lp n) ctx.z₀ (cs.m n) (-1) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hL_pos.ne']
    have hL_id : G_a * P0 + (cs.lp n).A * H1 + (cs.lp n).B * J + R_1 ctx.op (cs.lp n) (cs.m n) =
        L_crit ctx.op (cs.lp n) (cs.m n) := by
      dsimp [G_a, P0, H1, J, P0_val, H1_val, J_val, L_crit]
      rw [add_mul, add_mul, hLL]; ring
    rw [← hL_id] at hL0; exact hL0
  have hBA_bd : |(cs.lp n).B / (cs.lp n).A| ≤ M_B := by
    have h1 := abs_sub_abs_le_abs_sub ((cs.lp n).B / (cs.lp n).A) (w₀.2.1 / w₀.1)
    have h2 : |(cs.lp n).B / (cs.lp n).A - w₀.2.1 / w₀.1| < 1 := abs_lt.2 ⟨by linarith [hBA.1], by linarith [hBA.2]⟩
    dsimp [M_B]; linarith
  have hR_bd : (cs.lp n).δ * |R_1 ctx.op (cs.lp n) (cs.m n) / (cs.lp n).A| ≤ M_R := by
    have hR_le : |R_1 ctx.op (cs.lp n) (cs.m n)| ≤ ctx.op.C_P * ‖((cs.lp n).A, (cs.lp n).B, (cs.lp n).C)‖ :=
      (ctx.op.eq_Pouter _ (ctx.hdom n)).1
    have hn_eq : ‖((cs.lp n).A, (cs.lp n).B, (cs.lp n).C)‖ = |μ n| * ‖w n‖ := by
      rw [hA n, hB n, hC n, ← Real.norm_eq_abs, ← norm_smul]; congr 1
    have hA_abs : |(cs.lp n).A| = |μ n| * |(w n).1| := by rw [hA n, abs_mul]
    have h1 : |R_1 ctx.op (cs.lp n) (cs.m n) / (cs.lp n).A| ≤ M_R := by
      rw [abs_div]
      calc |R_1 ctx.op (cs.lp n) (cs.m n)| / |(cs.lp n).A|
          ≤ (ctx.op.C_P * (|μ n| * ‖w n‖)) / (|μ n| * |(w n).1|) := by
            rw [← hn_eq, ← hA_abs]; exact div_le_div_of_nonneg_right hR_le (abs_nonneg _)
        _ = ctx.op.C_P * (‖w n‖ / |(w n).1|) := by field_simp [abs_ne_zero.2 (hμ_ne n), abs_ne_zero.2 hw1]
        _ ≤ M_R := mul_le_mul_of_nonneg_left (LT.lt.le hW) ctx.op.hC_P_pos.le
    calc (cs.lp n).δ * |R_1 ctx.op (cs.lp n) (cs.m n) / (cs.lp n).A|
        ≤ 1 * M_R := mul_le_mul hδ1 h1 (abs_nonneg _) zero_le_one
      _ = M_R := one_mul _
  have hdiv_eq : -(G_a / (cs.lp n).A) * ((cs.lp n).δ * P0) =
      (cs.lp n).δ * H1 + ((cs.lp n).B / (cs.lp n).A) * ((cs.lp n).δ * J) +
        (cs.lp n).δ * (R_1 ctx.op (cs.lp n) (cs.m n) / (cs.lp n).A) := by
    have hmul : ((cs.lp n).δ / (cs.lp n).A) * (G_a * P0 + (cs.lp n).A * H1 + (cs.lp n).B * J +
        R_1 ctx.op (cs.lp n) (cs.m n)) = 0 := by rw [hL_decomp, mul_zero]
    field_simp [hA_ne] at hmul ⊢; linarith
  have hBJ_abs : |((cs.lp n).B / (cs.lp n).A) * ((cs.lp n).δ * J)| ≤ M_B * C_J := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (cs.lp n).hδ_pos.le hJ.1)]
    exact mul_le_mul hBA_bd (by calc (cs.lp n).δ * J ≤ 1 * C_J := mul_le_mul hδ1 hJ.2 hJ.1 zero_le_one
      _ = C_J := one_mul _) (mul_nonneg (cs.lp n).hδ_pos.le hJ.1) hMB_nn
  have hrhs_lo : (1 / 2 : ℝ) * ((cs.lp n).δ * H1) ≤ -(G_a / (cs.lp n).A) * ((cs.lp n).δ * P0) := by
    have h1 := (abs_le.1 hBJ_abs).1
    have h2 : -M_R ≤ (cs.lp n).δ * (R_1 ctx.op (cs.lp n) (cs.m n) / (cs.lp n).A) := by
      have h_abs : |(cs.lp n).δ * (R_1 ctx.op (cs.lp n) (cs.m n) / (cs.lp n).A)| ≤ M_R := by
        rwa [abs_mul, abs_of_pos (cs.lp n).hδ_pos]
      exact (abs_le.1 h_abs).1
    linarith [hdiv_eq, hH1_gt]
  have hden_pos : 0 < 2 * C_P0 * (1 + |Real.log (cs.eps n)|) :=
    mul_pos (mul_pos two_pos hCP0_pos) (by positivity)
  have hP0_pos : 0 < (cs.lp n).δ * P0 := hP0.1
  have hH1_nn : 0 ≤ (1 / 2 : ℝ) * ((cs.lp n).δ * H1) := by linarith [hH1_gt, hMtot_nn]
  have hlog_pos : 0 < 1 + |Real.log (cs.eps n)| := by positivity
  calc ((cs.lp n).δ * H1) / (2 * C_P0 * (1 + |Real.log (cs.eps n)|))
      = ((1 / 2) * ((cs.lp n).δ * H1)) / (C_P0 * (1 + |Real.log (cs.eps n)|)) := by
          field_simp [hCP0_pos.ne', hlog_pos.ne']
    _ ≤ ((1 / 2) * ((cs.lp n).δ * H1)) / ((cs.lp n).δ * P0) :=
        div_le_div_of_nonneg_left hH1_nn hP0_pos hP0.2
    _ ≤ (-(G_a / (cs.lp n).A) * ((cs.lp n).δ * P0)) / ((cs.lp n).δ * P0) :=
        div_le_div_of_nonneg_right hrhs_lo hP0_pos.le
    _ = -(G_a / (cs.lp n).A) := mul_div_cancel_right₀ _ hP0_pos.ne'

lemma prop_slope_case2 (ctx : Case2Ctx) (μ : ℕ → ℝ) (hμ_ne : ∀ n, μ n ≠ 0)
    (w : ℕ → ℝ × ℝ × ℝ) (w₀ : ℝ × ℝ × ℝ) (hw : Tendsto w atTop (𝓝 w₀)) (hwA : w₀.1 ≠ 0)
    (hA : ∀ n, (ctx.seq.lp n).A = μ n * (w n).1)
    (hB : ∀ n, (ctx.seq.lp n).B = μ n * (w n).2.1)
    (hC : ∀ n, (ctx.seq.lp n).C = μ n * (w n).2.2) :
    ∀ᶠ n in atTop, 0 < (ctx.seq.lp n).A * deriv (L_crit ctx.op (ctx.seq.lp n)) (ctx.seq.m n) := by
  let cs := ctx.seq
  obtain ⟨c_P0', hcP0'_pos, hP0'_ev⟩ := case2_P0_deriv_upper ctx
  obtain ⟨C_H1', hCH1'_pos, hH1'_ev⟩ := case2_H1_deriv_bound ctx
  obtain ⟨C_J', hCJ'_pos, hJ'_ev⟩ := case2_J_deriv_bound ctx
  obtain ⟨C_R', hCR'_pos, hR'_ev⟩ := case2_R1_deriv_bound ctx
  obtain ⟨c_G, hcG_pos, hGa_ev⟩ := case2_Ga_ratio_lower ctx μ hμ_ne w w₀ hw hwA hA hB hC
  have hH1_top := case2_H1_tendsto_top ctx
  have hw1_t : Tendsto (fun n => (w n).1) atTop (𝓝 w₀.1) := (continuous_fst.tendsto w₀).comp hw
  have hw2_t : Tendsto (fun n => (w n).2.1) atTop (𝓝 w₀.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto w₀).comp hw
  have hBA_t : Tendsto (fun n => (cs.lp n).B / (cs.lp n).A) atTop (𝓝 (w₀.2.1 / w₀.1)) := by
    refine (hw2_t.div hw1_t hwA).congr' ?_
    filter_upwards [hw1_t.eventually_ne hwA] with n hw1
    dsimp only [Pi.div_apply]; rw [hA n, hB n]; field_simp [hμ_ne n, hw1]
  have hinv_w1_t : Tendsto (fun n => ‖w n‖ / |(w n).1|) atTop (𝓝 (‖w₀‖ / |w₀.1|)) :=
    hw.norm.div hw1_t.abs (abs_ne_zero.2 hwA)
  let M_B : ℝ := |w₀.2.1 / w₀.1| + 1
  let M_W : ℝ := ‖w₀‖ / |w₀.1| + 1
  let K_err : ℝ := C_H1' + M_B * C_J' + C_R' * M_W
  have hlog_eps0 : Tendsto (fun n => (1 + |Real.log (cs.eps n)|) * (cs.eps n) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => (cs.eps n) ^ (1 / 4 : ℝ) + 8 * (cs.eps n) ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
      have h1 := cs.eps_tendsto_zero.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))
      have h2 := (cs.eps_tendsto_zero.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 8))).const_mul (8 : ℝ)
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (by filter_upwards [cs.a_pos_and_d_ne_ev] with n ⟨_, _, _, hε_pos⟩; positivity) ?_
    filter_upwards [cs.a_pos_and_d_ne_ev, cs.eps_tendsto_zero (Iio_mem_nhds one_pos)] with n ⟨_, _, _, hε_pos⟩ hε1
    have hlog_neg : Real.log (cs.eps n) ≤ 0 := Real.log_nonpos hε_pos.le hε1.le
    have hexp_le : -(1 / 8 : ℝ) * Real.log (cs.eps n) + 1 ≤ (cs.eps n) ^ (-1 / 8 : ℝ) := by
      have h1 := Real.add_one_le_exp (-(1 / 8 : ℝ) * Real.log (cs.eps n))
      rw [Real.rpow_def_of_pos hε_pos, mul_comm (Real.log _)]
      convert h1 using 2; ring
    have habs_log : |Real.log (cs.eps n)| ≤ 8 * (cs.eps n) ^ (-1 / 8 : ℝ) := by
      rw [abs_of_nonpos hlog_neg]; linarith
    have hrpow_id : (cs.eps n) ^ (-1 / 8 : ℝ) * (cs.eps n) ^ (1 / 4 : ℝ) = (cs.eps n) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hε_pos]; norm_num
    calc (1 + |Real.log (cs.eps n)|) * (cs.eps n) ^ (1 / 4 : ℝ)
        ≤ (1 + 8 * (cs.eps n) ^ (-1 / 8 : ℝ)) * (cs.eps n) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hε_pos.le _)
      _ = (cs.eps n) ^ (1 / 4 : ℝ) + 8 * ((cs.eps n) ^ (-1 / 8 : ℝ) * (cs.eps n) ^ (1 / 4 : ℝ)) := by ring
      _ = (cs.eps n) ^ (1 / 4 : ℝ) + 8 * (cs.eps n) ^ (1 / 8 : ℝ) := by rw [hrpow_id]
  have hdom_top : ∀ᶠ n in atTop, 1 < (cs.lp n).δ * H1_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n) * c_P0' / c_G -
      K_err * ((1 + |Real.log (cs.eps n)|) * (cs.eps n) ^ (1 / 4 : ℝ)) := by
    have hg : ∀ᶠ n in atTop, K_err * ((1 + |Real.log (cs.eps n)|) * (cs.eps n) ^ (1 / 4 : ℝ)) < 1 :=
      (hlog_eps0.const_mul K_err) (by simpa using Iio_mem_nhds one_pos)
    have hf : ∀ᶠ n in atTop, (2 : ℝ) * c_G / c_P0' ≤ (cs.lp n).δ * H1_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n) :=
      tendsto_atTop.1 hH1_top (2 * c_G / c_P0')
    filter_upwards [hf, hg] with n hfn hgn
    have h1 : 2 ≤ (cs.lp n).δ * H1_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n) * c_P0' / c_G := by
      calc (2 : ℝ) = (2 * c_G / c_P0') * (c_P0' / c_G) := by field_simp [hcP0'_pos.ne', hcG_pos.ne']
        _ ≤ ((cs.lp n).δ * H1_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n)) * (c_P0' / c_G) :=
            mul_le_mul_of_nonneg_right hfn (div_pos hcP0'_pos hcG_pos).le
        _ = _ := by ring
    linarith
  filter_upwards [cs.a_pos_and_d_ne_ev, cs.eps_tendsto_zero (Iio_mem_nhds one_pos),
    hP0'_ev, hH1'_ev, hJ'_ev, hR'_ev, hGa_ev,
    hBA_t (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _)),
    hinv_w1_t (Iio_mem_nhds (lt_add_one _)),
    hdom_top] with
    n ⟨_, _, _, hε_pos⟩ hε1 ⟨hP0_d, hP0'⟩ ⟨hH1_d, hH1'⟩ ⟨hJ_d, hJ'⟩ ⟨r₁', hr₁', hR'⟩ ⟨hA_ne, hL_ne, hGa_lo⟩ hBA hW hdom_pos
  have ham : cs.a n < cs.m n := cs.hm_gt n
  have hmz₀ : cs.m n < ctx.z₀ := ctx.hm_z0 n
  have hma_pos : 0 < cs.m n - cs.a n := sub_pos.2 ham
  have hw1 : (w n).1 ≠ 0 := fun h0 => hA_ne (by rw [hA n, h0, mul_zero])
  let G_a := (cs.lp n).A + (cs.lp n).B * (cs.wr n).L + (cs.lp n).C / (cs.wr n).L
  have heq_fn : L_crit ctx.op (cs.lp n) = fun x => G_a * P0_val (cs.lp n) (cs.wr n) ctx.z₀ x +
      (cs.lp n).A * H1_val (cs.lp n) (cs.wr n) ctx.z₀ x +
      (cs.lp n).B * J_val (cs.lp n) (cs.wr n) ctx.z₀ x + R_1 ctx.op (cs.lp n) x := by
    ext x
    have hLL : ((cs.lp n).C / (cs.wr n).L) * ((cs.wr n).L * T_int (cs.lp n) ctx.z₀ x (-1)) =
        (cs.lp n).C * T_int (cs.lp n) ctx.z₀ x (-1) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hL_ne]
    dsimp only [cs, G_a, P0_val, H1_val, J_val, L_crit] at hLL ⊢
    rw [add_mul, add_mul, hLL]; ring
  have hL_der : HasDerivAt (L_crit ctx.op (cs.lp n))
      (G_a * deriv (P0_val (cs.lp n) (cs.wr n) ctx.z₀) (cs.m n) +
       (cs.lp n).A * deriv (H1_val (cs.lp n) (cs.wr n) ctx.z₀) (cs.m n) +
       (cs.lp n).B * deriv (J_val (cs.lp n) (cs.wr n) ctx.z₀) (cs.m n) + r₁') (cs.m n) := by
    rw [heq_fn]
    exact (((hP0_d.hasDerivAt.const_mul G_a).add (hH1_d.hasDerivAt.const_mul (cs.lp n).A)).add
      (hJ_d.hasDerivAt.const_mul (cs.lp n).B)).add hr₁'
  have hBA_bd : |(cs.lp n).B / (cs.lp n).A| ≤ M_B := by
    have h1 := abs_sub_abs_le_abs_sub ((cs.lp n).B / (cs.lp n).A) (w₀.2.1 / w₀.1)
    have h2 : |(cs.lp n).B / (cs.lp n).A - w₀.2.1 / w₀.1| < 1 := abs_lt.2 ⟨by linarith [hBA.1], by linarith [hBA.2]⟩
    dsimp [M_B]; linarith
  have hW_bd : ‖((cs.lp n).A, (cs.lp n).B, (cs.lp n).C)‖ / |(cs.lp n).A| ≤ M_W := by
    have hn_eq : ‖((cs.lp n).A, (cs.lp n).B, (cs.lp n).C)‖ = |μ n| * ‖w n‖ := by
      rw [hA n, hB n, hC n, ← Real.norm_eq_abs, ← norm_smul]; congr 1
    have hA_abs : |(cs.lp n).A| = |μ n| * |(w n).1| := by rw [hA n, abs_mul]
    change ‖w n‖ / |(w n).1| < M_W at hW
    rw [hn_eq, hA_abs, mul_div_mul_left _ _ (abs_ne_zero.2 (hμ_ne n))]; exact hW.le
  have hterm_G : ((cs.lp n).δ * H1_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n) * c_P0') /
      (c_G * (1 + |Real.log (cs.eps n)|)) ≤
      (G_a / (cs.lp n).A) * ((cs.m n - cs.a n) * (cs.lp n).δ * deriv (P0_val (cs.lp n) (cs.wr n) ctx.z₀) (cs.m n)) := by
    have h1 : c_P0' ≤ -((cs.m n - cs.a n) * (cs.lp n).δ * deriv (P0_val (cs.lp n) (cs.wr n) ctx.z₀) (cs.m n)) := by linarith
    have hGa_pos : 0 ≤ -(G_a / (cs.lp n).A) := by
      have : 0 < (cs.lp n).δ * H1_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n) := by
        have hpos_m : 0 < (cs.lp n).δ * H1_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n) * c_P0' / c_G := by
          have : 0 ≤ K_err * ((1 + |Real.log (cs.eps n)|) * (cs.eps n) ^ (1 / 4 : ℝ)) := by
            have := hCH1'_pos; have := hCJ'_pos; have := hCR'_pos
            have : 0 ≤ M_B := by dsimp [M_B]; positivity
            have : 0 ≤ M_W := by dsimp [M_W]; positivity
            dsimp [K_err]; positivity
          linarith [hdom_pos]
        nlinarith [div_pos hcP0'_pos hcG_pos, show (cs.lp n).δ * H1_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n) * c_P0' / c_G =
          ((cs.lp n).δ * H1_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n)) * (c_P0' / c_G) by ring]
      exact (div_nonneg (by linarith) (by positivity)).trans hGa_lo
    calc ((cs.lp n).δ * H1_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n) * c_P0') / (c_G * (1 + |Real.log (cs.eps n)|))
        = ((cs.lp n).δ * H1_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n) / (c_G * (1 + |Real.log (cs.eps n)|))) * c_P0' := by ring
      _ ≤ (-(G_a / (cs.lp n).A)) * (-((cs.m n - cs.a n) * (cs.lp n).δ * deriv (P0_val (cs.lp n) (cs.wr n) ctx.z₀) (cs.m n))) :=
          mul_le_mul hGa_lo h1 hcP0'_pos.le hGa_pos
      _ = (G_a / (cs.lp n).A) * ((cs.m n - cs.a n) * (cs.lp n).δ * deriv (P0_val (cs.lp n) (cs.wr n) ctx.z₀) (cs.m n)) := by ring
  have heps_74_14 : (cs.eps n) ^ (7 / 4 : ℝ) ≤ (cs.eps n) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hε_pos hε1.le (by norm_num)
  have hR_div_bd : (cs.m n - cs.a n) * (cs.lp n).δ * (|r₁'| / |(cs.lp n).A|) ≤ C_R' * M_W * (cs.eps n) ^ (1 / 4 : ℝ) := by
    calc (cs.m n - cs.a n) * (cs.lp n).δ * (|r₁'| / |(cs.lp n).A|)
        = ((cs.m n - cs.a n) * (cs.lp n).δ * |r₁'|) / |(cs.lp n).A| := by ring
      _ ≤ (C_R' * ‖((cs.lp n).A, (cs.lp n).B, (cs.lp n).C)‖ * (cs.eps n) ^ (7 / 4 : ℝ)) / |(cs.lp n).A| :=
          div_le_div_of_nonneg_right hR' (abs_nonneg _)
      _ = C_R' * (‖((cs.lp n).A, (cs.lp n).B, (cs.lp n).C)‖ / |(cs.lp n).A|) * (cs.eps n) ^ (7 / 4 : ℝ) := by ring
      _ ≤ C_R' * M_W * (cs.eps n) ^ (1 / 4 : ℝ) := by
          gcongr
  have h2 := (abs_le.1 (show |(cs.lp n).B / (cs.lp n).A * ((cs.m n - cs.a n) * (cs.lp n).δ * deriv (J_val (cs.lp n) (cs.wr n) ctx.z₀) (cs.m n))| ≤
      M_B * (C_J' * (cs.eps n) ^ (1 / 4 : ℝ)) by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hma_pos, abs_of_pos (cs.lp n).hδ_pos]
    exact mul_le_mul hBA_bd hJ' (mul_nonneg (mul_nonneg hma_pos.le (cs.lp n).hδ_pos.le) (abs_nonneg _))
      (by dsimp [M_B]; positivity))).1
  have h3 := (abs_le.1 (show |(cs.m n - cs.a n) * (cs.lp n).δ * (r₁' / (cs.lp n).A)| ≤ C_R' * M_W * (cs.eps n) ^ (1 / 4 : ℝ) by
    rw [abs_mul, abs_mul, abs_of_pos hma_pos, abs_of_pos (cs.lp n).hδ_pos, abs_div]; exact hR_div_bd)).1
  have hlog_ge1 : 1 ≤ 1 + |Real.log (cs.eps n)| := by linarith [abs_nonneg (Real.log (cs.eps n))]
  have hslope_div_pos : 0 < (cs.m n - cs.a n) * (cs.lp n).δ * (deriv (L_crit ctx.op (cs.lp n)) (cs.m n) / (cs.lp n).A) := by
    have hsplit : (cs.m n - cs.a n) * (cs.lp n).δ * (deriv (L_crit ctx.op (cs.lp n)) (cs.m n) / (cs.lp n).A) =
        (G_a / (cs.lp n).A) * ((cs.m n - cs.a n) * (cs.lp n).δ * deriv (P0_val (cs.lp n) (cs.wr n) ctx.z₀) (cs.m n)) +
        ((cs.m n - cs.a n) * (cs.lp n).δ * deriv (H1_val (cs.lp n) (cs.wr n) ctx.z₀) (cs.m n)) +
        ((cs.lp n).B / (cs.lp n).A) * ((cs.m n - cs.a n) * (cs.lp n).δ * deriv (J_val (cs.lp n) (cs.wr n) ctx.z₀) (cs.m n)) +
        ((cs.m n - cs.a n) * (cs.lp n).δ * (r₁' / (cs.lp n).A)) := by
      rw [hL_der.deriv]; dsimp only [cs] at hA_ne ⊢; field_simp [hA_ne]
    have hdiv_dom : 0 < ((cs.lp n).δ * H1_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n) * c_P0') /
        (c_G * (1 + |Real.log (cs.eps n)|)) - K_err * (cs.eps n) ^ (1 / 4 : ℝ) := by
      have hmul := mul_pos (by linarith [hdom_pos] : 0 < (cs.lp n).δ * H1_val (cs.lp n) (cs.wr n) ctx.z₀ (cs.m n) * c_P0' / c_G -
        K_err * ((1 + |Real.log (cs.eps n)|) * (cs.eps n) ^ (1 / 4 : ℝ))) (inv_pos.2 (show 0 < 1 + |Real.log (cs.eps n)| by linarith [hlog_ge1]))
      convert hmul using 1; field_simp [(by linarith [hlog_ge1] : 1 + |Real.log (cs.eps n)| ≠ 0), hcG_pos.ne']
    rw [hsplit]
    have h_abs_H1 : -((cs.m n - cs.a n) * (cs.lp n).δ * |deriv (H1_val (cs.lp n) (cs.wr n) ctx.z₀) (cs.m n)|) ≤
        (cs.m n - cs.a n) * (cs.lp n).δ * deriv (H1_val (cs.lp n) (cs.wr n) ctx.z₀) (cs.m n) := by
      have := mul_le_mul_of_nonneg_left (neg_le_abs (deriv (H1_val (cs.lp n) (cs.wr n) ctx.z₀) (cs.m n)))
        (mul_nonneg hma_pos.le (cs.lp n).hδ_pos.le)
      linarith
    dsimp only [K_err] at hdiv_dom
    linarith [h_abs_H1, hH1', h2, h3, hterm_G, hdiv_dom]
  have hA2_pos : 0 < (cs.lp n).A ^ 2 := sq_pos_of_ne_zero hA_ne
  have hfull := mul_pos hslope_div_pos hA2_pos
  have hfull_eq : (cs.m n - cs.a n) * (cs.lp n).δ * ((cs.lp n).A * deriv (L_crit ctx.op (cs.lp n)) (cs.m n)) =
      (cs.m n - cs.a n) * (cs.lp n).δ * (deriv (L_crit ctx.op (cs.lp n)) (cs.m n) / (cs.lp n).A) * (cs.lp n).A ^ 2 := by
    field_simp [hA_ne]
  rw [← hfull_eq] at hfull
  exact pos_of_mul_pos_right hfull (mul_pos hma_pos (cs.lp n).hδ_pos).le

end CaseTwo

section PropSlopeGlobal

/-! ## 6. Unified `prop_slope` and `no_three_boundary_cycles` -/

private lemma prop_slope_subseq_case1 {b₀ c₀ s c_lim : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    (hc_lim : c_lim = if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    (hB0 : Tendsto (fun n => (wellLienard c₀ s hs (p n) (hk n)).B) atTop (𝓝 0))
    {m : ℕ → ℝ}
    (hm_gt : ∀ n, (if (wellLienard c₀ s hs (p n) (hk n)).d = 0 then 0
      else (wr n).L ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k)) < m n)
    (hm0 : Tendsto m atTop (𝓝 0))
    {ell0 : ℝ} (hell0_nn : 0 ≤ ell0) (hell0_lt : ell0 < 1)
    (hell0 : Tendsto (fun n => (if (wellLienard c₀ s hs (p n) (hk n)).d = 0 then 0
      else (wr n).L ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k)) / m n) atTop (𝓝 ell0))
    (r b₁ m_hi c_F C_F : ℝ) (hr : 0 < r) (hb₁ : 0 < b₁) (hm_hi_pos : 0 < m_hi) (hm_hi_lt : m_hi < wellZ0 b₀ c₀ s)
    (hcF : 0 < c_F) (hCF : 0 < C_F)
    (hdom_all : ∀ q : NormalParams, dist q ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
      ¬ isUnavailableSide b₀ c₀ s q.c → ∀ (hkq : 0 < q.k) (wrq : WellRootData (wellLienard c₀ s hs q hkq)),
        let lpq := wellLienard c₀ s hs q hkq
        let aq := if lpq.d = 0 then 0 else wrq.L ^ (1 / lpq.k)
        |lpq.B| < b₁ → ∃ ib : InnerBounds lpq aq (wellZ0 b₀ c₀ s),
          ib.c_F = c_F ∧ ib.C_F = C_F ∧ ib.e = 12 * (|q.α| + |2 - q.k| + |lpq.B|) ∧
          aq < wrq.p_ν ^ (1 / lpq.k) ∧ ∀ x : ℝ, aq < x → x < m_hi → OuterDomMem op lpq x)
    (hall : ∀ n, dist (p n) ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r ∧
      |(wellLienard c₀ s hs (p n) (hk n)).B| < b₁ ∧ m n < m_hi ∧
      L_crit op (wellLienard c₀ s hs (p n) (hk n)) (m n) = 0)
    {μ : ℕ → ℝ} (hμ_ne : ∀ n, μ n ≠ 0)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w₀)) (hwA : w₀.1 ≠ 0)
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2)
    (hbad : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A *
      deriv (L_crit op (wellLienard c₀ s hs (p n) (hk n))) (m n) ≤ 0) : False := by
  let lamSeq : ℕ → ℝ := fun n =>
    (wellLienard c₀ s hs (p n) (hk n)).σ /
      omega (wellLienard c₀ s hs (p n) (hk n)) (m n) ^ 2
  have hlam_mem : ∀ n, lamSeq n ∈ Set.Icc (0 : ℝ) 1 := fun n => by
    let lp := wellLienard c₀ s hs (p n) (hk n)
    have ha_nn : 0 ≤ if lp.d = 0 then (0 : ℝ) else (wr n).L ^ (1 / lp.k) := by
      split_ifs; exact le_rfl; exact Real.rpow_nonneg (wr n).hL_nonneg _
    have hm_pos : 0 < m n := ha_nn.trans_lt (hm_gt n)
    have hsq : omega lp (m n) ^ 2 = lp.σ + m n ^ lp.k :=
      Real.sq_sqrt (add_nonneg lp.hσ_pos.le (Real.rpow_nonneg hm_pos.le _))
    dsimp [lamSeq, lp]; rw [hsq]
    exact ⟨div_nonneg lp.hσ_pos.le (add_nonneg lp.hσ_pos.le (Real.rpow_nonneg hm_pos.le _)),
      (div_le_one (add_pos_of_pos_of_nonneg lp.hσ_pos (Real.rpow_nonneg hm_pos.le _))).2
        (le_add_of_nonneg_right (Real.rpow_nonneg hm_pos.le _))⟩
  obtain ⟨lam0, hlam_icc, φ, hφ_mono, hlam_tend⟩ := isCompact_Icc.tendsto_subseq hlam_mem
  let cs : Case1Seq :=
    { b₀ := b₀, c₀ := c₀, s := s, hval := hval, hc0_eq := hc0_eq, hs := hs, hnot_pos := hnot_pos
      p := p ∘ φ, hp := hp.comp hφ_mono.tendsto_atTop
      havail := fun k => havail (φ k), hk := fun k => hk (φ k), wr := fun k => wr (φ k)
      m := m ∘ φ, hm_gt := fun k => hm_gt (φ k), hm0 := hm0.comp hφ_mono.tendsto_atTop
      hB0 := hB0.comp hφ_mono.tendsto_atTop
      ell0 := ell0, hell0_nn := hell0_nn, hell0_lt := hell0_lt, hell0 := hell0.comp hφ_mono.tendsto_atTop
      lam0 := lam0, hlam0_nn := hlam_icc.1, hlam0_le := hlam_icc.2, hlam0 := hlam_tend }
  have hib_ex : ∀ k, ∃ ib : InnerBounds (cs.lp k) (cs.a k) (wellZ0 b₀ c₀ s),
      ib.c_F = c_F ∧ ib.C_F = C_F ∧ ib.e = 12 * (|(cs.p k).α| + |2 - (cs.p k).k| + |(cs.lp k).B|) ∧
      cs.a k < (cs.wr k).p_ν ^ (1 / (cs.lp k).k) ∧
      ∀ x : ℝ, cs.a k < x → x < m_hi → OuterDomMem op (cs.lp k) x := fun k =>
    hdom_all (cs.p k) (hall (φ k)).1 (cs.havail k) (cs.hk k) (cs.wr k) (hall (φ k)).2.1
  have he0 : Tendsto (fun k => 12 * (|(cs.p k).α| + |2 - (cs.p k).k| + |(cs.lp k).B|)) atTop (𝓝 0) := by
    have hfin := NormalParams.toFinCLE.continuous.continuousAt.tendsto.comp cs.hp
    have hα0 : Tendsto (fun k => (cs.p k).α) atTop (𝓝 0) :=
      (continuous_apply (5 : Fin 7)).continuousAt.tendsto.comp hfin
    have hk0 : Tendsto (fun k => (cs.p k).k) atTop (𝓝 2) :=
      (continuous_apply (0 : Fin 7)).continuousAt.tendsto.comp hfin
    have h1 : Tendsto (fun k => |(cs.p k).α|) atTop (𝓝 0) := by
      rw [← abs_zero]; exact hα0.abs
    have h2 : Tendsto (fun k => |2 - (cs.p k).k|) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = |2 - 2| by norm_num]
      exact ((tendsto_const_nhds (x := (2 : ℝ))).sub hk0).abs
    have h3 : Tendsto (fun k => |(cs.lp k).B|) atTop (𝓝 0) := by
      rw [← abs_zero]; exact cs.hB0.abs
    convert ((h1.add h2).add h3).const_mul (12 : ℝ) using 1
    norm_num
  let ctx : Case1Ctx :=
    { seq := cs, c_lim := c_lim, z₀ := wellZ0 b₀ c₀ s, c_F := c_F, C_F := C_F, op := op
      hz0_pos := wellZ0_pos hval hs hnot_pos
      hz0_le1 := (wellZ0_le_quarter b₀ c₀ s).trans (by norm_num)
      hcF_pos := hcF, hCF_pos := hCF
      ib := fun k => (hib_ex k).choose
      hcF_eq := fun k => (hib_ex k).choose_spec.1
      hCF_eq := fun k => (hib_ex k).choose_spec.2.1
      he0 := he0.congr (fun k => (hib_ex k).choose_spec.2.2.1.symm)
      hm_z0 := fun k => (hall (φ k)).2.2.1.trans hm_hi_lt
      hdom := fun k => (hib_ex k).choose_spec.2.2.2.2 _ (cs.hm_gt k) (hall (φ k)).2.2.1
      hL0 := fun k => (hall (φ k)).2.2.2 }
  have hpos := Case1Ctx.prop_slope_case1 ctx (μ ∘ φ) (fun k => hμ_ne (φ k))
    (w ∘ φ) w₀ (hw.comp hφ_mono.tendsto_atTop) hwA
    (fun k => hA (φ k)) (fun k => hB (φ k)) (fun k => hC (φ k))
  obtain ⟨k, hk_pos⟩ := hpos.exists
  exact (hk_pos.not_ge (hbad (φ k))).elim

private lemma prop_slope_subseq_case2 {b₀ c₀ s c_lim : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    (hc_lim : c_lim = if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    (hB0 : Tendsto (fun n => (wellLienard c₀ s hs (p n) (hk n)).B) atTop (𝓝 0))
    {m : ℕ → ℝ}
    (hm_gt : ∀ n, (if (wellLienard c₀ s hs (p n) (hk n)).d = 0 then 0
      else (wr n).L ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k)) < m n)
    (hm0 : Tendsto m atTop (𝓝 0))
    (ha_lim : Tendsto (fun n => (if (wellLienard c₀ s hs (p n) (hk n)).d = 0 then 0
      else (wr n).L ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k)) / m n) atTop (𝓝 1))
    (r b₁ m_hi c_F C_F : ℝ) (hr : 0 < r) (hb₁ : 0 < b₁) (hm_hi_pos : 0 < m_hi) (hm_hi_lt : m_hi < wellZ0 b₀ c₀ s)
    (hcF : 0 < c_F) (hCF : 0 < C_F)
    (hdom_all : ∀ q : NormalParams, dist q ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r →
      ¬ isUnavailableSide b₀ c₀ s q.c → ∀ (hkq : 0 < q.k) (wrq : WellRootData (wellLienard c₀ s hs q hkq)),
        let lpq := wellLienard c₀ s hs q hkq
        let aq := if lpq.d = 0 then 0 else wrq.L ^ (1 / lpq.k)
        |lpq.B| < b₁ → ∃ ib : InnerBounds lpq aq (wellZ0 b₀ c₀ s),
          ib.c_F = c_F ∧ ib.C_F = C_F ∧ ib.e = 12 * (|q.α| + |2 - q.k| + |lpq.B|) ∧
          aq < wrq.p_ν ^ (1 / lpq.k) ∧ ∀ x : ℝ, aq < x → x < m_hi → OuterDomMem op lpq x)
    (hall : ∀ n, dist (p n) ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r ∧
      |(wellLienard c₀ s hs (p n) (hk n)).B| < b₁ ∧ m n < m_hi ∧
      L_crit op (wellLienard c₀ s hs (p n) (hk n)) (m n) = 0)
    {μ : ℕ → ℝ} (hμ_ne : ∀ n, μ n ≠ 0)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w₀)) (hwA : w₀.1 ≠ 0)
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2)
    (hbad : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A *
      deriv (L_crit op (wellLienard c₀ s hs (p n) (hk n))) (m n) ≤ 0) : False := by
  let cs : Case2Seq :=
    { b₀ := b₀, c₀ := c₀, s := s, hval := hval, hc0_eq := hc0_eq, hs := hs, hnot_pos := hnot_pos
      p := p, hp := hp, havail := havail, hk := hk, wr := wr
      m := m, hm_gt := hm_gt, hm0 := hm0, hB0 := hB0, ha_lim := ha_lim }
  have hib_ex : ∀ n, ∃ ib : InnerBounds (cs.lp n) (cs.a n) (wellZ0 b₀ c₀ s),
      ib.c_F = c_F ∧ ib.C_F = C_F ∧ ib.e = 12 * (|(cs.p n).α| + |2 - (cs.p n).k| + |(cs.lp n).B|) ∧
      cs.a n < (cs.wr n).p_ν ^ (1 / (cs.lp n).k) ∧
      ∀ x : ℝ, cs.a n < x → x < m_hi → OuterDomMem op (cs.lp n) x := fun n =>
    hdom_all (cs.p n) (hall n).1 (cs.havail n) (cs.hk n) (cs.wr n) (hall n).2.1
  have he0 : Tendsto (fun n => 12 * (|(cs.p n).α| + |2 - (cs.p n).k| + |(cs.lp n).B|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => |(cs.p n).α|) atTop (𝓝 0) := by
      simpa using cs.p_comps_tendsto.2.2.2.2.2.1.abs
    have h2 : Tendsto (fun n => |2 - (cs.p n).k|) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub cs.p_comps_tendsto.1 |>.abs
    have h3 : Tendsto (fun n => |(cs.lp n).B|) atTop (𝓝 0) := by
      rw [← abs_zero]; exact cs.hB0.abs
    convert ((h1.add h2).add h3).const_mul (12 : ℝ) using 1
    norm_num
  let ctx : Case2Ctx :=
    { seq := cs, c_lim := c_lim, z₀ := wellZ0 b₀ c₀ s, c_F := c_F, C_F := C_F, op := op
      hz0_pos := wellZ0_pos hval hs hnot_pos
      hz0_le1 := (wellZ0_le_quarter b₀ c₀ s).trans (by norm_num)
      hcF_pos := hcF, hCF_pos := hCF
      ib := fun n => (hib_ex n).choose
      hcF_eq := fun n => (hib_ex n).choose_spec.1
      hCF_eq := fun n => (hib_ex n).choose_spec.2.1
      he0 := he0.congr (fun n => (hib_ex n).choose_spec.2.2.1.symm)
      hm_z0 := fun n => (hall n).2.2.1.trans hm_hi_lt
      hdom := fun n => (hib_ex n).choose_spec.2.2.2.2 _ (cs.hm_gt n) (hall n).2.2.1
      hL0 := fun n => (hall n).2.2.2 }
  have hpos := prop_slope_case2 ctx μ hμ_ne w w₀ hw hwA hA hB hC
  obtain ⟨n, hn_pos⟩ := hpos.exists
  exact (hn_pos.not_ge (hbad n)).elim

theorem prop_slope {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    (hB0 : Tendsto (fun n => (wellLienard c₀ s hs (p n) (hk n)).B) atTop (𝓝 0))
    {c_lim : ℝ} (hc_lim : c_lim = if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s))
    {m : ℕ → ℝ}
    (hm_gt : ∀ n, (if (wellLienard c₀ s hs (p n) (hk n)).d = 0 then 0
      else (wr n).L ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k)) < m n)
    (hm_lt : ∀ n, m n < wellZ0 b₀ c₀ s)
    (hm0 : Tendsto m atTop (𝓝 0))
    (hL0 : ∀ᶠ n in atTop, L_crit op (wellLienard c₀ s hs (p n) (hk n)) (m n) = 0)
    {μ : ℕ → ℝ} (hμ_ne : ∀ n, μ n ≠ 0)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w₀)) (hwA : w₀.1 ≠ 0)
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2) :
    ∀ᶠ n in atTop, 0 < (wellLienard c₀ s hs (p n) (hk n)).A *
      deriv (L_crit op (wellLienard c₀ s hs (p n) (hk n))) (m n) := by
  by_contra hnot
  obtain ⟨r, hr, b₁, hb₁, m_hi, hm_hi_pos, hm_hi_lt, c_F, C_F, hcF, hCF, hdom_all⟩ :=
    exists_outerDomMem_nhds hval hc0_eq hs hnot_pos hc_lim op
  let good : ℕ → Prop := fun n =>
    dist (p n) ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r ∧
    |(wellLienard c₀ s hs (p n) (hk n)).B| < b₁ ∧
    m n < m_hi ∧
    L_crit op (wellLienard c₀ s hs (p n) (hk n)) (m n) = 0 ∧
    (wellLienard c₀ s hs (p n) (hk n)).A *
      deriv (L_crit op (wellLienard c₀ s hs (p n) (hk n))) (m n) ≤ 0
  have hev_cond : ∀ᶠ n in atTop,
      dist (p n) ⟨2, 1, b₀, c₀, 0, 0, 0⟩ < r ∧
      |(wellLienard c₀ s hs (p n) (hk n)).B| < b₁ ∧
      m n < m_hi ∧
      L_crit op (wellLienard c₀ s hs (p n) (hk n)) (m n) = 0 := by
    have h1 := hp.eventually (Metric.ball_mem_nhds (⟨2, 1, b₀, c₀, 0, 0, 0⟩ : NormalParams) hr)
    have h2 : ∀ᶠ n in atTop, |(wellLienard c₀ s hs (p n) (hk n)).B| < b₁ := by
      filter_upwards [hB0.eventually (Metric.ball_mem_nhds 0 hb₁)] with n hn
      simpa [Metric.mem_ball, Real.dist_eq] using hn
    have h3 := hm0.eventually (Iio_mem_nhds hm_hi_pos)
    filter_upwards [h1, h2, h3, hL0] with n hn1 hn2 hn3 hn4
    exact ⟨hn1, hn2, hn3, hn4⟩
  have hfreq_bad : ∃ᶠ n in atTop, (wellLienard c₀ s hs (p n) (hk n)).A *
      deriv (L_crit op (wellLienard c₀ s hs (p n) (hk n))) (m n) ≤ 0 :=
    (Filter.not_eventually.1 hnot).mono fun _ hn => not_lt.1 hn
  have hfreq_good : ∀ N : ℕ, ∃ n ≥ N, good n := by
    rw [← Filter.frequently_atTop]
    exact hfreq_bad.and_eventually hev_cond |>.mono fun n ⟨hbad, hcond⟩ =>
      ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, hbad⟩
  let ψ : ℕ → ℕ := Nat.rec (hfreq_good 0).choose (fun _ k => (hfreq_good (k + 1)).choose)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k => by
    exact Nat.lt_of_succ_le (hfreq_good (ψ k + 1)).choose_spec.1
  have hψ_good : ∀ k, good (ψ k) := fun k => by
    cases k with
    | zero => exact (hfreq_good 0).choose_spec.2
    | succ k => exact (hfreq_good (ψ k + 1)).choose_spec.2
  let ratio : ℕ → ℝ := fun k =>
    (if (wellLienard c₀ s hs (p (ψ k)) (hk (ψ k))).d = 0 then 0
      else (wr (ψ k)).L ^ (1 / (wellLienard c₀ s hs (p (ψ k)) (hk (ψ k))).k)) / m (ψ k)
  have hratio_mem : ∀ k, ratio k ∈ Set.Icc (0 : ℝ) 1 := fun k => by
    have ha_nn : 0 ≤ if (wellLienard c₀ s hs (p (ψ k)) (hk (ψ k))).d = 0 then (0 : ℝ)
        else (wr (ψ k)).L ^ (1 / (wellLienard c₀ s hs (p (ψ k)) (hk (ψ k))).k) := by
      split_ifs; exact le_rfl; exact Real.rpow_nonneg (wr (ψ k)).hL_nonneg _
    have hm_pos : 0 < m (ψ k) := ha_nn.trans_lt (hm_gt (ψ k))
    exact ⟨div_nonneg ha_nn hm_pos.le, (div_le_one hm_pos).2 (hm_gt (ψ k)).le⟩
  obtain ⟨ell0, hell_icc, φ, hφ_mono, hell_tend⟩ := isCompact_Icc.tendsto_subseq hratio_mem
  let τ : ℕ → ℕ := ψ ∘ φ
  have hτ_mono : StrictMono τ := hψ_mono.comp hφ_mono
  by_cases hell : ell0 < 1
  · exact prop_slope_subseq_case1 hval hc0_eq hs hnot_pos hc_lim op
      (hp.comp hτ_mono.tendsto_atTop) (fun k => havail (τ k)) (fun k => hk (τ k))
      (hB0.comp hτ_mono.tendsto_atTop) (fun k => hm_gt (τ k)) (hm0.comp hτ_mono.tendsto_atTop)
      hell_icc.1 hell hell_tend r b₁ m_hi c_F C_F hr hb₁ hm_hi_pos hm_hi_lt hcF hCF hdom_all
      (fun k => ⟨(hψ_good (φ k)).1, (hψ_good (φ k)).2.1, (hψ_good (φ k)).2.2.1, (hψ_good (φ k)).2.2.2.1⟩)
      (fun k => hμ_ne (τ k)) (hw.comp hτ_mono.tendsto_atTop) hwA
      (fun k => hA (τ k)) (fun k => hB (τ k)) (fun k => hC (τ k))
      (fun k => (hψ_good (φ k)).2.2.2.2)
  · have hell_eq1 : ell0 = 1 := le_antisymm hell_icc.2 (not_lt.1 hell)
    rw [hell_eq1] at hell_tend
    exact prop_slope_subseq_case2 hval hc0_eq hs hnot_pos hc_lim op
      (hp.comp hτ_mono.tendsto_atTop) (fun k => havail (τ k)) (fun k => hk (τ k))
      (hB0.comp hτ_mono.tendsto_atTop) (fun k => hm_gt (τ k)) (hm0.comp hτ_mono.tendsto_atTop)
      hell_tend r b₁ m_hi c_F C_F hr hb₁ hm_hi_pos hm_hi_lt hcF hCF hdom_all
      (fun k => ⟨(hψ_good (φ k)).1, (hψ_good (φ k)).2.1, (hψ_good (φ k)).2.2.1, (hψ_good (φ k)).2.2.2.1⟩)
      (fun k => hμ_ne (τ k)) (hw.comp hτ_mono.tendsto_atTop) hwA
      (fun k => hA (τ k)) (fun k => hB (τ k)) (fun k => hC (τ k))
      (fun k => (hψ_good (φ k)).2.2.2.2)

lemma no_two_zeros_of_deriv_pos_at_zeros {f : ℝ → ℝ} {x₁ x₂ : ℝ}
    (hx : x₁ < x₂)
    (hcont : ContinuousOn f (Set.Icc x₁ x₂))
    (hf1 : f x₁ = 0) (hf2 : f x₂ = 0)
    (hpos : ∀ x ∈ Set.Icc x₁ x₂, f x = 0 → DifferentiableAt ℝ f x ∧ 0 < deriv f x) :
    False := by
  let S : Set ℝ := { x ∈ Set.Icc x₁ x₂ | x₁ < x ∧ f x = 0 }
  have hx2_mem : x₂ ∈ S := ⟨⟨hx.le, le_rfl⟩, hx, hf2⟩
  have hS_ne : S.Nonempty := ⟨x₂, hx2_mem⟩
  have hS_bdd : BddBelow S := ⟨x₁, fun _ h => h.1.1⟩
  set x_star : ℝ := sInf S
  have hx_ge : x₁ ≤ x_star := le_csInf hS_ne fun _ h => h.1.1
  have hx_le : x_star ≤ x₂ := csInf_le hS_bdd hx2_mem
  have hx_zero : f x_star = 0 := by
    by_cases h1 : x_star = x₁
    · rw [h1, hf1]
    · by_contra hne
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1
        (hcont x_star ⟨hx_ge, hx_le⟩) |f x_star| (abs_pos.2 hne)
      obtain ⟨y, hy_mem, hy_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right x_star hδ_pos)
      have hy_ge : x_star ≤ y := csInf_le hS_bdd hy_mem
      have hdist : dist y x_star < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy_ge)]; linarith
      have hfd := hδ hy_mem.1 hdist
      rw [hy_mem.2.2, Real.dist_eq, zero_sub, abs_neg] at hfd
      exact lt_irrefl _ hfd
  have pos_right : ∀ c ∈ Set.Icc x₁ x₂, f c = 0 → ∃ u > c, ∀ y ∈ Set.Ioo c u, 0 < f y := by
    intro c hc hfc
    obtain ⟨hdc, hpc⟩ := hpos c hc hfc
    have hsl : Tendsto (slope f c) (𝓝[>] c) (𝓝 (deriv f c)) :=
      (hasDerivAt_iff_tendsto_slope.1 hdc.hasDerivAt).mono_left
        (nhdsWithin_mono _ fun _ (hy : c < _) => ne_of_gt hy)
    have hev : ∀ᶠ y in 𝓝[>] c, 0 < f y := by
      filter_upwards [hsl (Ioi_mem_nhds hpc), self_mem_nhdsWithin] with y hy_sl hy_gt
      have hy_pos : 0 < y - c := sub_pos.2 hy_gt
      have h1 : 0 < slope f c y := hy_sl
      rw [slope_def_field, hfc, sub_zero, lt_div_iff₀ hy_pos] at h1
      simpa using h1
    obtain ⟨u, hu_gt, hu_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    exact ⟨u, hu_gt, fun y hy => hu_sub hy⟩
  by_cases h1 : x_star = x₁
  · obtain ⟨u, hu_gt, hu⟩ := pos_right x₁ ⟨le_rfl, hx.le⟩ hf1
    obtain ⟨y, hy_mem, hy_lt⟩ := exists_lt_of_csInf_lt hS_ne (by change x_star < u; rw [h1]; exact hu_gt)
    have hfy_pos := hu y ⟨hy_mem.2.1, hy_lt⟩
    linarith [hy_mem.2.2]
  · have hx_gt : x₁ < x_star := lt_of_le_of_ne hx_ge (Ne.symm h1)
    obtain ⟨hds, hps⟩ := hpos x_star ⟨hx_ge, hx_le⟩ hx_zero
    have hsl_lt : Tendsto (slope f x_star) (𝓝[<] x_star) (𝓝 (deriv f x_star)) :=
      (hasDerivAt_iff_tendsto_slope.1 hds.hasDerivAt).mono_left
        (nhdsWithin_mono _ fun _ (hy : _ < x_star) => ne_of_lt hy)
    have hev_neg : ∀ᶠ y in 𝓝[<] x_star, f y < 0 := by
      filter_upwards [hsl_lt (Ioi_mem_nhds hps), self_mem_nhdsWithin] with y hy_sl hy_lt
      have h1 : 0 < (f y - 0) / (y - x_star) := by simpa [slope_def_field, hx_zero] using hy_sl
      exact (div_pos_iff.1 h1).elim (fun h => absurd h.2 (sub_neg.2 hy_lt).not_gt) (fun h => by linarith [h.1])
    obtain ⟨l, hl_lt, hl_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev_neg
    let z : ℝ := (max x₁ l + x_star) / 2
    have hz_mem : z ∈ Set.Ioo l x_star :=
      ⟨by dsimp [z]; linarith [le_max_right x₁ l, max_lt hx_gt hl_lt],
       by dsimp [z]; linarith [max_lt hx_gt hl_lt]⟩
    have hz_gt : x₁ < z := by dsimp [z]; linarith [le_max_left x₁ l, max_lt hx_gt hl_lt]
    have hfz_neg : f z < 0 := hl_sub hz_mem
    obtain ⟨u, hu_gt, hu_sub⟩ := pos_right x₁ ⟨le_rfl, hx.le⟩ hf1
    let w : ℝ := (x₁ + min u z) / 2
    have hw_mem : w ∈ Set.Ioo x₁ u :=
      ⟨by dsimp [w]; linarith [lt_min hu_gt hz_gt],
       by dsimp [w]; linarith [lt_min hu_gt hz_gt, min_le_left u z]⟩
    have hw_lt_z : w < z := by dsimp [w]; linarith [lt_min hu_gt hz_gt, min_le_right u z]
    have hfw_pos : 0 < f w := hu_sub w hw_mem
    have hsub_Icc : Set.Icc w z ⊆ Set.Icc x₁ x₂ := fun t ht =>
      ⟨hw_mem.1.le.trans ht.1, ht.2.trans (hz_mem.2.le.trans hx_le)⟩
    obtain ⟨r, hr_mem, hfr⟩ := intermediate_value_Icc' hw_lt_z.le (hcont.mono hsub_Icc)
      ⟨hfz_neg.le, hfw_pos.le⟩
    have hr_S : r ∈ S := ⟨hsub_Icc hr_mem, hw_mem.1.trans_le hr_mem.1, hfr⟩
    have hr_lt : r < x_star := hr_mem.2.trans_lt hz_mem.2
    exact hr_lt.not_ge (csInf_le hS_bdd hr_S)

lemma wellRootData_p_unique {lp : LienardParams} (wr₁ wr₂ : WellRootData lp) :
    wr₁.L = wr₂.L ∧ wr₁.p_ν = wr₂.p_ν := by
  have hL : wr₁.L = wr₂.L := by
    by_cases hd : lp.d = 0
    · rw [wr₁.hL_eq0_iff.1 hd, wr₂.hL_eq0_iff.1 hd]
    · by_contra hne
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have h1_pos : 0 < wr₁.L := lt_of_lt_of_le (by
            have hs_p : 0 < lp.σ * |lp.d| / 2 :=
              div_pos (mul_pos lp.hσ_pos (abs_pos.2 hd)) two_pos
            exact hs_p) (wr₁.hL_lo hd).le
        exact (wr₂.hU_neg_left wr₁.L ⟨h1_pos, h12⟩).ne (wr₁.hUL hd)
      · have h2_pos : 0 < wr₂.L := lt_of_lt_of_le (by
            have hs_p : 0 < lp.σ * |lp.d| / 2 :=
              div_pos (mul_pos lp.hσ_pos (abs_pos.2 hd)) two_pos
            exact hs_p) (wr₂.hL_lo hd).le
        exact (wr₁.hU_neg_left wr₂.L ⟨h2_pos, h21⟩).ne (wr₂.hUL hd)
  refine ⟨hL, ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h12 | h21
  · exact (wr₂.hU_pos_mid wr₁.p_ν ⟨hL ▸ wr₁.hp_gt, h12⟩).ne' wr₁.hUp
  · exact (wr₁.hU_pos_mid wr₂.p_ν ⟨hL.symm ▸ wr₂.hp_gt, h21⟩).ne' wr₂.hUp

private lemma wellZ0_lt_wr_e_ev {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    (wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))) :
    ∀ᶠ n in atTop, wellZ0 b₀ c₀ s < (wr n).p_ν ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k) := by
  let c_lim : ℝ := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩
    · exact hnot_pos ⟨rfl, hc⟩
    · simp [c_lim, hc0] at hc_nn; linarith
  have hP_pos : 0 < wellPlim b₀ c₀ s c_lim := (well_limit_props hval hs hnav_clim).1
  obtain ⟨r_wr, hr_wr, h_wr⟩ :=
    available_well_root_structure hval hc0_eq hs hnot_pos (ε := wellPlim b₀ c₀ s c_lim / 2) (half_pos hP_pos)
  have hz₀_lt : wellZ0 b₀ c₀ s < (wellPlim b₀ c₀ s c_lim / 2) ^ (1 / 2 : ℝ) := by
    have h1 := wellZ0_lt_sqrt_wellPlim hval hs hnot_pos
    have hsqrt_eq : Real.sqrt (wellPlim b₀ c₀ s c_lim) / 2 = Real.sqrt (wellPlim b₀ c₀ s c_lim / 4) := by
      calc Real.sqrt (wellPlim b₀ c₀ s c_lim) / 2
          = Real.sqrt (wellPlim b₀ c₀ s c_lim) / Real.sqrt (2 ^ 2) := by rw [Real.sqrt_sq zero_le_two]
        _ = Real.sqrt (wellPlim b₀ c₀ s c_lim / 4) := by
            rw [show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sqrt_div hP_pos.le 4]
    have h2 : Real.sqrt (wellPlim b₀ c₀ s c_lim) / 2 < Real.sqrt (wellPlim b₀ c₀ s c_lim / 2) := by
      rw [hsqrt_eq]; exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    simpa [Real.sqrt_eq_rpow] using h1.trans h2
  have hk_tend : Tendsto (fun n => (p n).k) atTop (𝓝 2) :=
    (continuous_apply (0 : Fin 7) |>.continuousAt.tendsto.comp
      (NormalParams.toFinCLE.continuous.continuousAt.tendsto.comp hp))
  have hrpow_cont : ContinuousAt (fun k : ℝ => (wellPlim b₀ c₀ s c_lim / 2) ^ (1 / k)) 2 :=
    (Real.continuousAt_const_rpow (half_pos hP_pos).ne').comp
      (continuousAt_const.div continuousAt_id two_ne_zero)
  have hz₀_ev : ∀ᶠ n in atTop, wellZ0 b₀ c₀ s < (wellPlim b₀ c₀ s c_lim / 2) ^ (1 / (p n).k) :=
    (hrpow_cont.tendsto.comp hk_tend) (Ioi_mem_nhds hz₀_lt)
  filter_upwards [hp.eventually (Metric.ball_mem_nhds _ hr_wr), hz₀_ev] with n hn_r hn_z
  obtain ⟨hk', wr', hpν', _⟩ := h_wr (p n) hn_r (havail n)
  have hpν_eq : (wr n).p_ν = wr'.p_ν := (wellRootData_p_unique (wr n) wr').2
  have hplim_eq : wellPlim b₀ c₀ s (p n).c = wellPlim b₀ c₀ s c_lim := by
    by_cases hds : s = -1 ∧ c₀ = 0
    · have hpc : (p n).c < 0 := by
        by_contra hge
        exact havail n ⟨hds.1, Or.inr ⟨hds.2, not_lt.1 hge⟩⟩
      have hclim_neg : c_lim < 0 := by simp [c_lim, hds]
      simp [wellPlim, hds, hpc, hclim_neg]
    · have h1 : ¬ (s = -1 ∧ c₀ = 0 ∧ (p n).c < 0) := fun h => hds ⟨h.1, h.2.1⟩
      have h2 : ¬ (s = -1 ∧ c₀ = 0 ∧ c_lim < 0) := fun h => hds ⟨h.1, h.2.1⟩
      rw [wellPlim, wellPlim, if_neg h1, if_neg h2]
  have hpν_gt : wellPlim b₀ c₀ s c_lim / 2 ≤ (wr n).p_ν := by
    rw [hpν_eq]
    have := (abs_lt.1 (hplim_eq ▸ hpν')).1
    linarith
  have hk_eq : (wellLienard c₀ s hs (p n) (hk n)).k = (p n).k := rfl
  rw [hk_eq]
  exact hn_z.trans_le (Real.rpow_le_rpow (half_pos hP_pos).le hpν_gt (div_nonneg zero_le_one (hk n).le))

private lemma no_two_L_crit_zeros_near_zero {b₀ c₀ s c_lim : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    (hc_lim : c_lim = if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    (hB0 : Tendsto (fun n => (wellLienard c₀ s hs (p n) (hk n)).B) atTop (𝓝 0))
    {m₁ m₂ : ℕ → ℝ}
    (hm₁_gt : ∀ n, (if (wellLienard c₀ s hs (p n) (hk n)).d = 0 then 0
      else (wr n).L ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k)) < m₁ n)
    (hm₁₂ : ∀ n, m₁ n < m₂ n) (hm₂_lt : ∀ n, m₂ n < wellZ0 b₀ c₀ s)
    (hm₂0 : Tendsto m₂ atTop (𝓝 0))
    (hL₁ : ∀ᶠ n in atTop, L_crit op (wellLienard c₀ s hs (p n) (hk n)) (m₁ n) = 0)
    (hL₂ : ∀ᶠ n in atTop, L_crit op (wellLienard c₀ s hs (p n) (hk n)) (m₂ n) = 0)
    {μ : ℕ → ℝ} (hμ_ne : ∀ n, μ n ≠ 0)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w₀)) (hwA : w₀.1 ≠ 0)
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2) : False := by
  obtain ⟨r, hr, b₁, hb₁, m_hi, hm_hi_pos, hm_hi_lt, c_F, C_F, hcF, hCF, hdom_all⟩ :=
    exists_outerDomMem_nhds hval hc0_eq hs hnot_pos hc_lim op
  have hslope_all : ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (m₁ n) (m₂ n),
      L_crit op (wellLienard c₀ s hs (p n) (hk n)) x = 0 →
      0 < (wellLienard c₀ s hs (p n) (hk n)).A *
        deriv (L_crit op (wellLienard c₀ s hs (p n) (hk n))) x := by
    by_contra hnot
    have hfreq : ∀ N : ℕ, ∃ n ≥ N, ∃ x ∈ Set.Icc (m₁ n) (m₂ n),
        L_crit op (wellLienard c₀ s hs (p n) (hk n)) x = 0 ∧
        (wellLienard c₀ s hs (p n) (hk n)).A *
          deriv (L_crit op (wellLienard c₀ s hs (p n) (hk n))) x ≤ 0 := by
      rw [← Filter.frequently_atTop]
      refine (Filter.not_eventually.1 hnot).mono fun n hn => ?_
      push Not at hn
      rcases hn with ⟨x, hx, hLx, hle⟩
      exact ⟨x, hx, hLx, hle⟩
    let φ : ℕ → ℕ := Nat.rec (hfreq 0).choose (fun _ k => (hfreq (k + 1)).choose)
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
      Nat.lt_of_succ_le (hfreq (φ k + 1)).choose_spec.1
    have hφ_spec : ∀ k, ∃ x ∈ Set.Icc (m₁ (φ k)) (m₂ (φ k)),
        L_crit op (wellLienard c₀ s hs (p (φ k)) (hk (φ k))) x = 0 ∧
        (wellLienard c₀ s hs (p (φ k)) (hk (φ k))).A *
          deriv (L_crit op (wellLienard c₀ s hs (p (φ k)) (hk (φ k)))) x ≤ 0 := fun k => by
      cases k with
      | zero => exact (hfreq 0).choose_spec.2
      | succ k => exact (hfreq (φ k + 1)).choose_spec.2
    let m_bad : ℕ → ℝ := fun k => (hφ_spec k).choose
    have hm_bad_gt : ∀ k, (if (wellLienard c₀ s hs (p (φ k)) (hk (φ k))).d = 0 then 0
        else (wr (φ k)).L ^ (1 / (wellLienard c₀ s hs (p (φ k)) (hk (φ k))).k)) < m_bad k := fun k =>
      (hm₁_gt (φ k)).trans_le (hφ_spec k).choose_spec.1.1
    have hm_bad_lt : ∀ k, m_bad k < wellZ0 b₀ c₀ s := fun k =>
      (hφ_spec k).choose_spec.1.2.trans_lt (hm₂_lt (φ k))
    have hm_bad0 : Tendsto m_bad atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hm₂0.comp hφ_mono.tendsto_atTop) ?_ (Eventually.of_forall fun k => (hφ_spec k).choose_spec.1.2)
      exact Eventually.of_forall fun k => by
        have ha_nn : 0 ≤ if (wellLienard c₀ s hs (p (φ k)) (hk (φ k))).d = 0 then (0 : ℝ)
            else (wr (φ k)).L ^ (1 / (wellLienard c₀ s hs (p (φ k)) (hk (φ k))).k) := by
          split_ifs; exact le_rfl; exact Real.rpow_nonneg (wr (φ k)).hL_nonneg _
        exact (ha_nn.trans_lt (hm_bad_gt k)).le
    have hpos := prop_slope hval hc0_eq hs hnot_pos (hp.comp hφ_mono.tendsto_atTop)
      (fun k => havail (φ k)) (fun k => hk (φ k)) (hB0.comp hφ_mono.tendsto_atTop)
      hc_lim op hm_bad_gt hm_bad_lt hm_bad0 (Eventually.of_forall fun k => (hφ_spec k).choose_spec.2.1)
      (fun k => hμ_ne (φ k)) (hw.comp hφ_mono.tendsto_atTop) hwA
      (fun k => hA (φ k)) (fun k => hB (φ k)) (fun k => hC (φ k))
    obtain ⟨k, hk_pos⟩ := hpos.exists
    exact hk_pos.not_ge (hφ_spec k).choose_spec.2.2
  have hwA_ev : ∀ᶠ n in atTop, (w n).1 ≠ 0 :=
    ((continuous_fst.tendsto w₀).comp hw) (isOpen_ne.mem_nhds hwA)
  have hB_ev : ∀ᶠ n in atTop, |(wellLienard c₀ s hs (p n) (hk n)).B| < b₁ := by
    filter_upwards [hB0.eventually (Metric.ball_mem_nhds 0 hb₁)] with n hn
    simpa [Metric.mem_ball, Real.dist_eq] using hn
  obtain ⟨n, hnp, hnB, hm2_hi, hnL1, hnL2, hnsl, hn_wA⟩ :=
    ((hp.eventually (Metric.ball_mem_nhds _ hr)).and (hB_ev.and ((hm₂0.eventually (Iio_mem_nhds hm_hi_pos)).and
      (hL₁.and (hL₂.and (hslope_all.and hwA_ev)))))).exists
  let lp := wellLienard c₀ s hs (p n) (hk n)
  let ib := (hdom_all (p n) hnp (havail n) (hk n) (wr n) hnB).choose
  have hdom_fn : ∀ x : ℝ, (if lp.d = 0 then 0 else (wr n).L ^ (1 / lp.k)) < x → x < m_hi →
      OuterDomMem op lp x :=
    (hdom_all (p n) hnp (havail n) (hk n) (wr n) hnB).choose_spec.2.2.2.2
  have hcd_on : ∀ x ∈ Set.Icc (m₁ n) (m₂ n), ContDiffAt ℝ (⊤ : ℕ∞) (L_crit op lp) x := fun x hx =>
    L_crit_contDiffAt op ib ((hm₁_gt n).trans_le hx.1)
      (hx.2.trans_lt (hm₂_lt n)) (hdom_fn x ((hm₁_gt n).trans_le hx.1) (hx.2.trans_lt hm2_hi))
  have hA_ne : lp.A ≠ 0 := by rw [hA n]; exact mul_ne_zero (hμ_ne n) hn_wA
  refine no_two_zeros_of_deriv_pos_at_zeros (f := fun x => lp.A * L_crit op lp x) (hm₁₂ n) ?_ ?_ ?_ ?_
  · exact ContinuousOn.mul continuousOn_const fun x hx => (hcd_on x hx).continuousAt.continuousWithinAt
  · change lp.A * L_crit op lp (m₁ n) = 0; rw [hnL1, mul_zero]
  · change lp.A * L_crit op lp (m₂ n) = 0; rw [hnL2, mul_zero]
  · intro x hx hfx
    have hLx : L_crit op lp x = 0 := (mul_eq_zero.1 hfx).resolve_left hA_ne
    have hdiff_L : DifferentiableAt ℝ (L_crit op lp) x := (hcd_on x hx).differentiableAt (by simp)
    refine ⟨hdiff_L.const_mul _, ?_⟩
    rw [deriv_const_mul _ hdiff_L]
    exact hnsl x hx hLx

lemma finset_mult_ge_three_cases {α : Type*} [DecidableEq α] (S : Finset α) (mult : α → ℕ)
    (hpos : ∀ a ∈ S, 1 ≤ mult a) (hsum : 3 ≤ ∑ a ∈ S, mult a) :
    (∃ a ∈ S, 3 ≤ mult a) ∨
    (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ 2 ≤ mult a) ∨
    (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
  by_cases h1 : ∃ a ∈ S, 3 ≤ mult a
  · exact Or.inl h1
  · right
    by_cases h2 : ∃ a ∈ S, 2 ≤ mult a
    · left
      obtain ⟨a, ha, ha2⟩ := h2
      have hrem : ∃ b ∈ S.erase a, True := by
        by_contra hempty
        push Not at hempty
        have hS_sub : S ⊆ {a} := fun x hx => by
          by_contra hxa
          exact hempty x (Finset.mem_erase.2 ⟨Finset.mem_singleton.not.1 hxa, hx⟩)
        have hle : ∑ x ∈ S, mult x ≤ mult a :=
          (Finset.sum_le_sum_of_subset hS_sub).trans (by simp)
        have ha_lt : mult a < 3 := not_le.1 fun h3 => h1 ⟨a, ha, h3⟩
        omega
      obtain ⟨b, hb, _⟩ := hrem
      exact ⟨a, ha, b, Finset.mem_of_mem_erase hb, (Finset.ne_of_mem_erase hb).symm, ha2⟩
    · right
      have hcard : 3 ≤ S.card := by
        have hle1 : ∀ a ∈ S, mult a ≤ 1 := fun a ha => by
          by_contra hgt; exact h2 ⟨a, ha, by omega⟩
        calc 3 ≤ ∑ a ∈ S, mult a := hsum
          _ ≤ ∑ _a ∈ S, (1 : ℕ) := Finset.sum_le_sum hle1
          _ = S.card := by simp
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 (by omega : 2 < S.card)
      exact ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩

private lemma sort3_m {α : Type*} (f : α → ℝ) (a b c : α)
    (hab : f a ≠ f b) (hac : f a ≠ f c) (hbc : f b ≠ f c) :
    ∃ x₁ x₂ x₃ : α, (x₁ = a ∨ x₁ = b ∨ x₁ = c) ∧
      (x₂ = a ∨ x₂ = b ∨ x₂ = c) ∧ (x₃ = a ∨ x₃ = b ∨ x₃ = c) ∧
      f x₁ < f x₂ ∧ f x₂ < f x₃ := by
  rcases lt_or_gt_of_ne hab with h1 | h1
  · rcases lt_or_gt_of_ne hac with h2 | h2
    · rcases lt_or_gt_of_ne hbc with h3 | h3
      · exact ⟨a, b, c, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), h1, h3⟩
      · exact ⟨a, c, b, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), h2, h3⟩
    · exact ⟨c, a, b, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl), h2, h1⟩
  · rcases lt_or_gt_of_ne hbc with h3 | h3
    · rcases lt_or_gt_of_ne hac with h2 | h2
      · exact ⟨b, a, c, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl), h1, h2⟩
      · exact ⟨b, c, a, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl, h3, h2⟩
    · exact ⟨c, b, a, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl, h3, h1⟩

private lemma pick_boundary_pair {b₀ c₀ s c_lim : ℝ} (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s))
    {lp : LienardParams} {wr : WellRootData lp} {S : Finset (Set (ℝ × ℝ))}
    {a m_hi : ℝ} (ib : InnerBounds lp a (wellZ0 b₀ c₀ s))
    (so : ∀ Γ ∈ S, SingleOval lp wr Γ)
    (hm_hi_lt : m_hi < wellZ0 b₀ c₀ s)
    (ha_lt : ∀ Γ (hΓ : Γ ∈ S), a < (so Γ hΓ).m) (hm_lt : ∀ Γ (hΓ : Γ ∈ S), (so Γ hΓ).m < m_hi)
    (hz_lt : ∀ Γ (hΓ : Γ ∈ S), wellZ0 b₀ c₀ s < (so Γ hΓ).n)
    (hdom : ∀ x : ℝ, a < x → x < m_hi → OuterDomMem op lp x)
    (hcase : (∃ Γ₁ ∈ S, ∃ Γ₂ ∈ S, Γ₁ ≠ Γ₂ ∧ 2 ≤ limitCycleMultiplicity (normalField lp.toNormalParams) Γ₁) ∨
      (∃ Γ₁ ∈ S, ∃ Γ₂ ∈ S, ∃ Γ₃ ∈ S, Γ₁ ≠ Γ₂ ∧ Γ₁ ≠ Γ₃ ∧ Γ₂ ≠ Γ₃)) :
    ∃ Γ_max, ∃ hΓ_max : Γ_max ∈ S, ∃ x₁ x₂ : ℝ,
      a < x₁ ∧ x₁ < x₂ ∧ x₂ ≤ (so Γ_max hΓ_max).m ∧
      L_crit op lp x₁ = 0 ∧ L_crit op lp x₂ = 0 := by
  rcases hcase with ⟨Γ₁, hΓ₁, Γ₂, hΓ₂, hne, hmult₁⟩ | ⟨Γ₁, hΓ₁, Γ₂, hΓ₂, Γ₃, hΓ₃, h12, h13, h23⟩
  · have hm_ne : (so Γ₁ hΓ₁).m ≠ (so Γ₂ hΓ₂).m :=
      fun heq => hne (singleOval_m_inj (so Γ₁ hΓ₁) (so Γ₂ hΓ₂) heq)
    have hb1 := singleOval_delta_bridge op (so Γ₁ hΓ₁) ib (ha_lt Γ₁ hΓ₁) ((hm_lt Γ₁ hΓ₁).trans hm_hi_lt)
      (hz_lt Γ₁ hΓ₁) (hdom _ (ha_lt Γ₁ hΓ₁) (hm_lt Γ₁ hΓ₁))
    have hb2 := singleOval_delta_bridge op (so Γ₂ hΓ₂) ib (ha_lt Γ₂ hΓ₂) ((hm_lt Γ₂ hΓ₂).trans hm_hi_lt)
      (hz_lt Γ₂ hΓ₂) (hdom _ (ha_lt Γ₂ hΓ₂) (hm_lt Γ₂ hΓ₂))
    have hL1 := hb1.2.2.1 hmult₁
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · obtain ⟨xm, hxm, hLxm⟩ := exists_L_crit_zero_between op ib (ha_lt Γ₁ hΓ₁) hlt
        ((hm_lt Γ₂ hΓ₂).trans hm_hi_lt)
        (fun x hx => hdom x ((ha_lt Γ₁ hΓ₁).trans_le hx.1) (hx.2.trans_lt (hm_lt Γ₂ hΓ₂)))
        hb1.1 hb2.1
      exact ⟨Γ₂, hΓ₂, (so Γ₁ hΓ₁).m, xm, ha_lt Γ₁ hΓ₁, hxm.1, hxm.2.le, hL1, hLxm⟩
    · obtain ⟨xm, hxm, hLxm⟩ := exists_L_crit_zero_between op ib (ha_lt Γ₂ hΓ₂) hgt
        ((hm_lt Γ₁ hΓ₁).trans hm_hi_lt)
        (fun x hx => hdom x ((ha_lt Γ₂ hΓ₂).trans_le hx.1) (hx.2.trans_lt (hm_lt Γ₁ hΓ₁)))
        hb2.1 hb1.1
      exact ⟨Γ₁, hΓ₁, xm, (so Γ₁ hΓ₁).m, (ha_lt Γ₂ hΓ₂).trans hxm.1, hxm.2, le_rfl, hLxm, hL1⟩
  · obtain ⟨G₁, G₂, G₃, hG1, hG2, hG3, hm12, hm23⟩ := sort3_m (fun Γ : S => (so Γ.1 Γ.2).m)
      ⟨Γ₁, hΓ₁⟩ ⟨Γ₂, hΓ₂⟩ ⟨Γ₃, hΓ₃⟩
      (fun h => h12 (singleOval_m_inj (so Γ₁ hΓ₁) (so Γ₂ hΓ₂) h))
      (fun h => h13 (singleOval_m_inj (so Γ₁ hΓ₁) (so Γ₃ hΓ₃) h))
      (fun h => h23 (singleOval_m_inj (so Γ₂ hΓ₂) (so Γ₃ hΓ₃) h))
    have hb1 := singleOval_delta_bridge op (so G₁.1 G₁.2) ib (ha_lt G₁.1 G₁.2)
      ((hm_lt G₁.1 G₁.2).trans hm_hi_lt) (hz_lt G₁.1 G₁.2) (hdom _ (ha_lt G₁.1 G₁.2) (hm_lt G₁.1 G₁.2))
    have hb2 := singleOval_delta_bridge op (so G₂.1 G₂.2) ib (ha_lt G₂.1 G₂.2)
      ((hm_lt G₂.1 G₂.2).trans hm_hi_lt) (hz_lt G₂.1 G₂.2) (hdom _ (ha_lt G₂.1 G₂.2) (hm_lt G₂.1 G₂.2))
    have hb3 := singleOval_delta_bridge op (so G₃.1 G₃.2) ib (ha_lt G₃.1 G₃.2)
      ((hm_lt G₃.1 G₃.2).trans hm_hi_lt) (hz_lt G₃.1 G₃.2) (hdom _ (ha_lt G₃.1 G₃.2) (hm_lt G₃.1 G₃.2))
    obtain ⟨x₁, hx₁, hLx₁⟩ := exists_L_crit_zero_between op ib (ha_lt G₁.1 G₁.2) hm12
      ((hm_lt G₂.1 G₂.2).trans hm_hi_lt)
      (fun x hx => hdom x ((ha_lt G₁.1 G₁.2).trans_le hx.1) (hx.2.trans_lt (hm_lt G₂.1 G₂.2)))
      hb1.1 hb2.1
    obtain ⟨x₂, hx₂, hLx₂⟩ := exists_L_crit_zero_between op ib (ha_lt G₂.1 G₂.2) hm23
      ((hm_lt G₃.1 G₃.2).trans hm_hi_lt)
      (fun x hx => hdom x ((ha_lt G₂.1 G₂.2).trans_le hx.1) (hx.2.trans_lt (hm_lt G₃.1 G₃.2)))
      hb2.1 hb3.1
    exact ⟨G₃.1, G₃.2, x₁, x₂, (ha_lt G₁.1 G₁.2).trans hx₁.1, hx₁.2.trans hx₂.1, hx₂.2.le, hLx₁, hLx₂⟩

lemma trunc_sum_ge_of_enat_sum {α : Type*} (S : Finset α) (m : α → ℕ∞)
    {k : ℕ} (hk : k ≤ 3) (hsum : (k : ℕ∞) ≤ ∑ a ∈ S, m a) :
    k ≤ ∑ a ∈ S, (min (3 : ℕ∞) (m a)).toNat := by
  have h1 : ∀ a ∈ S, min (3 : ℕ∞) (m a) ≠ ⊤ := fun a _ =>
    (min_le_left (3 : ℕ∞) (m a)).trans_lt (ENat.natCast_lt_top 3) |>.ne
  have h2 : ∑ a ∈ S, ((min (3 : ℕ∞) (m a)).toNat : ℕ∞) =
      ∑ a ∈ S, min (3 : ℕ∞) (m a) :=
    Finset.sum_congr rfl fun a ha => ENat.natCast_toNat (h1 a ha)
  have h3 : (k : ℕ∞) ≤ ∑ a ∈ S, min (3 : ℕ∞) (m a) := by
    by_cases h_ex : ∃ a ∈ S, (3 : ℕ∞) ≤ m a
    · obtain ⟨a, ha, ha3⟩ := h_ex
      calc (k : ℕ∞) ≤ (3 : ℕ∞) := Nat.cast_le.2 hk
        _ = min (3 : ℕ∞) (m a) := (min_eq_left ha3).symm
        _ ≤ ∑ x ∈ S, min (3 : ℕ∞) (m x) :=
            Finset.single_le_sum (f := fun x => min (3 : ℕ∞) (m x)) (fun _ _ => zero_le) ha
    · push Not at h_ex
      have h_eq : ∀ a ∈ S, min (3 : ℕ∞) (m a) = m a := fun a ha =>
        min_eq_right (h_ex a ha).le
      rwa [Finset.sum_congr rfl h_eq]
  rw [← h2, ← Nat.cast_sum, Nat.cast_le] at h3
  exact h3

private lemma freq_subseq {P : ℕ → Prop} (hfreq : ∃ᶠ n in atTop, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  have hf : ∀ N : ℕ, ∃ n ≥ N, P n := Filter.frequently_atTop.1 hfreq
  let φ : ℕ → ℕ := Nat.rec (hf 0).choose (fun _ k => (hf (k + 1)).choose)
  refine ⟨φ, strictMono_nat_of_lt_succ fun k => Nat.lt_of_succ_le (hf (φ k + 1)).choose_spec.1,
    fun k => by cases k with | zero => exact (hf 0).choose_spec.2 | succ k => exact (hf (φ k + 1)).choose_spec.2⟩

private lemma bnd_tendsto_zero_of_forall {m : ℕ → ℝ} (hm_pos : ∀ n, 0 < m n)
    (hm_lt : ∀ ε > 0, ∀ᶠ n in atTop, m n < ε) : Tendsto m atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hm_lt ε hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (hm_pos n)]
  exact hN n hn

private lemma no_three_boundary_P1 {b₀ c₀ s c_lim : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    (hc_lim : c_lim = if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    (S : ℕ → Finset (Set (ℝ × ℝ)))
    (hS_orbit : ∀ n, ∀ Γ ∈ S n, IsPeriodicOrbit (normalField (p n)) Γ ∧ ∀ q ∈ Γ, 0 < s * q.1)
    (h_bnd : ∀ ε > 0, ∀ᶠ n in atTop, ∀ Γ ∈ S n,
      ∀ so : SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) Γ, so.m < ε)
    {μ : ℕ → ℝ} (hμ_ne : ∀ n, μ n ≠ 0)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w₀))
    (hw_ne : w₀.1 ≠ 0 ∨ w₀.2.1 ≠ 0 ∨ w₀.2.2 ≠ 0)
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2)
    (hP1 : ∀ n, ∃ Γ ∈ S n, 3 ≤ limitCycleMultiplicity (normalField (p n)) Γ) : False := by
  let Γ : ℕ → Set (ℝ × ℝ) := fun n => (hP1 n).choose
  have hΓ_mem : ∀ n, Γ n ∈ S n := fun n => (hP1 n).choose_spec.1
  have hΓ_mult : ∀ n, 3 ≤ limitCycleMultiplicity (normalField (p n)) (Γ n) := fun n =>
    (hP1 n).choose_spec.2
  let so : ∀ n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) (Γ n) := fun n =>
    ((wellLienard c₀ s hs (p n) (hk n)).exists_single_oval_of_well (wr n)
      (hS_orbit n (Γ n) (hΓ_mem n)).1 (fun q hq => (hS_orbit n (Γ n) (hΓ_mem n)).2 q hq)).some
  have hso_m0 : Tendsto (fun n => (so n).m) atTop (𝓝 0) :=
    bnd_tendsto_zero_of_forall (fun n => (so n).hm_pos) fun ε hε =>
      (h_bnd ε hε).mono fun n hn => hn (Γ n) (hΓ_mem n) (so n)
  have hB0 : Tendsto (fun n => (wellLienard c₀ s hs (p n) (hk n)).B) atTop (𝓝 0) :=
    eventually_B_tendsto_zero hval hc0_eq hs hnot_pos hp havail hk wr
      (fun n => (hS_orbit n (Γ n) (hΓ_mem n)).1) (fun n => (hS_orbit n (Γ n) (hΓ_mem n)).2)
  obtain ⟨r, hr, b₁, hb₁, m_hi, hm_hi_pos, hm_hi_lt, c_F, C_F, hcF, hCF, hdom_all⟩ :=
    exists_outerDomMem_nhds hval hc0_eq hs hnot_pos hc_lim op
  have h_e_gt := wellZ0_lt_wr_e_ev hval hc0_eq hs hnot_pos hp havail hk wr
  have hL_ev : ∀ᶠ n in atTop,
      L_crit op (wellLienard c₀ s hs (p n) (hk n)) (so n).m = 0 ∧
      deriv (L_crit op (wellLienard c₀ s hs (p n) (hk n))) (so n).m = 0 := by
    have hB_ev : ∀ᶠ n in atTop, |(wellLienard c₀ s hs (p n) (hk n)).B| < b₁ := by
      filter_upwards [hB0.eventually (Metric.ball_mem_nhds 0 hb₁)] with n hn
      simpa [Metric.mem_ball, Real.dist_eq] using hn
    have hhm_hi_ev : ∀ᶠ n in atTop, (so n).m < m_hi := hso_m0.eventually (Iio_mem_nhds hm_hi_pos)
    filter_upwards [hp.eventually (Metric.ball_mem_nhds _ hr), hB_ev, hhm_hi_ev, h_e_gt] with
      n hnp hnB hmh he_gt
    obtain ⟨ib, _, _, _, _, hdom⟩ := hdom_all (p n) hnp (havail n) (hk n) (wr n) hnB
    have hz_n : wellZ0 b₀ c₀ s < (so n).n := (he_gt.trans_eq (so n).he_eq.symm).trans (so n).he_lt_n
    exact (singleOval_delta_bridge op (so n) ib (so n).hm_gt_a (hmh.trans hm_hi_lt)
      hz_n (hdom _ (so n).hm_gt_a hmh)).2.2.2 (hΓ_mult n)
  have hm_lt_ev : ∀ᶠ n in atTop, (so n).m < wellZ0 b₀ c₀ s :=
    hso_m0.eventually (Iio_mem_nhds (wellZ0_pos hval hs hnot_pos))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hm_lt_ev
  let σ : ℕ → ℕ := fun k => k + N
  have hσ_mono : StrictMono σ := fun _ _ hab => Nat.add_lt_add_right hab N
  have hlem2 := lem_two hval hc0_eq hs hnot_pos (hp.comp hσ_mono.tendsto_atTop)
    (fun k => havail (σ k)) (fun k => hk (σ k))
    (fun k => (hS_orbit (σ k) (Γ (σ k)) (hΓ_mem (σ k))).1)
    (fun k => (hS_orbit (σ k) (Γ (σ k)) (hΓ_mem (σ k))).2)
    (fun k => so (σ k)) (hso_m0.comp hσ_mono.tendsto_atTop) hc_lim op
    (fun k => (so (σ k)).hm_gt_a) (fun k => hN (k + N) (Nat.le_add_left N k))
    (Eventually.of_forall fun _ => le_rfl) (hso_m0.comp hσ_mono.tendsto_atTop)
    ((hσ_mono.tendsto_atTop.eventually hL_ev).mono fun k h => h.1)
    (fun k => hμ_ne (σ k)) (hw.comp hσ_mono.tendsto_atTop) hw_ne
    (fun k => hA (σ k)) (fun k => hB (σ k)) (fun k => hC (σ k))
  have hslope := prop_slope hval hc0_eq hs hnot_pos (hp.comp hσ_mono.tendsto_atTop)
    (fun k => havail (σ k)) (fun k => hk (σ k)) (hB0.comp hσ_mono.tendsto_atTop) hc_lim op
    (fun k => (so (σ k)).hm_gt_a) (fun k => hN (k + N) (Nat.le_add_left N k))
    (hso_m0.comp hσ_mono.tendsto_atTop)
    ((hσ_mono.tendsto_atTop.eventually hL_ev).mono fun k h => h.1)
    (fun k => hμ_ne (σ k)) (hw.comp hσ_mono.tendsto_atTop) hlem2.2.2.1
    (fun k => hA (σ k)) (fun k => hB (σ k)) (fun k => hC (σ k))
  obtain ⟨k, hpos_k, hder0⟩ := (hslope.and (hσ_mono.tendsto_atTop.eventually hL_ev)).exists
  have hder_eq : deriv (L_crit op (wellLienard c₀ s hs ((p ∘ σ) k) (hk (σ k)))) (so (σ k)).m = 0 :=
    hder0.2
  rw [hder_eq, mul_zero] at hpos_k
  exact lt_irrefl 0 hpos_k

private lemma no_three_boundary_P23 {b₀ c₀ s c_lim : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    (hc_lim : c_lim = if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀)
    (op : OuterPassageData b₀ c₀ s c_lim (wellZ0 b₀ c₀ s))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c) (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    (S : ℕ → Finset (Set (ℝ × ℝ)))
    (hS_orbit : ∀ n, ∀ Γ ∈ S n, IsPeriodicOrbit (normalField (p n)) Γ ∧ ∀ q ∈ Γ, 0 < s * q.1)
    (h_bnd : ∀ ε > 0, ∀ᶠ n in atTop, ∀ Γ ∈ S n,
      ∀ so : SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) Γ, so.m < ε)
    {μ : ℕ → ℝ} (hμ_ne : ∀ n, μ n ≠ 0)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w₀))
    (hw_ne : w₀.1 ≠ 0 ∨ w₀.2.1 ≠ 0 ∨ w₀.2.2 ≠ 0)
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2)
    (hP23 : ∀ n, (∃ Γ₁ ∈ S n, ∃ Γ₂ ∈ S n, Γ₁ ≠ Γ₂ ∧ 2 ≤ limitCycleMultiplicity (normalField (p n)) Γ₁) ∨
      (∃ Γ₁ ∈ S n, ∃ Γ₂ ∈ S n, ∃ Γ₃ ∈ S n, Γ₁ ≠ Γ₂ ∧ Γ₁ ≠ Γ₃ ∧ Γ₂ ≠ Γ₃)) : False := by
  let so_any : ∀ n, ∀ Γ ∈ S n, SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) Γ :=
    fun n Γ hΓ => ((wellLienard c₀ s hs (p n) (hk n)).exists_single_oval_of_well (wr n)
      (hS_orbit n Γ hΓ).1 (fun q hq => (hS_orbit n Γ hΓ).2 q hq)).some
  have hS_ne : ∀ n, ∃ Γ ∈ S n, True := fun n => by
    rcases hP23 n with ⟨Γ₁, hΓ₁, _⟩ | ⟨Γ₁, hΓ₁, _⟩ <;> exact ⟨Γ₁, hΓ₁, trivial⟩
  have hB0 : Tendsto (fun n => (wellLienard c₀ s hs (p n) (hk n)).B) atTop (𝓝 0) :=
    eventually_B_tendsto_zero hval hc0_eq hs hnot_pos hp havail hk wr
      (fun n => (hS_orbit n _ (hS_ne n).choose_spec.1).1)
      (fun n => (hS_orbit n _ (hS_ne n).choose_spec.1).2)
  obtain ⟨r, hr, b₁, hb₁, m_hi, hm_hi_pos, hm_hi_lt, c_F, C_F, hcF, hCF, hdom_all⟩ :=
    exists_outerDomMem_nhds hval hc0_eq hs hnot_pos hc_lim op
  have h_e_gt := wellZ0_lt_wr_e_ev hval hc0_eq hs hnot_pos hp havail hk wr
  have hB_ev : ∀ᶠ n in atTop, |(wellLienard c₀ s hs (p n) (hk n)).B| < b₁ := by
    filter_upwards [hB0.eventually (Metric.ball_mem_nhds 0 hb₁)] with n hn
    simpa [Metric.mem_ball, Real.dist_eq] using hn
  have h_pair_ev : ∀ᶠ n in atTop, ∃ Γ_max, ∃ hΓ_max : Γ_max ∈ S n, ∃ x₁ x₂ : ℝ,
      (if (wellLienard c₀ s hs (p n) (hk n)).d = 0 then 0
        else (wr n).L ^ (1 / (wellLienard c₀ s hs (p n) (hk n)).k)) < x₁ ∧
      x₁ < x₂ ∧ x₂ ≤ (so_any n Γ_max hΓ_max).m ∧
      L_crit op (wellLienard c₀ s hs (p n) (hk n)) x₁ = 0 ∧
      L_crit op (wellLienard c₀ s hs (p n) (hk n)) x₂ = 0 := by
    filter_upwards [hp.eventually (Metric.ball_mem_nhds _ hr), hB_ev, h_bnd m_hi hm_hi_pos, h_e_gt] with
      n hnp hnB hm_hi_n he_gt
    obtain ⟨ib, _, _, _, _, hdom⟩ := hdom_all (p n) hnp (havail n) (hk n) (wr n) hnB
    obtain ⟨Γ_max, hΓ_max, x₁, x₂, hax, hx12, hx2m, hL1, hL2⟩ :=
      pick_boundary_pair op ib (so_any n) hm_hi_lt
        (fun Γ hΓ => (so_any n Γ hΓ).hm_gt_a) (fun Γ hΓ => hm_hi_n Γ hΓ (so_any n Γ hΓ))
        (fun Γ hΓ => (he_gt.trans_eq (so_any n Γ hΓ).he_eq.symm).trans (so_any n Γ hΓ).he_lt_n)
        hdom (hP23 n)
    exact ⟨Γ_max, hΓ_max, x₁, x₂, hax, hx12, hx2m, hL1, hL2⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h_pair_ev.and (h_bnd (wellZ0 b₀ c₀ s) (wellZ0_pos hval hs hnot_pos)))
  let σ : ℕ → ℕ := fun k => k + N
  have hσ_mono : StrictMono σ := fun _ _ hab => Nat.add_lt_add_right hab N
  let Γ_max : ℕ → Set (ℝ × ℝ) := fun k => (hN (σ k) (Nat.le_add_left N k)).1.choose
  have hΓ_max_mem : ∀ k, Γ_max k ∈ S (σ k) := fun k =>
    (hN (σ k) (Nat.le_add_left N k)).1.choose_spec.1
  let so_max : ∀ k, SingleOval (wellLienard c₀ s hs (p (σ k)) (hk (σ k))) (wr (σ k)) (Γ_max k) :=
    fun k => so_any (σ k) (Γ_max k) (hΓ_max_mem k)
  let x₁ : ℕ → ℝ := fun k => (hN (σ k) (Nat.le_add_left N k)).1.choose_spec.2.choose
  let x₂ : ℕ → ℝ := fun k => (hN (σ k) (Nat.le_add_left N k)).1.choose_spec.2.choose_spec.choose
  have hspec : ∀ k, _ < x₁ k ∧ x₁ k < x₂ k ∧ x₂ k ≤ (so_max k).m ∧
      L_crit op _ (x₁ k) = 0 ∧ L_crit op _ (x₂ k) = 0 :=
    fun k => (hN (σ k) (Nat.le_add_left N k)).1.choose_spec.2.choose_spec.choose_spec
  have hso_m0 : Tendsto (fun k => (so_max k).m) atTop (𝓝 0) :=
    bnd_tendsto_zero_of_forall (fun k => (so_max k).hm_pos) fun ε hε =>
      (hσ_mono.tendsto_atTop.eventually (h_bnd ε hε)).mono fun k hk => hk (Γ_max k) (hΓ_max_mem k) (so_max k)
  have hx2_0 : Tendsto x₂ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hso_m0
      (Eventually.of_forall fun k => by
        have ha_nn : 0 ≤ if (wellLienard c₀ s hs (p (σ k)) (hk (σ k))).d = 0 then (0 : ℝ)
            else (wr (σ k)).L ^ (1 / (wellLienard c₀ s hs (p (σ k)) (hk (σ k))).k) := by
          split_ifs; exact le_rfl; exact Real.rpow_nonneg (wr (σ k)).hL_nonneg _
        exact (ha_nn.trans_lt ((hspec k).1.trans (hspec k).2.1)).le)
      (Eventually.of_forall fun k => (hspec k).2.2.1)
  have hx2_lt_z0 : ∀ k, x₂ k < wellZ0 b₀ c₀ s := fun k =>
    (hspec k).2.2.1.trans_lt ((hN (σ k) (Nat.le_add_left N k)).2 (Γ_max k) (hΓ_max_mem k) (so_max k))
  have hlem2 := lem_two hval hc0_eq hs hnot_pos (hp.comp hσ_mono.tendsto_atTop)
    (fun k => havail (σ k)) (fun k => hk (σ k))
    (fun k => (hS_orbit (σ k) (Γ_max k) (hΓ_max_mem k)).1)
    (fun k => (hS_orbit (σ k) (Γ_max k) (hΓ_max_mem k)).2)
    so_max hso_m0 hc_lim op
    (fun k => (hspec k).1.trans (hspec k).2.1) hx2_lt_z0
    (Eventually.of_forall fun k => (hspec k).2.2.1) hx2_0
    (Eventually.of_forall fun k => (hspec k).2.2.2.2)
    (fun k => hμ_ne (σ k)) (hw.comp hσ_mono.tendsto_atTop) hw_ne
    (fun k => hA (σ k)) (fun k => hB (σ k)) (fun k => hC (σ k))
  exact no_two_L_crit_zeros_near_zero hval hc0_eq hs hnot_pos hc_lim op
    (hp.comp hσ_mono.tendsto_atTop) (fun k => havail (σ k)) (fun k => hk (σ k))
    (hB0.comp hσ_mono.tendsto_atTop) (fun k => (hspec k).1) (fun k => (hspec k).2.1) hx2_lt_z0
    hx2_0 (Eventually.of_forall fun k => (hspec k).2.2.2.1)
    (Eventually.of_forall fun k => (hspec k).2.2.2.2)
    (fun k => hμ_ne (σ k)) (hw.comp hσ_mono.tendsto_atTop) hlem2.2.2.1
    (fun k => hA (σ k)) (fun k => hB (σ k)) (fun k => hC (σ k))

theorem no_three_boundary_cycles {b₀ c₀ s : ℝ} (hval : ValidBaseParams b₀ c₀)
    (hc0_eq : c₀ = 0 → b₀ = -2) (hs : s = 1 ∨ s = -1) (hnot_pos : ¬ (s = -1 ∧ 0 < c₀))
    {p : ℕ → NormalParams} (hp : Tendsto p atTop (𝓝 ⟨2, 1, b₀, c₀, 0, 0, 0⟩))
    (havail : ∀ n, ¬ isUnavailableSide b₀ c₀ s (p n).c)
    (hk : ∀ n, 0 < (p n).k)
    {wr : ∀ n, WellRootData (wellLienard c₀ s hs (p n) (hk n))}
    (S : ℕ → Finset (Set (ℝ × ℝ)))
    (hS_orbit : ∀ n, ∀ Γ ∈ S n, IsPeriodicOrbit (normalField (p n)) Γ ∧ ∀ q ∈ Γ, 0 < s * q.1)
    (hS_mult : ∀ n, 3 ≤ ∑ Γ ∈ S n, limitCycleMultiplicity (normalField (p n)) Γ)
    (h_bnd : ∀ ε > 0, ∀ᶠ n in atTop, ∀ Γ ∈ S n,
      ∀ so : SingleOval (wellLienard c₀ s hs (p n) (hk n)) (wr n) Γ, so.m < ε)
    {μ : ℕ → ℝ} (hμ_ne : ∀ n, μ n ≠ 0)
    {w : ℕ → ℝ × ℝ × ℝ} {w₀ : ℝ × ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w₀))
    (hw_ne : w₀.1 ≠ 0 ∨ w₀.2.1 ≠ 0 ∨ w₀.2.2 ≠ 0)
    (hA : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).A = μ n * (w n).1)
    (hB : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).B = μ n * (w n).2.1)
    (hC : ∀ n, (wellLienard c₀ s hs (p n) (hk n)).C = μ n * (w n).2.2) : False := by
  let z₀ := wellZ0 b₀ c₀ s
  let c_lim := if s = -1 ∧ c₀ = 0 then (-1 : ℝ) else c₀
  have hnav_clim : ¬ isUnavailableSide b₀ c₀ s c_lim := by
    rintro ⟨rfl, hc | ⟨hc0, hc_nn⟩⟩
    · exact hnot_pos ⟨rfl, hc⟩
    · simp [c_lim, hc0] at hc_nn; linarith
  have hz₀_lt_P : z₀ < Real.sqrt (wellPlim b₀ c₀ s c_lim) :=
    (wellZ0_lt_sqrt_wellPlim hval hs hnot_pos).trans
      (half_lt_self (Real.sqrt_pos.2 (well_limit_props hval hs hnav_clim).1))
  obtain ⟨op⟩ := exists_outerPassage hval hs hnav_clim (wellZ0_pos hval hs hnot_pos) hz₀_lt_P
  let P1 : ℕ → Prop := fun n => ∃ Γ ∈ S n, 3 ≤ limitCycleMultiplicity (normalField (p n)) Γ
  let P23 : ℕ → Prop := fun n =>
    (∃ Γ₁ ∈ S n, ∃ Γ₂ ∈ S n, Γ₁ ≠ Γ₂ ∧ 2 ≤ limitCycleMultiplicity (normalField (p n)) Γ₁) ∨
    (∃ Γ₁ ∈ S n, ∃ Γ₂ ∈ S n, ∃ Γ₃ ∈ S n, Γ₁ ≠ Γ₂ ∧ Γ₁ ≠ Γ₃ ∧ Γ₂ ≠ Γ₃)
  have h_cases : ∀ n, P1 n ∨ P23 n := fun n => by
    have hsum_nat := trunc_sum_ge_of_enat_sum (S n)
      (fun Γ => limitCycleMultiplicity (normalField (p n)) Γ) (le_refl 3) (hS_mult n)
    have hcases_nat := finset_mult_ge_three_cases (S n)
      (fun Γ => (min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) Γ)).toNat)
      (fun Γ hΓ => by
        have h1 := one_le_limitCycleMultiplicity (hS_orbit n Γ hΓ).1
        by_contra h0
        have h0' : (min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) Γ)).toNat = 0 := by omega
        have hne_top : min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) Γ) ≠ ⊤ :=
          ((min_le_left _ _).trans_lt (ENat.natCast_lt_top 3)).ne
        have : min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) Γ) = 0 := by
          rw [← ENat.natCast_toNat hne_top, h0']; simp
        exact absurd ((le_min (by norm_num) h1).trans_eq this) (by norm_num))
      hsum_nat
    rcases hcases_nat with ⟨Γ, hΓ, h3⟩ | ⟨Γ₁, hΓ₁, Γ₂, hΓ₂, hne, h2⟩ | h3c
    · left; refine ⟨Γ, hΓ, ?_⟩
      by_contra hlt
      have hmin : min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) Γ) =
          limitCycleMultiplicity (normalField (p n)) Γ := min_eq_right (not_le.1 hlt).le
      rw [hmin] at h3
      have hne_top : limitCycleMultiplicity (normalField (p n)) Γ ≠ ⊤ :=
        ((not_le.1 hlt).trans_le (by norm_num : (3 : ℕ∞) ≤ ⊤)).ne
      have : limitCycleMultiplicity (normalField (p n)) Γ < 3 := not_le.1 hlt
      have htoe : (limitCycleMultiplicity (normalField (p n)) Γ).toNat < 3 := by
        rw [← ENat.natCast_lt_natCast]; simpa [ENat.natCast_toNat hne_top] using this
      omega
    · right; left; refine ⟨Γ₁, hΓ₁, Γ₂, hΓ₂, hne, ?_⟩
      by_contra hlt
      have hmin : min (3 : ℕ∞) (limitCycleMultiplicity (normalField (p n)) Γ₁) =
          limitCycleMultiplicity (normalField (p n)) Γ₁ := min_eq_right ((not_le.1 hlt).le.trans (by norm_num))
      rw [hmin] at h2
      have hne_top : limitCycleMultiplicity (normalField (p n)) Γ₁ ≠ ⊤ :=
        ((not_le.1 hlt).trans_le (by norm_num : (2 : ℕ∞) ≤ ⊤)).ne
      have htoe : (limitCycleMultiplicity (normalField (p n)) Γ₁).toNat < 2 := by
        rw [← ENat.natCast_lt_natCast]; simpa [ENat.natCast_toNat hne_top] using (not_le.1 hlt)
      omega
    · right; right; exact h3c
  by_cases hP1_freq : ∃ᶠ n in atTop, P1 n
  · obtain ⟨φ, hφ_mono, hφ_P1⟩ := freq_subseq hP1_freq
    exact no_three_boundary_P1 hval hc0_eq hs hnot_pos (rfl : c_lim = _) op
      (hp.comp hφ_mono.tendsto_atTop) (fun k => havail (φ k)) (fun k => hk (φ k))
      (S ∘ φ) (fun k => hS_orbit (φ k))
      (fun ε hε => hφ_mono.tendsto_atTop.eventually (h_bnd ε hε))
      (fun k => hμ_ne (φ k)) (hw.comp hφ_mono.tendsto_atTop) hw_ne
      (fun k => hA (φ k)) (fun k => hB (φ k)) (fun k => hC (φ k)) hφ_P1
  · have hP23_freq : ∃ᶠ n in atTop, P23 n := by
      rw [Filter.not_frequently] at hP1_freq
      exact hP1_freq.frequently.mono fun n hn => (h_cases n).resolve_left hn
    obtain ⟨φ, hφ_mono, hφ_P23⟩ := freq_subseq hP23_freq
    exact no_three_boundary_P23 hval hc0_eq hs hnot_pos (rfl : c_lim = _) op
      (hp.comp hφ_mono.tendsto_atTop) (fun k => havail (φ k)) (fun k => hk (φ k))
      (S ∘ φ) (fun k => hS_orbit (φ k))
      (fun ε hε => hφ_mono.tendsto_atTop.eventually (h_bnd ε hε))
      (fun k => hμ_ne (φ k)) (hw.comp hφ_mono.tendsto_atTop) hw_ne
      (fun k => hA (φ k)) (fun k => hB (φ k)) (fun k => hC (φ k)) hφ_P23

end PropSlopeGlobal

end TwoSaddlePairs


