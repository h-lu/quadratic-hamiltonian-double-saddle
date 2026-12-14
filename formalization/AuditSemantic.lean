import TwoSaddlePairs
open Set Filter Topology
open TwoSaddlePairs

-- An explicit base verifies that theorem_1_1 isn't vacuously true.
theorem independent_loop_witness :
    IsTwoSaddleLoop (baseCubic 0 (-1)).hamField (baseLoop 0 (-1)) := by
  apply isTwoSaddleLoop_baseLoop
  left
  norm_num

-- Check multiplier/multiplicity coverage for every periodic orbit, not just a designated class.
theorem independent_all_periodic_maps {X : QuadField} {C : Set (ℝ × ℝ)}
    (hC : IsPeriodicOrbit X C) {p : ℝ × ℝ} (hp : p ∈ C) :
    ∃ n T P τ δ, IsFirstReturnMap X C p n T P τ δ ∧
      limitCycleMultiplicity X C = returnMultiplicity P := by
  obtain ⟨n,T,P,τ,δ,h⟩ := exists_isFirstReturnMap_of_periodicOrbit hC hp
  exact ⟨n,T,P,τ,δ,h,limitCycleMultiplicity_eq_returnMultiplicity h⟩

#check Set.ncard_le_one_iff
#check Set.ncard_le_one
#print axioms independent_loop_witness
#print axioms independent_all_periodic_maps

theorem independent_exact_two_has_witnesses {X₀ : QuadField} {K : Set (ℝ × ℝ)}
    (h : HasCyclicity X₀ K 2) {V : Set (ℝ × ℝ)} {U : Set QuadField}
    (hV : V ∈ 𝓝ˢ K) (hU : U ∈ 𝓝 X₀) :
    ∃ X ∈ U, ∃ C₁ C₂ : Set (ℝ × ℝ), C₁ ≠ C₂ ∧ IsLimitCycle X C₁ ∧
      C₁ ⊆ V ∧ IsLimitCycle X C₂ ∧ C₂ ⊆ V := by
  classical
  by_contra hn
  apply h.2 1 (by decide)
  obtain ⟨V₀,hV₀,U₀,hU₀,hbound⟩ := h.1
  refine ⟨V ∩ V₀, inter_mem hV hV₀, U ∩ U₀, inter_mem hU hU₀, fun X hX => ?_⟩
  have hf : { C | IsLimitCycle X C ∧ C ⊆ V ∩ V₀ }.Finite :=
    (hbound X hX.2).1.subset (fun C hC => ⟨hC.1, hC.2.trans inter_subset_right⟩)
  exact ⟨hf, (Set.ncard_le_one_iff hf).2 (fun {a b} ha hb =>
    Classical.byContradiction (fun hne => hn ⟨X,hX.1,a,b,hne,ha.1,
      ha.2.trans inter_subset_left,hb.1,hb.2.trans inter_subset_left⟩))⟩

theorem independent_every_finite_family_counted {X : QuadField} (s : Finset (Set (ℝ × ℝ)))
    (hs : ∀ C ∈ s, IsLimitCycle X C) :
    ∑ C ∈ s, limitCycleMultiplicity X C ≤ totalLimitCycleMultiplicity X :=
  le_iSup_of_le s (le_iSup (fun _ : ∀ C ∈ s, IsLimitCycle X C =>
    ∑ C ∈ s, limitCycleMultiplicity X C) hs)

#print axioms independent_exact_two_has_witnesses
#print axioms independent_every_finite_family_counted
