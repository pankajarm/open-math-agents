import OMAStatements.S_mo_289317
import Mathlib

open Set Filter MeasureTheory ProbabilityTheory Topology in
theorem OMA.solution : type_of% @OMA.S_mo_289317.main := by
  intro U Ω _ _ _ _ _ _ μ _ e lam _ S hS W hW
  have part2 : {i | 0 < lam i}.Infinite → ∀ t > 0, ∀ᵐ ω ∂μ, W t ω ∉ range S := by
    intro hinf t ht
    have : Infinite {i : ℕ // 0 < lam i} := hinf.to_subtype
    let X : {i : ℕ // 0 < lam i} → Ω → ℝ :=
      fun i => OMA.S_mo_289317.normalizedCoordinate e lam W i.1 t
    have hlaw : ∀ i : {i : ℕ // 0 < lam i}, HasLaw (X i) (gaussianReal 0 t) μ := fun i =>
      (hW.coordinate_brownian i.1 i.2).toIsPreBrownianReal.hasLaw_eval t
    have hind : iIndepFun X μ := hW.independent_eval t
    have hmeas : MeasurableSet {x : ℝ | |x| < 1} :=
      measurableSet_lt (by fun_prop) measurable_const
    have hr1 : gaussianReal 0 t {x : ℝ | |x| < 1} < 1 := by
      have hq : gaussianReal 0 t {x : ℝ | |x| < 1}ᶜ ≠ 0 := by
        intro h0
        have := gaussianReal_absolutelyContinuous' 0 (ne_of_gt ht) h0
        have h2 : Set.Ici (1:ℝ) ⊆ {x : ℝ | |x| < 1}ᶜ := by
          intro x hx
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
          simp only [Set.mem_Ici] at hx
          exact le_trans hx (le_abs_self x)
        have h3 := measure_mono_null h2 this
        simp at h3
      have hsum := measure_add_measure_compl (μ := gaussianReal 0 t) hmeas
      rw [measure_univ] at hsum
      rw [ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) hsum]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hq
    have hG : ∀ s : Finset {i : ℕ // 0 < lam i},
        μ {ω | ∀ i, i ∉ s → |X i ω| < 1} = 0 := by
      intro s
      have hbound : ∀ m : ℕ, μ {ω | ∀ i, i ∉ s → |X i ω| < 1} ≤
          (gaussianReal 0 t {x : ℝ | |x| < 1}) ^ m := by
        intro m
        have hinf' : ((s : Set {i : ℕ // 0 < lam i})ᶜ).Infinite := s.finite_toSet.infinite_compl
        obtain ⟨F, hF, hcard⟩ := hinf'.exists_subset_card_eq m
        calc μ {ω | ∀ i, i ∉ s → |X i ω| < 1}
            ≤ μ (⋂ i ∈ F, X i ⁻¹' {x : ℝ | |x| < 1}) := by
              apply measure_mono
              intro ω hω
              simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
              intro i hi
              exact hω i (by simpa using hF hi)
          _ = ∏ i ∈ F, μ (X i ⁻¹' {x : ℝ | |x| < 1}) :=
              hind.measure_inter_preimage_eq_mul F (fun _ _ => hmeas)
          _ = (gaussianReal 0 t {x : ℝ | |x| < 1}) ^ m := by
              have hm : ∀ i, μ (X i ⁻¹' {x : ℝ | |x| < 1}) = gaussianReal 0 t {x : ℝ | |x| < 1} :=
                fun i => (hlaw i).measure_eq (p := fun x => |x| < 1) hmeas
              rw [Finset.prod_congr rfl (fun i _ => hm i), Finset.prod_const, hcard]
      exact le_antisymm
        (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr1) hbound) zero_le
    have hnull : μ (⋃ s : Finset {i : ℕ // 0 < lam i}, {ω | ∀ i, i ∉ s → |X i ω| < 1}) = 0 :=
      measure_iUnion_null hG
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_not] at hω
    obtain ⟨x, hx⟩ := hω
    have hXi : ∀ i : {i : ℕ // 0 < lam i}, X i ω = e.repr x i.1 := by
      intro i
      have hpos : 0 < Real.sqrt (lam i.1) := Real.sqrt_pos.mpr (by exact_mod_cast i.2)
      simp only [X, OMA.S_mo_289317.normalizedCoordinate, ← hx, hS]
      field_simp
    have hsum := e.orthonormal.inner_products_summable (x := x)
    have hev := hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds (zero_lt_one' ℝ))
    rw [Filter.eventually_cofinite] at hev
    let s : Finset {i : ℕ // 0 < lam i} :=
      (hev.preimage Subtype.val_injective.injOn).toFinset
    refine Set.mem_iUnion.mpr ⟨s, ?_⟩
    intro i hi
    simp only [s, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq, not_not] at hi
    rw [hXi, e.repr_apply_apply]
    rw [Real.norm_eq_abs, sq_abs] at hi
    exact (sq_lt_one_iff_abs_lt_one _).mp hi
  have fin_dir : {i | 0 < lam i}.Finite → ∀ᵐ ω ∂μ, ∀ t, W t ω ∈ range S := by
    intro hfin
    filter_upwards [hW.zero_coordinates] with ω hω t
    classical
    refine ⟨∑ i ∈ hfin.toFinset, (e.repr (W t ω) i / Real.sqrt (lam i)) • e i, ?_⟩
    apply e.repr.injective
    ext j
    rw [hS, e.repr_apply_apply, inner_sum]
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal j, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hj : 0 < lam j
    · have hpos : 0 < Real.sqrt (lam j) := Real.sqrt_pos.mpr (by exact_mod_cast hj)
      rw [if_pos (by simpa using hj)]
      field_simp
    · rw [if_neg (by simpa using hj), mul_zero]
      have : lam j = 0 := by simpa using hj
      exact (hω t j this).symm
  refine ⟨⟨fun h => ?_, fin_dir⟩, part2⟩
  by_contra hinf
  have h2 := part2 hinf 1 one_pos
  have hf : ∀ᵐ ω ∂μ, False := by
    filter_upwards [h, h2] with ω h1 h3
    exact h3 (h1 1)
  rw [ae_iff] at hf
  simp at hf

