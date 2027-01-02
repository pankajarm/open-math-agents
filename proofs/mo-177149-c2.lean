import OMAStatements.S_mo_177149_c2
open Module Metric

theorem OMA.solution : type_of% @OMA.S_mo_177149_c2.main := by
  intro E _ _ _ n hn
  let e := finBasisOfFinrankEq ℝ E hn
  let D := Set.univ.pi (fun _ : Fin n => closedBall (0 : E) 1)
  have hD : IsCompact D := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  let u := fun i => ‖e i‖⁻¹ • e i
  have hu (i : Fin n) : ‖e i‖ ≠ 0 := norm_ne_zero_iff.mpr (e.ne_zero i)
  have huD : u ∈ D := by
    intro i _
    simp [u, mem_closedBall, norm_smul, inv_mul_cancel₀ (hu i)]
  have hu0 : e.det u ≠ 0 := by
    dsimp [u]
    rw [e.det.map_smul_univ, e.det_self, smul_eq_mul, mul_one]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hu i)
  have hc : Continuous (fun v => ‖e.det v‖) := e.continuous_toMatrix.matrix_det.norm
  obtain ⟨v,hv,hmax⟩ := hD.exists_isMaxOn ⟨u,huD⟩ hc.continuousOn
  have hd : 0 < ‖e.det v‖ := lt_of_lt_of_le (norm_pos_iff.mpr hu0) (hmax huD)
  obtain ⟨hli,hsp⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp hd.ne'))
  let b := Basis.mk hli hsp.ge
  have hv1 (i) : ‖v i‖ ≤ 1 := by simpa [mem_closedBall] using hv i (Set.mem_univ i)
  have hb (i) (x : E) : ‖b.coord i x‖ ≤ ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have hp := norm_pos_iff.mpr hx
    have hm : Function.update v i (‖x‖⁻¹ • x) ∈ D := by
      intro j hj
      by_cases h : j = i
      · subst j
        simp [mem_closedBall, norm_smul, inv_mul_cancel₀ hp.ne']
      · rw [Function.update_of_ne h]
        exact hv j hj
    have H : ‖e.det (Function.update v i (‖x‖⁻¹ • x))‖ ≤ ‖e.det v‖ := hmax hm
    have eq : e.det v * b.coord i x = e.det (Function.update v i x) :=
      DFunLike.congr_fun (e.det_smul_mk_coord_eq_det_update hli hsp.ge i) x
    rw [e.det.map_update_smul, smul_eq_mul, ← eq, norm_mul, norm_inv,
      Real.norm_of_nonneg (norm_nonneg x), norm_mul, inv_mul_le_iff₀ hp, mul_comm ‖x‖,
      mul_le_mul_iff_right₀ hd] at H
    exact H
  refine ⟨b, ?_⟩
  intro T S hST c
  simp only [b, Basis.coe_mk]
  let x := ∑ i ∈ T, c i • v i
  have he (i) (hi : i ∈ T) : b.coord i x = c i := by
    simp only [x, map_sum, map_smul, b, Basis.mk_coord_apply]
    simp [hi]
  have bound (A : Finset (Fin n)) (hA : A ⊆ T) :
      ‖∑ i ∈ A, c i • v i‖ ≤ A.card * ‖x‖ := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ A, ‖x‖ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul]
        have hci := hb i x
        rw [he i (hA hi)] at hci
        exact (mul_le_mul hci (hv1 i) (norm_nonneg _) (norm_nonneg _)).trans (mul_one _).le
      _ = _ := by simp
  by_cases hs : S.card ≤ (T.card + 1) / 2
  · exact (bound S hST).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (norm_nonneg _))
  have hcard : 1 + (T \ S).card ≤ (T.card + 1) / 2 := by
    rw [Finset.card_sdiff_of_subset hST]
    have := Finset.card_le_card hST
    omega
  have hsub : ∑ i ∈ S, c i • v i = x - ∑ i ∈ T \ S, c i • v i :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (Finset.sum_sdiff hST))
  rw [hsub]
  apply (norm_sub_le _ _).trans
  apply (add_le_add le_rfl (bound _ Finset.sdiff_subset)).trans
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (norm_nonneg _)
