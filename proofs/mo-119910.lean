import OMAStatements.S_mo_119910
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_119910.main := by
  have hF : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  set a : AddCircle (1:ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1:ℝ)) with ha
  have hna : ¬ IsOfFinAddOrder a := by
    rw [ha, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
    intro q hq
    rw [div_one] at hq
    exact irrational_sqrt_two ⟨q, hq⟩
  have hao : addOrderOf a = 0 := addOrderOf_eq_zero_iff.mpr hna
  have hinj : Function.Injective (fun n : ℤ => n • a) :=
    injective_zsmul_iff_not_isOfFinAddOrder.mpr hna
  let c : ℕ → AddCircle (1:ℝ) := fun n => ((((((n+1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) * 1 : ℝ) : AddCircle (1:ℝ))
  have hord : ∀ n : ℕ, addOrderOf (c n) = n + 1 := by
    intro n
    simp only [c]
    rw [AddCircle.addOrderOf_coe_rat, Rat.inv_natCast_den_of_pos (Nat.succ_pos n)]
  have hmem : ∀ n : ℕ, c n ∈ AddCommGroup.torsion (AddCircle (1:ℝ)) := by
    intro n
    apply addOrderOf_pos_iff.mp
    rw [hord]; exact Nat.succ_pos n
  refine ⟨AddSubgroup.zmultiples a, AddCommGroup.torsion (AddCircle (1:ℝ)), ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨a, AddSubgroup.mem_zmultiples a, hao, rfl⟩, fun x hx => hx⟩
  · rw [AddSubgroup.coe_zmultiples]
    exact AddCircle.denseRange_zsmul_iff.mpr hao
  · rw [AddCircle.dense_addSubgroup_iff_ne_zmultiples]
    intro b hb heq
    have hc : c (addOrderOf b) ∈ AddSubgroup.zmultiples b := by
      rw [← heq]; exact hmem _
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hc
    have h0 : (addOrderOf b) • c (addOrderOf b) = 0 := by
      rw [← hk, smul_comm, addOrderOf_nsmul_eq_zero, smul_zero]
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hord] at hd
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hd
    omega
  · have : Set.Countable (AddSubgroup.zmultiples a : Set (AddCircle (1:ℝ))) := by
      rw [AddSubgroup.coe_zmultiples]; exact Set.countable_range _
    exact this.to_subtype
  · have : Function.Injective (fun n : ℤ => (⟨n • a, AddSubgroup.zsmul_mem_zmultiples a n⟩ :
        AddSubgroup.zmultiples a)) := by
      intro m n h
      exact hinj (congrArg Subtype.val h)
    exact Infinite.of_injective _ this
  · have : (AddCommGroup.torsion (AddCircle (1:ℝ)) : Set (AddCircle (1:ℝ))) ⊆
        Set.range (fun q : ℚ => (((q:ℝ)) : AddCircle (1:ℝ))) := by
      intro u hu
      induction u using QuotientAddGroup.induction_on with
      | H z =>
        obtain ⟨q, hq⟩ := AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mp hu
        refine ⟨q, ?_⟩
        simp only [hq, div_one]
    exact ((Set.countable_range _).mono this).to_subtype
  · refine Infinite.of_injective (fun n : ℕ => (⟨c n, hmem n⟩ : AddCommGroup.torsion (AddCircle (1:ℝ)))) ?_
    intro m n h
    have := congrArg (fun x : AddCommGroup.torsion (AddCircle (1:ℝ)) => addOrderOf x.val) h
    simp only [hord] at this
    omega
