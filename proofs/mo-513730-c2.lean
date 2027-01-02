import OMAStatements.S_mo_513730_c2
open OMA.S_mo_513730_c2
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_513730_c2.main := by
  intro F L Ω _ _ _ _ _ _ _ Φ
  have unique (S T : Finset (L →ₐ[F] Ω))
      (h : ∀ x : L, ∑ a ∈ S, a x = ∑ a ∈ T, a x) : S = T := by
    have he : ∑ a ∈ S, a.toLinearMap = ∑ a ∈ T, a.toLinearMap := by
      ext x
      simpa only [LinearMap.sum_apply, AlgHom.toLinearMap_apply] using h x
    let c := fun a => (if a ∈ S then (1:Ω) else 0) - (if a ∈ T then 1 else 0)
    have hz : ∑ a ∈ S ∪ T, c a • a.toLinearMap = 0 := by
      calc
        _ = ∑ a ∈ S ∪ T, ((if a ∈ S then a.toLinearMap else 0) -
            (if a ∈ T then a.toLinearMap else 0)) := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases hs : a ∈ S <;> by_cases ht : a ∈ T <;> simp [c,hs,ht]
          ext x
          simp [LinearMap.smul_apply, smul_eq_mul]
        _ = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
            Finset.inter_eq_right.mpr Finset.subset_union_left,
            Finset.inter_eq_right.mpr Finset.subset_union_right, he, sub_self]
    have hc := (linearIndependent_iff'.mp (linearIndependent_algHom_toLinearMap F L Ω))
      (S ∪ T) c hz
    ext a
    constructor
    · intro ha
      by_contra hb
      simpa [c,ha,hb] using hc a (Finset.mem_union_left T ha)
    · intro hb
      by_contra ha
      simpa [c,ha,hb] using hc a (Finset.mem_union_right S hb)
  have test (σ : Ω ≃ₐ[F] Ω) : Φ.map (twist σ) = Φ ↔
      ∀ x : L, σ (∑ φ ∈ Φ, φ x) = ∑ φ ∈ Φ, φ x := by
    have move (x : L) : σ (∑ φ ∈ Φ, φ x) = ∑ φ ∈ Φ.map (twist σ), φ x := by
      rw [map_sum, Finset.sum_map]
      rfl
    constructor
    · intro hs x
      rw [move, hs]
    · intro h
      exact unique _ _ (fun x => (move x).symm.trans (h x))
  refine ⟨test, ?_⟩
  intro K M P h y hy
  have trace (x : L) : (∑ φ ∈ Φ, φ x) ∈ K := by
    have ht := congrArg Matrix.trace (h x)
    rw [Matrix.trace_units_conj, Matrix.trace_diagonal,
        Finset.sum_coe_sort Φ (fun φ => φ x)] at ht
    rw [← ht]
    change (∑ i : Φ, algebraMap K Ω (M x i i)) ∈ K
    rw [← map_sum]
    exact Subtype.property _
  have goalK : y ∈ IntermediateField.fixedField K.fixingSubgroup := by
    refine (IntermediateField.mem_fixedField_iff _ _).mpr ?_
    intro σ hσ
    apply hy σ
    apply (test σ).mpr
    exact fun x => (K.mem_fixingSubgroup_iff σ).mp hσ _ (trace x)
  rwa [IsGalois.fixedField_fixingSubgroup] at goalK
