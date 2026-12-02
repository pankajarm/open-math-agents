import OMAStatements.S_mo_220169
import Mathlib

open scoped commutatorElement in
theorem OMA.solution : type_of% @OMA.S_mo_220169.main := by
  refine ⟨fun i => ?_, ?_⟩
  · apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simp [OMA.S_mo_220169.kill]
    · intro x hx
      rw [MonoidHom.mem_ker] at hx
      have : (OMA.S_mo_220169.N i).Normal := Subgroup.normalClosure_normal
      have key : (QuotientGroup.mk' (OMA.S_mo_220169.N i)) =
          (QuotientGroup.mk' (OMA.S_mo_220169.N i)).comp (OMA.S_mo_220169.kill i) := by
        ext j
        by_cases h : j = i
        · subst h
          simp only [MonoidHom.comp_apply, OMA.S_mo_220169.kill, FreeGroup.lift_apply_of, if_true, map_one]
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact Subgroup.subset_normalClosure (Set.mem_singleton _)
        · simp [OMA.S_mo_220169.kill, h]
      have := congrArg (fun φ => φ x) key
      simp only [MonoidHom.comp_apply, hx, map_one] at this
      rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
  · intro u hu v hv w hw
    have hn : ∀ i, (OMA.S_mo_220169.N i).Normal := fun i => Subgroup.normalClosure_normal
    have c1 : ∀ i, ∀ a b : FreeGroup (Fin 3), a ∈ OMA.S_mo_220169.N i → ⁅a, b⁆ ∈ OMA.S_mo_220169.N i := by
      intro i a b ha
      rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc b]
      exact (OMA.S_mo_220169.N i).mul_mem ha ((hn i).conj_mem _ ((OMA.S_mo_220169.N i).inv_mem ha) b)
    have c2 : ∀ i, ∀ a b : FreeGroup (Fin 3), b ∈ OMA.S_mo_220169.N i → ⁅a, b⁆ ∈ OMA.S_mo_220169.N i := by
      intro i a b hb
      rw [commutatorElement_def]
      exact (OMA.S_mo_220169.N i).mul_mem ((hn i).conj_mem _ hb a)
        ((OMA.S_mo_220169.N i).inv_mem hb)
    refine ⟨⟨c1 0 _ _ hu, c2 1 _ _ (c1 1 _ _ hv)⟩, c2 2 _ _ (c2 2 _ _ hw)⟩
