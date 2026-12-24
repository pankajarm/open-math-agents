import OMAStatements.S_mo_157757
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_157757.main := by
  intro K R E _ _ _ _ _ _ e I d Q hI hQ hd hL hk J
  have hdQ : ∀ q ∈ Q, d q = 0 := by
    intro q hq
    rw [hQ] at hq
    induction hq using Submodule.span_induction with
    | mem x h =>
      obtain ⟨u, v, hu, hv, rfl⟩ := h
      rw [hL, hu, hv]; simp
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
  refine ⟨?_, ?_, inferInstance, Submodule.finrank_quotient_add_finrank J⟩
  · intro x hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro h
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 h
      have hy' : y ∈ I := hy
      refine ⟨y, hy', hk _ ?_ ?_⟩
      · rw [map_sub, hx, hI y hy', sub_zero]
      · rw [map_sub, hyx, sub_self]
    · rintro ⟨y, hy, h⟩
      have := hdQ _ h
      rw [map_sub, sub_eq_zero] at this
      exact Submodule.mem_map.2 ⟨y, hy, this.symm⟩
  · intro z
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective J z
    obtain ⟨x, rfl⟩ := hd w
    have h1 : d 1 = 0 := by
      have := hL 1 1
      simp at this
      exact this
    refine ⟨x - algebraMap K R (e x), ?_, ?_⟩
    · simp
    · rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero, sub_zero]
