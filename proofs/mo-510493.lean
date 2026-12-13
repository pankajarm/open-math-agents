import OMAStatements.S_mo_510493
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_510493.main := by
  intro G k A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g hu hf hg finj gsurj hex
  refine ⟨?_, ?_, ?_⟩
  · intro a ha h
    rw [← hf, ha]
  · intro b hb
    constructor
    · intro h0
      obtain ⟨a, rfl⟩ := (hex b).1 h0
      refine ⟨a, fun h => finj ?_, rfl⟩
      rw [hf, hb]
    · rintro ⟨a, -, rfl⟩
      exact (hex _).2 ⟨a, rfl⟩
  · intro c hc
    obtain ⟨b0, hb0⟩ := gsurj c
    obtain ⟨u, hu'⟩ := hu
    refine ⟨((u⁻¹ : kˣ) : k) • ∑ h : G, h • b0, ?_, ?_⟩
    · intro h'
      rw [smul_comm, Finset.smul_sum]
      congr 1
      simp_rw [← mul_smul]
      exact Fintype.sum_equiv (Equiv.mulLeft h') _ _ (fun x => rfl)
    · rw [map_smul, map_sum]
      simp_rw [hg, hb0, hc]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, ← hu', smul_smul,
        Units.inv_mul, one_smul]
