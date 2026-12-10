import OMAStatements.S_oeis_a076099
import Mathlib

namespace OMA.W233

open OMA.S_oeis_a076099

theorem fu1 : firstUnused [1] = 2 := by
  unfold firstUnused
  apply le_antisymm
  · apply Nat.sInf_le
    simp
  · apply le_csInf
    · exact ⟨2, by simp⟩
    · rintro m ⟨hm, hm1⟩
      simp at hm1
      omega

theorem pre1 : preceding 1 = [lastTerm 1 [] []] := by
  simp [preceding, initialTerms]

end OMA.W233

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076099.main) := by
  intro h
  have h2 := h 2 (by norm_num)
  simp only [show (2:ℕ) - 1 = 1 from rfl, OMA.W233.pre1] at h2
  have hi : OMA.S_oeis_a076099.initialTerms [OMA.S_oeis_a076099.lastTerm 1 [] []] 1 = [2] := by
    have hl : OMA.S_oeis_a076099.lastTerm 1 [] [] = 1 := by
      unfold OMA.S_oeis_a076099.lastTerm
      apply le_antisymm
      · apply Nat.sInf_le
        exact ⟨by norm_num, by simp, 1, by simp⟩
      · apply le_csInf
        · exact ⟨1, by norm_num, by simp, 1, by simp⟩
        · rintro m ⟨hm, -⟩
          omega
    rw [hl]
    simp [OMA.S_oeis_a076099.initialTerms, OMA.W233.fu1]
  rw [hi] at h2
  simp [Nat.Prime.factorization Nat.prime_two] at h2
  generalize OMA.S_oeis_a076099.lastTerm 2 [OMA.S_oeis_a076099.lastTerm 1 [] []] [2] = k at h2
  have h3 : ((k * 2 : ℕ) : ℚ) = ((1 : ℕ) : ℚ) := by
    push_cast
    rw [h2]
    norm_num
  have h4 : k * 2 = 1 := by exact_mod_cast h3
  omega
