import OMAStatements.S_mo_434831
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434831.main := by
  intro v hv
  refine ⟨?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) Finset.univ_nonempty
    by_cases h0 : 0 ≤ v i
    · refine ⟨i, 1, Or.inl rfl, by linarith, by linarith [le_abs_self (v i), hv i], fun j => ?_⟩
      have := hi j (Finset.mem_univ _)
      rw [abs_of_nonneg h0] at this
      linarith
    · push_neg at h0
      refine ⟨i, -1, Or.inr rfl, by linarith, by linarith [neg_abs_le (v i), hv i], fun j => ?_⟩
      have := hi j (Finset.mem_univ _)
      rw [abs_of_neg h0] at this
      linarith
  · intro i j hi hj
    by_contra hne
    have a := hi j (Ne.symm hne)
    have b := hj i hne
    linarith
