import OMAStatements.S_mo_156921
import Mathlib

open OMA.S_mo_156921 Finset

theorem OMA.solution : type_of% @OMA.S_mo_156921.main := by
  intro β _ p f _ htot hdep hind b z
  by_cases hf : f 0 = f 1
  · have hconst : ∀ x : Fin 2, f x = f 0 := by
      intro x
      fin_cases x
      · rfl
      · exact hf.symm
    by_cases hz : f 0 = z
    · have hfilt : univ.filter (fun b' : Fin 2 => f b' = z) = univ := by
        ext x
        simp [hconst x, hz]
      have hsumY : ∑ b' : Fin 2, pY p b' = 1 := by
        simp only [pY]
        rw [Finset.sum_comm]
        exact htot
      rw [hfilt, hsumY, mul_one, if_pos (by rw [hconst b, hz])]
    · have hfilt : univ.filter (fun b' : Fin 2 => f b' = z) = ∅ := by
        ext x
        simp [hconst x, hz]
      rw [hfilt, Finset.sum_empty, mul_zero, if_neg (by rw [hconst b]; exact hz)]
  · exfalso
    rcases hdep with ⟨a, b0, hne⟩
    have hfilt : univ.filter (fun x : Fin 2 => f x = f b0) = {b0} := by
      ext x
      fin_cases x <;> fin_cases b0 <;> simp [hf, Ne.symm hf]
    have h := hind a (f b0)
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton] at h
    exact hne h
