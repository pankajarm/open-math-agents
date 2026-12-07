import OMAStatements.S_mo_346449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_346449.main := by
  intro m n hm hn hmn A B hA hB htr
  refine le_trans ?_ htr
  set S := B * A⁻¹ * B.transpose with hSdef
  have hS : S.IsHermitian := OMA.S_mo_346449.schurHermitian hA B
  have hmin : ∀ i, OMA.S_mo_346449.leastEigenvalue hm (OMA.S_mo_346449.schurHermitian hA B)
      ≤ (OMA.S_mo_346449.schurHermitian hA B).eigenvalues i := by
    intro i
    unfold OMA.S_mo_346449.leastEigenvalue
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have htrace : S.trace = ∑ i, (OMA.S_mo_346449.schurHermitian hA B).eigenvalues i := by
    rw [(OMA.S_mo_346449.schurHermitian hA B).trace_eq_sum_eigenvalues]
    simp
  rw [htrace, le_div_iff₀ (by exact_mod_cast hm)]
  have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hmin i)
  simp at this
  linarith
