import OMAStatements.S_mo_187652
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_187652.main := by
  intro n m _ _ f _
  constructor
  · rintro ⟨g, _, hg⟩ x hx
    by_contra h
    simp only [not_exists, not_not] at h
    apply hg x hx
    simp [map_sum, h]
  · intro h
    refine ⟨f, fun i => le_rfl, fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := h x hx
    simp only [map_sum, map_mul]
    have hpos : 0 < ∑ j, MvPolynomial.eval x (f j) * MvPolynomial.eval x (f j) := by
      apply lt_of_lt_of_le (mul_self_pos.mpr hi)
      exact Finset.single_le_sum (f := fun j => MvPolynomial.eval x (f j) * MvPolynomial.eval x (f j))
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact hpos.ne'

