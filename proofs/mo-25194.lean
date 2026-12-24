import OMAStatements.S_mo_25194
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_25194.main := by
  intro G X _ _ _ c hc
  refine ⟨fun x => (∑ g : G, c g x) / (Fintype.card G : ℚ), fun h x => ?_⟩
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have key : ∑ g : G, c g x = (∑ g : G, c g (h • x)) + (Fintype.card G : ℚ) * c h x := by
    have h1 : ∑ g : G, c (g * h) x = ∑ g : G, c g x :=
      Equiv.sum_comp (Equiv.mulRight h) (fun g => c g x)
    rw [← h1]
    simp only [hc]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only []
  rw [key]
  field_simp
  ring
