import OMAStatements.S_mo_402958_c2
import Mathlib.Init

open OMA.S_mo_402958_c2

private theorem sqNonneg (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by simpa using Rat.neg_le_neg h
    simpa only [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using Rat.mul_nonneg h' h'

private theorem expandTerm (a x : Rat) (h : 0 < a + x) :
    1 / (a + x) * ((a + 1) * (a + 1)) =
      (a + 1) + (1 - x) + (1 - x) * (1 - x) * (1 / (a + x)) := by
  have : 1 / (a + x) * (a + x) = 1 := Rat.div_mul_cancel (Rat.ne_of_gt h)
  grind

private theorem traceExpansion (a : Rat) (xs : List Rat) (h : ∀ x ∈ xs, 0 < a + x) :
    inverseTrace a xs * ((a + 1) * (a + 1)) =
      size xs * (a + 1) + (size xs - total (fun x => x) xs) + excess a xs ∧
    0 ≤ excess a xs := by
  unfold inverseTrace size excess
  induction xs with
  | nil => simp [total, Rat.sub_eq_add_neg, Rat.add_zero]
  | cons x xs ih =>
    have hx := h x (by simp)
    obtain ⟨e, hp⟩ := ih (fun y hy => h y (by simp [hy]))
    simp only [total]
    constructor
    · have hu := expandTerm a x hx
      grind
    · apply Rat.add_nonneg _ hp
      apply Rat.mul_nonneg (sqNonneg _)
      rw [Rat.div_def, Rat.one_mul]
      exact Rat.le_of_lt (Rat.inv_pos.mpr hx)

theorem OMA.solution : type_of% @OMA.S_mo_402958_c2.main := by
  intro xs a _ h hs
  obtain ⟨e, hp⟩ := traceExpansion a xs h
  rw [hs, Rat.sub_eq_add_neg, Rat.add_neg_cancel, Rat.add_zero] at e
  refine ⟨e, ?_⟩
  rw [e]
  simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := size xs * (a + 1))).mpr hp
