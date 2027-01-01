import OMAStatements.S_oeis_a348352_c2
import Mathlib.Init

open OMA.S_oeis_a348352_c2

private theorem rotation (xs : List Bool) :
    lex (true :: xs) (xs ++ [true]) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | false => rfl
    | true => exact ih

private theorem noLeadingOne (xs : List Bool) (h : xs ≠ []) :
    lyndon (true :: xs) = false := by
  have hl : 1 < (true :: xs).length := by
    cases xs <;> simp_all
  apply Bool.eq_false_iff.mpr
  intro ht
  simp only [lyndon,Bool.and_eq_true] at ht
  have hall := ht.2
  have hb := List.all_eq_true.mp hall 1 (List.mem_range.mpr hl)
  simp [rotation] at hb

theorem OMA.solution : type_of% @OMA.S_oeis_a348352_c2.main := by
  refine ⟨by decide +kernel,?_⟩
  intro n hn h
  have hb : binary (n/2) ≠ [] := by
    rw [binary, dif_neg (by omega : n/2 ≠ 0)]
    simp
  by_cases he : n%2 = 1
  · unfold necklace at h
    rw [binary, dif_neg (by omega : n ≠ 0), decide_eq_true he,
      noLeadingOne _ hb] at h
    contradiction
  · omega
