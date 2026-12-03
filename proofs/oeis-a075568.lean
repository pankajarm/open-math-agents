import OMAStatements.S_oeis_a075568
import Mathlib

theorem OMA.W218.step (L : List ℕ) (p : ℕ) (h : (List.range 128).find? (fun p =>
      decide (Nat.Prime p) && !L.contains p && !decide (Nat.Prime (L.sum + p))) = some p) :
    OMA.S_oeis_a075568.next L = p := by
  unfold OMA.S_oeis_a075568.next
  rw [h]

theorem OMA.W218.t0 : OMA.S_oeis_a075568.terms 0 = [1] := rfl

theorem OMA.W218.t1 : OMA.S_oeis_a075568.terms 1 = [3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t0, OMA.W218.step [1] 3 (by decide +kernel)]

theorem OMA.W218.t2 : OMA.S_oeis_a075568.terms 2 = [2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t1, OMA.W218.step [3, 1] 2 (by decide +kernel)]

theorem OMA.W218.t3 : OMA.S_oeis_a075568.terms 3 = [19, 2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t2, OMA.W218.step [2, 3, 1] 19 (by decide +kernel)]

theorem OMA.W218.t4 : OMA.S_oeis_a075568.terms 4 = [5, 19, 2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t3, OMA.W218.step [19, 2, 3, 1] 5 (by decide +kernel)]

theorem OMA.W218.t5 : OMA.S_oeis_a075568.terms 5 = [47, 5, 19, 2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t4, OMA.W218.step [5, 19, 2, 3, 1] 47 (by decide +kernel)]

theorem OMA.W218.t6 : OMA.S_oeis_a075568.terms 6 = [7, 47, 5, 19, 2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t5, OMA.W218.step [47, 5, 19, 2, 3, 1] 7 (by decide +kernel)]

theorem OMA.W218.t7 : OMA.S_oeis_a075568.terms 7 = [11, 7, 47, 5, 19, 2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t6, OMA.W218.step [7, 47, 5, 19, 2, 3, 1] 11 (by decide +kernel)]

theorem OMA.W218.t8 : OMA.S_oeis_a075568.terms 8 = [13, 11, 7, 47, 5, 19, 2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t7, OMA.W218.step [11, 7, 47, 5, 19, 2, 3, 1] 13 (by decide +kernel)]

theorem OMA.W218.t9 : OMA.S_oeis_a075568.terms 9 = [17, 13, 11, 7, 47, 5, 19, 2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t8, OMA.W218.step [13, 11, 7, 47, 5, 19, 2, 3, 1] 17 (by decide +kernel)]

theorem OMA.W218.t10 : OMA.S_oeis_a075568.terms 10 = [23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t9, OMA.W218.step [17, 13, 11, 7, 47, 5, 19, 2, 3, 1] 23 (by decide +kernel)]

theorem OMA.W218.t11 : OMA.S_oeis_a075568.terms 11 = [29, 23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t10, OMA.W218.step [23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] 29 (by decide +kernel)]

theorem OMA.W218.t12 : OMA.S_oeis_a075568.terms 12 = [31, 29, 23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t11, OMA.W218.step [29, 23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] 31 (by decide +kernel)]

theorem OMA.W218.t13 : OMA.S_oeis_a075568.terms 13 = [37, 31, 29, 23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t12, OMA.W218.step [31, 29, 23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] 37 (by decide +kernel)]

theorem OMA.W218.t14 : OMA.S_oeis_a075568.terms 14 = [41, 37, 31, 29, 23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t13, OMA.W218.step [37, 31, 29, 23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] 41 (by decide +kernel)]

theorem OMA.W218.t15 : OMA.S_oeis_a075568.terms 15 = [43, 41, 37, 31, 29, 23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t14, OMA.W218.step [41, 37, 31, 29, 23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] 43 (by decide +kernel)]

theorem OMA.W218.t16 : OMA.S_oeis_a075568.terms 16 = [53, 43, 41, 37, 31, 29, 23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t15, OMA.W218.step [43, 41, 37, 31, 29, 23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] 53 (by decide +kernel)]

theorem OMA.W218.t17 : OMA.S_oeis_a075568.terms 17 = [59, 53, 43, 41, 37, 31, 29, 23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t16, OMA.W218.step [53, 43, 41, 37, 31, 29, 23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] 59 (by decide +kernel)]

theorem OMA.W218.t18 : OMA.S_oeis_a075568.terms 18 = [61, 59, 53, 43, 41, 37, 31, 29, 23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t17, OMA.W218.step [59, 53, 43, 41, 37, 31, 29, 23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] 61 (by decide +kernel)]

theorem OMA.W218.t19 : OMA.S_oeis_a075568.terms 19 = [71, 61, 59, 53, 43, 41, 37, 31, 29, 23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] := by
  rw [OMA.S_oeis_a075568.terms, OMA.W218.t18, OMA.W218.step [61, 59, 53, 43, 41, 37, 31, 29, 23, 17, 13, 11, 7, 47, 5, 19, 2, 3, 1] 71 (by decide +kernel)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a075568.main) := by
  intro h
  have v16 : OMA.S_oeis_a075568.value 16 = 53 := by
    rw [OMA.S_oeis_a075568.value, OMA.W218.t16]; rfl
  have v18 : OMA.S_oeis_a075568.value 18 = 61 := by
    rw [OMA.S_oeis_a075568.value, OMA.W218.t18]; rfl
  have v19 : OMA.S_oeis_a075568.value 19 = 71 := by
    rw [OMA.S_oeis_a075568.value, OMA.W218.t19]; rfl
  have h2 := (h 16 v16 18 (by norm_num)).2
  rw [v18, v19] at h2
  have : (71 : ℕ) ≤ 67 := h2 ⟨by norm_num, by norm_num⟩
  omega
