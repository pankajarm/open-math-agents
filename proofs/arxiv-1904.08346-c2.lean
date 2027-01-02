import OMAStatements.S_arxiv_1904_08346_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range

open OMA.S_arxiv_1904_08346_c2

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08346_c2.main := by
  intro A B K _ _ c d X Y F hx hy scalar basis span
  have reduce {R : Type} [CommRing R] (Z : Nat → R) (rel : dot Z)
      (s : Finset Nat) (i) (hi : i ∈ s) :
      Z i * (∏ a ∈ s, Z a) =
        -((∑ j ∈ Finset.range i, Z j * ∏ a ∈ s, Z a) +
          (∑ j ∈ Finset.range i, Z j * ∏ a ∈ s, Z a)) := by
    have h := Finset.mul_prod_erase s Z hi
    calc
      _ = Z i * Z i * (∏ a ∈ s.erase i, Z a) := by rw [mul_assoc, h]
      _ = _ := by
        rw [rel i, mul_assoc, h, neg_mul, add_mul, Finset.sum_mul]
  have gen (s : Finset Nat) (i : Nat) :
      F (X i * ∏ a ∈ s, X a) = Y i * ∏ a ∈ s, Y a := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i ∈ s
      · rw [reduce X hx s i hi, reduce Y hy s i hi, map_neg, map_add, map_sum]
        have eq := Finset.sum_congr (rfl : Finset.range i = Finset.range i)
          (fun j hj => ih j (Finset.mem_range.mp hj))
        rw [eq]
      · simpa only [Finset.prod_insert hi] using basis (insert i s)
  have left (i : Nat) (x : A) : F (X i * x) = Y i * F x := by
    obtain ⟨t, e, rfl⟩ := span x
    rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_left_comm (X i), scalar, scalar, gen, basis, mul_left_comm (Y i)]
  have word (s : Finset Nat) (y : A) :
      F ((∏ a ∈ s, X a) * y) = (∏ a ∈ s, Y a) * F y := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_assoc, left, ih, mul_assoc]
  refine ⟨by simpa using basis ∅, ?_⟩
  intro x y
  obtain ⟨t, e, rfl⟩ := span x
  rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_assoc, scalar, scalar, word, basis, mul_assoc]
