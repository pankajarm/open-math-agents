import OMAStatements.S_oeis_a270264
import Mathlib
namespace OMA.W230

open OMA.S_oeis_a270264

lemma ds_one (y : ℕ) : digitSum (1 + 10 * y) = 1 + digitSum y := by
  unfold digitSum
  rw [Nat.digits_add 10 (by norm_num) 1 y (by norm_num) (Or.inl one_ne_zero)]
  simp

lemma ds_ten (y : ℕ) (hy : y ≠ 0) : digitSum (10 * y) = digitSum y := by
  unfold digitSum
  have := Nat.digits_add 10 (by norm_num) 0 y (by norm_num) (Or.inr hy)
  rw [zero_add] at this
  rw [this]
  simp

lemma ds_pow (m : ℕ) (hm : m ≠ 0) (N : ℕ) : digitSum (10 ^ N * m) = digitSum m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, mul_comm (10 ^ N) 10, mul_assoc, ds_ten _ (by positivity), ih]

lemma ds_exists (d : ℕ) (hd : 0 < d) : ∃ m, 0 < m ∧ digitSum m = d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      exact ⟨1, by norm_num, by simp [digitSum]⟩
    · obtain ⟨m, hm, hs⟩ := ih h
      exact ⟨1 + 10 * m, by omega, by rw [ds_one, hs]; omega⟩

lemma ds_big (d : ℕ) (hd : 0 < d) (M : ℕ) : ∃ m, M < m ∧ digitSum m = d := by
  obtain ⟨m, hm, hs⟩ := ds_exists d hd
  refine ⟨10 ^ M * m, ?_, by rw [ds_pow m (by omega), hs]⟩
  have h1 : M < 10 ^ M := Nat.lt_pow_self (by norm_num)
  have h2 : 10 ^ M ≤ 10 ^ M * m := Nat.le_mul_of_pos_right _ hm
  omega

lemma ds_pos (m : ℕ) (hm : 0 < m) : 0 < digitSum m := by
  unfold digitSum
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have h1 := Nat.getLast_digit_ne_zero 10 (m := m) (by omega)
  have h2 : (Nat.digits 10 m).getLast hne ≤ (Nat.digits 10 m).sum :=
    List.le_sum_of_mem (List.getLast_mem hne)
  omega

lemma prime_odd (j : ℕ) (hj : 1 ≤ j) : Odd (primeAt j) := by
  have hp : (primeAt j).Prime := Nat.prime_nth_prime j
  rcases hp.eq_two_or_odd' with h | h
  · exfalso
    have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime j :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    rw [Nat.nth_prime_zero_eq_two] at hlt
    unfold primeAt at h
    omega
  · exact h

lemma gap_even (j : ℕ) (hj : 1 ≤ j) : Even (gap j) := by
  unfold gap
  exact Nat.Odd.sub_odd (prime_odd (j + 1) (by omega)) (prime_odd j hj)

end OMA.W230

open OMA.S_oeis_a270264 OMA.W230 in
theorem OMA.solution : type_of% @OMA.S_oeis_a270264.main := by
  intro a ha
  obtain ⟨h0, h1, hl⟩ := ha
  have mem : ∀ i, 0 < a i ∧ digitSum (a i) = (if i = 0 then 2 else gap (i - 1)) ∧
      ∀ j < i, a j ≠ a i := fun i => (hl i).1
  have low : ∀ i m, 0 < m → digitSum m = (if i = 0 then 2 else gap (i - 1)) →
      (∀ j < i, a j ≠ m) → a i ≤ m := fun i m h1 h2 h3 => (hl i).2 ⟨h1, h2, h3⟩
  have inj : Function.Injective a := by
    intro i j h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hij
    · exact (mem j).2.2 i hij h
    · exact (mem i).2.2 j hij h.symm
  have hsub : Set.range a ⊆ insert 1 {m : ℕ | 0 < m ∧ Even (digitSum m)} := by
    rintro _ ⟨i, rfl⟩
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i
      · right
        refine ⟨(mem 0).1, ?_⟩
        rw [(mem 0).2.1]
        simp
      · left
        exact h1
    · right
      refine ⟨(mem i).1, ?_⟩
      rw [(mem i).2.1, if_neg (by omega)]
      exact gap_even (i - 1) (by omega)
  constructor
  · intro hEq d hd hev B
    by_contra hno
    push Not at hno
    obtain ⟨m, hmM, hms⟩ := ds_big d hd (∑ i ∈ Finset.range (B + 2), a i)
    have hmR : m ∈ Set.range a := by
      rw [hEq]
      right
      exact ⟨by omega, by rw [hms]; exact hev⟩
    obtain ⟨i, rfl⟩ := hmR
    have hi : i < B + 2 := by
      by_contra hcon
      have := (mem i).2.1
      rw [if_neg (by omega), hms] at this
      exact hno (i - 1) (by omega) this.symm
    have : a i ≤ ∑ i ∈ Finset.range (B + 2), a i :=
      Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    omega
  · intro hP
    apply Set.Subset.antisymm hsub
    rintro m (hm1 | ⟨hm0, hmev⟩)
    · exact ⟨1, by rw [h1, hm1]⟩
    · by_contra hm
      set d := digitSum m with hd
      have hd0 : 0 < d := ds_pos m hm0
      let S : Set ℕ := {i | (if i = 0 then 2 else gap (i - 1)) = d}
      have hSinf : S.Infinite := by
        apply Set.infinite_of_not_bddAbove
        rintro ⟨B, hB⟩
        obtain ⟨i, hi, hg⟩ := hP d hd0 hmev (B + 1)
        have : i + 1 ∈ S := by
          show (if i + 1 = 0 then 2 else gap (i + 1 - 1)) = d
          rw [if_neg (by omega)]
          simpa using hg
        have := hB this
        omega
      have himg : (a '' S).Infinite := hSinf.image inj.injOn
      apply himg
      apply (Set.finite_Iic m).subset
      rintro _ ⟨i, hi, rfl⟩
      exact low i m hm0 hi.symm (fun j _ h => hm ⟨j, h⟩)

