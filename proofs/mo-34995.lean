import OMAStatements.S_mo_34995
import Mathlib

namespace OMA_H_mo34995
open OMA.S_mo_34995 Polynomial

lemma eval_le (p : Polynomial ℕ) (m : ℕ) :
    p.eval m ≤ p.eval 1 * (m + 1) ^ p.natDegree := by
  rw [eval_eq_sum_range, eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  simp only [one_pow, mul_one]
  apply Nat.mul_le_mul_left
  calc m ^ i ≤ (m + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ m) i
    _ ≤ (m + 1) ^ p.natDegree :=
      Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

noncomputable def Q (n : ℕ) : Polynomial ℕ := C n * (X + 1) ^ n

lemma Q_eval (n m : ℕ) : (Q n).eval m = n * (m + 1) ^ n := by simp [Q]

lemma eventually (p : Polynomial ℕ) : ∃ N, ∀ n ≥ N, ∀ m, p.eval m ≤ (Q n).eval m := by
  refine ⟨p.eval 1 + p.natDegree, fun n hn m => ?_⟩
  rw [Q_eval]
  calc p.eval m ≤ p.eval 1 * (m + 1) ^ p.natDegree := eval_le p m
    _ ≤ n * (m + 1) ^ n := Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_right (Nat.succ_pos m) (by omega))

lemma finite_bound (f : List Bool → ℕ) (B : ℕ) : ∃ C, ∀ x : List Bool, x.length ≤ B → f x ≤ C := by
  have hfin : {l : List Bool | l.length ≤ B}.Finite := List.finite_length_le Bool B
  obtain ⟨C, hC⟩ := (hfin.image f).bddAbove
  exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩

lemma split (L : Set (List Bool)) (f : List Bool → ℕ)
    (hP : ¬ ∃ p : Polynomial ℕ, ∀ x, f x ≤ p.eval x.length) :
    ∃ b : Bool, ∀ (p : Polynomial ℕ) (B : ℕ), ∃ x : List Bool, B < x.length ∧
      (x ∈ L ↔ b = true) ∧ p.eval x.length < f x := by
  by_contra h
  push_neg at h
  obtain ⟨p0, B0, h0⟩ := h false
  obtain ⟨p1, B1, h1⟩ := h true
  obtain ⟨C, hC⟩ := finite_bound f (B0 + B1)
  apply hP
  refine ⟨p0 + p1 + Polynomial.C C, fun x => ?_⟩
  simp only [eval_add, eval_C]
  by_cases hx : x.length ≤ B0 + B1
  · have := hC x hx; omega
  · by_cases hm : x ∈ L
    · have := h1 x (by omega) (by simp [hm]); omega
    · have := h0 x (by omega) (by simp [hm]); omega

lemma seq (L : Set (List Bool)) (f : List Bool → ℕ) (b : Bool)
    (H : ∀ (p : Polynomial ℕ) (B : ℕ), ∃ x : List Bool, B < x.length ∧
      (x ∈ L ↔ b = true) ∧ p.eval x.length < f x) :
    ∃ xs : ℕ → List Bool, StrictMono (fun n => (xs n).length) ∧
        (∀ n, xs n ∈ L ↔ b = true) ∧
        ∀ p : Polynomial ℕ, ∃ N : ℕ, ∀ n ≥ N, p.eval (xs n).length < f (xs n) := by
  choose g hg1 hg2 hg3 using H
  let xs : ℕ → List Bool := fun n => Nat.rec (g (Q 0) 0) (fun k y => g (Q (k+1)) y.length) n
  have h0 : xs 0 = g (Q 0) 0 := rfl
  have hs : ∀ k, xs (k+1) = g (Q (k+1)) (xs k).length := fun k => rfl
  have hall : ∀ n, ∃ B, xs n = g (Q n) B := by
    intro n; cases n with
    | zero => exact ⟨0, h0⟩
    | succ k => exact ⟨_, hs k⟩
  refine ⟨xs, strictMono_nat_of_lt_succ (fun k => by rw [hs k]; exact hg1 _ _), fun n => ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hall n; rw [hB]; exact hg2 _ _
  · intro p
    obtain ⟨N, hN⟩ := eventually p
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨B, hB⟩ := hall n
    rw [hB]
    exact lt_of_le_of_lt (hN n hn _) (hg3 _ _)

lemma P_sub_NP : P ⊆ NP := by
  intro L ⟨M, r, p, hp⟩
  classical
  refine ⟨M, 0, p, fun x w => decide (x ∈ L), ?_, ?_⟩
  · intro x w hw
    simp at hw
    subst hw
    exact ⟨r x, hp x⟩
  · intro x
    simp

end OMA_H_mo34995

open OMA_H_mo34995 in
theorem OMA.solution : type_of% @OMA.S_mo_34995.main := by
  classical
  constructor
  · intro hne
    have : ∃ L ∈ OMA.S_mo_34995.NP, L ∉ OMA.S_mo_34995.P := by
      by_contra h
      push_neg at h
      exact hne (Set.Subset.antisymm P_sub_NP h)
    obtain ⟨L, hL, hLP⟩ := this
    refine ⟨L, hL, fun M r => ?_⟩
    have hP : ¬ ∃ p : Polynomial ℕ, ∀ x, (r x).steps ≤ p.eval x.length :=
      fun ⟨p, hp⟩ => hLP ⟨M, r, p, hp⟩
    obtain ⟨b, hb⟩ := split L (fun x => (r x).steps) hP
    obtain ⟨xs, h1, h2, h3⟩ := seq L (fun x => (r x).steps) b hb
    exact ⟨b, xs, h1, h2, h3⟩
  · rintro ⟨L, hL, hall⟩ heq
    rw [← heq] at hL
    obtain ⟨M, r, p, hp⟩ := hL
    obtain ⟨b, xs, h1, h2, h3⟩ := hall M r
    obtain ⟨N, hN⟩ := h3 p
    have := hN N le_rfl
    have := hp (xs N)
    omega
