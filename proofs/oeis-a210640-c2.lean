import OMAStatements.S_oeis_a210640_c2
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite

open OMA.S_oeis_a210640_c2

private lemma primeBound (i : Nat) : 2 ≤ p i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [p]
    exact Nat.le_trans (by omega : 2 ≤ p i + 1) (Nat.find_spec
      (Nat.exists_infinite_primes (p i+1))).1

private lemma grows {i j : Nat} (lt : i < j) : s i < s j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [s]
    have := primeBound j
    by_cases e : i = j
    · rw [e]
      omega
    · have := ih (by omega)
      omega

private lemma inc {i j : Nat} (lt : i < j) : entry i < entry j :=
  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (grows lt) (by decide : 2 ≠ 0)) (by decide)

theorem OMA.solution : type_of% @OMA.S_oeis_a210640_c2.main := by
  classical
  intro n hn
  constructor
  · have ok : valid n (entry n + 1) := by
      have ord := inc hn
      refine ⟨by omega,?_⟩
      intro i j _ lt le
      have e := inc lt
      have jn : entry j ≤ entry n := by
        rcases Nat.eq_or_lt_of_le le with rfl|h
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (inc h)
      rw [Nat.mod_eq_of_lt (by omega : entry i < entry n+1),
        Nat.mod_eq_of_lt (by omega : entry j < entry n+1)]
      omega
    have ex : ∃ m, valid n m := ⟨_,ok⟩
    exact ⟨Nat.find ex,Nat.find_spec ex,Nat.find_min' ex ok,fun r h => Nat.find_min' ex h⟩
  · intro m h i lo hi dv
    apply h.2 i (i+1) lo (by omega) hi
    have eq : s i ≡ s (i+1) [MOD m] := by
      change s i % m = s (i+1) % m
      rw [s, Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,Nat.add_zero,Nat.mod_mod]
    exact (eq.pow 2).mul_left 2
