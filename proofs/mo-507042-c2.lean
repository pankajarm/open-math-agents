import OMAStatements.S_mo_507042_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic

open OMA.S_mo_507042_c2

theorem OMA.solution : type_of% @OMA.S_mo_507042_c2.main := by
  intro R S _ _ q x φ h stage
  obtain ⟨a, b, ha, hb, van⟩ := stage
  have agree (n m : ℕ) (zero : ((φ q)^n - 1)^m = 0)
      (r : R) (cong : (q^n - 1)^m ∣ r - x n m) : φ r = φ (x n m) := by
    obtain ⟨t, e⟩ := cong
    apply sub_eq_zero.mp
    rw [← map_sub, e, map_mul, map_pow, map_sub, map_pow, map_one, zero, zero_mul]
  refine ⟨φ (x a b), ?_, ?_⟩
  · intro n m hn hm zero r cong
    let k := a*n
    let l := b+m
    have hk : 0 < k := Nat.mul_pos ha hn
    have left : (q^a - 1)^b ∣ x k l - x a b :=
      h a b k l ha hb (Nat.dvd_mul_right a n) hk (Nat.le_add_right b m)
    have right : (q^n - 1)^m ∣ x k l - x n m :=
      h n m k l hn hm (Nat.dvd_mul_left n a) hk (Nat.le_add_left m b)
    calc
      φ r = φ (x n m) := agree n m zero r cong
      _ = φ (x k l) := (agree n m zero _ right).symm
      _ = φ (x a b) := agree a b van _ left
  · intro s hs
    exact (hs a b ha hb van (x a b) ⟨0, by rw [sub_self, mul_zero]⟩).symm
