import OMAStatements.S_mo_291164_c2
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_291164_c2

theorem OMA.solution : type_of% @OMA.S_mo_291164_c2.main := by
  intro K _ _ _ a b L S T den growth
  have back (k : Nat) (lo : a ≤ k) (hi : k < b)
      (hc : ¬ (k+1).Prime) (hx : Above L S T (k+1)) : Above L S T k := by
    unfold Above at *
    have hu := (lt_div_iff₀ (den (k+1) (by omega) hi)).mp hx
    have same : countPrimes (k+1) = countPrimes k := by
      rw [countPrimes, if_neg hc, Nat.add_zero]
    rw [same] at hu
    apply (lt_div_iff₀ (den k lo (by omega))).mpr
    linarith only [hu, growth k lo hi]
  constructor
  · constructor
    · rintro ⟨n, lo, hi, hx⟩
      induction n with
      | zero => exact ⟨0, lo, hi, .inl (by omega), hx⟩
      | succ k ih =>
        by_cases edge : k+1 = a
        · exact ⟨_, lo, hi, .inl edge, hx⟩
        by_cases prime : (k+1).Prime
        · exact ⟨_, lo, hi, .inr prime, hx⟩
        exact ih (by omega) (by omega) (back k (by omega) hi prime hx)
    · rintro ⟨p, lo, hi, _, hx⟩
      exact ⟨p, lo, hi, hx⟩
  · intro n lo hi hx first
    cases n with
    | zero => omega
    | succ k =>
      by_contra bad
      exact first k (by omega) (by omega) (back k (by omega) hi bad hx)
