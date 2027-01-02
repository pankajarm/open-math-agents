import OMAStatements.S_oeis_a002814_c2
import Mathlib

/-! Proof of oeis-a002814-c2. Part (i) is the proof on upstream main, copied with renamed namespaces.
  Following the existing proof by @Genbox, divisibility modulo `d`
is a return-time condition. Compare all natural divisors of the two sides.
Part (ii) runs the same argument from the start point a(k) instead of a(1). -/

open OMA.S_oeis_a002814_c2 Function


namespace A002814C2Parent

theorem part1 : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (Int.gcd (a (n + 1) - a 1) (a (m + 1) - a 1) : ℤ) = a (Nat.gcd n m + 1) - a 1 := by
  intro n m _ _
  change (Int.gcd (a (n+1)-2) (a (m+1)-2) : ℤ) = a (n.gcd m+1)-2
  have returns (d k : ℕ) : d ∣ (a (k+1)-2).natAbs ↔
      minimalPeriod (fun x : ZMod d => x^3 + 3*x^2 - 3) 2 ∣ k := by
    let f (x : ZMod d) := x^3 + 3*x^2 - 3
    have orbit (i : ℕ) : f^[i] 2 = (a (i+1) : ZMod d) := by
      induction i with
      | zero => simp [a]
      | succ i ih => rw [iterate_succ_apply', ih, a]; push_cast; rfl
    rw [← Int.ofNat_dvd_left, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← isPeriodicPt_iff_minimalPeriod_dvd]
    change ((a (k+1)-2 : ℤ) : ZMod d) = 0 ↔ f^[k] 2 = 2
    simp [orbit, sub_eq_zero]
  have lower (k : ℕ) : 2 ≤ a (k+1) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [a]
      nlinarith only [ih, sq_nonneg (a (k+1)-2)]
  rw [← Int.natAbs_of_nonneg (sub_nonneg.mpr (lower (n.gcd m))), Int.gcd_eq_natAbs_gcd_natAbs]
  exact congrArg (fun w : ℕ => (w : ℤ)) (Nat.dvd_left_iff_eq.mp fun d => by
    simp [Nat.dvd_gcd_iff, returns])

end A002814C2Parent

namespace A002814C2General

/-- Bala's general claim: strong divisibility of a(n+k) - a(k), for every k ≥ 1. -/
theorem part2 : ∀ k n m : ℕ, 1 ≤ k → 1 ≤ n → 1 ≤ m →
      (Int.gcd (a (n + k) - a k) (a (m + k) - a k) : ℤ) = a (Nat.gcd n m + k) - a k := by
  intro k n m hk _ _
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have returns (d i : ℕ) : d ∣ (a (i + (j + 1)) - a (j + 1)).natAbs ↔
      minimalPeriod (fun x : ZMod d => x^3 + 3*x^2 - 3) (a (j + 1) : ZMod d) ∣ i := by
    let f (x : ZMod d) := x^3 + 3*x^2 - 3
    have orbit (i : ℕ) : f^[i] (a (j + 1) : ZMod d) = (a (i + (j + 1)) : ZMod d) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [iterate_succ_apply', ih, show i + 1 + (j + 1) = (i + j) + 2 by omega, a,
          show i + (j + 1) = i + j + 1 by omega]
        push_cast; rfl
    rw [← Int.ofNat_dvd_left, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← isPeriodicPt_iff_minimalPeriod_dvd]
    change ((a (i + (j + 1)) - a (j + 1) : ℤ) : ZMod d) = 0 ↔
      f^[i] (a (j + 1) : ZMod d) = (a (j + 1) : ZMod d)
    simp [orbit, sub_eq_zero]
  have lower (k : ℕ) : 2 ≤ a (k+1) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [a]
      nlinarith only [ih, sq_nonneg (a (k+1)-2)]
  have mono (i : ℕ) : a (j + 1) ≤ a (i + (j + 1)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h2 := lower (i + j)
      rw [show i + 1 + (j + 1) = (i + j) + 2 by omega, a]
      rw [show i + (j + 1) = i + j + 1 by omega] at ih
      nlinarith only [ih, h2, sq_nonneg (a (i + j + 1))]
  rw [← Int.natAbs_of_nonneg (sub_nonneg.mpr (mono (n.gcd m))), Int.gcd_eq_natAbs_gcd_natAbs]
  exact congrArg (fun w : ℕ => (w : ℤ)) (Nat.dvd_left_iff_eq.mp fun d => by
    simp [Nat.dvd_gcd_iff, returns])

end A002814C2General

theorem OMA.solution : type_of% @OMA.S_oeis_a002814_c2.main :=
  ⟨A002814C2Parent.part1, A002814C2General.part2⟩
