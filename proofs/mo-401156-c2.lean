import OMAStatements.S_mo_401156_c2
import Mathlib

namespace MO401156C2

theorem part1 (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) (h5 : 5 < p) :
    ∃ r : ℕ, r.Prime ∧ r < p ∧ IsSquare (r : ZMod p) ∧ r ≤ 4 * Nat.sqrt p + 5 := by
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 5 := ⟨(p - 5) / 4, by omega⟩
  set k := Nat.sqrt m with hk
  have h1 : k * k ≤ m := Nat.sqrt_le m
  have h2 : m < (k + 1) * (k + 1) := Nat.lt_succ_sqrt m
  have hk1 : 0 < k := Nat.sqrt_pos.2 (by omega)
  set N := 4 * (m - k * k) + 5 with hN
  have hNp : N + (2 * k) * (2 * k) = p := by
    have : (2 * k) * (2 * k) = 4 * (k * k) := by ring
    omega
  have hks : 2 * k ≤ Nat.sqrt p := Nat.le_sqrt.2 (by omega)
  have hNle : N ≤ 4 * Nat.sqrt p + 5 := by nlinarith
  have hN1 : N ≠ 1 := by omega
  have hrp : (Nat.minFac N).Prime := Nat.minFac_prime hN1
  set r := Nat.minFac N with hr
  have hrN : r ∣ N := Nat.minFac_dvd N
  have hrle : r ≤ N := Nat.le_of_dvd (by omega) hrN
  have hlt : r < p := by nlinarith
  have hr2 : r ≠ 2 := by
    intro h; rw [h] at hrN; omega
  refine ⟨r, hrp, hlt, ?_, hrle.trans hNle⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hrp⟩
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := r) hp4 hr2]
  refine ⟨((2 * k : ℕ) : ZMod r), ?_⟩
  have h0 : ((N : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff N r).2 hrN
  rw [← hNp, Nat.cast_add, h0, zero_add, Nat.cast_mul]

theorem part2 (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 3) (h3 : 3 < p) :
    ∃ r : ℕ, r.Prime ∧ IsSquare (r : ZMod p) ∧ r ≤ (p + 1) / 4 := by
  obtain ⟨m, hm⟩ : ∃ m, p = 8 * m + 3 := ⟨p / 8, by omega⟩
  have hM : (p + 1) / 4 = 2 * m + 1 := by omega
  have hrp : (Nat.minFac (2 * m + 1)).Prime := Nat.minFac_prime (by omega)
  set r := Nat.minFac (2 * m + 1) with hr
  have hrN : r ∣ 2 * m + 1 := Nat.minFac_dvd _
  have hrle : r ≤ 2 * m + 1 := Nat.le_of_dvd (by omega) hrN
  have hr2 : r ≠ 2 := by
    intro h; rw [h] at hrN; omega
  refine ⟨r, hrp, ?_, by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hrp⟩
  have hpr : ((p : ℕ) : ZMod r) = -1 := by
    have h0 : ((p + 1 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ r).2 (by rw [show p + 1 = 4 * (2 * m + 1) by omega]; exact hrN.mul_left 4)
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hodd : r % 2 = 1 := hrp.eq_two_or_odd.resolve_left hr2
  rcases (show r % 4 = 1 ∨ r % 4 = 3 by omega) with h | h
  · rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := r) (q := p) h (by omega), hpr]
    exact ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := r) (by omega) h (by omega), hpr]
    intro h1
    have := ZMod.exists_sq_eq_neg_one_iff.1 h1
    omega

end MO401156C2

theorem OMA.solution : type_of% @OMA.S_mo_401156_c2.main :=
  ⟨MO401156C2.part1, MO401156C2.part2⟩
