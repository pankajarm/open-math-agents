import OMAStatements.S_mse_123994_c2
import Mathlib

namespace W123994
open OMA.S_mse_123994_c2

private lemma pow_stab (r : ZMod 8) (n : ℕ) : r ^ 3 * (r ^ 2) ^ n = r ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (r ^ 2) n, ← mul_assoc, ih]
    have key : ∀ t : ZMod 8, t ^ 3 * t ^ 2 = t ^ 3 := by decide
    exact key r

private lemma res (a b c : ZMod 8) (h : a ^ 3 + 2 * b ^ 3 = c ^ 2)
    (hn : ¬ (a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ c.val % 2 = 0)) :
    a.val % 2 = 1 ∧ c.val % 2 = 1 ∧ (b.val % 2 = 0 → a.val = 1) ∧ (b.val % 2 = 1 → a.val % 4 = 3) := by
  revert a b c
  decide

private lemma not_all (x y z : ℤ) (hg : Int.gcd (Int.gcd x y) z = 1) (q : ℕ) (hq : q.Prime)
    (hx : (q : ℤ) ∣ x) (hy : (q : ℤ) ∣ y) (hz : (q : ℤ) ∣ z) : False := by
  have h0 : q ∣ Int.gcd x y := Int.dvd_gcd hx hy
  have h1 : q ∣ Int.gcd (Int.gcd x y) z := Int.dvd_gcd (Int.natCast_dvd_natCast.mpr h0) hz
  rw [hg] at h1
  have h2 : q ∣ 1 := h1
  exact hq.one_lt.ne' (Nat.dvd_one.mp h2)

private lemma gcd_one (a b : ℤ) (h : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ a → (q : ℤ) ∣ b → False) :
    Int.gcd a b = 1 := by
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  intro q hq hd
  exact h q hq (Int.dvd_gcd_iff.mp hd).1 (Int.dvd_gcd_iff.mp hd).2

theorem part2 (p : ℕ) (hp : Odd p) (hp3 : 3 ≤ p) (x y z : ℤ) (hs : IsPrimitiveSolution p x y z) :
    x % 2 = 1 ∧ z % 2 = 1 ∧ Int.gcd x y = 1 ∧ Int.gcd x z = 1 ∧ Int.gcd y z = 1 ∧
      (y % 2 = 0 → x % 8 = 1) ∧ (y % 2 = 1 → x % 4 = 3) := by
  obtain ⟨-, hg, he⟩ := hs
  obtain ⟨m, rfl⟩ := hp
  have hm : 1 ≤ m := by omega
  have hz8 := congrArg (Int.cast : ℤ → ZMod 8) he
  push_cast at hz8
  have hpw : ∀ r : ZMod 8, r ^ (2 * m + 1) = r ^ 3 := by
    intro r
    have : 2 * m + 1 = 3 + 2 * (m - 1) := by omega
    rw [this, pow_add, pow_mul, pow_stab]
  rw [hpw, hpw] at hz8
  have h2 : ¬ (x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) := by
    rintro ⟨a, b, c⟩
    exact not_all x y z hg 2 Nat.prime_two (Int.dvd_of_emod_eq_zero a) (Int.dvd_of_emod_eq_zero b)
      (Int.dvd_of_emod_eq_zero c)
  have vx : ((x : ZMod 8).val : ℤ) = x % 8 := ZMod.val_intCast x
  have vy : ((y : ZMod 8).val : ℤ) = y % 8 := ZMod.val_intCast y
  have vz : ((z : ZMod 8).val : ℤ) = z % 8 := ZMod.val_intCast z
  have hr := res _ _ _ hz8 (by omega)
  have hx2 : x % 2 = 1 := by omega
  have hz2 : z % 2 = 1 := by omega
  have hP : ∀ q : ℕ, q.Prime → Prime (q : ℤ) := fun q hq => Nat.prime_iff_prime_int.mp hq
  have hne : 2 * m + 1 ≠ 0 := by omega
  refine ⟨hx2, hz2, ?_, ?_, ?_, ?_, ?_⟩
  · apply gcd_one
    intro q hq hx hy
    have hzz : (q : ℤ) ∣ z ^ 2 := by
      rw [← he]; exact dvd_add (dvd_pow hx hne) (dvd_mul_of_dvd_right (dvd_pow hy hne) _)
    exact not_all x y z hg q hq hx hy ((hP q hq).dvd_of_dvd_pow hzz)
  · apply gcd_one
    intro q hq hx hz
    have hyy : (q : ℤ) ∣ 2 * y ^ (2 * m + 1) := by
      have : 2 * y ^ (2 * m + 1) = z ^ 2 - x ^ (2 * m + 1) := by rw [← he]; ring
      rw [this]; exact dvd_sub (dvd_pow hz (by norm_num)) (dvd_pow hx hne)
    rcases (hP q hq).dvd_or_dvd hyy with h | h
    · have h' : q ∣ 2 := by exact_mod_cast h
      have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h'
      subst hq2
      obtain ⟨k, hk⟩ := hx
      omega
    · exact not_all x y z hg q hq hx ((hP q hq).dvd_of_dvd_pow h) hz
  · apply gcd_one
    intro q hq hy hz
    have hxx : (q : ℤ) ∣ x ^ (2 * m + 1) := by
      have : x ^ (2 * m + 1) = z ^ 2 - 2 * y ^ (2 * m + 1) := by rw [← he]; ring
      rw [this]; exact dvd_sub (dvd_pow hz (by norm_num)) (dvd_mul_of_dvd_right (dvd_pow hy hne) _)
    exact not_all x y z hg q hq ((hP q hq).dvd_of_dvd_pow hxx) hy hz
  · intro hy; have := hr.2.2.1 (by omega); omega
  · intro hy; have := hr.2.2.2 (by omega); omega

end W123994

theorem OMA.solution : type_of% @OMA.S_mse_123994_c2.main := by
  refine ⟨fun p hp => ?_, W123994.part2⟩
  have h1 : (-1 : ℤ) ^ p = -1 := hp.neg_one_pow
  refine ⟨⟨by norm_num, by decide, by rw [h1]; norm_num⟩, ⟨by norm_num, by decide, by rw [h1]; norm_num⟩⟩
