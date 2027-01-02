import OMAStatements.S_oeis_a097933_c2
import Mathlib

/-!
# Forberg's conjecture for OEIS A097933 (primitive Heronian triangles with sides b, b+d, b+2d)

Idea.
* If `p ∣ d` and the triangle `b, b+d, b+2d` is primitive Heronian with area `A`, then `p ∤ b`, and Heron's
  formula read modulo `p` (where `d = 0`) is `16 A^2 = 3 b^4`. Hence `p ≠ 2` (the right side is odd), `p ≠ 3`
  (otherwise `3 ∣ A`, and dividing Heron's formula by 3 gives `3 ∣ b`), and `3 = (4 A / b^2)^2` is a square
  modulo `p`. Euler's criterion gives `3^((p-1)/2) = 1` modulo `p`.
* Conversely, if `p` is an odd prime dividing `3^((p-1)/2) - 1`, then `p ≠ 3` and by Euler's criterion
  `3 = r^2` modulo `p`. Choose `x ≡ r (mod p)` with `x ≡ 4 (mod 6)`. Then `d = x^2 - 3`, `b = x^2 + 9` gives the
  triangle `x^2 + 9, 2 x^2 + 6, 3 x^2 + 3` with area `6 x (x^2 + 3)`, which is primitive because
  `gcd(x^2 + 9, 12) = 1`, and `p ∣ d`.
* `d < b` is the triangle inequality.
-/

namespace A097933c2

open OMA.S_oeis_a097933_c2

/-- Part (b): the triangle inequality. -/
theorem d_lt_b (d b : ℕ) (h : IsPrimitiveHeronianAP d b) : d < b := by
  obtain ⟨⟨-, -, -, -, -, h3, -⟩, -⟩ := h
  omega

theorem z2_16 : (16 : ZMod 2) = 0 := by decide
theorem z2_3 : (3 : ZMod 2) = 1 := by decide
theorem z3_16 : (16 : ZMod 3) = 1 := by decide
theorem z3_3 : (3 : ZMod 3) = 0 := by decide
theorem z3_48 : (48 : ZMod 3) = 0 := by decide
theorem z3_9 : (9 : ZMod 3) = 0 := by decide

theorem three_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h0
  have h1 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
  have h2 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).1 h1
  exact hp3 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).1 h2)

/-- Every prime factor of the common difference of a primitive Heronian triangle `b, b+d, b+2d` is a term. -/
theorem term_of_dvd {p d b : ℕ} (hp : p.Prime) (hpd : p ∣ d) (h : IsPrimitiveHeronianAP d b) :
    IsTerm p := by
  obtain ⟨⟨hb0, -, -, -, -, -, A, hA0, hA⟩, hprim⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  have hpb : ¬ p ∣ b := by
    intro hb
    have h1 : p ∣ b + d := dvd_add hb hpd
    have h2 : p ∣ b + 2 * d := dvd_add hb (dvd_mul_of_dvd_right hpd 2)
    have h3 : p ∣ Nat.gcd b (Nat.gcd (b + d) (b + 2 * d)) := Nat.dvd_gcd hb (Nat.dvd_gcd h1 h2)
    unfold IsPrimitive at hprim
    rw [hprim] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
  have hd0 : ((d : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).2 hpd
  have hb' : ((b : ℕ) : ZMod p) ≠ 0 := fun h0 => hpb ((ZMod.natCast_eq_zero_iff b p).1 h0)
  -- Heron's formula modulo p
  have hmod : (16 : ZMod p) * (A : ZMod p) ^ 2 = 3 * (b : ZMod p) ^ 4 := by
    have h1 := congrArg (Int.cast : ℤ → ZMod p) hA
    push_cast at h1
    rw [hd0] at h1
    rw [h1]
    ring
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h16 : (16 : ZMod 2) = 0 := z2_16
    have h3 : (3 : ZMod 2) = 1 := z2_3
    rw [h16, h3, zero_mul, one_mul] at hmod
    exact hb' ((pow_eq_zero_iff (by norm_num)).1 hmod.symm)
  have hp3 : p ≠ 3 := by
    rintro rfl
    obtain ⟨e, rfl⟩ := hpd
    have h16 : (16 : ZMod 3) = 1 := z3_16
    have h3 : (3 : ZMod 3) = 0 := z3_3
    rw [h16, h3, zero_mul, one_mul] at hmod
    have hA3 : ((A : ℕ) : ZMod 3) = 0 := (pow_eq_zero_iff (by norm_num)).1 hmod
    obtain ⟨A', rfl⟩ := (ZMod.natCast_eq_zero_iff A 3).1 hA3
    push_cast at hA
    have h48 : (48 : ℤ) * (A' : ℤ) ^ 2 =
        ((b : ℤ) + 3 * e) * (b + 9 * e) * (b + 3 * e) * (b - 3 * e) := by
      apply mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0)
      linear_combination hA
    have h1 := congrArg (Int.cast : ℤ → ZMod 3) h48
    push_cast at h1
    have h48' : (48 : ZMod 3) = 0 := z3_48
    have h9 : (9 : ZMod 3) = 0 := z3_9
    rw [h48', h9, h3] at h1
    have h4 : ((b : ℕ) : ZMod 3) ^ 4 = 0 := by
      rw [zero_mul] at h1
      rw [h1]
      ring
    exact hb' ((pow_eq_zero_iff (by norm_num)).1 h4)
  have h3ne : (3 : ZMod p) ≠ 0 := three_ne_zero hp3
  have hsq : IsSquare (3 : ZMod p) := by
    refine ⟨4 * A / (b : ZMod p) ^ 2, ?_⟩
    field_simp
    linear_combination -hmod
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have he : (3 : ZMod p) ^ (p / 2) = 1 := (ZMod.euler_criterion p h3ne).1 hsq
  refine ⟨hp, hodd, ?_⟩
  have hhalf : (p - 1) / 2 = p / 2 := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  rw [hhalf, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [he]
  ring

/-- A residue `r` modulo a prime `p > 3` can be lifted to a natural number congruent to 4 modulo 6. -/
theorem key : ∀ a : ℕ, a < 6 → ∀ q : ℕ, q < 6 → (q = 1 ∨ q = 5) →
    ∃ t : ℕ, t < 6 ∧ (a + q * (t % 6) % 6) % 6 = 4 := by decide

/-- Every term divides the common difference `d > 1` of some primitive Heronian triangle `b, b+d, b+2d`. -/
theorem exists_of_term {p : ℕ} (h : IsTerm p) :
    ∃ d : ℕ, 1 < d ∧ p ∣ d ∧ ∃ b : ℕ, IsPrimitiveHeronianAP d b := by
  obtain ⟨hp, hodd, hdiv⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p % 2 = 1 := Nat.odd_iff.1 hodd
  have hp3 : p ≠ 3 := by
    rintro rfl
    norm_num at hdiv
  have hhalf : (p - 1) / 2 = p / 2 := by omega
  rw [hhalf] at hdiv
  have he : (3 : ZMod p) ^ (p / 2) = 1 := by
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdiv
    push_cast at h1
    exact sub_eq_zero.1 h1
  have h3ne : (3 : ZMod p) ≠ 0 := three_ne_zero hp3
  obtain ⟨r, hr⟩ := (ZMod.euler_criterion p h3ne).2 he
  have h6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h3 : ¬ 3 ∣ p := fun h3 => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3).symm
    omega
  obtain ⟨t, -, ht⟩ := key (r.val % 6) (Nat.mod_lt _ (by norm_num)) (p % 6) (Nat.mod_lt _ (by norm_num)) h6
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = r.val + p * t := ⟨_, rfl⟩
  have hx6 : x % 6 = 4 := by
    rw [hx, Nat.add_mod, Nat.mul_mod]
    exact ht
  have hxr : (x : ZMod p) = r := by
    rw [hx]
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  have hx4 : 4 ≤ x := by omega
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = x ^ 2 := ⟨_, rfl⟩
  have hs16 : 16 ≤ s := by
    rw [hs]
    nlinarith
  have hsz : (s : ℤ) = (x : ℤ) ^ 2 := by
    rw [hs]
    push_cast
    ring
  have hdz : ((s - 3 : ℕ) : ℤ) = (x : ℤ) ^ 2 - 3 := by
    rw [Nat.cast_sub (by omega), hsz]
    norm_num
  refine ⟨s - 3, by omega, ?_, s + 9, ⟨?_, ?_⟩⟩
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), hs]
    push_cast
    rw [hxr, hr]
    ring
  · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, 6 * x * (x ^ 2 + 3),
      Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega), ?_⟩
    push_cast
    rw [hdz, hsz]
    ring
  · have hcop : Nat.Coprime (s + 9) 12 := by
      have h2 : (s + 9) % 2 = 1 := by
        have hx2 : x % 2 = 0 := by omega
        rw [hs]
        simp [Nat.add_mod, Nat.pow_mod, hx2]
      have h3 : (s + 9) % 3 = 1 := by
        have hx3 : x % 3 = 1 := by omega
        rw [hs]
        simp [Nat.add_mod, Nat.pow_mod, hx3]
      have c2 : Nat.Coprime (s + 9) 2 := Nat.coprime_two_right.2 (Nat.odd_iff.2 h2)
      have c3 : Nat.Coprime (s + 9) 3 := by
        rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
        omega
      have h12 : (12 : ℕ) = 2 * 2 * 3 := by norm_num
      rw [h12]
      exact (c2.mul_right c2).mul_right c3
    unfold IsPrimitive
    have g1 : Nat.gcd (s + 9) (Nat.gcd (s + 9 + (s - 3)) (s + 9 + 2 * (s - 3))) ∣ s + 9 :=
      Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (s + 9) (Nat.gcd (s + 9 + (s - 3)) (s + 9 + 2 * (s - 3))) ∣ s + 9 + (s - 3) :=
      (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    have g3 : Nat.gcd (s + 9) (Nat.gcd (s + 9 + (s - 3)) (s + 9 + 2 * (s - 3))) ∣ 12 := by
      have e : 2 * (s + 9) = (s + 9 + (s - 3)) + 12 := by omega
      have g4 : Nat.gcd (s + 9) (Nat.gcd (s + 9 + (s - 3)) (s + 9 + 2 * (s - 3))) ∣
          (s + 9 + (s - 3)) + 12 := by
        rw [← e]
        exact dvd_mul_of_dvd_right g1 2
      exact (Nat.dvd_add_right g2).1 g4
    have g5 := Nat.dvd_gcd g1 g3
    rw [hcop.gcd_eq_one] at g5
    exact Nat.dvd_one.1 g5

end A097933c2

theorem OMA.solution : type_of% @OMA.S_oeis_a097933_c2.main := by
  refine ⟨?_, fun d b _ h => A097933c2.d_lt_b d b h⟩
  ext p
  constructor
  · rintro ⟨hp, d, -, hpd, b, h⟩
    exact A097933c2.term_of_dvd hp hpd h
  · intro h
    exact ⟨h.1, A097933c2.exists_of_term h⟩
