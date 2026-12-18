import OMAStatements.S_mo_222561
import Mathlib
-- Credit: @pankajarm

namespace OMA.X240w2C

open OMA.S_mo_222561

theorem part2 : Part2ExplicitTwoIsogeny := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b x y h
    linear_combination (-(y * y) * (y * y + (x * x * x + a * x * x + b * x) - 2 * a * x * x)) * h
  · intro a b
    unfold c4E2 c4E1
    ring
  · intro a b
    unfold discE2 discE1
    ring
  · intro a b
    unfold discE2 discE1
    ring

theorem hev (p k : ℕ) (m u : ℤ) (hp : (p : ℤ) ≠ 0) (hm : m = (p : ℤ) ^ k * u)
    (hu : ¬ (p : ℤ) ∣ u) : HasExactVal p k m := by
  unfold HasExactVal
  simp only [Int.ofNat_eq_natCast, Nat.cast_pow]
  refine ⟨⟨u, hm⟩, ?_⟩
  rintro ⟨v, hv⟩
  apply hu
  refine ⟨v, ?_⟩
  rw [hm, pow_succ, mul_assoc] at hv
  exact mul_left_cancel₀ (pow_ne_zero _ hp) hv

theorem primeOf (p : ℕ) (hp : IsPrimeNat p) : Prime (p : ℤ) := by
  have h2 := hp.1
  have hn : Nat.Prime p := by
    rw [Nat.prime_iff]
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.isUnit_iff]; omega
    · intro a b h
      have h' : (p : ℤ) ∣ (a : ℤ) * (b : ℤ) := by exact_mod_cast h
      rcases hp.2 a b (by simpa using h') with h1 | h1
      · left; exact Int.natCast_dvd_natCast.mp (by simpa using h1)
      · right; exact Int.natCast_dvd_natCast.mp (by simpa using h1)
  exact Nat.prime_iff_prime_int.mp hn

theorem nd2 (p : ℕ) (h5 : 5 ≤ p) (hP : Prime (p : ℤ)) (k : ℕ) : ¬ (p : ℤ) ∣ 2 ^ k := by
  intro h
  have := Int.le_of_dvd (by norm_num) (hP.dvd_of_dvd_pow h)
  omega

theorem nd3 (p : ℕ) (h5 : 5 ≤ p) : ¬ (p : ℤ) ∣ 3 := by
  intro h
  have := Int.le_of_dvd (by norm_num) h
  omega

theorem ndmul (p : ℕ) (hP : Prime (p : ℤ)) (x y : ℤ) (hx : ¬ (p : ℤ) ∣ x)
    (hy : ¬ (p : ℤ) ∣ y) : ¬ (p : ℤ) ∣ x * y := by
  intro h
  rcases hP.dvd_or_dvd h with h | h
  · exact hx h
  · exact hy h

theorem ndlin (p n : ℕ) (hn : 1 ≤ n) (hP : Prime (p : ℤ)) (c : ℤ) :
    ¬ (p : ℤ) ∣ 1 + c * (p : ℤ) ^ n := by
  intro h
  have hx : (p : ℤ) ∣ c * (p : ℤ) ^ n := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) c
  rw [dvd_add_left hx] at h
  exact hP.not_dvd_one h

theorem part3 : Part3PadicMinimalWitnesses := by
  intro p hp h5
  have hP := primeOf p hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have e : ∀ k : ℕ, Int.ofNat (p ^ k) = (p : ℤ) ^ k := fun k => by simp
  have L := ndlin p
  have D := nd2 p h5 hP
  have M := ndmul p hP
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp only [e, Int.ofNat_eq_natCast]
    refine ⟨hev p 0 _ (2 ^ 4 * (1 + (-3) * (p : ℤ) ^ n)) hp0 (by unfold c4E1; ring)
        (M _ _ (D 4) (L n hn hP _)), ?_, ?_, ?_⟩
    · exact hev p 0 _ (2 ^ 4 * (1 + 12 * (p : ℤ) ^ n)) hp0 (by unfold c4E2 c4E1; ring)
        (M _ _ (D 4) (L n hn hP _))
    · exact hev p (2 * n) _ (2 ^ 4 * (1 + (-4) * (p : ℤ) ^ n)) hp0 (by unfold discE1; ring)
        (M _ _ (D 4) (L n hn hP _))
    · exact hev p n _ (2 ^ 8 * ((1 + (-4) * (p : ℤ) ^ n) * (1 + (-4) * (p : ℤ) ^ n))) hp0
        (by unfold discE2 discE1; ring)
        (M _ _ (D 8) (M _ _ (L n hn hP _) (L n hn hP _)))
  · intro n hn
    simp only [e, Int.ofNat_eq_natCast]
    refine ⟨hev p 2 _ (2 ^ 4 * (1 + (-3) * (p : ℤ) ^ n)) hp0 (by unfold c4E1; ring)
        (M _ _ (D 4) (L n hn hP _)), ?_, ?_, ?_⟩
    · exact hev p 2 _ (2 ^ 4 * (1 + 12 * (p : ℤ) ^ n)) hp0 (by unfold c4E2 c4E1; ring)
        (M _ _ (D 4) (L n hn hP _))
    · exact hev p (6 + 2 * n) _ (2 ^ 4 * (1 + (-4) * (p : ℤ) ^ n)) hp0 (by unfold discE1; ring)
        (M _ _ (D 4) (L n hn hP _))
    · exact hev p (6 + n) _ (2 ^ 8 * ((1 + (-4) * (p : ℤ) ^ n) * (1 + (-4) * (p : ℤ) ^ n))) hp0
        (by unfold discE2 discE1; ring)
        (M _ _ (D 8) (M _ _ (L n hn hP _) (L n hn hP _)))
  · simp only [e, Int.ofNat_eq_natCast]
    have N : ∀ x : ℤ, ¬ (p : ℤ) ∣ x → ¬ (p : ℤ) ∣ -x := fun x hx h => hx ((dvd_neg).mp h)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hev p 2 _ (-(2 ^ 4 * 3)) hp0 (by unfold c4E1; ring) (N _ (M _ _ (D 4) (nd3 p h5)))
    · exact hev p 2 _ (2 ^ 6 * 3) hp0 (by unfold c4E2 c4E1; ring) (M _ _ (D 6) (nd3 p h5))
    · exact hev p 6 _ (-(2 ^ 6)) hp0 (by unfold discE1; ring) (N _ (D 6))
    · exact hev p 6 _ (2 ^ 12) hp0 (by unfold discE2 discE1; ring) (D 12)

end OMA.X240w2C

open OMA.X240w2C in
theorem OMA.solution : type_of% @OMA.S_mo_222561.main := ⟨part2, part3⟩
