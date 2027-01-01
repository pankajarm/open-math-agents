import OMAStatements.S_mo_184600_c2
import Mathlib

namespace FrobOrder

private lemma key (p M N : ℕ) (hp : 1 ≤ p) : (p : ZMod M) ^ N = 1 ↔ M ∣ p ^ N - 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
    Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp)]

end FrobOrder

open FrobOrder in
theorem OMA.solution : type_of% @OMA.S_mo_184600_c2.main := by
  intro p ℓ hp hl h2 hne
  have : Fact ℓ.Prime := ⟨hl⟩
  set m := orderOf (p : ZMod ℓ) with hmdef
  set v := padicValNat ℓ (p ^ m - 1) with hvdef
  have hpl : ¬ ℓ ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq hl hp).mp h).symm
  have hpz : (p : ZMod ℓ) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpl
  have hl2 := hl.two_le
  have hm : 0 < m :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨ℓ - 1, by omega, ZMod.pow_card_sub_one_eq_one hpz⟩).orderOf_pos
  have hp1 : 1 < p := hp.one_lt
  have ha : 1 < p ^ m := Nat.one_lt_pow hm.ne' hp1
  have hdvd : ℓ ∣ p ^ m - 1 := (key p ℓ m hp1.le).mp (pow_orderOf_eq_one _)
  have hv : 1 ≤ v := (padicValNat_dvd_iff_le (by omega)).mp (by simpa using hdvd)
  have lte : ∀ j, j ≠ 0 → padicValNat ℓ ((p ^ m) ^ j - 1) = v + padicValNat ℓ j := by
    intro j hj
    have := padicValNat.pow_sub_pow (p := ℓ) (x := p ^ m) (y := 1) (hl.odd_of_ne_two h2) ha
      (by simpa using hdvd) (fun h => hpl (hl.dvd_of_dvd_pow h)) hj
    simpa using this
  have ne1 : ∀ j, j ≠ 0 → (p ^ m) ^ j - 1 ≠ 0 := fun j hj => by
    have := Nat.one_lt_pow hj ha; omega
  refine ⟨hm, hv, fun k hk => ?_⟩
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [key p _ _ hp1.le, pow_mul]
    have hj : ℓ ^ (k - v) ≠ 0 := pow_ne_zero _ hl.ne_zero
    rw [padicValNat_dvd_iff_le (ne1 _ hj), lte _ hj, padicValNat.prime_pow]
    omega
  · set n := orderOf (p : ZMod (ℓ ^ k)) with hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0]; exact dvd_zero _
    have hx : (p : ZMod (ℓ ^ k)) ^ n = 1 := pow_orderOf_eq_one _
    have hk0 : k ≠ 0 := by omega
    have hred : (p : ZMod ℓ) ^ n = 1 := by
      have := congrArg (ZMod.castHom (dvd_pow_self ℓ hk0) (ZMod ℓ)) hx
      simpa only [map_pow, map_natCast, map_one] using this
    obtain ⟨j, hj⟩ := orderOf_dvd_of_pow_eq_one hred
    have hj0 : j ≠ 0 := by rintro rfl; rw [mul_zero] at hj; omega
    have hd : ℓ ^ k ∣ (p ^ m) ^ j - 1 := by
      have hj' : n = m * j := hj
      rw [← pow_mul, ← hj']; exact (key p _ _ hp1.le).mp hx
    rw [padicValNat_dvd_iff_le (ne1 _ hj0), lte _ hj0] at hd
    have : ℓ ^ (k - v) ∣ j := (padicValNat_dvd_iff_le hj0).mpr (by omega)
    have hj' : n = m * j := hj
    rw [hj']
    exact mul_dvd_mul_left _ this
