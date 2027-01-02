import OMAStatements.S_oeis_a088201_c2
import Mathlib

/-!
# A088201: Adorjan's first conjecture (proof) and second conjecture (refutation)

Part (i) is proved below from quadratic reciprocity. Part (ii) is the disproof on upstream main
(proofs/oeis-a088201.lean, merged PRs #61497 and #143486), copied with the namespace renamed.
-/

namespace OMA_A088201_c2

open OMA.S_oeis_a088201_c2

section

variable {p : ℕ} [hp : Fact p.Prime]

/-- A value `m` that is hit by some `j ^ 2 % p` is a square mod `p`. -/
lemma square_of_not_P {m : ℕ} (hm : 0 < m)
    (h : ¬ (0 < m ∧ ∀ j ∈ Finset.Icc 2 ((p - 1) / 2), j ^ 2 % p ≠ m)) :
    IsSquare (m : ZMod p) := by
  push Not at h
  obtain ⟨j, -, hj⟩ := h hm
  refine ⟨(j : ZMod p), ?_⟩
  rw [← hj, ZMod.natCast_mod]; push_cast; ring

/-- A value `1 < m < p` that no `j ^ 2 % p` with `2 ≤ j ≤ (p-1)/2` hits is a nonsquare. -/
lemma nonsquare_of_P (hp2 : p ≠ 2) {m : ℕ} (hm1 : 1 < m) (hmp : m < p)
    (h : ∀ j ∈ Finset.Icc 2 ((p - 1) / 2), j ^ 2 % p ≠ m) :
    ¬ IsSquare (m : ZMod p) := by
  rintro ⟨x, hx⟩
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [mul_zero, ZMod.natCast_eq_zero_iff] at hx
    exact absurd (Nat.le_of_dvd (by omega) hx) (by omega)
  have hv0 : x.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
  have hvp : x.val < p := ZMod.val_lt x
  have hsq : ∀ j : ℕ, ((j : ZMod p)) ^ 2 = (m : ZMod p) → 1 ≤ j → j ≤ (p - 1) / 2 → False := by
    intro j hj hj1 hj2
    have hval : j ^ 2 % p = m := by
      have := congrArg ZMod.val hj
      rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hmp] at this
      exact this
    by_cases hj1' : j = 1
    · subst hj1'
      rw [one_pow, Nat.mod_eq_of_lt hp.out.one_lt] at hval; omega
    · exact h j (Finset.mem_Icc.mpr ⟨by omega, hj2⟩) hval
  by_cases hv : x.val ≤ (p - 1) / 2
  · apply hsq x.val _ (by omega) hv
    rw [ZMod.natCast_zmod_val, hx]; ring
  · apply hsq (p - x.val) _ (by omega) (by omega)
    rw [Nat.cast_sub hvp.le, ZMod.natCast_self, ZMod.natCast_zmod_val, hx]; ring

end

theorem first (q p : ℕ) (hq : q.Prime) (hp : p.Prime) (h3 : 3 ≤ p) (hqp : q < p)
    (hcons : ∀ r, q < r → r < p → ¬ r.Prime) (hle : lq p ≤ lq q) :
    Odd (p - lq p) ∧ (p - lq p).Prime ∧ 3 < p - lq p := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hqle : lq q ≤ q - 1 := Nat.findGreatest_le _
  have hlqle : lq p ≤ p - 1 := Nat.findGreatest_le _
  set P : ℕ → Prop := fun m => 0 < m ∧ ∀ j ∈ Finset.Icc 2 ((p - 1) / 2), j ^ 2 % p ≠ m with hP
  have hlq : lq p = Nat.findGreatest P (p - 1) := rfl
  -- every nonsquare `0 < m < p` satisfies `P`
  have P_of_ns : ∀ m : ℕ, 0 < m → ¬ IsSquare (m : ZMod p) → P m := fun m hm hns => by
    by_contra h; exact hns (square_of_not_P hm h)
  -- a nonsquare exists
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by ring⟩
  have hav : 0 < a.val := Nat.pos_of_ne_zero (by rwa [ne_eq, ZMod.val_eq_zero])
  have hPa : P a.val := P_of_ns _ hav (by rwa [ZMod.natCast_zmod_val])
  have hal : a.val ≤ p - 1 := by have := ZMod.val_lt a; omega
  have hPm : P (lq p) := Nat.findGreatest_spec hal hPa
  have hge : a.val ≤ lq p := Nat.le_findGreatest hal hPa
  have ha1 : a.val ≠ 1 := by
    intro h1; apply ha; rw [← ZMod.natCast_zmod_val a, h1]; exact ⟨1, by simp⟩
  set m := lq p with hm
  set k := p - m with hk
  have hm2 : 2 ≤ m := by omega
  have hmns : ¬ IsSquare (m : ZMod p) := nonsquare_of_P hp2 (by omega) (by omega) hPm.2
  have hmk : (m : ZMod p) = -(k : ZMod p) := by
    have : ((m + k : ℕ) : ZMod p) = 0 := by rw [show m + k = p by omega]; exact ZMod.natCast_self p
    push_cast at this; linear_combination this
  -- all `-i` with `1 ≤ i < k` are squares
  have hbelow : ∀ i, 1 ≤ i → i < k → IsSquare (-(i : ZMod p)) := by
    intro i hi1 hik
    have hgt : Nat.findGreatest P (p - 1) < p - i := by omega
    have hnP := Nat.findGreatest_is_greatest hgt (by omega)
    have := square_of_not_P (p := p) (m := p - i) (by omega) hnP
    rwa [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub] at this
  -- `-1` must be a square
  have hneg1 : IsSquare (-1 : ZMod p) := by
    by_contra hns
    have hPp1 : P (p - 1) := P_of_ns _ (by omega) (by
      rwa [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one])
    have := Nat.le_findGreatest (le_refl (p - 1)) hPp1
    omega
  have hp4 : p % 4 = 1 := by
    have := ZMod.exists_sq_eq_neg_one_iff.mp hneg1
    have := Nat.odd_iff.mp hpodd; omega
  have hsqi : ∀ i, 1 ≤ i → i < k → IsSquare (i : ZMod p) := fun i h1 h2 => by
    have := hneg1.mul (hbelow i h1 h2); simpa using this
  have hkns : ¬ IsSquare (k : ZMod p) := by
    intro hs; apply hmns; rw [hmk]
    have := hneg1.mul hs; simpa using this
  have hk1 : k ≠ 1 := by intro h; apply hkns; rw [h, Nat.cast_one]; exact ⟨1, by ring⟩
  have hk2 : 2 ≤ k := by omega
  have hkprime : k.Prime := by
    by_contra hnp
    obtain ⟨d, hd, hd2, hdk⟩ := Nat.exists_dvd_of_not_prime2 hk2 hnp
    obtain ⟨e, he⟩ := hd
    have he1 : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · rw [h0, mul_zero] at he; omega
      · exact h0
    have hek : e < k := by
      rw [he]; nlinarith
    apply hkns
    rw [he, Nat.cast_mul]
    exact (hsqi d (by omega) hdk).mul (hsqi e he1 hek)
  -- `q` is close to `p`
  have hqpm : p - k ≤ q - 1 := by omega
  have hqodd : q ≠ p - 1 := by
    intro h
    rcases hq.eq_two_or_odd' with h2 | ho
    · omega
    · obtain ⟨r, hr⟩ := ho; obtain ⟨s, hs⟩ := hpodd; omega
  have hkne2 : k ≠ 2 := by intro h; omega
  have hkne3 : k ≠ 3 := by
    intro h
    have hq2 : q = p - 2 := by omega
    by_cases hp5 : p = 5
    · subst hp5
      have h2 := hsqi 2 (by omega) (by omega)
      have := (ZMod.exists_sq_eq_two_iff (p := 5) (by norm_num)).mp (by exact_mod_cast h2)
      omega
    · have hp3 : p % 3 = 1 := by
        have hne0 : p % 3 ≠ 0 := by
          intro h0
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)
          omega
        by_contra hne1
        have h0 : q % 3 = 0 := by omega
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)
        omega
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      apply hkns
      rw [h]
      refine (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) hp4
        (by norm_num)).mpr ?_
      have : ((p : ℕ) : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod, hp3, Nat.cast_one]
      rw [this]; exact ⟨1, by ring⟩
  have hk5 : 3 < k := by
    have := hkprime.two_le
    rcases Nat.lt_or_ge k 4 with h4 | h4
    · omega
    · omega
  exact ⟨hkprime.odd_of_ne_two hkne2, hkprime, hk5⟩

theorem second_false :
    ¬ (∀ q p : ℕ, q.Prime → p.Prime → 3 ≤ p → q < p → (∀ r, q < r → r < p → ¬ r.Prime) →
      lq p ≤ lq q → (((lq p : ℤ) - lq q = -2) ↔ p - lq p = 5)) := by
  intro h
  have hq : lq 7673 = 7670 := by unfold lq; decide +kernel
  have hp : lq 7681 = 7668 := by unfold lq; decide +kernel
  have hcon : ∀ r : ℕ, 7673 < r → r < 7681 → ¬ r.Prime := by
    intro r hr1 hr2
    interval_cases r <;> norm_num
  have hh := h 7673 7681 (by norm_num) (by norm_num) (by omega) (by omega) hcon (by omega)
  rw [hq, hp] at hh
  norm_num at hh

end OMA_A088201_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a088201_c2.main :=
  ⟨OMA_A088201_c2.first, OMA_A088201_c2.second_false⟩
