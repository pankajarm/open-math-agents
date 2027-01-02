import OMAStatements.S_oeis_a330191_c2
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

open OMA.S_oeis_a330191_c2

private theorem smallFactor {m : Nat} (hm : 1 < m) (hc : ¬ IsPrime m)
    (hs : ∀ q : Nat, IsPrime q → m ≠ q^2) :
    ∃ p : Nat, IsPrime p ∧ p ∣ m ∧ p*(p+1) ≤ m := by
  have hex : ∃ n : Nat, 1 < n ∧ n ∣ m := ⟨m, hm, Nat.dvd_refl _⟩
  let p := Nat.find hex
  obtain ⟨hp, hd⟩ : 1 < p ∧ p ∣ m := Nat.find_spec hex
  have hprime : IsPrime p := by
    refine ⟨hp, ?_⟩
    intro q hq h
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hq)
      (Nat.find_min' hex ⟨h, Nat.dvd_trans hq hd⟩)
  refine ⟨p, hprime, hd, ?_⟩
  obtain ⟨t, ht⟩ := hd
  have ht1 : 1 < t := by
    by_contra h
    have hcases : t = 0 ∨ t = 1 := by omega
    rcases hcases with rfl | rfl
    · simp at ht
      omega
    · rw [Nat.mul_one] at ht
      exact hc (ht.symm ▸ hprime)
  have hpt : p ≤ t := Nat.find_min' hex ⟨ht1, ht ▸ Nat.dvd_mul_left t p⟩
  have hne : t ≠ p := by
    intro he
    exact hs p hprime (by rw [ht, he, Nat.pow_two])
  rw [ht]
  exact Nat.mul_le_mul_left p (by omega)

private theorem splitTwo {d x m : Nat} (he : 4*m = d + x^2)
    (hm : 2 ∣ m) (hx : ¬ 2 ∣ x) : d % 8 = 7 := by
  have h8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  have hs : x^2 % 8 = 1 := by
    rw [Nat.pow_two, Nat.mul_mod]
    rcases h8 with h | h | h | h <;> rw [h]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a330191_c2.main := by
  classical
  intro d x m he hx hcop hm hc hs
  obtain ⟨p, hp, hd, hlow⟩ := smallFactor hm hc hs
  have hnx : ¬ p ∣ x := by
    intro h
    have hg := Nat.dvd_gcd h hd
    rw [show Nat.gcd x m = 1 from hcop, Nat.dvd_one] at hg
    exact (Nat.ne_of_gt hp.1) hg
  have hsplit : SplittingPrime d p := by
    refine ⟨hp, ?_⟩
    split
    · next h => subst p; exact Or.inr (splitTwo he hd hnx)
    · exact ⟨x, hnx, he ▸ Nat.dvd_trans hd (Nat.dvd_mul_left m 4)⟩
  have hbound : 4*p^2 < d := by
    by_contra hn
    rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_two] at hlow
    have hl : 4*p ≤ x^2 := by omega
    have hh := Nat.pow_le_pow_left hl 2
    rw [show (4*p)^2 = 16*p^2 by ring, show (x^2)^2 = x^4 by ring] at hh
    omega
  have hex : ∃ b : Nat, SplittingPrime d b := ⟨p, hsplit⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩, ?_⟩
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4
    (Nat.pow_le_pow_left (Nat.find_min' hex hsplit) 2)) hbound
