import OMAStatements.S_oeis_a229075_c2
import Mathlib

namespace A229075C2Proof

open OMA.S_oeis_a229075_c2

lemma mod_expr (p q c l : ℕ) :
    (p ^ 2 + q ^ 2 + c) % l = ((p % l) ^ 2 + (q % l) ^ 2 + c % l) % l := by
  simp [Nat.add_mod, Nat.pow_mod]

lemma cop_of_mod {n l : ℕ} (hl : l.Prime) (h : n % l ≠ 0) : Nat.Coprime n l := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hl]
  intro hd
  exact h (Nat.dvd_iff_mod_eq_zero.mp hd)

lemma mod_ne {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (h : l < p) : p % l ≠ 0 := by
  intro h0
  have hd : l ∣ p := Nat.dvd_of_mod_eq_zero h0
  rcases (Nat.dvd_prime hp).mp hd with h1 | h1
  · exact hl.one_lt.ne' h1
  · omega

lemma coprime_210 (p q c : ℕ) (hp : p.Prime) (hq : q.Prime) (h7p : 7 < p) (h7q : 7 < q)
    (hc : c = 21 ∨ c = 119) : Nat.Coprime (p ^ 2 + q ^ 2 + c) 210 := by
  have e : (210 : ℕ) = 2 * 3 * 5 * 7 := by norm_num
  rw [e]
  refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_) ?_
  · apply cop_of_mod Nat.prime_two
    rw [mod_expr]
    have a := mod_ne hp Nat.prime_two (by omega)
    have b := mod_ne hq Nat.prime_two (by omega)
    have a' := Nat.mod_lt p (show 2 > 0 by norm_num)
    have b' := Nat.mod_lt q (show 2 > 0 by norm_num)
    generalize p % 2 = x at *
    generalize q % 2 = y at *
    rcases hc with rfl | rfl <;> interval_cases x <;> interval_cases y <;> simp_all
  · apply cop_of_mod Nat.prime_three
    rw [mod_expr]
    have a := mod_ne hp Nat.prime_three (by omega)
    have b := mod_ne hq Nat.prime_three (by omega)
    have a' := Nat.mod_lt p (show 3 > 0 by norm_num)
    have b' := Nat.mod_lt q (show 3 > 0 by norm_num)
    generalize p % 3 = x at *
    generalize q % 3 = y at *
    rcases hc with rfl | rfl <;> interval_cases x <;> interval_cases y <;> simp_all
  · apply cop_of_mod Nat.prime_five
    rw [mod_expr]
    have a := mod_ne hp Nat.prime_five (by omega)
    have b := mod_ne hq Nat.prime_five (by omega)
    have a' := Nat.mod_lt p (show 5 > 0 by norm_num)
    have b' := Nat.mod_lt q (show 5 > 0 by norm_num)
    generalize p % 5 = x at *
    generalize q % 5 = y at *
    rcases hc with rfl | rfl <;> interval_cases x <;> interval_cases y <;> simp_all
  · apply cop_of_mod (by norm_num : (7 : ℕ).Prime)
    rw [mod_expr]
    have a := mod_ne hp (by norm_num : (7 : ℕ).Prime) (by omega)
    have b := mod_ne hq (by norm_num : (7 : ℕ).Prime) (by omega)
    have a' := Nat.mod_lt p (show 7 > 0 by norm_num)
    have b' := Nat.mod_lt q (show 7 > 0 by norm_num)
    generalize p % 7 = x at *
    generalize q % 7 = y at *
    rcases hc with rfl | rfl <;> interval_cases x <;> interval_cases y <;> simp_all

lemma cp (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h : ∀ r, p < r → r < q → ¬ r.Prime) : ConsecutivePrimes p q := ⟨hp, hq, hpq, h⟩

lemma c1 : ConsecutivePrimes 11 13 :=
  cp _ _ (by norm_num) (by norm_num) (by norm_num) (fun r h1 h2 => by interval_cases r; norm_num)
lemma c2 : ConsecutivePrimes 13 17 :=
  cp _ _ (by norm_num) (by norm_num) (by norm_num) (fun r h1 h2 => by interval_cases r <;> norm_num)
lemma c3 : ConsecutivePrimes 17 19 :=
  cp _ _ (by norm_num) (by norm_num) (by norm_num) (fun r h1 h2 => by interval_cases r; norm_num)
lemma c4 : ConsecutivePrimes 19 23 :=
  cp _ _ (by norm_num) (by norm_num) (by norm_num) (fun r h1 h2 => by interval_cases r <;> norm_num)
lemma c5 : ConsecutivePrimes 23 29 :=
  cp _ _ (by norm_num) (by norm_num) (by norm_num) (fun r h1 h2 => by interval_cases r <;> norm_num)
lemma c6 : ConsecutivePrimes 29 31 :=
  cp _ _ (by norm_num) (by norm_num) (by norm_num) (fun r h1 h2 => by interval_cases r; norm_num)
lemma c7 : ConsecutivePrimes 41 43 :=
  cp _ _ (by norm_num) (by norm_num) (by norm_num) (fun r h1 h2 => by interval_cases r; norm_num)
lemma c8 : ConsecutivePrimes 53 59 :=
  cp _ _ (by norm_num) (by norm_num) (by norm_num) (fun r h1 h2 => by interval_cases r <;> norm_num)

end A229075C2Proof

open A229075C2Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a229075_c2.main := by
  intro c h1 h150
  constructor
  · intro h
    by_contra hc
    have h21 : c ≠ 21 := fun e => hc (Or.inl e)
    have h119 : c ≠ 119 := fun e => hc (Or.inr e)
    have t1 := h 11 13 c1 (by norm_num)
    have t2 := h 13 17 c2 (by norm_num)
    have t3 := h 17 19 c3 (by norm_num)
    have t4 := h 19 23 c4 (by norm_num)
    have t5 := h 23 29 c5 (by norm_num)
    have t6 := h 29 31 c6 (by norm_num)
    have t7 := h 41 43 c7 (by norm_num)
    have t8 := h 53 59 c8 (by norm_num)
    clear h hc
    interval_cases c <;> first
      | exact absurd t1 (by decide) | exact absurd t2 (by decide) | exact absurd t3 (by decide)
      | exact absurd t4 (by decide) | exact absurd t5 (by decide) | exact absurd t6 (by decide)
      | exact absurd t7 (by decide) | exact absurd t8 (by decide) | exact absurd rfl h21
      | exact absurd rfl h119
  · intro hc p q hpq h7
    obtain ⟨hp, hq, hlt, -⟩ := hpq
    exact coprime_210 p q c hp hq h7 (by omega) hc
