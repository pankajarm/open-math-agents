import OMAStatements.S_oeis_a273798_c2
import Mathlib

namespace OMA.P273798c2

open OMA.S_oeis_a273798_c2

private theorem fact_two (m q : ℕ) (hq0 : q ≠ 0) (hq : ¬ 2 ∣ q) :
    (2 ^ m * q).factorization 2 = m := by
  rw [Nat.factorization_mul (by positivity) hq0]
  simp [Nat.Prime.factorization Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hq]

private theorem oddPart_eq (m q : ℕ) (hq0 : q ≠ 0) (hq : ¬ 2 ∣ q) :
    oddPart (2 ^ m * q) = q := by
  unfold oddPart
  rw [fact_two m q hq0 hq]
  exact Nat.mul_div_cancel_left q (by positivity)

private theorem decomp (x : ℕ) (hx : 1 ≤ x) :
    x = 2 ^ x.factorization 2 * oddPart x ∧ ¬ 2 ∣ oddPart x ∧ oddPart x ≠ 0 := by
  have hx0 : x ≠ 0 := by omega
  refine ⟨(Nat.ordProj_mul_ordCompl_eq_self x 2).symm,
    Nat.not_dvd_ordCompl Nat.prime_two hx0, ?_⟩
  have := Nat.ordCompl_pos (n := x) 2 hx0
  unfold oddPart
  omega

private theorem clause1 (k : ℕ) (hk : 1 ≤ k) :
    InA116882 k ↔ oddPart k ≤ 2 ^ k.factorization 2 := by
  obtain ⟨hdec, -, hq0⟩ := decomp k hk
  constructor
  · rintro ⟨-, h⟩
    have h2 : oddPart k ^ 2 ≤ 2 ^ k.factorization 2 * oddPart k := by
      rw [← hdec]
      exact h
    have hpow : oddPart k * oddPart k ≤ 2 ^ k.factorization 2 * oddPart k := by
      calc oddPart k * oddPart k = oddPart k ^ 2 := by ring
        _ ≤ 2 ^ k.factorization 2 * oddPart k := h2
    exact Nat.le_of_mul_le_mul_right hpow (Nat.pos_of_ne_zero hq0)
  · intro h
    refine ⟨hk, ?_⟩
    calc oddPart k ^ 2 = oddPart k * oddPart k := by ring
      _ ≤ 2 ^ k.factorization 2 * oddPart k := Nat.mul_le_mul_right _ h
      _ = k := hdec.symm

private theorem clause2 (x : ℕ) (hx : 1 ≤ x) :
    InA273798 x ↔
      ((oddPart x).Prime ∧ oddPart x < 2 ^ x.factorization 2) ∨
        (oddPart x = 1 ∧ 3 ≤ x.factorization 2) := by
  obtain ⟨hdec, hodd, hq0⟩ := decomp x hx
  constructor
  · rintro ⟨m, p, hp, hlt, rfl⟩
    rcases hp.eq_two_or_odd' with rfl | hp2
    · have hm : 2 ≤ m := by
        by_contra hc
        have : 2 ^ m ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
        simp at this
        omega
      have e : 2 ^ m * 2 = 2 ^ (m + 1) * 1 := by ring
      rw [e]
      exact .inr ⟨oddPart_eq (m + 1) 1 (by omega) (by omega),
        by rw [fact_two (m + 1) 1 (by omega) (by omega)]; omega⟩
    · have hnd : ¬ 2 ∣ p := by
        rw [Nat.odd_iff] at hp2
        omega
      refine .inl ⟨?_, ?_⟩
      · rw [oddPart_eq m p hp.pos.ne' hnd]
        exact hp
      · rw [oddPart_eq m p hp.pos.ne' hnd, fact_two m p hp.pos.ne' hnd]
        exact hlt
  · rintro (⟨hq, hlt⟩ | ⟨h1, h3⟩)
    · exact ⟨x.factorization 2, oddPart x, hq, hlt, hdec⟩
    · refine ⟨x.factorization 2 - 1, 2, Nat.prime_two, ?_, ?_⟩
      · have : 2 ^ 2 ≤ 2 ^ (x.factorization 2 - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        simp at this
        omega
      · have hv : x.factorization 2 - 1 + 1 = x.factorization 2 := by omega
        calc x = 2 ^ x.factorization 2 * oddPart x := hdec
          _ = 2 ^ (x.factorization 2 - 1 + 1) * 1 := by rw [hv, h1]
          _ = 2 ^ (x.factorization 2 - 1) * 2 := by rw [pow_succ]; ring

private theorem clause3 (j : ℕ) : InA116882 (144 * 2 ^ j) ∧ ¬ InA273798 (144 * 2 ^ j) := by
  have e : 144 * 2 ^ j = 2 ^ (j + 4) * 9 := by
    rw [pow_add]
    ring
  have hq : oddPart (144 * 2 ^ j) = 9 := by rw [e]; exact oddPart_eq (j + 4) 9 (by omega) (by omega)
  have hv : (144 * 2 ^ j).factorization 2 = j + 4 := by
    rw [e]; exact fact_two (j + 4) 9 (by omega) (by omega)
  have hpos : 1 ≤ 144 * 2 ^ j := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h16 : (16 : ℕ) ≤ 2 ^ (j + 4) := by
    calc (16 : ℕ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (j + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · rw [clause1 _ hpos, hq, hv]
    omega
  · rw [clause2 _ hpos, hq, hv]
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact absurd h (by norm_num)
    · omega

end OMA.P273798c2

open OMA.S_oeis_a273798_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273798_c2.main :=
  ⟨OMA.P273798c2.clause1, OMA.P273798c2.clause2, OMA.P273798c2.clause3⟩
