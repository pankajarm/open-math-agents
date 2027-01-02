import OMAStatements.S_oeis_a045798_c2

/-!
# Proof of `oeis-a045798-c2`

Proves Barker's linear recurrence, Robert Israel's shift identity `a(n + 4) = a(n) + 20`,
the explicit residue-class formula `a(4q + 1..4q + 4) = 20q + {11, 13, 17, 19}`, and Barker's
rational generating function identity for the oddish numbers `A045798`.

Credit: `@pankajarm`; extending `oeis-a045798` by `@caa1982` (statement, PR 9580),
`@treybeathard-jpg` (first proof, PR 10739), `@b-ionut-r` (PR 31184), `@dreadloop` (PR 276803),
and `@isavita` (PR 421521).
-/

open OMA.S_oeis_a045798_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a045798_c2.main := by
  let : DecidablePred oddish := fun k => inferInstanceAs (Decidable (_ ∧ _))
  have per (q k : ℕ) : oddish (20 * q + k) ↔ oddish k := by
    unfold oddish
    rw [show 20 * q + k = k + 2 * q * 10 by ring, Nat.coprime_add_mul_right_left,
      show (k + 2 * q * 10) / 10 % 10 % 2 = k / 10 % 10 % 2 by omega]
  have hi : (Set.ofPred oddish).Infinite :=
    Set.infinite_of_forall_exists_gt fun m => ⟨20 * m + 11, (per m 11).2 (by decide), by omega⟩
  have key (m : ℕ) : Nat.nth oddish (m + 4) = 20 * 1 + Nat.nth oddish m := by
    rw [← Nat.nth_count ((per 1 _).2 (Nat.nth_mem_of_infinite hi m)), Nat.count_add]
    simp only [per, Nat.count_nth_of_infinite hi, show Nat.count oddish (20 * 1) = 4 by decide]
    ring_nf
  have h0 : Nat.nth oddish 0 = 11 := by
    rw [← show Nat.count oddish 11 = 0 by decide]
    exact Nat.nth_count (by decide)
  have h1 : Nat.nth oddish 1 = 13 := by
    rw [← show Nat.count oddish 13 = 1 by decide]
    exact Nat.nth_count (by decide)
  have h2 : Nat.nth oddish 2 = 17 := by
    rw [← show Nat.count oddish 17 = 2 by decide]
    exact Nat.nth_count (by decide)
  have h3 : Nat.nth oddish 3 = 19 := by
    rw [← show Nat.count oddish 19 = 3 by decide]
    exact Nat.nth_count (by decide)
  have hblock (q : ℕ) :
      Nat.nth oddish (4 * q) = 20 * q + 11 ∧
      Nat.nth oddish (4 * q + 1) = 20 * q + 13 ∧
      Nat.nth oddish (4 * q + 2) = 20 * q + 17 ∧
      Nat.nth oddish (4 * q + 3) = 20 * q + 19 := by
    induction q with
    | zero => exact ⟨h0, h1, h2, h3⟩
    | succ q ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 4 * (q + 1) = 4 * q + 4 by omega, key, ih.1]; omega
      · rw [show 4 * (q + 1) + 1 = (4 * q + 1) + 4 by omega, key, ih.2.1]; omega
      · rw [show 4 * (q + 1) + 2 = (4 * q + 2) + 4 by omega, key, ih.2.2.1]; omega
      · rw [show 4 * (q + 1) + 3 = (4 * q + 3) + 4 by omega, key, ih.2.2.2]; omega
  have hrec : ∀ n : ℕ, 6 ≤ n → (a n : ℤ) = a (n - 1) + a (n - 4) - a (n - 5) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simp (disch := omega) [a, key]
    ring
  have hshift : ∀ n : ℕ, 1 ≤ n → a (n + 4) = a n + 20 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [a, key]; omega
  have hclosed : ∀ q : ℕ,
      a (4 * q + 1) = 20 * q + 11 ∧
      a (4 * q + 2) = 20 * q + 13 ∧
      a (4 * q + 3) = 20 * q + 17 ∧
      a (4 * q + 4) = 20 * q + 19 := by
    intro q
    simpa [a] using hblock q
  have hgf :
      ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2)) * gf =
        PowerSeries.X *
          (11 + 2 * PowerSeries.X + 4 * PowerSeries.X ^ 2 +
            2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) := by
    have hL :
        ((1 - PowerSeries.X : PowerSeries ℤ) ^ 2 * (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2)) * gf =
          gf - PowerSeries.X ^ 1 * gf - PowerSeries.X ^ 4 * gf + PowerSeries.X ^ 5 * gf := by
      ring
    have hR :
        PowerSeries.X *
          (11 + 2 * PowerSeries.X + 4 * PowerSeries.X ^ 2 +
            2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 : PowerSeries ℤ) =
          PowerSeries.C 11 * PowerSeries.X ^ 1 + PowerSeries.C 2 * PowerSeries.X ^ 2 +
            PowerSeries.C 4 * PowerSeries.X ^ 3 + PowerSeries.C 2 * PowerSeries.X ^ 4 +
            PowerSeries.X ^ 5 := by
      simp only [map_ofNat]; ring
    rw [hL, hR]
    have ha1 : a 1 = 11 := (hclosed 0).1
    have ha2 : a 2 = 13 := (hclosed 0).2.1
    have ha3 : a 3 = 17 := (hclosed 0).2.2.1
    have ha4 : a 4 = 19 := (hclosed 0).2.2.2
    have ha5 : a 5 = 31 := (hclosed 1).1
    have hcoeff (k : ℕ) : PowerSeries.coeff k gf = if k = 0 then 0 else (a k : ℤ) :=
      PowerSeries.coeff_mk k _
    ext n
    simp only [map_add, map_sub, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hcoeff]
    match n with
    | 0 => simp
    | 1 => simp [ha1]
    | 2 => simp [ha1, ha2]
    | 3 => simp [ha2, ha3]
    | 4 => simp [ha3, ha4]
    | 5 => simp [ha1, ha4, ha5]
    | n + 6 =>
      have h6 := hrec (n + 6) (by omega)
      have c1 : 1 ≤ n + 6 := by omega
      have c4 : 4 ≤ n + 6 := by omega
      have c5 : 5 ≤ n + 6 := by omega
      have ne0 : n + 6 ≠ 0 := by omega
      have ne1 : n + 6 ≠ 1 := by omega
      have ne2 : n + 6 ≠ 2 := by omega
      have ne3 : n + 6 ≠ 3 := by omega
      have ne4 : n + 6 ≠ 4 := by omega
      have ne5 : n + 6 ≠ 5 := by omega
      have s1 : n + 6 - 1 ≠ 0 := by omega
      have s4 : n + 6 - 4 ≠ 0 := by omega
      have s5 : n + 6 - 5 ≠ 0 := by omega
      simp only [c1, c4, c5, ne0, ne1, ne2, ne3, ne4, ne5, s1, s4, s5,
        ↓reduceIte, mul_zero, add_zero]
      omega
  exact ⟨hrec, hshift, hclosed, hgf⟩
