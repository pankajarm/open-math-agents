import OMAStatements.S_oeis_a045797_c2
import Mathlib

/-!
Proof of the A045797 edition.
(i) is the merged parent proof (credited on lefttosolve.com to @Masterlincs, PR #13560 of
lefttosolve2/open-math-agents), copied verbatim as `OMA.A045797Proof.parent_main`; only its
statement line names the edition's `main` conjunct (i) instead of `type_of% @OMA.S_oeis_a045797.main`.
(ii) is this edition's own argument, in `OMA.A045797c2Claim`: the first five terms by counting,
then a coefficient comparison that uses (i) (`parent_main`) for the coefficients n ≥ 6.
-/

open OMA.S_oeis_a045797_c2 in
theorem OMA.A045797Proof.parent_main : ∀ n : ℕ, 6 ≤ n →
    (a n : ℤ) = a (n - 1) + a (n - 4) - a (n - 5) := by
  let : DecidablePred evenish := fun k => inferInstanceAs (Decidable (_ ∧ _))
  have per (q k : ℕ) : evenish (20 * q + k) ↔ evenish k := by
    unfold evenish
    rw [show 20 * q + k = k + 2 * q * 10 by ring, Nat.coprime_add_mul_right_left,
      show (k + 2 * q * 10) / 10 % 10 % 2 = k / 10 % 10 % 2 by omega]
  have hi : (Set.ofPred evenish).Infinite :=
    Set.infinite_of_forall_exists_gt fun a => ⟨20 * a + 1, (per a 1).2 (by decide), by omega⟩
  let f := Nat.nth evenish
  have key (m : ℕ) : f (m + 4) = f m + 20 := by
    dsimp [f]
    rw [show Nat.nth evenish m + 20 = 20 * 1 + Nat.nth evenish m by ring,
      ← Nat.nth_count ((per 1 _).2 (Nat.nth_mem_of_infinite hi m)), Nat.count_add]
    simp only [per, Nat.count_nth_of_infinite hi, show Nat.count evenish (20 * 1) = 4 by decide]
    ring_nf
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change (f (m + 1 + 4) : ℤ) = f (m + 4) + f (m + 1) - f m
  rw [key, key]
  push_cast
  ring

namespace OMA.A045797c2Claim

open OMA.S_oeis_a045797_c2 PowerSeries

instance : DecidablePred evenish := fun k => inferInstanceAs (Decidable (_ ∧ _))

theorem first_terms : a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 7 ∧ a 4 = 9 ∧ a 5 = 21 := by
  have h1 : Nat.nth evenish 0 = 1 := by
    rw [show (0 : ℕ) = Nat.count evenish 1 by decide]; exact Nat.nth_count (by decide)
  have h2 : Nat.nth evenish 1 = 3 := by
    rw [show (1 : ℕ) = Nat.count evenish 3 by decide]; exact Nat.nth_count (by decide)
  have h3 : Nat.nth evenish 2 = 7 := by
    rw [show (2 : ℕ) = Nat.count evenish 7 by decide]; exact Nat.nth_count (by decide)
  have h4 : Nat.nth evenish 3 = 9 := by
    rw [show (3 : ℕ) = Nat.count evenish 9 by decide]; exact Nat.nth_count (by decide)
  have h5 : Nat.nth evenish 4 = 21 := by
    rw [show (4 : ℕ) = Nat.count evenish 21 by decide]; exact Nat.nth_count (by decide)
  exact ⟨h1, h2, h3, h4, h5⟩

theorem gf :
    (1 - X) ^ 2 * (1 + X) * (1 + X ^ 2) *
        PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
      X * (1 + 2 * X + 4 * X ^ 2 + 2 * X ^ 3 + 11 * X ^ 4) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := first_terms
  set S := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  have hD : (1 - X) ^ 2 * (1 + X) * (1 + X ^ 2) * S =
      S - X ^ 1 * S - X ^ 4 * S + X ^ 5 * S := by ring
  have hN : (X : ℚ⟦X⟧) * (1 + 2 * X + 4 * X ^ 2 + 2 * X ^ 3 + 11 * X ^ 4) =
      X ^ 1 + 2 * X ^ 2 + 4 * X ^ 3 + 2 * X ^ 4 + 11 * X ^ 5 := by ring
  rw [hD, hN]
  ext n
  simp only [map_add, map_sub, coeff_X_pow_mul', coeff_mk, S, coeff_X_pow,
    ← map_ofNat C, coeff_C_mul]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · interval_cases n <;> simp [h1, h2, h3, h4, h5] <;> norm_num
  · have hr := OMA.A045797Proof.parent_main n hn
    have hr' : (a n : ℚ) = a (n - 1) + a (n - 4) - a (n - 5) := by exact_mod_cast hr
    simp only [show n ≠ 0 by omega, show n - 1 ≠ 0 by omega, show n - 4 ≠ 0 by omega,
      show n - 5 ≠ 0 by omega, show 1 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega,
      show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
      show n ≠ 5 by omega, if_true, if_false]
    linarith

end OMA.A045797c2Claim

open OMA.S_oeis_a045797_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a045797_c2.main :=
  ⟨OMA.A045797Proof.parent_main, OMA.A045797c2Claim.gf⟩
