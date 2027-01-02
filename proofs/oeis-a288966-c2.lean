import OMAStatements.S_oeis_a288966_c2
import Mathlib

-- Edition of oeis-a288966. The namespace OMA.P288966c2 holds the merged parent proof
-- proofs/oeis-a288966.lean, with its theorems Z and J unchanged and its final theorem turned into
-- parent_main; the lemmas factors and exhibits add the factorization the entry's comments describe.

open OMA.S_oeis_a288966_c2

namespace OMA.P288966c2

theorem Z {n i : ℕ} {p q : ℤ} (hn : 1 < n) (hp : 1 ≤ p) (hq : 1 ≤ q) (h : n < (p + 1) * (q + 1)) (h1 : p + 1 ≤ n.minFac) (h2 : p + n - q = i) : ((p + 1) * q = n ↔ i + 1 = n + n.minFac - n / n.minFac) ∧ ((p + 1) * q < n → p + 1 < n.minFac) := by
  have ⟨c, hc⟩ := n.minFac_dvd
  have := (Nat.minFac_prime hn.ne').two_le
  have := Nat.div_le_self n n.minFac
  have e : n / n.minFac = c := Nat.div_eq_of_eq_mul_right (by omega) hc
  zify at hc
  have a : (c : ℤ) < q + 1 := by
    apply lt_of_mul_lt_mul_left (a := (n.minFac : ℤ)) <;> nlinarith
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · have := Nat.minFac_le_of_dvd (m := (p + 1).toNat) (n := n) (by omega) (by zify; rw [Int.toNat_of_nonneg (by omega), ← h]; simp)
    have b : p + 1 = n.minFac := by omega
    have : q = c := by
      apply mul_left_cancel₀ (a := p + 1) <;> grind
    omega
  · have : q = c := by omega
    have : p + 1 = n.minFac := by omega
    grind
  · by_contra
    have : p + 1 = n.minFac := by omega
    have : q < c := by
      apply lt_of_mul_lt_mul_left (a := (n.minFac : ℤ)) <;> grind
    omega
theorem J {n : ℕ} (hn : 1 < n) (i : ℕ) : i + 3 ≤ n + n.minFac - n / n.minFac → ∃ x p q : ℤ, run n (i + 1) = some (x, n - (p + 1) * q, p, q) ∧ 1 ≤ p ∧ 1 ≤ q ∧ n < (p + 1) * (q + 1) ∧ p + 1 ≤ n.minFac ∧ p + n - q = (i + 2 : ℕ) := by
  have := (Nat.minFac_prime hn.ne').two_le
  have := n.minFac_le (by omega)
  induction i with
  | zero => exact fun _ => ⟨0, 1, n - 1, by simp [run, body]; grind, by grind⟩
  | succ i ih =>
    intro h
    obtain ⟨x, p, q, h1, h2, h3, h4, h5, h6⟩ := ih (by omega)
    have ⟨a, b⟩ := Z hn h2 h3 h4 h5 h6
    rw [run, h1]
    simp only [body]
    split_ifs
    · have : 1 < q := by nlinarith
      exact ⟨n - (p + 1) * q + q, p, q - 1, by grind, by grind⟩
    · have := b (by omega)
      exact ⟨n - (p + 1) * q - (p + 1), p + 1, q, by grind, by grind⟩
    all_goals omega
theorem parent_main : ∀ n : ℕ, 1 < n → a n = n + Nat.minFac n - n / Nat.minFac n - 1 := by
  intro n hn
  have := (Nat.minFac_prime hn.ne').two_le
  have := Nat.div_le_div_left this two_pos (a := n)
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨x, p, q, h1, h2, h3, h4, h5, h6⟩ := J hn (n + n.minFac - n / n.minFac - 3) (by omega)
    have := Z hn h2 h3 h4 h5 h6
    refine ⟨by omega, _, by convert h1 using 2; omega, ?_⟩
    grind [body]
  · rintro (_ | _ | i) ⟨h, s, h1, h2⟩
    · grind
    · simp_all [run, body]
      grind
    by_contra
    obtain ⟨x, p, q, h1, h2, h3, h4, h5, h6⟩ := J hn i (by omega)
    have := Z hn h2 h3 h4 h5 h6
    grind [body]

/-- From a factorization found by the loop, the first factor is the least prime factor. -/
lemma factors {n : ℕ} {p q : ℤ} (hn : 1 < n) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h5 : p + 1 ≤ (n.minFac : ℤ)) (h : (p + 1) * q = (n : ℤ)) :
    p + 1 = (n.minFac : ℤ) ∧ q = ((n / n.minFac : ℕ) : ℤ) := by
  have h2 := (Nat.minFac_prime hn.ne').two_le
  obtain ⟨c, hc⟩ := n.minFac_dvd
  have e : n / n.minFac = c := Nat.div_eq_of_eq_mul_right (by omega) hc
  have hmul : ((p + 1).toNat : ℤ) * ((q.toNat : ℤ)) = (n : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    exact h
  have hdvd : (p + 1).toNat ∣ n := ⟨q.toNat, by exact_mod_cast hmul.symm⟩
  have hle := Nat.minFac_le_of_dvd (m := (p + 1).toNat) (by omega) hdvd
  have hb : p + 1 = (n.minFac : ℤ) := by omega
  refine ⟨hb, ?_⟩
  rw [e]
  have hcz : (n : ℤ) = (n.minFac : ℤ) * (c : ℤ) := by exact_mod_cast hc
  have hq2 : (p + 1) * q = (p + 1) * (c : ℤ) := by
    rw [h, hb]
    exact hcz
  exact mul_left_cancel₀ (show p + 1 ≠ 0 by omega) hq2

/-- Rousseau's comment: at the pass where the loop breaks it exhibits the factorization of n whose
first factor is the least prime divisor. -/
lemma exhibits : ∀ n : ℕ, 1 < n → ∃ x y p q : ℤ,
    run n (a n - 1) = some (x, y, p, q) ∧ body (x, y, p, q) = none ∧
      p + 1 = (Nat.minFac n : ℤ) ∧ q = ((n / Nat.minFac n : ℕ) : ℤ) ∧
        (p + 1) * q = (n : ℤ) := by
  intro n hn
  have hpm := parent_main n hn
  have h2 := (Nat.minFac_prime hn.ne').two_le
  have hdd := Nat.div_le_div_left h2 two_pos (a := n)
  obtain ⟨x, p, q, h1, hp, hq, h4, h5, h6⟩ := J hn (n + n.minFac - n / n.minFac - 3) (by omega)
  have hZ := Z hn hp hq h4 h5 h6
  have heq : (p + 1) * q = (n : ℤ) := (hZ.1).2 (by omega)
  obtain ⟨hb, hc⟩ := factors hn hp hq h5 heq
  refine ⟨x, (n : ℤ) - (p + 1) * q, p, q, ?_, ?_, hb, hc, heq⟩
  · rw [hpm]
    convert h1 using 2
    omega
  · grind [body]

end OMA.P288966c2

open OMA.P288966c2 OMA.S_oeis_a288966_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a288966_c2.main :=
  ⟨parent_main, exhibits⟩
