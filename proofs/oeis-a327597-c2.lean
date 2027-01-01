import OMAStatements.S_oeis_a327597_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_oeis_a327597_c2

private lemma product (n : Nat) : cancel n * term (n+2) = top n := by
  rw [term]
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

private lemma positive (n : Nat) : 0 < top n := by unfold top; omega

private lemma adjacent (n : Nat) : 2 ∣ term n ∨ 2 ∣ term (n+1) := by
  induction n with
  | zero => exact Or.inr (by decide)
  | succ n ih =>
    by_cases h : 2 ∣ term (n+1)
    · exact Or.inl h
    have a := ih.resolve_right h
    have f : ¬2 ∣ cancel n := fun hc => h (Nat.dvd_trans hc (Nat.gcd_dvd_right _ _))
    have u : top n % 2 = 0 := by unfold top; omega
    have c : cancel n % 2 = 1 := by omega
    rw [← product n,Nat.mul_mod,c,Nat.one_mul,Nat.mod_mod] at u
    exact Or.inr (Nat.dvd_of_mod_eq_zero u)

private lemma cut (n : Nat) (odd : ¬2 ∣ term n) : 2 ∣ cancel n := by
  have b := (adjacent n).resolve_left odd
  exact Nat.dvd_gcd (by unfold top; omega) b

private lemma hit (n : Nat) :
    2 ∣ cancel n ∨ 2 ∣ cancel (n+1) ∨ 2 ∣ cancel (n+2) := by
  by_cases h : 2 ∣ term n
  · by_cases k : 2 ∣ term (n+1)
    · have odd : ¬2 ∣ term (n+2) := by
        intro j
        have d : 2 ∣ top n := by rw [← product]; exact Nat.dvd_mul_left_of_dvd j _
        unfold top at d
        omega
      exact Or.inr (Or.inr (cut _ odd))
    · exact Or.inr (Or.inl (cut _ k))
  · exact Or.inl (cut _ h)

private lemma lower (n : Nat) : 0 < cancel n :=
  Nat.gcd_pos_of_pos_left _ (positive n)

private lemma bound (n k : Nat) (h : k ≤ cancel n) :
    (k : ℝ) * reduction n ≤ 1 := by
  have mul : k * term (n+2) ≤ top n := by
    exact (Nat.mul_le_mul_right _ h).trans_eq (product n)
  have cast : (k : ℝ) * (term (n+2) : ℝ) ≤ (top n : ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr mul
  rw [reduction, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (positive n)), one_mul]
  exact cast

private lemma whole (n : Nat) : reduction n ≤ 1 := by
  simpa using bound n 1 (lower n)

private lemma half (n : Nat) (h : 2 ∣ cancel n) : 2 * reduction n ≤ 1 := by
  simpa using bound n 2 (Nat.le_of_dvd (lower n) h)

private lemma triple (n : Nat) :
    6 * (reduction n + reduction (n+1) + reduction (n+2)) ≤ 15 := by
  have u := whole n
  have v := whole (n+1)
  have w := whole (n+2)
  rcases hit n with h|h|h <;> linarith [half _ h]

private lemma initial (n : Nat) : 6 * total n ≤ 5 * (n : ℝ) := by
  have first : 2 * reduction 0 ≤ 1 := half 0 (by decide)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [total]
    | 1 => rw [total,total]; norm_num; linarith
    | 2 => rw [total,total,total]; norm_num; linarith [whole 1]
    | m+3 =>
      have small := ih m (by omega)
      rw [total,total,total,Nat.cast_add]
      norm_num
      linarith [triple m]

theorem OMA.solution : type_of% @OMA.S_oeis_a327597_c2.main := by
  refine ⟨hit,?_⟩
  intro n hn
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
  linarith [initial n]
