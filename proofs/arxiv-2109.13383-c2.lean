import OMAStatements.S_arxiv_2109_13383_c2
import Mathlib

namespace W01X

open OMA.S_arxiv_2109_13383_c2

def P (n : ℕ) : ℕ := ∏ j ∈ Finset.range n, syl j

lemma syl_eq (n : ℕ) : syl n = P n + 1 := by
  induction n with
  | zero => simp [syl, P]
  | succ m ih =>
    simp only [syl, P, Finset.prod_range_succ] at *
    rw [ih]; simp; ring

lemma P_pos (n : ℕ) : 1 ≤ P n := by
  unfold P
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => by
    have := syl_eq j; omega)

lemma syl_ge (n : ℕ) (hn : 1 ≤ n) : 2 ^ (2 ^ (n - 1)) + 1 ≤ syl n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [syl]
    · have h := ih hm
      have e : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [e, pow_succ, pow_mul, sq]
      simp only [syl]
      set x := 2 ^ 2 ^ (m - 1)
      have : x * x ≤ syl m * (syl m - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega

lemma dvdP (n j : ℕ) (hj : j < n) : syl j ∣ P n :=
  Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)

lemma deg_eq (n : ℕ) : deg n = (2 * P n - 1) * P n := by
  unfold deg; rw [syl_eq]; have := P_pos n; congr 1

lemma sum_inv (n : ℕ) : ∑ j ∈ Finset.range n, (1 : ℚ) / syl j = 1 - 1 / (P n : ℚ) := by
  induction n with
  | zero => simp [P]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hP : (P (m + 1) : ℚ) = P m * syl m := by
      simp [P, Finset.prod_range_succ]
    have hs : (syl m : ℚ) = P m + 1 := by rw [syl_eq]; push_cast; ring
    have h1 : (0 : ℚ) < P m := by exact_mod_cast P_pos m
    rw [hP, hs]; field_simp; ring

end W01X

open OMA.S_arxiv_2109_13383_c2 W01X in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13383_c2.main := by
  intro n hn
  have hPn := P_pos n
  have hs := syl_eq n
  have hdiv : ∀ j < n, syl j ∣ deg n := fun j hj => by
    rw [deg_eq]; exact Dvd.dvd.mul_left (dvdP n j hj) _
  have hsj : ∀ j, (0 : ℚ) < syl j := fun j => by
    have := syl_eq j; exact_mod_cast (show 0 < syl j by omega)
  have hwq : ∀ j < n, ((deg n / syl j : ℕ) : ℚ) = (deg n : ℚ) / syl j := fun j hj =>
    Nat.cast_div (hdiv j hj) (ne_of_gt (hsj j))
  have hdq : (deg n : ℚ) = (2 * P n - 1) * P n := by
    rw [deg_eq]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * P n)]; ring
  have hsq : (syl n : ℚ) = P n + 1 := by rw [hs]; push_cast; ring
  have hPq : (1 : ℚ) ≤ P n := by exact_mod_cast hPn
  have hsplit : ∀ f : ℕ → ℚ, ∑ j ∈ Finset.range (n + 2), f j =
      (∑ j ∈ Finset.range n, f j) + f n + f (n + 1) := fun f => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hsplitp : ∀ f : ℕ → ℚ, ∏ j ∈ Finset.range (n + 2), f j =
      (∏ j ∈ Finset.range n, f j) * f n * f (n + 1) := fun f => by
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
  have wlt : ∀ j < n, ((wt n j : ℕ) : ℚ) = (deg n : ℚ) / syl j := fun j hj => by
    simp [wt, hj, hwq j hj]
  have wn : ((wt n n : ℕ) : ℚ) = P n := by
    simp only [wt, lt_irrefl, if_false, if_true]; rw [Nat.cast_sub (by omega), hsq]; simp
  have wn1 : ((wt n (n + 1) : ℕ) : ℚ) = P n - 1 := by
    simp only [wt, show ¬ (n + 1 < n) by omega, show ¬ (n + 1 = n) by omega, if_false]
    rw [Nat.cast_sub (by omega), hsq]; push_cast; ring
  have hvol : vol n = 1 / ((deg n : ℚ) ^ (n - 1) * ((P n : ℚ) - 1)) := by
    have hprod : ∏ j ∈ Finset.range n, ((wt n j : ℕ) : ℚ) = (deg n : ℚ) ^ n / P n := by
      rw [Finset.prod_congr rfl (fun j hj => wlt j (Finset.mem_range.mp hj)),
        Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      simp [P]
    unfold vol
    rw [hsplitp, hprod, wn, wn1]
    have hd0 : (0 : ℚ) < deg n := by rw [hdq]; nlinarith
    have hdn : (deg n : ℚ) ^ n = deg n ^ (n - 1) * deg n := by
      rw [← pow_succ]; congr 1; omega
    rw [hdn]
    have hP0 : (P n : ℚ) ≠ 0 := by positivity
    rcases eq_or_lt_of_le hPq with h | h
    · rw [← h]; simp
    · have : (P n : ℚ) - 1 ≠ 0 := by linarith
      field_simp
  have e1 : (2 * (syl n : ℚ) - 3) ^ (n - 1) * ((syl n : ℚ) - 1) ^ (n - 1) =
      (deg n : ℚ) ^ (n - 1) := by
    rw [← mul_pow, hdq, hsq]; ring_nf
  have e2 : (syl n : ℚ) - 2 = P n - 1 := by rw [hsq]; ring
  refine ⟨hdiv, ?_, ?_, ?_⟩
  · have : ((∑ j ∈ Finset.range (n + 2), wt n j : ℕ) : ℚ) = (deg n : ℚ) := by
      push_cast
      rw [hsplit, wn, wn1, Finset.sum_congr rfl (fun j hj => wlt j (Finset.mem_range.mp hj))]
      have : ∑ j ∈ Finset.range n, (deg n : ℚ) / syl j =
          (deg n : ℚ) * ∑ j ∈ Finset.range n, (1 : ℚ) / syl j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have hP0 : (P n : ℚ) ≠ 0 := by positivity
      rw [this, sum_inv, hdq]; field_simp; ring
    exact_mod_cast this
  · rw [hvol, e1, e2]
  · intro h2
    have hge := syl_ge n hn
    have hP3 : 2 ^ (2 ^ (n - 1)) ≤ P n := by omega
    have hD : 2 ^ (2 ^ n) ≤ deg n := by
      rw [deg_eq]
      have e : 2 ^ (2 ^ n) = 2 ^ (2 ^ (n - 1)) * 2 ^ (2 ^ (n - 1)) := by
        rw [← pow_add, ← two_mul, ← pow_succ']; congr 2; omega
      rw [e]; exact Nat.mul_le_mul (by omega) hP3
    have hD1 : 1 ≤ deg n := le_trans Nat.one_le_two_pow hD
    have hDn : deg n ≤ deg n ^ (n - 1) := by
      calc deg n = deg n ^ 1 := (pow_one _).symm
        _ ≤ deg n ^ (n - 1) := Nat.pow_le_pow_right hD1 (by omega)
    have h4 : 4 ≤ 2 ^ (2 ^ (n - 1)) := by
      calc 4 = 2 ^ (2 ^ 1) := by norm_num
        _ ≤ 2 ^ (2 ^ (n - 1)) := Nat.pow_le_pow_right (by norm_num)
            (Nat.pow_le_pow_right (by norm_num) (by omega))
    have key : 2 ^ (2 ^ n) < deg n ^ (n - 1) * (P n - 1) := by
      calc 2 ^ (2 ^ n) < deg n ^ (n - 1) * 2 := by omega
        _ ≤ deg n ^ (n - 1) * (P n - 1) := Nat.mul_le_mul_left _ (by omega)
    have keyq : (2 : ℚ) ^ (2 ^ n) < (deg n : ℚ) ^ (n - 1) * ((P n : ℚ) - 1) := by
      have := (Nat.cast_lt (α := ℚ)).mpr key
      push_cast [Nat.cast_sub (show 1 ≤ P n by omega)] at this; exact this
    rw [hvol]
    exact one_div_lt_one_div_of_lt (by positivity) keyq
