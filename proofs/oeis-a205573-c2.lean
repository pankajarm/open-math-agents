import OMAStatements.S_oeis_a205573_c2
import Mathlib

namespace A205573c2Aux

-- The walk lemmas W, W_zero, f, f_succ, W_f, B_mul, pow_entry and part1 below are copied from
-- the proof of oeis-a205573 now merged upstream (thatoneguy006, site receipt 116209; first proof by
-- cole-dexter, pull request 75739). They prove Conjecture 1, the earlier edition's claim.
open OMA.S_oeis_a205573_c2

/-- Walks on the half line with a loop at 0. -/
def W : ℕ → ℕ → ℕ → ℕ
  | 0, i, j => if i = j then 1 else 0
  | k + 1, i, j => (if i = 0 then W k 0 j else W k (i - 1) j) + W k (i + 1) j

lemma W_zero (k i j : ℕ) (h : k + j < i) : W k i j = 0 := by
  induction k generalizing i with
  | zero => simp [W]; omega
  | succ k ih =>
    rw [W]
    rw [if_neg (by omega), ih (i - 1) (by omega), ih (i + 1) (by omega)]

def f (k i : ℕ) : ℕ := if i ≤ k then Nat.choose k ((k - i) / 2) else 0

lemma f_succ (k i : ℕ) : f (k + 1) i = (if i = 0 then f k 0 else f k (i - 1)) + f k (i + 1) := by
  unfold f
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
    rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp
      rw [if_pos (by omega)]
      rw [show (2 * t + 1) / 2 = t by omega, show (2 * t - 1) / 2 = t - 1 by omega,
        show 2 * t / 2 = t by omega]
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [Nat.choose_succ_succ', add_comm]
    · rw [if_pos (by omega)]
      rw [show (2 * t + 1 + 1) / 2 = t + 1 by omega, show (2 * t + 1 - 1) / 2 = t by omega,
        show (2 * t + 1) / 2 = t by omega, Nat.choose_succ_succ', Nat.choose_symm_half]
  · rw [if_neg hi.ne']
    by_cases h : i + 1 ≤ k
    · obtain ⟨s,hs⟩ : ∃ s, (k+1-i)/2 = s+1 := ⟨(k+1-i)/2-1,by omega⟩
      rw [if_pos (by omega), if_pos (by omega), if_pos h, hs, Nat.choose_succ_succ']
      rw [show (k-(i-1))/2 = s+1 by omega, show (k-(i+1))/2 = s by omega, add_comm]
    · rw [if_neg h, show (k+1-i)/2 = 0 by omega, show (k-(i-1))/2 = 0 by omega]
      simp [show i-1 ≤ k ↔ i ≤ k+1 by omega]

lemma W_f (k : ℕ) : ∀ i, W k i 0 = f k i := by
  induction k with
  | zero =>
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | h <;> simp [W, f]
  | succ k ih =>
    intro i
    simp only [f_succ,W,ih]

lemma B_mul (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) (p q : Fin (n + 1)) :
    (B n * X) p q = (if h : 0 < p.val then X ⟨p.val - 1, by omega⟩ q else 0) +
      (if h : p.val + 1 < n + 1 then X ⟨p.val + 1, h⟩ q else 0) +
      (if p.val = n then X p q else 0) := by
  rw [Matrix.mul_apply]
  have hr : ∀ r : Fin (n + 1), B n p r * X r q =
      (if r.val + 1 = p.val then X r q else 0) + (if p.val + 1 = r.val then X r q else 0) +
      (if r = p ∧ p.val = n then X r q else 0) := by
    intro r
    have := r.isLt
    unfold B
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  simp_rw [hr, Finset.sum_add_distrib]
  congr 1
  congr 1
  all_goals split_ifs with h
  · rw [Fintype.sum_eq_single ⟨p.val - 1, by omega⟩ fun b hb => if_neg fun e => hb (Fin.ext (by simp; omega)), if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun b _ => if_neg (by omega)
  · rw [Fintype.sum_eq_single ⟨p.val + 1, h⟩ fun b hb => if_neg fun e => hb (Fin.ext (by simp; omega)), if_pos rfl]
  · exact Finset.sum_eq_zero fun b _ => if_neg (by have := b.isLt; omega)
  · rw [Fintype.sum_eq_single p fun b hb => if_neg fun e => hb e.1, if_pos ⟨rfl, h⟩]
  · exact Finset.sum_eq_zero fun b _ => if_neg fun e => h e.2

lemma pow_entry (n : ℕ) (k : ℕ) : ∀ p q : Fin (n + 1), k < p.val + q.val + 2 →
    (B n ^ k) p q = W k (n - p.val) (n - q.val) := by
  induction k with
  | zero =>
    intro p q _
    rw [pow_zero, Matrix.one_apply, W]
    have := p.isLt; have := q.isLt
    by_cases h : p = q
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      exact h (Fin.ext (by omega))
  | succ k ih =>
    intro p q hk
    have hp := p.isLt; have hq := q.isLt
    rw [pow_succ', B_mul, W]
    by_cases h0 : 0 < p.val <;> by_cases hpn : p.val = n
    · have z : n - p.val = 0 := by omega
      simp only [dif_pos h0, dif_neg (by omega : ¬ p.val + 1 < n + 1), if_pos hpn, z, if_true,
        add_zero]
      rw [ih _ q (by simp; omega), ih p q (by omega), z, add_comm]
      congr 2
      simp; omega
    · simp only [dif_pos h0, dif_pos (by omega : p.val + 1 < n + 1), if_neg hpn,
        if_neg (by omega : n - p.val ≠ 0), add_zero]
      rw [ih _ q (by simp; omega), ih _ q (by simp; omega)]
      rw [show n - (p.val - 1) = n - p.val + 1 by omega,
        show n - (p.val + 1) = n - p.val - 1 by omega, add_comm]
    · have z : n - p.val = 0 := by omega
      simp only [dif_neg h0, dif_neg (by omega : ¬ p.val + 1 < n + 1), if_pos hpn, z, if_true,
        zero_add]
      rw [ih p q (by omega), z, W_zero k (0 + 1) (n - q.val) (by omega), add_zero]
    · simp only [dif_neg h0, dif_pos (by omega : p.val + 1 < n + 1), if_neg hpn,
        if_neg (by omega : n - p.val ≠ 0), add_zero, zero_add]
      rw [ih _ q (by simp; omega), W_zero k (n - p.val + 1) (n - q.val) (by omega), add_zero]
      congr 1

theorem part1 (n j : ℕ) (h : j ≤ 2 * n + 1) : M n j = Nat.choose j (j / 2) := by
  unfold M
  rw [pow_entry n j _ _ (by simp; omega)]
  simp only [Fin.val_last, Nat.sub_self]
  rw [W_f, f, if_pos (Nat.zero_le _), Nat.sub_zero]


open PowerSeries

section Gen
variable {R : Type*} [CommRing R]

/-- q_0 = q_1 = 1, q_(m+2) = q_(m+1) - X^2 q_m. -/
noncomputable def P : ℕ → R⟦X⟧
  | 0 => 1
  | 1 => 1
  | k + 2 => P (k + 1) - X ^ 2 * P k

/-- The polynomials F[k] of A191314, over any commutative ring. -/
noncomputable def Fr : ℕ → R⟦X⟧
  | 0 => 1
  | 1 => 1 - X
  | k + 2 => Fr (k + 1) - X ^ 2 * Fr k

lemma P_two (k : ℕ) : (P (k + 2) : R⟦X⟧) = P (k + 1) - X ^ 2 * P k := rfl
lemma Fr_two (k : ℕ) : (Fr (k + 2) : R⟦X⟧) = Fr (k + 1) - X ^ 2 * Fr k := rfl

lemma Fr_succ_pair (n : ℕ) : (Fr (n + 1) : R⟦X⟧) = P (n + 1) - X * P n ∧
    (Fr (n + 2) : R⟦X⟧) = P (n + 2) - X * P (n + 1) := by
  induction n with
  | zero =>
    refine ⟨by simp [Fr, P], ?_⟩
    rw [Fr_two, P_two]; simp [Fr, P]; ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [show n + 1 + 2 = (n + 1) + 2 from rfl, Fr_two, ih.1, ih.2, P_two (n + 1), P_two n]
    ring

lemma Fr_succ (n : ℕ) : (Fr (n + 1) : R⟦X⟧) = P (n + 1) - X * P n := (Fr_succ_pair n).1

lemma cas (m : ℕ) : (P (m + 1) : R⟦X⟧) ^ 2 - P m * P (m + 2) = X ^ (2 * (m + 1)) := by
  induction m with
  | zero => rw [P_two]; simp [P]
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 1) + 2 from rfl, P_two (m + 1), P_two m]
    rw [P_two m] at ih
    linear_combination X ^ 2 * ih

lemma constantCoeff_Fr (n : ℕ) : constantCoeff (Fr n : R⟦X⟧) = 1 ∧
    constantCoeff (Fr (n + 1) : R⟦X⟧) = 1 := by
  induction n with
  | zero => simp [Fr]
  | succ n ih => exact ⟨ih.2, by rw [Fr_two]; simp [ih.1, ih.2]⟩

/-- Generating functions of the column `Fin.last n` of the powers of `B n`, entry `i`. -/
noncomputable def U (n i : ℕ) : R⟦X⟧ :=
  mk fun k => if h : i < n + 1 then (((B n ^ k) ⟨i, h⟩ (Fin.last n) : ℕ) : R) else 0

noncomputable def Aw (n i : ℕ) : R⟦X⟧ := if i ≤ n then X ^ (n - i) * P i else 0

noncomputable def Z (n i : ℕ) : R⟦X⟧ := Fr (n + 1) * U n i - Aw n i

lemma U_eq (n i : ℕ) (hi : i ≤ n) : (U n i : R⟦X⟧) = (if i = n then 1 else 0) +
    X * ((if 0 < i then U n (i - 1) else 0) + U n (i + 1) + (if i = n then U n i else 0)) := by
  ext k
  rcases k with _ | k
  · have : (⟨i, by omega⟩ : Fin (n + 1)) = Fin.last n ↔ i = n := by simp [Fin.ext_iff]
    simp only [U, coeff_mk, dif_pos (show i < n + 1 by omega), pow_zero, Matrix.one_apply,
      map_add, coeff_zero_X_mul, add_zero]
    by_cases h : i = n <;> simp [h, Fin.ext_iff]
  · simp only [U, coeff_mk, dif_pos (show i < n + 1 by omega), map_add, coeff_succ_X_mul]
    rw [pow_succ', B_mul]
    by_cases hn : i = n
    · subst hn
      by_cases h0 : 0 < i <;> simp [h0, show i - 1 < i + 1 by omega]
    · have h1 : i + 1 < n + 1 := by omega
      by_cases h0 : 0 < i <;> simp [h0, hn, h1, show i - 1 < n + 1 by omega]

lemma Aw_eq (n i : ℕ) (hi : i ≤ n) : (Aw n i : R⟦X⟧) = (if i = n then Fr (n + 1) else 0) +
    X * ((if 0 < i then Aw n (i - 1) else 0) + Aw n (i + 1) + (if i = n then Aw n i else 0)) := by
  by_cases hn : i = n
  · subst hn
    simp only [Aw, if_pos le_rfl, Nat.sub_self, pow_zero, one_mul, if_true,
      if_neg (show ¬ i + 1 ≤ i by omega), add_zero]
    rcases i with _ | m
    · simp [Fr, P]
    · simp only [if_pos (show 0 < m + 1 by omega), Nat.add_sub_cancel,
        if_pos (show m ≤ m + 1 by omega), show m + 1 - m = 1 by omega]
      rw [Fr_succ (m + 1), P_two]
      ring
  · obtain ⟨r, rfl⟩ : ∃ r, n = i + 1 + r := ⟨n - i - 1, by omega⟩
    simp only [Aw, if_pos hi, if_neg hn, if_pos (show i + 1 ≤ i + 1 + r by omega), add_zero,
      zero_add, show i + 1 + r - (i + 1) = r by omega, show i + 1 + r - i = r + 1 by omega]
    rcases i with _ | m
    · simp [P]; ring
    · simp only [if_pos (show 0 < m + 1 by omega), Nat.add_sub_cancel,
        if_pos (show m ≤ m + 1 + 1 + r by omega), show m + 1 + 1 + r - m = r + 2 by omega]
      rw [P_two m]
      ring

lemma Z_eq (n i : ℕ) (hi : i ≤ n) : (Z n i : R⟦X⟧) =
    X * ((if 0 < i then Z n (i - 1) else 0) + Z n (i + 1) + (if i = n then Z n i else 0)) := by
  have hU := U_eq (R := R) n i hi
  have hA := Aw_eq (R := R) n i hi
  unfold Z
  conv_lhs => rw [hU, hA]
  split_ifs <;> ring

lemma Z_big (n i : ℕ) (hi : n < i) : (Z n i : R⟦X⟧) = 0 := by
  have h1 : (U n i : R⟦X⟧) = 0 := by
    ext k; simp [U, show ¬ i < n + 1 by omega]
  simp [Z, Aw, h1, show ¬ i ≤ n by omega]

lemma Z_zero (n : ℕ) : ∀ k i, coeff k (Z n i : R⟦X⟧) = 0 := by
  intro k
  induction k with
  | zero =>
    intro i
    by_cases hi : i ≤ n
    · rw [Z_eq n i hi, coeff_zero_X_mul]
    · rw [Z_big n i (by omega), map_zero]
  | succ k ih =>
    intro i
    by_cases hi : i ≤ n
    · rw [Z_eq n i hi, coeff_succ_X_mul]
      simp only [map_add]
      split_ifs <;> simp [ih]
    · rw [Z_big n i (by omega), map_zero]

lemma U_last (n : ℕ) : (U n n : R⟦X⟧) = mk fun k => (M n k : R) := by
  ext k
  simp only [U, coeff_mk, dif_pos (Nat.lt_succ_self n)]
  rfl

/-- The shifted row formula (chalu72's result, proved again): G_n * F[n+1] = q_n. -/
lemma core (n : ℕ) : (mk fun k => (M n k : R)) * Fr (n + 1) = P n := by
  have h : (Z n n : R⟦X⟧) = 0 := by ext k; rw [Z_zero, map_zero]
  unfold Z at h
  rw [← U_last, mul_comm]
  simpa [Aw, sub_eq_zero] using h

lemma diff (m : ℕ) : ((mk fun k => (M (m + 1) k : R)) - mk fun k => (M m k : R)) *
    (Fr (m + 1) * Fr (m + 2)) = X ^ (2 * (m + 1)) := by
  have c1 := core (R := R) (m + 1)
  have c0 := core (R := R) m
  have f1 := Fr_succ (R := R) m
  have f2 := Fr_succ (R := R) (m + 1)
  have cs := cas (R := R) m
  linear_combination (Fr (m + 1) : R⟦X⟧) * c1 - (Fr (m + 2) : R⟦X⟧) * c0 +
    (P (m + 1) : R⟦X⟧) * f1 - (P m : R⟦X⟧) * f2 + cs

end Gen

section Links

lemma coeff_sum_X {R : Type*} [CommRing R] (a : ℕ → R) (L m : ℕ) :
    coeff m (∑ j ∈ Finset.range L, C (a j) * (X : R⟦X⟧) ^ j) = if m < L then a m else 0 := by
  rw [map_sum]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

lemma coeff_sum_X2 (a : ℕ → ℤ) (L m : ℕ) :
    coeff m (∑ i ∈ Finset.range L, C (a i) * (X : ℤ⟦X⟧) ^ (2 * i)) =
      if m % 2 = 0 ∧ m / 2 < L then a (m / 2) else 0 := by
  rw [map_sum]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single (m / 2)]
    · rw [if_pos (by omega)]
    · intro b _ hb; rw [if_neg (by omega)]
    · intro hb; exact absurd (Finset.mem_range.2 h.2) hb
  · apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega)]

def pc (N m : ℕ) : ℤ := if m % 2 = 0 then (-1) ^ (m / 2) * ((N - m / 2).choose (m / 2) : ℤ) else 0

lemma pc_rec (N m : ℕ) : pc (N + 2) m = pc (N + 1) m - (if 2 ≤ m then pc N (m - 2) else 0) := by
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' m
  · have e1 : 2 * t % 2 = 0 := by omega
    have e2 : 2 * t / 2 = t := by omega
    rcases t with _ | s
    · simp [pc]
    · have e3 : (2 * (s + 1) - 2) % 2 = 0 := by omega
      have e4 : (2 * (s + 1) - 2) / 2 = s := by omega
      simp only [pc, e1, e2, e3, e4, if_true, if_pos (show 2 ≤ 2 * (s + 1) by omega)]
      rw [show N + 2 - (s + 1) = N + 1 - s by omega, show N + 1 - (s + 1) = N - s by omega]
      by_cases hs : s ≤ N
      · rw [show N + 1 - s = (N - s) + 1 by omega, Nat.choose_succ_succ', pow_succ]
        push_cast; ring
      · rw [show N + 1 - s = 0 by omega, show N - s = 0 by omega,
          Nat.choose_eq_zero_of_lt (show 0 < s + 1 by omega),
          Nat.choose_eq_zero_of_lt (show 0 < s by omega)]
        simp
  · have e1 : (2 * t + 1) % 2 = 1 := by omega
    by_cases h2 : 2 ≤ 2 * t + 1
    · simp [pc, e1, h2]
      intro h; omega
    · simp [pc, e1, h2]

lemma coeff_P (N : ℕ) : ∀ m, coeff m (P N : ℤ⟦X⟧) = pc N m ∧
    coeff m (P (N + 1) : ℤ⟦X⟧) = pc (N + 1) m := by
  induction N with
  | zero =>
    intro m
    have h1 : (P 0 : ℤ⟦X⟧) = 1 := rfl
    have h2 : (P 1 : ℤ⟦X⟧) = 1 := rfl
    rw [h1, h2, coeff_one]
    unfold pc
    rcases m with _ | _ | _ | m
    · simp
    · simp
    · simp
    · rw [if_neg (show ¬ m + 1 + 1 + 1 = 0 by omega)]
      have z0 : (0 - (m + 1 + 1 + 1) / 2).choose ((m + 1 + 1 + 1) / 2) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      have z1 : (0 + 1 - (m + 1 + 1 + 1) / 2).choose ((m + 1 + 1 + 1) / 2) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [z0, z1]
      simp
  | succ N ih =>
    intro m
    refine ⟨(ih m).2, ?_⟩
    rw [show N + 1 + 1 = N + 2 from rfl, P_two, map_sub, coeff_X_pow_mul', pc_rec, (ih m).2]
    split_ifs
    · rw [(ih (m - 2)).1]
    · rfl

lemma link_num (N L : ℕ) (hL : N / 2 + 1 ≤ L) :
    ∑ i ∈ Finset.range L, C (S (N + 1) i) * (X : ℤ⟦X⟧) ^ (2 * i) = P N := by
  ext m
  rw [coeff_sum_X2, (coeff_P N m).1]
  unfold pc S
  rw [show N + 1 - 1 = N by omega]
  by_cases he : m % 2 = 0
  · by_cases hl : m / 2 < L
    · rw [if_pos ⟨he, hl⟩, if_pos he]
    · rw [if_neg (by tauto), if_pos he, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  · rw [if_neg (by tauto), if_neg he]

lemma link_den (n : ℕ) :
    ∑ j ∈ Finset.range (n + 2), C (T (n + 1) j) * (X : ℤ⟦X⟧) ^ j = Fr (n + 1) := by
  ext m
  rw [coeff_sum_X, Fr_succ, map_sub]
  have hX : coeff m ((X : ℤ⟦X⟧) * P n) = if m = 0 then 0 else pc n (m - 1) := by
    rcases m with _ | m
    · simp
    · rw [coeff_succ_X_mul, (coeff_P n m).1]; simp
  rw [hX, (coeff_P (n + 1) m).1]
  unfold T pc
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [show (2 * t + 1) / 2 = t by omega, show 2 * t / 2 = t by omega,
      if_pos (show 2 * t % 2 = 0 by omega)]
    have hz : (if 2 * t = 0 then (0 : ℤ) else
        if (2 * t - 1) % 2 = 0 then (-1) ^ ((2 * t - 1) / 2) *
          ((n - (2 * t - 1) / 2).choose ((2 * t - 1) / 2) : ℤ) else 0) = 0 := by
      split_ifs <;> first | rfl | omega
    rw [hz, sub_zero]
    split_ifs with h
    · ring
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [show (2 * t + 1 + 1) / 2 = t + 1 by omega, show (2 * t + 1) / 2 = t by omega,
      if_neg (show ¬ (2 * t + 1) % 2 = 0 by omega), if_neg (show ¬ 2 * t + 1 = 0 by omega),
      show 2 * t + 1 - 1 = 2 * t by omega, if_pos (show 2 * t % 2 = 0 by omega),
      show 2 * t / 2 = t by omega, show n + 1 - (t + 1) = n - t by omega]
    split_ifs with h
    · rw [pow_succ]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

end Links

section Final

lemma F_eq (n : ℕ) : F n = (Fr n : ℚ⟦X⟧) ∧ F (n + 1) = (Fr (n + 1) : ℚ⟦X⟧) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show F (n + 2) = Fr (n + 2)
    rw [Fr_two, ← ih.1, ← ih.2]
    rfl

lemma A191314_val (k m : ℕ) : A191314 k m =
    if m = 0 then (M 0 k : ℚ) else (M m k : ℚ) - (M (m - 1) k : ℚ) := by
  unfold A191314
  rw [(F_eq m).1, (F_eq m).2]
  rcases m with _ | j
  · have hc : constantCoeff (Fr 1 : ℚ⟦X⟧) ≠ 0 := by rw [(constantCoeff_Fr 0).2]; exact one_ne_zero
    have h0 : (mk fun k => (M 0 k : ℚ)) = (Fr 1 : ℚ⟦X⟧)⁻¹ :=
      (PowerSeries.eq_inv_iff_mul_eq_one hc).2 (core 0)
    simp only [if_true, Nat.mul_zero, pow_zero, one_mul]
    rw [show (Fr 0 : ℚ⟦X⟧) = 1 from rfl, one_mul, ← h0, coeff_mk]
  · have hc : constantCoeff (Fr (j + 1) * Fr (j + 1 + 1) : ℚ⟦X⟧) ≠ 0 := by
      rw [map_mul, (constantCoeff_Fr (j + 1)).1, (constantCoeff_Fr (j + 1)).2]
      norm_num
    rw [← diff j, mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one]
    simp

theorem conj3 (k : ℕ) : (mk fun m => (M m k : ℚ)) * (1 - X) =
    ∑ m ∈ Finset.range (k / 2 + 1), C (A191314 k m) * X ^ m := by
  ext m
  rw [coeff_sum_X, mul_sub, mul_one, map_sub]
  rcases m with _ | j
  · simp [A191314_val]
  · rw [coeff_succ_mul_X, coeff_mk, coeff_mk]
    split_ifs with h
    · rw [A191314_val, if_neg (by omega)]; rfl
    · rw [part1 (j + 1) k (by omega), part1 j k (by omega), sub_self]

-- The shifted row formula of Conjecture 2 (rows n + 1 of A115139 and A108299) is chalu72's Lean
-- result (issue 387642, branch oeis-a205573-corrected, commit 4b8948280e). It is not claimed by
-- this edition and is not stated in the statement; it is proved again here only as a helper.
theorem conj2_shift (n : ℕ) :
    (mk fun k => (M n k : ℤ)) * (∑ j ∈ Finset.range (n + 2), C (T (n + 1) j) * X ^ j) =
      ∑ i ∈ Finset.range (n / 2 + 1), C (S (n + 1) i) * X ^ (2 * i) := by
  rw [link_den, link_num n (n / 2 + 1) le_rfl]
  exact core n

theorem conj2_printed (n : ℕ) (hn : 1 ≤ n) :
    (mk fun k => (M n k : ℤ)) * (∑ j ∈ Finset.range (n + 1), C (T n j) * X ^ j) ≠
      ∑ i ∈ Finset.range (n / 2 + 1), C (S n i) * X ^ (2 * i) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  intro h
  rw [link_den, link_num N _ (by omega)] at h
  have c0 := core (R := ℤ) N
  have d := diff (R := ℤ) N
  have e : (X : ℤ⟦X⟧) ^ (2 * (N + 1)) = 0 := by
    rw [← d]
    linear_combination (Fr (N + 2) : ℤ⟦X⟧) * h - (Fr (N + 2) : ℤ⟦X⟧) * c0
  have := congrArg (coeff (2 * (N + 1))) e
  rw [coeff_X_pow_self, map_zero] at this
  exact (one_ne_zero : (1 : ℤ) ≠ 0) this

end Final
end A205573c2Aux

open OMA.S_oeis_a205573_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a205573_c2.main :=
  ⟨⟨A205573c2Aux.part1, fun j => ⟨j, fun n _ => A205573c2Aux.part1 n j (by omega)⟩⟩,
    A205573c2Aux.conj2_printed, A205573c2Aux.conj3⟩
