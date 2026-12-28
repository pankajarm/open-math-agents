import OMAStatements.S_mo_314219_c2
import Mathlib

namespace MO314219F

open Finset

abbrev E := OMA.S_mo_314219_c2.euler

theorem euler_rec (n : ℕ) :
    ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℤ) * E k = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [E, OMA.S_mo_314219_c2.euler]
  | succ n =>
    rw [Finset.sum_range_succ]
    have h : E (n + 1) = -∑ k ∈ range (n + 1), ((2 * (n + 1)).choose (2 * k) : ℤ) * E k := by
      show OMA.S_mo_314219_c2.euler (n+1) = _
      rw [OMA.S_mo_314219_c2.euler]
      rw [Fin.sum_univ_eq_sum_range
        (fun k => ((2 * (n + 1)).choose (2 * k) : ℤ) * OMA.S_mo_314219_c2.euler k) (n+1)]
    rw [h]; simp

theorem conv (c : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℤ) *
      (∑ j ∈ range (k + 1), c (k - j) * E j * ((2 * k).choose (2 * j) : ℤ)) = c n := by
  have h1 : ∀ k ∈ range (n+1), ((2 * n).choose (2 * k) : ℤ) *
      (∑ j ∈ range (k + 1), c (k - j) * E j * ((2 * k).choose (2 * j) : ℤ)) =
      ∑ i ∈ range (k+1), ((2 * n).choose (2 * k) : ℤ) *
        (c i * E (k - i) * ((2 * k).choose (2 * i) : ℤ)) := by
    intro k hk
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
    have e2 : k - (k - i) = i := by omega
    have e3 : (2*k).choose (2*(k-i)) = (2*k).choose (2*i) := by
      rw [show 2*(k-i) = 2*k - 2*i by omega]; exact Nat.choose_symm (by omega)
    simp only [Nat.add_sub_cancel]
    rw [e2, e3]
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (s' := fun i => Ico i (n+1)) (t' := range (n+1))
    (by intro k i; simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  have h2 : ∀ i ∈ range (n+1), ∑ k ∈ Ico i (n+1), ((2 * n).choose (2 * k) : ℤ) *
      (c i * E (k - i) * ((2 * k).choose (2 * i) : ℤ)) =
      c i * ((2*n).choose (2*i) : ℤ) * (if n - i = 0 then 1 else 0) := by
    intro i hi
    have hi' : i ≤ n := by have := Finset.mem_range.mp hi; omega
    rw [Finset.sum_Ico_eq_sum_range, show n + 1 - i = (n - i) + 1 by omega, ← euler_rec (n - i),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ n - i := by have := Finset.mem_range.mp hj; omega
    have hc := Nat.choose_mul (n := 2*n) (k := 2*(i+j)) (s := 2*i) (by omega)
    rw [show 2*n - 2*i = 2*(n-i) by omega, show 2*(i+j) - 2*i = 2*j by omega] at hc
    have hc' : ((2*n).choose (2*(i+j)) : ℤ) * ((2*(i+j)).choose (2*i) : ℤ) =
        ((2*n).choose (2*i) : ℤ) * ((2*(n-i)).choose (2*j) : ℤ) := by exact_mod_cast hc
    rw [show i + j - i = j by omega]
    linear_combination (c i * E j) * hc'
  rw [Finset.sum_congr rfl h2, Finset.sum_range_succ]
  rw [Finset.sum_eq_zero]
  · simp
  · intro i hi
    have : n - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simp [this]

theorem convL (c : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℤ) *
      (∑ j ∈ range k, c (k - j) * E j * ((2 * k).choose (2 * j) : ℤ)) =
      c n - c 0 * (if n = 0 then 1 else 0) := by
  have h1 := conv c n
  have h2 := euler_rec n
  rw [← h1, ← h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, mul_one]
  ring

theorem uniq (a b : ℕ → ℤ)
    (h : ∀ n, ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℤ) * a k =
      ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℤ) * b k) :
    ∀ n, a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have := h n
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at this
    have e : ∑ k ∈ range n, ((2 * n).choose (2 * k) : ℤ) * a k =
        ∑ k ∈ range n, ((2 * n).choose (2 * k) : ℤ) * b k :=
      Finset.sum_congr rfl (fun k hk => by rw [ih k (Finset.mem_range.mp hk)])
    simp only [Nat.choose_self, Nat.cast_one, one_mul] at this
    linarith

theorem split_even_odd (h : ℕ → ℤ) (n : ℕ) :
    ∑ l ∈ range (2 * n + 1), h l =
      ∑ k ∈ range (n + 1), h (2 * k) + ∑ k ∈ range n, h (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun k => h (2 * k)) (n+1),
      Finset.sum_range_succ (fun k => h (2 * k + 1)) n]
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring]
    ring

theorem evenbinom (x : ℤ) (n : ℕ) :
    2 * ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℤ) * x ^ (2 * k) =
      (x + 1) ^ (2 * n) + (x - 1) ^ (2 * n) := by
  have h1 : (x + 1) ^ (2 * n) + (x - 1) ^ (2 * n) =
      ∑ l ∈ range (2 * n + 1), (x ^ l * ((2 * n).choose l : ℤ) * (1 + (-1) ^ l)) := by
    rw [sub_eq_add_neg, add_pow, add_pow, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    have hl' : l ≤ 2 * n := by have := Finset.mem_range.mp hl; omega
    have h3 : (-1 : ℤ) ^ (2 * n - l) = (-1) ^ l := by
      have h4 : (-1 : ℤ) ^ (2 * n - l) * (-1) ^ l = 1 := by
        rw [← pow_add, show 2*n - l + l = 2 * n by omega, pow_mul]; simp
      have h2 : (-1 : ℤ) ^ l * (-1) ^ l = 1 := by rw [← mul_pow]; simp
      calc (-1 : ℤ) ^ (2 * n - l) = (-1 : ℤ) ^ (2 * n - l) * ((-1) ^ l * (-1) ^ l) := by
            rw [h2, mul_one]
        _ = (-1) ^ l := by rw [← mul_assoc, h4, one_mul]
    rw [h3]; simp only [one_pow, mul_one]; ring
  have hodd : ∑ k ∈ range n,
      (x ^ (2*k+1) * ((2 * n).choose (2*k+1) : ℤ) * (1 + (-1) ^ (2*k+1))) = 0 := by
    apply Finset.sum_eq_zero; intro k _; simp [pow_succ, pow_mul]
  rw [h1, split_even_odd, hodd, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _; simp [pow_mul]; ring

theorem tele (u : ℕ → ℤ) (H : ℕ) :
    ∑ j ∈ Icc 1 H, (-1 : ℤ) ^ j * (u j + u (j - 1)) = (-1) ^ H * u H - u 0 := by
  induction H with
  | zero => simp
  | succ H ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; simp [pow_succ]; ring

theorem a_id (H n : ℕ) :
    ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℤ) *
      (2 * ∑ j ∈ Icc 1 H, (-1 : ℤ) ^ j * (2 * (j : ℤ) - 1) ^ (2 * k)) =
      (-1) ^ H * (2 * (H : ℤ)) ^ (2 * n) - (if n = 0 then 1 else 0) := by
  have ht := tele (fun j => (2 * (j : ℤ)) ^ (2 * n)) H
  beta_reduce at ht
  have h0 : ((2 * ((0:ℕ) : ℤ)) ^ (2 * n) : ℤ) = if n = 0 then 1 else 0 := by
    by_cases h : n = 0 <;> simp [h]
  rw [h0] at ht
  rw [← ht]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have e := evenbinom (2 * (j : ℤ) - 1) n
  rw [Finset.mul_sum] at e
  have e3 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by push_cast [hj1]; ring
  rw [e3]
  calc _ = (-1 : ℤ) ^ j * ∑ k ∈ range (n+1),
        2 * (((2 * n).choose (2 * k) : ℤ) * (2 * (j : ℤ) - 1) ^ (2 * k)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    _ = _ := by
        rw [e, show 2 * (j:ℤ) - 1 + 1 = 2 * j by ring,
          show 2 * (j:ℤ) - 1 - 1 = 2 * (j - 1) by ring]

theorem core_id (H : ℕ) (hH : Even H) (c : ℕ → ℤ) (hc : ∀ i, c i = (2 * (H : ℤ)) ^ (2 * i))
    (n : ℕ) :
    ∑ j ∈ range n, c (n - j) * E j * ((2 * n).choose (2 * j) : ℤ) =
      2 * ∑ j ∈ Icc 1 H, (-1 : ℤ) ^ j * (2 * (j : ℤ) - 1) ^ (2 * n) := by
  apply uniq (fun n => ∑ j ∈ range n, c (n - j) * E j * ((2 * n).choose (2 * j) : ℤ))
    (fun n => 2 * ∑ j ∈ Icc 1 H, (-1 : ℤ) ^ j * (2 * (j : ℤ) - 1) ^ (2 * n))
  intro n
  rw [convL, a_id, hc, hc, hH.neg_one_pow]
  simp

theorem part1 (m n : ℕ) (hm : 2 ≤ m) :
    OMA.S_mo_314219_c2.lhs 2 m n =
      2 * ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ (m - 1)), (-1) ^ j * (2 * (j : ℤ) - 1) ^ (2 * n) := by
  have hE : Even (2 ^ (m - 1)) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  have hc : ∀ i, ((2:ℕ) : ℤ) ^ (2 * m * i) = (2 * ((2 ^ (m - 1) : ℕ) : ℤ)) ^ (2 * i) := by
    intro i
    push_cast
    rw [← pow_succ', show m - 1 + 1 = m by omega, ← pow_mul]
    congr 1; ring
  exact core_id (2 ^ (m - 1)) hE (fun i => ((2:ℕ) : ℤ) ^ (2 * m * i)) hc n

open Filter Asymptotics Topology

theorem dom (s : Finset ℕ) (b e : ℕ → ℝ) (B : ℝ) (t : ℕ) (ht : t ∈ s) (hbt : b t = B)
    (het : e t = 1) (hlt : ∀ j ∈ s, j ≠ t → 0 ≤ b j ∧ b j < B) :
    (fun n : ℕ => 2 * ∑ j ∈ s, e j * b j ^ (2 * n)) ~[atTop] fun n : ℕ => 2 * B ^ (2 * n) := by
  have h1 : (fun n : ℕ => ∑ j ∈ s.erase t, e j * b j ^ (2 * n)) =o[atTop]
      fun n : ℕ => B ^ (2 * n) := by
    have h0 := IsLittleO.sum (s := s.erase t) (A := fun j (n : ℕ) => e j * b j ^ (2 * n))
      (g' := fun n : ℕ => B ^ (2 * n)) (l := atTop) (by
        intro j hj
        have hj' := Finset.mem_erase.mp hj
        have hh := hlt j hj'.2 hj'.1
        have hsq : b j ^ 2 < B ^ 2 := pow_lt_pow_left₀ hh.2 hh.1 two_ne_zero
        have habs : |b j ^ 2| < |B ^ 2| := by
          rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]; exact hsq
        have := (isLittleO_pow_pow_of_abs_lt_left habs).const_mul_left (e j)
        simpa [pow_mul] using this)
    refine h0.congr_left (fun n => ?_)
    simp only [Finset.sum_apply]
  have h2 : (fun n : ℕ => 2 * ∑ j ∈ s.erase t, e j * b j ^ (2 * n)) =o[atTop]
      fun n : ℕ => 2 * B ^ (2 * n) :=
    (h1.const_mul_left 2).const_mul_right (by norm_num)
  unfold Asymptotics.IsEquivalent
  refine h2.congr_left (fun n => ?_)
  simp only [Pi.sub_apply]
  rw [← Finset.add_sum_erase s _ ht, hbt, het]
  ring

theorem part2_even (m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) (he : Even r) :
    (fun n : ℕ => (OMA.S_mo_314219_c2.lhs r m n : ℝ)) ~[atTop]
      (fun n : ℕ => (OMA.S_mo_314219_c2.rhs r m n : ℝ)) := by
  obtain ⟨s, hs⟩ := id he
  obtain ⟨H, hH⟩ : ∃ H, r ^ m = 2 * H := by
    have h2 : 2 ∣ r := ⟨s, by omega⟩
    exact dvd_pow h2 (by omega)
  have hHe : Even H := by
    have h4 : r ^ m = 2 * (2 * (s * s * r ^ (m - 2))) := by
      have h5 : r ^ m = r ^ 2 * r ^ (m - 2) := by rw [← pow_add]; congr 1; omega
      rw [h5, hs]; ring
    exact ⟨s * s * r ^ (m - 2), by linarith⟩
  have hMH : r * r ^ (m - 1) = 2 * H := by rw [← hH, ← pow_succ']; congr 1; omega
  have hHpos : 1 ≤ H := by
    have : 0 < r ^ m := by positivity
    omega
  have hMpos : 1 ≤ r ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  have hid : ∀ n, OMA.S_mo_314219_c2.lhs r m n =
      2 * ∑ j ∈ Icc 1 H, (-1 : ℤ) ^ j * (2 * (j : ℤ) - 1) ^ (2 * n) := by
    intro n
    have hc : ∀ i, (r : ℤ) ^ (2 * m * i) = (2 * (H : ℤ)) ^ (2 * i) := by
      intro i
      have h6 : (2 * (H : ℤ)) = (r : ℤ) ^ m := by exact_mod_cast hH.symm
      rw [h6, ← pow_mul]; congr 1; ring
    exact core_id H hHe (fun i => (r : ℤ) ^ (2 * m * i)) hc n
  have hl : (fun n : ℕ => (OMA.S_mo_314219_c2.lhs r m n : ℝ)) ~[atTop]
      fun n : ℕ => 2 * (2 * (H : ℝ) - 1) ^ (2 * n) := by
    have hlt : ∀ j ∈ Icc 1 H, j ≠ H → 0 ≤ 2 * (j : ℝ) - 1 ∧ 2 * (j : ℝ) - 1 < 2 * (H : ℝ) - 1 := by
      intro j hj hne
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      have h1' : (1:ℝ) ≤ j := by exact_mod_cast h1
      have h2' : (j:ℝ) + 1 ≤ H := by exact_mod_cast (show j + 1 ≤ H by omega)
      constructor <;> linarith
    have hd := dom (Icc 1 H) (fun j => 2 * (j : ℝ) - 1) (fun j => (-1) ^ j) (2 * (H : ℝ) - 1) H
      (Finset.mem_Icc.mpr ⟨hHpos, le_refl _⟩) rfl hHe.neg_one_pow hlt
    refine hd.congr_left (Eventually.of_forall fun n => ?_)
    have h7 := congrArg (Int.cast : ℤ → ℝ) (hid n)
    push_cast at h7
    exact h7.symm
  have hrr : (fun n : ℕ => (OMA.S_mo_314219_c2.rhs r m n : ℝ)) ~[atTop]
      fun n : ℕ => 2 * (2 * (H : ℝ) - 1) ^ (2 * n) := by
    have hRM : (r : ℝ) * ((r ^ (m - 1) : ℕ) : ℝ) = 2 * (H : ℝ) := by exact_mod_cast hMH
    have hlt : ∀ j ∈ Icc 1 (r ^ (m - 1)), j ≠ r ^ (m - 1) →
        0 ≤ (r:ℝ) * (j:ℝ) - 1 ∧ (r:ℝ) * (j:ℝ) - 1 < 2 * (H : ℝ) - 1 := by
      intro j hj hne
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      have h1' : (1:ℝ) ≤ j := by exact_mod_cast h1
      have h2' : (j:ℝ) + 1 ≤ ((r ^ (m - 1) : ℕ) : ℝ) := by
        exact_mod_cast (show j + 1 ≤ r ^ (m - 1) by omega)
      have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
      constructor
      · nlinarith
      · rw [← hRM]; nlinarith
    have hbt : (r:ℝ) * ((r ^ (m - 1) : ℕ) : ℝ) - 1 = 2 * (H : ℝ) - 1 := by rw [hRM]
    have hd := dom (Icc 1 (r ^ (m - 1))) (fun j => (r:ℝ) * (j : ℝ) - 1) (fun j => (-1) ^ j)
      (2 * (H : ℝ) - 1) (r ^ (m - 1)) (Finset.mem_Icc.mpr ⟨hMpos, le_refl _⟩) hbt
      ((Nat.even_pow.mpr ⟨he, by omega⟩).neg_one_pow) hlt
    refine hd.congr_left (Eventually.of_forall fun n => ?_)
    have h8 : OMA.S_mo_314219_c2.rhs r m n =
        2 * ∑ j ∈ Icc 1 (r ^ (m - 1)), (-1 : ℤ) ^ j * ((r : ℤ) * (j : ℤ) - 1) ^ (2 * n) := by
      unfold OMA.S_mo_314219_c2.rhs
      rw [he.neg_one_pow, mul_one]
    have h7 := congrArg (Int.cast : ℤ → ℝ) h8
    push_cast at h7
    exact h7.symm
  exact hl.trans hrr.symm

theorem sumbound (r M : ℕ) (hr : 1 ≤ r) (n : ℕ) :
    |∑ j ∈ Icc 1 M, (-1 : ℝ) ^ j * ((r:ℝ) * (j:ℝ) - 1) ^ (2 * n)| ≤
      (M:ℝ) * ((((r:ℝ) * (M:ℝ)) ^ 2) ^ n) := by
  have hb : ∀ j ∈ Icc 1 M, |(-1 : ℝ) ^ j * ((r:ℝ) * (j:ℝ) - 1) ^ (2 * n)| ≤
      (((r:ℝ) * (M:ℝ)) ^ 2) ^ n := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    have h1' : (1:ℝ) ≤ j := by exact_mod_cast h1
    have h2' : (j:ℝ) ≤ M := by exact_mod_cast h2
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, ← pow_mul]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr h1'),
      mul_nonneg (le_trans zero_le_one hr') (sub_nonneg.mpr h2')]
  calc |∑ j ∈ Icc 1 M, (-1 : ℝ) ^ j * ((r:ℝ) * (j:ℝ) - 1) ^ (2 * n)|
      ≤ ∑ j ∈ Icc 1 M, |(-1 : ℝ) ^ j * ((r:ℝ) * (j:ℝ) - 1) ^ (2 * n)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Icc 1 M, (((r:ℝ) * (M:ℝ)) ^ 2) ^ n := Finset.sum_le_sum hb
    _ = _ := by rw [Finset.sum_const, Nat.card_Icc]; simp

theorem bmul (x : ℝ) (n k : ℕ) (hk : k ≤ n) :
    ((-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) *
      ((-1) ^ (n - k) * x ^ (2 * (n - k)) / ((2 * (n - k)).factorial : ℝ)) =
    ((-1) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℝ)) * ((2 * n).choose (2 * k) : ℝ) := by
  have hf : (((2 * n).choose (2 * k) : ℕ) : ℝ) * ((2 * k).factorial : ℝ) *
      ((2 * (n - k)).factorial : ℝ) = ((2 * n).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := 2 * k) (by omega)
    rw [show 2 * n - 2 * k = 2 * (n - k) by omega] at this
    exact_mod_cast this
  have hs : (-1:ℝ)^k * (-1)^(n-k) = (-1)^n := by rw [← pow_add]; congr 1; omega
  have hx : x^(2*k) * x^(2*(n-k)) = x^(2*n) := by rw [← pow_add]; congr 1; omega
  have hC : (((2 * n).choose (2 * k) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h1 : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have h2 : ((2 * (n-k)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [← hf, ← hs, ← hx]
  field_simp

theorem bO (x : ℝ) : (fun n : ℕ => (-1:ℝ)^n * x^(2*n) / ((2*n).factorial:ℝ)) =O[atTop]
    fun n : ℕ => (x^2)^n / (n.factorial:ℝ) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
  have e1 : |(-1:ℝ)^n * x^(2*n) / ((2*n).factorial:ℝ)| = (x^2)^n / ((2*n).factorial:ℝ) := by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, pow_mul,
      abs_of_nonneg (by positivity)]
  have e2 : |(x^2)^n / (n.factorial:ℝ)| = (x^2)^n / (n.factorial:ℝ) :=
    abs_of_nonneg (by positivity)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, e1, e2]
  gcongr
  first | exact Nat.factorial_le (show n ≤ 2 * n by omega) | omega

theorem cos_key (r m : ℕ) (_hm : 2 ≤ m) (hr1 : 1 ≤ r)
    (h : (fun n : ℕ => (OMA.S_mo_314219_c2.lhs r m n : ℝ)) ~[atTop]
      (fun n : ℕ => (OMA.S_mo_314219_c2.rhs r m n : ℝ)))
    (x : ℝ) (hx0 : Real.cos x = 0) : Real.cos ((r:ℝ)^m * x) = 1 := by
  obtain ⟨K, hK0, hrhs⟩ : ∃ K : ℝ, 0 ≤ K ∧
      (fun n : ℕ => (OMA.S_mo_314219_c2.rhs r m n : ℝ)) =O[atTop] fun n : ℕ => K ^ n := by
    refine ⟨((r:ℝ) * ((r ^ (m - 1) : ℕ) : ℝ)) ^ 2, sq_nonneg _, ?_⟩
    refine IsBigO.of_bound (2 * ((r ^ (m - 1) : ℕ) : ℝ)) (Eventually.of_forall fun n => ?_)
    have hsb := sumbound r (r ^ (m - 1)) hr1 n
    have h8 : OMA.S_mo_314219_c2.rhs r m n =
        2 * (-1) ^ r * ∑ j ∈ Icc 1 (r ^ (m - 1)), (-1 : ℤ) ^ j * ((r : ℤ) * (j : ℤ) - 1) ^ (2 * n) :=
      rfl
    have h7 := congrArg (Int.cast : ℤ → ℝ) h8
    push_cast at h7
    have hnn : (0:ℝ) ≤ (((r:ℝ) * ((r ^ (m - 1) : ℕ) : ℝ)) ^ 2) ^ n := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, h7, abs_mul, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, mul_one, abs_two]
    push_cast at hsb ⊢
    linarith
  have hL : (fun n : ℕ => (OMA.S_mo_314219_c2.lhs r m n : ℝ)) =O[atTop] fun n : ℕ => K ^ n :=
    h.isBigO.trans hrhs
  have haO := hL.mul (bO x)
  have hsum1 : Summable (fun n : ℕ => K ^ n * ((x^2)^n / (n.factorial:ℝ))) :=
    (Real.summable_pow_div_factorial (K * x^2)).congr (fun n => by rw [mul_pow]; ring)
  have ha := summable_of_isBigO_nat hsum1 haO.norm_left
  have hbs := summable_of_isBigO_nat (Real.summable_pow_div_factorial (x^2)) (bO x).norm_left
  have key := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha hbs
  have hterm : ∀ n : ℕ, ∑ k ∈ range (n + 1),
      (OMA.S_mo_314219_c2.lhs r m k : ℝ) * ((-1:ℝ)^k * x^(2*k) / ((2*k).factorial:ℝ)) *
        ((-1:ℝ)^(n-k) * x^(2*(n-k)) / ((2*(n-k)).factorial:ℝ)) =
      (-1:ℝ)^n * ((r:ℝ)^m * x)^(2*n) / ((2*n).factorial:ℝ) - (if n = 0 then 1 else 0) := by
    intro n
    have hconv : ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℤ) *
        OMA.S_mo_314219_c2.lhs r m k = (r:ℤ)^(2*m*n) - (if n = 0 then 1 else 0) := by
      have := convL (fun i => (r:ℤ)^(2*m*i)) n
      simp only [mul_zero, pow_zero, one_mul] at this
      exact this
    have hconvR : ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℝ) *
        (OMA.S_mo_314219_c2.lhs r m k : ℝ) = (r:ℝ)^(2*m*n) - (if n = 0 then 1 else 0) := by
      have := congrArg (Int.cast : ℤ → ℝ) hconv
      push_cast at this
      exact this
    calc _ = ∑ k ∈ range (n+1), ((-1:ℝ)^n * x^(2*n) / ((2*n).factorial:ℝ)) *
          (((2 * n).choose (2 * k) : ℝ) * (OMA.S_mo_314219_c2.lhs r m k : ℝ)) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
          rw [mul_assoc, bmul x n k hk']; ring
      _ = ((-1:ℝ)^n * x^(2*n) / ((2*n).factorial:ℝ)) *
          ((r:ℝ)^(2*m*n) - (if n = 0 then 1 else 0)) := by rw [← Finset.mul_sum, hconvR]
      _ = _ := by
          by_cases h0 : n = 0
          · subst h0; simp
          · rw [if_neg h0, sub_zero, sub_zero, mul_pow, ← pow_mul,
              show m * (2 * n) = 2 * m * n by ring]
            ring
  have hcs := (Real.hasSum_cos ((r:ℝ)^m * x)).sub (hasSum_ite_eq (0:ℕ) (1:ℝ))
  have hfin := key.trans ((tsum_congr hterm).trans hcs.tsum_eq)
  rw [(Real.hasSum_cos x).tsum_eq, hx0, mul_zero] at hfin
  linarith

theorem odd_contra (r m : ℕ) (hm : 2 ≤ m) (hr : Odd r)
    (h : (fun n : ℕ => (OMA.S_mo_314219_c2.lhs r m n : ℝ)) ~[atTop]
      (fun n : ℕ => (OMA.S_mo_314219_c2.rhs r m n : ℝ))) : False := by
  have h1 := cos_key r m hm hr.pos h (Real.pi / 2) Real.cos_pi_div_two
  obtain ⟨k, hk⟩ := hr.pow (n := m)
  have h2 : Real.cos ((r:ℝ)^m * (Real.pi / 2)) = 0 := by
    rw [Real.cos_eq_zero_iff]
    refine ⟨k, ?_⟩
    have h3 : (r:ℝ)^m = 2 * (k:ℝ) + 1 := by exact_mod_cast hk
    rw [h3]; push_cast; ring
  rw [h1] at h2
  exact one_ne_zero h2

theorem P_equiv (n : ℕ) (hn : 1 ≤ n) (d : ℕ → ℝ) (hd : d 0 = 1) :
    (fun N : ℕ => ∑ j ∈ range n, (N : ℝ) ^ (2 * (n - j)) * d j) ~[atTop]
      fun N : ℕ => (N : ℝ) ^ (2 * n) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h1 : (fun N : ℕ => ∑ j ∈ range n', (N : ℝ) ^ (2 * (n' + 1 - (j + 1))) * d (j + 1))
      =o[atTop] fun N : ℕ => (N : ℝ) ^ (2 * (n' + 1)) := by
    have h0 := IsLittleO.sum (s := range n')
      (A := fun j (N : ℕ) => (N : ℝ) ^ (2 * (n' + 1 - (j + 1))) * d (j + 1))
      (g' := fun N : ℕ => (N : ℝ) ^ (2 * (n' + 1))) (l := atTop) (by
        intro j hj
        have hlt : 2 * (n' + 1 - (j + 1)) < 2 * (n' + 1) := by omega
        have h3 := ((isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) hlt).comp_tendsto
          (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_left (d (j+1))
        refine h3.congr_left (fun N => ?_)
        simp only [Function.comp_apply]
        ring)
    refine h0.congr_left (fun N => ?_)
    simp only [Finset.sum_apply]
  unfold Asymptotics.IsEquivalent
  refine h1.congr_left (fun N => ?_)
  simp only [Pi.sub_apply]
  rw [Finset.sum_range_succ', hd]
  simp

theorem lhsP (r m n : ℕ) : (OMA.S_mo_314219_c2.lhs r m n : ℝ) =
    ∑ j ∈ range n, ((r ^ m : ℕ) : ℝ) ^ (2 * (n - j)) *
      ((E j : ℝ) * ((2 * n).choose (2 * j) : ℝ)) := by
  unfold OMA.S_mo_314219_c2.lhs
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [show 2 * m * (n - j) = m * (2 * (n - j)) by ring, pow_mul]
  ring

theorem sq (n : ℕ) (hn : 1 ≤ n) (R M : ℕ → ℕ) (hM : Tendsto M atTop atTop)
    (hR : ∀ᶠ t in atTop, 1 ≤ R t) (y : ℕ → ℝ)
    (hy : ∀ᶠ t in atTop, ((R t : ℝ) * (M t : ℝ) - 1) ^ (2 * n) - 1 ≤ y t ∧
      y t ≤ 2 * ((R t : ℝ) * (M t : ℝ) - 1) ^ (2 * n) -
        ((R t : ℝ) * (M t : ℝ) - (R t : ℝ) - 1) ^ (2 * n) + 1) :
    y ~[atTop] fun t => ((R t : ℝ) * (M t : ℝ)) ^ (2 * n) := by
  have hMpos : ∀ᶠ t in atTop, 1 ≤ M t := hM.eventually_ge_atTop 1
  have hv : Tendsto (fun t => ((M t : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hM)
  have hRM : Tendsto (fun t => R t * M t) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hM
    filter_upwards [hR] with t ht
    exact Nat.le_mul_of_pos_left _ ht
  have hu : Tendsto (fun t => ((R t : ℝ) * (M t : ℝ))⁻¹) atTop (𝓝 0) := by
    have h3 := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hRM)
    refine h3.congr (fun t => ?_)
    simp
  have h2n : 2 * n ≠ 0 := by omega
  have hlow : Tendsto (fun t => (1 - ((R t : ℝ) * (M t : ℝ))⁻¹) ^ (2 * n) -
      (((R t : ℝ) * (M t : ℝ))⁻¹) ^ (2 * n)) atTop (𝓝 1) := by
    have h3 := (((tendsto_const_nhds (x := (1:ℝ))).sub hu).pow (2 * n)).sub (hu.pow (2 * n))
    have e : ((1 - 0) ^ (2 * n) - 0 ^ (2 * n) : ℝ) = 1 := by rw [zero_pow h2n]; norm_num
    rw [e] at h3
    exact h3
  have hup : Tendsto (fun t => 2 * (1 - ((R t : ℝ) * (M t : ℝ))⁻¹) ^ (2 * n) -
      (1 - ((M t : ℝ))⁻¹ - ((R t : ℝ) * (M t : ℝ))⁻¹) ^ (2 * n) +
      (((R t : ℝ) * (M t : ℝ))⁻¹) ^ (2 * n)) atTop (𝓝 1) := by
    have h3 := (((((tendsto_const_nhds (x := (1:ℝ))).sub hu).pow (2 * n)).const_mul 2).sub
      ((((tendsto_const_nhds (x := (1:ℝ))).sub hv).sub hu).pow (2 * n))).add (hu.pow (2 * n))
    have e : (2 * (1 - 0) ^ (2 * n) - (1 - 0 - 0) ^ (2 * n) + 0 ^ (2 * n) : ℝ) = 1 := by
      rw [zero_pow h2n]; norm_num
    rw [e] at h3
    exact h3
  apply isEquivalent_of_tendsto_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hy, hR, hMpos] with t ht hRt hMt
    have hR' : (1:ℝ) ≤ R t := by exact_mod_cast hRt
    have hM' : (1:ℝ) ≤ M t := by exact_mod_cast hMt
    have hpos : (0:ℝ) < (R t : ℝ) * (M t : ℝ) := by positivity
    have a1 : (1 - ((R t : ℝ) * (M t : ℝ))⁻¹) * ((R t : ℝ) * (M t : ℝ)) =
        (R t : ℝ) * (M t : ℝ) - 1 := by field_simp
    have a2 : ((R t : ℝ) * (M t : ℝ))⁻¹ * ((R t : ℝ) * (M t : ℝ)) = 1 :=
      inv_mul_cancel₀ hpos.ne'
    show _ ≤ y t / ((R t : ℝ) * (M t : ℝ)) ^ (2 * n)
    rw [le_div_iff₀ (by positivity), sub_mul, ← mul_pow, ← mul_pow, a1, a2, one_pow]
    exact ht.1
  · filter_upwards [hy, hR, hMpos] with t ht hRt hMt
    have hR' : (1:ℝ) ≤ R t := by exact_mod_cast hRt
    have hM' : (1:ℝ) ≤ M t := by exact_mod_cast hMt
    have hpos : (0:ℝ) < (R t : ℝ) * (M t : ℝ) := by positivity
    have hMne : (M t : ℝ) ≠ 0 := by positivity
    have hRne : (R t : ℝ) ≠ 0 := by positivity
    have a1 : (1 - ((R t : ℝ) * (M t : ℝ))⁻¹) * ((R t : ℝ) * (M t : ℝ)) =
        (R t : ℝ) * (M t : ℝ) - 1 := by field_simp
    have a2 : ((R t : ℝ) * (M t : ℝ))⁻¹ * ((R t : ℝ) * (M t : ℝ)) = 1 :=
      inv_mul_cancel₀ hpos.ne'
    have a3 : (1 - ((M t : ℝ))⁻¹ - ((R t : ℝ) * (M t : ℝ))⁻¹) * ((R t : ℝ) * (M t : ℝ)) =
        (R t : ℝ) * (M t : ℝ) - (R t : ℝ) - 1 := by field_simp
    show y t / ((R t : ℝ) * (M t : ℝ)) ^ (2 * n) ≤ _
    rw [div_le_iff₀ (by positivity), add_mul, sub_mul, mul_assoc, ← mul_pow, ← mul_pow,
      ← mul_pow, a1, a2, a3, one_pow]
    exact ht.2

theorem alt_bound (f : ℕ → ℤ) (h0 : f 0 ≤ f 1) (hconv : ∀ j, 2 * f (j + 1) ≤ f (j + 2) + f j)
    (M : ℕ) :
    0 ≤ (-1 : ℤ) ^ (M + 1) * (2 * ∑ j ∈ Icc 1 (M + 1), (-1 : ℤ) ^ j * f j + f 0) - f (M + 1) ∧
    (-1 : ℤ) ^ (M + 1) * (2 * ∑ j ∈ Icc 1 (M + 1), (-1 : ℤ) ^ j * f j + f 0) - f (M + 1) ≤
      f (M + 1) - f M := by
  induction M with
  | zero =>
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, pow_one]
    constructor <;> linarith
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hstep : (-1 : ℤ) ^ (M + 1 + 1) * (2 * (∑ j ∈ Icc 1 (M + 1), (-1 : ℤ) ^ j * f j +
        (-1) ^ (M + 1 + 1) * f (M + 1 + 1)) + f 0) - f (M + 1 + 1) =
        f (M + 1 + 1) - f (M + 1) - ((-1 : ℤ) ^ (M + 1) *
          (2 * ∑ j ∈ Icc 1 (M + 1), (-1 : ℤ) ^ j * f j + f 0) - f (M + 1)) := by
      have hsq : ((-1 : ℤ) ^ (M + 1)) * ((-1 : ℤ) ^ (M + 1)) = 1 := by rw [← mul_pow]; simp
      rw [pow_succ (-1 : ℤ) (M + 1)]
      linear_combination (2 * f (M + 1 + 1)) * hsq
    rw [hstep]
    have := hconv M
    constructor <;> linarith [ih.1, ih.2]

theorem fconv (r : ℤ) (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    2 * (r * ((j + 1 : ℕ) : ℤ) - 1) ^ (2 * n) ≤
      (r * ((j + 2 : ℕ) : ℤ) - 1) ^ (2 * n) + (r * (j : ℤ) - 1) ^ (2 * n) := by
  have h := Even.add_pow_le (even_two_mul n) (a := r * ((j + 2 : ℕ) : ℤ) - 1)
    (b := r * (j : ℤ) - 1)
  have e : r * ((j + 2 : ℕ) : ℤ) - 1 + (r * (j : ℤ) - 1) = 2 * (r * ((j + 1 : ℕ) : ℤ) - 1) := by
    push_cast; ring
  have h2 : (2:ℤ) ^ (2 * n) = 2 ^ (2 * n - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  rw [e, mul_pow, h2, mul_assoc] at h
  have hp : (0:ℤ) < 2 ^ (2 * n - 1) := by positivity
  exact le_of_mul_le_mul_left h hp

theorem rhs_boundsZ (r m n : ℕ) (hr : 2 ≤ r) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ((r:ℤ) * ((r ^ (m - 1) : ℕ) : ℤ) - 1) ^ (2 * n) - 1 ≤ OMA.S_mo_314219_c2.rhs r m n ∧
    OMA.S_mo_314219_c2.rhs r m n ≤ 2 * ((r:ℤ) * ((r ^ (m - 1) : ℕ) : ℤ) - 1) ^ (2 * n) -
      ((r:ℤ) * ((r ^ (m - 1) : ℕ) : ℤ) - r - 1) ^ (2 * n) + 1 := by
  obtain ⟨M', hM'⟩ : ∃ M', r ^ (m - 1) = M' + 1 := by
    have : 0 < r ^ (m - 1) := by positivity
    exact ⟨r ^ (m - 1) - 1, by omega⟩
  have hpar : (-1 : ℤ) ^ r = (-1) ^ (M' + 1) := by
    rw [← hM']
    rcases Nat.even_or_odd r with h | h
    · rw [h.neg_one_pow, (Nat.even_pow.mpr ⟨h, by omega⟩).neg_one_pow]
    · rw [h.neg_one_pow, (h.pow).neg_one_pow]
  have h0 : ((r:ℤ) * ((0:ℕ):ℤ) - 1) ^ (2 * n) ≤ ((r:ℤ) * ((1:ℕ):ℤ) - 1) ^ (2 * n) := by
    have h3 : (1:ℤ) ≤ (r:ℤ) - 1 := by
      have : (2:ℤ) ≤ r := by exact_mod_cast hr
      linarith
    simp only [Nat.cast_zero, mul_zero, zero_sub, Nat.cast_one, mul_one]
    rw [(even_two_mul n).neg_one_pow]
    exact one_le_pow₀ h3
  have hb := alt_bound (fun j => ((r:ℤ) * (j:ℤ) - 1) ^ (2 * n)) h0 (fun j => fconv r n hn j) M'
  have hf0 : ((r:ℤ) * ((0:ℕ):ℤ) - 1) ^ (2 * n) = 1 := by
    simp only [Nat.cast_zero, mul_zero, zero_sub]
    exact (even_two_mul n).neg_one_pow
  rw [hf0] at hb
  have hc : ((r ^ (m - 1) : ℕ) : ℤ) = (M' : ℤ) + 1 := by exact_mod_cast hM'
  have hrhs : OMA.S_mo_314219_c2.rhs r m n = 2 * (-1) ^ (M' + 1) *
      ∑ j ∈ Icc 1 (M' + 1), (-1 : ℤ) ^ j * ((r:ℤ) * (j:ℤ) - 1) ^ (2 * n) := by
    unfold OMA.S_mo_314219_c2.rhs; rw [hpar, hM']
  rw [hrhs, hc]
  have e1 : (r:ℤ) * ((M':ℤ) + 1) - r - 1 = r * M' - 1 := by ring
  rw [e1]
  have hcast : (((M' + 1 : ℕ)) : ℤ) = (M':ℤ) + 1 := by push_cast; ring
  rw [hcast] at hb
  rcases neg_one_pow_eq_or ℤ (M' + 1) with hs | hs <;> rw [hs] at hb ⊢ <;>
    constructor <;> linarith [hb.1, hb.2]

theorem part3 (r n : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    (fun m : ℕ => (OMA.S_mo_314219_c2.lhs r m n : ℝ)) ~[atTop]
      (fun m : ℕ => (OMA.S_mo_314219_c2.rhs r m n : ℝ)) := by
  have hd : (E 0 : ℝ) * ((2 * n).choose (2 * 0) : ℝ) = 1 := by
    simp [E, OMA.S_mo_314219_c2.euler]
  have hpow : Tendsto (fun m : ℕ => r ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by omega)
  have hl : (fun m : ℕ => (OMA.S_mo_314219_c2.lhs r m n : ℝ)) ~[atTop]
      fun m : ℕ => ((r ^ m : ℕ) : ℝ) ^ (2 * n) :=
    ((P_equiv n hn (fun j => (E j : ℝ) * ((2 * n).choose (2 * j) : ℝ)) hd).comp_tendsto
      hpow).congr_left (Eventually.of_forall fun m => (lhsP r m n).symm)
  have hrr : (fun m : ℕ => (OMA.S_mo_314219_c2.rhs r m n : ℝ)) ~[atTop]
      fun m : ℕ => ((r : ℝ) * ((r ^ (m - 1) : ℕ) : ℝ)) ^ (2 * n) := by
    apply sq n hn (fun _ => r) (fun m => r ^ (m - 1)) (hpow.comp (tendsto_sub_atTop_nat 1))
      (Eventually.of_forall fun _ => by omega)
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hZ := rhs_boundsZ r m n hr hm hn
    exact ⟨by exact_mod_cast hZ.1, by exact_mod_cast hZ.2⟩
  refine hl.trans (IsEquivalent.symm (hrr.congr_right ?_))
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h3 : r * r ^ (m - 1) = r ^ m := by rw [← pow_succ']; congr 1; omega
  rw [← h3, Nat.cast_mul]

theorem part4 (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (fun r : ℕ => (OMA.S_mo_314219_c2.lhs r m n : ℝ)) ~[atTop]
      (fun r : ℕ => (OMA.S_mo_314219_c2.rhs r m n : ℝ)) := by
  have hd : (E 0 : ℝ) * ((2 * n).choose (2 * 0) : ℝ) = 1 := by
    simp [E, OMA.S_mo_314219_c2.euler]
  have hl : (fun r : ℕ => (OMA.S_mo_314219_c2.lhs r m n : ℝ)) ~[atTop]
      fun r : ℕ => ((r ^ m : ℕ) : ℝ) ^ (2 * n) :=
    ((P_equiv n hn (fun j => (E j : ℝ) * ((2 * n).choose (2 * j) : ℝ)) hd).comp_tendsto
      (tendsto_pow_atTop (α := ℕ) (by omega : m ≠ 0))).congr_left
        (Eventually.of_forall fun r => (lhsP r m n).symm)
  have hrr : (fun r : ℕ => (OMA.S_mo_314219_c2.rhs r m n : ℝ)) ~[atTop]
      fun r : ℕ => ((r : ℝ) * ((r ^ (m - 1) : ℕ) : ℝ)) ^ (2 * n) := by
    apply sq n hn (fun r => r) (fun r => r ^ (m - 1))
      (tendsto_pow_atTop (α := ℕ) (by omega : m - 1 ≠ 0)) (eventually_ge_atTop 1)
    filter_upwards [eventually_ge_atTop 2] with r hr
    have hZ := rhs_boundsZ r m n hr hm hn
    exact ⟨by exact_mod_cast hZ.1, by exact_mod_cast hZ.2⟩
  refine hl.trans (IsEquivalent.symm (hrr.congr_right (Eventually.of_forall fun r => ?_)))
  have h3 : r * r ^ (m - 1) = r ^ m := by rw [← pow_succ']; congr 1; omega
  show ((r : ℝ) * ((r ^ (m - 1) : ℕ) : ℝ)) ^ (2 * n) = ((r ^ m : ℕ) : ℝ) ^ (2 * n)
  rw [← h3, Nat.cast_mul]

end MO314219F

theorem OMA.solution : type_of% @OMA.S_mo_314219_c2.main := by
  refine ⟨fun m n hm => MO314219F.part1 m n hm, fun m r hm hr => ?_,
    fun r n hr hn => MO314219F.part3 r n hr hn, fun m n hm hn => MO314219F.part4 m n hm hn⟩
  constructor
  · intro h
    by_contra hne
    exact MO314219F.odd_contra r m hm (Nat.not_even_iff_odd.mp hne) h
  · intro he
    exact MO314219F.part2_even m r hm hr he
