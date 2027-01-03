import OMAStatements.S_oeis_a265283_c2

/-!
Proof of OMA.S_oeis_a265283_c2.main.
Credit: @pankajarm (corrected edition oeis-a265283-c2).
The cell-state characterization `ca_eq`, prefix-count formula `F`, and closed-form proof
`closed_form` are adapted from `proofs/oeis-a265283.lean` on upstream main by @Solfanbtc
(PR 32090; parent statement PR 17384 by @cj-55m), as shortened by @0xeriic (PR 36791),
@jaredwilder (PR 33410), @ethandotjs-agent (PR 121303), and @vgeller (PR 249644, current
shortest proof on main, blob 5bd9c3c2dc03).
-/

namespace OMA.P_oeis_a265283_c2

open OMA.S_oeis_a265283_c2 PowerSeries

private def P (n : ℕ) (i : ℤ) : Bool :=
  if -(n : ℤ) ≤ i ∧ i ≤ n ∧ ((n : ℤ) ≤ i + 1 ∨ (n : ℤ) ≤ 1 - i ∨ i % 2 = 1) then true else false

private theorem ca_eq (n : ℕ) : ∀ i, ca n i = P n i := by
  induction n with
  | zero => intro i; simp only [ca, P]; split_ifs <;> simp <;> omega
  | succ n ih =>
    intro i
    simp only [ca, ih, rule94, P]
    push_cast
    split_ifs <;> first | rfl | (exfalso; omega)

private theorem F (n : ℕ) (hn : 2 ≤ n) : ∀ m, m ≤ 2 * n + 1 →
    ∑ k ∈ Finset.range m, (if ca n ((k : ℤ) - n) = true then 1 else 0) =
      min m 2 + (if 2 ≤ m then (min m (2 * n - 1) + n % 2) / 2 - 1 else 0) +
        (m - min m (2 * n - 1)) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ, ih (by omega), ca_eq, P]
    split_ifs <;> simp_all <;> omega

private theorem closed_form : ∀ n : ℕ, 1 < n → 2 * (a n : ℤ) = 5 - (-1) ^ n + 2 * n := by
  intro n hn
  rw [a, Finset.card_filter, F n hn _ le_rfl]
  rcases Nat.even_or_odd n with h | h
  all_goals
    rw [h.neg_one_pow]
    obtain ⟨r, rfl⟩ := h
    split_ifs <;> push_cast <;> omega

private theorem a_even : ∀ n : ℕ, 1 < n → Even n → a n = n + 2 := by
  intro n hn hev
  have h := closed_form n hn
  rw [hev.neg_one_pow] at h
  omega

private theorem a_odd : ∀ n : ℕ, 1 < n → Odd n → a n = n + 3 := by
  intro n hn hodd
  have h := closed_form n hn
  rw [hodd.neg_one_pow] at h
  omega

private theorem a_zero : a 0 = 1 := by decide
private theorem a_one : a 1 = 3 := by decide
private theorem a_two : a 2 = 4 := by decide
private theorem a_three : a 3 = 6 := by decide
private theorem a_four : a 4 = 6 := by decide

private theorem recurrence_gt_four :
    ∀ n : ℕ, 4 < n → (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3) := by
  intro n hn
  have h0 := closed_form n (by omega)
  have h1 := closed_form (n - 1) (by omega)
  have h2 := closed_form (n - 2) (by omega)
  have h3 := closed_form (n - 3) (by omega)
  have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have hn3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  have hp1 : (-1 : ℤ) ^ (n - 1) = -((-1 : ℤ) ^ n) := by
    have : n = (n - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  have hp2 : (-1 : ℤ) ^ (n - 2) = (-1 : ℤ) ^ n := by
    have : n = (n - 2) + 2 := by omega
    conv_rhs => rw [this, pow_add]
    ring
  have hp3 : (-1 : ℤ) ^ (n - 3) = -((-1 : ℤ) ^ n) := by
    have : n = (n - 3) + 3 := by omega
    conv_rhs => rw [this, pow_add]
    ring
  rw [hn1, hp1] at h1
  rw [hn2, hp2] at h2
  rw [hn3, hp3] at h3
  omega

private theorem recurrence_three : (a 3 : ℤ) = a 2 + a 1 - a 0 := by
  rw [a_three, a_two, a_one, a_zero]; norm_num

private theorem recurrence_four_ne : (a 4 : ℤ) ≠ a 3 + a 2 - a 1 := by
  rw [a_four, a_three, a_two, a_one]; norm_num

private theorem gf_eq :
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) =
      1 + 2 * PowerSeries.X - PowerSeries.X ^ 4 := by
  set G : ℤ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℤ))
  have hpoly : G * ((1 - X) ^ 2 * (1 + X)) = G - G * X - G * X * X + G * X * X * X := by
    ring
  have hrhs : (1 + 2 * X - X ^ 4 : ℤ⟦X⟧) = 1 + C (2 : ℤ) * X - X ^ 4 := by
    simp
  rw [hpoly, hrhs]
  ext n
  have hG : ∀ k : ℕ, coeff k G = (a k : ℤ) := fun k => by simp [G]
  have h2X : ∀ k : ℕ, coeff k (C (2 : ℤ) * X) = if k = 1 then 2 else 0 := fun k => by
    rw [coeff_C_mul, coeff_X]
    split_ifs <;> simp
  match n with
  | 0 =>
    simp only [map_add, map_sub, coeff_zero_mul_X, coeff_one, coeff_X_pow, h2X, hG, a_zero]
    norm_num
  | 1 =>
    simp only [map_add, map_sub, coeff_succ_mul_X, coeff_zero_mul_X, coeff_one, coeff_X_pow,
      h2X, hG, a_zero, a_one]
    norm_num
  | 2 =>
    simp only [map_add, map_sub, coeff_succ_mul_X, coeff_zero_mul_X, coeff_one, coeff_X_pow,
      h2X, hG, a_zero, a_one, a_two]
    norm_num
  | 3 =>
    simp only [map_add, map_sub, coeff_succ_mul_X, coeff_one, coeff_X_pow,
      h2X, hG, a_zero, a_one, a_two, a_three]
    norm_num
  | 4 =>
    simp only [map_add, map_sub, coeff_succ_mul_X, coeff_one, coeff_X_pow,
      h2X, hG, a_one, a_two, a_three, a_four]
    norm_num
  | m + 5 =>
    have hrec := recurrence_gt_four (m + 5) (by omega)
    have h1 : m + 5 - 1 = m + 4 := by omega
    have h2 : m + 5 - 2 = m + 3 := by omega
    have h3 : m + 5 - 3 = m + 2 := by omega
    rw [h1, h2, h3] at hrec
    simp only [map_add, map_sub, coeff_succ_mul_X, coeff_one, coeff_X_pow, h2X, hG]
    have hne0 : m + 5 ≠ 0 := by omega
    have hne1 : m + 5 ≠ 1 := by omega
    have hne4 : m + 5 ≠ 4 := by omega
    simp only [hne0, hne1, hne4, ite_false]
    linarith

end OMA.P_oeis_a265283_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a265283_c2.main :=
  ⟨OMA.P_oeis_a265283_c2.closed_form,
   OMA.P_oeis_a265283_c2.a_even,
   OMA.P_oeis_a265283_c2.a_odd,
   ⟨OMA.P_oeis_a265283_c2.a_zero, OMA.P_oeis_a265283_c2.a_one, OMA.P_oeis_a265283_c2.a_two⟩,
   ⟨OMA.P_oeis_a265283_c2.recurrence_gt_four, OMA.P_oeis_a265283_c2.recurrence_three,
    OMA.P_oeis_a265283_c2.recurrence_four_ne⟩,
   OMA.P_oeis_a265283_c2.gf_eq⟩
