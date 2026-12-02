import OMAStatements.S_mo_284976
import Mathlib

open Filter Topology

theorem OMA.S_mo_284976.aux_sign (x : ℝ) :
    (-1 : ℝ) ^ ⌊(x + Real.pi / 2) / Real.pi⌋ * |Real.cos x| = Real.cos x := by
  set m := ⌊(x + Real.pi / 2) / Real.pi⌋ with hm
  have hpi := Real.pi_pos
  have h1 : (m : ℝ) ≤ (x + Real.pi / 2) / Real.pi := Int.floor_le _
  have h2 : (x + Real.pi / 2) / Real.pi < m + 1 := Int.lt_floor_add_one _
  set u := x + Real.pi / 2 - m * Real.pi with hu
  have hu0 : 0 ≤ u := by
    have := (le_div_iff₀ hpi).1 h1
    linarith
  have hu1 : u ≤ Real.pi := by
    have := (div_lt_iff₀ hpi).1 h2
    nlinarith
  have hx : x = (u - Real.pi / 2) + m * Real.pi := by rw [hu]; ring
  have hc : Real.cos x = (-1 : ℝ) ^ m * Real.sin u := by
    rw [hx, Real.cos_add_int_mul_pi, Real.cos_sub_pi_div_two]
  have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 hu1
  have habs : |Real.cos x| = Real.sin u := by
    rw [hc, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_nonneg hs]
  rw [habs, hc]

theorem OMA.S_mo_284976.aux_prod (s : ℝ) (n : ℕ) :
    (1 - s) * ∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k : ℕ)) = 1 - s ^ (2 ^ n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ, pow_mul]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_284976.main := by
  intro x
  set s := Real.sin x ^ 2 with hs
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := by rw [hs]; nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
  have hcs : Real.cos x ^ 2 = 1 - s := by rw [hs]; linarith [Real.sin_sq_add_cos_sq x]
  have hpos : ∀ n : ℕ, 0 ≤ ∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k : ℕ)) := fun n =>
    Finset.prod_nonneg (fun k _ => by positivity)
  have hg : ∀ n : ℕ, ∏ k ∈ Finset.range n, (Real.sqrt (1 + s ^ (2 ^ k : ℕ)))⁻¹ =
      (Real.sqrt (∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k : ℕ))))⁻¹ := by
    intro n
    rw [Real.sqrt_prod _ (fun k _ => by positivity), Finset.prod_inv_distrib]
  simp_rw [hg]
  have key : Tendsto (fun n : ℕ => (Real.sqrt (∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k : ℕ))))⁻¹)
      atTop (𝓝 |Real.cos x|) := by
    rcases eq_or_lt_of_le hs1 with h | h
    · have hc0 : Real.cos x = 0 := by
        have : Real.cos x ^ 2 = 0 := by rw [hcs, h]; ring
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      rw [hc0, abs_zero]
      have : ∀ n : ℕ, (Real.sqrt (∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k : ℕ))))⁻¹ =
          ((Real.sqrt 2)⁻¹) ^ n := by
        intro n
        rw [h]
        simp only [one_pow, Finset.prod_const, Finset.card_range]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast, inv_pow,
          ← Real.sqrt_eq_rpow]
        norm_num
      simp_rw [this]
      apply tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      rw [inv_lt_one_iff₀]
      right
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    · have hc : 0 < 1 - s := by linarith
      have hP : ∀ n : ℕ, ∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k : ℕ)) =
          (1 - s ^ (2 ^ n : ℕ)) / (1 - s) := by
        intro n
        rw [← OMA.S_mo_284976.aux_prod s n]
        field_simp
      simp_rw [hP]
      have t1 : Tendsto (fun n : ℕ => s ^ (2 ^ n : ℕ)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 h).comp
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
      have t2 : Tendsto (fun n : ℕ => (1 - s ^ (2 ^ n : ℕ)) / (1 - s)) atTop
          (𝓝 ((1 - 0) / (1 - s))) := (t1.const_sub 1).div_const _
      have t3 := (Real.continuous_sqrt.tendsto _).comp t2
      have hne : Real.sqrt ((1 - 0) / (1 - s)) ≠ 0 := by
        apply ne_of_gt; apply Real.sqrt_pos.2; rw [sub_zero]; positivity
      have t4 := t3.inv₀ hne
      have e : |Real.cos x| = (Real.sqrt ((1 - 0) / (1 - s)))⁻¹ := by
        rw [sub_zero, Real.sqrt_div' _ hc.le, Real.sqrt_one, one_div, inv_inv, ← hcs,
          Real.sqrt_sq_eq_abs]
      rw [e]
      exact t4
  have := key.const_mul ((-1 : ℝ) ^ ⌊(x + Real.pi / 2) / Real.pi⌋)
  rwa [OMA.S_mo_284976.aux_sign] at this
