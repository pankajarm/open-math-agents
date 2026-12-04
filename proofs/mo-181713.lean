import OMAStatements.S_mo_181713
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181713.main := by
  intro g α hg hα s hs
  obtain ⟨C, hC⟩ := hg
  set σ := s.re with hσ
  let r : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 2 - σ)
  have hr_sum : Summable r := Real.summable_nat_rpow.2 (by linarith)
  have hr_nn : ∀ n, 0 ≤ r n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hx : ∀ n, 2 ≤ n → ∀ i, ‖α n i * Complex.cpow (n : ℂ) (-s)‖ ≤ r n := by
    intro n hn i
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have e : Complex.cpow (n : ℂ) (-s) = (n : ℂ) ^ (-s) := rfl
    rw [e, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    calc ‖α n i‖ * (n : ℝ) ^ (-s.re) ≤ Real.sqrt n * (n : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hα n hn i) (Real.rpow_nonneg hn0.le _)
      _ = r n := by
          simp only [r, Real.sqrt_eq_rpow, ← Real.rpow_add hn0, hσ]; ring_nf
  have hr_le : ∀ n, 2 ≤ n → r n ≤ 1 / 2 := by
    intro n hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    calc r n ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = 1 / n := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hr_sum.mul_left (C : ℝ))
    · split_ifs
      · exact Finset.sum_nonneg (fun i _ => norm_nonneg _)
      · exact le_refl 0
    · split_ifs with hn
      · calc ∑ i : Fin (g n), ‖α n i * Complex.cpow (n : ℂ) (-s)‖ ≤ ∑ _i : Fin (g n), r n :=
              Finset.sum_le_sum (fun i _ => hx n hn i)
          _ = (g n : ℝ) * r n := by simp
          _ ≤ C * r n := mul_le_mul_of_nonneg_right (by exact_mod_cast hC n) (hr_nn n)
      · exact mul_nonneg (Nat.cast_nonneg _) (hr_nn n)
  · let y : ℕ → ∀ n, Fin (g n) → ℂ := fun _ n i => (1 - α n i * Complex.cpow (n : ℂ) (-s))⁻¹ - 1
    let f : ℕ → ℂ := fun n =>
      (if 2 ≤ n then ∏ i : Fin (g n), (1 - α n i * Complex.cpow (n : ℂ) (-s))⁻¹ else 1) - 1
    have hfun : (fun n : ℕ =>
        if 2 ≤ n then ∏ i : Fin (g n), (1 - α n i * Complex.cpow (n : ℂ) (-s))⁻¹ else 1) =
        fun n => 1 + f n := by
      funext n; simp only [f]; ring
    rw [hfun]
    apply _root_.multipliable_one_add_of_summable
    have hy : ∀ n, 2 ≤ n → ∀ i, ‖y 0 n i‖ ≤ 2 * r n := by
      intro n hn i
      set x := α n i * Complex.cpow (n : ℂ) (-s)
      have hxn : ‖x‖ ≤ r n := hx n hn i
      have hxh : ‖x‖ ≤ 1 / 2 := hxn.trans (hr_le n hn)
      have h1x : (1 / 2 : ℝ) ≤ ‖1 - x‖ := by
        have := norm_sub_norm_le (1 : ℂ) x
        rw [norm_one] at this; linarith
      have hne : (1 - x) ≠ 0 := by
        intro h; rw [h, norm_zero] at h1x; norm_num at h1x
      have : y 0 n i = x / (1 - x) := by
        show (1 - x)⁻¹ - 1 = x / (1 - x)
        field_simp; ring
      rw [this, norm_div, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg x]
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (hr_sum.mul_left (2 * C * Real.exp (2 * C)))
    by_cases hn : 2 ≤ n
    · have hprod : f n = ∏ i : Fin (g n), (1 + y 0 n i) - 1 := by
        simp only [f, y, if_pos hn, add_sub_cancel]
      rw [hprod]
      have hS : ∑ i : Fin (g n), ‖y 0 n i‖ ≤ 2 * C * r n := by
        calc ∑ i : Fin (g n), ‖y 0 n i‖ ≤ ∑ _i : Fin (g n), 2 * r n :=
              Finset.sum_le_sum (fun i _ => hy n hn i)
          _ = (g n : ℝ) * (2 * r n) := by simp
          _ ≤ C * (2 * r n) := mul_le_mul_of_nonneg_right (by exact_mod_cast hC n)
              (by linarith [hr_nn n])
          _ = 2 * C * r n := by ring
      have hS0 : 0 ≤ ∑ i : Fin (g n), ‖y 0 n i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
      have hS2 : ∑ i : Fin (g n), ‖y 0 n i‖ ≤ 2 * C := by
        have : r n ≤ 1 := (hr_le n hn).trans (by norm_num)
        have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
        nlinarith
      refine (Finset.univ.norm_prod_one_add_sub_one_le _).trans ?_
      set S := ∑ i : Fin (g n), ‖y 0 n i‖
      have hexp : Real.exp S - 1 ≤ S * Real.exp S := by
        have := Real.add_one_le_exp (-S)
        have h2 : Real.exp (-S) * Real.exp S = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos S]
      calc Real.exp S - 1 ≤ S * Real.exp S := hexp
        _ ≤ (2 * C * r n) * Real.exp (2 * C) :=
            mul_le_mul hS (Real.exp_le_exp.2 hS2) (Real.exp_pos _).le
              (by have := hr_nn n; positivity)
        _ = 2 * C * Real.exp (2 * C) * r n := by ring
    · have : f n = 0 := by simp [f, hn]
      rw [this, norm_zero]
      have := hr_nn n
      positivity

