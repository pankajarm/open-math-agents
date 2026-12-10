import OMAStatements.S_mo_249457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_249457.main := by
  rintro ⟨C, hC⟩
  set m : ℕ := ⌈12 * |C|⌉₊ + 1 with hm
  have hm1 : (1 : ℝ) ≤ m := by simp [hm]
  have hmC : 12 * |C| < (m : ℝ) + 1 := by
    have := Nat.le_ceil (12 * |C|)
    simp only [hm, Nat.cast_add, Nat.cast_one]; linarith
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  set u : ℝ → ℝ := fun x => (1 - (1 - x) ^ (m + 1) - x) / ((m : ℝ) + 1) with hu
  have hd : ∀ x, HasDerivAt u ((1 - x) ^ m - 1 / ((m : ℝ) + 1)) x := by
    intro x
    have h1 := ((hasDerivAt_id x).const_sub (1 : ℝ)).pow (m + 1)
    have := (((hasDerivAt_const x (1 : ℝ)).sub h1).sub (hasDerivAt_id x)).div_const ((m : ℝ) + 1)
    have h2 := this.congr_deriv (show _ = (1 - x) ^ m - 1 / ((m : ℝ) + 1) by
      simp only [id, Nat.add_sub_cancel]; push_cast; field_simp; ring)
    exact h2
  have hderiv : deriv u = fun x => (1 - x) ^ m - 1 / ((m : ℝ) + 1) := by
    funext x; exact (hd x).deriv
  have hsmooth : ContDiff ℝ ⊤ u := by
    rw [hu]; fun_prop
  have h0 : u 0 = 0 := by simp [hu]
  have h1 : u 1 = 0 := by simp [hu]
  have key := hC u hsmooth h0 h1
  rw [hderiv] at key
  beta_reduce at key
  -- bound the Sobolev quantity
  have hcont : Continuous (fun x => u x ^ 2 + deriv u x ^ 2) := by
    rw [hderiv, hu]; fun_prop
  have hS0 : 0 ≤ OMA.S_mo_249457.sobolevSq u := by
    unfold OMA.S_mo_249457.sobolevSq
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x _; positivity
  have hS : OMA.S_mo_249457.sobolevSq u ≤ 3 / ((m : ℝ) + 1) := by
    unfold OMA.S_mo_249457.sobolevSq
    have hg : ∫ x in (0 : ℝ)..1, ((1 - x) ^ (2 * m) + 2 / ((m : ℝ) + 1) ^ 2) =
        1 / (2 * (m : ℝ) + 1) + 2 / ((m : ℝ) + 1) ^ 2 := by
      rw [intervalIntegral.integral_add, intervalIntegral.integral_comp_sub_left
        (fun x : ℝ => x ^ (2 * m)), integral_pow]
      · simp
      · exact (by fun_prop : Continuous (fun x : ℝ => (1 - x) ^ (2 * m))).intervalIntegrable _ _
      · exact intervalIntegrable_const
    have hle : ∫ x in (0 : ℝ)..1, (u x ^ 2 + deriv u x ^ 2) ≤
        ∫ x in (0 : ℝ)..1, ((1 - x) ^ (2 * m) + 2 / ((m : ℝ) + 1) ^ 2) := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun x : ℝ => (1 - x) ^ (2 * m) + 2 / ((m : ℝ) + 1) ^ 2)).intervalIntegrable _ _)
      intro x hx
      obtain ⟨hx0, hx1⟩ := hx
      rw [hderiv]
      simp only [hu]
      have hy0 : 0 ≤ 1 - x := by linarith
      have hy1 : 1 - x ≤ 1 := by linarith
      have hp0 : 0 ≤ (1 - x) ^ m := pow_nonneg hy0 m
      have hq0 : 0 ≤ (1 - x) ^ (m + 1) := pow_nonneg hy0 _
      have hq1 : (1 - x) ^ (m + 1) ≤ 1 := pow_le_one₀ hy0 hy1
      have hA : ((1 - (1 - x) ^ (m + 1) - x) / ((m : ℝ) + 1)) ^ 2 ≤ 1 / ((m : ℝ) + 1) ^ 2 := by
        rw [div_pow, div_le_div_iff_of_pos_right (by positivity)]
        have : |1 - (1 - x) ^ (m + 1) - x| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        calc (1 - (1 - x) ^ (m + 1) - x) ^ 2 = |1 - (1 - x) ^ (m + 1) - x| ^ 2 := (sq_abs _).symm
          _ ≤ 1 ^ 2 := by gcongr
          _ = 1 := by norm_num
      have hB : ((1 - x) ^ m - 1 / ((m : ℝ) + 1)) ^ 2 ≤ (1 - x) ^ (2 * m) + 1 / ((m : ℝ) + 1) ^ 2 := by
        have e : (1 - x) ^ (2 * m) = ((1 - x) ^ m) ^ 2 := by ring
        rw [e]
        have : 0 ≤ (1 - x) ^ m * (1 / ((m : ℝ) + 1)) := by positivity
        have h2 : (1 / ((m : ℝ) + 1)) ^ 2 = 1 / ((m : ℝ) + 1) ^ 2 := by rw [div_pow, one_pow]
        nlinarith
      have : 2 / ((m : ℝ) + 1) ^ 2 = 1 / ((m : ℝ) + 1) ^ 2 + 1 / ((m : ℝ) + 1) ^ 2 := by ring
      linarith
    rw [hg] at hle
    have e1 : 1 / (2 * (m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      apply one_div_le_one_div_of_le hpos; linarith
    have e2 : 2 / ((m : ℝ) + 1) ^ 2 ≤ 2 / ((m : ℝ) + 1) := by
      apply div_le_div_of_nonneg_left (by norm_num) hpos; nlinarith
    have : 3 / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) + 2 / ((m : ℝ) + 1) := by ring
    linarith
  have hlhs : (1 : ℝ) / 4 ≤ ((1 - 0) ^ m - 1 / ((m : ℝ) + 1)) ^ 2 + ((1 - 1) ^ m - 1 / ((m : ℝ) + 1)) ^ 2 := by
    have : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
    have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    simp only [sub_zero, one_pow]
    nlinarith [sq_nonneg ((1 - 1 : ℝ) ^ m - 1 / ((m : ℝ) + 1))]
  have hCS : C * OMA.S_mo_249457.sobolevSq u ≤ |C| * (3 / ((m : ℝ) + 1)) := by
    calc C * OMA.S_mo_249457.sobolevSq u ≤ |C| * OMA.S_mo_249457.sobolevSq u :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hS0
      _ ≤ |C| * (3 / ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left hS (abs_nonneg C)
  have hfin : |C| * (3 / ((m : ℝ) + 1)) < 1 / 4 := by
    rw [mul_div_assoc', div_lt_div_iff₀ hpos (by norm_num)]; linarith
  linarith
