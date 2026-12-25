import OMAStatements.S_mo_514279
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_514279.main := by
  intro P α hα hrat
  have hC1 : 1 ≤ OMA.S_mo_514279.liouvilleConst P α := le_max_left _ _
  have hC0 : 0 < OMA.S_mo_514279.liouvilleConst P α := lt_of_lt_of_le one_pos hC1
  have key : ∀ (p : ℤ) (q : ℕ), 0 < q →
      1 / (OMA.S_mo_514279.liouvilleConst P α * (q : ℝ) ^ P.natDegree) ≤ |α - (p : ℝ) / (q : ℝ)| := by
    intro p q hq
    have hqR : (0:ℝ) < q := by exact_mod_cast hq
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    set x : ℝ := (p : ℝ) / q with hx
    have hqn : (1:ℝ) ≤ (q:ℝ) ^ P.natDegree := one_le_pow₀ hq1
    by_cases hfar : 1 ≤ |α - x|
    · refine le_trans ?_ hfar
      rw [div_le_one (by positivity)]
      exact one_le_mul_of_one_le_of_one_le hC1 hqn
    push Not at hfar
    have hev : ∀ y : ℝ, Polynomial.aeval y P
        = ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k : ℝ) * y ^ k := by
      intro y
      rw [Polynomial.aeval_eq_sum_range]
      simp [zsmul_eq_mul]
    have hint : ∃ z : ℤ, (z:ℝ) = (q:ℝ) ^ P.natDegree * Polynomial.aeval x P := by
      refine ⟨∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * p ^ k * (q:ℤ) ^ (P.natDegree - k), ?_⟩
      rw [hev, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' : k ≤ P.natDegree := by
        have := Finset.mem_range.mp hk; omega
      have : (q:ℝ) ^ P.natDegree = (q:ℝ) ^ (P.natDegree - k) * (q:ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk']
      rw [this, hx, div_pow]
      field_simp
    obtain ⟨z, hz⟩ := hint
    have hne : Polynomial.aeval x P ≠ 0 := hrat p q hq
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, Int.cast_zero] at hz
      exact (mul_ne_zero (by positivity) hne) hz.symm
    have h1 : (1:ℝ) ≤ (q:ℝ) ^ P.natDegree * |Polynomial.aeval x P| := by
      have : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz0
      rwa [hz, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (q:ℝ)^P.natDegree)] at this
    have hxb : |x| ≤ |α| + 1 := by
      have := abs_sub_abs_le_abs_sub x α
      rw [abs_sub_comm] at this
      linarith
    have hab : |α| ≤ |α| + 1 := by linarith
    have h2 : |Polynomial.aeval x P| ≤ OMA.S_mo_514279.liouvilleConst P α * |α - x| := by
      have : Polynomial.aeval x P = ∑ k ∈ Finset.range (P.natDegree + 1),
          (P.coeff k : ℝ) * (x ^ k - α ^ k) := by
        have : Polynomial.aeval x P = Polynomial.aeval x P - Polynomial.aeval α P := by
          rw [hα, sub_zero]
        rw [this, hev, hev, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [this]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun k _ => ?_)
      rw [abs_mul]
      have h3 : |x ^ k - α ^ k| ≤ |x - α| * k * (|α| + 1) ^ (k - 1) := by
        refine le_trans (abs_pow_sub_pow_le x α k) ?_
        have : max |x| |α| ≤ |α| + 1 := max_le hxb hab
        gcongr
      rw [abs_sub_comm x α] at h3
      refine le_trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) (le_of_eq ?_)
      ring
    rw [div_le_iff₀ (by positivity)]
    refine le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) (le_of_eq ?_))
    ring
  refine ⟨hC1, key, ?_⟩
  intro A hA p q hq h
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h1 := le_trans (key p q hq) h
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ] at h1
  have hqA : (q:ℝ) ≤ A * OMA.S_mo_514279.liouvilleConst P α := by
    have hpos : (0:ℝ) < (q:ℝ) ^ P.natDegree := by positivity
    have : (q:ℝ) ^ P.natDegree * q ≤ (q:ℝ) ^ P.natDegree * (A * OMA.S_mo_514279.liouvilleConst P α) := by
      refine le_trans h1 (le_of_eq ?_); ring
    exact le_of_mul_le_mul_left this hpos
  have h2 : |α - (p:ℝ)/q| ≤ A / q := by
    refine le_trans h ?_
    apply div_le_div_of_nonneg_left hA.le hqR
    exact le_self_pow₀ hq1 (by omega)
  have h3 : |(p:ℝ)| ≤ (A * OMA.S_mo_514279.liouvilleConst P α) * (|α| + A) := by
    have h4 : |(p:ℝ)/q| ≤ |α| + A := by
      have := abs_sub_abs_le_abs_sub ((p:ℝ)/q) α
      rw [abs_sub_comm] at this
      have : A / q ≤ A := div_le_self hA.le hq1
      linarith
    rw [abs_div, abs_of_pos hqR, div_le_iff₀ hqR] at h4
    refine le_trans h4 ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hqA (by positivity)
  have h5 : p.natAbs ≤ ⌊(A * OMA.S_mo_514279.liouvilleConst P α) * (|α| + A)⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h3
  unfold OMA.S_mo_514279.explicitSolutionBox
  simp only [Finset.mem_product, Finset.mem_Icc]
  refine ⟨by omega, hq, Nat.le_floor hqA⟩
