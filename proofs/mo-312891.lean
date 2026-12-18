import OMAStatements.S_mo_312891
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem OMA.helper_312891_algebra (k P : ℝ) (hk : 0 ≤ k) (hP : 0 ≤ P)
    (h : k * Real.exp (-(1 / 2)) ≤ Real.sqrt P * Real.exp (1 / 2)) :
    k ^ 2 ≤ Real.exp (5 / 2) * P := by
  have e1 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have h2 : k ≤ Real.sqrt P * (Real.exp (1 / 2) * Real.exp (1 / 2)) := by
    have := mul_le_mul_of_nonneg_right h hpos.le
    calc k = k * Real.exp (-(1 / 2)) * Real.exp (1 / 2) := by rw [mul_assoc, e1, mul_one]
      _ ≤ _ := this
      _ = _ := by ring
  have e2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [e2] at h2
  have hs : 0 ≤ Real.sqrt P := Real.sqrt_nonneg _
  have h3 : k ^ 2 ≤ (Real.sqrt P * Real.exp 1) ^ 2 := pow_le_pow_left₀ hk h2 2
  have h4 : (Real.sqrt P * Real.exp 1) ^ 2 = P * Real.exp 2 := by
    rw [mul_pow, Real.sq_sqrt hP, ← Real.exp_nat_mul]; norm_num
  have h5 : Real.exp 2 ≤ Real.exp (5 / 2) := Real.exp_le_exp.mpr (by norm_num)
  have hP' : P * Real.exp 2 ≤ P * Real.exp (5 / 2) := mul_le_mul_of_nonneg_left h5 hP
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_312891.main := by
  intro n X _ _ μ _ K e hd hK hInt hH hTr hmono he0 he1 k hk
  -- pointwise bound on the diagonal
  have hdiag : ∀ t s : ℝ, 0 < t → 0 < s → ∀ x,
      K t x x ≤ Real.sqrt ((1 + s / t) ^ n) * Real.exp (Real.pi ^ 2 / (4 * s)) := by
    intro t s ht hs x
    set C := Real.sqrt ((1 + s / t) ^ n) * Real.exp (Real.pi ^ 2 / (4 * s)) with hC
    have hts : 0 < t + s := by linarith
    have hb : ∀ y, K t x x ≤ C * K (t + s) x y := by
      intro y
      have h1 := hH t s ht hs x y
      have hdy : dist x y ^ 2 ≤ Real.pi ^ 2 :=
        pow_le_pow_left₀ dist_nonneg (hd x y) 2
      have h2 : Real.exp (dist x y ^ 2 / (4 * s)) ≤ Real.exp (Real.pi ^ 2 / (4 * s)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hdy (by linarith))
      have h3 : 0 ≤ K (t + s) x y := hK _ hts x y
      have h4 : 0 ≤ Real.sqrt ((1 + s / t) ^ n) := Real.sqrt_nonneg _
      calc K t x x ≤ _ := h1
        _ ≤ C * K (t + s) x y := by
          rw [hC]
          apply mul_le_mul_of_nonneg_right _ h3
          exact mul_le_mul_of_nonneg_left h2 h4
    obtain ⟨hi, h1⟩ := hInt (t + s) hts x
    have := integral_mono (μ := μ) (integrable_const (K t x x)) (hi.const_mul C) hb
    rw [integral_const_mul, h1] at this
    simpa using this
  -- trace bound
  have htrace : ∀ t s : ℝ, 0 < t → 0 < s →
      ∫ x, K t x x ∂μ ≤ Real.sqrt ((1 + s / t) ^ n) * Real.exp (Real.pi ^ 2 / (4 * s)) := by
    intro t s ht hs
    have := integral_mono (μ := μ) (hTr t ht).1
      (integrable_const (Real.sqrt ((1 + s / t) ^ n) * Real.exp (Real.pi ^ 2 / (4 * s))))
      (hdiag t s ht hs)
    simpa using this
  -- lower bound for the trace
  have hlow : ∀ t : ℝ, 0 < t →
      ((k : ℝ) + 1) * Real.exp (-(t * e k)) ≤ ∫ x, K t x x ∂μ := by
    intro t ht
    have hs := sum_le_hasSum (Finset.range (k + 1)) (fun i _ => (Real.exp_pos _).le) (hTr t ht).2
    refine le_trans ?_ hs
    have : ∀ j ∈ Finset.range (k + 1), Real.exp (-(t * e k)) ≤ Real.exp (-(t * e j)) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have := hmono hjk
      apply Real.exp_le_exp.mpr
      nlinarith
    have hsum := Finset.sum_le_sum this
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    push_cast at hsum
    linarith
  have hEk : 0 < e k := lt_of_lt_of_le he1 (hmono hk)
  set E := e k with hE
  have ht : 0 < 1 / (2 * E) := by positivity
  have hs : 0 < Real.pi ^ 2 / 2 := by positivity
  have key := le_trans (hlow _ ht) (htrace _ _ ht hs)
  have r1 : 1 / (2 * E) * E = 1 / 2 := by field_simp
  have r2 : Real.pi ^ 2 / 2 / (1 / (2 * E)) = Real.pi ^ 2 * E := by field_simp
  have r3 : Real.pi ^ 2 / (4 * (Real.pi ^ 2 / 2)) = 1 / 2 := by
    have : Real.pi ^ 2 ≠ 0 := by positivity
    field_simp; ring
  rw [r1, r2, r3] at key
  have hP : 0 ≤ (1 + Real.pi ^ 2 * E) ^ n := by positivity
  exact OMA.helper_312891_algebra _ _ (by positivity) hP key
