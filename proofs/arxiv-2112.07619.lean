import OMAStatements.S_arxiv_2112_07619
import Mathlib

namespace OMA.W210

open Polynomial

theorem charpoly_eq : OMA.S_arxiv_2112_07619.A.charpoly = X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - 2 * X + 1 := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.charmatrix_apply, OMA.S_arxiv_2112_07619.A,
    Matrix.submatrix, Fin.succAbove, Matrix.diagonal]
  ring

theorem phi_sq : OMA.S_arxiv_2112_07619.φ ^ 2 = OMA.S_arxiv_2112_07619.φ + 1 := by
  unfold OMA.S_arxiv_2112_07619.φ
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  nlinarith [h]

theorem phi_pos : 1 < OMA.S_arxiv_2112_07619.φ := by
  unfold OMA.S_arxiv_2112_07619.φ
  have : (1:ℝ) < Real.sqrt 5 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem phi_lt : OMA.S_arxiv_2112_07619.φ < 2 := by
  unfold OMA.S_arxiv_2112_07619.φ
  have : Real.sqrt 5 < 3 := by
    rw [show (3:ℝ) = Real.sqrt 9 by rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem lam_root : OMA.S_arxiv_2112_07619.lam ^ 4 - 2 * OMA.S_arxiv_2112_07619.lam ^ 3
    - 2 * OMA.S_arxiv_2112_07619.lam ^ 2 - 2 * OMA.S_arxiv_2112_07619.lam + 1 = 0 := by
  have hp := phi_sq
  have h1 := phi_pos
  set φ := OMA.S_arxiv_2112_07619.φ
  have hs : Real.sqrt φ ^ 2 = φ := Real.sq_sqrt (by linarith)
  have key : OMA.S_arxiv_2112_07619.lam ^ 2 - 2 * φ * OMA.S_arxiv_2112_07619.lam + 1 = 0 := by
    unfold OMA.S_arxiv_2112_07619.lam
    linear_combination hs - hp
  have fac : ∀ x : ℝ, x ^ 4 - 2 * x ^ 3 - 2 * x ^ 2 - 2 * x + 1 =
      (x ^ 2 - 2 * φ * x + 1) * (x ^ 2 - (2 - 2 * φ) * x + 1) := by
    intro x; linear_combination (4 * x ^ 2) * hp
  rw [fac, key, zero_mul]

theorem root_bound (z : ℂ) (hz : z ^ 4 - 2 * z ^ 3 - 2 * z ^ 2 - 2 * z + 1 = 0) :
    ‖z‖ ≤ OMA.S_arxiv_2112_07619.lam := by
  have hp := phi_sq
  have h1 := phi_pos
  have h2 := phi_lt
  unfold OMA.S_arxiv_2112_07619.lam
  set φ := OMA.S_arxiv_2112_07619.φ
  set s := Real.sqrt φ with hsdef
  have hs : s ^ 2 = φ := Real.sq_sqrt (by linarith)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have hpC : (φ : ℂ) ^ 2 = φ + 1 := by exact_mod_cast hp
  have fac : (z ^ 2 - 2 * φ * z + 1) * (z ^ 2 - (2 - 2 * φ) * z + 1) = 0 := by
    rw [← hz]; linear_combination (-4 * z ^ 2) * hpC
  have hn : ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; ring
  rw [hn, Real.sqrt_le_left (by positivity)]
  rcases mul_eq_zero.1 fac with h | h
  · have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [pow_two] at hre him
    have hy : z.im = 0 := by
      have : z.im * (2 * z.re - 2 * φ) = 0 := by linear_combination him
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · have hx : z.re = φ := by linarith
        rw [hx] at hre
        nlinarith [sq_nonneg z.im]
    rw [hy] at hre ⊢
    have : (z.re - φ) ^ 2 = s ^ 2 := by nlinarith
    have : |z.re - φ| = s := by
      rw [← abs_of_nonneg s0]; exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 this
    have := abs_le.1 (le_of_eq this)
    nlinarith
  · have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [pow_two] at hre him
    have hy : 2 * z.re = 2 - 2 * φ := by
      have : z.im * (2 * z.re - (2 - 2 * φ)) = 0 := by linear_combination him
      rcases mul_eq_zero.1 this with h | h
      · exfalso
        rw [h] at hre
        nlinarith [sq_nonneg (2 * z.re - (2 - 2 * φ))]
      · linarith
    have : z.re ^ 2 + z.im ^ 2 = 1 := by nlinarith
    nlinarith

end OMA.W210

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_07619.main :=
  ⟨OMA.W210.charpoly_eq, OMA.W210.lam_root, OMA.W210.root_bound⟩
