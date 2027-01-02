import OMAStatements.S_arxiv_2306_10633_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2306_10633_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_10633_c2.main := by
  intro p q x y hp hq unit contact D A
  have hx : (p+q)*Complex.normSq x = q := by
    linarith [congrArg (fun t : ℝ => q*t) unit]
  have hy : (p+q)*Complex.normSq y = p := by
    linarith [congrArg (fun t : ℝ => p*t) unit]
  have nx : x ≠ 0 := by
    intro h
    rw [h, Complex.normSq_zero, mul_zero] at hx
    exact hq.ne hx
  have ny : y ≠ 0 := by
    intro h
    rw [h, Complex.normSq_zero, mul_zero] at hy
    exact hp.ne hy
  have factor : D = -Complex.I * ((p+q : ℝ) : ℂ) * x * y := by
    rw [Complex.ofReal_add]
    unfold D speedDet
    ring
  have nz : D ≠ 0 := by
    rw [factor]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (add_pos hp hq).ne')) nx) ny
  have rot : x*A.2 - y*A.1 = Complex.I * ((p-q : ℝ) : ℂ) * D := by
    rw [factor, Complex.ofReal_add, Complex.ofReal_sub]
    dsimp [A, accel]
    calc
      _ = ((p : ℂ)^2-(q : ℂ)^2)*x*y := by ring
      _ = -Complex.I^2 * (((p : ℂ)^2-(q : ℂ)^2)*x*y) := by simp [Complex.I_sq]
      _ = _ := by ring
  refine ⟨hx,hy,nz,rot,?_,?_⟩
  · rw [rot]
    simp [mul_eq_zero, nz, sub_eq_zero]
  · rintro rfl
    rfl
