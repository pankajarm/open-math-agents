import OMAStatements.S_mo_73538
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_73538.main := by
  intro p hp a
  have key : ∀ (q : MvPolynomial (Fin 3) ℝ) (x v : Fin 3 → ℝ) (t : ℝ),
      (OMA.S_mo_73538.linePolynomial q x v).eval t = MvPolynomial.eval (x + t • v) q := by
    intro q x v t
    induction q using MvPolynomial.induction_on with
    | C c => simp [OMA.S_mo_73538.linePolynomial]
    | add q r hq hr => simp_all [OMA.S_mo_73538.linePolynomial]
    | mul_X q i hq =>
      simp_all [OMA.S_mo_73538.linePolynomial]
      left; ring
  intro x hx y hy s r hs hr hsr
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  set q := OMA.S_mo_73538.linePolynomial p x (y - x) with hq
  have hd1 : deriv (fun t => q.eval t) = fun t => q.derivative.eval t := by
    funext t; exact Polynomial.deriv q
  have hconv : ConvexOn ℝ Set.univ (fun t => q.eval t) := by
    apply convexOn_univ_of_deriv2_nonneg (Polynomial.differentiable q)
    · rw [hd1]; exact Polynomial.differentiable _
    · intro t
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
      rw [hd1, Polynomial.deriv]
      exact hp x (y - x) t
  have h := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) hs hr hsr
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
  rw [key, key, key] at h
  have e1 : s • x + r • y = x + r • (y - x) := by
    have hs' : s = 1 - r := by linarith
    subst hs'
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [e1]
  have e0 : x + (0:ℝ) • (y - x) = x := by simp
  have e2 : x + (1:ℝ) • (y - x) = y := by simp
  rw [e0, e2] at h
  have hsa : s * a + r * a = a := by rw [← add_mul, hsr, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy hr]

