import OMAStatements.S_arxiv_2312_06023_c2
import Mathlib

open scoped Matrix Matrix.Norms.L2Operator

namespace W2312_06023

theorem hstar {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℂ} {f' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (h : HasDerivAt f f' t) : HasDerivAt (fun s => (f s)ᴴ) (f')ᴴ t := by
  have := h.star
  simpa [Matrix.star_eq_conjTranspose] using this

end W2312_06023

open W2312_06023 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_06023_c2.main := by
  intro n L A U u u' hA hU hU0 hu hunit hu0 huL
  have hunit' : ∀ t, u t * (u t)ᴴ = 1 := fun t => mul_eq_one_comm.mp (hunit t)
  -- derivative identity from unitarity of the gauge
  have hskew : ∀ t, (u' t)ᴴ * u t + (u t)ᴴ * u' t = 0 := by
    intro t
    have h1 := (hstar (hu t)).mul (hu t)
    have h2 : (fun s => (u s)ᴴ * u s) = fun _ => (1 : Matrix (Fin n) (Fin n) ℂ) := funext hunit
    have h3 : HasDerivAt (fun s => (u s)ᴴ * u s) 0 t := by
      rw [h2]; exact hasDerivAt_const t _
    exact h1.unique h3
  have hu'H : ∀ t, (u' t)ᴴ = -((u t)ᴴ * u' t * (u t)ᴴ) := by
    intro t
    have h := congrArg (· * (u t)ᴴ) (hskew t)
    simp only [add_mul, zero_mul, Matrix.mul_assoc, hunit' t, Matrix.mul_one] at h
    rw [eq_neg_iff_add_eq_zero, Matrix.mul_assoc]; exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- unitarity of the fundamental solution
    have hd : ∀ t, HasDerivAt (fun s => (U s)ᴴ * U s) 0 t := by
      intro t
      have h1 := (hstar (hU t)).mul (hU t)
      refine h1.congr_deriv ?_
      simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hA t]
      simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
      abel
    intro t
    have hdiff : Differentiable ℝ (fun s => (U s)ᴴ * U s) := fun s => (hd s).differentiableAt
    have hconst := is_const_of_deriv_eq_zero hdiff (fun s => (hd s).deriv) t 0
    rw [hconst, hU0, Matrix.conjTranspose_one, Matrix.mul_one]
  · intro t
    simp only [OMA.S_arxiv_2312_06023_c2.gauge]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA t]
    have := hskew t
    rw [neg_add, ← eq_neg_iff_add_eq_zero.mpr this]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · intro t
    have h1 := (hstar (hu t)).mul (hU t)
    refine h1.congr_deriv ?_
    simp only [OMA.S_arxiv_2312_06023_c2.gauge]
    rw [hu'H t]
    have e : (u t)ᴴ * A t * u t * ((u t)ᴴ * U t) = (u t)ᴴ * (A t * U t) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (u t), hunit' t, Matrix.one_mul, Matrix.mul_assoc]
    rw [Matrix.add_mul, e]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, neg_add]
  · rw [hu0, hU0, Matrix.conjTranspose_one, Matrix.mul_one]
  · rw [huL, Matrix.conjTranspose_one, Matrix.one_mul]
