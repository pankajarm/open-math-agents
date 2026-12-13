import OMAStatements.S_mo_490693
import Mathlib
-- Credit: @pankajarm

namespace OMA.X490693

theorem entry {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) (lam : ℂ)
    (h : Matrix.diagonal d * X * Matrix.diagonal (fun i => (d i)⁻¹) = lam • X) (i j : Fin n) :
    d i * X i j * (d j)⁻¹ = lam * X i j := by
  have := congrFun (congrFun h i) j
  simpa [Matrix.diagonal_mul, Matrix.mul_diagonal] using this

theorem ratio {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) (hd : ∀ i, d i ≠ 0)
    (lam : ℂ)
    (h : Matrix.diagonal d * X * Matrix.diagonal (fun i => (d i)⁻¹) = lam • X) (i j i₀ j₀ : Fin n)
    (hij : X i j ≠ 0) (h0 : X i₀ j₀ ≠ 0) : d i * d j₀ = d i₀ * d j := by
  have e1 := entry X d lam h i j
  have e2 := entry X d lam h i₀ j₀
  have hdj := hd j
  have hdj0 := hd j₀
  have a1 : d i = lam * d j := by
    have e1' : (d i - lam * d j) * X i j = 0 := by
      have q : d i * X i j = lam * X i j * d j := by rw [← e1]; field_simp
      linear_combination q
    rcases mul_eq_zero.mp e1' with h' | h'
    · linear_combination h'
    · exact absurd h' hij
  have a2 : d i₀ = lam * d j₀ := by
    have e2' : (d i₀ - lam * d j₀) * X i₀ j₀ = 0 := by
      have q : d i₀ * X i₀ j₀ = lam * X i₀ j₀ * d j₀ := by rw [← e2]; field_simp
      linear_combination q
    rcases mul_eq_zero.mp e2' with h' | h'
    · linear_combination h'
    · exact absurd h' h0
  rw [a1, a2]; ring

theorem fwd {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : ∀ i j : Fin n, i ≤ j → X i j = 0)
    (hne : X ≠ 0)
    (H : ∀ d : Fin n → ℂ, (∀ i, d i ≠ 0) →
          ∃ lam : ℂ, Matrix.diagonal d * X * Matrix.diagonal (fun i => (d i)⁻¹) = lam • X) :
    ∃ i₀ j₀ : Fin n, j₀ < i₀ ∧ X i₀ j₀ ≠ 0 ∧
          ∀ i j : Fin n, (i ≠ i₀ ∨ j ≠ j₀) → X i j = 0 := by
  obtain ⟨i₀, j₀, h0⟩ : ∃ i₀ j₀, X i₀ j₀ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (Matrix.ext hc)
  have hlt : j₀ < i₀ := by
    by_contra hc; push Not at hc; exact h0 (hX _ _ hc)
  refine ⟨i₀, j₀, hlt, h0, ?_⟩
  intro i j hor
  by_contra hij
  have hlt' : j < i := by
    by_contra hc; push Not at hc; exact hij (hX _ _ hc)
  have key : ∀ m : Fin n, (if i = m then (2:ℂ) else 1) * (if j₀ = m then (2:ℂ) else 1) =
      (if i₀ = m then (2:ℂ) else 1) * (if j = m then (2:ℂ) else 1) := by
    intro m
    obtain ⟨lam, hl⟩ := H (fun k => if k = m then (2:ℂ) else 1) (fun k => by split_ifs <;> norm_num)
    exact ratio X _ (fun k => by split_ifs <;> norm_num) lam hl i j i₀ j₀ hij h0
  have k1 := key i₀
  have k2 := key j₀
  have hne1 : j₀ ≠ i₀ := ne_of_lt hlt
  have hne2 : j ≠ i := ne_of_lt hlt'
  rcases hor with h | h
  · -- m = i₀ : LHS has i ≠ i₀
    simp only [h, hne1, if_true, if_false] at k1
    split_ifs at k1 with hj <;> norm_num at k1
  · simp only [hne1.symm, if_true, if_false] at k2
    split_ifs at k2 <;> norm_num at k2

end OMA.X490693

theorem OMA.solution : type_of% @OMA.S_mo_490693.main := by
  intro n X hX hne
  constructor
  · exact OMA.X490693.fwd X hX hne
  · rintro ⟨i₀, j₀, _, h0, hrest⟩ d hd
    refine ⟨d i₀ * (d j₀)⁻¹, ?_⟩
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = i₀ ∧ j = j₀
    · obtain ⟨rfl, rfl⟩ := hij; ring
    · have : X i j = 0 := hrest i j (by tauto)
      rw [this]; ring
