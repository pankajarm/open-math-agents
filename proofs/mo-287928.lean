import OMAStatements.S_mo_287928
import Mathlib

theorem OMA.aux269_errorSq_eq (d : Fin 3 → ℝ) (μ ν : ℝ) (w : Fin 3 → ℝ) :
    OMA.S_mo_287928.errorSq d μ ν w =
      ((d 0 - μ)^2 + (d 1 - μ)^2 + (d 2 - μ)^2)
      - 2*(ν-μ)*((d 0 - μ)*w 0^2 + (d 1 - μ)*w 1^2 + (d 2 - μ)*w 2^2)
      + (ν-μ)^2*(w 0^2 + w 1^2 + w 2^2)^2 := by
  unfold OMA.S_mo_287928.errorSq
  simp [Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  ring

theorem OMA.aux269_key (a b c : ℝ) (h1 : (a-b)^2 ≤ (a-c)^2) (h2 : (a-b)^2 ≤ (b-c)^2) :
      OMA.S_mo_287928.errorSq ![a,b,c] ((a+b)/2) c ![0,0,1] = (a-b)^2/2 ∧
      ∀ (μ ν : ℝ) (w : Fin 3 → ℝ), (∑ i, w i ^ 2) = 1 →
        (a-b)^2/2 ≤ OMA.S_mo_287928.errorSq ![a,b,c] μ ν w := by
  refine ⟨?_, ?_⟩
  · rw [OMA.aux269_errorSq_eq]
    simp
    ring
  · intro μ ν w hw
    rw [OMA.aux269_errorSq_eq]
    simp only [Fin.sum_univ_three] at hw
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [hw]
    set p0 := w 0 ^ 2 with hp0
    set p1 := w 1 ^ 2 with hp1
    set p2 := w 2 ^ 2 with hp2
    have q0 : 0 ≤ p0 := sq_nonneg _
    have q1 : 0 ≤ p1 := sq_nonneg _
    have q2 : 0 ≤ p2 := sq_nonneg _
    set e0 := a - μ
    set e1 := b - μ
    set e2 := c - μ
    set S := e0*p0 + e1*p1 + e2*p2 with hS
    have hcs : S^2 ≤ p0*e0^2 + p1*e1^2 + p2*e2^2 := by
      have : p0*e0^2 + p1*e1^2 + p2*e2^2 - S^2 =
          p0*p1*(e0-e1)^2 + p0*p2*(e0-e2)^2 + p1*p2*(e1-e2)^2 := by
        have h3 : p2 = 1 - p0 - p1 := by linarith
        rw [hS, h3]; ring
      nlinarith [mul_nonneg (mul_nonneg q0 q1) (sq_nonneg (e0-e1)),
        mul_nonneg (mul_nonneg q0 q2) (sq_nonneg (e0-e2)),
        mul_nonneg (mul_nonneg q1 q2) (sq_nonneg (e1-e2))]
    have hab : (a-b)^2 = (e0-e1)^2 := by ring
    have hac : (a-c)^2 = (e0-e2)^2 := by ring
    have hbc : (b-c)^2 = (e1-e2)^2 := by ring
    have k01 : (a-b)^2/2 ≤ e0^2 + e1^2 := by nlinarith [sq_nonneg (e0+e1)]
    have k02 : (a-b)^2/2 ≤ e0^2 + e2^2 := by nlinarith [sq_nonneg (e0+e2)]
    have k12 : (a-b)^2/2 ≤ e1^2 + e2^2 := by nlinarith [sq_nonneg (e1+e2)]
    have hsum : p0 + p1 + p2 = 1 := hw
    have hv : (a-b)^2/2 ≤ p0*(e1^2+e2^2) + p1*(e0^2+e2^2) + p2*(e0^2+e1^2) := by
      nlinarith [mul_le_mul_of_nonneg_left k12 q0, mul_le_mul_of_nonneg_left k02 q1,
        mul_le_mul_of_nonneg_left k01 q2]
    have hE : (a-b)^2/2 ≤ e0^2+e1^2+e2^2 - S^2 := by
      have : p0*(e1^2+e2^2) + p1*(e0^2+e2^2) + p2*(e0^2+e1^2)
          = (p0+p1+p2)*(e0^2+e1^2+e2^2) - (p0*e0^2 + p1*e1^2 + p2*e2^2) := by ring
      rw [hsum, one_mul] at this
      linarith
    have hS2 : (ν - μ - S)^2 = (ν-μ)^2 - 2*(ν-μ)*S + S^2 := by ring
    have := sq_nonneg (ν - μ - S)
    rw [hS2] at this
    show (a-b)^2/2 ≤ (e0^2+e1^2+e2^2) - 2*(ν-μ)*S + (ν-μ)^2*1^2
    rw [one_pow, mul_one]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_287928.main := by
  intro A hA σ
  exact OMA.aux269_key _ _ _
