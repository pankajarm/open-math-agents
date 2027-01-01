import OMAStatements.S_arxiv_2205_04969_c2
import Mathlib

namespace WF03d

open Complex

noncomputable def E (k : ℤ) (y : ℝ) : ℂ := exp ((((k : ℝ) * y : ℝ) : ℂ) * I)

lemma E_hasDeriv (k : ℤ) (y : ℝ) : HasDerivAt (E k) (E k y * ((k : ℂ) * I)) y := by
  have h1 : HasDerivAt (fun y : ℝ => (((k : ℝ) * y : ℝ) : ℂ)) ((k : ℝ) : ℂ) y := by
    have := ((hasDerivAt_id y).const_mul (k : ℝ)).ofReal_comp
    simpa using this
  have h2 := (h1.mul_const I).cexp
  unfold E
  convert h2 using 1
  push_cast; ring

lemma E_deriv (k : ℤ) : deriv (E k) = fun y => E k y * ((k : ℂ) * I) :=
  funext fun y => (E_hasDeriv k y).deriv

lemma E_deriv2 (k : ℤ) (y : ℝ) :
    deriv (fun y' => deriv (E k) y') y = -((k : ℂ) ^ 2) * E k y := by
  rw [E_deriv]
  rw [((E_hasDeriv k y).mul_const ((k : ℂ) * I)).deriv]
  ring_nf; rw [I_sq]; ring

lemma E_norm (k : ℤ) (y : ℝ) : ‖E k y‖ = 1 := by
  unfold E; exact norm_exp_ofReal_mul_I _

end WF03d

open WF03d Complex in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_04969_c2.main := by
  intro α β k Q hQ heq
  have htw : ∀ x y, OMA.S_arxiv_2205_04969_c2.twist k Q x y = E k y * Q x := fun _ _ => rfl
  have hdQ : Differentiable ℝ Q := hQ.differentiable (by norm_num)
  have hdQ' : Differentiable ℝ (deriv Q) := by
    have h := (contDiff_succ_iff_deriv (n := 1)).1 hQ
    exact h.2.2.differentiable (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [htw, E]
    congr 1
    have : ((((k : ℝ) * (y + 2 * Real.pi) : ℝ) : ℂ) * I) =
        (((k : ℝ) * y : ℝ) : ℂ) * I + (k : ℂ) * (2 * Real.pi * I) := by push_cast; ring
    rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  · intro x y
    have hx1 : (fun x' => deriv (fun x'' => OMA.S_arxiv_2205_04969_c2.twist k Q x'' y) x') =
        fun x' => E k y * deriv Q x' := by
      funext x'
      simp only [htw]
      exact deriv_const_mul _ (hdQ x')
    have hx2 : deriv (fun x' => E k y * deriv Q x') x = E k y * deriv (deriv Q) x :=
      deriv_const_mul _ (hdQ' x)
    have hy1 : (fun y' => deriv (fun y'' => OMA.S_arxiv_2205_04969_c2.twist k Q x y'') y') =
        fun y' => deriv (E k) y' * Q x := by
      funext y'
      simp only [htw]
      exact deriv_mul_const (E_hasDeriv k y').differentiableAt _
    have hy2 : deriv (fun y' => deriv (E k) y' * Q x) y = -((k : ℂ) ^ 2) * E k y * Q x := by
      rw [deriv_mul_const, E_deriv2]
      rw [E_deriv]
      exact ((E_hasDeriv k y).mul_const _).differentiableAt
    rw [hx1, hx2, hy1, hy2, htw, norm_mul, E_norm, one_mul]
    have h := heq x
    rw [ofReal_sub, ofReal_pow, ofReal_intCast]
    linear_combination (E k y) * h
  · intro hk x y hx
    have : deriv (fun y' => OMA.S_arxiv_2205_04969_c2.twist k Q x y') y =
        E k y * ((k : ℂ) * I) * Q x := by
      simp only [htw]
      rw [deriv_mul_const (E_hasDeriv k y).differentiableAt, (E_hasDeriv k y).deriv]
    rw [this]
    have hE : E k y ≠ 0 := by unfold E; exact exp_ne_zero _
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    exact mul_ne_zero (mul_ne_zero hE (mul_ne_zero hk' I_ne_zero)) hx
