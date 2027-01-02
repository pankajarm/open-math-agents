import OMAStatements.S_arxiv_2603_02868_c2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_arxiv_2603_02868_c2

private theorem evolution (a b s r x y z : ℝ) :
    let u := fun (i : Fin 3) (x y z : ℝ) => s * W a b i x y z
    let m := fun (i : Fin 3) (x y z : ℝ) => r * W a b i x y z
    let p := fun (_ y z : ℝ) => (r^2-s^2) * (a*b*Real.sin z*Real.cos y)
    divV u x y z = 0 ∧ divV m x y z = 0 ∧
    ∀ i, -grad p i x y z + adv m (m i) x y z - adv u (u i) x y z = 0 ∧
      divV (grad (m i)) x y z = -m i x y z ∧ adv m (u i) x y z = adv u (m i) x y z := by
  intro u m p
  refine ⟨?_,?_,?_⟩
  · simp [divV,grad,u,W]
  · simp [divV,grad,m,W]
  intro i
  fin_cases i <;>
    simp [u,m,p,W,divV,adv,grad,deriv_const_mul_field,deriv_mul_const_field,
      deriv_add_const,deriv_const_add,Real.deriv_cos',Real.deriv_sin] <;>
    repeat' apply And.intro
  all_goals try ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_02868_c2.main := by
  intro ν a b U M hν h u m p
  have dh (t : ℝ) : HasDerivAt h (-ν * h t) t := by
    apply (((hasDerivAt_id' t).const_mul (-ν)).exp.const_mul M).congr_deriv
    unfold h
    ring
  refine ⟨?_,?_,?_,?_⟩
  · intro t x y z
    obtain ⟨hu,hm,hs⟩ := evolution a b U (h t) x y z
    refine ⟨hu,hm,?_⟩
    intro i
    obtain ⟨e,l,c⟩ := hs i
    constructor
    · rw [show -grad (p t) i x y z + adv (m t) (m t i) x y z -
          adv (u t) (u t i) x y z = 0 from e]
      exact hasDerivAt_const _ _
    · have l' : divV (grad (m t i)) x y z = -m t i x y z := l
      have c' : adv (m t) (u t i) x y z = adv (u t) (m t i) x y z := c
      rw [l',c',add_sub_cancel_right]
      apply ((dh t).mul_const (W a b i x y z)).congr_deriv
      unfold m
      ring
  · intro t ht
    have he : Real.exp (-ν*t) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν.le) ht)
    have sq : (Real.exp (-ν*t))^2 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le he
    unfold energy
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add_right
    rw [show h t ^ 2 = M^2 * (Real.exp (-ν*t))^2 from mul_pow _ _ _]
    exact mul_le_of_le_one_right (sq_nonneg _) sq
  · intro t
    apply ((((dh t).pow 2).const_add (U^2)).const_mul (a^2+b^2)).congr_deriv
    norm_num; ring
  · intro t
    simp [u,W]
