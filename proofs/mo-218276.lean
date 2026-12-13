import OMAStatements.S_mo_218276
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_218276 in
theorem OMA.solution : type_of% @OMA.S_mo_218276.main := by
  intro m ζ_P lam mu detS hζ hlam hmu hdet hprod ζ_PS
  have hd : ∀ a : ℝ, 0 < a → HasDerivAt (fun s : ℝ => a ^ (-s)) (-Real.log a) 0 := by
    intro a ha
    have h1 := (Real.hasStrictDerivAt_const_rpow ha (-0)).hasDerivAt
    have h2 := HasDerivAt.comp (0:ℝ) h1 (hasDerivAt_neg' (x := (0:ℝ)))
    exact HasDerivAt.congr_deriv h2 (by simp)
  have hsum : HasDerivAt (fun s : ℝ => ∑ i : Fin m, ((mu i) ^ (-s) - (lam i) ^ (-s)))
      (∑ i : Fin m, (-Real.log (mu i) - -Real.log (lam i))) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    exact HasDerivAt.sub (hd _ (hmu i)) (hd _ (hlam i))
  have hall : HasDerivAt ζ_PS
      (deriv ζ_P 0 + ∑ i : Fin m, (-Real.log (mu i) - -Real.log (lam i))) 0 :=
    HasDerivAt.add hζ.hasDerivAt hsum
  have hlogsum : ∑ i : Fin m, (-Real.log (mu i) - -Real.log (lam i)) = -Real.log detS := by
    have e1 : Real.log (∏ i, mu i) = ∑ i, Real.log (mu i) :=
      Real.log_prod (fun i _ => (hmu i).ne')
    have e2 : Real.log (∏ i, lam i) = ∑ i, Real.log (lam i) :=
      Real.log_prod (fun i _ => (hlam i).ne')
    have hpl : 0 < ∏ i, lam i := Finset.prod_pos (fun i _ => hlam i)
    have e3 : Real.log (∏ i, mu i) = Real.log detS + Real.log (∏ i, lam i) := by
      rw [hprod, Real.log_mul hdet.ne' hpl.ne']
    simp only [sub_neg_eq_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    linarith
  have hderiv : deriv ζ_PS 0 = deriv ζ_P 0 - Real.log detS := by
    rw [hall.deriv, hlogsum]; ring
  refine ⟨hall.differentiableAt, hderiv, ?_⟩
  unfold detZeta
  rw [hderiv, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hdet]
