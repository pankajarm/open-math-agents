import OMAStatements.S_mo_122724_c2
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_122724_c2 MeasureTheory Complex
open UpperHalfPlane hiding I
open scoped Real
noncomputable section

private lemma positiveDelta (t : ℝ) (ht : 0 < t) :
    ∃ b : ℝ, 0 < b ∧ CuspForm.discriminant (ofComplex (I*t)) = (b : ℂ) := by
  let x := Real.exp (-(2 * π * t))
  have hx : 0 < x := Real.exp_pos _
  have hz : ((ofComplex (I*t) : ℍ) : ℂ) = I*t := by
    simp [ofComplex_apply_of_im_pos, ht]
  have hq : Function.Periodic.qParam 1 (ofComplex (I*t)) = (x : ℂ) := by
    rw [hz, Function.Periodic.qParam, ofReal_one, div_one]
    dsimp [x]
    rw [ofReal_exp, ofReal_neg, ofReal_mul, ofReal_mul, ofReal_ofNat]
    congr 1
    rw [← mul_assoc, mul_assoc _ I I, ← pow_two, I_sq]
    ring
  let f := fun n : ℕ => (1-x^(n+1))^24
  have hf : 0 ≤ ∏' n, f n := tprod_nonneg fun n => by
    dsimp [f]
    positivity
  have hp : ((∏' n, f n : ℝ) : ℂ) = ∏' n : ℕ, ((f n : ℝ) : ℂ) :=
    Function.LeftInverse.map_tprod f (g := ofRealHom) continuous_ofReal continuous_re ofReal_re
  have hd : CuspForm.discriminant (ofComplex (I*t)) = ((x * ∏' n, f n : ℝ) : ℂ) := by
    rw [CuspForm.coe_discriminant, ModularForm.discriminant_eq_q_prod,
      ofReal_mul, hp]
    simp only [ModularForm.eta_q, hq, f, ofReal_pow, ofReal_sub, ofReal_one]
  refine ⟨_, lt_of_le_of_ne (mul_nonneg hx.le hf) ?_, hd⟩
  intro h
  rw [← h, ofReal_zero] at hd
  exact ModularForm.discriminant_ne_zero _ hd

private def integrand (j : ℕ) (t : ℝ) :=
  (t : ℂ)^j * CuspForm.discriminant (ofComplex (I*t))

private lemma mellinData (j : ℕ) :
    IntegrableOn (integrand j) (Set.Ioi 0) ∧
    (∫ t : ℝ in Set.Ioi 0, integrand j t) =
      ModularForm.Λ (by decide : 0 < (12 : ℤ)) CuspForm.discriminant ((j : ℂ)+1) := by
  have h := (CuspForm.isStrongFEPair (by decide : 0 < (12 : ℤ))
    CuspForm.discriminant).hasMellin ((j : ℂ)+1)
  simpa only [HasMellin, MellinConvergent, mellin, add_sub_cancel_right,
    cpow_natCast, smul_eq_mul, ModularForm.Λ, ModularForm.weakFEPair_f,
    integrand] using! h

private lemma momentEq (j : ℕ) :
    moment j = I^(j+1) * ∫ t : ℝ in Set.Ioi 0, integrand j t := by
  rw [moment, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  unfold integrand
  rw [mul_pow, pow_succ]
  ring

private lemma phase (j : ℕ) : ∃ a : ℝ, 0 < a ∧ moment j = I^(j+1) * a := by
  have hp (t : ℝ) (ht : 0 < t) :
      0 < ‖integrand j t‖ ∧ (‖integrand j t‖ : ℂ) = integrand j t := by
    obtain ⟨b, hb, hd⟩ := positiveDelta t ht
    rw [integrand, hd, ← ofReal_pow, ← ofReal_mul, norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact ⟨by positivity, rfl⟩
  refine ⟨∫ t : ℝ in Set.Ioi 0, ‖integrand j t‖, ?_, ?_⟩
  · have hi : Integrable (integrand j) (volume.restrict (Set.Ioi 0)) := (mellinData j).1
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => norm_nonneg (integrand j t)) hi.norm]
    have he : Function.support (fun t => ‖integrand j t‖) ∩ Set.Ioi 0 = Set.Ioi 0 :=
      Set.inter_eq_right.mpr fun t ht => (hp t ht).1.ne'
    rw [he, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · rw [momentEq]
    apply congrArg (fun z : ℂ => I^(j+1) * z)
    calc
      _ = ∫ t : ℝ in Set.Ioi 0, (‖integrand j t‖ : ℂ) :=
        setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hp t ht).2.symm)
      _ = _ := integral_ofReal (𝕜 := ℂ) (f := fun t => ‖integrand j t‖)
        (μ := volume.restrict (Set.Ioi 0))

private lemma expansion (j : ℕ) (hj : 7 ≤ j) : HasSum (seriesTerm j) (moment j) := by
  have hs : ((12 : ℤ) : ℝ) / 2 + 1 < ((j : ℂ)+1).re := by
    have hj' : 7 ≤ (j : ℝ) := by exact_mod_cast hj
    simp; linarith
  have h := CuspForm.hasSum_Λ CuspForm.discriminant (by decide) hs
  rw [momentEq, (mellinData j).2]
  refine (h.mul_left (I^(j+1))).congr_fun fun n => ?_
  rw [Subgroup.strictWidthInfty_SL2Z, div_one, ofReal_mul, ofReal_ofNat, ofReal_natCast,
    Gamma_nat_eq_factorial, cpow_neg, ← Nat.cast_add_one, cpow_natCast, cpow_natCast]
  unfold seriesTerm
  ring

set_option maxHeartbeats 800000 in
private lemma reducePoly (r : ℕ → ℂ) (hr : manin r) (X Y : ℂ) :
    poly r X Y = r 0 * (Y^10 - X^10) + r 8 * (45 * X^2 * Y^2 * (X^2-Y^2)^3) +
      r 9 * (5/2 * X*Y * (X^2-Y^2)^2 * (X^2-4*Y^2) * (4*X^2-Y^2)) := by
  obtain ⟨he, h1, h2, h3, h4, hu⟩ := hr
  have a := hu 0 1
  have b := hu 1 1
  have c := hu 1 2
  simp only [poly, he, h1, h2, h3, h4] at a b c ⊢
  ring_nf at a b c
  have e7 : r 7 = -25/48 * r 9 := by
    linear_combination (7/1920)*a - (1/17280)*b
  have e6 : r 6 = -9/14 * r 8 := by
    linear_combination (1/252)*a + (1/25200)*b - (1/1234800)*c
  have e5 : r 5 = 5/12 * r 9 := by
    linear_combination (-5/672)*a + (1/18144)*b
  rw [e7, e6, e5]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_122724_c2.main := by
  refine ⟨phase, expansion, ?_, reducePoly moment⟩
  obtain ⟨a, ha, h9⟩ := phase 9
  obtain ⟨b, hb, h8⟩ := phase 8
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · rw [h9, show 9 + 1 = 4 * 2 + 2 by decide, pow_add, pow_mul, I_pow_four, I_sq]
    ring
  · rw [h8, show 8 + 1 = 4 * 2 + 1 by decide, pow_add, pow_mul, I_pow_four]
    ring
end
