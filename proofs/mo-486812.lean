import OMAStatements.S_mo_486812
import Mathlib

-- Credit: @pankajarm

open MeasureTheory

namespace X213w1B

lemma final_ineq (μ A B C F : ℝ) (hμ : 0 < μ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hF : A + 2 * μ * B + μ ^ 2 * C = F) :
    A + B + C ≤ (1 + 1 / (2 * μ) + 1 / μ ^ 2) * F := by
  have h1 : A ≤ F := by nlinarith [mul_nonneg hμ.le hB, mul_nonneg (sq_nonneg μ) hC]
  have h2 : B ≤ F / (2 * μ) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [mul_nonneg (sq_nonneg μ) hC]
  have h3 : C ≤ F / μ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [mul_nonneg hμ.le hB]
  have : (1 + 1 / (2 * μ) + 1 / μ ^ 2) * F = F + F / (2 * μ) + F / μ ^ 2 := by ring
  linarith

end X213w1B

theorem OMA.solution : type_of% @OMA.S_mo_486812.main := by
  intro L μ f u u' u'' hL hμ hc'' hu hu' h0 hL0 hf
  have hI : Set.uIcc 0 L = Set.Icc 0 L := Set.uIcc_of_le hL.le
  have cu : ContinuousOn u (Set.Icc 0 L) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have cu' : ContinuousOn u' (Set.Icc 0 L) :=
    fun x hx => (hu' x hx).continuousAt.continuousWithinAt
  have ii : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 L) → IntervalIntegrable g volume 0 L :=
    fun g hg => ContinuousOn.intervalIntegrable (by rw [hI]; exact hg)
  have i1 : IntervalIntegrable (fun x => u'' x ^ 2) volume 0 L := ii _ (hc''.pow 2)
  have i2 : IntervalIntegrable (fun x => u' x ^ 2) volume 0 L := ii _ (cu'.pow 2)
  have i3 : IntervalIntegrable (fun x => u x ^ 2) volume 0 L := ii _ (cu.pow 2)
  have i4 : IntervalIntegrable (fun x => u x * u'' x) volume 0 L := ii _ (cu.mul hc'')
  -- integration by parts
  have ibp : (∫ x in (0 : ℝ)..L, u x * u'' x) = -∫ x in (0 : ℝ)..L, u' x ^ 2 := by
    have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L) (u := u)
      (v := u') (u' := u') (v' := u'') (fun x hx => hu x (by rw [hI] at hx; exact hx))
      (fun x hx => hu' x (by rw [hI] at hx; exact hx)) (ii _ cu') (ii _ hc'')
    rw [this, h0, hL0]
    simp only [zero_mul, sub_zero, zero_sub, neg_inj]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have hfe : (∫ x in (0 : ℝ)..L, f x ^ 2) =
      (∫ x in (0 : ℝ)..L, u'' x ^ 2) - 2 * μ * (∫ x in (0 : ℝ)..L, u x * u'' x) +
        μ ^ 2 * (∫ x in (0 : ℝ)..L, u x ^ 2) := by
    have e : (∫ x in (0 : ℝ)..L, f x ^ 2) = ∫ x in (0 : ℝ)..L,
        ((u'' x ^ 2 - (2 * μ) * (u x * u'' x)) + μ ^ 2 * u x ^ 2) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [hI] at hx
      rw [← hf x hx]; ring
    rw [e, intervalIntegral.integral_add (i1.sub (i4.const_mul _)) (i3.const_mul _),
      intervalIntegral.integral_sub i1 (i4.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hid : (∫ x in (0 : ℝ)..L, u'' x ^ 2) + 2 * μ * (∫ x in (0 : ℝ)..L, u' x ^ 2) +
      μ ^ 2 * (∫ x in (0 : ℝ)..L, u x ^ 2) = ∫ x in (0 : ℝ)..L, f x ^ 2 := by
    rw [hfe, ibp]; ring
  refine ⟨hid, ?_⟩
  exact X213w1B.final_ineq μ _ _ _ _ hμ
    (intervalIntegral.integral_nonneg hL.le fun x _ => sq_nonneg _)
    (intervalIntegral.integral_nonneg hL.le fun x _ => sq_nonneg _)
    (intervalIntegral.integral_nonneg hL.le fun x _ => sq_nonneg _) hid
