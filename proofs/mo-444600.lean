import OMAStatements.S_mo_444600
import Mathlib
-- Credit: @pankajarm
open MeasureTheory

namespace X198w2A

open OMA.S_mo_444600

theorem robin_symm (a b f_a f_b : ℝ) (q u v : ℝ → ℝ) :
    robinForm a b f_a f_b q u v = robinForm a b f_a f_b q v u := by
  unfold robinForm
  have : (fun x => deriv u x * deriv v x + q x * u x * v x) =
      (fun x => deriv v x * deriv u x + q x * v x * u x) := by
    funext x; ring
  rw [this]; ring

theorem robin_ibp (a b f_a f_b : ℝ) (q : ℝ → ℝ) (hq : ContinuousOn q (Set.uIcc a b))
    (u v : ℝ → ℝ) (hu : RegularOn a b u) (hv : RegularOn a b v) (hbc : RobinBC a b f_a f_b u) :
    ∫ x in a..b, schrodingerOp q u x * v x = robinForm a b f_a f_b q u v := by
  obtain ⟨hu1, hu2, hu3, hu4, hu5⟩ := hu
  obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := hv
  have hF : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => deriv u x * v x)
      (deriv (deriv u) x * v x + deriv u x * deriv v x) x := by
    intro x hx
    exact (hu2 x hx).hasDerivAt.mul (hv1 x hx).hasDerivAt
  have hc1 : ContinuousOn (fun x => deriv (deriv u) x * v x + deriv u x * deriv v x)
      (Set.uIcc a b) := (hu5.mul hv3).add (hu4.mul hv4)
  have hc2 : ContinuousOn (fun x => deriv u x * deriv v x + q x * u x * v x)
      (Set.uIcc a b) := (hu4.mul hv4).add ((hq.mul hu3).mul hv3)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc1.intervalIntegrable
  have hsplit : (fun x => schrodingerOp q u x * v x) =
      (fun x => -(deriv (deriv u) x * v x + deriv u x * deriv v x) +
        (deriv u x * deriv v x + q x * u x * v x)) := by
    funext x; unfold schrodingerOp; ring
  have i1 : IntervalIntegrable (fun x => -(deriv (deriv u) x * v x + deriv u x * deriv v x))
      volume a b := hc1.intervalIntegrable.neg
  rw [hsplit, intervalIntegral.integral_add i1 hc2.intervalIntegrable,
    intervalIntegral.integral_neg, hint]
  unfold robinForm
  obtain ⟨hb, ha⟩ := hbc
  rw [hb]
  have ha' : deriv u a = -(f_a * u a) := by linarith
  rw [ha']
  ring

theorem robin_eig (a b f_a f_b : ℝ) (q : ℝ → ℝ) (hq : ContinuousOn q (Set.uIcc a b))
    (u v : ℝ → ℝ) (lam : ℝ) (hu : RegularOn a b u) (hv : RegularOn a b v)
    (hbc : RobinBC a b f_a f_b u)
    (he : ∀ x ∈ Set.uIcc a b, schrodingerOp q u x = lam * u x) :
    lam * ∫ x in a..b, u x * v x = robinForm a b f_a f_b q u v := by
  rw [← robin_ibp a b f_a f_b q hq u v hu hv hbc, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  simp only
  rw [he x hx]; ring

end X198w2A

open X198w2A in
theorem OMA.solution : type_of% @OMA.S_mo_444600.main := by
  intro a b f_a f_b q hq
  refine ⟨fun u v => robin_symm a b f_a f_b q u v,
    fun u v hu hv hbc => robin_ibp a b f_a f_b q hq u v hu hv hbc, ?_, ?_⟩
  · intro u lam hu hbc he hne
    rw [eq_div_iff hne, ← robin_eig a b f_a f_b q hq u u lam hu hu hbc he]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    simp only; ring
  · intro u₁ u₂ lam₁ lam₂ hu₁ hu₂ hb₁ hb₂ he₁ he₂ hne
    have e1 := robin_eig a b f_a f_b q hq u₁ u₂ lam₁ hu₁ hu₂ hb₁ he₁
    have e2 := robin_eig a b f_a f_b q hq u₂ u₁ lam₂ hu₂ hu₁ hb₂ he₂
    rw [robin_symm] at e2
    have hc : (∫ x in a..b, u₂ x * u₁ x) = ∫ x in a..b, u₁ x * u₂ x := by
      congr 1; funext x; ring
    rw [hc, ← e1] at e2
    have : (lam₁ - lam₂) * ∫ x in a..b, u₁ x * u₂ x = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact h
