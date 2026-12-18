import OMAStatements.S_mo_132523
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Mul

open MeasureTheory in
theorem W40_poincare (g h : ℝ → ℝ) (hg0 : g 0 = 0) (hd : ∀ x, HasDerivAt g (h x) x)
    (hc : Continuous h) :
    ∫ x in (0:ℝ)..1, (g x)^2 ≤ 4 * ∫ x in (0:ℝ)..1, (h x)^2 := by
  have gc : Continuous g := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have Fc : Continuous (fun t => (g t)^2 / 2 + 2 * (h t)^2) := by fun_prop
  have hFint : ∫ t in (0:ℝ)..1, ((g t)^2 / 2 + 2 * (h t)^2) =
      (∫ x in (0:ℝ)..1, (g x)^2) / 2 + 2 * ∫ x in (0:ℝ)..1, (h x)^2 := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul]
    · exact ((gc.pow 2).div_const 2).intervalIntegrable _ _
    · exact ((hc.pow 2).const_mul 2).intervalIntegrable _ _
  have hpt : ∀ x ∈ Set.Icc (0:ℝ) 1, (g x)^2 ≤
      (∫ x in (0:ℝ)..1, (g x)^2) / 2 + 2 * ∫ x in (0:ℝ)..1, (h x)^2 := by
    intro x hx
    have hftc : ∫ t in (0:ℝ)..x, (h t * g t + g t * h t) = g x * g x - g 0 * g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hd t).mul (hd t))
        (((hc.mul gc).add (gc.mul hc)).intervalIntegrable _ _)
    rw [hg0, mul_zero, sub_zero] at hftc
    have h1 : ∫ t in (0:ℝ)..x, (h t * g t + g t * h t) ≤
        ∫ t in (0:ℝ)..x, ((g t)^2 / 2 + 2 * (h t)^2) := by
      apply intervalIntegral.integral_mono_on hx.1
      · exact ((hc.mul gc).add (gc.mul hc)).intervalIntegrable _ _
      · exact Fc.intervalIntegrable _ _
      · intro t _
        nlinarith [sq_nonneg (g t / 2 - h t)]
    have h2 : ∫ t in (0:ℝ)..x, ((g t)^2 / 2 + 2 * (h t)^2) ≤
        ∫ t in (0:ℝ)..1, ((g t)^2 / 2 + 2 * (h t)^2) := by
      apply intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      · exact Filter.Eventually.of_forall (fun t => by positivity)
      · exact Fc.intervalIntegrable _ _
    rw [sq]
    linarith
  have hM : ∫ x in (0:ℝ)..1, (g x)^2 ≤ ∫ x in (0:ℝ)..1,
      ((∫ x in (0:ℝ)..1, (g x)^2) / 2 + 2 * ∫ x in (0:ℝ)..1, (h x)^2) := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact (gc.pow 2).intervalIntegrable _ _
    · exact intervalIntegrable_const
    · exact hpt
  rw [intervalIntegral.integral_const] at hM
  simp only [sub_zero, one_smul] at hM
  linarith

open OMA.S_mo_132523 in
theorem OMA.solution : type_of% @OMA.S_mo_132523.main := by
  intro T _ u v w hb hdx hdy hc hint
  have hratio : ∀ i, (1/4 : ℝ) ≤ (∫ y in (0:ℝ)..1, energy (v i) (w i) y) /
      (∫ y in (0:ℝ)..1, mass (u i) y) := by
    intro i
    obtain ⟨hmi, hei, hpos⟩ := hint i
    have hpt : ∀ y, mass (u i) y ≤ 4 * energy (v i) (w i) y := by
      intro y
      have hP : ∫ x in (0:ℝ)..1, (u i x y)^2 ≤ 4 * ∫ x in (0:ℝ)..1, (v i x y)^2 :=
        W40_poincare (fun t => u i t y) (fun t => v i t y) (hb i y).1
          (fun x => hdx i x y) (hc i y).1
      have hE : ∫ x in (0:ℝ)..1, (v i x y)^2 ≤ energy (v i) (w i) y := by
        unfold energy
        apply intervalIntegral.integral_mono_on zero_le_one
        · exact ((hc i y).1.pow 2).intervalIntegrable _ _
        · exact (((hc i y).1.pow 2).add ((hc i y).2.pow 2)).intervalIntegrable _ _
        · intro x _
          nlinarith [sq_nonneg (w i x y)]
      unfold mass
      linarith
    have hint2 : ∫ y in (0:ℝ)..1, mass (u i) y ≤ ∫ y in (0:ℝ)..1, 4 * energy (v i) (w i) y :=
      intervalIntegral.integral_mono_on zero_le_one hmi (hei.const_mul 4) (fun y _ => hpt y)
    rw [intervalIntegral.integral_const_mul] at hint2
    rw [le_div_iff₀ hpos]
    linarith
  have hne : (Set.range (fun i => (∫ y in (0:ℝ)..1, energy (v i) (w i) y) /
      (∫ y in (0:ℝ)..1, mass (u i) y))).Nonempty := Set.range_nonempty _
  have h14 : (1/4 : ℝ) ≤ sInf (Set.range (fun i => (∫ y in (0:ℝ)..1, energy (v i) (w i) y) /
      (∫ y in (0:ℝ)..1, mass (u i) y))) :=
    le_csInf hne (by rintro _ ⟨i, rfl⟩; exact hratio i)
  linarith
