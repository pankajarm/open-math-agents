import OMAStatements.S_mo_492260
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Filter

namespace OMA.X214w4F

lemma gron (T C : ℝ) (u : ℝ → ℝ) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hcont : ContinuousOn u (Set.Icc 0 T)) (hnn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ u t)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) T, u t ≤ C * ∫ s in (0 : ℝ)..t, u s) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, u t = 0 := by
  set p : ℝ → ℝ := fun t => max 0 (min t T) with hp
  have hpc : Continuous p := by fun_prop
  have hpm : ∀ t, p t ∈ Set.Icc 0 T := fun t =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hpid : ∀ t ∈ Set.Icc (0 : ℝ) T, p t = t := fun t ht => by
    simp only [hp]; rw [min_eq_left ht.2, max_eq_right ht.1]
  set v : ℝ → ℝ := fun t => u (p t) with hv
  have hvc : Continuous v := hcont.comp_continuous hpc hpm
  have hvu : ∀ t ∈ Set.Icc (0 : ℝ) T, v t = u t := fun t ht => by
    simp only [hv]; rw [hpid t ht]
  have hF : ∀ x ∈ Set.Icc (0 : ℝ) T, (∫ s in (0 : ℝ)..x, v s) = ∫ s in (0 : ℝ)..x, u s := by
    intro x hx
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hx.1] at hs
    exact hvu s ⟨hs.1, hs.2.trans hx.2⟩
  have key := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun x => ∫ s in (0 : ℝ)..x, v s) (f' := v) (K := C) (a := 0) (b := T)
    (fun x _ => (hvc.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt.continuousWithinAt)
    (fun x _ => (hvc.integral_hasStrictDerivAt 0 x).hasDerivAt.hasDerivWithinAt)
    (by simp)
    (by
      intro x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) T := Set.Ico_subset_Icc_self hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by rw [hvu x hx']; exact hnn x hx'),
        hvu x hx', hF x hx']
      calc u x ≤ C * ∫ s in (0 : ℝ)..x, u s := hb x hx'
        _ ≤ C * |∫ s in (0 : ℝ)..x, u s| := mul_le_mul_of_nonneg_left (le_abs_self _) hC)
  intro t ht
  have h0 := key t ht

  rw [hF t ht] at h0
  have := hb t ht
  rw [h0, mul_zero] at this
  exact le_antisymm this (hnn t ht)

end OMA.X214w4F

open OMA.X214w4F in
theorem OMA.solution : type_of% @OMA.S_mo_492260.main := by
  refine ⟨fun T C u hT hC hc hn hb => gron T C u hT hC hc hn hb, ?_, ?_⟩
  · intro E X Y τ hτ h t ht
    obtain ⟨R, hR⟩ := (hτ.eventually_ge_atTop t).exists
    have := h R t ht
    rwa [min_eq_left hR] at this
  · intro Ω E _ _ μ T L X Y τ hT hL hc hb R
    apply gron T (L R) _ hT (hL R) (hc R) _ (hb R)
    intro t _
    exact integral_nonneg (fun ω => sq_nonneg _)
