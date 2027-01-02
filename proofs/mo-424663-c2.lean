import OMAStatements.S_mo_424663_c2
import Mathlib

namespace P424663

open OMA.S_mo_424663_c2

noncomputable def F (t : ℝ) : ℝ := (1 + t) * Real.log (1 + t) - t

lemma Φ_eq (t : ℝ) : Φ t = F t := by
  unfold Φ F
  rw [intervalIntegral.integral_comp_add_left (fun x => Real.log x) 1, integral_log]
  simp
  ring

lemma F_cont : Continuous F := by
  unfold F
  have : Continuous fun t : ℝ => (1 + t) * Real.log (1 + t) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  exact this.sub continuous_id

lemma F_deriv {t : ℝ} (ht : -1 < t) : HasDerivAt F (Real.log (1 + t)) t := by
  have h1 : (1 + t) ≠ 0 := by linarith
  have hA : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
    simpa using (hasDerivAt_id t).const_add 1
  have hL : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + t)⁻¹) t := by
    simpa using hA.log h1
  have := (hA.mul hL).sub (hasDerivAt_id t)
  unfold F
  exact this.congr_deriv (by rw [mul_inv_cancel₀ h1]; ring)

lemma F_mono : MonotoneOn F (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) F_cont.continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : (0:ℝ) < x := hx
    exact (F_deriv (by linarith)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : (0:ℝ) < x := hx
    rw [(F_deriv (by linarith)).deriv]
    exact Real.log_nonneg (by linarith)

lemma F_zero : F 0 = 0 := by simp [F]

lemma F_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ F t := by
  have := F_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  rwa [F_zero] at this

noncomputable def G (t : ℝ) : ℝ := 4 * F t - F (2 * t)

lemma G_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt G (4 * Real.log (1 + t) - 2 * Real.log (1 + 2 * t)) t := by
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have hF2 : HasDerivAt (fun x => F (2 * x)) (Real.log (1 + 2 * t) * 2) t :=
    (F_deriv (t := 2 * t) (by linarith)).comp t h2
  have := ((F_deriv (t := t) (by linarith)).const_mul 4).sub hF2
  unfold G
  exact this.congr_deriv (by ring)

lemma G_mono : MonotoneOn G (Set.Ici 0) := by
  have hc : Continuous G := by
    unfold G
    exact (continuous_const.mul F_cont).sub (F_cont.comp (continuous_const.mul continuous_id))
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hc.continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    exact (G_deriv hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : (0:ℝ) < x := hx
    rw [(G_deriv hx').deriv]
    have hpos : 0 < 1 + 2 * x := by linarith
    have hle : Real.log (1 + 2 * x) ≤ Real.log ((1 + x) ^ 2) :=
      Real.log_le_log hpos (by nlinarith)
    rw [Real.log_pow] at hle
    push_cast at hle
    linarith

lemma F_delta2 {t : ℝ} (ht : 0 ≤ t) : F (2 * t) ≤ 4 * F t := by
  have := G_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [G, F_zero, mul_zero, sub_zero] at this
  linarith

lemma F_pow {t : ℝ} (ht : 0 ≤ t) : ∀ m : ℕ, F (2 ^ m * t) ≤ 4 ^ m * F t := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h0 : 0 ≤ 2 ^ m * t := by positivity
    calc F (2 ^ (m + 1) * t) = F (2 * (2 ^ m * t)) := by rw [show (2:ℝ) ^ (m + 1) * t = 2 * (2 ^ m * t) by ring]
      _ ≤ 4 * F (2 ^ m * t) := F_delta2 h0
      _ ≤ 4 * (4 ^ m * F t) := by linarith
      _ = 4 ^ (m + 1) * F t := by ring

end P424663

open P424663 in
theorem OMA.solution : type_of% @OMA.S_mo_424663_c2.main := by
  have hΦ : OMA.S_mo_424663_c2.Φ = F := funext Φ_eq
  rw [hΦ]
  refine ⟨fun t => rfl, fun t ht => F_nonneg ht, F_mono, fun t ht => F_delta2 ht, ?_⟩
  intro f hf hf0
  constructor
  · rintro ⟨s, hs, hint⟩ s' hs'
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (s' / s) (by norm_num : (1:ℝ) < 2)
    have hm' : s' ≤ 2 ^ m * s := by
      rw [div_lt_iff₀ hs] at hm
      linarith
    refine MeasureTheory.Integrable.mono' (hint.const_mul (4 ^ m)) ?_ ?_
    · exact (F_cont.measurable.comp (hf.const_mul s')).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun x => ?_)
      have hx := hf0 x
      have h1 : 0 ≤ s' * f x := by positivity
      rw [Real.norm_of_nonneg (F_nonneg h1)]
      calc F (s' * f x) ≤ F (2 ^ m * (s * f x)) := by
            apply F_mono (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr (by positivity))
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hm' hx
        _ ≤ 4 ^ m * F (s * f x) := F_pow (by positivity) m
  · intro h
    exact ⟨1, one_pos, h 1 one_pos⟩
