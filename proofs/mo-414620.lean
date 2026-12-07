import OMAStatements.S_mo_414620
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_414620.main := by
  intro k n μ _ φ hφ U _ _ hU
  constructor
  · intro H
    by_contra hk
    have hpos : 0 < k := Nat.pos_of_ne_zero hk
    have hc := Measure.countable_meas_level_set_pos (μ := μ) (g := (id : (Fin k → ℝ) → (Fin k → ℝ))) measurable_id
    obtain ⟨b, hb⟩ : ∃ b : Fin k → ℝ, b ∉ { t : Fin k → ℝ | 0 < μ { a | id a = t } } := by
      by_contra hall
      push Not at hall
      apply Cardinal.not_countable_real
      have hinj : Function.Injective (fun r : ℝ => (fun _ : Fin k => r)) := by
        intro r s hrs
        have := congrFun hrs ⟨0, hpos⟩
        simpa using this
      refine (hc.preimage hinj).mono ?_
      intro r _
      exact hall _
    simp only [Set.mem_ofPred_eq, not_lt, nonpos_iff_eq_zero, id] at hb
    have hμ : OMA.S_mo_414620.InFamily μ φ U μ := by
      refine ⟨inferInstance, 1, one_pos, 0, hU, ?_⟩
      simp [OMA.S_mo_414620.exponentialTilt]
    obtain ⟨_, C, _, x, _, heq⟩ := H μ hμ 0 b
    have h1 : (μ.map (fun x : Fin k → ℝ => (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) x + b)) {b} = 1 := by
      have : (fun x : Fin k → ℝ => (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) x + b) = fun _ => b := by
        funext x; simp
      rw [this, Measure.map_const]
      simp
    have h0 : (OMA.S_mo_414620.exponentialTilt μ φ C x) {b} = 0 := by
      unfold OMA.S_mo_414620.exponentialTilt
      apply withDensity_absolutelyContinuous
      simpa [Set.ofPred_eq_eq_singleton] using hb
    rw [heq, h0] at h1
    exact zero_ne_one h1
  · intro hk
    subst hk
    intro ν hν A b
    have : (fun x : Fin 0 → ℝ => A x + b) = id := funext fun x => Subsingleton.elim _ _
    rw [this, Measure.map_id]
    exact hν
