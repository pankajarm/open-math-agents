import OMAStatements.S_mo_474741
import Mathlib

theorem OMA.aux474 : HasFDerivAt (fun x : Fin 1 → ℝ => (fun _ : Fin 1 => (x 0) ^ 2))
    (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) 0 := by
  rw [hasFDerivAt_pi']
  intro i
  have h1 : HasFDerivAt (fun x : Fin 1 → ℝ => x 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
  have h2 := h1.pow 2
  have e : ((2 • (0 : Fin 1 → ℝ) 0 ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)
      = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) i).comp
        (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) := by
    ext v; simp
  rw [e] at h2
  exact h2

theorem OMA.solution : type_of% @OMA.S_mo_474741.main := by
  intro H
  let f : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun p => fun _ => (p.1 0) ^ 2
  have hf : AnalyticAt ℝ f 0 := by
    rw [analyticAt_pi_iff]
    intro i
    have h1 : AnalyticAt ℝ (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) => p.1 0) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ)))).analyticAt 0
    exact h1.pow 2
  obtain ⟨φ, -, -, hφ⟩ := H 1 f hf (by ext i; simp [f]) ⟨0, by
    have e1 : fderiv ℝ (fun x : Fin 1 → ℝ => f (x, 0, 0)) 0 = 0 := OMA.aux474.fderiv
    have e2 : fderiv ℝ (fun y : Fin 1 → ℝ => f (0, y, 0)) 0 = 0 := by
      simp [f]
    rw [e1, e2]; simp⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hφ
  have hx := @hball (fun _ => ε / 2) (by
    rw [dist_pi_lt_iff hε]
    intro i
    simp only [Pi.zero_apply, Real.dist_eq, sub_zero]
    rw [abs_of_pos (by positivity)]
    linarith)
  have h0 := congrFun hx 0
  simp only [f, Pi.zero_apply] at h0
  have : ε / 2 = 0 := by simpa using h0
  linarith
