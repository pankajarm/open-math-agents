import OMAStatements.S_mo_330387
import Mathlib

theorem OMA_mo330387_F (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = min t 1 := by
  rw [intervalIntegral.integral_of_le ht,
    MeasureTheory.integral_indicator_const _ measurableSet_Iic]
  rw [MeasureTheory.measureReal_restrict_apply measurableSet_Iic]
  have : Set.Iic (1:ℝ) ∩ Set.Ioc 0 t = Set.Ioc 0 (min t 1) := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff]; tauto
  rw [this, Real.volume_real_Ioc_of_le (le_min ht zero_le_one)]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_330387.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [OMA_mo330387_F t ht.1, min_eq_left ht.2]
  · intro t ht
    rw [OMA_mo330387_F t (by linarith), min_eq_right ht]
  · intro hd
    set F := fun t : ℝ => ∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s
    have hD := hd.hasDerivAt
    have h1 : HasDerivWithinAt F 1 (Set.Icc (0:ℝ) 1) 1 := by
      have := (hasDerivAt_id (1:ℝ)).hasDerivWithinAt (s := Set.Icc (0:ℝ) 1)
      refine this.congr (fun y hy => ?_) ?_
      · simp only [F]; rw [OMA_mo330387_F y hy.1, min_eq_left hy.2]; rfl
      · simp only [F]; rw [OMA_mo330387_F 1 zero_le_one]; simp
    have h2 : HasDerivWithinAt F 0 (Set.Ici (1:ℝ)) 1 := by
      have := (hasDerivAt_const (1:ℝ) (1:ℝ)).hasDerivWithinAt (s := Set.Ici (1:ℝ))
      refine this.congr (fun y hy => ?_) ?_
      · simp only [F]; rw [OMA_mo330387_F y (by simp at hy; linarith), min_eq_right hy]
      · simp only [F]; rw [OMA_mo330387_F 1 zero_le_one]; simp
    have e1 : deriv F 1 = 1 :=
      (uniqueDiffOn_Icc zero_lt_one 1 (by simp)).eq_deriv _ hD.hasDerivWithinAt h1
    have e2 : deriv F 1 = 0 :=
      (uniqueDiffWithinAt_Ici (1:ℝ)).eq_deriv _ hD.hasDerivWithinAt h2
    rw [e1] at e2
    exact one_ne_zero e2
