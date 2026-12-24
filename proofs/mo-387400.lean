import OMAStatements.S_mo_387400
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_387400.main := by
  intro X Y Z _ _ _ i p f hp ⟨H, hH, H0, H1⟩ hn ⟨y, G, hG, G0, G1⟩
  apply hn
  refine ⟨p y, fun q => if h : (q.1 : ℝ) ≤ 1/2 then H (Set.projIcc 0 1 zero_le_one (2 * (q.1:ℝ)), q.2)
    else p (G (Set.projIcc 0 1 zero_le_one (2 * (q.1:ℝ) - 1), q.2)), ?_, ?_, ?_⟩
  · have hc : Continuous fun q : unitInterval × X => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    refine continuous_if_le (f := fun q : unitInterval × X => (q.1:ℝ)) (g := fun _ => (1/2 : ℝ))
      (f' := fun q => H (Set.projIcc 0 1 zero_le_one (2 * (q.1:ℝ)), q.2))
      (g' := fun q => p (G (Set.projIcc 0 1 zero_le_one (2 * (q.1:ℝ) - 1), q.2)))
      hc continuous_const ?_ ?_ ?_
    · exact (hH.comp ((continuous_projIcc.comp (continuous_const.mul hc)).prodMk continuous_snd)).continuousOn
    · exact (hp.comp (hG.comp ((continuous_projIcc.comp ((continuous_const.mul hc).sub continuous_const)).prodMk continuous_snd))).continuousOn
    · intro q hq
      have e1 : Set.projIcc (0:ℝ) 1 zero_le_one (2 * (q.1:ℝ)) = 1 := by
        rw [hq]; norm_num [Set.projIcc_right]
      have e2 : Set.projIcc (0:ℝ) 1 zero_le_one (2 * (q.1:ℝ) - 1) = 0 := by
        rw [hq]; norm_num [Set.projIcc_left]
      simp only [e1, e2, H1, G0]
  · intro x
    have e : Set.projIcc (0:ℝ) 1 zero_le_one (0:ℝ) = 0 := Set.projIcc_left _
    simp [e, H0]
  · intro x
    have e : Set.projIcc (0:ℝ) 1 zero_le_one (1:ℝ) = 1 := Set.projIcc_right _
    norm_num [e, G1]
