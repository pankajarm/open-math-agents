import OMAStatements.S_mo_40590
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_40590.main) := by
  intro h
  set K : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.inl ℂ ℂ ℂ).comp ((2 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) with hKdef
  have hK : ∀ v : ℂ × ℂ, K v = (2 * v.2, 0) := by
    intro v; simp [hKdef]
  have hc : IsCompactOperator K := isCompactOperator_of_locallyCompactSpace_dom K
  have hinj : Function.Injective (ContinuousLinearMap.id ℂ (ℂ × ℂ) + K) := by
    intro a b hab
    have e := hab
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply, hK] at e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp at e1 e2
    refine Prod.ext ?_ e2
    rw [e2] at e1
    simpa using e1
  obtain ⟨L, h1, h2, hn⟩ := h (ℂ × ℂ) K hc hinj
  have hL : L ((0 : ℂ), (1 : ℂ)) = ((-2 : ℂ), (1 : ℂ)) := by
    have := congrArg (fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => T ((-2 : ℂ), (1 : ℂ))) h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.id_apply, hK] at this
    norm_num at this
    exact this
  have hge : (2 : ℝ) ≤ ‖L‖ := by
    have := L.le_opNorm ((0 : ℂ), (1 : ℂ))
    rw [hL] at this
    simp [Prod.norm_def] at this
    norm_num at this
    linarith
  have hspec : ∀ z ∈ spectrum ℂ K, z = 0 := by
    intro z hz
    by_contra hz0
    apply hz
    rw [spectrum.mem_resolventSet_iff, isUnit_iff_exists]
    refine ⟨z⁻¹ • 1 + (z⁻¹ ^ 2) • K, ?_, ?_⟩
    · ext v <;> simp [hK, Algebra.algebraMap_eq_smul_one] <;> field_simp <;> ring
    · ext v <;> simp [hK, Algebra.algebraMap_eq_smul_one] <;> field_simp <;> ring
  have hle : (Metric.infDist (-1 : ℂ) (spectrum ℂ K))⁻¹ ≤ 1 := by
    rcases (spectrum ℂ K).eq_empty_or_nonempty with he | hne
    · rw [he, Metric.infDist_empty]; simp
    · have : (1 : ℝ) ≤ Metric.infDist (-1 : ℂ) (spectrum ℂ K) := by
        rw [Metric.le_infDist hne]
        intro y hy
        rw [hspec y hy]
        simp
      exact inv_le_one_of_one_le₀ this
  linarith
