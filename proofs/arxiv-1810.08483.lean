import OMAStatements.S_arxiv_1810_08483
import Mathlib

theorem OMA.W271.anal_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (φ : E → ℝ) (h : ContDiff ℝ ⊤ φ) (hc : HasCompactSupport φ) : φ = 0 := by
  have ha : AnalyticOnNhd ℝ φ Set.univ := h.analyticOnNhd
  have hne : tsupport φ ≠ Set.univ := by
    intro he
    have : IsCompact (Set.univ : Set E) := he ▸ hc
    exact noncompact_univ E this
  obtain ⟨z, hz⟩ : ∃ z, z ∉ tsupport φ := by
    by_contra hh
    push Not at hh
    exact hne (Set.eq_univ_of_forall hh)
  have hev : φ =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
  funext x
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z) hev
    (Set.mem_univ x)

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_08483.main := by
  intro m hm s _ _ f _ u _ _ _ _ φ hφ hc
  have hnt : Nontrivial (OMA.S_arxiv_1810_08483.Space m) := by
    have : 0 < m := by omega
    let e : Fin m ⊕ Fin m := Sum.inl ⟨0, this⟩
    exact ⟨⟨EuclideanSpace.single e 1, 0, by
      intro h
      have := congrArg (fun v => v e) h
      simp at this⟩⟩
  have h0 := OMA.W271.anal_zero φ hφ hc
  subst h0
  simp [OMA.S_arxiv_1810_08483.energy]
