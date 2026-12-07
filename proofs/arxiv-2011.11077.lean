import OMAStatements.S_arxiv_2011_11077
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11077.main := by
  intro R W _ _ _ B V ambient intersection restricted
  have hker : LinearMap.ker (ambient.mkQ.comp V.subtype) = intersection := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hle : intersection ≤ restricted := by
    intro v hv
    have hv' : B (v : W) = 0 := hv
    show B.compl₁₂ V.subtype V.subtype v = 0
    ext w
    simp [hv']
  refine ⟨⟨intersection.liftQ (ambient.mkQ.comp V.subtype) hker.ge, ?_⟩,
    ⟨intersection.mapQ restricted LinearMap.id hle, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]
  · intro x
    obtain ⟨v, rfl⟩ := restricted.mkQ_surjective x
    exact ⟨intersection.mkQ v, rfl⟩
