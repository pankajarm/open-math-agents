import OMAStatements.S_arxiv_2201_09216
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_09216.main := by
  intro K C _ _ _ d hd C' hC' n z hz y
  set P := LinearMap.range d ⊔ C'
  set v := fun i => P.mkQ (z i : C)
  let φ0 : Submodule.span K (Set.range v) →ₗ[K] K :=
    (Finsupp.linearCombination K y).comp hz.repr
  obtain ⟨g, hg⟩ := LinearMap.exists_extend φ0
  refine ⟨g.comp P.mkQ, ?_, ?_, ?_⟩
  · ext x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply]
    have : d x ∈ P := Submodule.mem_sup_left (LinearMap.mem_range_self d x)
    rw [(Submodule.Quotient.mk_eq_zero P).mpr this, map_zero]
  · intro x hx
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero P).mpr (Submodule.mem_sup_right hx), map_zero]
  · intro i
    have hmem : v i ∈ Submodule.span K (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
    have h1 := LinearMap.congr_fun hg ⟨v i, hmem⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
    simp only [LinearMap.comp_apply]
    change g (v i) = y i
    rw [h1]
    simp [φ0, hz.repr_eq_single i ⟨v i, hmem⟩ rfl]
