import OMAStatements.S_mo_185624_c2
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open OMA.S_mo_185624_c2 Module.End

theorem OMA.solution : type_of% @OMA.S_mo_185624_c2.main := by
  intro k E W _ _ _ _ _ a G
  refine ⟨?_, ?_, ?_⟩
  · intro L hL
    by_cases h : ∀ x : E, (x,0) ∈ L → x = 0
    · exact Or.inl h
    push Not at h
    obtain ⟨x,hx,ne⟩ := h
    right
    intro y
    by_cases hy : y = 0
    · subst y
      exact L.zero_mem
    let X := LinearEquiv.toSpanNonzeroSingleton k E x ne
    let Y := LinearEquiv.toSpanNonzeroSingleton k E y hy
    obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq (X.symm.trans Y)
    have hxy : y = e x := by
      have eq := he (X 1)
      rw [LinearEquiv.trans_apply, X.symm_apply_apply] at eq
      simpa [X, Y] using eq
    have lift := hL (e.prodCongr (LinearEquiv.refl k W)) (by
      rintro ⟨u,v⟩
      change (a • e u, G v) = (e (a • u), G v)
      rw [map_smul]) (x,0) hx
    rw [hxy]
    exact lift
  · intro e he v hv
    rw [mem_eigenspace_iff] at hv ⊢
    rw [he, hv, map_smul]
  · intro b v w hab hv hw gv gw
    constructor
    · intro h
      have hmem := mem_eigenspace_iff.mpr gv
      rw [h] at hmem
      exact hv hmem
    · intro h
      have hmem : w ∈ eigenspace G a := h ▸ Submodule.mem_top
      exact hab (smul_left_injective k hw ((mem_eigenspace_iff.mp hmem).symm.trans gw))
