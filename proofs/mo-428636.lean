import OMAStatements.S_mo_428636
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_428636.main := by
  intro D
  refine ⟨fun i => inferInstance, fun z => D.ι_jointly_surjective z,
    fun i j x y => D.ι_eq_iff i j x y, ?_⟩
  intro Y g hg
  refine ⟨Multicoequalizer.desc D.diagram Y g (fun ⟨i, j⟩ => hg i j), ?_, ?_⟩
  · intro i
    exact Multicoequalizer.π_desc D.diagram Y g (fun ⟨i, j⟩ => hg i j) i
  · intro h hh
    apply Multicoequalizer.hom_ext
    intro b
    exact (hh b).trans (Multicoequalizer.π_desc D.diagram Y g (fun ⟨i, j⟩ => hg i j) b).symm

