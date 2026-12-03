import OMAStatements.S_mo_446351
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory Topology in
theorem OMA.solution : type_of% @OMA.S_mo_446351.main := by
  intro S
  letI := Over.cartesianMonoidalCategory S
  intro G X _ _
  refine ⟨coequalizer (ModObj.smul (M := G) (X := X)) (snd G X),
    coequalizer.π _ _, ?_, coequalizer.condition _ _, ?_⟩
  · have h := isColimitOfHasCoequalizerOfPreservesColimit (Over.forget S)
      (ModObj.smul (M := G) (X := X)) (snd G X)
    exact TopCat.isQuotientMap_of_isColimit_cofork _ h
  · intro Y f hf
    refine ⟨coequalizer.desc f hf, coequalizer.π_desc _ _, ?_⟩
    intro d hd
    apply coequalizer.hom_ext
    rw [hd, coequalizer.π_desc]

