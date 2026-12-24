import OMAStatements.S_mo_120147
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_120147.main := by
  intro X Y I J _ _ f g hf hg
  refine ⟨_, (Homeomorph.sumArrowHomeomorphProdArrow (ι := I) (ι' := J) (X := ℝ)).symm.isClosedEmbedding.comp (hf.prodMap hg)⟩
