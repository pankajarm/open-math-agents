import OMAStatements.S_mo_439853
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_439853.main := by
  intro S B C G family _ ηbar
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) (IsPullback.of_hasPullback (Limits.prod.map (𝟙 S) ηbar) family).flip inferInstance
