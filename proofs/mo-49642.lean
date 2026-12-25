import OMAStatements.S_mo_49642
import Mathlib

open OMA.S_mo_49642 in
theorem OMA.solution : type_of% @OMA.S_mo_49642.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k L _ _ _ l hl ζ h
    have hz : ζ ∈ relAlgClosure k L := by
      show IsAlgebraic k ζ
      exact (h.isIntegral hl).tower_top.isAlgebraic
    refine ⟨hz, ?_⟩
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact hz
  · intro k K L _ _ _ _ _ _ _ _ _ _ x
    haveI : IsGalois K L := IsGalois.mk
    constructor
    · intro h
      have h2 : x.1 ∈ (⊥ : IntermediateField K L) := by
        rw [IsGalois.mem_bot_iff_fixed]
        intro σ
        exact congrArg Subtype.val (h σ)
      exact IntermediateField.mem_bot.mp h2
    · rintro ⟨y, hy⟩ σ
      apply Subtype.ext
      show σ x.1 = x.1
      rw [← hy]
      exact σ.commutes y
  · intro F _ g u v
    simp only [stdSympForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  · intro G F _ _ χ
    exact QuotientGroup.kerLift_injective χ
