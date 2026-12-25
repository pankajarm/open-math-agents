import OMAStatements.S_arxiv_2103_00094
import Mathlib

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00094.main := by
  intro k _ C _ _ _ _ _ _ _ _ _ _ _ U V p _ f h
  obtain ⟨h0, -, hu⟩ := h
  have hl : OMA.S_arxiv_2103_00094.leftLeg (p ≫ f) ≫ p =
      (p ▷ V ≫ U ◁ p) ≫ OMA.S_arxiv_2103_00094.leftLeg f := by
    simp only [OMA.S_arxiv_2103_00094.leftLeg, Category.assoc, comp_whiskerRight]
    rw [← leftUnitor_naturality, ← whisker_exchange_assoc]
  have hr : OMA.S_arxiv_2103_00094.rightLeg (p ≫ f) ≫ p =
      (p ▷ V ≫ U ◁ p) ≫ OMA.S_arxiv_2103_00094.rightLeg f := by
    simp only [OMA.S_arxiv_2103_00094.rightLeg, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [← rightUnitor_naturality, whisker_exchange_assoc, ← whisker_exchange_assoc p p]
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact h0 Limits.comp_zero
  · simp only [OMA.S_arxiv_2103_00094.leftLeg, OMA.S_arxiv_2103_00094.rightLeg, Category.assoc]
    rw [← leftUnitor_naturality, ← rightUnitor_naturality, ← whisker_exchange_assoc,
      unitors_equal]
  · intro Y a ha
    have : OMA.S_arxiv_2103_00094.leftLeg (p ≫ f) ≫ (p ≫ a) =
        OMA.S_arxiv_2103_00094.rightLeg (p ≫ f) ≫ (p ≫ a) := by
      rw [reassoc_of% hl, reassoc_of% hr, ha]
    obtain ⟨b, hb, huniq⟩ := hu (p ≫ a) this
    refine ⟨b, ?_, fun c hc => huniq c ?_⟩
    · exact (cancel_epi p).1 (by simpa using hb)
    · show (p ≫ f) ≫ c = p ≫ a
      rw [Category.assoc, hc]
