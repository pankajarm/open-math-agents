import OMAStatements.S_mo_34750
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_34750.main := by
  intro T _ J _ X label monotone_map
  refine ⟨?_, ?_⟩
  · intro c hc h
    refine ⟨fun x => Classical.choose (h x), ?_, ?_⟩
    · intro j x
      exact (Classical.choose_spec (h x)).1 ⟨j, rfl⟩
    · intro s ls hls
      refine ⟨fun x => hc.lift s x, ⟨?_, ?_⟩, ?_⟩
      · intro j x
        exact ConcreteCategory.congr_hom (hc.fac s j) x
      · intro x
        apply (Classical.choose_spec (h _)).2
        rintro _ ⟨j, rfl⟩
        have := ConcreteCategory.congr_hom (hc.fac s j) x
        simp only [ConcreteCategory.comp_apply] at this
        dsimp only
        rw [this]
        exact hls j x
      · rintro g ⟨hg, -⟩
        have := hc.uniq s (TypeCat.ofHom g) (fun j => by ext x; simp [hg j x])
        funext x
        rw [← this]; rfl
  · intro c hc h
    refine ⟨fun x => Classical.choose (h x), ?_, ?_⟩
    · intro j y
      exact (Classical.choose_spec (h _)).1 ⟨j, y, rfl, rfl⟩
    · intro s ls hls
      refine ⟨fun x => hc.desc s x, ⟨?_, ?_⟩, ?_⟩
      · intro j y
        exact ConcreteCategory.congr_hom (hc.fac s j) y
      · intro x
        apply (Classical.choose_spec (h x)).2
        rintro _ ⟨j, y, rfl, rfl⟩
        have := ConcreteCategory.congr_hom (hc.fac s j) y
        simp only [ConcreteCategory.comp_apply] at this
        dsimp only
        rw [this]
        exact hls j y
      · rintro g ⟨hg, -⟩
        have := hc.uniq s (TypeCat.ofHom g) (fun j => by ext y; simp [hg j y])
        funext x
        rw [← this]; rfl
