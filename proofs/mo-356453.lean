import OMAStatements.S_mo_356453
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_356453.main := by
  intro C _ A B f
  unfold OMA.S_mo_356453.isLocal
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    exact ⟨fun a b _ => hT.hom_ext a b, fun g => ⟨hT.from B, hT.hom_ext _ _⟩⟩
  · intro X Y c hc hX hY
    constructor
    · intro a b hab
      simp only at hab
      apply BinaryFan.IsLimit.hom_ext hc
      · apply hX.1
        exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) hab).trans (Category.assoc _ _ _))
      · apply hY.1
        exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) hab).trans (Category.assoc _ _ _))
    · intro g
      obtain ⟨p, hp⟩ := hX.2 (g ≫ c.fst)
      obtain ⟨q, hq⟩ := hY.2 (g ≫ c.snd)
      obtain ⟨l, h1, h2⟩ := BinaryFan.IsLimit.lift' hc p q
      refine ⟨l, ?_⟩
      apply BinaryFan.IsLimit.hom_ext hc
      · simp only [Category.assoc, h1]; exact hp
      · simp only [Category.assoc, h2]; exact hq
  · intro X Y u v c hc hX hY
    constructor
    · intro a b hab
      simp only at hab
      apply Fork.IsLimit.hom_ext hc
      apply hX.1
      exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) hab).trans (Category.assoc _ _ _))
    · intro g
      obtain ⟨p, hp⟩ := hX.2 (g ≫ c.ι)
      simp only at hp
      have hpuv : p ≫ u = p ≫ v := by
        apply hY.1
        simp only [← Category.assoc, hp]
        simp only [Category.assoc, c.condition]
      obtain ⟨l, hl⟩ := Fork.IsLimit.lift' hc p hpuv
      refine ⟨l, ?_⟩
      apply Fork.IsLimit.hom_ext hc
      simp only [Category.assoc, hl]; exact hp
  · intro X Y s r hsr hY
    constructor
    · intro a b hab
      simp only at hab
      have : a ≫ s = b ≫ s := by
        apply hY.1
        exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) hab).trans (Category.assoc _ _ _))
      have := congrArg (· ≫ r) this
      simpa [Category.assoc, hsr] using this
    · intro g
      obtain ⟨p, hp⟩ := hY.2 (g ≫ s)
      simp only at hp
      refine ⟨p ≫ r, ?_⟩
      simp only [← Category.assoc, hp]
      simp [hsr]
  · intro X Y e hY
    constructor
    · intro a b hab
      simp only at hab
      have : a ≫ e.hom = b ≫ e.hom := by
        apply hY.1
        exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) hab).trans (Category.assoc _ _ _))
      exact (cancel_mono e.hom).1 this
    · intro g
      obtain ⟨p, hp⟩ := hY.2 (g ≫ e.hom)
      simp only at hp
      refine ⟨p ≫ e.inv, ?_⟩
      simp only [← Category.assoc, hp]
      simp
