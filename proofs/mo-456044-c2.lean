import OMAStatements.S_mo_456044_c2

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_456044_c2.main := by
  intro C _ _ _ X Y U x y W p q sec over base graphs
  let G := fun T a => (p T a).symm ≪≫ q T a
  have GP (T : C) a : (p T a).hom ≫ (G T a).hom = (q T a).hom := by simp [G]
  have first (T : C) a : (G T a).hom ≫ prod.fst = prod.fst := by
    rw [← cancel_epi (p T a).hom, ← Category.assoc, GP, over]
  have nat (T : C) a V (k : V ⟶ T) :
      (G V (k ≫ a)).hom ≫ prod.map k (𝟙 Y) = prod.map k (𝟙 X) ≫ (G T a).hom := by
    obtain ⟨b, bp, bq⟩ := base T a V k
    rw [← cancel_epi (p V (k ≫ a)).hom, ← Category.assoc, GP,
      ← Category.assoc, ← bp, Category.assoc, GP, bq]
  let ev := prod.lift (𝟙 U) (x U) ≫ (G U (𝟙 U)).hom ≫ prod.snd
  have eval (T : C) (a : T ⟶ U) :
      a ≫ ev = prod.lift (𝟙 T) (x T) ≫ (G T a).hom ≫ prod.snd := by
    have h := nat U (𝟙 U) T a
    rw [Category.comp_id] at h
    have hx : a ≫ prod.lift (𝟙 U) (x U) =
        prod.lift (𝟙 T) (x T) ≫ prod.map a (𝟙 X) := by simp [(sec U T a).1]
    unfold ev
    rw [← Category.assoc, hx, Category.assoc, ← Category.assoc (prod.map a (𝟙 X)),
      ← h, Category.assoc (G T a).hom]
    simp
  let i := equalizer.ι ev (y U)
  refine ⟨equalizer ev (y U), fun T a => G T (a ≫ i), ?_, ?_, ?_⟩
  · intro T a
    refine ⟨first T _, prod.hom_ext ?_ ?_⟩
    · rw [Category.assoc, first, prod.lift_fst, prod.lift_fst]
    · rw [Category.assoc, ← eval, prod.lift_snd, ← (sec U T (a ≫ i)).2,
        Category.assoc, Category.assoc, equalizer.condition]
  · intro T a V k
    dsimp only
    rw [Category.assoc]
    exact nat T (a ≫ i) V k
  · intro T f hf hp
    obtain ⟨a, ha, uniq⟩ := graphs T f hf
    have he : (G T a).hom = f.hom := (cancel_epi (p T a).hom).mp ((GP T a).trans ha.symm)
    have ea : a ≫ ev = a ≫ y U := by
      rw [eval, he, ← Category.assoc, hp, prod.lift_snd, (sec U T a).2]
    refine ⟨equalizer.lift a ea, ?_, ?_⟩
    · unfold i
      dsimp only
      rw [equalizer.lift_ι]
      exact Iso.ext he
    · intro b hb
      change G T (b ≫ i) = f at hb
      apply equalizer.hom_ext
      rw [equalizer.lift_ι]
      apply uniq
      rw [← hb]
      exact GP T _
