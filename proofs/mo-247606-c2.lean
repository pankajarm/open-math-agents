import OMAStatements.S_mo_247606_c2

open CategoryTheory SSet.Subcomplex OMA.S_mo_247606_c2 Opposite Simplicial

theorem OMA.solution : type_of% @OMA.S_mo_247606_c2.main := by
  intro C inst P Q
  let A := piece P
  let B := piece Q
  constructor
  · intro sq a b f
    let u := SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)
    let v := SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)
    let d := sq.desc u v rfl
    have hd : d ≫ (A ⊔ B).ι = 𝟙 (nerve C) := by
      apply sq.hom_ext
      · have hu : (piece P).ι ≫ d = u := sq.inl_desc u v rfl
        rw [← Category.assoc, hu, Category.comp_id]
        rfl
      · have hv : (piece Q).ι ≫ d = v := sq.inr_desc u v rfl
        rw [← Category.assoc, hv, Category.comp_id]
        rfl
    let x : (nerve C).obj (op ⦋1⦌) := ComposableArrows.mk₁ f
    have hx : (d.app _ x).val = x := congrArg (fun t : nerve C ⟶ nerve C =>
      t.app (op ⦋1⦌) x) hd
    have hy : x ∈ (A ⊔ B).obj (op ⦋1⦌) :=
      hx ▸ (d.app _ x).property
    rcases hy with h | h
    · exact Or.inl ⟨h 0, h 1⟩
    · exact Or.inr ⟨h 0, h 1⟩
  · intro h
    have cov : A ⊔ B = ⊤ := by
      apply top_unique
      intro n x _
      let t : ComposableArrows C n.unop.len := x
      by_cases hp : ∀ i, P (t.obj i)
      · exact Or.inl hp
      push Not at hp
      obtain ⟨i, hi⟩ := hp
      right
      intro j
      rcases le_total i j with hij | hji
      · exact ((h _ _ (t.map (CategoryTheory.homOfLE hij))).resolve_left (fun p => hi p.1)).2
      · exact ((h _ _ (t.map (CategoryTheory.homOfLE hji))).resolve_left (fun p => hi p.2)).1
    have sq : SSet.Subcomplex.BicartSq (A ⊓ B) A B ⊤ := ⟨cov, rfl⟩
    exact (SSet.Subcomplex.BicartSq.isPushout sq).of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (topIso (nerve C)) rfl rfl rfl rfl
