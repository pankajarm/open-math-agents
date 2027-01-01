import OMAStatements.S_mo_348046_c2
open CategoryTheory OMA.S_mo_348046_c2

variable {A B : Type} [Ring A] [Ring B]

private lemma elt_eval (X : ModuleCat.{0} A) (x : X) (a : A) :
    (elt X x).hom a = a • x := rfl

private lemma elt_ext {X : ModuleCat.{0} A} {f g : Reg A ⟶ X}
    (h : f.hom (1 : A) = g.hom (1 : A)) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : (a : A) • (1 : A) = a := mul_one _
  calc
    f.hom a = f.hom ((a : A) • (1 : A)) := congrArg f.hom ha.symm
    _ = g.hom ((a : A) • (1 : A)) := by rw [map_smul, h, map_smul]
    _ = g.hom a := congrArg g.hom ha

private lemma balanced_pair (F : ModuleCat.{0} A ⥤ ModuleCat.{0} B) [F.Additive]
    (X : ModuleCat.{0} A) : Balanced F X (F.obj X) (pair F X) := by
  constructor
  · intro x y
    unfold pair
    rw [← F.map_add]
    apply congrArg F.map
    apply elt_ext
    change (1 : A) • (x + y) = (1 : A) • x + (1 : A) • y
    simp
  · intro a x
    unfold pair right
    rw [← F.map_comp]
    apply congrArg F.map
    apply elt_ext
    change (1 : A) • (a • x) = ((1 : A) * a) • x
    simp

theorem OMA.solution : type_of% @OMA.S_mo_348046_c2.main := by
  intro A B _ _ F _ _
  refine ⟨?_, (balanced_pair F (Reg A)).1, (balanced_pair F (Reg A)).2, balanced_pair F, ?_, ?_⟩
  · unfold right
    rw [← F.map_id]
    apply congrArg F.map
    apply elt_ext
    exact one_mul (1 : A)
  · intro X Z f x
    unfold pair
    rw [← F.map_comp]
    apply congrArg F.map
    apply elt_ext
    change f.hom ((1 : A) • x) = (1 : A) • f.hom x
    simp
  · intro X Y b hb
    let Z := F.objPreimage Y
    let i : F.obj Z ≅ Y := F.objObjPreimageIso Y
    let u : X → (Reg A ⟶ Z) := fun x => F.preimage (b x ≫ i.inv)
    have hu (x : X) : F.map (u x) = b x ≫ i.inv := F.map_preimage _
    have ha (x y : X) : u (x + y) = u x + u y := by
      apply F.map_injective
      rw [F.map_add, hu, hu, hu, hb.1, Preadditive.add_comp]
    have hs (a : A) (x : X) : u (a • x) = elt (Reg A) a ≫ u x := by
      apply F.map_injective
      rw [F.map_comp, hu, hu, hb.2, Category.assoc]
      rfl
    let g : X →ₗ[A] Z :=
      { toFun := fun x => (u x).hom (1 : A)
        map_add' := fun x y => by rw [ha]; rfl
        map_smul' := fun a x => by
          rw [hs, ModuleCat.hom_comp, LinearMap.comp_apply, elt_eval, one_smul]
          change (u x).hom a = a • (u x).hom (1 : A)
          rw [← map_smul]
          exact congrArg (u x).hom (mul_one a).symm }
    let m : X ⟶ Z := ModuleCat.ofHom g
    have hm (x : X) : elt X x ≫ m = u x := by
      apply elt_ext
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, elt_eval, one_smul]
      rfl
    refine ⟨F.map m ≫ i.hom, ?_, ?_⟩
    · intro x
      unfold pair
      rw [← Category.assoc, ← F.map_comp, hm, hu, Category.assoc, i.inv_hom_id, Category.comp_id]
    · intro h hh
      let l : X ⟶ Z := F.preimage (h ≫ i.inv)
      have hl : F.map l = h ≫ i.inv := F.map_preimage _
      have he : l = m := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have e : elt X x ≫ l = elt X x ≫ m := by
          apply F.map_injective
          rw [hm, hu, F.map_comp, hl, ← Category.assoc]
          change (pair F X x ≫ h) ≫ i.inv = _
          rw [hh]
        have e' := congrArg (fun z : Reg A ⟶ Z => z.hom (1 : A)) e
        change l.hom ((1 : A) • x) = m.hom ((1 : A) • x) at e'
        simpa only [one_smul] using e'
      rw [← he, hl, Category.assoc, i.inv_hom_id, Category.comp_id]
