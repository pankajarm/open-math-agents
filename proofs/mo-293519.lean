import OMAStatements.S_mo_293519

namespace OMA.S_mo_293519

/-! ## Pillar 1A & 1B: Weakly Smothering Liftings & Non-Uniqueness -/

private theorem pillar1A :
    ∀ (C D E : Cat) (F : Functor C D) (H : Functor C E),
      IsWeaklySmothering F →
      (∀ Y : D.Obj, ∃ X : C.Obj, Nonempty (Iso D (F.obj X) Y)) ∧
      (∀ (X₁ X₂ : C.Obj) (φ : Iso D (F.obj X₁) (F.obj X₂)),
        ∃ α : Iso C X₁ X₂, F.map α.hom = φ.hom ∧ Nonempty (Iso E (H.obj X₁) (H.obj X₂))) := by
  intro C D E F H ⟨hcons, hfull, hess⟩
  refine ⟨hess, ?_⟩
  intro X₁ X₂ φ
  rcases hfull φ.hom with ⟨f, hf⟩
  have hisoD : IsIso (F.map f) := ⟨φ.inv, by rw [hf]; exact φ.hom_inv, by rw [hf]; exact φ.inv_hom⟩
  rcases hcons f hisoD with ⟨g, hfg, hgf⟩
  let α : Iso C X₁ X₂ := ⟨f, g, hfg, hgf⟩
  refine ⟨α, hf, ⟨⟨H.map f, H.map g, ?_, ?_⟩⟩⟩
  · rw [← H.map_comp, hfg, H.map_id]
  · rw [← H.map_comp, hgf, H.map_id]

private def unitCat : Cat where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

private def bz2ToUnit : Functor BZ2 unitCat where
  obj := fun _ => PUnit.unit
  map := fun _ => PUnit.unit
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private theorem pillar1B :
    ∃ (C D : Cat) (F : Functor C D),
      IsSmothering F ∧ ¬ IsFaithful F ∧
      ∃ (X : C.Obj) (α₁ α₂ : Iso C X X),
        α₁.hom ≠ α₂.hom ∧ F.map α₁.hom = D.id (F.obj X) ∧ F.map α₂.hom = D.id (F.obj X) := by
  refine ⟨BZ2, unitCat, bz2ToUnit, ⟨?_, ?_, ?_⟩, ?_, PUnit.unit,
    ⟨false, false, rfl, rfl⟩, ⟨true, true, rfl, rfl⟩, (by intro h; cases h), rfl, rfl⟩
  · intro X Y f _
    exact ⟨f, by cases f <;> rfl, by cases f <;> rfl⟩
  · intro X Y _
    exact ⟨false, rfl⟩
  · intro Y
    exact ⟨PUnit.unit, rfl⟩
  · intro hfaith
    have heq : (false : BZ2.Hom PUnit.unit PUnit.unit) = true := @hfaith PUnit.unit PUnit.unit false true rfl
    exact Bool.false_ne_true heq

/-! ## Bicategory Helpers for Pillar 2A -/

private noncomputable def quotOut {α : Type} {r : α → α → Prop} (q : Quot r) : α :=
  Classical.choose (Quot.exists_rep q)

private theorem quotOut_eq {α : Type} {r : α → α → Prop} (q : Quot r) :
    Quot.mk r (quotOut q) = q :=
  Classical.choose_spec (Quot.exists_rep q)

private theorem hom2Rel_of_quot_eq {K : Cat21} {X Y : K.Obj} {f g : K.Hom1 X Y}
    (h : (Quot.mk (Hom2Rel K X Y) f : (HoCat K).Hom X Y) = Quot.mk (Hom2Rel K X Y) g) :
    Hom2Rel K X Y f g := by
  let P : (HoCat K).Hom X Y → Prop :=
    Quot.lift (fun x => Hom2Rel K X Y f x)
      (fun _ _ ⟨α⟩ => propext ⟨fun ⟨β⟩ => ⟨K.vcomp2 β α⟩, fun ⟨β⟩ => ⟨K.vcomp2 β (K.inv2 α)⟩⟩)
  have hf : P (Quot.mk (Hom2Rel K X Y) f) := ⟨K.id2 f⟩
  rw [h] at hf
  exact hf

private theorem vcomp2_cancel_l {K : Cat21} {X Y : K.Obj} {f g h : K.Hom1 X Y}
    (α : K.Hom2 f g) {β₁ β₂ : K.Hom2 g h} (heq : K.vcomp2 α β₁ = K.vcomp2 α β₂) : β₁ = β₂ := by
  have h1 := congrArg (K.vcomp2 (K.inv2 α)) heq
  rw [← K.vcomp2_assoc, ← K.vcomp2_assoc, K.inv2_vcomp2, K.id2_vcomp2, K.id2_vcomp2] at h1
  exact h1

private theorem vcomp2_cancel_r {K : Cat21} {X Y : K.Obj} {f g h : K.Hom1 X Y}
    {α₁ α₂ : K.Hom2 f g} (β : K.Hom2 g h) (heq : K.vcomp2 α₁ β = K.vcomp2 α₂ β) : α₁ = α₂ := by
  have h1 := congrArg (fun k => K.vcomp2 k (K.inv2 β)) heq
  rw [K.vcomp2_assoc, K.vcomp2_assoc, K.vcomp2_inv2, K.vcomp2_id2, K.vcomp2_id2] at h1
  exact h1

private theorem inv2_assoc_nat_l {K : Cat21} {W X Y Z : K.Obj} {f₁ f₂ : K.Hom1 W X}
    (α : K.Hom2 f₁ f₂) (g : K.Hom1 X Y) (h : K.Hom1 Y Z) :
    K.vcomp2 (K.inv2 (K.assoc f₁ g h)) (K.rwhisker (K.rwhisker α g) h) =
      K.vcomp2 (K.rwhisker α (K.comp1 g h)) (K.inv2 (K.assoc f₂ g h)) := by
  apply vcomp2_cancel_l (K.assoc f₁ g h)
  apply vcomp2_cancel_r (K.assoc f₂ g h)
  simp only [K.vcomp2_assoc]
  rw [← K.vcomp2_assoc (K.assoc f₁ g h) (K.inv2 (K.assoc f₁ g h)), K.vcomp2_inv2, K.id2_vcomp2,
    K.inv2_vcomp2, K.vcomp2_id2]
  exact K.assoc_nat_l α g h

private theorem inv2_assoc_nat_r {K : Cat21} {W X Y Z : K.Obj} (f : K.Hom1 W X)
    (g : K.Hom1 X Y) {h₁ h₂ : K.Hom1 Y Z} (α : K.Hom2 h₁ h₂) :
    K.vcomp2 (K.inv2 (K.assoc f g h₁)) (K.lwhisker (K.comp1 f g) α) =
      K.vcomp2 (K.lwhisker f (K.lwhisker g α)) (K.inv2 (K.assoc f g h₂)) := by
  apply vcomp2_cancel_l (K.assoc f g h₁)
  apply vcomp2_cancel_r (K.assoc f g h₂)
  simp only [K.vcomp2_assoc]
  rw [← K.vcomp2_assoc (K.assoc f g h₁) (K.inv2 (K.assoc f g h₁)), K.vcomp2_inv2, K.id2_vcomp2,
    K.inv2_vcomp2, K.vcomp2_id2]
  exact K.assoc_nat_r f g α

/-- Conjugation by `g ∘ f ≅ id` recovers any 2-cell `ψ` from `lwhisker g (lwhisker f ψ)`. -/
private theorem lwhisker_conj {K : Cat21} {X Y Z : K.Obj}
    (f : K.Hom1 X Y) (g : K.Hom1 Y X) (η : K.Hom2 (K.comp1 g f) (K.id1 Y))
    {p q : K.Hom1 Y Z} (ψ : K.Hom2 p q) :
    K.vcomp2 (K.inv2 (K.lunit p))
      (K.vcomp2 (K.rwhisker (K.inv2 η) p)
        (K.vcomp2 (K.assoc g f p)
          (K.vcomp2 (K.lwhisker g (K.lwhisker f ψ))
            (K.vcomp2 (K.inv2 (K.assoc g f q))
              (K.vcomp2 (K.rwhisker η q) (K.lunit q)))))) = ψ := by
  rw [← K.vcomp2_assoc (K.assoc g f p), ← K.assoc_nat_r g f ψ,
    K.vcomp2_assoc (K.lwhisker (K.comp1 g f) ψ),
    ← K.vcomp2_assoc (K.assoc g f q) (K.inv2 (K.assoc g f q)), K.vcomp2_inv2, K.id2_vcomp2,
    ← K.vcomp2_assoc (K.rwhisker (K.inv2 η) p), K.interchange (K.inv2 η) ψ,
    K.vcomp2_assoc (K.lwhisker (K.id1 Y) ψ), ← K.vcomp2_assoc (K.rwhisker (K.inv2 η) q),
    ← K.rwhisker_vcomp2, K.inv2_vcomp2, K.rwhisker_id2, K.id2_vcomp2,
    K.lunit_nat ψ, ← K.vcomp2_assoc, K.inv2_vcomp2, K.id2_vcomp2]

/-- If `f` is an equivalence in `K`, then `lwhisker f` is surjective on 2-cells. -/
private theorem lwhisker_equiv_surj {K : Cat21} {X Y Z : K.Obj}
    (f : K.Hom1 X Y) (g : K.Hom1 Y X)
    (ε : K.Hom2 (K.comp1 f g) (K.id1 X)) (η : K.Hom2 (K.comp1 g f) (K.id1 Y))
    {p q : K.Hom1 Y Z} (θ : K.Hom2 (K.comp1 f p) (K.comp1 f q)) :
    ∃ ψ : K.Hom2 p q, K.lwhisker f ψ = θ := by
  let ψ : K.Hom2 p q :=
    K.vcomp2 (K.inv2 (K.lunit p))
      (K.vcomp2 (K.rwhisker (K.inv2 η) p)
        (K.vcomp2 (K.assoc g f p)
          (K.vcomp2 (K.lwhisker g θ)
            (K.vcomp2 (K.inv2 (K.assoc g f q))
              (K.vcomp2 (K.rwhisker η q) (K.lunit q))))))
  refine ⟨ψ, ?_⟩
  have h1 : K.lwhisker g (K.lwhisker f ψ) = K.lwhisker g θ := by
    have hL := lwhisker_conj f g η ψ
    have hR : K.vcomp2 (K.inv2 (K.lunit p))
        (K.vcomp2 (K.rwhisker (K.inv2 η) p)
          (K.vcomp2 (K.assoc g f p)
            (K.vcomp2 (K.lwhisker g (K.lwhisker f ψ))
              (K.vcomp2 (K.inv2 (K.assoc g f q))
                (K.vcomp2 (K.rwhisker η q) (K.lunit q)))))) =
      K.vcomp2 (K.inv2 (K.lunit p))
        (K.vcomp2 (K.rwhisker (K.inv2 η) p)
          (K.vcomp2 (K.assoc g f p)
            (K.vcomp2 (K.lwhisker g θ)
              (K.vcomp2 (K.inv2 (K.assoc g f q))
                (K.vcomp2 (K.rwhisker η q) (K.lunit q)))))) := hL
    have h2 := vcomp2_cancel_l (K.inv2 (K.lunit p)) hR
    have h3 := vcomp2_cancel_l (K.rwhisker (K.inv2 η) p) h2
    have h4 := vcomp2_cancel_l (K.assoc g f p) h3
    have h5 := vcomp2_cancel_r (K.vcomp2 (K.inv2 (K.assoc g f q)) (K.vcomp2 (K.rwhisker η q) (K.lunit q))) h4
    exact h5
  have h2 := lwhisker_conj g f ε (K.lwhisker f ψ)
  have h3 := lwhisker_conj g f ε θ
  rw [h1] at h2
  exact h2.symm.trans h3

/-- Automatic `nat_comp` when the first morphism is an identity `I.id a`. -/
private theorem nat_comp_id_left {I : Cat} {K : Cat21} {F G : PsFunctor I K}
    (app : ∀ a : I.Obj, K.Hom1 (F.obj a) (G.obj a))
    (nat : ∀ {a b : I.Obj} (u : I.Hom a b),
      K.Hom2 (K.comp1 (F.map u) (app b)) (K.comp1 (app a) (G.map u)))
    (nat_id : ∀ a : I.Obj,
      K.vcomp2 (K.rwhisker (F.unitIso a) (app a)) (nat (I.id a)) =
        K.vcomp2 (K.lunit (app a))
          (K.vcomp2 (K.inv2 (K.runit (app a))) (K.lwhisker (app a) (G.unitIso a))))
    {a b : I.Obj} (v : I.Hom a b) (hid : I.comp (I.id a) v = v) :
    K.vcomp2 (K.rwhisker (F.compIso (I.id a) v) (app b)) (nat (I.comp (I.id a) v)) =
      K.vcomp2 (K.assoc (F.map (I.id a)) (F.map v) (app b))
        (K.vcomp2 (K.lwhisker (F.map (I.id a)) (nat v))
          (K.vcomp2 (K.inv2 (K.assoc (F.map (I.id a)) (app a) (G.map v)))
            (K.vcomp2 (K.rwhisker (nat (I.id a)) (G.map v))
              (K.vcomp2 (K.assoc (app a) (G.map (I.id a)) (G.map v))
                (K.lwhisker (app a) (G.compIso (I.id a) v)))))) := by
  apply vcomp2_cancel_l (K.rwhisker (K.rwhisker (F.unitIso a) (F.map v)) (app b))
  have hFl' : K.vcomp2 (K.rwhisker (F.unitIso a) (F.map v)) (F.compIso (I.id a) v) =
      hom2TargetCast (congrArg F.map hid).symm (K.lunit (F.map v)) := F.left_unit v
  have hGl' : K.vcomp2 (K.rwhisker (G.unitIso a) (G.map v)) (G.compIso (I.id a) v) =
      hom2TargetCast (congrArg G.map hid).symm (K.lunit (G.map v)) := G.left_unit v
  rw [← K.vcomp2_assoc, ← K.rwhisker_vcomp2, hFl']
  rw [← K.vcomp2_assoc, K.assoc_nat_l (F.unitIso a) (F.map v) (app b),
    K.vcomp2_assoc, ← K.vcomp2_assoc (K.rwhisker (F.unitIso a) _),
    K.interchange (F.unitIso a) (nat v),
    K.vcomp2_assoc, ← K.vcomp2_assoc (K.rwhisker (F.unitIso a) _),
    ← inv2_assoc_nat_l (F.unitIso a) (app a) (G.map v),
    K.vcomp2_assoc, ← K.vcomp2_assoc (K.rwhisker (K.rwhisker (F.unitIso a) (app a)) _),
    ← K.rwhisker_vcomp2, nat_id a,
    K.rwhisker_vcomp2, K.rwhisker_vcomp2]
  simp only [K.vcomp2_assoc]
  rw [← K.vcomp2_assoc (K.rwhisker (K.lwhisker (app a) (G.unitIso a)) (G.map v)),
    K.assoc_nat_m (app a) (G.unitIso a) (G.map v),
    K.vcomp2_assoc, ← K.lwhisker_vcomp2, hGl']
  have hcast : ∀ (v' : I.Hom a b) (hv' : v' = v),
      K.vcomp2 (K.rwhisker (hom2TargetCast (congrArg F.map hv').symm (K.lunit (F.map v))) (app b)) (nat v') =
      K.vcomp2 (K.assoc (K.id1 (F.obj a)) (F.map v) (app b))
        (K.vcomp2 (K.lwhisker (K.id1 (F.obj a)) (nat v))
          (K.vcomp2 (K.inv2 (K.assoc (K.id1 (F.obj a)) (app a) (G.map v)))
            (K.vcomp2 (K.rwhisker (K.lunit (app a)) (G.map v))
              (K.vcomp2 (K.rwhisker (K.inv2 (K.runit (app a))) (G.map v))
                (K.vcomp2 (K.assoc (app a) (K.id1 (G.obj a)) (G.map v))
                  (K.lwhisker (app a) (hom2TargetCast (congrArg G.map hv').symm (K.lunit (G.map v))))))))) := by
    intro v' hv'; subst hv'
    dsimp only [hom2TargetCast]
    rw [K.triangle (app a) (G.map v'),
      ← K.rwhisker_vcomp2, K.inv2_vcomp2, K.rwhisker_id2, K.vcomp2_id2]
    have hlc : K.vcomp2 (K.inv2 (K.assoc (K.id1 (F.obj a)) (app a) (G.map v')))
        (K.rwhisker (K.lunit (app a)) (G.map v')) = K.lunit (K.comp1 (app a) (G.map v')) := by
      apply vcomp2_cancel_l (K.assoc (K.id1 (F.obj a)) (app a) (G.map v'))
      rw [← K.vcomp2_assoc, K.vcomp2_inv2, K.id2_vcomp2, K.lunit_comp]
    rw [hlc, K.lunit_nat (nat v'), ← K.vcomp2_assoc, K.lunit_comp]
  exact hcast (I.comp (I.id a) v) hid

/-- Automatic `nat_comp` when the second morphism is an identity `I.id b`. -/
private theorem nat_comp_id_right {I : Cat} {K : Cat21} {F G : PsFunctor I K}
    (app : ∀ a : I.Obj, K.Hom1 (F.obj a) (G.obj a))
    (nat : ∀ {a b : I.Obj} (u : I.Hom a b),
      K.Hom2 (K.comp1 (F.map u) (app b)) (K.comp1 (app a) (G.map u)))
    (nat_id : ∀ a : I.Obj,
      K.vcomp2 (K.rwhisker (F.unitIso a) (app a)) (nat (I.id a)) =
        K.vcomp2 (K.lunit (app a))
          (K.vcomp2 (K.inv2 (K.runit (app a))) (K.lwhisker (app a) (G.unitIso a))))
    {a b : I.Obj} (u : I.Hom a b) (hid : I.comp u (I.id b) = u) :
    K.vcomp2 (K.rwhisker (F.compIso u (I.id b)) (app b)) (nat (I.comp u (I.id b))) =
      K.vcomp2 (K.assoc (F.map u) (F.map (I.id b)) (app b))
        (K.vcomp2 (K.lwhisker (F.map u) (nat (I.id b)))
          (K.vcomp2 (K.inv2 (K.assoc (F.map u) (app b) (G.map (I.id b))))
            (K.vcomp2 (K.rwhisker (nat u) (G.map (I.id b)))
              (K.vcomp2 (K.assoc (app a) (G.map u) (G.map (I.id b)))
                (K.lwhisker (app a) (G.compIso u (I.id b))))))) := by
  apply vcomp2_cancel_l (K.rwhisker (K.lwhisker (F.map u) (F.unitIso b)) (app b))
  have hFr' : K.vcomp2 (K.lwhisker (F.map u) (F.unitIso b)) (F.compIso u (I.id b)) =
      hom2TargetCast (congrArg F.map hid).symm (K.runit (F.map u)) := F.right_unit u
  have hGr' : K.vcomp2 (K.lwhisker (G.map u) (G.unitIso b)) (G.compIso u (I.id b)) =
      hom2TargetCast (congrArg G.map hid).symm (K.runit (G.map u)) := G.right_unit u
  rw [← K.vcomp2_assoc, ← K.rwhisker_vcomp2, hFr']
  rw [← K.vcomp2_assoc, K.assoc_nat_m (F.map u) (F.unitIso b) (app b),
    K.vcomp2_assoc, ← K.vcomp2_assoc (K.lwhisker (F.map u) (K.rwhisker (F.unitIso b) (app b))),
    ← K.lwhisker_vcomp2, nat_id b, K.lwhisker_vcomp2, K.lwhisker_vcomp2]
  simp only [K.vcomp2_assoc]
  rw [← K.vcomp2_assoc (K.lwhisker (F.map u) (K.lwhisker (app b) (G.unitIso b))),
    ← inv2_assoc_nat_r (F.map u) (app b) (G.unitIso b),
    K.vcomp2_assoc, ← K.vcomp2_assoc (K.lwhisker (K.comp1 (F.map u) (app b)) (G.unitIso b)),
    ← K.interchange (nat u) (G.unitIso b),
    K.vcomp2_assoc, ← K.vcomp2_assoc (K.lwhisker (K.comp1 (app a) (G.map u)) (G.unitIso b)),
    K.assoc_nat_r (app a) (G.map u) (G.unitIso b),
    K.vcomp2_assoc, ← K.lwhisker_vcomp2, hGr']
  have hcast : ∀ (u' : I.Hom a b) (hu' : u' = u),
      K.vcomp2 (K.rwhisker (hom2TargetCast (congrArg F.map hu').symm (K.runit (F.map u))) (app b)) (nat u') =
      K.vcomp2 (K.assoc (F.map u) (K.id1 (F.obj b)) (app b))
        (K.vcomp2 (K.lwhisker (F.map u) (K.lunit (app b)))
          (K.vcomp2 (K.lwhisker (F.map u) (K.inv2 (K.runit (app b))))
            (K.vcomp2 (K.inv2 (K.assoc (F.map u) (app b) (K.id1 (G.obj b))))
              (K.vcomp2 (K.rwhisker (nat u) (K.id1 (G.obj b)))
                (K.vcomp2 (K.assoc (app a) (G.map u) (K.id1 (G.obj b)))
                  (K.lwhisker (app a) (hom2TargetCast (congrArg G.map hu').symm (K.runit (G.map u))))))))) := by
    intro u' hu'; subst hu'
    dsimp only [hom2TargetCast]
    rw [← K.vcomp2_assoc (K.assoc (F.map u') (K.id1 (F.obj b)) (app b)), K.triangle (F.map u') (app b)]
    rw [K.runit_comp (app a) (G.map u'), K.runit_nat (nat u')]
    have hrc : K.vcomp2 (K.lwhisker (F.map u') (K.inv2 (K.runit (app b))))
        (K.inv2 (K.assoc (F.map u') (app b) (K.id1 (G.obj b)))) =
        K.inv2 (K.runit (K.comp1 (F.map u') (app b))) := by
      apply vcomp2_cancel_r (K.runit (K.comp1 (F.map u') (app b)))
      rw [K.inv2_vcomp2, ← K.runit_comp (F.map u') (app b), ← K.vcomp2_assoc,
        K.vcomp2_assoc (K.lwhisker (F.map u') (K.inv2 (K.runit (app b)))),
        K.inv2_vcomp2, K.vcomp2_id2, ← K.lwhisker_vcomp2, K.inv2_vcomp2, K.lwhisker_id2]
    rw [← K.vcomp2_assoc (K.lwhisker (F.map u') (K.inv2 (K.runit (app b)))), hrc,
      ← K.vcomp2_assoc (K.inv2 (K.runit _)), K.inv2_vcomp2, K.id2_vcomp2]
  exact hcast (I.comp u (I.id b)) hid

/-- Automatic `Modification.coherence` on an identity morphism `I.id a`. -/
private theorem mod_coh_id {I : Cat} {K : Cat21} {F G : PsFunctor I K}
    (α β : PsNatTrans F G) (mod : ∀ a : I.Obj, K.Hom2 (α.app a) (β.app a)) (a : I.Obj) :
    K.vcomp2 (α.nat (I.id a)) (K.rwhisker (mod a) (G.map (I.id a))) =
      K.vcomp2 (K.lwhisker (F.map (I.id a)) (mod a)) (β.nat (I.id a)) := by
  apply vcomp2_cancel_l (K.rwhisker (F.unitIso a) (α.app a))
  rw [← K.vcomp2_assoc, α.nat_id a]
  rw [← K.vcomp2_assoc (K.rwhisker (F.unitIso a) (α.app a)), K.interchange (F.unitIso a) (mod a),
    K.vcomp2_assoc (K.lwhisker (K.id1 (F.obj a)) (mod a)), β.nat_id a]
  simp only [K.vcomp2_assoc]
  rw [← K.interchange (mod a) (G.unitIso a),
    ← K.vcomp2_assoc (K.lwhisker (K.id1 (F.obj a)) (mod a)), K.lunit_nat (mod a),
    K.vcomp2_assoc]
  congr 1
  rw [← K.vcomp2_assoc (K.inv2 (K.runit (α.app a))), ← K.vcomp2_assoc (mod a)]
  congr 1
  apply vcomp2_cancel_l (K.runit (α.app a))
  rw [← K.vcomp2_assoc, K.vcomp2_inv2, K.id2_vcomp2,
    ← K.vcomp2_assoc (K.runit (α.app a)), ← K.runit_nat (mod a),
    K.vcomp2_assoc, K.vcomp2_inv2, K.vcomp2_id2]

private noncomputable def castIdNat {I : Cat} {K : Cat21} {F G : PsFunctor I K}
    (app : ∀ a : I.Obj, K.Hom1 (F.obj a) (G.obj a))
    (natId : ∀ a : I.Obj, K.Hom2 (K.comp1 (F.map (I.id a)) (app a)) (K.comp1 (app a) (G.map (I.id a))))
    {a b : I.Obj} {u : I.Hom a b} (h : ∃ hab : a = b, u = hab ▸ I.id a) :
    K.Hom2 (K.comp1 (F.map u) (app b)) (K.comp1 (app a) (G.map u)) := by
  have hab : a = b := Classical.choose h
  have hu : u = hab ▸ I.id a := Classical.choose_spec h
  subst hab; subst hu
  exact natId a

private theorem castIdNat_id {I : Cat} {K : Cat21} {F G : PsFunctor I K}
    (app : ∀ a : I.Obj, K.Hom1 (F.obj a) (G.obj a))
    (natId : ∀ a : I.Obj, K.Hom2 (K.comp1 (F.map (I.id a)) (app a)) (K.comp1 (app a) (G.map (I.id a))))
    (a : I.Obj) (h : ∃ hab : a = a, I.id a = hab ▸ I.id a) :
    castIdNat app natId h = natId a := rfl

/-- General right-inverse construction for `PsNatTrans` over `I` when every composable pair
    has an identity factor. -/
private theorem hasRightInv_of_free_pair {I : Cat}
    (hpair : ∀ {a b c : I.Obj} (u : I.Hom a b) (v : I.Hom b c),
      (∃ h : a = b, u = h ▸ I.id a) ∨ (∃ h : b = c, v = h ▸ I.id b))
    (K : Cat21) {F G : PsFunctor I K} (α : PsNatTrans F G)
    (hiso : @IsIso (FunctorCat I (HoCat K)) _ _ (underlyingDiagMap α)) :
    ∃ β : PsNatTrans G F, Nonempty (Modification (PsNatTrans.vcompPs α β) (PsNatTrans.idPs F)) := by
  rcases hiso with ⟨η, hαη, hηα⟩
  let βapp : ∀ a : I.Obj, K.Hom1 (G.obj a) (F.obj a) := fun a => quotOut (η.app a)
  have hε_ex : ∀ a : I.Obj, Hom2Rel K (F.obj a) (F.obj a) (K.comp1 (α.app a) (βapp a)) (K.id1 (F.obj a)) := by
    intro a; apply hom2Rel_of_quot_eq
    have h1 := congrArg (fun t : NatTrans (underlyingDiagObj F) (underlyingDiagObj F) => t.app a) hαη
    change (HoCat K).comp (Quot.mk _ (α.app a)) (η.app a) = Quot.mk _ (K.id1 (F.obj a)) at h1
    rw [← quotOut_eq (η.app a)] at h1; exact h1
  have hη_ex : ∀ a : I.Obj, Hom2Rel K (G.obj a) (G.obj a) (K.comp1 (βapp a) (α.app a)) (K.id1 (G.obj a)) := by
    intro a; apply hom2Rel_of_quot_eq
    have h1 := congrArg (fun t : NatTrans (underlyingDiagObj G) (underlyingDiagObj G) => t.app a) hηα
    change (HoCat K).comp (η.app a) (Quot.mk _ (α.app a)) = Quot.mk _ (K.id1 (G.obj a)) at h1
    rw [← quotOut_eq (η.app a)] at h1; exact h1
  let ε : ∀ a : I.Obj, K.Hom2 (K.comp1 (α.app a) (βapp a)) (K.id1 (F.obj a)) :=
    fun a => Classical.choice (hε_ex a)
  let η2 : ∀ a : I.Obj, K.Hom2 (K.comp1 (βapp a) (α.app a)) (K.id1 (G.obj a)) :=
    fun a => Classical.choice (hη_ex a)
  -- For any `u : a → b`, solve `lwhisker (α.app a) ψ = target(u)` via `lwhisker_equiv_surj`
  -- where `target(u)` is the exact 2-cell making `ε` a modification on `u`!
  have hnat_ex : ∀ {a b : I.Obj} (u : I.Hom a b),
      ∃ ψ : K.Hom2 (K.comp1 (G.map u) (βapp b)) (K.comp1 (βapp a) (F.map u)),
        K.vcomp2
          (K.vcomp2 (K.inv2 (K.assoc (F.map u) (α.app b) (βapp b)))
            (K.vcomp2 (K.rwhisker (α.nat u) (βapp b))
              (K.vcomp2 (K.assoc (α.app a) (G.map u) (βapp b))
                (K.vcomp2 (K.lwhisker (α.app a) ψ)
                  (K.inv2 (K.assoc (α.app a) (βapp a) (F.map u)))))))
          (K.rwhisker (ε a) (F.map u)) =
        K.vcomp2 (K.lwhisker (F.map u) (ε b))
          (K.vcomp2 (K.runit (F.map u)) (K.inv2 (K.lunit (F.map u)))) := by
    intro a b u
    let θ : K.Hom2 (K.comp1 (α.app a) (K.comp1 (G.map u) (βapp b)))
        (K.comp1 (α.app a) (K.comp1 (βapp a) (F.map u))) :=
      K.vcomp2 (K.inv2 (K.assoc (α.app a) (G.map u) (βapp b)))
        (K.vcomp2 (K.rwhisker (K.inv2 (α.nat u)) (βapp b))
          (K.vcomp2 (K.assoc (F.map u) (α.app b) (βapp b))
            (K.vcomp2 (K.lwhisker (F.map u) (ε b))
              (K.vcomp2 (K.runit (F.map u))
                (K.vcomp2 (K.inv2 (K.lunit (F.map u)))
                  (K.vcomp2 (K.rwhisker (K.inv2 (ε a)) (F.map u))
                    (K.assoc (α.app a) (βapp a) (F.map u))))))))
    rcases lwhisker_equiv_surj (α.app a) (βapp a) (ε a) (η2 a) θ with ⟨ψ, hψ⟩
    refine ⟨ψ, ?_⟩
    rw [hψ]; dsimp only [θ]
    simp only [K.vcomp2_assoc]
    rw [← K.vcomp2_assoc (K.assoc (α.app a) (G.map u) (βapp b)) (K.inv2 (K.assoc _ _ _)),
      K.vcomp2_inv2, K.id2_vcomp2,
      ← K.vcomp2_assoc (K.rwhisker (α.nat u) (βapp b)) (K.rwhisker (K.inv2 (α.nat u)) (βapp b)),
      ← K.rwhisker_vcomp2, K.vcomp2_inv2, K.rwhisker_id2, K.id2_vcomp2,
      ← K.vcomp2_assoc (K.inv2 (K.assoc (F.map u) (α.app b) (βapp b))) (K.assoc _ _ _),
      K.inv2_vcomp2, K.id2_vcomp2,
      ← K.vcomp2_assoc (K.assoc (α.app a) (βapp a) (F.map u)) (K.inv2 (K.assoc _ _ _)),
      K.vcomp2_inv2, K.id2_vcomp2,
      ← K.rwhisker_vcomp2, K.inv2_vcomp2, K.rwhisker_id2, K.vcomp2_id2]
  -- Define `βnat u`: on `u = I.id a`, use the forced `nat_id` formula; otherwise use `hnat_ex`!
  let natIdFormula : ∀ a : I.Obj,
      K.Hom2 (K.comp1 (G.map (I.id a)) (βapp a)) (K.comp1 (βapp a) (F.map (I.id a))) := fun a =>
    K.vcomp2 (K.rwhisker (K.inv2 (G.unitIso a)) (βapp a))
      (K.vcomp2 (K.lunit (βapp a))
        (K.vcomp2 (K.inv2 (K.runit (βapp a))) (K.lwhisker (βapp a) (F.unitIso a))))
  have hnatId_eq : ∀ a, K.vcomp2 (K.rwhisker (G.unitIso a) (βapp a)) (natIdFormula a) =
      K.vcomp2 (K.lunit (βapp a))
        (K.vcomp2 (K.inv2 (K.runit (βapp a))) (K.lwhisker (βapp a) (F.unitIso a))) := fun a => by
    dsimp only [natIdFormula]
    rw [← K.vcomp2_assoc, ← K.rwhisker_vcomp2, K.vcomp2_inv2, K.rwhisker_id2, K.id2_vcomp2]
  let βnat : ∀ {a b : I.Obj} (u : I.Hom a b),
      K.Hom2 (K.comp1 (G.map u) (βapp b)) (K.comp1 (βapp a) (F.map u)) :=
    fun {a b} u =>
      @dite _ (∃ hab : a = b, u = hab ▸ I.id a) (Classical.propDecidable _)
        (fun h => castIdNat βapp natIdFormula h)
        (fun _ => Classical.choose (hnat_ex u))
  -- Check `βnat (I.id a) = natIdFormula a`
  have hβnat_id : ∀ a : I.Obj, βnat (I.id a) = natIdFormula a := fun a => by
    have hex : ∃ hab : a = a, I.id a = hab ▸ I.id a := ⟨rfl, rfl⟩
    dsimp only [βnat]
    rw [dif_pos hex]
    exact castIdNat_id βapp natIdFormula a hex
  let β : PsNatTrans G F :=
    { app := βapp
      nat := βnat
      nat_id := fun a => by rw [hβnat_id a]; exact hnatId_eq a
      nat_comp := fun {a b c} u v => by
        rcases hpair u v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact nat_comp_id_left βapp βnat (fun x => by rw [hβnat_id x]; exact hnatId_eq x) v (I.id_comp v)
        · exact nat_comp_id_right βapp βnat (fun x => by rw [hβnat_id x]; exact hnatId_eq x) u (I.comp_id u) }
  refine ⟨β, ⟨{ mod := ε, coherence := fun {a b} u => ?_ }⟩⟩
  by_cases h : ∃ hab : a = b, u = hab ▸ I.id a
  · rcases h with ⟨rfl, rfl⟩
    exact mod_coh_id (PsNatTrans.vcompPs α β) (PsNatTrans.idPs F) ε a
  · dsimp only [PsNatTrans.vcompPs, PsNatTrans.idPs, β, βnat]
    rw [dif_neg h]
    exact Classical.choose_spec (hnat_ex u)

/-- General smothering proof for `I ∈ {ParPair, Cat.op ParPair}`: fullness + conservativity. -/
private theorem full_and_cons_of_free_pair {I : Cat}
    (hpair : ∀ {a b c : I.Obj} (u : I.Hom a b) (v : I.Hom b c),
      (∃ h : a = b, u = h ▸ I.id a) ∨ (∃ h : b = c, v = h ▸ I.id b))
    (K : Cat21) :
    IsFull (diaFunctor K I) ∧ IsConservative (diaFunctor K I) := by
  refine ⟨?_, ?_⟩
  · -- Fullness
    intro F G η
    let αapp : ∀ a : I.Obj, K.Hom1 (F.obj a) (G.obj a) := fun a => quotOut (η.app a)
    have hnat_ex : ∀ {a b : I.Obj} (u : I.Hom a b),
        Hom2Rel K (F.obj a) (G.obj b) (K.comp1 (F.map u) (αapp b)) (K.comp1 (αapp a) (G.map u)) := by
      intro a b u; apply hom2Rel_of_quot_eq
      have h1 := η.naturality u
      change (HoCat K).comp (Quot.mk _ (F.map u)) (η.app b) =
        (HoCat K).comp (η.app a) (Quot.mk _ (G.map u)) at h1
      rw [← quotOut_eq (η.app a), ← quotOut_eq (η.app b)] at h1
      exact h1
    let natIdFormula : ∀ a : I.Obj,
        K.Hom2 (K.comp1 (F.map (I.id a)) (αapp a)) (K.comp1 (αapp a) (G.map (I.id a))) := fun a =>
      K.vcomp2 (K.rwhisker (K.inv2 (F.unitIso a)) (αapp a))
        (K.vcomp2 (K.lunit (αapp a))
          (K.vcomp2 (K.inv2 (K.runit (αapp a))) (K.lwhisker (αapp a) (G.unitIso a))))
    have hnatId_eq : ∀ a, K.vcomp2 (K.rwhisker (F.unitIso a) (αapp a)) (natIdFormula a) =
        K.vcomp2 (K.lunit (αapp a))
          (K.vcomp2 (K.inv2 (K.runit (αapp a))) (K.lwhisker (αapp a) (G.unitIso a))) := fun a => by
      dsimp only [natIdFormula]
      rw [← K.vcomp2_assoc, ← K.rwhisker_vcomp2, K.vcomp2_inv2, K.rwhisker_id2, K.id2_vcomp2]
    let αnat : ∀ {a b : I.Obj} (u : I.Hom a b),
        K.Hom2 (K.comp1 (F.map u) (αapp b)) (K.comp1 (αapp a) (G.map u)) :=
      fun {a b} u =>
        @dite _ (∃ hab : a = b, u = hab ▸ I.id a) (Classical.propDecidable _)
          (fun h => castIdNat αapp natIdFormula h)
          (fun _ => Classical.choice (hnat_ex u))
    have hαnat_id : ∀ a : I.Obj, αnat (I.id a) = natIdFormula a := fun a => by
      have hex : ∃ hab : a = a, I.id a = hab ▸ I.id a := ⟨rfl, rfl⟩
      dsimp only [αnat]; rw [dif_pos hex]; exact castIdNat_id αapp natIdFormula a hex
    let α : PsNatTrans F G :=
      { app := αapp
        nat := αnat
        nat_id := fun a => by rw [hαnat_id a]; exact hnatId_eq a
        nat_comp := fun {a b c} u v => by
          rcases hpair u v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact nat_comp_id_left αapp αnat (fun x => by rw [hαnat_id x]; exact hnatId_eq x) v (I.id_comp v)
          · exact nat_comp_id_right αapp αnat (fun x => by rw [hαnat_id x]; exact hnatId_eq x) u (I.comp_id u) }
    refine ⟨Quot.mk _ α, ?_⟩
    cases η with | mk ηapp ηnat =>
    show NatTrans.mk (fun a => Quot.mk _ (quotOut (ηapp a))) _ = NatTrans.mk ηapp ηnat
    congr 1; funext a; exact quotOut_eq (ηapp a)
  · -- Conservativity
    intro F G q hiso
    induction q using Quot.ind with
    | _ α =>
      rcases hasRightInv_of_free_pair hpair K α hiso with ⟨β, hαβ⟩
      have hαβ_eq : (CohDiag K I).comp (Quot.mk _ α) (Quot.mk _ β) = (CohDiag K I).id F :=
        Quot.sound hαβ
      -- Show `underlyingDiagMap β` is also an iso (it's the inverse of `underlyingDiagMap α`)
      have hβ_iso : @IsIso (FunctorCat I (HoCat K)) _ _ (underlyingDiagMap β) := by
        rcases hiso with ⟨η, h1, h2⟩
        have h1' : (FunctorCat I (HoCat K)).comp (underlyingDiagMap α) η =
            (FunctorCat I (HoCat K)).id (underlyingDiagObj F) := h1
        have h2' : (FunctorCat I (HoCat K)).comp η (underlyingDiagMap α) =
            (FunctorCat I (HoCat K)).id (underlyingDiagObj G) := h2
        have hcomp_d : (FunctorCat I (HoCat K)).comp (underlyingDiagMap α) (underlyingDiagMap β) =
            (FunctorCat I (HoCat K)).id (underlyingDiagObj F) :=
          congrArg (diaFunctor K I).map hαβ_eq
        have hβη : underlyingDiagMap β = η := by
          have s1 : underlyingDiagMap β = (FunctorCat I (HoCat K)).comp ((FunctorCat I (HoCat K)).id (underlyingDiagObj G)) (underlyingDiagMap β) :=
            ((FunctorCat I (HoCat K)).id_comp _).symm
          have s2 : (FunctorCat I (HoCat K)).comp ((FunctorCat I (HoCat K)).id (underlyingDiagObj G)) (underlyingDiagMap β) =
              (FunctorCat I (HoCat K)).comp ((FunctorCat I (HoCat K)).comp η (underlyingDiagMap α)) (underlyingDiagMap β) :=
            congrArg (fun k => (FunctorCat I (HoCat K)).comp k (underlyingDiagMap β)) h2'.symm
          have s3 : (FunctorCat I (HoCat K)).comp ((FunctorCat I (HoCat K)).comp η (underlyingDiagMap α)) (underlyingDiagMap β) =
              (FunctorCat I (HoCat K)).comp η ((FunctorCat I (HoCat K)).comp (underlyingDiagMap α) (underlyingDiagMap β)) :=
            (FunctorCat I (HoCat K)).comp_assoc _ _ _
          have s4 : (FunctorCat I (HoCat K)).comp η ((FunctorCat I (HoCat K)).comp (underlyingDiagMap α) (underlyingDiagMap β)) =
              (FunctorCat I (HoCat K)).comp η ((FunctorCat I (HoCat K)).id (underlyingDiagObj F)) :=
            congrArg ((FunctorCat I (HoCat K)).comp η) hcomp_d
          have s5 : (FunctorCat I (HoCat K)).comp η ((FunctorCat I (HoCat K)).id (underlyingDiagObj F)) = η :=
            (FunctorCat I (HoCat K)).comp_id _
          exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
        rw [hβη]
        exact ⟨underlyingDiagMap α, h2', h1'⟩
      rcases hasRightInv_of_free_pair hpair K β hβ_iso with ⟨γ, hβγ⟩
      have hβγ_eq : (CohDiag K I).comp (Quot.mk _ β) (Quot.mk _ γ) = (CohDiag K I).id G :=
        Quot.sound hβγ
      have hαγ : (Quot.mk (ModRel F G) α : (CohDiag K I).Hom F G) = Quot.mk (ModRel F G) γ := by
        have s1 : (Quot.mk (ModRel F G) α : (CohDiag K I).Hom F G) =
            (CohDiag K I).comp (Quot.mk _ α) ((CohDiag K I).id G) := ((CohDiag K I).comp_id _).symm
        have s2 : (CohDiag K I).comp (Quot.mk _ α) ((CohDiag K I).id G) =
            (CohDiag K I).comp (Quot.mk _ α) ((CohDiag K I).comp (Quot.mk _ β) (Quot.mk _ γ)) :=
          congrArg ((CohDiag K I).comp (Quot.mk _ α)) hβγ_eq.symm
        have s3 : (CohDiag K I).comp (Quot.mk _ α) ((CohDiag K I).comp (Quot.mk _ β) (Quot.mk _ γ)) =
            (CohDiag K I).comp ((CohDiag K I).comp (Quot.mk _ α) (Quot.mk _ β)) (Quot.mk _ γ) :=
          ((CohDiag K I).comp_assoc _ _ _).symm
        have s4 : (CohDiag K I).comp ((CohDiag K I).comp (Quot.mk _ α) (Quot.mk _ β)) (Quot.mk _ γ) =
            (CohDiag K I).comp ((CohDiag K I).id F) (Quot.mk _ γ) :=
          congrArg (fun k => (CohDiag K I).comp k (Quot.mk _ γ)) hαβ_eq
        have s5 : (CohDiag K I).comp ((CohDiag K I).id F) (Quot.mk _ γ) = Quot.mk _ γ :=
          (CohDiag K I).id_comp _
        exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
      refine ⟨Quot.mk _ β, hαβ_eq, ?_⟩
      rw [hαγ]; exact hβγ_eq

/-! ## Pillar 2A: `ParPair` and `Cat.op ParPair` are Strictly Smothering -/

private theorem parPair_free :
    ∀ {a b c : ParPair.Obj} (u : ParPair.Hom a b) (v : ParPair.Hom b c),
      (∃ h : a = b, u = h ▸ ParPair.id a) ∨ (∃ h : b = c, v = h ▸ ParPair.id b) := by
  intro a b c u v
  cases u with
  | id0 => exact Or.inl ⟨rfl, rfl⟩
  | id1 => exact Or.inl ⟨rfl, rfl⟩
  | d0 => cases v with | id1 => exact Or.inr ⟨rfl, rfl⟩
  | d1 => cases v with | id1 => exact Or.inr ⟨rfl, rfl⟩

private theorem parPairOp_free :
    ∀ {a b c : (Cat.op ParPair).Obj} (u : (Cat.op ParPair).Hom a b) (v : (Cat.op ParPair).Hom b c),
      (∃ h : a = b, u = h ▸ (Cat.op ParPair).id a) ∨ (∃ h : b = c, v = h ▸ (Cat.op ParPair).id b) := by
  intro a b c u v
  cases u with
  | id0 => exact Or.inl ⟨rfl, rfl⟩
  | id1 => exact Or.inl ⟨rfl, rfl⟩
  | d0 => cases v with | id0 => exact Or.inr ⟨rfl, rfl⟩
  | d1 => cases v with | id0 => exact Or.inr ⟨rfl, rfl⟩

private theorem bicat_assoc_id_id_f {K : Cat21} {X Y : K.Obj} (f : K.Hom1 X Y) :
    K.vcomp2 (K.rwhisker (K.lunit (K.id1 X)) f) (K.lunit f) =
      K.vcomp2 (K.assoc (K.id1 X) (K.id1 X) f) (K.vcomp2 (K.lwhisker (K.id1 X) (K.lunit f)) (K.lunit f)) := by
  rw [K.lunit_nat, ← K.vcomp2_assoc, K.lunit_comp]

private theorem bicat_assoc_id_f_id {K : Cat21} {X Y : K.Obj} (f : K.Hom1 X Y) :
    K.vcomp2 (K.rwhisker (K.lunit f) (K.id1 Y)) (K.runit f) =
      K.vcomp2 (K.assoc (K.id1 X) f (K.id1 Y)) (K.vcomp2 (K.lwhisker (K.id1 X) (K.runit f)) (K.lunit f)) := by
  rw [K.lunit_nat, ← K.vcomp2_assoc, K.lunit_comp, K.runit_nat]

private theorem bicat_assoc_f_id_id {K : Cat21} {X Y : K.Obj} (f : K.Hom1 X Y) :
    K.vcomp2 (K.rwhisker (K.runit f) (K.id1 Y)) (K.runit f) =
      K.vcomp2 (K.assoc f (K.id1 Y) (K.id1 Y)) (K.vcomp2 (K.lwhisker f (K.lunit (K.id1 Y))) (K.runit f)) := by
  rw [← K.vcomp2_assoc, K.triangle]

private theorem surjObj_parPair (K : Cat21) : IsStrictSurjObj (diaFunctor K ParPair) := by
  intro D
  let fd0 : K.Hom1 (D.obj false) (D.obj true) := quotOut (D.map ParHom.d0)
  let fd1 : K.Hom1 (D.obj false) (D.obj true) := quotOut (D.map ParHom.d1)
  let F : PsFunctor ParPair K :=
    { obj := D.obj
      map := fun {a b} u => match u with
        | ParHom.id0 => K.id1 (D.obj false)
        | ParHom.id1 => K.id1 (D.obj true)
        | ParHom.d0 => fd0
        | ParHom.d1 => fd1
      unitIso := fun a => match a with
        | false => K.id2 (K.id1 (D.obj false))
        | true => K.id2 (K.id1 (D.obj true))
      compIso := fun {a b c} u v => match u, v with
        | ParHom.id0, ParHom.id0 => K.lunit (K.id1 (D.obj false))
        | ParHom.id0, ParHom.d0 => K.lunit fd0
        | ParHom.id0, ParHom.d1 => K.lunit fd1
        | ParHom.id1, ParHom.id1 => K.lunit (K.id1 (D.obj true))
        | ParHom.d0, ParHom.id1 => K.runit fd0
        | ParHom.d1, ParHom.id1 => K.runit fd1
      left_unit := fun {a b} u => by
        cases u <;> exact (congrArg (fun k => K.vcomp2 k _) (K.rwhisker_id2 _ _)).trans (K.id2_vcomp2 _)
      right_unit := fun {a b} u => by
        cases u
        · exact (congrArg (fun k => K.vcomp2 k _) (K.lwhisker_id2 _ _)).trans ((K.id2_vcomp2 _).trans (K.lunit_id1 _))
        · exact (congrArg (fun k => K.vcomp2 k _) (K.lwhisker_id2 _ _)).trans ((K.id2_vcomp2 _).trans (K.lunit_id1 _))
        · exact (congrArg (fun k => K.vcomp2 k _) (K.lwhisker_id2 _ _)).trans (K.id2_vcomp2 _)
        · exact (congrArg (fun k => K.vcomp2 k _) (K.lwhisker_id2 _ _)).trans (K.id2_vcomp2 _)
      assoc := fun {a b c d} u v w => by
        cases u <;> cases v <;> cases w
        · exact bicat_assoc_id_id_f (K.id1 (D.obj false))
        · exact bicat_assoc_id_id_f fd0
        · exact bicat_assoc_id_id_f fd1
        · exact bicat_assoc_id_f_id fd0
        · exact bicat_assoc_id_f_id fd1
        · exact bicat_assoc_id_id_f (K.id1 (D.obj true))
        · exact bicat_assoc_f_id_id fd0
        · exact bicat_assoc_f_id_id fd1 }
  refine ⟨F, ?_⟩
  cases D with | mk Dobj Dmap Dmid Dmcomp =>
  show Functor.mk Dobj _ _ _ = Functor.mk Dobj Dmap Dmid Dmcomp
  congr 1; funext a b u
  cases u with
  | id0 => exact (Dmid false).symm
  | id1 => exact (Dmid true).symm
  | d0 => exact quotOut_eq (Dmap ParHom.d0)
  | d1 => exact quotOut_eq (Dmap ParHom.d1)

private theorem surjObj_parPairOp (K : Cat21) : IsStrictSurjObj (diaFunctor K (Cat.op ParPair)) := by
  intro D
  let fd0 : K.Hom1 (D.obj true) (D.obj false) := quotOut (D.map ParHom.d0)
  let fd1 : K.Hom1 (D.obj true) (D.obj false) := quotOut (D.map ParHom.d1)
  let F : PsFunctor (Cat.op ParPair) K :=
    { obj := D.obj
      map := fun {a b} u => match u with
        | ParHom.id0 => K.id1 (D.obj false)
        | ParHom.id1 => K.id1 (D.obj true)
        | ParHom.d0 => fd0
        | ParHom.d1 => fd1
      unitIso := fun a => match a with
        | false => K.id2 (K.id1 (D.obj false))
        | true => K.id2 (K.id1 (D.obj true))
      compIso := fun {a b c} u v => match u, v with
        | ParHom.id0, ParHom.id0 => K.lunit (K.id1 (D.obj false))
        | ParHom.id1, ParHom.id1 => K.lunit (K.id1 (D.obj true))
        | ParHom.id1, ParHom.d0 => K.lunit fd0
        | ParHom.id1, ParHom.d1 => K.lunit fd1
        | ParHom.d0, ParHom.id0 => K.runit fd0
        | ParHom.d1, ParHom.id0 => K.runit fd1
      left_unit := fun {a b} u => by
        cases u <;> exact (congrArg (fun k => K.vcomp2 k _) (K.rwhisker_id2 _ _)).trans (K.id2_vcomp2 _)
      right_unit := fun {a b} u => by
        cases u
        · exact (congrArg (fun k => K.vcomp2 k _) (K.lwhisker_id2 _ _)).trans ((K.id2_vcomp2 _).trans (K.lunit_id1 _))
        · exact (congrArg (fun k => K.vcomp2 k _) (K.lwhisker_id2 _ _)).trans ((K.id2_vcomp2 _).trans (K.lunit_id1 _))
        · exact (congrArg (fun k => K.vcomp2 k _) (K.lwhisker_id2 _ _)).trans (K.id2_vcomp2 _)
        · exact (congrArg (fun k => K.vcomp2 k _) (K.lwhisker_id2 _ _)).trans (K.id2_vcomp2 _)
      assoc := fun {a b c d} u v w => by
        cases u <;> cases v <;> cases w
        · exact bicat_assoc_id_id_f (K.id1 (D.obj false))
        · exact bicat_assoc_id_id_f (K.id1 (D.obj true))
        · exact bicat_assoc_id_id_f fd0
        · exact bicat_assoc_id_id_f fd1
        · exact bicat_assoc_id_f_id fd0
        · exact bicat_assoc_id_f_id fd1
        · exact bicat_assoc_f_id_id fd0
        · exact bicat_assoc_f_id_id fd1 }
  refine ⟨F, ?_⟩
  cases D with | mk Dobj Dmap Dmid Dmcomp =>
  show Functor.mk Dobj _ _ _ = Functor.mk Dobj Dmap Dmid Dmcomp
  congr 1; funext a b u
  cases u with
  | id0 => exact (Dmid false).symm
  | id1 => exact (Dmid true).symm
  | d0 => exact quotOut_eq (Dmap ParHom.d0)
  | d1 => exact quotOut_eq (Dmap ParHom.d1)

private theorem pillar2A :
    ∀ K : Cat21,
      IsSmothering (diaFunctor K ParPair) ∧ IsSmothering (diaFunctor K (Cat.op ParPair)) := fun K =>
  ⟨⟨(full_and_cons_of_free_pair parPair_free K).2,
    (full_and_cons_of_free_pair parPair_free K).1,
    surjObj_parPair K⟩,
   ⟨(full_and_cons_of_free_pair parPairOp_free K).2,
    (full_and_cons_of_free_pair parPairOp_free K).1,
    surjObj_parPairOp K⟩⟩

/-! ## Pillar 2B: `B²(ℤ/2)` Witness for Non-Faithfulness of `dia_⇉` -/

private def B2Z2 : Cat21 where
  Obj := PUnit
  Hom1 := fun _ _ => PUnit
  id1 := fun _ => PUnit.unit
  comp1 := fun _ _ => PUnit.unit
  Hom2 := fun _ _ => Bool
  id2 := fun _ => false
  vcomp2 := fun a b => xor a b
  inv2 := fun a => a
  id2_vcomp2 := fun α => by cases α <;> rfl
  vcomp2_id2 := fun α => by cases α <;> rfl
  vcomp2_assoc := fun α β γ => by cases α <;> cases β <;> cases γ <;> rfl
  vcomp2_inv2 := fun α => by cases α <;> rfl
  inv2_vcomp2 := fun α => by cases α <;> rfl
  lwhisker := fun {_ _ _} _ {_ _} a => a
  rwhisker := fun {_ _ _} {_ _} a _ => a
  lwhisker_id2 := fun _ _ => rfl
  rwhisker_id2 := fun _ _ => rfl
  lwhisker_vcomp2 := fun {_ _ _} _ {_ _ _} _ _ => rfl
  rwhisker_vcomp2 := fun {_ _ _} {_ _ _} _ _ _ => rfl
  interchange := fun α β => by cases α <;> cases β <;> rfl
  lunit := fun _ => false
  runit := fun _ => false
  assoc := fun _ _ _ => false
  lunit_nat := fun α => by cases α <;> rfl
  runit_nat := fun α => by cases α <;> rfl
  assoc_nat_l := fun α _ _ => by cases α <;> rfl
  assoc_nat_m := fun {_ _ _ _} _ {_ _} α _ => by cases α <;> rfl
  assoc_nat_r := fun {_ _ _ _} _ _ {_ _} α => by cases α <;> rfl
  triangle := fun _ _ => rfl
  lunit_id1 := fun _ => rfl
  lunit_comp := fun _ _ => rfl
  runit_comp := fun _ _ => rfl
  pentagon := fun _ _ _ _ => rfl

private theorem pillar2B :
    ∃ K : Cat21,
      IsSmothering (diaFunctor K ParPair) ∧ ¬ IsFaithful (diaFunctor K ParPair) := by
  refine ⟨B2Z2, (pillar2A B2Z2).1, ?_⟩
  intro hfaith
  let F : PsFunctor ParPair B2Z2 :=
    { obj := fun _ => PUnit.unit
      map := fun _ => PUnit.unit
      unitIso := fun _ => false
      compIso := fun _ _ => false
      left_unit := fun _ => rfl
      right_unit := fun _ => rfl
      assoc := fun _ _ _ => rfl }
  let α1 : PsNatTrans F F :=
    { app := fun _ => PUnit.unit
      nat := fun _ => false
      nat_id := fun _ => rfl
      nat_comp := fun _ _ => rfl }
  let α2 : PsNatTrans F F :=
    { app := fun _ => PUnit.unit
      nat := fun u => match u with | ParHom.d0 => true | _ => false
      nat_id := fun a => by cases a <;> rfl
      nat_comp := fun u v => by cases u <;> cases v <;> rfl }
  have hmap : (diaFunctor B2Z2 ParPair).map (Quot.mk _ α1) =
      (diaFunctor B2Z2 ParPair).map (Quot.mk _ α2) := rfl
  have heq : (Quot.mk (ModRel F F) α1 : (CohDiag B2Z2 ParPair).Hom F F) =
      Quot.mk (ModRel F F) α2 := hfaith _ _ hmap
  let inv : (CohDiag B2Z2 ParPair).Hom F F → Bool :=
    Quot.lift (fun β => xor (β.nat ParHom.d0) (β.nat ParHom.d1))
      (fun x y ⟨m⟩ => by
        have h0 := m.coherence ParHom.d0
        have h1 := m.coherence ParHom.d1
        let x0 : Bool := x.nat ParHom.d0
        let x1 : Bool := x.nat ParHom.d1
        let y0 : Bool := y.nat ParHom.d0
        let y1 : Bool := y.nat ParHom.d1
        let m0 : Bool := m.mod false
        let m1 : Bool := m.mod true
        change xor x0 m0 = xor m1 y0 at h0
        change xor x1 m0 = xor m1 y1 at h1
        change xor x0 x1 = xor y0 y1
        have hbool : ∀ x0 x1 y0 y1 m0 m1 : Bool,
            (x0 ^^ m0) = (m1 ^^ y0) → (x1 ^^ m0) = (m1 ^^ y1) → (x0 ^^ x1) = (y0 ^^ y1) := by decide
        exact hbool x0 x1 y0 y1 m0 m1 h0 h1)
  have hcontra := congrArg inv heq
  exact Bool.false_ne_true hcontra

/-! ## Pillar 2C: Twisted `B(ℤ/2, ℤ/2, ω)` Witness for Non-Essential-Surjectivity of `dia_{BZ2}` -/

private def twistedZ2 : Cat21 where
  Obj := PUnit
  Hom1 := fun _ _ => Bool
  id1 := fun _ => false
  comp1 := fun a b => xor a b
  Hom2 := fun a b => PLift (a = b) × Bool
  id2 := fun _ => (⟨rfl⟩, false)
  vcomp2 := fun x y => (⟨x.1.down.trans y.1.down⟩, xor x.2 y.2)
  inv2 := fun x => (⟨x.1.down.symm⟩, x.2)
  id2_vcomp2 := fun ⟨⟨h⟩, b⟩ => by subst h; cases b <;> rfl
  vcomp2_id2 := fun ⟨⟨h⟩, b⟩ => by subst h; cases b <;> rfl
  vcomp2_assoc := fun ⟨⟨h1⟩, b1⟩ ⟨⟨h2⟩, b2⟩ ⟨⟨h3⟩, b3⟩ => by
    subst h1; subst h2; subst h3; cases b1 <;> cases b2 <;> cases b3 <;> rfl
  vcomp2_inv2 := fun ⟨⟨h⟩, b⟩ => by subst h; cases b <;> rfl
  inv2_vcomp2 := fun ⟨⟨h⟩, b⟩ => by subst h; cases b <;> rfl
  lwhisker := fun {_ _ _} f {_ _} ⟨⟨h⟩, b⟩ => (⟨congrArg (xor f) h⟩, b)
  rwhisker := fun {_ _ _} {_ _} ⟨⟨h⟩, b⟩ g => (⟨congrArg (fun x => xor x g) h⟩, b)
  lwhisker_id2 := fun _ _ => rfl
  rwhisker_id2 := fun _ _ => rfl
  lwhisker_vcomp2 := fun {X Y Z} _ {g₁ g₂ g₃} ⟨⟨h1⟩, _⟩ ⟨⟨h2⟩, _⟩ => by subst h1; subst h2; rfl
  rwhisker_vcomp2 := fun {X Y Z f₁ f₂ f₃} ⟨⟨h1⟩, _⟩ ⟨⟨h2⟩, _⟩ _ => by subst h1; subst h2; rfl
  interchange := fun ⟨⟨h1⟩, b1⟩ ⟨⟨h2⟩, b2⟩ => by
    subst h1; subst h2; cases b1 <;> cases b2 <;> rfl
  lunit := fun f => (⟨by cases f <;> rfl⟩, false)
  runit := fun f => (⟨by cases f <;> rfl⟩, false)
  assoc := fun f g h => (⟨by cases f <;> cases g <;> cases h <;> rfl⟩, f && g && h)
  lunit_nat := fun ⟨⟨h⟩, b⟩ => by subst h; cases b <;> rfl
  runit_nat := fun ⟨⟨h⟩, b⟩ => by subst h; cases b <;> rfl
  assoc_nat_l := fun {W X Y Z f₁ f₂} ⟨⟨h⟩, b⟩ g k => by
    subst h; cases f₁ <;> cases g <;> cases k <;> cases b <;> rfl
  assoc_nat_m := fun {W X Y Z} f {g₁ g₂} ⟨⟨h⟩, b⟩ k => by
    subst h; cases f <;> cases g₁ <;> cases k <;> cases b <;> rfl
  assoc_nat_r := fun {W X Y Z} f g {k₁ k₂} ⟨⟨h⟩, b⟩ => by
    subst h; cases f <;> cases g <;> cases k₁ <;> cases b <;> rfl
  triangle := fun f g => by cases f <;> cases g <;> rfl
  lunit_id1 := fun _ => rfl
  lunit_comp := fun f g => by cases f <;> cases g <;> rfl
  runit_comp := fun f g => by cases f <;> cases g <;> rfl
  pentagon := fun f g h k => by cases f <;> cases g <;> cases h <;> cases k <;> rfl

private theorem pillar2C :
    ∃ K : Cat21, ¬ IsEssSurj (diaFunctor K BZ2) := by
  refine ⟨twistedZ2, ?_⟩
  intro hess
  let target : Functor BZ2 (HoCat twistedZ2) :=
    { obj := fun _ => PUnit.unit
      map := fun b => Quot.mk _ b
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  rcases hess target with ⟨F, ⟨iso⟩⟩
  -- Extract `F.map true = true` from `iso.hom.naturality true`
  have hFtrue : F.map (a := PUnit.unit) (b := PUnit.unit) true = true := by
    have hnat := iso.hom.naturality (X := PUnit.unit) (Y := PUnit.unit) true
    let a : Bool := quotOut (iso.hom.app PUnit.unit)
    have h1 : (Quot.mk (Hom2Rel twistedZ2 PUnit.unit PUnit.unit)
        (xor (F.map (a := PUnit.unit) (b := PUnit.unit) true) a) : (HoCat twistedZ2).Hom PUnit.unit PUnit.unit) =
        Quot.mk (Hom2Rel twistedZ2 PUnit.unit PUnit.unit) (xor a true) := by
      have hq := quotOut_eq (iso.hom.app PUnit.unit)
      change (HoCat twistedZ2).comp (Quot.mk (Hom2Rel twistedZ2 PUnit.unit PUnit.unit) (F.map (a := PUnit.unit) (b := PUnit.unit) true))
        (iso.hom.app PUnit.unit) = (HoCat twistedZ2).comp (iso.hom.app PUnit.unit) (Quot.mk (Hom2Rel twistedZ2 PUnit.unit PUnit.unit) true) at hnat
      rw [← hq] at hnat
      exact hnat
    rcases hom2Rel_of_quot_eq h1 with ⟨⟨heq⟩, _⟩
    cases hm : F.map (a := PUnit.unit) (b := PUnit.unit) true with
    | true => rfl
    | false =>
      rw [hm] at heq
      have hbool : ∀ b : Bool, xor false b = xor b true → False := by decide
      exact False.elim (hbool a heq)
  -- Now use `F.left_unit`, `F.right_unit`, and `F.assoc` on `(true, true, true)`!
  have hL := congrArg Prod.snd (F.left_unit (a := PUnit.unit) (b := PUnit.unit) true)
  have hR := congrArg Prod.snd (F.right_unit (a := PUnit.unit) (b := PUnit.unit) true)
  have hA := congrArg Prod.snd (F.assoc (a := PUnit.unit) (b := PUnit.unit) (c := PUnit.unit) (d := PUnit.unit) true true true)
  let u : Bool := (F.unitIso PUnit.unit).2
  let c01 : Bool := (F.compIso (a := PUnit.unit) (b := PUnit.unit) (c := PUnit.unit) false true).2
  let c10 : Bool := (F.compIso (a := PUnit.unit) (b := PUnit.unit) (c := PUnit.unit) true false).2
  let c11 : Bool := (F.compIso (a := PUnit.unit) (b := PUnit.unit) (c := PUnit.unit) true true).2
  have hL' : xor u c01 = false := hL
  have hR' : xor u c10 = false := hR
  have hA' : xor c11 c01 = xor (F.map (a := PUnit.unit) (b := PUnit.unit) true &&
      F.map (a := PUnit.unit) (b := PUnit.unit) true &&
      F.map (a := PUnit.unit) (b := PUnit.unit) true) (xor c11 c10) := hA
  rw [hFtrue] at hA'
  simp only [Bool.true_and, Bool.true_xor] at hA'
  have hbool : ∀ a b c d : Bool, (a ^^ b) = false → (a ^^ c) = false → (d ^^ b) = !(d ^^ c) → False := by decide
  exact hbool u c01 c10 c11 hL' hR' hA'

/-! ## Pillar 3A: Gluing Coherent Diagrams + Pointwise Homotopy Limits -/

private def natIsoWhiskerR {A B C : Cat} {F G : Functor A B} (α : NatIso F G) (H : Functor B C) :
    NatIso (Functor.compCat F H) (Functor.compCat G H) where
  hom :=
    { app := fun X => H.map (α.hom.app X)
      naturality := fun f => by
        change C.comp (H.map (F.map f)) (H.map (α.hom.app _)) =
          C.comp (H.map (α.hom.app _)) (H.map (G.map f))
        rw [← H.map_comp, ← H.map_comp, α.hom.naturality f] }
  inv :=
    { app := fun X => H.map (α.inv.app X)
      naturality := fun f => by
        change C.comp (H.map (G.map f)) (H.map (α.inv.app _)) =
          C.comp (H.map (α.inv.app _)) (H.map (F.map f))
        rw [← H.map_comp, ← H.map_comp, α.inv.naturality f] }
  hom_inv := fun X => by
    change C.comp (H.map (α.hom.app X)) (H.map (α.inv.app X)) = C.id (H.obj (F.obj X))
    rw [← H.map_comp, α.hom_inv X, H.map_id]
  inv_hom := fun X => by
    change C.comp (H.map (α.inv.app X)) (H.map (α.hom.app X)) = C.id (H.obj (G.obj X))
    rw [← H.map_comp, α.inv_hom X, H.map_id]

private def natIsoWhiskerL {A B C : Cat} (H : Functor A B) {F G : Functor B C} (α : NatIso F G) :
    NatIso (Functor.compCat H F) (Functor.compCat H G) where
  hom :=
    { app := fun X => α.hom.app (H.obj X)
      naturality := fun f => α.hom.naturality (H.map f) }
  inv :=
    { app := fun X => α.inv.app (H.obj X)
      naturality := fun f => α.inv.naturality (H.map f) }
  hom_inv := fun X => α.hom_inv (H.obj X)
  inv_hom := fun X => α.inv_hom (H.obj X)

private def natIsoVcomp {A B : Cat} {F G H : Functor A B} (α : NatIso F G) (β : NatIso G H) :
    NatIso F H where
  hom := NatTrans.vcomp α.hom β.hom
  inv := NatTrans.vcomp β.inv α.inv
  hom_inv := fun X => by
    change B.comp (B.comp (α.hom.app X) (β.hom.app X)) (B.comp (β.inv.app X) (α.inv.app X)) = B.id _
    rw [B.comp_assoc, ← B.comp_assoc (β.hom.app X), β.hom_inv X, B.id_comp, α.hom_inv X]
  inv_hom := fun X => by
    change B.comp (B.comp (β.inv.app X) (α.inv.app X)) (B.comp (α.hom.app X) (β.hom.app X)) = B.id _
    rw [B.comp_assoc, ← B.comp_assoc (α.inv.app X), α.inv_hom X, B.id_comp, β.inv_hom X]

private def homIdCast {C : Cat} {X Y Z : C.Obj} (h1 : X = Z) (h2 : Y = Z) : C.Hom X Y :=
  h1 ▸ h2 ▸ C.id Z

private theorem map_homIdCast {C D : Cat} (F : Functor C D) {X Y Z : C.Obj} (h1 : X = Z) (h2 : Y = Z) :
    F.map (homIdCast h1 h2) = homIdCast (congrArg F.obj h1) (congrArg F.obj h2) := by
  subst h1; subst h2; exact F.map_id _

private theorem homIdCast_comp {C : Cat} {X Y Z W : C.Obj} (h1 : X = W) (h2 : Y = W) (h3 : Z = W) :
    C.comp (homIdCast h1 h2) (homIdCast h2 h3) = homIdCast h1 h3 := by
  subst h1; subst h2; subst h3; exact C.id_comp _

private theorem pillar3A :
    ∀ (D E : Prederivator) (I : Cat)
      (Φ : PrederivatorMor D (shiftPrederivator E I))
      (L : PointwiseHolim E I),
      ∃ G : PrederivatorMor D E,
        ∀ J : Cat, G.comp J = Functor.compCat (Φ.comp J) (L.holim J) := by
  intro D E I Φ L
  refine ⟨{
    comp := fun J => Functor.compCat (Φ.comp J) (L.holim J)
    comm := fun {A B} u =>
      natIsoVcomp
        (natIsoWhiskerR (Φ.comm u) (L.holim A))
        (natIsoWhiskerL (Φ.comp B) (L.bcIso u))
    comm_id := fun A X => by
      change (E.cat A).comp
          ((L.holim A).map ((Φ.comm (Functor.idCat A)).hom.app X))
          ((L.bcIso (Functor.idCat A)).hom.app ((Φ.comp A).obj X)) = _
      rw [Φ.comm_id A X, L.bc_id A ((Φ.comp A).obj X)]
      change (E.cat A).comp
          ((L.holim A).map (homIdCast (congrArg (fun F => (Φ.comp A).obj (F.obj X)) (D.pull_id A))
            (congrArg (fun F => F.obj ((Φ.comp A).obj X)) ((shiftPrederivator E I).pull_id A))))
          (homIdCast (congrArg (fun F => (L.holim A).obj (F.obj ((Φ.comp A).obj X))) ((shiftPrederivator E I).pull_id A))
            (congrArg (fun F => F.obj ((L.holim A).obj ((Φ.comp A).obj X))) (E.pull_id A))) =
        homIdCast (congrArg (fun F => (L.holim A).obj ((Φ.comp A).obj (F.obj X))) (D.pull_id A))
          (congrArg (fun F => F.obj ((L.holim A).obj ((Φ.comp A).obj X))) (E.pull_id A))
      exact (congrArg (fun k => (E.cat A).comp k _) (map_homIdCast (L.holim A) _ _)).trans (homIdCast_comp _ _ _)
    comm_comp := fun {A B C} u v X => by
      change (E.cat A).comp
          ((L.holim A).map ((Φ.comm (Functor.compCat u v)).hom.app X))
          ((L.bcIso (Functor.compCat u v)).hom.app ((Φ.comp C).obj X)) = _
      rw [Φ.comm_comp u v X, L.bc_comp u v ((Φ.comp C).obj X)]
      have hgen : ∀ (p1 : Functor (D.cat C) (D.cat A)) (hp1 : p1 = Functor.compCat (D.pull v) (D.pull u))
          (p2 : Functor (E.cat (Cat.prod C I)) (E.cat (Cat.prod A I)))
          (hp2 : p2 = Functor.compCat ((shiftPrederivator E I).pull v) ((shiftPrederivator E I).pull u))
          (p3 : Functor (E.cat C) (E.cat A)) (hp3 : p3 = Functor.compCat (E.pull v) (E.pull u)),
          (E.cat A).comp
            ((L.holim A).map
              (show (E.cat (Cat.prod A I)).Hom ((Φ.comp A).obj (p1.obj X)) (p2.obj ((Φ.comp C).obj X)) from
                congrArg (fun (F : Functor (D.cat C) (D.cat A)) => (Φ.comp A).obj (F.obj X)) hp1 ▸
                  congrArg (fun (F : Functor (E.cat (Cat.prod C I)) (E.cat (Cat.prod A I))) => F.obj ((Φ.comp C).obj X)) hp2 ▸
                    (E.cat (Cat.prod A I)).comp
                      ((Φ.comm u).hom.app ((D.pull v).obj X))
                      (((shiftPrederivator E I).pull u).map ((Φ.comm v).hom.app X))))
            (show (E.cat A).Hom ((L.holim A).obj (p2.obj ((Φ.comp C).obj X))) (p3.obj ((L.holim C).obj ((Φ.comp C).obj X))) from
              congrArg (fun (F : Functor (E.cat (Cat.prod C I)) (E.cat (Cat.prod A I))) => (L.holim A).obj (F.obj ((Φ.comp C).obj X))) hp2 ▸
                congrArg (fun (F : Functor (E.cat C) (E.cat A)) => F.obj ((L.holim C).obj ((Φ.comp C).obj X))) hp3 ▸
                  (E.cat A).comp
                    ((L.bcIso u).hom.app (((shiftPrederivator E I).pull v).obj ((Φ.comp C).obj X)))
                    ((E.pull u).map ((L.bcIso v).hom.app ((Φ.comp C).obj X)))) =
          (show (E.cat A).Hom ((L.holim A).obj ((Φ.comp A).obj (p1.obj X))) (p3.obj ((L.holim C).obj ((Φ.comp C).obj X))) from
            congrArg (fun (F : Functor (D.cat C) (D.cat A)) => (L.holim A).obj ((Φ.comp A).obj (F.obj X))) hp1 ▸
              congrArg (fun (F : Functor (E.cat C) (E.cat A)) => F.obj ((L.holim C).obj ((Φ.comp C).obj X))) hp3 ▸
                (E.cat A).comp
                  ((E.cat A).comp
                    ((L.holim A).map ((Φ.comm u).hom.app ((D.pull v).obj X)))
                    ((L.bcIso u).hom.app ((Φ.comp B).obj ((D.pull v).obj X))))
                  ((E.pull u).map
                    ((E.cat B).comp
                      ((L.holim B).map ((Φ.comm v).hom.app X))
                      ((L.bcIso v).hom.app ((Φ.comp C).obj X))))) := by
        intro p1 hp1 p2 hp2 p3 hp3
        subst hp1; subst hp2; subst hp3
        let f1 : (E.cat (Cat.prod A I)).Hom _ _ := (Φ.comm u).hom.app ((D.pull v).obj X)
        let f2 : (E.cat (Cat.prod A I)).Hom _ _ := ((shiftPrederivator E I).pull u).map ((Φ.comm v).hom.app X)
        let g1 : (E.cat B).Hom _ _ := (L.holim B).map ((Φ.comm v).hom.app X)
        let g2 : (E.cat B).Hom _ _ := (L.bcIso v).hom.app ((Φ.comp C).obj X)
        let b1 : (E.cat A).Hom _ _ := (L.bcIso u).hom.app ((Φ.comp B).obj ((D.pull v).obj X))
        let b2 : (E.cat A).Hom _ _ := (L.bcIso u).hom.app (((shiftPrederivator E I).pull v).obj ((Φ.comp C).obj X))
        have hnat : (E.cat A).comp ((L.holim A).map f2) b2 = (E.cat A).comp b1 ((E.pull u).map g1) :=
          (L.bcIso u).hom.naturality ((Φ.comm v).hom.app X)
        calc (E.cat A).comp ((L.holim A).map ((E.cat (Cat.prod A I)).comp f1 f2))
                ((E.cat A).comp b2 ((E.pull u).map g2))
            = (E.cat A).comp ((E.cat A).comp ((L.holim A).map f1) ((L.holim A).map f2))
                ((E.cat A).comp b2 ((E.pull u).map g2)) :=
                  congrArg (fun k => (E.cat A).comp k _) ((L.holim A).map_comp f1 f2)
          _ = (E.cat A).comp ((L.holim A).map f1)
                ((E.cat A).comp ((L.holim A).map f2) ((E.cat A).comp b2 ((E.pull u).map g2))) :=
                  (E.cat A).comp_assoc ((L.holim A).map f1) ((L.holim A).map f2) _
          _ = (E.cat A).comp ((L.holim A).map f1)
                ((E.cat A).comp ((E.cat A).comp ((L.holim A).map f2) b2) ((E.pull u).map g2)) :=
                  congrArg ((E.cat A).comp _) ((E.cat A).comp_assoc ((L.holim A).map f2) b2 _).symm
          _ = (E.cat A).comp ((L.holim A).map f1)
                ((E.cat A).comp ((E.cat A).comp b1 ((E.pull u).map g1)) ((E.pull u).map g2)) :=
                  congrArg ((E.cat A).comp _) (congrArg (fun k => (E.cat A).comp k _) hnat)
          _ = (E.cat A).comp ((L.holim A).map f1)
                ((E.cat A).comp b1 ((E.cat A).comp ((E.pull u).map g1) ((E.pull u).map g2))) :=
                  congrArg ((E.cat A).comp _) ((E.cat A).comp_assoc b1 ((E.pull u).map g1) ((E.pull u).map g2))
          _ = (E.cat A).comp ((E.cat A).comp ((L.holim A).map f1) b1)
                ((E.cat A).comp ((E.pull u).map g1) ((E.pull u).map g2)) :=
                  ((E.cat A).comp_assoc ((L.holim A).map f1) b1 _).symm
          _ = (E.cat A).comp ((E.cat A).comp ((L.holim A).map f1) b1)
                ((E.pull u).map ((E.cat B).comp g1 g2)) :=
                  congrArg ((E.cat A).comp _) ((E.pull u).map_comp g1 g2).symm
      exact hgen _ (D.pull_comp u v) _ ((shiftPrederivator E I).pull_comp u v) _ (E.pull_comp u v)
  }, fun _ => rfl⟩

/-! ## Pillar 3B: Obstruction to Gluing Incompatible Component Functors -/

private def emptyCat : Cat where
  Obj := Empty
  Hom := fun e _ => Empty.elim e
  id := fun e => Empty.elim e
  comp := fun {e} => Empty.elim e
  id_comp := fun {e} => Empty.elim e
  comp_id := fun {e} => Empty.elim e
  comp_assoc := fun {e} => Empty.elim e

private def discBoolCat : Cat where
  Obj := Bool
  Hom := fun a b => PLift (a = b)
  id := fun _ => ⟨rfl⟩
  comp := fun h1 h2 => ⟨h1.down.trans h2.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

private def constPrederivator (C : Cat) : Prederivator where
  cat := fun _ => C
  pull := fun _ => Functor.idCat C
  pull_id := fun _ => rfl
  pull_comp := fun _ _ => rfl

private theorem pillar3B :
    ∃ (D E : Prederivator) (Gcomp : ∀ J : Cat, Functor (D.cat J) (E.cat J)),
      ¬ ∃ G : PrederivatorMor D E, ∀ J : Cat, G.comp J = Gcomp J := by
  let D := constPrederivator unitCat
  let E := constPrederivator discBoolCat
  let constBool : Bool → Functor unitCat discBoolCat := fun b =>
    { obj := fun _ => b
      map := fun _ => ⟨rfl⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let Gcomp : ∀ J : Cat, Functor (D.cat J) (E.cat J) := fun J =>
    @ite _ (Nonempty J.Obj) (Classical.propDecidable _) (constBool true) (constBool false)
  refine ⟨D, E, Gcomp, ?_⟩
  rintro ⟨G, hG⟩
  let u : Functor emptyCat unitCat :=
    { obj := fun e => Empty.elim e
      map := fun {e} => Empty.elim e
      map_id := fun e => Empty.elim e
      map_comp := fun {e} => Empty.elim e }
  have hcomm := (G.comm u).hom.app PUnit.unit
  have h1 : (G.comp emptyCat).obj PUnit.unit = false := by
    rw [hG emptyCat]
    have hnot : ¬ Nonempty emptyCat.Obj := fun ⟨e⟩ => Empty.elim e
    dsimp only [Gcomp, D, E, constPrederivator]; rw [if_neg hnot]
  have h2 : (G.comp unitCat).obj PUnit.unit = true := by
    rw [hG unitCat]
    have hne : Nonempty unitCat.Obj := ⟨PUnit.unit⟩
    dsimp only [Gcomp, D, E, constPrederivator]; rw [if_pos hne]
  have heq : (G.comp emptyCat).obj PUnit.unit = (G.comp unitCat).obj PUnit.unit := hcomm.down
  rw [h1, h2] at heq
  exact Bool.false_ne_true heq

end OMA.S_mo_293519

theorem OMA.solution : type_of% @OMA.S_mo_293519.main :=
  ⟨OMA.S_mo_293519.pillar1A,
   OMA.S_mo_293519.pillar1B,
   OMA.S_mo_293519.pillar2A,
   OMA.S_mo_293519.pillar2B,
   OMA.S_mo_293519.pillar2C,
   OMA.S_mo_293519.pillar3A,
   OMA.S_mo_293519.pillar3B⟩
