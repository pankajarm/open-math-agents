import OMAStatements.S_mo_441868

namespace OMA.S_mo_441868

universe u v w

-- ============================================================================
-- Helper utilities for Iso, NatTrans, NatIso, Adjunction
-- ============================================================================

private def Iso.refl (C : Cat.{u}) (x : C.Obj) : Iso C x x where
  hom := C.id x
  inv := C.id x
  hom_inv := C.id_comp _
  inv_hom := C.id_comp _

private def Iso.symm {C : Cat.{u}} {x y : C.Obj} (e : Iso C x y) : Iso C y x where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private def Iso.trans {C : Cat.{u}} {x y z : C.Obj} (e₁ : Iso C x y) (e₂ : Iso C y z) :
    Iso C x z where
  hom := C.comp e₂.hom e₁.hom
  inv := C.comp e₁.inv e₂.inv
  hom_inv := by
    rw [C.assoc, ← C.assoc e₁.hom, e₁.hom_inv, C.id_comp, e₂.hom_inv]
  inv_hom := by
    rw [C.assoc, ← C.assoc e₂.inv, e₂.inv_hom, C.id_comp, e₁.inv_hom]

private def Functor.mapIso {C : Cat.{u}} {D : Cat.{v}} (F : Functor C D)
    {x y : C.Obj} (e : Iso C x y) : Iso D (F.obj x) (F.obj y) where
  hom := F.map e.hom
  inv := F.map e.inv
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]

private lemma NatTrans.ext {C : Cat.{u}} {D : Cat.{v}} {F G : Functor C D}
    {α β : NatTrans F G} (h : ∀ x, α.app x = β.app x) : α = β := by
  cases α with
  | mk app₁ nat₁ =>
    cases β with
    | mk app₂ nat₂ =>
      have : app₁ = app₂ := funext h
      subst this
      rfl

private def adjUnit {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) (x : C.Obj) : C.Hom x (R.obj (L.obj x)) := adj.unit.app x

private def adjCounit {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) (y : D.Obj) : D.Hom (L.obj (R.obj y)) y := adj.counit.app y

private lemma adjUnit_nat {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {x y : C.Obj} (f : C.Hom x y) :
    C.comp (R.map (L.map f)) (adjUnit adj x) = C.comp (adjUnit adj y) f :=
  adj.unit.naturality f

private lemma adjCounit_nat {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {x y : D.Obj} (f : D.Hom x y) :
    D.comp f (adjCounit adj x) = D.comp (adjCounit adj y) (L.map (R.map f)) :=
  adj.counit.naturality f

private lemma adjLeft {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) (x : C.Obj) :
    D.comp (adjCounit adj (L.obj x)) (L.map (adjUnit adj x)) = D.id (L.obj x) :=
  adj.left_triangle x

private lemma adjRight {C : Cat.{u}} {D : Cat.{v}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) (y : D.Obj) :
    C.comp (R.map (adjCounit adj y)) (adjUnit adj (R.obj y)) = C.id (R.obj y) :=
  adj.right_triangle y

private def isoHom {C : Cat.{u}} {D : Cat.{v}} {F : Functor C D} {G : Functor D C}
    (e : NatIso (Functor.comp F G) (Functor.id D)) (d : D.Obj) : D.Hom (F.obj (G.obj d)) d :=
  e.hom.app d

private def isoInv {C : Cat.{u}} {D : Cat.{v}} {F : Functor C D} {G : Functor D C}
    (e : NatIso (Functor.comp F G) (Functor.id D)) (d : D.Obj) : D.Hom d (F.obj (G.obj d)) :=
  e.inv.app d

private lemma isoHom_inv {C : Cat.{u}} {D : Cat.{v}} {F : Functor C D} {G : Functor D C}
    (e : NatIso (Functor.comp F G) (Functor.id D)) (d : D.Obj) :
    D.comp (isoHom e d) (isoInv e d) = D.id d := e.hom_inv d

private lemma isoInv_hom {C : Cat.{u}} {D : Cat.{v}} {F : Functor C D} {G : Functor D C}
    (e : NatIso (Functor.comp F G) (Functor.id D)) (d : D.Obj) :
    D.comp (isoInv e d) (isoHom e d) = D.id (F.obj (G.obj d)) := e.inv_hom d

private lemma isoInv_nat {C : Cat.{u}} {D : Cat.{v}} {F : Functor C D} {G : Functor D C}
    (e : NatIso (Functor.comp F G) (Functor.id D)) {x y : D.Obj} (f : D.Hom x y) :
    D.comp (F.map (G.map f)) (isoInv e x) = D.comp (isoInv e y) f := e.inv.naturality f

-- ============================================================================
-- Part 1: Right-adjoint fully faithful section preserving finite products
-- ============================================================================

private lemma right_adjoint_preserves_finite_products {C : Cat.{u}} {D : Cat.{v}}
    {L : Functor C D} {R : Functor D C} (adj : Adjunction L R) :
    PreservesFiniteProducts R := by
  constructor
  · intro t ht x
    obtain ⟨f, hf⟩ := ht (L.obj x)
    refine ⟨C.comp (R.map f) (adjUnit adj x), ?_⟩
    intro g
    have h1 : D.comp (adjCounit adj t) (L.map g) = f := hf _
    calc g = C.comp (C.id (R.obj t)) g := (C.id_comp g).symm
      _ = C.comp (C.comp (R.map (adjCounit adj t)) (adjUnit adj (R.obj t))) g := by
          rw [adjRight adj t]
      _ = C.comp (R.map (adjCounit adj t)) (C.comp (adjUnit adj (R.obj t)) g) := C.assoc _ _ _
      _ = C.comp (R.map (adjCounit adj t)) (C.comp (R.map (L.map g)) (adjUnit adj x)) := by
          rw [← adjUnit_nat adj g]
      _ = C.comp (C.comp (R.map (adjCounit adj t)) (R.map (L.map g))) (adjUnit adj x) :=
          (C.assoc _ _ _).symm
      _ = C.comp (R.map (D.comp (adjCounit adj t) (L.map g))) (adjUnit adj x) := by
          rw [← R.map_comp]
      _ = C.comp (R.map f) (adjUnit adj x) := by rw [h1]
  · intro x y q π₁ π₂ hq w f g
    let f' : D.Hom (L.obj w) x := D.comp (adjCounit adj x) (L.map f)
    let g' : D.Hom (L.obj w) y := D.comp (adjCounit adj y) (L.map g)
    obtain ⟨u', hu1, hu2, hu_uniq⟩ := hq (L.obj w) f' g'
    let u : C.Hom w (R.obj q) := C.comp (R.map u') (adjUnit adj w)
    have hcomp_R : ∀ (z : D.Obj) (k : C.Hom w (R.obj z)),
        C.comp (R.map (D.comp (adjCounit adj z) (L.map k))) (adjUnit adj w) = k := by
      intro z k
      calc C.comp (R.map (D.comp (adjCounit adj z) (L.map k))) (adjUnit adj w)
          = C.comp (C.comp (R.map (adjCounit adj z)) (R.map (L.map k))) (adjUnit adj w) := by
              rw [R.map_comp]
        _ = C.comp (R.map (adjCounit adj z)) (C.comp (R.map (L.map k)) (adjUnit adj w)) :=
              C.assoc _ _ _
        _ = C.comp (R.map (adjCounit adj z)) (C.comp (adjUnit adj (R.obj z)) k) := by
              rw [adjUnit_nat adj k]
        _ = C.comp (C.comp (R.map (adjCounit adj z)) (adjUnit adj (R.obj z))) k :=
              (C.assoc _ _ _).symm
        _ = C.comp (C.id (R.obj z)) k := by rw [adjRight adj z]
        _ = k := C.id_comp k
    refine ⟨u, ?_, ?_, ?_⟩
    · calc C.comp (R.map π₁) u
          = C.comp (C.comp (R.map π₁) (R.map u')) (adjUnit adj w) := (C.assoc _ _ _).symm
        _ = C.comp (R.map (D.comp π₁ u')) (adjUnit adj w) := by rw [← R.map_comp]
        _ = C.comp (R.map f') (adjUnit adj w) := by rw [hu1]
        _ = f := hcomp_R x f
    · calc C.comp (R.map π₂) u
          = C.comp (C.comp (R.map π₂) (R.map u')) (adjUnit adj w) := (C.assoc _ _ _).symm
        _ = C.comp (R.map (D.comp π₂ u')) (adjUnit adj w) := by rw [← R.map_comp]
        _ = C.comp (R.map g') (adjUnit adj w) := by rw [hu2]
        _ = g := hcomp_R y g
    · intro v hv1 hv2
      let v' : D.Hom (L.obj w) q := D.comp (adjCounit adj q) (L.map v)
      have hv1' : D.comp π₁ v' = f' := by
        calc D.comp π₁ (D.comp (adjCounit adj q) (L.map v))
            = D.comp (D.comp π₁ (adjCounit adj q)) (L.map v) := (D.assoc _ _ _).symm
          _ = D.comp (D.comp (adjCounit adj x) (L.map (R.map π₁))) (L.map v) := by
              rw [adjCounit_nat adj π₁]
          _ = D.comp (adjCounit adj x) (D.comp (L.map (R.map π₁)) (L.map v)) := D.assoc _ _ _
          _ = D.comp (adjCounit adj x) (L.map (C.comp (R.map π₁) v)) := by rw [← L.map_comp]
          _ = f' := by rw [hv1]
      have hv2' : D.comp π₂ v' = g' := by
        calc D.comp π₂ (D.comp (adjCounit adj q) (L.map v))
            = D.comp (D.comp π₂ (adjCounit adj q)) (L.map v) := (D.assoc _ _ _).symm
          _ = D.comp (D.comp (adjCounit adj y) (L.map (R.map π₂))) (L.map v) := by
              rw [adjCounit_nat adj π₂]
          _ = D.comp (adjCounit adj y) (D.comp (L.map (R.map π₂)) (L.map v)) := D.assoc _ _ _
          _ = D.comp (adjCounit adj y) (L.map (C.comp (R.map π₂) v)) := by rw [← L.map_comp]
          _ = g' := by rw [hv2]
      have hveq : v' = u' := hu_uniq v' hv1' hv2'
      rw [← hcomp_R q v]
      exact congrArg (fun x => C.comp (R.map x) (adjUnit adj w)) hveq

private lemma part1_proof (C D : Cat.{0}) (hC : HasFiniteProducts C) (_hD : HasFiniteProducts D)
    (p : Functor C D) (hp : PreservesFiniteProducts p) (cf : CartesianFibration p) :
    ∃ (t : Functor D C),
      Nonempty (Adjunction p t) ∧
      Nonempty (NatIso (Functor.comp p t) (Functor.id D)) ∧
      IsFullyFaithful t ∧
      PreservesFiniteProducts t := by
  have htermC : IsTerminal C hC.term := fun x => ⟨hC.termHom x, hC.term_uniq x⟩
  have htermD : IsTerminal D (p.obj hC.term) := hp.1 hC.term htermC
  let termD : ∀ d : D.Obj, D.Hom d (p.obj hC.term) := fun d => (htermD d).choose
  have termD_uniq : ∀ (d : D.Obj) (f g : D.Hom d (p.obj hC.term)), f = g := by
    intro d f g
    have hf := (htermD d).choose_spec f
    have hg := (htermD d).choose_spec g
    rw [hf, hg]
  let tObj : D.Obj → C.Obj := fun d => cf.liftObj d hC.term (termD d)
  let tIso : ∀ d : D.Obj, Iso D (p.obj (tObj d)) d := fun d => cf.liftIso d hC.term (termD d)
  let tLift : ∀ d : D.Obj, C.Hom (tObj d) hC.term := fun d => cf.liftHom d hC.term (termD d)
  let tMap : ∀ {d₁ d₂ : D.Obj}, D.Hom d₁ d₂ → C.Hom (tObj d₁) (tObj d₂) := fun {d₁ d₂} f =>
    (cf.lift_cartesian d₂ hC.term (termD d₂) (tObj d₁) (tLift d₁)
      (D.comp (tIso d₂).inv (D.comp f (tIso d₁).hom))
      (termD_uniq _ _ _)).choose
  have tMap_spec : ∀ {d₁ d₂ : D.Obj} (f : D.Hom d₁ d₂),
      C.comp (tLift d₂) (tMap f) = tLift d₁ ∧
      p.map (tMap f) = D.comp (tIso d₂).inv (D.comp f (tIso d₁).hom) := fun f =>
    let h := (cf.lift_cartesian _ hC.term (termD _) (tObj _) (tLift _)
      (D.comp (tIso _).inv (D.comp f (tIso _).hom)) (termD_uniq _ _ _)).choose_spec
    ⟨h.1, h.2.1⟩
  have tMap_uniq : ∀ {d₁ d₂ : D.Obj} (f : D.Hom d₁ d₂) (w : C.Hom (tObj d₁) (tObj d₂)),
      C.comp (tLift d₂) w = tLift d₁ →
      p.map w = D.comp (tIso d₂).inv (D.comp f (tIso d₁).hom) →
      w = tMap f := fun f w hw1 hw2 =>
    let h := (cf.lift_cartesian _ hC.term (termD _) (tObj _) (tLift _)
      (D.comp (tIso _).inv (D.comp f (tIso _).hom)) (termD_uniq _ _ _)).choose_spec
    h.2.2 w hw1 hw2
  let t : Functor D C :=
    { obj := tObj
      map := tMap
      map_id := fun d => by
        symm
        apply tMap_uniq (D.id d) (C.id (tObj d))
        · exact C.comp_id _
        · rw [p.map_id, D.id_comp, (tIso d).inv_hom]
      map_comp := fun g f => by
        symm
        apply tMap_uniq (D.comp g f) (C.comp (tMap g) (tMap f))
        · rw [← C.assoc, (tMap_spec g).1, (tMap_spec f).1]
        · rw [p.map_comp, (tMap_spec g).2, (tMap_spec f).2]
          rw [D.assoc, D.assoc g, ← D.assoc (tIso _).hom, (tIso _).hom_inv, D.id_comp, D.assoc] }
  let e : NatIso (Functor.comp p t) (Functor.id D) :=
    { hom :=
        { app := fun d => (tIso d).hom
          naturality := fun f => by
            dsimp [Functor.comp, Functor.id, t]
            rw [(tMap_spec f).2, ← D.assoc, (tIso _).hom_inv, D.id_comp] }
      inv :=
        { app := fun d => (tIso d).inv
          naturality := fun f => by
            dsimp [Functor.comp, Functor.id, t]
            rw [(tMap_spec f).2, D.assoc, D.assoc, (tIso _).hom_inv, D.comp_id] }
      hom_inv := fun d => (tIso d).hom_inv
      inv_hom := fun d => (tIso d).inv_hom }
  let unitApp : ∀ c : C.Obj, C.Hom c (tObj (p.obj c)) := fun c =>
    (cf.lift_cartesian (p.obj c) hC.term (termD (p.obj c)) c (hC.termHom c)
      (tIso (p.obj c)).inv (termD_uniq _ _ _)).choose
  have unitApp_spec : ∀ c : C.Obj,
      C.comp (tLift (p.obj c)) (unitApp c) = hC.termHom c ∧
      p.map (unitApp c) = (tIso (p.obj c)).inv := fun c =>
    let h := (cf.lift_cartesian (p.obj c) hC.term (termD (p.obj c)) c (hC.termHom c)
      (tIso (p.obj c)).inv (termD_uniq _ _ _)).choose_spec
    ⟨h.1, h.2.1⟩
  have unitApp_uniq : ∀ (c : C.Obj) (w : C.Hom c (tObj (p.obj c))),
      C.comp (tLift (p.obj c)) w = hC.termHom c →
      p.map w = (tIso (p.obj c)).inv →
      w = unitApp c := fun c w hw1 hw2 =>
    let h := (cf.lift_cartesian (p.obj c) hC.term (termD (p.obj c)) c (hC.termHom c)
      (tIso (p.obj c)).inv (termD_uniq _ _ _)).choose_spec
    h.2.2 w hw1 hw2
  let adj : Adjunction p t :=
    { unit :=
        { app := unitApp
          naturality := fun {c₁ c₂} f => by
            dsimp [Functor.comp, Functor.id, t]
            have hcart := cf.lift_cartesian (p.obj c₂) hC.term (termD (p.obj c₂)) c₁
              (hC.termHom c₁)
              (D.comp (tIso (p.obj c₂)).inv (p.map f))
              (termD_uniq _ _ _)
            have h1 : C.comp (tMap (p.map f)) (unitApp c₁) = hcart.choose := by
              apply hcart.choose_spec.2.2
              · exact hC.term_uniq c₁ _
              · rw [p.map_comp, (tMap_spec (p.map f)).2, (unitApp_spec c₁).2,
                  D.assoc, D.assoc, (tIso (p.obj c₁)).hom_inv, D.comp_id]
            have h2 : C.comp (unitApp c₂) f = hcart.choose := by
              apply hcart.choose_spec.2.2
              · exact hC.term_uniq c₁ _
              · rw [p.map_comp, (unitApp_spec c₂).2]
            rw [h1, h2] }
      counit := e.hom
      left_triangle := fun c => by
        dsimp [e]
        erw [(unitApp_spec c).2, (tIso (p.obj c)).hom_inv]
      right_triangle := fun d => by
        dsimp [e, t]
        have hcart := cf.lift_cartesian d hC.term (termD d) (tObj d) (tLift d)
          (D.id (p.obj (tObj d))) (by rw [D.comp_id])
        have h1 : C.comp (tMap (tIso d).hom) (unitApp (tObj d)) = hcart.choose := by
          apply hcart.choose_spec.2.2
          · rw [← C.assoc, (tMap_spec _).1, (unitApp_spec _).1]
            exact hC.term_uniq (tObj d) _ |>.trans (hC.term_uniq (tObj d) (tLift d)).symm
          · rw [p.map_comp, (tMap_spec _).2, (unitApp_spec _).2,
              D.assoc, D.assoc, (tIso (p.obj (tObj d))).hom_inv, D.comp_id, (tIso d).inv_hom]
        have h2 : C.id (tObj d) = hcart.choose := by
          apply hcart.choose_spec.2.2
          · exact C.comp_id _
          · exact p.map_id _
        exact h1.trans h2.symm }
  have hff : IsFullyFaithful t := by
    intro d₁ d₂
    constructor
    · intro f g hfg
      have h1 := congrArg p.map hfg
      dsimp [t] at h1
      rw [(tMap_spec f).2, (tMap_spec g).2] at h1
      have h2 := congrArg (fun k => D.comp (tIso d₂).hom (D.comp k (tIso d₁).inv)) h1
      rw [← D.assoc, ← D.assoc, (tIso d₂).hom_inv, D.id_comp, D.assoc, (tIso d₁).hom_inv,
        D.comp_id, ← D.assoc, ← D.assoc, (tIso d₂).hom_inv, D.id_comp, D.assoc, (tIso d₁).hom_inv,
        D.comp_id] at h2
      exact h2
    · intro h
      refine ⟨D.comp (tIso d₂).hom (D.comp (p.map h) (tIso d₁).inv), ?_⟩
      symm
      apply tMap_uniq _ h
      · exact (hC.term_uniq (tObj d₁) _).trans (hC.term_uniq (tObj d₁) (tLift d₁)).symm
      · rw [← D.assoc, ← D.assoc, (tIso d₂).inv_hom, D.id_comp, D.assoc, (tIso d₁).inv_hom, D.comp_id]
  exact ⟨t, ⟨adj⟩, ⟨e⟩, hff, right_adjoint_preserves_finite_products adj⟩

-- ============================================================================
-- Part 2: Left Kan extension on Fun^×
-- ============================================================================

private lemma part2_proof (C D : Cat.{0}) (E : Cat.{u})
    (hC : HasFiniteProducts C) (hD : HasFiniteProducts D)
    (p : Functor C D) (hp : PreservesFiniteProducts p) (cf : CartesianFibration p) :
    ∃ (Lan : Functor (FunTimes C E) (FunTimes D E)),
      Nonempty (Adjunction Lan (precompTimes p hp E)) ∧
      Nonempty (NatIso (Functor.comp Lan (precompTimes p hp E)) (Functor.id (FunTimes D E))) := by
  obtain ⟨t, ⟨adj⟩, ⟨e⟩, _, ht⟩ := part1_proof C D hC hD p hp cf
  let Lan : Functor (FunTimes C E) (FunTimes D E) := precompTimes t ht E
  let adjLan : Adjunction Lan (precompTimes p hp E) :=
    { unit :=
        { app := fun F =>
            { app := fun c => F.toFunctor.map (adjUnit adj c)
              naturality := fun f => by
                dsimp [Functor.comp, Functor.id, Lan, precompTimes]
                rw [← F.toFunctor.map_comp, ← F.toFunctor.map_comp]
                exact congrArg F.toFunctor.map (adjUnit_nat adj f) }
          naturality := fun α => by
            apply NatTrans.ext
            intro c
            exact (α.naturality (adjUnit adj c)).symm }
      counit :=
        { app := fun G =>
            { app := fun d => G.toFunctor.map (adjCounit adj d)
              naturality := fun f => by
                dsimp [Functor.comp, Functor.id, Lan, precompTimes]
                rw [← G.toFunctor.map_comp, ← G.toFunctor.map_comp]
                exact congrArg G.toFunctor.map (adjCounit_nat adj f) }
          naturality := fun β => by
            apply NatTrans.ext
            intro d
            exact (β.naturality (adjCounit adj d)).symm }
      left_triangle := fun F => by
        apply NatTrans.ext
        intro d
        exact (F.toFunctor.map_comp (t.map (adjCounit adj d)) (adjUnit adj (t.obj d))).symm.trans
          (by rw [adjRight adj d, F.toFunctor.map_id]; rfl)
      right_triangle := fun G => by
        apply NatTrans.ext
        intro c
        exact (G.toFunctor.map_comp (adjCounit adj (p.obj c)) (p.map (adjUnit adj c))).symm.trans
          (by rw [adjLeft adj c, G.toFunctor.map_id]; rfl) }
  let eLan : NatIso (Functor.comp Lan (precompTimes p hp E)) (Functor.id (FunTimes D E)) :=
    { hom :=
        { app := fun G =>
            { app := fun d => G.toFunctor.map (isoHom e d)
              naturality := fun f => by
                dsimp [Functor.comp, Functor.id, Lan, precompTimes]
                rw [← G.toFunctor.map_comp, ← G.toFunctor.map_comp]
                exact congrArg G.toFunctor.map (e.hom.naturality f) }
          naturality := fun β => by
            apply NatTrans.ext
            intro d
            exact (β.naturality (isoHom e d)).symm }
      inv :=
        { app := fun G =>
            { app := fun d => G.toFunctor.map (isoInv e d)
              naturality := fun f => by
                dsimp [Functor.comp, Functor.id, Lan, precompTimes]
                rw [← G.toFunctor.map_comp, ← G.toFunctor.map_comp]
                exact congrArg G.toFunctor.map (isoInv_nat e f) }
          naturality := fun β => by
            apply NatTrans.ext
            intro d
            exact (β.naturality (isoInv e d)).symm }
      hom_inv := fun G => by
        apply NatTrans.ext
        intro d
        exact (G.toFunctor.map_comp (isoHom e d) (isoInv e d)).symm.trans
          (by rw [isoHom_inv e d, G.toFunctor.map_id]; rfl)
      inv_hom := fun G => by
        apply NatTrans.ext
        intro d
        exact (G.toFunctor.map_comp (isoInv e d) (isoHom e d)).symm.trans
          (by rw [isoInv_hom e d, G.toFunctor.map_id]; rfl) }
  exact ⟨Lan, ⟨adjLan⟩, ⟨eLan⟩⟩

-- ============================================================================
-- Part 3: Adjoint-triple cocartesian fibration theorem
-- ============================================================================

private lemma left_adjoint_preserves_pushouts {A : Cat.{u}} {B : Cat.{v}}
    {U : Functor A B} {R : Functor B A} (adj : Adjunction U R) :
    PreservesPushouts U := by
  intro a b c q f g inl inr hpo
  constructor
  · rw [← U.map_comp, ← U.map_comp, hpo.1]
  · intro w u v huv
    let u' : A.Hom b (R.obj w) := A.comp (R.map u) (adjUnit adj b)
    let v' : A.Hom c (R.obj w) := A.comp (R.map v) (adjUnit adj c)
    have huv' : A.comp u' f = A.comp v' g := by
      calc A.comp (A.comp (R.map u) (adjUnit adj b)) f
          = A.comp (R.map u) (A.comp (adjUnit adj b) f) := A.assoc _ _ _
        _ = A.comp (R.map u) (A.comp (R.map (U.map f)) (adjUnit adj a)) := by
            rw [← adjUnit_nat adj f]
        _ = A.comp (R.map (B.comp u (U.map f))) (adjUnit adj a) := by
            rw [← A.assoc, ← R.map_comp]
        _ = A.comp (R.map (B.comp v (U.map g))) (adjUnit adj a) := by rw [huv]
        _ = A.comp (R.map v) (A.comp (R.map (U.map g)) (adjUnit adj a)) := by
            rw [R.map_comp, A.assoc]
        _ = A.comp (R.map v) (A.comp (adjUnit adj c) g) := by
            rw [adjUnit_nat adj g]
        _ = A.comp (A.comp (R.map v) (adjUnit adj c)) g := (A.assoc _ _ _).symm
    obtain ⟨h', hh1', hh2', huniq'⟩ := hpo.2 (R.obj w) u' v' huv'
    let h : B.Hom (U.obj q) w := B.comp (adjCounit adj w) (U.map h')
    have hcomp_U : ∀ (x : A.Obj) (k : B.Hom (U.obj x) w),
        B.comp (adjCounit adj w) (U.map (A.comp (R.map k) (adjUnit adj x))) = k := by
      intro x k
      calc B.comp (adjCounit adj w) (U.map (A.comp (R.map k) (adjUnit adj x)))
          = B.comp (B.comp (adjCounit adj w) (U.map (R.map k))) (U.map (adjUnit adj x)) := by
              rw [U.map_comp, ← B.assoc]
        _ = B.comp (B.comp k (adjCounit adj (U.obj x))) (U.map (adjUnit adj x)) := by
              rw [adjCounit_nat adj k]
        _ = B.comp k (B.comp (adjCounit adj (U.obj x)) (U.map (adjUnit adj x))) :=
              B.assoc _ _ _
        _ = B.comp k (B.id (U.obj x)) := by rw [adjLeft adj x]
        _ = k := B.comp_id k
    refine ⟨h, ?_, ?_, ?_⟩
    · calc B.comp h (U.map inl)
          = B.comp (adjCounit adj w) (U.map (A.comp h' inl)) := by rw [B.assoc, ← U.map_comp]
        _ = B.comp (adjCounit adj w) (U.map u') := by rw [hh1']
        _ = u := hcomp_U b u
    · calc B.comp h (U.map inr)
          = B.comp (adjCounit adj w) (U.map (A.comp h' inr)) := by rw [B.assoc, ← U.map_comp]
        _ = B.comp (adjCounit adj w) (U.map v') := by rw [hh2']
        _ = v := hcomp_U c v
    · intro k hk1 hk2
      let k' : A.Hom q (R.obj w) := A.comp (R.map k) (adjUnit adj q)
      have hk1' : A.comp k' inl = u' := by
        calc A.comp (A.comp (R.map k) (adjUnit adj q)) inl
            = A.comp (R.map k) (A.comp (R.map (U.map inl)) (adjUnit adj b)) := by
                rw [A.assoc, ← adjUnit_nat adj inl]
          _ = A.comp (R.map (B.comp k (U.map inl))) (adjUnit adj b) := by
                rw [← A.assoc, ← R.map_comp]
          _ = u' := by rw [hk1]
      have hk2' : A.comp k' inr = v' := by
        calc A.comp (A.comp (R.map k) (adjUnit adj q)) inr
            = A.comp (R.map k) (A.comp (R.map (U.map inr)) (adjUnit adj c)) := by
                rw [A.assoc, ← adjUnit_nat adj inr]
          _ = A.comp (R.map (B.comp k (U.map inr))) (adjUnit adj c) := by
                rw [← A.assoc, ← R.map_comp]
          _ = v' := by rw [hk2]
      have hkeq : k' = h' := huniq' k' hk1' hk2'
      rw [← hcomp_U q k]
      exact congrArg (fun x => B.comp (adjCounit adj w) (U.map x)) hkeq

private def counit_iso_of_natIso {A : Cat.{u}} {B : Cat.{v}}
    {U : Functor A B} {R : Functor B A} (adjUR : Adjunction U R)
    (eUR : NatIso (Functor.comp U R) (Functor.id B)) :
    NatIso (Functor.comp U R) (Functor.id B) := by
  -- Use Eckmann-Hilton on f = adjUR.counit ∘ eUR.inv : id_B → id_B
  let sApp : ∀ b : B.Obj, B.Hom b (U.obj (R.obj b)) := fun b =>
    B.comp (U.map (R.map (isoHom eUR b))) (B.comp (U.map (adjUnit adjUR (R.obj b))) (isoInv eUR b))
  have hcs : ∀ b : B.Obj, B.comp (adjCounit adjUR b) (sApp b) = B.id b := by
    intro b
    dsimp [sApp]
    calc B.comp (adjCounit adjUR b)
            (B.comp (U.map (R.map (isoHom eUR b)))
              (B.comp (U.map (adjUnit adjUR (R.obj b))) (isoInv eUR b)))
        = B.comp (B.comp (adjCounit adjUR b) (U.map (R.map (isoHom eUR b))))
            (B.comp (U.map (adjUnit adjUR (R.obj b))) (isoInv eUR b)) := (B.assoc _ _ _).symm
      _ = B.comp (B.comp (isoHom eUR b) (adjCounit adjUR (U.obj (R.obj b))))
            (B.comp (U.map (adjUnit adjUR (R.obj b))) (isoInv eUR b)) := by
            rw [adjCounit_nat adjUR (isoHom eUR b)]
      _ = B.comp (isoHom eUR b)
            (B.comp (B.comp (adjCounit adjUR (U.obj (R.obj b))) (U.map (adjUnit adjUR (R.obj b))))
              (isoInv eUR b)) := by
            rw [B.assoc, B.assoc]
      _ = B.comp (isoHom eUR b) (B.comp (B.id (U.obj (R.obj b))) (isoInv eUR b)) := by
            rw [adjLeft adjUR (R.obj b)]
      _ = B.comp (isoHom eUR b) (isoInv eUR b) := by rw [B.id_comp]
      _ = B.id b := isoHom_inv eUR b
  let f : NatTrans (Functor.id B) (Functor.id B) :=
    { app := fun b => B.comp (adjCounit adjUR b) (isoInv eUR b)
      naturality := fun {b₁ b₂} h => by
        dsimp [Functor.id]
        rw [← B.assoc, adjCounit_nat adjUR h, B.assoc, isoInv_nat eUR h, ← B.assoc] }
  let gApp : ∀ b : B.Obj, B.Hom b b := fun b => B.comp (isoHom eUR b) (sApp b)
  have hfg : ∀ b : B.Obj, B.comp (f.app b) (gApp b) = B.id b := by
    intro b
    dsimp [f, gApp]
    erw [B.assoc, ← B.assoc (isoInv eUR b), isoInv_hom eUR b, B.id_comp, hcs b]
  have hgf : ∀ b : B.Obj, B.comp (gApp b) (f.app b) = B.id b := by
    intro b
    have hnat := f.naturality (gApp b)
    dsimp [Functor.id] at hnat
    exact hnat.trans (hfg b)
  exact
    { hom := adjUR.counit
      inv :=
        { app := fun b => B.comp (isoInv eUR b) (gApp b)
          naturality := fun {b₁ b₂} h => by
            -- Since adjUR.counit is natural and pointwise iso, its inverse is natural
            have hinv_hom : ∀ b, B.comp (B.comp (isoInv eUR b) (gApp b)) (adjCounit adjUR b) =
                B.id (U.obj (R.obj b)) := by
              intro b
              calc B.comp (B.comp (isoInv eUR b) (gApp b)) (adjCounit adjUR b)
                  = B.comp (isoInv eUR b)
                      (B.comp (gApp b) (B.comp (B.comp (adjCounit adjUR b) (isoInv eUR b)) (isoHom eUR b))) := by
                      rw [B.assoc (adjCounit adjUR b), isoInv_hom eUR b, B.comp_id, B.assoc]
                _ = B.comp (isoInv eUR b)
                      (B.comp (B.comp (gApp b) (f.app b)) (isoHom eUR b)) := by
                      rw [← B.assoc (gApp b)]; rfl
                _ = B.comp (isoInv eUR b) (isoHom eUR b) := by erw [hgf b, B.id_comp]
                _ = B.id (U.obj (R.obj b)) := isoInv_hom eUR b
            have hhom_inv : ∀ b, B.comp (adjCounit adjUR b) (B.comp (isoInv eUR b) (gApp b)) =
                B.id b := by
              intro b
              rw [← B.assoc]; exact hfg b
            calc B.comp (U.map (R.map h)) (B.comp (isoInv eUR b₁) (gApp b₁))
                = B.comp (B.id (U.obj (R.obj b₂)))
                    (B.comp (U.map (R.map h)) (B.comp (isoInv eUR b₁) (gApp b₁))) := (B.id_comp _).symm
              _ = B.comp (B.comp (B.comp (isoInv eUR b₂) (gApp b₂)) (adjCounit adjUR b₂))
                    (B.comp (U.map (R.map h)) (B.comp (isoInv eUR b₁) (gApp b₁))) := by
                    rw [hinv_hom b₂]
              _ = B.comp (B.comp (isoInv eUR b₂) (gApp b₂))
                    (B.comp (B.comp (adjCounit adjUR b₂) (U.map (R.map h)))
                      (B.comp (isoInv eUR b₁) (gApp b₁))) := by
                    rw [B.assoc (B.comp (isoInv eUR b₂) (gApp b₂)), ← B.assoc (adjCounit adjUR b₂)]
              _ = B.comp (B.comp (isoInv eUR b₂) (gApp b₂))
                    (B.comp (B.comp h (adjCounit adjUR b₁))
                      (B.comp (isoInv eUR b₁) (gApp b₁))) := by
                    rw [adjCounit_nat adjUR h]
              _ = B.comp (B.comp (isoInv eUR b₂) (gApp b₂))
                    (B.comp h (B.comp (adjCounit adjUR b₁) (B.comp (isoInv eUR b₁) (gApp b₁)))) := by
                    rw [B.assoc h]
              _ = B.comp (B.comp (isoInv eUR b₂) (gApp b₂)) h := by
                    rw [hhom_inv b₁, B.comp_id] }
      hom_inv := fun b => by erw [← B.assoc]; exact hfg b
      inv_hom := fun b => by
        calc B.comp (B.comp (isoInv eUR b) (gApp b)) (adjCounit adjUR b)
            = B.comp (isoInv eUR b)
                (B.comp (gApp b) (B.comp (B.comp (adjCounit adjUR b) (isoInv eUR b)) (isoHom eUR b))) := by
                rw [B.assoc (adjCounit adjUR b), isoInv_hom eUR b, B.comp_id, B.assoc]
          _ = B.comp (isoInv eUR b)
                (B.comp (B.comp (gApp b) (f.app b)) (isoHom eUR b)) := by
                rw [← B.assoc (gApp b)]; rfl
          _ = B.comp (isoInv eUR b) (isoHom eUR b) := by erw [hgf b, B.id_comp]
          _ = B.id (U.obj (R.obj b)) := isoInv_hom eUR b }

private lemma part3_proof (A B : Cat.{u}) (hA : HasPushouts A)
    (U : Functor A B) (L R : Functor B A)
    (adjLU : Adjunction L U) (adjUR : Adjunction U R)
    (eUR : NatIso (Functor.comp U R) (Functor.id B)) :
    Nonempty (NatIso (Functor.id B) (Functor.comp U L)) ∧
    PreservesPushouts U ∧
    IsCocartesianFibration U := by
  let epsIso := counit_iso_of_natIso adjUR eUR
  have hU_po : PreservesPushouts U := left_adjoint_preserves_pushouts adjUR
  -- Construct inverse of adjLU.unit : id_B → U ∘ L
  let invApp : ∀ b : B.Obj, B.Hom (U.obj (L.obj b)) b := fun b =>
    B.comp (adjCounit adjUR b)
      (U.map (A.comp (adjCounit adjLU (R.obj b)) (L.map (isoInv epsIso b))))
  have hinv_hom : ∀ b : B.Obj, B.comp (invApp b) (adjUnit adjLU b) = B.id b := by
    intro b
    dsimp [invApp]
    rw [B.assoc]
    calc B.comp (adjCounit adjUR b)
            (B.comp (U.map (A.comp (adjCounit adjLU (R.obj b)) (L.map (isoInv epsIso b))))
              (adjUnit adjLU b))
        = B.comp (adjCounit adjUR b)
            (B.comp (U.map (adjCounit adjLU (R.obj b)))
              (B.comp (U.map (L.map (isoInv epsIso b))) (adjUnit adjLU b))) := by
            rw [U.map_comp, B.assoc]
      _ = B.comp (adjCounit adjUR b)
            (B.comp (U.map (adjCounit adjLU (R.obj b)))
              (B.comp (adjUnit adjLU (U.obj (R.obj b))) (isoInv epsIso b))) := by
            rw [adjUnit_nat adjLU (isoInv epsIso b)]
      _ = B.comp (adjCounit adjUR b)
            (B.comp (B.comp (U.map (adjCounit adjLU (R.obj b))) (adjUnit adjLU (U.obj (R.obj b))))
              (isoInv epsIso b)) := by
            rw [← B.assoc (U.map (adjCounit adjLU (R.obj b)))]
      _ = B.comp (adjCounit adjUR b) (isoInv epsIso b) := by
            rw [adjRight adjLU (R.obj b), B.id_comp]
      _ = B.id b := isoHom_inv epsIso b
  have hhom_inv : ∀ b : B.Obj, B.comp (adjUnit adjLU b) (invApp b) = B.id (U.obj (L.obj b)) := by
    intro b
    -- Use the bijection Hom_B(U (L b), c) ≃ Hom_B(b, U (R c))
    have hinj : ∀ (h₁ h₂ : B.Hom (U.obj (L.obj b)) (U.obj (L.obj b))),
        B.comp h₁ (adjUnit adjLU b) = B.comp h₂ (adjUnit adjLU b) → h₁ = h₂ := by
      intro h₁ h₂ h12
      -- Step 1: R.map h₁ ∘ adjUR.unit (L b) = R.map h₂ ∘ adjUR.unit (L b)
      -- by L ⊣ U, it suffices to check U.map (...) ∘ adjLU.unit b
      have hstep1 : A.comp (R.map h₁) (adjUnit adjUR (L.obj b)) =
          A.comp (R.map h₂) (adjUnit adjUR (L.obj b)) := by
        have hUeq : B.comp (U.map (A.comp (R.map h₁) (adjUnit adjUR (L.obj b)))) (adjUnit adjLU b) =
            B.comp (U.map (A.comp (R.map h₂) (adjUnit adjUR (L.obj b)))) (adjUnit adjLU b) := by
          have hpost : ∀ (h : B.Hom (U.obj (L.obj b)) (U.obj (L.obj b))),
              B.comp (adjCounit adjUR (U.obj (L.obj b)))
                (B.comp (U.map (A.comp (R.map h) (adjUnit adjUR (L.obj b)))) (adjUnit adjLU b)) =
              B.comp h (adjUnit adjLU b) := by
            intro h
            calc B.comp (adjCounit adjUR (U.obj (L.obj b)))
                    (B.comp (U.map (A.comp (R.map h) (adjUnit adjUR (L.obj b)))) (adjUnit adjLU b))
                = B.comp (B.comp (adjCounit adjUR (U.obj (L.obj b))) (U.map (R.map h)))
                    (B.comp (U.map (adjUnit adjUR (L.obj b))) (adjUnit adjLU b)) := by
                    rw [U.map_comp, B.assoc, ← B.assoc (adjCounit adjUR _)]
              _ = B.comp (B.comp h (adjCounit adjUR (U.obj (L.obj b))))
                    (B.comp (U.map (adjUnit adjUR (L.obj b))) (adjUnit adjLU b)) := by
                    rw [adjCounit_nat adjUR h]
              _ = B.comp h (B.comp (B.comp (adjCounit adjUR (U.obj (L.obj b)))
                    (U.map (adjUnit adjUR (L.obj b)))) (adjUnit adjLU b)) := by
                    rw [B.assoc, B.assoc]
              _ = B.comp h (adjUnit adjLU b) := by
                    rw [adjLeft adjUR (L.obj b), B.id_comp]
          have h3 := congrArg (B.comp (isoInv epsIso (U.obj (L.obj b))))
            ((hpost h₁).trans (h12.trans (hpost h₂).symm))
          erw [← B.assoc, ← B.assoc, isoInv_hom epsIso, B.id_comp,
            ← B.assoc, ← B.assoc, isoInv_hom epsIso, B.id_comp] at h3
          exact h3
        -- Recover from L ⊣ U
        have hrec : ∀ (k : A.Hom (L.obj b) (R.obj (U.obj (L.obj b)))),
            A.comp (adjCounit adjLU (R.obj (U.obj (L.obj b))))
              (L.map (B.comp (U.map k) (adjUnit adjLU b))) = k := by
          intro k
          rw [L.map_comp, ← A.assoc, ← adjCounit_nat adjLU k, A.assoc,
            adjLeft adjLU b, A.comp_id]
        rw [← hrec (A.comp (R.map h₁) (adjUnit adjUR (L.obj b))),
          ← hrec (A.comp (R.map h₂) (adjUnit adjUR (L.obj b))), hUeq]
      -- Step 2: Recover h₁ = h₂ from U ⊣ R
      have hrec2 : ∀ (h : B.Hom (U.obj (L.obj b)) (U.obj (L.obj b))),
          B.comp (adjCounit adjUR (U.obj (L.obj b)))
            (U.map (A.comp (R.map h) (adjUnit adjUR (L.obj b)))) = h := by
        intro h
        rw [U.map_comp, ← B.assoc, ← adjCounit_nat adjUR h, B.assoc,
          adjLeft adjUR (L.obj b), B.comp_id]
      rw [← hrec2 h₁, ← hrec2 h₂, hstep1]
    apply hinj
    rw [B.assoc, hinv_hom b, B.comp_id, B.id_comp]
  let eUL : NatIso (Functor.id B) (Functor.comp U L) :=
    { hom := adjLU.unit
      inv :=
        { app := invApp
          naturality := fun {b₁ b₂} h => by
            calc B.comp h (invApp b₁)
                = B.comp (B.id b₂) (B.comp h (invApp b₁)) := (B.id_comp _).symm
              _ = B.comp (B.comp (invApp b₂) (adjUnit adjLU b₂)) (B.comp h (invApp b₁)) := by
                  rw [hinv_hom b₂]
              _ = B.comp (invApp b₂) (B.comp (B.comp (adjUnit adjLU b₂) h) (invApp b₁)) := by
                  rw [B.assoc (invApp b₂), ← B.assoc (adjUnit adjLU b₂)]
              _ = B.comp (invApp b₂) (B.comp (B.comp (U.map (L.map h)) (adjUnit adjLU b₁)) (invApp b₁)) := by
                  rw [adjUnit_nat adjLU h]
              _ = B.comp (invApp b₂) (B.comp (U.map (L.map h)) (B.comp (adjUnit adjLU b₁) (invApp b₁))) := by
                  rw [B.assoc (U.map (L.map h))]
              _ = B.comp (invApp b₂) (U.map (L.map h)) := by rw [hhom_inv b₁, B.comp_id] }
      hom_inv := hhom_inv
      inv_hom := hinv_hom }
  refine ⟨⟨eUL⟩, hU_po, ?_⟩
  -- Cocartesian fibration
  intro a₁ b₂ f
  let a₂ : A.Obj := hA.poObj (adjCounit adjLU a₁) (L.map f)
  let g : A.Hom a₁ a₂ := hA.inl (adjCounit adjLU a₁) (L.map f)
  let inr : A.Hom (L.obj b₂) a₂ := hA.inr (adjCounit adjLU a₁) (L.map f)
  have hpoA : IsPushout A (adjCounit adjLU a₁) (L.map f) a₂ g inr :=
    ⟨hA.comm _ _, fun w u v huv =>
      ⟨hA.desc _ _ u v huv, hA.desc_inl _ _ u v huv, hA.desc_inr _ _ u v huv,
       hA.desc_uniq _ _ u v huv⟩⟩
  have hpoB : IsPushout B (U.map (adjCounit adjLU a₁)) (U.map (L.map f)) (U.obj a₂)
      (U.map g) (U.map inr) := hU_po _ _ _ _ hpoA
  -- Construct Iso B (U.obj a₂) b₂ using universal property of pushout in B
  have hcomm_b₂ : B.comp f (U.map (adjCounit adjLU a₁)) =
      B.comp (invApp b₂) (U.map (L.map f)) := by
    calc B.comp f (U.map (adjCounit adjLU a₁))
        = B.comp (B.comp f (invApp (U.obj a₁)))
            (B.comp (adjUnit adjLU (U.obj a₁)) (U.map (adjCounit adjLU a₁))) := by
            rw [B.assoc, ← B.assoc (invApp _), hinv_hom (U.obj a₁), B.id_comp]
      _ = B.comp f (invApp (U.obj a₁)) := by
            have htri : B.comp (adjUnit adjLU (U.obj a₁)) (U.map (adjCounit adjLU a₁)) =
                B.id (U.obj (L.obj (U.obj a₁))) := by
              have h1 := adjRight adjLU a₁
              calc B.comp (adjUnit adjLU (U.obj a₁)) (U.map (adjCounit adjLU a₁))
                  = B.comp (adjUnit adjLU (U.obj a₁))
                      (B.comp (U.map (adjCounit adjLU a₁))
                        (B.comp (adjUnit adjLU (U.obj a₁)) (invApp (U.obj a₁)))) := by
                      rw [hhom_inv (U.obj a₁), B.comp_id]
                _ = B.comp (adjUnit adjLU (U.obj a₁))
                      (B.comp (B.comp (U.map (adjCounit adjLU a₁)) (adjUnit adjLU (U.obj a₁)))
                        (invApp (U.obj a₁))) := by
                      rw [← B.assoc (U.map (adjCounit adjLU a₁))]
                _ = B.comp (adjUnit adjLU (U.obj a₁)) (invApp (U.obj a₁)) := by
                      rw [h1, B.id_comp]
                _ = B.id (U.obj (L.obj (U.obj a₁))) := hhom_inv (U.obj a₁)
            rw [htri, B.comp_id]
      _ = B.comp (invApp b₂) (U.map (L.map f)) := eUL.inv.naturality f
  obtain ⟨eHom, heHom_g, heHom_inr, heHom_uniq⟩ := hpoB.2 b₂ f (invApp b₂) hcomm_b₂
  let eInv : B.Hom b₂ (U.obj a₂) := B.comp (U.map inr) (adjUnit adjLU b₂)
  have he_hom_inv : B.comp eHom eInv = B.id b₂ := by
    dsimp [eInv]
    rw [← B.assoc, heHom_inr, hinv_hom b₂]
  have he_inv_hom : B.comp eInv eHom = B.id (U.obj a₂) := by
    have h1 : B.comp (B.comp eInv eHom) (U.map g) = U.map g := by
      rw [B.assoc, heHom_g]
      dsimp [eInv]
      calc B.comp (B.comp (U.map inr) (adjUnit adjLU b₂)) f
          = B.comp (U.map inr) (B.comp (adjUnit adjLU b₂) f) := B.assoc _ _ _
        _ = B.comp (U.map inr) (B.comp (U.map (L.map f)) (adjUnit adjLU (U.obj a₁))) := by
            rw [← adjUnit_nat adjLU f]
        _ = B.comp (B.comp (U.map inr) (U.map (L.map f))) (adjUnit adjLU (U.obj a₁)) :=
            (B.assoc _ _ _).symm
        _ = B.comp (B.comp (U.map g) (U.map (adjCounit adjLU a₁))) (adjUnit adjLU (U.obj a₁)) := by
            rw [← hpoB.1]
        _ = B.comp (U.map g) (B.comp (U.map (adjCounit adjLU a₁)) (adjUnit adjLU (U.obj a₁))) :=
            B.assoc _ _ _
        _ = U.map g := by rw [adjRight adjLU a₁, B.comp_id]
    have h2 : B.comp (B.comp eInv eHom) (U.map inr) = U.map inr := by
      rw [B.assoc, heHom_inr]
      dsimp [eInv]
      rw [B.assoc, hhom_inv b₂, B.comp_id]
    have h3 := hpoB.2 (U.obj a₂) (U.map g) (U.map inr) hpoB.1
    have huniq1 := h3.choose_spec.2.2 (B.comp eInv eHom) h1 h2
    have huniq2 := h3.choose_spec.2.2 (B.id (U.obj a₂)) (B.id_comp _) (B.id_comp _)
    exact huniq1.trans huniq2.symm
  let eIso : Iso B (U.obj a₂) b₂ :=
    { hom := eHom
      inv := eInv
      hom_inv := he_hom_inv
      inv_hom := he_inv_hom }
  refine ⟨a₂, eIso, g, heHom_g, ?_⟩
  -- Show g is U-cocartesian
  intro x k u huk
  let v : A.Hom (L.obj b₂) x := A.comp (adjCounit adjLU x) (L.map (B.comp u eInv))
  have hkv : A.comp k (adjCounit adjLU a₁) = A.comp v (L.map f) := by
    dsimp [v, eInv]
    rw [A.assoc, ← L.map_comp]
    have hB : B.comp (B.comp u (B.comp (U.map inr) (adjUnit adjLU b₂))) f = U.map k := by
      calc B.comp (B.comp u (B.comp (U.map inr) (adjUnit adjLU b₂))) f
          = B.comp u (B.comp (U.map inr) (B.comp (adjUnit adjLU b₂) f)) := by
              rw [B.assoc, B.assoc]
        _ = B.comp u (B.comp (U.map inr) (B.comp (U.map (L.map f)) (adjUnit adjLU (U.obj a₁)))) := by
              rw [← adjUnit_nat adjLU f]
        _ = B.comp u (B.comp (B.comp (U.map g) (U.map (adjCounit adjLU a₁))) (adjUnit adjLU (U.obj a₁))) := by
              rw [← B.assoc (U.map inr), ← hpoB.1]
        _ = B.comp u (B.comp (U.map g) (B.comp (U.map (adjCounit adjLU a₁)) (adjUnit adjLU (U.obj a₁)))) := by
              rw [B.assoc (U.map g)]
        _ = B.comp u (U.map g) := by rw [adjRight adjLU a₁, B.comp_id]
        _ = U.map k := huk
    rw [hB]
    exact adjCounit_nat adjLU k
  let w : A.Hom a₂ x := hA.desc (adjCounit adjLU a₁) (L.map f) k v hkv
  have hwg : A.comp w g = k := hA.desc_inl _ _ k v hkv
  have hwinr : A.comp w inr = v := hA.desc_inr _ _ k v hkv
  have hUw : U.map w = u := by
    have hpo_u := hpoB.2 (U.obj x) (U.map k) (B.comp u (U.map inr)) (by rw [← huk, B.assoc, hpoB.1, ← B.assoc])
    have hw1 : B.comp (U.map w) (U.map g) = U.map k := by rw [← U.map_comp, hwg]
    have hw2 : B.comp (U.map w) (U.map inr) = B.comp u (U.map inr) := by
      rw [← U.map_comp, hwinr]
      dsimp [v, eInv]
      calc U.map (A.comp (adjCounit adjLU x) (L.map (B.comp u (B.comp (U.map inr) (adjUnit adjLU b₂)))))
          = B.comp (U.map (adjCounit adjLU x))
              (U.map (L.map (B.comp u (B.comp (U.map inr) (adjUnit adjLU b₂))))) := U.map_comp _ _
        _ = B.comp (B.comp (U.map (adjCounit adjLU x))
              (U.map (L.map (B.comp u (B.comp (U.map inr) (adjUnit adjLU b₂))))))
              (B.comp (adjUnit adjLU b₂) (invApp b₂)) := by
              rw [hhom_inv b₂, B.comp_id]
        _ = B.comp (B.comp (U.map (adjCounit adjLU x))
              (B.comp (U.map (L.map (B.comp u (B.comp (U.map inr) (adjUnit adjLU b₂)))))
                (adjUnit adjLU b₂)))
              (invApp b₂) := by
              rw [← B.assoc, B.assoc (U.map (adjCounit adjLU x))]
        _ = B.comp (B.comp (U.map (adjCounit adjLU x))
              (B.comp (adjUnit adjLU (U.obj x)) (B.comp u (B.comp (U.map inr) (adjUnit adjLU b₂)))))
              (invApp b₂) := by
              rw [adjUnit_nat adjLU _]
        _ = B.comp (B.comp (B.comp (U.map (adjCounit adjLU x)) (adjUnit adjLU (U.obj x)))
              (B.comp u (B.comp (U.map inr) (adjUnit adjLU b₂))))
              (invApp b₂) := by
              rw [← B.assoc (U.map (adjCounit adjLU x))]
        _ = B.comp (B.comp u (B.comp (U.map inr) (adjUnit adjLU b₂))) (invApp b₂) := by
              rw [adjRight adjLU x, B.id_comp]
        _ = B.comp u (U.map inr) := by
              rw [B.assoc, B.assoc, hhom_inv b₂, B.comp_id]
    have hu1 := hpo_u.choose_spec.2.2 (U.map w) hw1 hw2
    have hu2 := hpo_u.choose_spec.2.2 u huk rfl
    exact hu1.trans hu2.symm
  refine ⟨w, hwg, hUw, ?_⟩
  intro w' hw'g hw'U
  apply hA.desc_uniq _ _ k v hkv w' hw'g
  dsimp [v, eInv]
  erw [← hw'U, ← B.assoc, ← U.map_comp, L.map_comp, ← A.assoc,
    ← adjCounit_nat adjLU (A.comp w' inr), A.assoc, adjLeft adjLU b₂, A.comp_id]

-- ============================================================================
-- Part 4: Main MO 441868 theorem
-- ============================================================================

private def hasPushouts_funCat (C : Cat.{0}) (E : Cat.{u}) (hE : HasPushouts E) :
    HasPushouts (FunCat C E) where
  poObj := fun {F G H} α β =>
    { obj := fun c => hE.poObj (α.app c) (β.app c)
      map := fun {c₁ c₂} f =>
        hE.desc (α.app c₁) (β.app c₁)
          (E.comp (hE.inl (α.app c₂) (β.app c₂)) (G.map f))
          (E.comp (hE.inr (α.app c₂) (β.app c₂)) (H.map f))
          (by erw [E.assoc, α.naturality f, ← E.assoc, hE.comm, E.assoc, ← β.naturality f, ← E.assoc])
      map_id := fun c => by
        symm
        apply hE.desc_uniq
        · rw [G.map_id, E.comp_id, E.id_comp]
        · rw [H.map_id, E.comp_id, E.id_comp]
      map_comp := fun {c₁ c₂ c₃} g f => by
        symm
        apply hE.desc_uniq
        · rw [E.assoc, hE.desc_inl, ← E.assoc, hE.desc_inl, E.assoc, G.map_comp]
        · rw [E.assoc, hE.desc_inr, ← E.assoc, hE.desc_inr, E.assoc, H.map_comp] }
  inl := fun α β =>
    { app := fun c => hE.inl (α.app c) (β.app c)
      naturality := fun f => hE.desc_inl _ _ _ _ _ }
  inr := fun α β =>
    { app := fun c => hE.inr (α.app c) (β.app c)
      naturality := fun f => hE.desc_inr _ _ _ _ _ }
  comm := fun α β => by
    apply NatTrans.ext
    intro c
    exact hE.comm (α.app c) (β.app c)
  desc := fun {F G H W} α β u v huv =>
    { app := fun c => hE.desc (α.app c) (β.app c) (u.app c) (v.app c)
        (congrArg (fun γ => γ.app c) huv)
      naturality := fun {c₁ c₂} f => by
        have h1 := hE.desc_uniq (α.app c₁) (β.app c₁)
          (E.comp (u.app c₂) (G.map f)) (E.comp (v.app c₂) (H.map f))
          (by
            have h := congrArg (fun γ => γ.app c₂) huv
            dsimp [FunCat, NatTrans.comp] at h
            erw [E.assoc, α.naturality f, ← E.assoc, h, E.assoc, ← β.naturality f, ← E.assoc])
        have hL := h1 (E.comp (W.map f) (hE.desc (α.app c₁) (β.app c₁) (u.app c₁) (v.app c₁)
            (congrArg (fun γ => γ.app c₁) huv)))
          (by erw [E.assoc, hE.desc_inl, u.naturality f])
          (by erw [E.assoc, hE.desc_inr, v.naturality f])
        have hR := h1 (E.comp (hE.desc (α.app c₂) (β.app c₂) (u.app c₂) (v.app c₂)
              (congrArg (fun γ => γ.app c₂) huv))
            (hE.desc (α.app c₁) (β.app c₁)
              (E.comp (hE.inl (α.app c₂) (β.app c₂)) (G.map f))
              (E.comp (hE.inr (α.app c₂) (β.app c₂)) (H.map f))
              (by erw [E.assoc, α.naturality f, ← E.assoc, hE.comm, E.assoc, ← β.naturality f, ← E.assoc])))
          (by erw [E.assoc, hE.desc_inl, ← E.assoc, hE.desc_inl])
          (by erw [E.assoc, hE.desc_inr, ← E.assoc, hE.desc_inr])
        exact hL.trans hR.symm }
  desc_inl := fun α β u v huv => by
    apply NatTrans.ext; intro c; exact hE.desc_inl _ _ _ _ _
  desc_inr := fun α β u v huv => by
    apply NatTrans.ext; intro c; exact hE.desc_inr _ _ _ _ _
  desc_uniq := fun α β u v huv k hk1 hk2 => by
    apply NatTrans.ext; intro c
    exact hE.desc_uniq _ _ _ _ _ (k.app c)
      (congrArg (fun γ => γ.app c) hk1)
      (congrArg (fun γ => γ.app c) hk2)

private def hasPushouts_of_reflective {A B : Cat.{u}} (hB : HasPushouts B)
    (R : Functor B A) (I : Functor A B) (adj : Adjunction R I)
    (e : NatIso (Functor.comp R I) (Functor.id A)) :
    HasPushouts A := by
  let epsIso := counit_iso_of_natIso adj e
  have hR_po : PreservesPushouts R := left_adjoint_preserves_pushouts adj
  exact
    { poObj := fun f g => R.obj (hB.poObj (I.map f) (I.map g))
      inl := fun f g => A.comp (R.map (hB.inl (I.map f) (I.map g))) (isoInv epsIso _)
      inr := fun f g => A.comp (R.map (hB.inr (I.map f) (I.map g))) (isoInv epsIso _)
      comm := fun {a b c} f g => by
        rw [A.assoc, ← isoInv_nat epsIso f, ← A.assoc, ← R.map_comp, hB.comm,
          R.map_comp, A.assoc, isoInv_nat epsIso g, ← A.assoc]
      desc := fun {a b c w} f g u v huv =>
        A.comp (adjCounit adj w)
          (R.map (hB.desc (I.map f) (I.map g) (I.map u) (I.map v)
            (by rw [← I.map_comp, ← I.map_comp, huv])))
      desc_inl := fun {a b c w} f g u v huv => by
        rw [A.assoc, ← A.assoc (R.map _), ← R.map_comp, hB.desc_inl,
          ← A.assoc, ← adjCounit_nat adj u, A.assoc]
        erw [isoHom_inv epsIso b, A.comp_id]
      desc_inr := fun {a b c w} f g u v huv => by
        rw [A.assoc, ← A.assoc (R.map _), ← R.map_comp, hB.desc_inr,
          ← A.assoc, ← adjCounit_nat adj v, A.assoc]
        erw [isoHom_inv epsIso c, A.comp_id]
      desc_uniq := fun {a b c w} f g u v huv k hk1 hk2 => by
        have hpoA := hR_po (I.map f) (I.map g) (hB.inl _ _) (hB.inr _ _)
          ⟨hB.comm _ _, fun x s t hst =>
            ⟨hB.desc _ _ s t hst, hB.desc_inl _ _ s t hst, hB.desc_inr _ _ s t hst,
             hB.desc_uniq _ _ s t hst⟩⟩
        have hcomm : A.comp (A.comp u (adjCounit adj b)) (R.map (I.map f)) =
            A.comp (A.comp v (adjCounit adj c)) (R.map (I.map g)) := by
          rw [A.assoc, ← adjCounit_nat adj f, ← A.assoc, huv,
            A.assoc, adjCounit_nat adj g, ← A.assoc]
        have hpo_uniq := hpoA.2 w (A.comp u (adjCounit adj b)) (A.comp v (adjCounit adj c)) hcomm
        have hk1' : A.comp k (R.map (hB.inl (I.map f) (I.map g))) = A.comp u (adjCounit adj b) := by
          calc A.comp k (R.map (hB.inl (I.map f) (I.map g)))
              = A.comp (A.comp k (A.comp (R.map (hB.inl (I.map f) (I.map g))) (isoInv epsIso b)))
                  (adjCounit adj b) := by
                  erw [A.assoc, A.assoc, isoInv_hom epsIso b, A.comp_id]
            _ = A.comp u (adjCounit adj b) := by rw [hk1]
        have hk2' : A.comp k (R.map (hB.inr (I.map f) (I.map g))) = A.comp v (adjCounit adj c) := by
          calc A.comp k (R.map (hB.inr (I.map f) (I.map g)))
              = A.comp (A.comp k (A.comp (R.map (hB.inr (I.map f) (I.map g))) (isoInv epsIso c)))
                  (adjCounit adj c) := by
                  erw [A.assoc, A.assoc, isoInv_hom epsIso c, A.comp_id]
            _ = A.comp v (adjCounit adj c) := by rw [hk2]
        have hIuv : B.comp (I.map u) (I.map f) = B.comp (I.map v) (I.map g) := by
          rw [← I.map_comp, ← I.map_comp, huv]
        have hd1' : A.comp (A.comp (adjCounit adj w)
            (R.map (hB.desc (I.map f) (I.map g) (I.map u) (I.map v) hIuv)))
            (R.map (hB.inl (I.map f) (I.map g))) = A.comp u (adjCounit adj b) := by
          rw [A.assoc, ← R.map_comp, hB.desc_inl, ← adjCounit_nat adj u]
        have hd2' : A.comp (A.comp (adjCounit adj w)
            (R.map (hB.desc (I.map f) (I.map g) (I.map u) (I.map v) hIuv)))
            (R.map (hB.inr (I.map f) (I.map g))) = A.comp v (adjCounit adj c) := by
          rw [A.assoc, ← R.map_comp, hB.desc_inr, ← adjCounit_nat adj v]
        exact (hpo_uniq.choose_spec.2.2 k hk1' hk2').trans
          (hpo_uniq.choose_spec.2.2 _ hd1' hd2').symm }

private def left_adjoint_unique_iso {A B : Cat.{u}}
    {L₁ L₂ : Functor A B} {R : Functor B A}
    (adj₁ : Adjunction L₁ R) (adj₂ : Adjunction L₂ R) :
    NatIso L₁ L₂ where
  hom :=
    { app := fun a => B.comp (adjCounit adj₁ (L₂.obj a)) (L₁.map (adjUnit adj₂ a))
      naturality := fun f => by
        rw [← B.assoc, adjCounit_nat adj₁ (L₂.map f), B.assoc, ← L₁.map_comp,
          adjUnit_nat adj₂ f, L₁.map_comp, ← B.assoc] }
  inv :=
    { app := fun a => B.comp (adjCounit adj₂ (L₁.obj a)) (L₂.map (adjUnit adj₁ a))
      naturality := fun f => by
        rw [← B.assoc, adjCounit_nat adj₂ (L₁.map f), B.assoc, ← L₂.map_comp,
          adjUnit_nat adj₁ f, L₂.map_comp, ← B.assoc] }
  hom_inv := fun a => by
    have h1 : B.comp (adjCounit adj₂ (L₂.obj a))
        (L₂.map (R.map (B.comp (adjCounit adj₁ (L₂.obj a)) (L₁.map (adjUnit adj₂ a))))) =
        B.comp (B.comp (adjCounit adj₁ (L₂.obj a)) (L₁.map (adjUnit adj₂ a)))
          (adjCounit adj₂ (L₁.obj a)) :=
      (adjCounit_nat adj₂ _).symm
    rw [← B.assoc, ← h1, B.assoc, ← L₂.map_comp, R.map_comp, A.assoc,
      adjUnit_nat adj₁ (adjUnit adj₂ a), ← A.assoc,
      adjRight adj₁ (L₂.obj a), A.id_comp, adjLeft adj₂ a]
  inv_hom := fun a => by
    have h1 : B.comp (adjCounit adj₁ (L₁.obj a))
        (L₁.map (R.map (B.comp (adjCounit adj₂ (L₁.obj a)) (L₂.map (adjUnit adj₁ a))))) =
        B.comp (B.comp (adjCounit adj₂ (L₁.obj a)) (L₂.map (adjUnit adj₁ a)))
          (adjCounit adj₁ (L₂.obj a)) :=
      (adjCounit_nat adj₁ _).symm
    rw [← B.assoc, ← h1, B.assoc, ← L₁.map_comp, R.map_comp, A.assoc,
      adjUnit_nat adj₂ (adjUnit adj₁ a), ← A.assoc,
      adjRight adj₂ (L₁.obj a), A.id_comp, adjLeft adj₁ a]

private def adjunction_of_natIso_right {A B : Cat.{u}}
    {L : Functor A B} {R₁ R₂ : Functor B A}
    (adj : Adjunction L R₁) (e : NatIso R₁ R₂) :
    Adjunction L R₂ where
  unit :=
    { app := fun a => A.comp (e.hom.app (L.obj a)) (adjUnit adj a)
      naturality := fun f => by
        dsimp [Functor.comp, Functor.id]
        rw [A.assoc, ← adjUnit_nat adj f, ← A.assoc, e.hom.naturality (L.map f), A.assoc] }
  counit :=
    { app := fun b => B.comp (adjCounit adj b) (L.map (e.inv.app b))
      naturality := fun g => by
        dsimp [Functor.comp, Functor.id]
        rw [← B.assoc, adjCounit_nat adj g, B.assoc, ← L.map_comp,
          e.inv.naturality g, L.map_comp, ← B.assoc] }
  left_triangle := fun a => by
    dsimp [Functor.comp]
    erw [L.map_comp, B.assoc, ← B.assoc (L.map (e.inv.app _)), ← L.map_comp,
      e.inv_hom (L.obj a), L.map_id, B.id_comp, adjLeft adj a]
  right_triangle := fun b => by
    dsimp [Functor.comp]
    have : A.comp (R₂.map (B.comp (adjCounit adj b) (L.map (e.inv.app b))))
        (A.comp (e.hom.app (L.obj (R₂.obj b))) (adjUnit adj (R₂.obj b))) = A.id (R₂.obj b) := by
      calc A.comp (R₂.map (B.comp (adjCounit adj b) (L.map (e.inv.app b))))
              (A.comp (e.hom.app (L.obj (R₂.obj b))) (adjUnit adj (R₂.obj b)))
          = A.comp (R₂.map (adjCounit adj b))
              (A.comp (A.comp (R₂.map (L.map (e.inv.app b))) (e.hom.app (L.obj (R₂.obj b))))
                (adjUnit adj (R₂.obj b))) := by
              rw [R₂.map_comp, A.assoc, A.assoc]
        _ = A.comp (R₂.map (adjCounit adj b))
              (A.comp (A.comp (e.hom.app (L.obj (R₁.obj b))) (R₁.map (L.map (e.inv.app b))))
                (adjUnit adj (R₂.obj b))) := by
              rw [e.hom.naturality (L.map (e.inv.app b))]
        _ = A.comp (A.comp (R₂.map (adjCounit adj b)) (e.hom.app (L.obj (R₁.obj b))))
              (A.comp (R₁.map (L.map (e.inv.app b))) (adjUnit adj (R₂.obj b))) := by
              rw [A.assoc, ← A.assoc (R₂.map (adjCounit adj b))]
        _ = A.comp (A.comp (e.hom.app b) (R₁.map (adjCounit adj b)))
              (A.comp (adjUnit adj (R₁.obj b)) (e.inv.app b)) := by
              rw [e.hom.naturality (adjCounit adj b), adjUnit_nat adj (e.inv.app b)]
        _ = A.comp (e.hom.app b)
              (A.comp (A.comp (R₁.map (adjCounit adj b)) (adjUnit adj (R₁.obj b))) (e.inv.app b)) := by
              rw [A.assoc, A.assoc]
        _ = A.comp (e.hom.app b) (e.inv.app b) := by rw [adjRight adj b, A.id_comp]
        _ = A.id (R₂.obj b) := e.hom_inv b
    exact this

private lemma part4_proof (C D : Cat.{0}) (E : Cat.{u})
    (hC : HasFiniteProducts C) (hD : HasFiniteProducts D) (hE : HasPushouts E)
    (p : Functor C D) (hp : PreservesFiniteProducts p) (cf : CartesianFibration p)
    (reflC : Functor (FunCat C E) (FunTimes C E))
    (adjRefl : Adjunction reflC (inclTimes C E))
    (eRefl : NatIso (Functor.comp reflC (inclTimes C E)) (Functor.id (FunTimes C E)))
    (Lan : Functor (FunTimes C E) (FunTimes D E))
    (adjLan : Adjunction Lan (precompTimes p hp E))
    (eLan : NatIso (Functor.comp Lan (precompTimes p hp E)) (Functor.id (FunTimes D E)))
    (hLanT : ∀ (t : Functor D C), Adjunction p t →
      ∃ (LanT : Functor (FunCat D E) (FunCat C E)), Nonempty (Adjunction LanT (precomp t E))) :
    IsCocartesianFibration Lan := by
  obtain ⟨t, ⟨adjPT⟩, ⟨ePT⟩, _, ht⟩ := part1_proof C D hC hD p hp cf
  obtain ⟨LanT, ⟨adjLanT⟩⟩ := hLanT t adjPT
  -- Construct L := reflC ∘ LanT ∘ inclTimes D E : FunTimes D E → FunTimes C E
  -- Note: inclTimes C E ∘ precompTimes t ht E = precomp t E ∘ inclTimes D E (definitionally!)
  let Lan0 : Functor (FunTimes C E) (FunTimes D E) := precompTimes t ht E
  -- Adjunction L ⊣ Lan0:
  let L : Functor (FunTimes D E) (FunTimes C E) :=
    Functor.comp reflC (Functor.comp LanT (inclTimes D E))
  let adjL0 : Adjunction L Lan0 :=
    { unit :=
        { app := fun G =>
            (adjUnit adjLanT G.toFunctor) |> fun u =>
              NatTrans.comp ((precomp t E).map (adjUnit adjRefl (LanT.obj G.toFunctor))) u
          naturality := fun {G₁ G₂} β => by
            apply NatTrans.ext
            intro d
            dsimp [FunTimes, Functor.comp, Functor.id, L, Lan0, precompTimes, precomp,
              inclTimes, NatTrans.comp]
            have h1 := congrArg (fun γ => γ.app (t.obj d)) (adjUnit_nat adjRefl (LanT.map β))
            have h2 := congrArg (fun γ => γ.app d) (adjUnit_nat adjLanT β)
            dsimp [FunCat, Functor.comp, Functor.id, inclTimes, precomp, NatTrans.comp] at h1 h2
            erw [E.assoc, ← h2, ← E.assoc, h1, E.assoc]
            rfl }
      counit :=
        { app := fun F =>
            (FunTimes C E).comp (adjCounit adjRefl F)
              (reflC.map (adjCounit adjLanT F.toFunctor))
          naturality := fun {F₁ F₂} α => by
            dsimp only [Functor.comp, Functor.id, L, Lan0]
            erw [← (FunTimes C E).assoc, adjCounit_nat adjRefl α, (FunTimes C E).assoc,
              ← reflC.map_comp, adjCounit_nat adjLanT α, reflC.map_comp, ← (FunTimes C E).assoc]
            rfl }
      left_triangle := fun G => by
        dsimp only [Functor.comp, L, Lan0]
        change (FunTimes C E).comp
            ((FunTimes C E).comp (adjCounit adjRefl (reflC.obj (LanT.obj G.toFunctor)))
              (reflC.map (adjCounit adjLanT ((inclTimes C E).obj (reflC.obj (LanT.obj G.toFunctor))))))
            (reflC.map (LanT.map ((FunCat D E).comp
              ((precomp t E).map (adjUnit adjRefl (LanT.obj G.toFunctor)))
              (adjUnit adjLanT G.toFunctor)))) =
          (FunTimes C E).id (reflC.obj (LanT.obj G.toFunctor))
        erw [LanT.map_comp, reflC.map_comp, (FunTimes C E).assoc,
          ← (FunTimes C E).assoc (reflC.map (adjCounit adjLanT _)),
          ← reflC.map_comp, ← adjCounit_nat adjLanT (adjUnit adjRefl (LanT.obj G.toFunctor)),
          reflC.map_comp, ← (FunTimes C E).assoc (adjCounit adjRefl _),
          ← (FunTimes C E).assoc (adjCounit adjRefl _),
          adjLeft adjRefl (LanT.obj G.toFunctor), (FunTimes C E).id_comp,
          ← reflC.map_comp, adjLeft adjLanT G.toFunctor, reflC.map_id]
      right_triangle := fun F => by
        apply NatTrans.ext
        intro d
        dsimp [FunTimes, Functor.comp, Functor.id, L, Lan0, precompTimes, precomp,
          inclTimes, NatTrans.comp]
        have h1 := congrArg (fun γ => γ.app (t.obj d))
          (adjUnit_nat adjRefl (adjCounit adjLanT F.toFunctor))
        have h2 := congrArg (fun γ => γ.app (t.obj d)) (adjRight adjRefl F)
        have h3 := congrArg (fun γ => γ.app d) (adjRight adjLanT F.toFunctor)
        dsimp [FunCat, FunTimes, Functor.comp, Functor.id, inclTimes, precomp, NatTrans.comp,
          NatTrans.id] at h1 h2 h3
        erw [← E.assoc, E.assoc ((adjCounit adjRefl F).app (t.obj d)), h1, ← E.assoc,
          h2, E.id_comp, h3]
        rfl }
  -- Since both Lan0 and Lan are left adjoint to precompTimes p hp E, Lan0 ≅ Lan
  obtain ⟨_, ⟨adjLan0⟩, _⟩ := part2_proof C D E hC hD p hp cf
  -- Wait: use our explicit Lan0 = precompTimes t ht E with its adjunction
  let adjLan0' : Adjunction Lan0 (precompTimes p hp E) :=
    { unit :=
        { app := fun F =>
            { app := fun c => F.toFunctor.map (adjUnit adjPT c)
              naturality := fun f => by
                dsimp [Functor.comp, Functor.id, Lan0, precompTimes]
                rw [← F.toFunctor.map_comp, ← F.toFunctor.map_comp]
                exact congrArg F.toFunctor.map (adjUnit_nat adjPT f) }
          naturality := fun α => by apply NatTrans.ext; intro c; exact (α.naturality (adjUnit adjPT c)).symm }
      counit :=
        { app := fun G =>
            { app := fun d => G.toFunctor.map (adjCounit adjPT d)
              naturality := fun f => by
                dsimp [Functor.comp, Functor.id, Lan0, precompTimes]
                rw [← G.toFunctor.map_comp, ← G.toFunctor.map_comp]
                exact congrArg G.toFunctor.map (adjCounit_nat adjPT f) }
          naturality := fun β => by apply NatTrans.ext; intro d; exact (β.naturality (adjCounit adjPT d)).symm }
      left_triangle := fun F => by
        apply NatTrans.ext; intro d
        exact (F.toFunctor.map_comp (t.map (adjCounit adjPT d)) (adjUnit adjPT (t.obj d))).symm.trans
          (by rw [adjRight adjPT d, F.toFunctor.map_id]; rfl)
      right_triangle := fun G => by
        apply NatTrans.ext; intro c
        exact (G.toFunctor.map_comp (adjCounit adjPT (p.obj c)) (p.map (adjUnit adjPT c))).symm.trans
          (by rw [adjLeft adjPT c, G.toFunctor.map_id]; rfl) }
  let eLan0Lan : NatIso Lan0 Lan := left_adjoint_unique_iso adjLan0' adjLan
  let adjL : Adjunction L Lan := adjunction_of_natIso_right adjL0 eLan0Lan
  let hpoFunTimes : HasPushouts (FunTimes C E) :=
    hasPushouts_of_reflective (hasPushouts_funCat C E hE) reflC (inclTimes C E) adjRefl eRefl
  exact (part3_proof (FunTimes C E) (FunTimes D E) hpoFunTimes Lan L (precompTimes p hp E)
    adjL adjLan eLan).2.2

-- ============================================================================
-- Part 5: Sharp counterexample without cartesian fibration
-- ============================================================================

private def C0 : Cat.{0} where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

private def hfpC0 : HasFiniteProducts C0 where
  term := ()
  termHom := fun _ => ()
  term_uniq := fun _ _ => rfl
  prod := fun _ _ => ()
  fst := fun _ _ => ()
  snd := fun _ _ => ()
  pair := fun _ _ => ()
  fst_pair := fun _ _ => rfl
  snd_pair := fun _ _ => rfl
  pair_uniq := fun _ _ _ _ _ => rfl

private abbrev D0 : Cat.{0} where
  Obj := Bool
  Hom := fun a b => PLift (a = false ∨ b = true)
  id := fun a => match a with | false => ⟨Or.inl rfl⟩ | true => ⟨Or.inr rfl⟩
  comp := fun {a b c} g f => match a, b, c with
    | false, _, _ => ⟨Or.inl rfl⟩
    | true, true, true => ⟨Or.inr rfl⟩
    | true, false, _ => False.elim (by cases f with | up h => cases h <;> contradiction)
    | true, true, false => False.elim (by cases g with | up h => cases h <;> contradiction)
  id_comp := fun {a b} f => by
    cases a <;> cases b <;> cases f <;> rfl
  comp_id := fun {a b} f => by
    cases a <;> cases b <;> cases f <;> rfl
  assoc := fun {w x y z} h g f => by
    cases w <;> cases x <;> cases y <;> cases z <;> cases f <;> cases g <;> cases h <;> rfl

private def hfpD0 : HasFiniteProducts D0 where
  term := true
  termHom := fun _ => ⟨Or.inr rfl⟩
  term_uniq := fun _ f => by cases f with | up h => rfl
  prod := fun a b => a && b
  fst := fun a b => match a, b with
    | false, _ => ⟨Or.inl rfl⟩
    | true, _ => ⟨Or.inr rfl⟩
  snd := fun a b => match a, b with
    | false, false => ⟨Or.inl rfl⟩
    | true, false => ⟨Or.inl rfl⟩
    | _, true => ⟨Or.inr rfl⟩
  pair := fun {w a b} f g => match w, a, b with
    | false, _, _ => ⟨Or.inl rfl⟩
    | true, true, true => ⟨Or.inr rfl⟩
    | true, false, _ => False.elim (by cases f with | up h => cases h <;> contradiction)
    | true, true, false => False.elim (by cases g with | up h => cases h <;> contradiction)
  fst_pair := fun {w a b} f g => by
    cases w <;> cases a <;> cases b <;> cases f <;> cases g <;> rfl
  snd_pair := fun {w a b} f g => by
    cases w <;> cases a <;> cases b <;> cases f <;> cases g <;> rfl
  pair_uniq := fun {w a b} f g u _ _ => by
    cases w <;> cases a <;> cases b <;> cases f <;> cases g <;> cases u <;> rfl

private def p0 : Functor C0 D0 where
  obj := fun _ => true
  map := fun _ => ⟨Or.inr rfl⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private lemma hp0 : PreservesFiniteProducts p0 := by
  constructor
  · intro _ _ d
    exact ⟨⟨Or.inr rfl⟩, fun f => by cases f; rfl⟩
  · intro _ _ _ _ _ _ w f g
    refine ⟨⟨Or.inr rfl⟩, ?_, ?_, fun v _ _ => by cases v; rfl⟩
    · cases w <;> cases f <;> rfl
    · cases w <;> cases g <;> rfl

private lemma setCat_terminal_unique {A : Type} (hA : IsTerminal SetCat A) :
    Nonempty A ∧ ∀ x y : A, x = y := by
  obtain ⟨f, _⟩ := hA PUnit
  refine ⟨⟨f.down PUnit.unit⟩, ?_⟩
  intro x y
  obtain ⟨g, hg⟩ := hA PUnit
  have hx : ULift.up (fun _ : PUnit => x) = g := hg _
  have hy : ULift.up (fun _ : PUnit => y) = g := hg _
  have hxy := hx.trans hy.symm
  exact congrFun (congrArg ULift.down hxy) PUnit.unit

private def Lan0 : Functor (FunTimes C0 SetCat) (FunTimes D0 SetCat) where
  obj := fun F =>
    { toFunctor :=
        { obj := fun b => match b with | false => Empty | true => F.toFunctor.obj ()
          map := fun {a b} h => match a, b with
            | false, false => ULift.up (fun e => e)
            | false, true => ULift.up (fun e => Empty.elim e)
            | true, true => ULift.up (fun x => x)
            | true, false => False.elim (by cases h with | up h => cases h <;> contradiction)
          map_id := fun a => match a with
            | false => rfl
            | true => rfl
          map_comp := fun {a b c} g f => match a, b, c with
            | false, false, false => rfl
            | false, false, true => rfl
            | false, true, true => rfl
            | true, true, true => rfl
            | true, false, _ => False.elim (by cases f with | up h => cases h <;> contradiction)
            | _, true, false => False.elim (by cases g with | up h => cases h <;> contradiction) }
      preserves := by
        constructor
        · intro t ht
          have ht_true : t = true := by
            cases t with
            | true => rfl
            | false =>
              obtain ⟨f, _⟩ := ht true
              cases f with | up h => cases h <;> contradiction
          subst ht_true
          exact F.preserves.1 () (fun _ => ⟨(), fun _ => rfl⟩)
        · intro x y q π₁ π₂ hq
          have htermF : IsTerminal SetCat (F.toFunctor.obj ()) :=
            F.preserves.1 () (fun _ => ⟨(), fun _ => rfl⟩)
          obtain ⟨⟨pt⟩, hpt⟩ := setCat_terminal_unique htermF
          cases x with
          | false =>
            have hq_false : q = false := by
              cases q with
              | false => rfl
              | true => cases π₁ with | up h => cases h <;> contradiction
            subst hq_false
            cases y with
            | false =>
              intro w f g
              refine ⟨f, rfl, ?_, fun v hv _ => hv⟩
              exact congrArg ULift.up (funext fun a => Empty.elim (f.down a))
            | true =>
              intro w f g
              refine ⟨f, rfl, ?_, fun v hv _ => hv⟩
              exact congrArg ULift.up (funext fun a => Empty.elim (f.down a))
          | true =>
            cases y with
            | false =>
              have hq_false : q = false := by
                cases q with
                | false => rfl
                | true => cases π₂ with | up h => cases h <;> contradiction
              subst hq_false
              intro w f g
              refine ⟨g, ?_, rfl, fun v _ hv => hv⟩
              exact congrArg ULift.up (funext fun a => Empty.elim (g.down a))
            | true =>
              have hq_true : q = true := by
                cases q with
                | true => rfl
                | false =>
                  obtain ⟨u, _, _, _⟩ := hq true ⟨Or.inr rfl⟩ ⟨Or.inr rfl⟩
                  cases u with | up h => cases h <;> contradiction
              subst hq_true
              intro w f g
              refine ⟨ULift.up (fun _ => pt), ?_, ?_, ?_⟩
              · exact congrArg ULift.up (funext fun a => hpt pt (f.down a))
              · exact congrArg ULift.up (funext fun a => hpt pt (g.down a))
              · intro v _ _; exact congrArg ULift.up (funext fun a => hpt (v.down a) pt) }
  map := fun {F₁ F₂} α =>
    { app := fun b => match b with
        | false => ULift.up (fun e => e)
        | true => α.app ()
      naturality := fun {a b} h => match a, b with
        | false, false => rfl
        | false, true => by exact congrArg ULift.up (funext fun e => Empty.elim e)
        | true, true => rfl
        | true, false => by cases h with | up h => cases h <;> contradiction }
  map_id := fun _ => by
    apply NatTrans.ext; intro b; cases b <;> rfl
  map_comp := fun _ _ => by
    apply NatTrans.ext; intro b; cases b <;> rfl

private lemma part5_proof :
    ∃ (C0 D0 : Cat.{0}) (_ : HasFiniteProducts C0) (_ : HasFiniteProducts D0)
       (p0 : Functor C0 D0) (hp0 : PreservesFiniteProducts p0)
       (Lan0 : Functor (FunTimes C0 SetCat) (FunTimes D0 SetCat)),
      ¬ Nonempty (CartesianFibration p0) ∧
      Nonempty (Adjunction Lan0 (precompTimes p0 hp0 SetCat)) ∧
      ¬ IsCocartesianFibration Lan0 := by
  refine ⟨C0, D0, hfpC0, hfpD0, p0, hp0, Lan0, ?_, ?_, ?_⟩
  · rintro ⟨cf⟩
    have e := cf.liftIso false () ⟨Or.inl rfl⟩
    cases e.hom with | up h => cases h <;> contradiction
  · refine ⟨{
      unit :=
        { app := fun F =>
            { app := fun _ => ULift.up (fun x => x)
              naturality := fun {x y} f => by
                cases x; cases y; cases f
                exact (F.toFunctor.map_id ()).symm }
          naturality := fun _ => by apply NatTrans.ext; intro u; cases u; rfl }
      counit :=
        { app := fun G =>
            { app := fun b => match b with
                | false => ULift.up (fun e => Empty.elim e)
                | true => ULift.up (fun x => x)
              naturality := fun {a b} h => match a, b with
                | false, false => by exact congrArg ULift.up (funext fun e => Empty.elim e)
                | false, true => by exact congrArg ULift.up (funext fun e => Empty.elim e)
                | true, true => by
                    have hh : h = D0.id true := by cases h; rfl
                    rw [hh]
                    exact G.toFunctor.map_id true
                | true, false => by cases h with | up h => cases h <;> contradiction }
          naturality := fun {G₁ G₂} β => by
            apply NatTrans.ext; intro b; cases b with
            | false => exact congrArg ULift.up (funext fun e => Empty.elim e)
            | true => rfl }
      left_triangle := fun F => by
        apply NatTrans.ext; intro b; cases b with
        | false => exact congrArg ULift.up (funext fun e => Empty.elim e)
        | true => rfl
      right_triangle := fun G => by
        apply NatTrans.ext; intro u; cases u; rfl }⟩
  · intro hcocart
    let F1 : ProdPresFunctor C0 SetCat :=
      { toFunctor :=
          { obj := fun _ => PUnit
            map := fun _ => ULift.up (fun x => x)
            map_id := fun _ => rfl
            map_comp := fun _ _ => rfl }
        preserves :=
          ⟨fun _ _ w => ⟨ULift.up (fun _ => PUnit.unit), fun _ => rfl⟩,
           fun _ _ _ _ _ _ w _ _ => ⟨ULift.up (fun _ => PUnit.unit), rfl, rfl, fun _ _ _ => rfl⟩⟩ }
    let G1 : ProdPresFunctor D0 SetCat :=
      { toFunctor :=
          { obj := fun _ => PUnit
            map := fun _ => ULift.up (fun x => x)
            map_id := fun _ => rfl
            map_comp := fun _ _ => rfl }
        preserves :=
          ⟨fun _ _ w => ⟨ULift.up (fun _ => PUnit.unit), fun _ => rfl⟩,
           fun _ _ _ _ _ _ w _ _ => ⟨ULift.up (fun _ => PUnit.unit), rfl, rfl, fun _ _ _ => rfl⟩⟩ }
    let f : NatTrans (Lan0.obj F1).toFunctor G1.toFunctor :=
      { app := fun b => match b with
          | false => ULift.up (fun e => Empty.elim e)
          | true => ULift.up (fun x => x)
        naturality := fun {a b} h => match a, b with
          | false, false => by exact congrArg ULift.up (funext fun e => Empty.elim e)
          | false, true => by exact congrArg ULift.up (funext fun e => Empty.elim e)
          | true, true => rfl
          | true, false => by cases h with | up h => cases h <;> contradiction }
    obtain ⟨F2, e, _, _, _⟩ := hcocart F1 G1 f
    exact Empty.elim ((e.inv.app false).down PUnit.unit)

end OMA.S_mo_441868

theorem OMA.solution : type_of% @OMA.S_mo_441868.main :=
  ⟨OMA.S_mo_441868.part1_proof,
   OMA.S_mo_441868.part2_proof,
   OMA.S_mo_441868.part3_proof,
   OMA.S_mo_441868.part4_proof,
   OMA.S_mo_441868.part5_proof⟩
