import OMAStatements.S_mo_178998

namespace OMA.S_mo_178998

/-! ## General Simplicial & Nerve Lemmas -/

private lemma nerveSimplex_ext {C : SmallCat} {n : Nat} {σ τ : NerveSimplex C n}
    (hv : ∀ i, σ.vert i = τ.vert i)
    (he : ∀ i j (hij : i.val ≤ j.val), HEq (σ.edge i j hij) (τ.edge i j hij)) :
    σ = τ := by
  cases σ with | mk sv se _ _ =>
  cases τ with | mk tv te _ _ =>
  have h1 : sv = tv := funext hv
  subst h1
  have h2 : se = te := by
    funext i j hij
    exact eq_of_heq (he i j hij)
  subst h2
  rfl

private def htVert {C D : SmallCat} (F G : CatFunctor C D) (x : C.Obj) : Nat → D.Obj
  | 0 => F.obj x
  | _ + 1 => G.obj x

private def htEdge {C D : SmallCat} {F G : CatFunctor C D} (η : NatTrans F G)
    {x y : C.Obj} (f : C.Hom x y) : (a b : Nat) → a ≤ b → D.Hom (htVert F G x a) (htVert F G y b)
  | 0, 0, _ => F.map f
  | 0, _ + 1, _ => D.comp (η.app y) (F.map f)
  | _ + 1, _ + 1, _ => G.map f
  | _ + 1, 0, h => absurd h (by omega)

private lemma htEdge_id {C D : SmallCat} {F G : CatFunctor C D} (η : NatTrans F G)
    (x : C.Obj) (a : Nat) :
    htEdge η (C.id x) a a (Nat.le_refl a) = D.id (htVert F G x a) := by
  cases a with
  | zero => exact F.map_id x
  | succ _ => exact G.map_id x

private lemma htEdge_comp {C D : SmallCat} {F G : CatFunctor C D} (η : NatTrans F G)
    {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y)
    (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    D.comp (htEdge η g b c hbc) (htEdge η f a b hab) =
      htEdge η (C.comp g f) a c (Nat.le_trans hab hbc) := by
  cases a with
  | zero =>
    cases b with
    | zero =>
      cases c with
      | zero => exact (F.map_comp g f).symm
      | succ _ =>
        change D.comp (D.comp (η.app z) (F.map g)) (F.map f) = D.comp (η.app z) (F.map (C.comp g f))
        rw [D.assoc, ← F.map_comp]
    | succ b =>
      cases c with
      | zero => omega
      | succ _ =>
        change D.comp (G.map g) (D.comp (η.app y) (F.map f)) = D.comp (η.app z) (F.map (C.comp g f))
        rw [← D.assoc, η.naturality, D.assoc, ← F.map_comp]
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      cases c with
      | zero => omega
      | succ _ => exact (G.map_comp g f).symm

private def nerveNatTransHomotopy {C D : SmallCat} {F G : CatFunctor C D}
    (η : NatTrans F G) : SimpHomotopy (nerveMap F) (nerveMap G) where
  hom :=
    { app := fun {n} ⟨σ, β⟩ =>
        { vert := fun i => htVert F G (σ.vert i) (β.fn i).val
          edge := fun i j hij => htEdge η (σ.edge i j hij) (β.fn i).val (β.fn j).val (β.monotone i j hij)
          edge_id := fun i => by rw [σ.edge_id, htEdge_id]
          edge_comp := fun i j k hij hjk => by rw [htEdge_comp, σ.edge_comp] }
      natural := fun _ ⟨_, _⟩ => rfl }
  at_zero := fun _ => rfl
  at_one := fun _ => rfl

private lemma nerveMap_comp {C D E : SmallCat} (G : CatFunctor D E) (F : CatFunctor C D) :
    nerveMap (CatFunctor.comp G F) = SimpMap.comp (nerveMap G) (nerveMap F) := rfl

private lemma nerveMap_id (C : SmallCat) :
    nerveMap (CatFunctor.id C) = SimpMap.id (nerve C) := rfl

private def simpHomotopyEquivOfCatEquiv {C D : SmallCat} (e : CatEquiv C D) :
    SimpHomotopyEquiv (nerve C) (nerve D) where
  toFun := nerveMap e.toFun
  invFun := nerveMap e.invFun
  left_inv := nerveNatTransHomotopy e.unitIso.inv
  right_inv := nerveNatTransHomotopy e.counitIso.hom

private def simpHomotopyEquivTransIso {X Y Z : SimpSet}
    (e : SimpHomotopyEquiv X Y)
    (f : SimpMap Y Z) (g : SimpMap Z Y)
    (hfg : ∀ {n} (z : Z.obj n), f.app (g.app z) = z)
    (hgf : ∀ {n} (y : Y.obj n), g.app (f.app y) = y) :
    SimpHomotopyEquiv X Z where
  toFun := SimpMap.comp f e.toFun
  invFun := SimpMap.comp e.invFun g
  left_inv :=
    { hom :=
        { app := fun ⟨x, β⟩ => e.left_inv.hom.app (x, β)
          natural := fun φ ⟨x, β⟩ => e.left_inv.hom.natural φ (x, β) }
      at_zero := fun x => by
        rw [e.left_inv.at_zero]
        change e.invFun.app (e.toFun.app x) = e.invFun.app (g.app (f.app (e.toFun.app x)))
        rw [hgf]
      at_one := fun x => e.left_inv.at_one x }
  right_inv :=
    { hom :=
        { app := fun ⟨z, β⟩ => f.app (e.right_inv.hom.app (g.app z, β))
          natural := fun φ ⟨z, β⟩ => by
            change f.app (e.right_inv.hom.app (g.app (Z.map φ z), Delta1.map φ β)) =
              Z.map φ (f.app (e.right_inv.hom.app (g.app z, β)))
            rw [g.natural]
            exact (congrArg f.app (e.right_inv.hom.natural φ (g.app z, β))).trans (f.natural φ _) }
      at_zero := fun z => congrArg f.app (e.right_inv.at_zero (g.app z))
      at_one := fun z => (congrArg f.app (e.right_inv.at_one (g.app z))).trans (hfg z) }

/-! ## Part 1 & Part 2: Positive Preservation -/

private lemma part1 :
    ∀ (C : Strict2Cat) (I : C.Obj), IsBicatInitial C I → IsInftyInitial C I := by
  intro C I hI X
  rcases hI X with ⟨e⟩
  let f : SimpMap (nerve TerminalCat) Delta0 :=
    { app := fun _ => PUnit.unit
      natural := fun _ _ => rfl }
  let g : SimpMap Delta0 (nerve TerminalCat) :=
    { app := fun _ =>
        { vert := fun _ => PUnit.unit
          edge := fun _ _ _ => PUnit.unit
          edge_id := fun _ => rfl
          edge_comp := fun _ _ _ _ _ => rfl }
      natural := fun _ _ => rfl }
  refine ⟨simpHomotopyEquivTransIso (simpHomotopyEquivOfCatEquiv e) f g ?_ ?_⟩
  · intro n z; cases z; rfl
  · intro n y
    apply nerveSimplex_ext
    · intro i; cases y.vert i; rfl
    · intro i j hij; cases y.edge i j hij; rfl

private lemma part2 :
    ∀ (C : Strict2Cat) (A B P : C.Obj) (π₁ : (C.Hom P A).Obj) (π₂ : (C.Hom P B).Obj),
      IsBicatProduct C A B P π₁ π₂ → IsInftyProduct C A B P := by
  intro C A B P π₁ π₂ hP X
  rcases hP X with ⟨e, _⟩
  let f : SimpMap (nerve (ProdCat (C.Hom X A) (C.Hom X B)))
      (SimpProd (nerve (C.Hom X A)) (nerve (C.Hom X B))) :=
    { app := fun σ =>
        ({ vert := fun i => (σ.vert i).1
           edge := fun i j hij => (σ.edge i j hij).1
           edge_id := fun i => congrArg Prod.fst (σ.edge_id i)
           edge_comp := fun i j k hij hjk => congrArg Prod.fst (σ.edge_comp i j k hij hjk) },
         { vert := fun i => (σ.vert i).2
           edge := fun i j hij => (σ.edge i j hij).2
           edge_id := fun i => congrArg Prod.snd (σ.edge_id i)
           edge_comp := fun i j k hij hjk => congrArg Prod.snd (σ.edge_comp i j k hij hjk) })
      natural := fun _ _ => rfl }
  let g : SimpMap (SimpProd (nerve (C.Hom X A)) (nerve (C.Hom X B)))
      (nerve (ProdCat (C.Hom X A) (C.Hom X B))) :=
    { app := fun ⟨σ₁, σ₂⟩ =>
        { vert := fun i => (σ₁.vert i, σ₂.vert i)
          edge := fun i j hij => (σ₁.edge i j hij, σ₂.edge i j hij)
          edge_id := fun i => by
            simp only [ProdCat, σ₁.edge_id, σ₂.edge_id]
          edge_comp := fun i j k hij hjk => by
            simp only [ProdCat, σ₁.edge_comp, σ₂.edge_comp] }
      natural := fun _ _ => rfl }
  refine ⟨simpHomotopyEquivTransIso (simpHomotopyEquivOfCatEquiv e) f g ?_ ?_⟩
  · intro n ⟨σ₁, σ₂⟩; rfl
  · intro n σ
    apply nerveSimplex_ext
    · intro i; rfl
    · intro i j hij; rfl

/-! ## Part 3: Zhen Lin's Free 2-Cell Counterexample -/

private def EmptyCat : SmallCat where
  Obj := Empty
  Hom := fun x _ => Empty.elim x
  id := fun x => Empty.elim x
  comp := fun {x} => Empty.elim x
  id_comp := fun {x} => Empty.elim x
  comp_id := fun {x} => Empty.elim x
  assoc := fun {w} => Empty.elim w

private def WalkArrowHom : Bool → Bool → Type
  | false, false => PUnit
  | false, true => PUnit
  | true, true => PUnit
  | true, false => Empty

private def WalkArrowCat : SmallCat where
  Obj := Bool
  Hom := WalkArrowHom
  id := fun x => match x with | false => PUnit.unit | true => PUnit.unit
  comp := fun {x y z} g f =>
    match x, y, z, f, g with
    | false, false, false, _, _ => PUnit.unit
    | false, false, true, _, _ => PUnit.unit
    | false, true, true, _, _ => PUnit.unit
    | true, true, true, _, _ => PUnit.unit
    | true, false, _, f, _ => Empty.elim f
    | _, true, false, _, g => Empty.elim g
  id_comp := fun {x y} f => by cases x <;> cases y <;> first | (cases f; rfl) | exact Empty.elim f
  comp_id := fun {x y} f => by cases x <;> cases y <;> first | (cases f; rfl) | exact Empty.elim f
  assoc := fun {w x y z} h g f => by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h

private def free2CellCat : Strict2Cat where
  Obj := Bool
  Hom := fun x y =>
    match x, y with
    | false, false => TerminalCat
    | false, true => WalkArrowCat
    | true, true => TerminalCat
    | true, false => EmptyCat
  id1 := fun x => match x with | false => PUnit.unit | true => PUnit.unit
  hcompObj := fun {x y z} g f =>
    match x, y, z, f, g with
    | false, false, false, _, _ => PUnit.unit
    | false, false, true, _, g => g
    | false, true, true, f, _ => f
    | true, true, true, _, _ => PUnit.unit
    | true, false, _, f, _ => Empty.elim f
    | _, true, false, _, g => Empty.elim g
  hcompMap := fun {x y z} {g₁ g₂} {f₁ f₂} β α =>
    match x, y, z, f₁, f₂, g₁, g₂, α, β with
    | false, false, false, _, _, _, _, _, _ => PUnit.unit
    | false, false, true, _, _, _, _, _, β => β
    | false, true, true, _, _, _, _, α, _ => α
    | true, true, true, _, _, _, _, _, _ => PUnit.unit
    | true, false, _, f₁, _, _, _, _, _ => Empty.elim f₁
    | _, true, false, _, _, g₁, _, _, _ => Empty.elim g₁
  hcomp_id := fun {x y z} g f => by
    cases x <;> cases y <;> cases z <;> first | rfl | exact Empty.elim f | exact Empty.elim g
  hcomp_comp := fun {x y z} {g₁ g₂ g₃} {f₁ f₂ f₃} β₂ β₁ α₂ α₁ => by
    cases x <;> cases y <;> cases z <;> first | rfl | exact Empty.elim f₁ | exact Empty.elim g₁
  id1_hcompObj := fun {x y} f => by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  hcompObj_id1 := fun {x y} f => by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  hcompObj_assoc := fun {w x y z} h g f => by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h

private lemma walkArrow_contractible : IsSimpContractible (nerve WalkArrowCat) := by
  let toF : CatFunctor WalkArrowCat TerminalCat :=
    { obj := fun _ => PUnit.unit
      map := fun _ => PUnit.unit
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let invF : CatFunctor TerminalCat WalkArrowCat :=
    { obj := fun _ => false
      map := fun _ => PUnit.unit
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let η : NatTrans (CatFunctor.comp invF toF) (CatFunctor.id WalkArrowCat) :=
    { app := fun x => match x with | false => PUnit.unit | true => PUnit.unit
      naturality := fun {x y} f => by
        cases x <;> cases y <;> first | rfl | exact Empty.elim f }
  let f : SimpMap (nerve TerminalCat) Delta0 :=
    { app := fun _ => PUnit.unit
      natural := fun _ _ => rfl }
  let g : SimpMap Delta0 (nerve TerminalCat) :=
    { app := fun _ =>
        { vert := fun _ => PUnit.unit
          edge := fun _ _ _ => PUnit.unit
          edge_id := fun _ => rfl
          edge_comp := fun _ _ _ _ _ => rfl }
      natural := fun _ _ => rfl }
  let e : SimpHomotopyEquiv (nerve WalkArrowCat) (nerve TerminalCat) :=
    { toFun := nerveMap toF
      invFun := nerveMap invF
      left_inv := nerveNatTransHomotopy η
      right_inv :=
        { hom :=
            { app := fun ⟨σ, _⟩ => σ
              natural := fun _ _ => rfl }
          at_zero := fun σ => by
            apply nerveSimplex_ext
            · intro i; cases σ.vert i; rfl
            · intro i j hij; cases σ.edge i j hij; rfl
          at_one := fun _ => rfl } }
  refine ⟨simpHomotopyEquivTransIso e f g ?_ ?_⟩
  · intro n z; cases z; rfl
  · intro n y
    apply nerveSimplex_ext
    · intro i; cases y.vert i; rfl
    · intro i j hij; cases y.edge i j hij; rfl

private lemma part3 :
    ∃ (C : Strict2Cat),
      ¬ IsTwoOneCat C ∧
      (∃ I : C.Obj, IsInftyInitial C I) ∧
      (∀ I : C.Obj, ¬ IsBicatInitial C I) := by
  refine ⟨free2CellCat, ?_, ?_, ?_⟩
  · intro h21
    rcases h21 (x := false) (y := true) (f := false) (g := true) PUnit.unit with ⟨iso⟩
    exact Empty.elim iso.inv
  · refine ⟨false, fun X => ?_⟩
    cases X
    · refine ⟨{
        toFun := { app := fun _ => PUnit.unit, natural := fun _ _ => rfl }
        invFun :=
          { app := fun _ =>
              { vert := fun _ => PUnit.unit
                edge := fun _ _ _ => PUnit.unit
                edge_id := fun _ => rfl
                edge_comp := fun _ _ _ _ _ => rfl }
            natural := fun _ _ => rfl }
        left_inv :=
          { hom := { app := fun ⟨σ, _⟩ => σ, natural := fun _ _ => rfl }
            at_zero := fun σ => by
              apply nerveSimplex_ext
              · intro i; cases σ.vert i; rfl
              · intro i j hij; cases σ.edge i j hij; rfl
            at_one := fun _ => rfl }
        right_inv :=
          { hom := { app := fun _ => PUnit.unit, natural := fun _ _ => rfl }
            at_zero := fun z => by cases z; rfl
            at_one := fun z => by cases z; rfl } }⟩
    · exact walkArrow_contractible
  · intro I hI
    cases I
    · rcases hI true with ⟨e⟩
      have h1 : WalkArrowCat.Hom (e.invFun.obj (e.toFun.obj true)) false :=
        WalkArrowCat.comp (e.unitIso.inv.app false)
          (e.invFun.map (TerminalCat.id PUnit.unit :
            TerminalCat.Hom (e.toFun.obj true) (e.toFun.obj false)))
      have h2 : WalkArrowCat.Hom true false :=
        WalkArrowCat.comp h1 (e.unitIso.hom.app true)
      exact Empty.elim h2
    · rcases hI false with ⟨e⟩
      exact Empty.elim (e.invFun.obj PUnit.unit)

/-! ## Part 4: Failure of Preservation for Bicategorical Pseudo-Equalizers -/

private inductive Obj3
  | E | A | B

private def counterex2Cat : Strict2Cat where
  Obj := Obj3
  Hom := fun x y =>
    match x, y with
    | .E, .E => TerminalCat
    | .E, .A => TerminalCat
    | .E, .B => TerminalCat
    | .A, .A => TerminalCat
    | .A, .B => WalkArrowCat
    | .B, .B => TerminalCat
    | _, _ => EmptyCat
  id1 := fun x => match x with | .E => PUnit.unit | .A => PUnit.unit | .B => PUnit.unit
  hcompObj := fun {x y z} g f =>
    match x, y, z, f, g with
    | .E, .E, .E, _, _ => PUnit.unit
    | .E, .E, .A, _, _ => PUnit.unit
    | .E, .E, .B, _, _ => PUnit.unit
    | .E, .A, .A, _, _ => PUnit.unit
    | .E, .A, .B, _, _ => PUnit.unit
    | .E, .B, .B, _, _ => PUnit.unit
    | .A, .A, .A, _, _ => PUnit.unit
    | .A, .A, .B, _, g => g
    | .A, .B, .B, f, _ => f
    | .B, .B, .B, _, _ => PUnit.unit
    | .A, .E, _, f, _ => Empty.elim f
    | .B, .E, _, f, _ => Empty.elim f
    | .B, .A, _, f, _ => Empty.elim f
    | _, .A, .E, _, g => Empty.elim g
    | _, .B, .E, _, g => Empty.elim g
    | _, .B, .A, _, g => Empty.elim g
  hcompMap := fun {x y z} {g₁ g₂} {f₁ f₂} β α =>
    match x, y, z, f₁, f₂, g₁, g₂, α, β with
    | .E, .E, .E, _, _, _, _, _, _ => PUnit.unit
    | .E, .E, .A, _, _, _, _, _, _ => PUnit.unit
    | .E, .E, .B, _, _, _, _, _, _ => PUnit.unit
    | .E, .A, .A, _, _, _, _, _, _ => PUnit.unit
    | .E, .A, .B, _, _, _, _, _, _ => PUnit.unit
    | .E, .B, .B, _, _, _, _, _, _ => PUnit.unit
    | .A, .A, .A, _, _, _, _, _, _ => PUnit.unit
    | .A, .A, .B, _, _, _, _, _, β => β
    | .A, .B, .B, _, _, _, _, α, _ => α
    | .B, .B, .B, _, _, _, _, _, _ => PUnit.unit
    | .A, .E, _, f₁, _, _, _, _, _ => Empty.elim f₁
    | .B, .E, _, f₁, _, _, _, _, _ => Empty.elim f₁
    | .B, .A, _, f₁, _, _, _, _, _ => Empty.elim f₁
    | _, .A, .E, _, _, g₁, _, _, _ => Empty.elim g₁
    | _, .B, .E, _, _, g₁, _, _, _ => Empty.elim g₁
    | _, .B, .A, _, _, g₁, _, _, _ => Empty.elim g₁
  hcomp_id := fun {x y z} g f => by
    cases x <;> cases y <;> cases z <;> first | rfl | exact Empty.elim f | exact Empty.elim g
  hcomp_comp := fun {x y z} {g₁ g₂ g₃} {f₁ f₂ f₃} β₂ β₁ α₂ α₁ => by
    cases x <;> cases y <;> cases z <;> first | rfl | exact Empty.elim f₁ | exact Empty.elim g₁
  id1_hcompObj := fun {x y} f => by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  hcompObj_id1 := fun {x y} f => by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  hcompObj_assoc := fun {w x y z} h g f => by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h

private lemma part4 :
    ∃ (C : Strict2Cat) (A B E : C.Obj) (f g : (C.Hom A B).Obj),
      ¬ IsTwoOneCat C ∧
      IsBicatPseudoEqualizer C f g E ∧
      ¬ IsInftyEqualizer C f g E := by
  refine ⟨counterex2Cat, .A, .B, .E, false, true, ?_, ?_, ?_⟩
  · intro h21
    rcases h21 (x := Obj3.A) (y := Obj3.B) (f := false) (g := true) PUnit.unit with ⟨iso⟩
    exact Empty.elim iso.inv
  · intro X
    cases X
    · -- X = E: both Hom E E and PseudoEqCat E are terminal
      let cone0 : PseudoEqObj counterex2Cat Obj3.E (A := Obj3.A) (B := Obj3.B) false true :=
        { mor := PUnit.unit
          iso := { hom := PUnit.unit, inv := PUnit.unit, hom_inv := rfl, inv_hom := rfl } }
      refine ⟨{
        toFun :=
          { obj := fun _ => cone0
            map := fun _ => { cell := PUnit.unit, comm := rfl }
            map_id := fun _ => rfl
            map_comp := fun _ _ => rfl }
        invFun :=
          { obj := fun _ => PUnit.unit
            map := fun _ => PUnit.unit
            map_id := fun _ => rfl
            map_comp := fun _ _ => rfl }
        unitIso :=
          { hom := ⟨fun _ => PUnit.unit, fun _ => rfl⟩
            inv := ⟨fun _ => PUnit.unit, fun _ => rfl⟩
            hom_inv := fun _ => rfl
            inv_hom := fun _ => rfl }
        counitIso :=
          { hom := ⟨fun _ => { cell := PUnit.unit, comm := rfl }, fun _ => rfl⟩
            inv := ⟨fun _ => { cell := PUnit.unit, comm := rfl }, fun _ => rfl⟩
            hom_inv := fun _ => rfl
            inv_hom := fun _ => rfl } }⟩
    · -- X = A: both Hom A E and PseudoEqCat A are empty
      have hempty : PseudoEqObj counterex2Cat Obj3.A (A := Obj3.A) (B := Obj3.B) false true → Empty :=
        fun p => p.iso.inv
      refine ⟨{
        toFun :=
          { obj := fun x => Empty.elim x
            map := fun {x} => Empty.elim x
            map_id := fun x => Empty.elim x
            map_comp := fun {x} => Empty.elim x }
        invFun :=
          { obj := hempty
            map := fun {p} => Empty.elim (hempty p)
            map_id := fun p => Empty.elim (hempty p)
            map_comp := fun {p} => Empty.elim (hempty p) }
        unitIso :=
          { hom := ⟨fun x => Empty.elim x, fun {x} => Empty.elim x⟩
            inv := ⟨fun x => Empty.elim x, fun {x} => Empty.elim x⟩
            hom_inv := fun x => Empty.elim x
            inv_hom := fun x => Empty.elim x }
        counitIso :=
          { hom := ⟨fun p => Empty.elim (hempty p), fun {p} => Empty.elim (hempty p)⟩
            inv := ⟨fun p => Empty.elim (hempty p), fun {p} => Empty.elim (hempty p)⟩
            hom_inv := fun p => Empty.elim (hempty p)
            inv_hom := fun p => Empty.elim (hempty p) } }⟩
    · -- X = B: both Hom B E and PseudoEqCat B are empty
      have hempty : PseudoEqObj counterex2Cat Obj3.B (A := Obj3.A) (B := Obj3.B) false true → Empty :=
        fun p => p.mor
      refine ⟨{
        toFun :=
          { obj := fun x => Empty.elim x
            map := fun {x} => Empty.elim x
            map_id := fun x => Empty.elim x
            map_comp := fun {x} => Empty.elim x }
        invFun :=
          { obj := hempty
            map := fun {p} => Empty.elim (hempty p)
            map_id := fun p => Empty.elim (hempty p)
            map_comp := fun {p} => Empty.elim (hempty p) }
        unitIso :=
          { hom := ⟨fun x => Empty.elim x, fun {x} => Empty.elim x⟩
            inv := ⟨fun x => Empty.elim x, fun {x} => Empty.elim x⟩
            hom_inv := fun x => Empty.elim x
            inv_hom := fun x => Empty.elim x }
        counitIso :=
          { hom := ⟨fun p => Empty.elim (hempty p), fun {p} => Empty.elim (hempty p)⟩
            inv := ⟨fun p => Empty.elim (hempty p), fun {p} => Empty.elim (hempty p)⟩
            hom_inv := fun p => Empty.elim (hempty p)
            inv_hom := fun p => Empty.elim (hempty p) } }⟩
  · intro hEq
    rcases hEq Obj3.A with ⟨e⟩
    let η_fg : NatTrans
        (postcompFunctor counterex2Cat Obj3.A (A := Obj3.A) (B := Obj3.B) false)
        (postcompFunctor counterex2Cat Obj3.A (A := Obj3.A) (B := Obj3.B) true) :=
      { app := fun _ => PUnit.unit
        naturality := fun _ => rfl }
    let H_fg := nerveNatTransHomotopy η_fg
    let base0 : NerveSimplex (counterex2Cat.Hom Obj3.A Obj3.A) 0 :=
      { vert := fun _ => PUnit.unit
        edge := fun _ _ _ => PUnit.unit
        edge_id := fun _ => rfl
        edge_comp := fun _ _ _ _ _ => rfl }
    let σ0 : HoEqSimplex
        (nerveMap (postcompFunctor counterex2Cat Obj3.A (A := Obj3.A) (B := Obj3.B) false))
        (nerveMap (postcompFunctor counterex2Cat Obj3.A (A := Obj3.A) (B := Obj3.B) true)) 0 :=
      { base := base0
        path := fun α β => H_fg.hom.app ((nerve (counterex2Cat.Hom Obj3.A Obj3.A)).map α base0, β)
        path_nat := fun u α β => H_fg.hom.natural u ((nerve _).map α base0, β)
        path_zero := fun α => H_fg.at_zero ((nerve _).map α base0)
        path_one := fun α => H_fg.at_one ((nerve _).map α base0) }
    exact Empty.elim ((e.invFun.app σ0).vert ⟨0, by omega⟩)

end OMA.S_mo_178998

theorem OMA.solution : type_of% @OMA.S_mo_178998.main :=
  ⟨OMA.S_mo_178998.part1, OMA.S_mo_178998.part2, OMA.S_mo_178998.part3, OMA.S_mo_178998.part4⟩
