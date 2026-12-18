import OMAStatements.S_mo_496014

namespace OMA.S_mo_496014

/-! ### Part 1: Yoneda -/

private lemma part1 (F : FlaggedCat) (a b : F.G.toCat.Obj)
    (h : Nonempty (RepNatIso F.C (F.flag.obj a) (F.flag.obj b))) : WeakIso F a b := by
  rcases h with ⟨e⟩
  refine ⟨{
    toFun := e.invFun (F.flag.obj b) (F.C.id (F.flag.obj b))
    invFun := e.toFun (F.flag.obj a) (F.C.id (F.flag.obj a))
    left_inv := by
      rw [← e.nat_inv, F.C.comp_id, e.left_inv]
    right_inv := by
      rw [← e.nat_to, F.C.comp_id, e.right_inv]
  }⟩

/-! ### Part 2: Weak colimit uniqueness -/

private lemma coconePostcomp_comp {J C : SmallCat} {D : Functor J C} {x y z : C.Obj}
    (g : C.Hom y z) (f : C.Hom x y) (c : Cocone D x) :
    coconePostcomp (C.comp g f) c = coconePostcomp g (coconePostcomp f c) := by
  cases c with
  | mk leg comm =>
    simp only [coconePostcomp]
    congr
    funext j
    exact C.assoc g f (leg j)

private lemma coconePostcomp_id {J C : SmallCat} {D : Functor J C} {x : C.Obj} (c : Cocone D x) :
    coconePostcomp (C.id x) c = c := by
  cases c with
  | mk leg comm =>
    simp only [coconePostcomp]
    congr
    funext j
    exact C.id_comp (leg j)

private lemma part2 (F : FlaggedCat) (J : SmallCat) (D : Functor J F.C) (a b : F.G.toCat.Obj)
    (ha : IsWeakColimit F D a) (hb : IsWeakColimit F D b) : WeakIso F a b := by
  rcases ha with ⟨ca, hca⟩
  rcases hb with ⟨cb, hcb⟩
  rcases hca (F.flag.obj b) with ⟨gab, _, hgab_r⟩
  rcases hca (F.flag.obj a) with ⟨gaa, hgaa_l, _⟩
  rcases hcb (F.flag.obj a) with ⟨gba, _, hgba_r⟩
  rcases hcb (F.flag.obj b) with ⟨gbb, hgbb_l, _⟩
  dsimp only at hgab_r hgaa_l hgba_r hgbb_l
  refine ⟨{
    toFun := gab cb
    invFun := gba ca
    left_inv := by
      have h1 : coconePostcomp (F.C.comp (gba ca) (gab cb)) ca =
                coconePostcomp (F.C.id (F.flag.obj a)) ca := by
        rw [coconePostcomp_comp, hgab_r cb, hgba_r ca, coconePostcomp_id]
      have h2 := congrArg gaa h1
      rw [hgaa_l, hgaa_l] at h2
      exact h2
    right_inv := by
      have h1 : coconePostcomp (F.C.comp (gab cb) (gba ca)) cb =
                coconePostcomp (F.C.id (F.flag.obj b)) cb := by
        rw [coconePostcomp_comp, hgba_r ca, hgab_r cb, coconePostcomp_id]
      have h2 := congrArg gbb h1
      rw [hgbb_l, hgbb_l] at h2
      exact h2
  }⟩

/-! ### Part 3: Exact characterization of strong uniqueness -/

private def constDiagram (C : SmallCat) (x : C.Obj) : Functor terminalCat C where
  obj := fun _ => x
  map := fun _ => C.id x
  map_id := fun _ => rfl
  map_comp := fun _ _ => (C.id_comp (C.id x)).symm

private lemma part3 (F : FlaggedCat) :
    HasStrongUniqueColimits F ↔ (∀ a b : F.G.toCat.Obj, WeakIso F a b → StrongIso F a b) := by
  constructor
  · intro huniq a b hab
    rcases hab with ⟨iso⟩
    let D := constDiagram F.C (F.flag.obj a)
    have ha : IsWeakColimit F D a := by
      refine ⟨⟨fun _ => F.C.id (F.flag.obj a), fun _ => F.C.id_comp _⟩, fun x => ?_⟩
      refine ⟨fun c => c.leg (), fun h => F.C.comp_id h, fun c => ?_⟩
      cases c with
      | mk leg comm =>
        simp only [coconePostcomp]
        congr
        funext u
        cases u
        exact F.C.comp_id (leg ())
    have hb : IsWeakColimit F D b := by
      refine ⟨⟨fun _ => iso.toFun, fun _ => F.C.comp_id _⟩, fun x => ?_⟩
      refine ⟨fun c => F.C.comp (c.leg ()) iso.invFun, fun h => ?_, fun c => ?_⟩
      · simp only [coconePostcomp]
        exact (F.C.assoc h iso.toFun iso.invFun).trans (by rw [iso.right_inv, F.C.comp_id])
      · cases c with
        | mk leg comm =>
          simp only [coconePostcomp]
          congr
          funext u
          cases u
          exact (F.C.assoc (leg ()) iso.invFun iso.toFun).trans
            ((congrArg (F.C.comp (leg ())) iso.left_inv).trans (F.C.comp_id (leg ())))
    exact huniq terminalCat D a b ha hb
  · intro hlift J D a b ha hb
    exact hlift a b (part2 F J D a b ha hb)

/-! ### Part 4: Complete flagged categories -/

private lemma part4 (F : FlaggedCat) (hcomp : IsComplete F) :
    (∀ a b : F.G.toCat.Obj, StrongIso F a b ↔ WeakIso F a b) ∧
    HasStrongUniqueColimits F := by
  have hiff : ∀ a b : F.G.toCat.Obj, StrongIso F a b ↔ WeakIso F a b := by
    intro a b
    constructor
    · rintro ⟨u⟩; exact ⟨flagOnIso F u⟩
    · rintro ⟨iso⟩
      rcases hcomp a b with ⟨g, _, _⟩
      exact ⟨g iso⟩
  exact ⟨hiff, (part3 F).mpr (fun a b h => (hiff a b).mpr h)⟩

/-! ### Part 5: Weak-iso-invariant predicates -/

private lemma part5 (F : FlaggedCat) (P : F.G.toCat.Obj → Prop)
    (hinv : IsWeakIsoInvariant F P)
    (huniq : ∀ a b : F.G.toCat.Obj, P a → P b → StrongIso F a b)
    (a b : F.G.toCat.Obj) (hpa : P a) (hab : WeakIso F a b) : StrongIso F a b :=
  huniq a b hpa ((hinv a b hab).mp hpa)

/-! ### Part 6: Rezk completion via the core groupoid -/

private lemma catIso_ext {C : SmallCat} {x y : C.Obj} {u v : CatIso C x y}
    (h : u.toFun = v.toFun) : u = v := by
  cases u with
  | mk tf ifun li ri =>
    cases v with
    | mk tf' ifun' li' ri' =>
      dsimp at h
      subst h
      have hinv : ifun = ifun' := by
        calc ifun = C.comp ifun (C.id y) := (C.comp_id ifun).symm
          _ = C.comp ifun (C.comp tf ifun') := by rw [ri']
          _ = C.comp (C.comp ifun tf) ifun' := (C.assoc ifun tf ifun').symm
          _ = C.comp (C.id x) ifun' := by rw [li]
          _ = ifun' := C.id_comp ifun'
      subst hinv
      rfl

private def idCatIso (C : SmallCat) (x : C.Obj) : CatIso C x x where
  toFun := C.id x
  invFun := C.id x
  left_inv := C.id_comp (C.id x)
  right_inv := C.id_comp (C.id x)

private def compCatIso {C : SmallCat} {x y z : C.Obj} (g : CatIso C y z) (f : CatIso C x y) :
    CatIso C x z where
  toFun := C.comp g.toFun f.toFun
  invFun := C.comp f.invFun g.invFun
  left_inv := by
    rw [C.assoc, ← C.assoc g.invFun g.toFun f.toFun, g.left_inv, C.id_comp, f.left_inv]
  right_inv := by
    rw [C.assoc, ← C.assoc f.toFun f.invFun g.invFun, f.right_inv, C.id_comp, g.right_inv]

private def symmCatIso {C : SmallCat} {x y : C.Obj} (f : CatIso C x y) : CatIso C y x where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv

private def coreGroupoid (C : SmallCat) : Groupoid where
  toCat := {
    Obj := C.Obj
    Hom := fun x y => CatIso C x y
    id := idCatIso C
    comp := compCatIso
    id_comp := fun f => catIso_ext (C.id_comp f.toFun)
    comp_id := fun f => catIso_ext (C.comp_id f.toFun)
    assoc := fun h g f => catIso_ext (C.assoc h.toFun g.toFun f.toFun)
  }
  inv := symmCatIso
  inv_comp := fun f => catIso_ext f.left_inv
  comp_inv := fun f => catIso_ext f.right_inv

private def rezkCompletion (F : FlaggedCat) : FlaggedCat where
  G := coreGroupoid F.C
  C := F.C
  flag := {
    obj := fun x => x
    map := fun u => u.toFun
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  essSurj := fun d => ⟨d, ⟨idCatIso F.C d⟩⟩

private def rezkMor (F : FlaggedCat) : FlaggedMor F (rezkCompletion F) where
  onG := {
    obj := F.flag.obj
    map := fun u => flagOnIso F u
    map_id := fun x => catIso_ext (F.flag.map_id x)
    map_comp := fun g f => catIso_ext (F.flag.map_comp g f)
  }
  onC := {
    obj := fun x => x
    map := fun f => f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  comm_obj := fun _ => rfl
  comm_map := fun _ => rfl

private lemma part6 (F : FlaggedCat) :
    ∃ (Fhat : FlaggedCat) (M : FlaggedMor F Fhat),
      IsComplete Fhat ∧ IsDKEquiv M ∧
      (∀ a b : Fhat.G.toCat.Obj, StrongIso Fhat a b ↔ WeakIso Fhat a b) ∧
      HasStrongUniqueColimits Fhat := by
  let Fhat := rezkCompletion F
  have hcomp : IsComplete Fhat := by
    intro a b
    refine ⟨fun iso => iso, fun u => catIso_ext rfl, fun iso => catIso_ext rfl⟩
  have hdk : IsDKEquiv (rezkMor F) := by
    refine ⟨fun d => ⟨d, ⟨idCatIso F.C d⟩⟩, fun x y => ⟨fun f => f, fun _ => rfl, fun _ => rfl⟩⟩
  rcases part4 Fhat hcomp with ⟨hiff, huniq⟩
  exact ⟨Fhat, rezkMor F, hcomp, hdk, hiff, huniq⟩

/-! ### Part 7: Non-complete separation benchmark -/

private lemma part7 :
    ¬ IsComplete nonCompleteFlagged ∧
    ¬ HasStrongUniqueColimits nonCompleteFlagged ∧
    IsWeakColimit nonCompleteFlagged (emptyDiagram terminalCat) false ∧
    IsWeakColimit nonCompleteFlagged (emptyDiagram terminalCat) true ∧
    WeakIso nonCompleteFlagged false true ∧
    ¬ StrongIso nonCompleteFlagged false true := by
  have hweak : WeakIso nonCompleteFlagged false true :=
    ⟨⟨(), (), rfl, rfl⟩⟩
  have hnstrong : ¬ StrongIso nonCompleteFlagged false true := by
    rintro ⟨⟨h⟩⟩
    cases h
  have hcolim : ∀ b : Bool, IsWeakColimit nonCompleteFlagged (emptyDiagram terminalCat) b := by
    intro b
    refine ⟨⟨fun j => Empty.elim j, fun u => Empty.elim u⟩, fun x => ?_⟩
    refine ⟨fun _ => (), fun _ => rfl, fun c => ?_⟩
    cases c with
    | mk leg comm =>
      simp only [coconePostcomp]
      congr
  have hnuniq : ¬ HasStrongUniqueColimits nonCompleteFlagged := fun h =>
    hnstrong (h emptyCat (emptyDiagram terminalCat) false true (hcolim false) (hcolim true))
  have hncomp : ¬ IsComplete nonCompleteFlagged := fun h =>
    hnuniq (part4 nonCompleteFlagged h).2
  exact ⟨hncomp, hnuniq, hcolim false, hcolim true, hweak, hnstrong⟩

end OMA.S_mo_496014

theorem OMA.solution : type_of% @OMA.S_mo_496014.main :=
  ⟨OMA.S_mo_496014.part1,
   OMA.S_mo_496014.part2,
   OMA.S_mo_496014.part3,
   OMA.S_mo_496014.part4,
   OMA.S_mo_496014.part5,
   OMA.S_mo_496014.part6,
   OMA.S_mo_496014.part7⟩
