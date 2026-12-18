import OMAStatements.S_mo_187706

open OMA.S_mo_187706

namespace OMA.P_mo_187706

/-! ### Basic `eqToHom` and extensionality helpers -/

lemma eqToHom_refl (C : SmallCat) (a : C.Obj) : eqToHom C (rfl : a = a) = C.id a := rfl

lemma eqToHom_comp (C : SmallCat) {a b c : C.Obj} (h1 : a = b) (h2 : b = c) :
    C.comp (eqToHom C h2) (eqToHom C h1) = eqToHom C (h1.trans h2) := by
  cases h1; cases h2; exact C.id_comp (C.id a)

lemma eqToHom_self (C : SmallCat) {a : C.Obj} (h : a = a) :
    eqToHom C h = C.id a := rfl

lemma comp_eqToHom_refl (C : SmallCat) {a b : C.Obj} (f : C.Hom a b) :
    C.comp f (eqToHom C (rfl : a = a)) = f := C.comp_id f

lemma eqToHom_refl_comp (C : SmallCat) {a b : C.Obj} (f : C.Hom a b) :
    C.comp (eqToHom C (rfl : b = b)) f = f := C.id_comp f

lemma CatFunctor.ext {C D : SmallCat} {F G : CatFunctor C D}
    (ho : ∀ x, F.obj x = G.obj x)
    (hm : ∀ {x y} (f : C.Hom x y), HEq (F.map f) (G.map f)) : F = G := by
  cases F with | mk obj₁ map₁ _ _ =>
  cases G with | mk obj₂ map₂ _ _ =>
  have hobj : obj₁ = obj₂ := funext ho
  subst hobj
  have hmap : @map₁ = @map₂ := by
    funext x y f
    exact eq_of_heq (hm f)
  subst hmap
  rfl

lemma FiberHom.ext {X S : SmallCat} {p : CatFunctor X S} {s : S.Obj}
    {a b : FiberObj p s} {u v : FiberHom p s a b} (h : u.hom = v.hom) : u = v := by
  cases u; cases v; cases h; rfl

lemma StHom.ext {X S : SmallCat} {p : CatFunctor X S} {s : S.Obj}
    {a b : StObj p s} {u v : StHom p s a b} (h : u.hom = v.hom) : u = v := by
  cases u; cases v; cases h; rfl

lemma StHom.heq {X S : SmallCat} {p : CatFunctor X S} {s : S.Obj}
    {a₁ a₂ b₁ b₂ : StObj p s} {u : StHom p s a₁ b₁} {v : StHom p s a₂ b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h : HEq u.hom v.hom) : HEq u v := by
  subst ha; subst hb; exact heq_of_eq (StHom.ext (eq_of_heq h))

/-! ### Part 1: Every fiber of a right fibration is a groupoid -/

lemma fiber_isGroupoid (X S : SmallCat) (rf : RightFib X S) (s : S.Obj) :
    IsGroupoid (FiberCat rf.proj s) := by
  intro a b f
  have hcomp_s : S.comp (rf.proj.map f.hom) (eqToHom S (b.over.trans a.over.symm)) =
      rf.proj.map (X.id b.obj) := by
    rw [f.over_eq, rf.proj.map_id, eqToHom_comp, eqToHom_self]
  let g_hom := rf.cartHom f.hom (X.id b.obj) (eqToHom S (b.over.trans a.over.symm)) hcomp_s
  let g : FiberHom rf.proj s b a := ⟨g_hom, rf.cartMap f.hom (X.id b.obj) _ hcomp_s⟩
  refine ⟨g, ?_, ?_⟩
  · apply FiberHom.ext
    dsimp only [FiberCat]
    apply rf.cartUniq f.hom
    · rw [← X.comp_assoc, rf.cartComp, X.id_comp, X.comp_id]
    · rw [rf.proj.map_comp, g.over_eq, f.over_eq, eqToHom_comp, eqToHom_self, rf.proj.map_id]
  · apply FiberHom.ext
    exact rf.cartComp f.hom (X.id b.obj) _ hcomp_s

/-! ### Part 2: Strict straightening functor & coreflective deformation retract -/

lemma stPullback_id (X S : SmallCat) (p : CatFunctor X S) (s : S.Obj) :
    stPullback p (S.id s) = idFunctor (StCat p s) :=
  CatFunctor.ext
    (fun a => by cases a; exact congrArg (StObj.mk _) (S.comp_id _))
    (fun {a b} _ => StHom.heq
      (by cases a; exact congrArg (StObj.mk _) (S.comp_id _))
      (by cases b; exact congrArg (StObj.mk _) (S.comp_id _))
      HEq.rfl)

lemma stPullback_comp (X S : SmallCat) (p : CatFunctor X S) (s₁ s₂ s₃ : S.Obj)
    (f : S.Hom s₁ s₂) (g : S.Hom s₂ s₃) :
    stPullback p (S.comp g f) = compFunctor (stPullback p f) (stPullback p g) :=
  CatFunctor.ext
    (fun a => by cases a; exact congrArg (StObj.mk _) (S.comp_assoc _ _ _).symm)
    (fun {a b} _ => StHom.heq
      (by cases a; exact congrArg (StObj.mk _) (S.comp_assoc _ _ _).symm)
      (by cases b; exact congrArg (StObj.mk _) (S.comp_assoc _ _ _).symm)
      HEq.rfl)

/-- Right adjoint `R : StCat rf.proj s → FiberCat rf.proj s` via Cartesian lifts. -/
def liftRightAdj {X S : SmallCat} (rf : RightFib X S) (s : S.Obj) :
    CatFunctor (StCat rf.proj s) (FiberCat rf.proj s) where
  obj a := ⟨rf.liftObj a.obj s a.mor, rf.liftOver a.obj s a.mor⟩
  map {a b} u :=
    have hc : S.comp (rf.proj.map (rf.liftHom b.obj s b.mor))
        (eqToHom S ((rf.liftOver a.obj s a.mor).trans (rf.liftOver b.obj s b.mor).symm)) =
        rf.proj.map (X.comp u.hom (rf.liftHom a.obj s a.mor)) := by
      calc S.comp (rf.proj.map (rf.liftHom b.obj s b.mor))
              (eqToHom S ((rf.liftOver a.obj s a.mor).trans (rf.liftOver b.obj s b.mor).symm))
          = S.comp (rf.proj.map (rf.liftHom b.obj s b.mor))
              (S.comp (eqToHom S (rf.liftOver b.obj s b.mor).symm) (eqToHom S (rf.liftOver a.obj s a.mor))) := by
            rw [eqToHom_comp]
        _ = S.comp (S.comp (rf.proj.map (rf.liftHom b.obj s b.mor))
              (eqToHom S (rf.liftOver b.obj s b.mor).symm)) (eqToHom S (rf.liftOver a.obj s a.mor)) :=
            (S.comp_assoc _ _ _).symm
        _ = S.comp b.mor (eqToHom S (rf.liftOver a.obj s a.mor)) := by rw [rf.liftMap]
        _ = S.comp (S.comp (rf.proj.map u.hom) a.mor) (eqToHom S (rf.liftOver a.obj s a.mor)) := by rw [u.comm]
        _ = S.comp (rf.proj.map u.hom) (S.comp a.mor (eqToHom S (rf.liftOver a.obj s a.mor))) := S.comp_assoc _ _ _
        _ = S.comp (rf.proj.map u.hom)
              (S.comp (S.comp (rf.proj.map (rf.liftHom a.obj s a.mor)) (eqToHom S (rf.liftOver a.obj s a.mor).symm))
                (eqToHom S (rf.liftOver a.obj s a.mor))) := by rw [rf.liftMap]
        _ = S.comp (rf.proj.map u.hom) (rf.proj.map (rf.liftHom a.obj s a.mor)) := by
            rw [S.comp_assoc, eqToHom_comp, eqToHom_self, S.comp_id]
        _ = rf.proj.map (X.comp u.hom (rf.liftHom a.obj s a.mor)) := (rf.proj.map_comp _ _).symm
    ⟨rf.cartHom (rf.liftHom b.obj s b.mor) (X.comp u.hom (rf.liftHom a.obj s a.mor)) _ hc,
      rf.cartMap _ _ _ hc⟩
  map_id a := by
    apply FiberHom.ext
    apply rf.cartUniq (rf.liftHom a.obj s a.mor)
    · calc X.comp (rf.liftHom a.obj s a.mor) (rf.cartHom _ _ _ _)
          = X.comp (X.id a.obj) (rf.liftHom a.obj s a.mor) := rf.cartComp _ _ _ _
        _ = rf.liftHom a.obj s a.mor := X.id_comp _
        _ = X.comp (rf.liftHom a.obj s a.mor) (X.id (rf.liftObj a.obj s a.mor)) := (X.comp_id _).symm
    · exact ((rf.cartMap _ _ _ _).trans (eqToHom_self S _)).trans (rf.proj.map_id _).symm
  map_comp {a b c} v u := by
    apply FiberHom.ext
    apply rf.cartUniq (rf.liftHom c.obj s c.mor)
    · symm
      calc X.comp (rf.liftHom c.obj s c.mor) (X.comp (rf.cartHom _ _ _ _) (rf.cartHom _ _ _ _))
          = X.comp (X.comp (rf.liftHom c.obj s c.mor) (rf.cartHom _ _ _ _)) (rf.cartHom _ _ _ _) :=
            (X.comp_assoc _ _ _).symm
        _ = X.comp (X.comp v.hom (rf.liftHom b.obj s b.mor)) (rf.cartHom _ _ _ _) :=
            congrArg (fun k => X.comp k _) (rf.cartComp _ _ _ _)
        _ = X.comp v.hom (X.comp (rf.liftHom b.obj s b.mor) (rf.cartHom _ _ _ _)) :=
            X.comp_assoc _ _ _
        _ = X.comp v.hom (X.comp u.hom (rf.liftHom a.obj s a.mor)) :=
            congrArg (X.comp v.hom) (rf.cartComp _ _ _ _)
        _ = X.comp (X.comp v.hom u.hom) (rf.liftHom a.obj s a.mor) :=
            (X.comp_assoc _ _ _).symm
        _ = X.comp (rf.liftHom c.obj s c.mor) (rf.cartHom _ _ _ _) :=
            (rf.cartComp _ _ _ _).symm
    · calc rf.proj.map (rf.cartHom _ _ _ _)
          = eqToHom S ((rf.liftOver a.obj s a.mor).trans (rf.liftOver c.obj s c.mor).symm) := rf.cartMap _ _ _ _
        _ = S.comp (eqToHom S ((rf.liftOver b.obj s b.mor).trans (rf.liftOver c.obj s c.mor).symm))
              (eqToHom S ((rf.liftOver a.obj s a.mor).trans (rf.liftOver b.obj s b.mor).symm)) := (eqToHom_comp S _ _).symm
        _ = S.comp (rf.proj.map (rf.cartHom _ _ _ _)) (rf.proj.map (rf.cartHom _ _ _ _)) := by
            rw [rf.cartMap, rf.cartMap]
        _ = rf.proj.map (X.comp (rf.cartHom _ _ _ _) (rf.cartHom _ _ _ _)) := (rf.proj.map_comp _ _).symm

def liftUnit {X S : SmallCat} (rf : RightFib X S) (s : S.Obj) :
    NatTrans (idFunctor (FiberCat rf.proj s)) (compFunctor (liftRightAdj rf s) (fiberIncl rf.proj s)) where
  app a :=
    have hc : S.comp (rf.proj.map (rf.liftHom a.obj s (eqToHom S a.over.symm)))
        (eqToHom S (a.over.trans (rf.liftOver a.obj s (eqToHom S a.over.symm)).symm)) =
        rf.proj.map (X.id a.obj) := by
      have h1 := rf.liftMap a.obj s (eqToHom S a.over.symm)
      rw [← eqToHom_comp S a.over (rf.liftOver a.obj s (eqToHom S a.over.symm)).symm,
        ← S.comp_assoc, h1, eqToHom_comp, eqToHom_self, rf.proj.map_id]
    ⟨rf.cartHom (rf.liftHom a.obj s (eqToHom S a.over.symm)) (X.id a.obj) _ hc,
      rf.cartMap _ _ _ hc⟩
  nat {a b} u := by
    rcases a with ⟨xa, ha⟩; rcases b with ⟨xb, hb⟩
    apply FiberHom.ext
    dsimp only [FiberCat, compFunctor, idFunctor, liftRightAdj, fiberIncl]
    apply rf.cartUniq (rf.liftHom xb s (eqToHom S hb.symm))
    · rw [← X.comp_assoc, rf.cartComp, X.comp_assoc, rf.cartComp, X.comp_id,
        ← X.comp_assoc, rf.cartComp, X.id_comp]
    · rw [rf.proj.map_comp, rf.proj.map_comp, rf.cartMap, rf.cartMap, rf.cartMap, u.over_eq,
        eqToHom_comp, eqToHom_comp]

def liftCounit {X S : SmallCat} (rf : RightFib X S) (s : S.Obj) :
    NatTrans (compFunctor (fiberIncl rf.proj s) (liftRightAdj rf s)) (idFunctor (StCat rf.proj s)) where
  app a := ⟨rf.liftHom a.obj s a.mor, rf.liftMap a.obj s a.mor⟩
  nat {a b} u := by
    apply StHom.ext
    exact (rf.cartComp _ _ _ _).symm

def liftAdjunction {X S : SmallCat} (rf : RightFib X S) (s : S.Obj) :
    CatAdjunction (fiberIncl rf.proj s) (liftRightAdj rf s) where
  unit := liftUnit rf s
  counit := liftCounit rf s
  left_triangle a := by
    apply StHom.ext
    exact rf.cartComp _ _ _ _
  right_triangle a := by
    apply FiberHom.ext
    let uh : X.Hom (rf.liftObj a.obj s a.mor)
        (rf.liftObj (rf.liftObj a.obj s a.mor) s (eqToHom S (rf.liftOver a.obj s a.mor).symm)) :=
      ((liftUnit rf s).app ((liftRightAdj rf s).obj a)).hom
    let vh : X.Hom (rf.liftObj (rf.liftObj a.obj s a.mor) s (eqToHom S (rf.liftOver a.obj s a.mor).symm))
        (rf.liftObj a.obj s a.mor) :=
      ((liftRightAdj rf s).map ((liftCounit rf s).app a)).hom
    have hcomp1 : X.comp (rf.liftHom a.obj s a.mor) vh =
        X.comp (rf.liftHom a.obj s a.mor)
          (rf.liftHom (rf.liftObj a.obj s a.mor) s (eqToHom S (rf.liftOver a.obj s a.mor).symm)) :=
      rf.cartComp _ _ _ _
    have hcomp2 : X.comp (rf.liftHom (rf.liftObj a.obj s a.mor) s (eqToHom S (rf.liftOver a.obj s a.mor).symm)) uh =
        X.id (rf.liftObj a.obj s a.mor) :=
      rf.cartComp _ _ _ _
    have hu_eq : rf.proj.map uh = eqToHom S ((rf.liftOver a.obj s a.mor).trans
        (rf.liftOver (rf.liftObj a.obj s a.mor) s (eqToHom S (rf.liftOver a.obj s a.mor).symm)).symm) :=
      ((liftUnit rf s).app ((liftRightAdj rf s).obj a)).over_eq
    have hv_eq : rf.proj.map vh = eqToHom S ((rf.liftOver (rf.liftObj a.obj s a.mor) s
        (eqToHom S (rf.liftOver a.obj s a.mor).symm)).trans (rf.liftOver a.obj s a.mor).symm) :=
      ((liftRightAdj rf s).map ((liftCounit rf s).app a)).over_eq
    apply rf.cartUniq (rf.liftHom a.obj s a.mor)
    · change X.comp (rf.liftHom a.obj s a.mor) (X.comp vh uh) =
        X.comp (rf.liftHom a.obj s a.mor) (X.id (rf.liftObj a.obj s a.mor))
      rw [← X.comp_assoc, hcomp1, X.comp_assoc, hcomp2]
    · change rf.proj.map (X.comp vh uh) = rf.proj.map (X.id (rf.liftObj a.obj s a.mor))
      rw [rf.proj.map_comp, hv_eq, hu_eq, eqToHom_comp, eqToHom_self, rf.proj.map_id]

def liftUnitInv {X S : SmallCat} (rf : RightFib X S) (s : S.Obj) :
    NatTrans (compFunctor (liftRightAdj rf s) (fiberIncl rf.proj s)) (idFunctor (FiberCat rf.proj s)) where
  app a :=
    ⟨rf.liftHom a.obj s (eqToHom S a.over.symm), by
      have h1 := rf.liftMap a.obj s (eqToHom S a.over.symm)
      have h2 := congrArg (fun k => S.comp k (eqToHom S (rf.liftOver a.obj s (eqToHom S a.over.symm)))) h1
      rw [S.comp_assoc, eqToHom_comp, eqToHom_self, S.comp_id, eqToHom_comp] at h2
      exact h2⟩
  nat {a b} u := by
    apply FiberHom.ext
    exact (rf.cartComp _ _ _ _).symm

def liftUnitIso {X S : SmallCat} (rf : RightFib X S) (s : S.Obj) :
    NatIso (idFunctor (FiberCat rf.proj s)) (compFunctor (liftRightAdj rf s) (fiberIncl rf.proj s)) where
  hom := liftUnit rf s
  inv := liftUnitInv rf s
  hom_inv a := by
    apply FiberHom.ext
    let uh : X.Hom a.obj (rf.liftObj a.obj s (eqToHom S a.over.symm)) := ((liftUnit rf s).app a).hom
    let vh : X.Hom (rf.liftObj a.obj s (eqToHom S a.over.symm)) a.obj := ((liftUnitInv rf s).app a).hom
    have hcomp : X.comp (rf.liftHom a.obj s (eqToHom S a.over.symm)) uh = X.id a.obj :=
      rf.cartComp _ _ _ _
    apply rf.cartUniq (rf.liftHom a.obj s (eqToHom S a.over.symm))
    · change X.comp (rf.liftHom a.obj s (eqToHom S a.over.symm)) (X.comp uh vh) =
        X.comp (rf.liftHom a.obj s (eqToHom S a.over.symm)) (X.id (rf.liftObj a.obj s (eqToHom S a.over.symm)))
      rw [← X.comp_assoc, hcomp, X.id_comp, X.comp_id]
      rfl
    · change rf.proj.map (X.comp uh vh) = rf.proj.map (X.id (rf.liftObj a.obj s (eqToHom S a.over.symm)))
      have hu_eq : rf.proj.map uh = eqToHom S (a.over.trans (rf.liftOver a.obj s (eqToHom S a.over.symm)).symm) :=
        ((liftUnit rf s).app a).over_eq
      have hv_eq : rf.proj.map vh = eqToHom S ((rf.liftOver a.obj s (eqToHom S a.over.symm)).trans a.over.symm) :=
        ((liftUnitInv rf s).app a).over_eq
      rw [rf.proj.map_comp, hu_eq, hv_eq, eqToHom_comp, eqToHom_self, rf.proj.map_id]
  inv_hom a := by
    apply FiberHom.ext
    exact rf.cartComp _ _ _ _

/-! ### Part 3: Unstraightening (Category of Elements) -/

def unstRightFib {S : SmallCat} (Phi : Presheaf S) : RightFib (UnStCat Phi) S where
  proj := unstProj Phi
  liftObj x s g := ⟨s, Phi.map g x.elem⟩
  liftOver _ _ _ := rfl
  liftHom _ _ g := ⟨g, rfl⟩
  liftMap _ _ g := S.comp_id g
  cartHom u v h hc := ⟨h, by dsimp only [unstProj] at hc; rw [← v.pres, ← hc, ← u.pres]; exact (Phi.map_comp u.baseHom h _).symm⟩
  cartComp u v h hc := by cases u; cases v; dsimp only [unstProj] at hc; simp only [UnStCat, hc]
  cartMap _ _ _ _ := rfl
  cartUniq _ w₁ w₂ _ hm := by cases w₁; cases w₂; cases hm; rfl

/-! ### Part 4: Non-unique lifting & necessity of right fibration -/

/-- Terminal category `1`. -/
def unitCat : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The groupoid `B(ℤ/2ℤ)` with one object and two automorphisms (`Bool`, `xor`). -/
def bZ2Cat : SmallCat where
  Obj := Unit
  Hom _ _ := Bool
  id _ := false
  comp a b := xor a b
  id_comp a := by cases a <;> rfl
  comp_id a := by cases a <;> rfl
  comp_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

def bZ2RightFib : RightFib bZ2Cat unitCat where
  proj := {
    obj := fun _ => ()
    map := fun _ => ()
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  liftObj _ _ _ := ()
  liftOver _ _ _ := rfl
  liftHom _ _ _ := false
  liftMap _ _ _ := rfl
  cartHom u v _ _ := xor u v
  cartComp u v _ _ := by cases u <;> cases v <;> rfl
  cartMap _ _ _ _ := rfl
  cartUniq u w₁ w₂ h _ := by
    cases u <;> cases w₁ <;> cases w₂ <;> simp_all [bZ2Cat]

/-- Walking arrow category `0 → 1` (`false → true`). -/
def arrowCat : SmallCat where
  Obj := Bool
  Hom a b := PLift (a = false ∨ b = true)
  id a := ⟨by cases a <;> simp⟩
  comp {a b c} g f := ⟨by
    rcases f with ⟨hf⟩; rcases g with ⟨hg⟩
    cases a <;> cases b <;> cases c <;> simp_all⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def inclTrue : CatFunctor unitCat arrowCat where
  obj _ := true
  map _ := ⟨Or.inr rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end OMA.P_mo_187706

theorem OMA.solution : type_of% @OMA.S_mo_187706.main := by
  refine ⟨OMA.P_mo_187706.fiber_isGroupoid, ⟨OMA.P_mo_187706.stPullback_id, OMA.P_mo_187706.stPullback_comp, ?_⟩, ?_, ?_, ?_⟩
  · intro X S rf s
    refine ⟨OMA.P_mo_187706.liftRightAdj rf s,
      ⟨OMA.P_mo_187706.liftAdjunction rf s⟩,
      ⟨OMA.P_mo_187706.liftUnitIso rf s⟩, ?_, ?_⟩
    · intro c
      induction c using Quot.ind with | _ a =>
      exact Quot.sound (r := Pi0Rel (FiberCat rf.proj s)) ⟨(OMA.P_mo_187706.liftUnitInv rf s).app a⟩
    · intro d
      induction d using Quot.ind with | _ a =>
      exact Quot.sound (r := Pi0Rel (StCat rf.proj s)) ⟨(OMA.P_mo_187706.liftCounit rf s).app a⟩
  · intro S Phi
    refine ⟨OMA.P_mo_187706.unstRightFib Phi, rfl, fun s => ?_⟩
    refine ⟨fun a => ⟨⟨s, a⟩, rfl⟩, fun b => b.over ▸ b.obj.elem, fun _ => rfl, fun b => ?_⟩
    rcases b with ⟨⟨sb, eb⟩, hb⟩
    cases hb
    rfl
  · refine ⟨OMA.P_mo_187706.bZ2Cat, OMA.P_mo_187706.unitCat, OMA.P_mo_187706.bZ2RightFib,
      (), (), (), (), (), rfl, rfl, false, true, Bool.false_ne_true, rfl, rfl⟩
  · refine ⟨OMA.P_mo_187706.unitCat, OMA.P_mo_187706.arrowCat, OMA.P_mo_187706.inclTrue, false, ?_, ?_⟩
    · intro f
      cases f.over
    · exact ⟨⟨(), ⟨Or.inl rfl⟩⟩⟩
