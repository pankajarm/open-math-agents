import OMAStatements.S_mo_429229
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_429229

namespace OMA.P429229

/-- Zero-like objects. -/
def ZL (C : StableCat) (Z : C.Ob) : Prop :=
  C.id Z = C.comp (C.fromZero Z) (C.toZero Z)

theorem zl_zero (C : StableCat) : ZL C C.zero := by
  unfold ZL
  rw [C.fromZero_unique (C.id C.zero), C.fromZero_unique (C.comp _ _)]

theorem zl_out (C : StableCat) {Z Y : C.Ob} (h : ZL C Z) (f : C.Hom Z Y) :
    f = C.comp (C.fromZero Y) (C.toZero Z) := by
  rw [← C.comp_id f, h, C.comp_assoc, C.fromZero_unique (C.comp f _)]

theorem zl_in (C : StableCat) {Z Y : C.Ob} (h : ZL C Z) (f : C.Hom Y Z) :
    f = C.comp (C.fromZero Z) (C.toZero Y) := by
  rw [← C.id_comp f, h, ← C.comp_assoc, C.toZero_unique (C.comp _ f)]

theorem zl_retract (C : StableCat) {Z Y : C.Ob} (h : ZL C Z) (u : C.Hom Y Z) (v : C.Hom Z Y)
    (huv : C.comp v u = C.id Y) : ZL C Y := by
  unfold ZL
  rw [← huv, zl_out C h v, ← C.comp_assoc, C.toZero_unique (C.comp _ u)]

theorem exact_zl (C : StableCat) {Z1 B Z2 : C.Ob} {f : C.Hom Z1 B} {g : C.Hom B Z2}
    (h : C.ExactSeq f g) (h1 : ZL C Z1) (h2 : ZL C Z2) : ZL C B := by
  have := C.exact_iso (f' := C.fromZero B) (g' := C.toZero B)
    (C.toZero Z1) (C.fromZero Z1) (C.id B) (C.id B) (C.toZero Z2) (C.fromZero Z2)
    h1.symm (by rw [C.toZero_unique (C.comp _ _), C.toZero_unique (C.id C.zero)])
    (C.id_comp _) (C.id_comp _)
    h2.symm (by rw [C.toZero_unique (C.comp _ _), C.toZero_unique (C.id C.zero)])
    (by rw [C.id_comp]; exact zl_out C h1 f)
    (by rw [C.toZero_unique (C.comp _ g), C.toZero_unique (C.comp _ (C.id B))]) h
  exact (C.exact_zero_zero this).symm

theorem exact_left_iso (C : StableCat) {Z1 B Y : C.Ob} {f : C.Hom Z1 B} {g : C.Hom B Y}
    (h : C.ExactSeq f g) (h1 : ZL C Z1) :
    ∃ v : C.Hom Y B, C.comp v g = C.id B ∧ C.comp g v = C.id Y := by
  have := C.exact_iso (f' := C.fromZero B) (g' := g)
    (C.toZero Z1) (C.fromZero Z1) (C.id B) (C.id B) (C.id Y) (C.id Y)
    h1.symm (by rw [C.toZero_unique (C.comp _ _), C.toZero_unique (C.id C.zero)])
    (C.id_comp _) (C.id_comp _) (C.id_comp _) (C.id_comp _)
    (by rw [C.id_comp]; exact zl_out C h1 f)
    (by rw [C.id_comp, C.comp_id]) h
  exact C.exact_zero_left this

theorem exact_right_iso (C : StableCat) {X B Z2 : C.Ob} {f : C.Hom X B} {g : C.Hom B Z2}
    (h : C.ExactSeq f g) (h2 : ZL C Z2) :
    ∃ v : C.Hom B X, C.comp v f = C.id X ∧ C.comp f v = C.id B := by
  have := C.exact_iso (f' := f) (g' := C.toZero B)
    (C.id X) (C.id X) (C.id B) (C.id B) (C.toZero Z2) (C.fromZero Z2)
    (C.id_comp _) (C.id_comp _) (C.id_comp _) (C.id_comp _)
    h2.symm (by rw [C.toZero_unique (C.comp _ _), C.toZero_unique (C.id C.zero)])
    (by rw [C.id_comp, C.comp_id])
    (by rw [C.toZero_unique (C.comp _ g), C.toZero_unique (C.comp _ (C.id B))]) h
  exact C.exact_zero_right this

theorem arr_ext {D : StableCat} {X Y : ArrowObj D} {f g : ArrowHom D X Y}
    (h1 : f.hsrc = g.hsrc) (h2 : f.htgt = g.htgt) : f = g := by
  cases f; cases g; dsimp only at h1 h2; subst h1; subst h2; rfl

theorem pb_ext {A B E : StableCat} {F : ExactFunctor A B} {G : ExactFunctor E B}
    {X Y : PullbackObj F G} {f g : PullbackHom X Y}
    (h1 : f.fst = g.fst) (h2 : f.snd = g.snd) : f = g := by
  cases f; cases g; dsimp only at h1 h2; subst h1; subst h2; rfl

/-! Arrow category functors -/

def srcF (D : StableCat) : ExactFunctor (ArrowCat D) D where
  obj := fun X => ArrowObj.src X
  map := fun f => ArrowHom.hsrc f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  presZero := ⟨D.id D.zero, D.id D.zero, D.id_comp _, D.id_comp _⟩
  presShift := fun X => ⟨D.id _, D.id _, D.id_comp _, D.id_comp _⟩
  presShift_nat := fun _ => (D.id_comp _).trans (D.comp_id _).symm
  presUnshift := fun X => ⟨D.id _, D.id _, D.id_comp _, D.id_comp _⟩
  presUnshift_nat := fun _ => (D.id_comp _).trans (D.comp_id _).symm
  presSU := fun X => by
    show D.comp (D.suHom _) (D.comp (D.shiftMap (D.id _)) (D.id _)) = D.suHom _
    rw [D.shiftMap_id, D.id_comp, D.comp_id]
  presUS := fun X => by
    show D.comp (D.usHom _) (D.comp (D.unshiftMap (D.id _)) (D.id _)) = D.usHom _
    rw [D.unshiftMap_id, D.id_comp, D.comp_id]
  map_exact := fun h => h.1

def tgtF (D : StableCat) : ExactFunctor (ArrowCat D) D where
  obj := fun X => ArrowObj.tgt X
  map := fun f => ArrowHom.htgt f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  presZero := ⟨D.id D.zero, D.id D.zero, D.id_comp _, D.id_comp _⟩
  presShift := fun X => ⟨D.id _, D.id _, D.id_comp _, D.id_comp _⟩
  presShift_nat := fun _ => (D.id_comp _).trans (D.comp_id _).symm
  presUnshift := fun X => ⟨D.id _, D.id _, D.id_comp _, D.id_comp _⟩
  presUnshift_nat := fun _ => (D.id_comp _).trans (D.comp_id _).symm
  presSU := fun X => by
    show D.comp (D.suHom _) (D.comp (D.shiftMap (D.id _)) (D.id _)) = D.suHom _
    rw [D.shiftMap_id, D.id_comp, D.comp_id]
  presUS := fun X => by
    show D.comp (D.usHom _) (D.comp (D.unshiftMap (D.id _)) (D.id _)) = D.usHom _
    rw [D.unshiftMap_id, D.id_comp, D.comp_id]
  map_exact := fun h => h.2

def adjI2 (D : StableCat) : Adjunction (arrowI2 D) (tgtF D) where
  unit := fun V => D.id V
  counit := fun X => (⟨D.fromZero (ArrowObj.src X), D.id (ArrowObj.tgt X), by
      rw [D.fromZero_unique (D.comp _ _), D.fromZero_unique (D.comp _ _)]⟩ :
      ArrowHom D ⟨D.zero, ArrowObj.tgt X, D.fromZero _⟩ X)
  unit_nat := fun _ => (D.comp_id _).trans (D.id_comp _).symm
  counit_nat := fun g => arr_ext
    (by
      show D.comp (ArrowHom.hsrc g) (D.fromZero _) = D.comp (D.fromZero _) (D.id D.zero)
      rw [D.fromZero_unique (D.comp _ _), D.fromZero_unique (D.comp _ (D.id D.zero))])
    (by
      show D.comp (ArrowHom.htgt g) (D.id _) = D.comp (D.id _) (ArrowHom.htgt g)
      rw [D.id_comp, D.comp_id])
  triangle_left := fun V => arr_ext
    (by
      show D.comp (D.fromZero D.zero) (D.id D.zero) = D.id D.zero
      rw [D.fromZero_unique (D.comp _ _), D.fromZero_unique (D.id D.zero)])
    (D.id_comp _)
  triangle_right := fun X => D.id_comp _

def adjJ1 (D : StableCat) : Adjunction (srcF D) (arrowJ1 D) where
  unit := fun X => (⟨D.id (ArrowObj.src X), D.toZero (ArrowObj.tgt X), by
      rw [D.toZero_unique (D.comp _ _), D.toZero_unique (D.comp _ _)]⟩ :
      ArrowHom D X ⟨ArrowObj.src X, D.zero, D.toZero _⟩)
  counit := fun V => D.id V
  unit_nat := fun g => arr_ext
    (by
      show D.comp (ArrowHom.hsrc g) (D.id _) = D.comp (D.id _) (ArrowHom.hsrc g)
      rw [D.id_comp, D.comp_id])
    (by
      show D.comp (D.id D.zero) (D.toZero _) = D.comp (D.toZero _) (ArrowHom.htgt g)
      rw [D.toZero_unique (D.comp _ _), D.toZero_unique (D.comp (D.toZero _) _)])
  counit_nat := fun _ => (D.comp_id _).trans (D.id_comp _).symm
  triangle_left := fun X => D.id_comp _
  triangle_right := fun V => arr_ext (D.id_comp _)
    (by
      show D.comp (D.id D.zero) (D.toZero D.zero) = D.id D.zero
      rw [D.toZero_unique (D.comp _ _), D.toZero_unique (D.id D.zero)])

def adjDiag (D : StableCat) : Adjunction (arrowDiag D) (srcF D) where
  unit := fun V => D.id V
  counit := fun X => (⟨D.id (ArrowObj.src X), ArrowObj.arr X, rfl⟩ :
      ArrowHom D ⟨ArrowObj.src X, ArrowObj.src X, D.id _⟩ X)
  unit_nat := fun _ => (D.comp_id _).trans (D.id_comp _).symm
  counit_nat := fun g => arr_ext
    (by
      show D.comp (ArrowHom.hsrc g) (D.id _) = D.comp (D.id _) (ArrowHom.hsrc g)
      rw [D.id_comp, D.comp_id])
    (ArrowHom.comm g).symm
  triangle_left := fun V => arr_ext (D.id_comp _) (D.id_comp _)
  triangle_right := fun X => D.id_comp _

theorem ff_I2 (D : StableCat) : IsFullyFaithful (arrowI2 D) := by
  intro X Y
  refine ⟨fun f1 f2 h => congrArg ArrowHom.htgt h, fun g => ⟨ArrowHom.htgt g, arr_ext ?_ rfl⟩⟩
  show D.id D.zero = ArrowHom.hsrc g
  rw [D.fromZero_unique (D.id D.zero), D.fromZero_unique (ArrowHom.hsrc g)]; rfl

theorem ff_J1 (D : StableCat) : IsFullyFaithful (arrowJ1 D) := by
  intro X Y
  refine ⟨fun f1 f2 h => congrArg ArrowHom.hsrc h, fun g => ⟨ArrowHom.hsrc g, arr_ext rfl ?_⟩⟩
  show D.id D.zero = ArrowHom.htgt g
  rw [D.toZero_unique (D.id D.zero), D.toZero_unique (ArrowHom.htgt g)]; rfl

theorem ff_Diag (D : StableCat) : IsFullyFaithful (arrowDiag D) := by
  intro X Y
  refine ⟨fun f1 f2 h => congrArg ArrowHom.hsrc h, fun g => ⟨ArrowHom.hsrc g, arr_ext rfl ?_⟩⟩
  exact (D.id_comp _).symm.trans ((ArrowHom.comm g).trans (D.comp_id _))

theorem subseq_arrow (D : StableCat) : IsSubtractionSeq (arrowI2 D) (arrowJ1 D) := by
  refine ⟨ff_I2 D, ff_J1 D, tgtF D, srcF D, adjI2 D, adjJ1 D, ?_, ?_⟩
  · intro a c f
    apply arr_ext
    · show ArrowHom.hsrc f = D.comp (D.fromZero c) (D.toZero D.zero)
      rw [D.fromZero_unique (ArrowHom.hsrc f), D.fromZero_unique (D.comp _ _)]; rfl
    · show ArrowHom.htgt f = D.comp (D.fromZero D.zero) (D.toZero a)
      rw [D.toZero_unique (ArrowHom.htgt f), D.toZero_unique (D.comp _ _)]; rfl
  · intro b
    exact ⟨D.exact_zero_id _, D.exact_id_zero _⟩

theorem part6 (D : StableCat) :
    IsCofibration (arrowI2 D) ∧ IsFibration (arrowJ1 D) ∧ IsCofibration (arrowDiag D) ∧
      IsSubtractionSeq (arrowI2 D) (arrowJ1 D) :=
  ⟨⟨ff_I2 D, tgtF D, ⟨adjI2 D⟩⟩, ⟨ff_J1 D, srcF D, ⟨adjJ1 D⟩⟩, ⟨ff_Diag D, srcF D, ⟨adjDiag D⟩⟩,
    subseq_arrow D⟩

end OMA.P429229

namespace OMA.P429229

theorem equiv_zero_of_zl (P : StableCat) (h : ∀ X : P.Ob, ZL P X) :
    IsEquiv (zeroFunctor P ZeroCat) := by
  refine ⟨zeroFunctor ZeroCat P, ⟨⟨fun X => ⟨P.fromZero X, P.toZero X, ?_, (h X).symm⟩, ?_⟩⟩,
    ⟨⟨fun _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩, fun _ => rfl⟩⟩⟩
  · show P.comp (P.toZero X) (P.fromZero X) = P.id P.zero
    rw [P.toZero_unique (P.comp _ _), P.toZero_unique (P.id P.zero)]
  · intro X Y f
    show P.comp (P.fromZero Y) (P.id P.zero) = P.comp f (P.fromZero X)
    rw [P.fromZero_unique (P.comp _ _), P.fromZero_unique (P.comp f _)]

theorem pb_zl {A B E : StableCat} (F : ExactFunctor A B) (G : ExactFunctor E B)
    (X : PullbackObj F G) (h1 : ZL A X.fst) (h2 : ZL E X.snd) : ZL (IsoPullback F G) X :=
  pb_ext h1 h2

theorem zl_pbI2 (D : StableCat) (X : PullbackObj (arrowI2 D) (arrowDiag D)) :
    ZL D X.snd ∧ ZL D X.fst := by
  have e1 : D.comp (ArrowHom.hsrc X.iso.hom) (ArrowHom.hsrc X.iso.inv) = D.id X.snd :=
    congrArg ArrowHom.hsrc X.iso.hom_inv
  have hV : ZL D X.snd := zl_retract D (zl_zero D) _ _ e1
  have e2 : D.comp (ArrowHom.htgt X.iso.inv) (ArrowHom.htgt X.iso.hom) = D.id X.fst :=
    congrArg ArrowHom.htgt X.iso.inv_hom
  exact ⟨hV, zl_retract D hV _ _ e2⟩

theorem zl_pbJ1 (D : StableCat) (X : PullbackObj (arrowJ1 D) (arrowDiag D)) :
    ZL D X.snd ∧ ZL D X.fst := by
  have e1 : D.comp (ArrowHom.htgt X.iso.hom) (ArrowHom.htgt X.iso.inv) = D.id X.snd :=
    congrArg ArrowHom.htgt X.iso.hom_inv
  have hV : ZL D X.snd := zl_retract D (zl_zero D) _ _ e1
  have e2 : D.comp (ArrowHom.hsrc X.iso.inv) (ArrowHom.hsrc X.iso.hom) = D.id X.fst :=
    congrArg ArrowHom.hsrc X.iso.inv_hom
  exact ⟨hV, zl_retract D hV _ _ e2⟩

theorem part7 (D : StableCat) :
    IsEquiv (zeroFunctor (IsoPullback (arrowI2 D) (arrowDiag D)) ZeroCat) ∧
      IsEquiv (zeroFunctor (IsoPullback (arrowJ1 D) (arrowDiag D)) ZeroCat) :=
  ⟨equiv_zero_of_zl _ fun X => pb_zl _ _ X (zl_pbI2 D X).2 (zl_pbI2 D X).1,
   equiv_zero_of_zl _ fun X => pb_zl _ _ X (zl_pbJ1 D X).2 (zl_pbJ1 D X).1⟩

theorem nonzero_iff (D : StableCat) : HasNonzeroObj D ↔ ∃ X, ¬ ZL D X := Iff.rfl

theorem part8a (D : StableCat) (hD : HasNonzeroObj D) :
    ¬ IsSubtractionSeq (pbSnd (arrowI2 D) (arrowDiag D)) (pbSnd (arrowJ1 D) (arrowDiag D)) := by
  rintro ⟨-, -, iR, jL, adjI, adjJ, -, hex⟩
  obtain ⟨X, hX⟩ := hD
  exact hX (exact_zl D (hex X) (zl_pbI2 D (iR.obj X)).1 (zl_pbJ1 D (jL.obj X)).1)

theorem part8b (D : StableCat) (hD : HasNonzeroObj D) :
    ¬ (∃ g : ExactFunctor D D, FunctorEquiv (ExactFunctor.comp (arrowJ1 D) g) (arrowDiag D)) := by
  rintro ⟨g, ⟨η⟩⟩
  obtain ⟨X, hX⟩ := hD
  have e1 : D.comp (ArrowHom.htgt (η.app X).hom) (ArrowHom.htgt (η.app X).inv) = D.id X :=
    congrArg ArrowHom.htgt (η.app X).hom_inv
  exact hX (zl_retract D (zl_zero D) _ _ e1)

theorem part9 : HasNonzeroObj GradedF2Vec := by
  refine ⟨fun _ => 1, fun h => ?_⟩
  have := congrFun (congrArg (fun f : GradedF2Hom (fun _ => 1) (fun _ => 1) => f.toFun 0 (fun _ => true)) h) 0
  exact absurd this (by decide)

theorem part10 : ¬ SatisfiesSubSeqBaseChange := by
  intro h
  exact part8a GradedF2Vec part9 (h (arrowI2 GradedF2Vec) (arrowJ1 GradedF2Vec) (arrowDiag GradedF2Vec)
    (subseq_arrow GradedF2Vec))

theorem part11 : ¬ SatisfiesCofibPullbackComplement := by
  intro h
  exact part8b GradedF2Vec part9 (h (arrowI2 GradedF2Vec) (arrowJ1 GradedF2Vec) (arrowDiag GradedF2Vec)
    (subseq_arrow GradedF2Vec) (part6 GradedF2Vec).2.2.1 (part7 GradedF2Vec).1)

end OMA.P429229

namespace OMA.P429229

section Gen

variable {A B C D E : StableCat}

def nsymm {F G : ExactFunctor C D} (η : NatIso F G) : NatIso G F where
  app := fun X => ⟨(η.app X).inv, (η.app X).hom, (η.app X).hom_inv, (η.app X).inv_hom⟩
  naturality := fun {X Y} f => by
    show D.comp (η.app Y).inv (G.map f) = D.comp (F.map f) (η.app X).inv
    have h : D.comp (η.app Y).hom (F.map f) = D.comp (G.map f) (η.app X).hom := η.naturality f
    calc D.comp (η.app Y).inv (G.map f)
        = D.comp (D.comp (D.comp (η.app Y).inv (G.map f)) (η.app X).hom) (η.app X).inv := by
          rw [← D.comp_assoc _ (η.app X).hom, (η.app X).hom_inv, D.comp_id]
      _ = D.comp (D.comp (D.comp (η.app Y).inv (η.app Y).hom) (F.map f)) (η.app X).inv := by
          rw [← D.comp_assoc (η.app Y).inv (G.map f), ← h, D.comp_assoc]
      _ = D.comp (F.map f) (η.app X).inv := by rw [(η.app Y).inv_hom, D.id_comp]

def ntrans {F G H : ExactFunctor C D} (η : NatIso F G) (θ : NatIso G H) : NatIso F H where
  app := fun X =>
    { hom := D.comp (θ.app X).hom (η.app X).hom
      inv := D.comp (η.app X).inv (θ.app X).inv
      inv_hom := by
        rw [D.comp_assoc, ← D.comp_assoc (η.app X).inv (θ.app X).inv (θ.app X).hom,
          (θ.app X).inv_hom, D.comp_id, (η.app X).inv_hom]
      hom_inv := by
        rw [D.comp_assoc, ← D.comp_assoc (θ.app X).hom (η.app X).hom (η.app X).inv,
          (η.app X).hom_inv, D.comp_id, (θ.app X).hom_inv] }
  naturality := fun {X Y} f => by
    show D.comp (D.comp (θ.app Y).hom (η.app Y).hom) (F.map f) =
      D.comp (H.map f) (D.comp (θ.app X).hom (η.app X).hom)
    have h1 : D.comp (η.app Y).hom (F.map f) = D.comp (G.map f) (η.app X).hom := η.naturality f
    have h2 : D.comp (θ.app Y).hom (G.map f) = D.comp (H.map f) (θ.app X).hom := θ.naturality f
    rw [← D.comp_assoc, h1, D.comp_assoc, h2, ← D.comp_assoc]

def wL {F G : ExactFunctor C D} (K : ExactFunctor D E) (η : NatIso F G) :
    NatIso (ExactFunctor.comp K F) (ExactFunctor.comp K G) where
  app := fun X =>
    { hom := K.map (η.app X).hom
      inv := K.map (η.app X).inv
      inv_hom := (K.map_comp _ _).symm.trans ((congrArg K.map (η.app X).inv_hom).trans (K.map_id _))
      hom_inv := (K.map_comp _ _).symm.trans ((congrArg K.map (η.app X).hom_inv).trans (K.map_id _)) }
  naturality := fun {X Y} f => by
    show E.comp (K.map (η.app Y).hom) (K.map (F.map f)) = E.comp (K.map (G.map f)) (K.map (η.app X).hom)
    rw [← K.map_comp, ← K.map_comp, η.naturality f]

def wR {F G : ExactFunctor C D} (η : NatIso F G) (K : ExactFunctor B C) :
    NatIso (ExactFunctor.comp F K) (ExactFunctor.comp G K) where
  app := fun X => η.app (K.obj X)
  naturality := fun f => η.naturality (K.map f)

def idR (G : ExactFunctor C E) : NatIso (ExactFunctor.comp G (ExactFunctor.id C)) G where
  app := fun _ => ⟨E.id _, E.id _, E.id_comp _, E.id_comp _⟩
  naturality := fun _ => (E.id_comp _).trans (E.comp_id _).symm

def assocI (G : ExactFunctor C E) (P : ExactFunctor B C) (S : ExactFunctor A B) :
    NatIso (ExactFunctor.comp G (ExactFunctor.comp P S)) (ExactFunctor.comp (ExactFunctor.comp G P) S) where
  app := fun _ => ⟨E.id _, E.id _, E.id_comp _, E.id_comp _⟩
  naturality := fun _ => (E.id_comp _).trans (E.comp_id _).symm

theorem uniq (P : ExactFunctor B C) (S : ExactFunctor C B)
    (ε : NatIso (ExactFunctor.comp P S) (ExactFunctor.id C)) (F : ExactFunctor B E)
    (G1 G2 : ExactFunctor C E) (θ1 : NatIso (ExactFunctor.comp G1 P) F)
    (θ2 : NatIso (ExactFunctor.comp G2 P) F) : FunctorEquiv G1 G2 :=
  ⟨ntrans (nsymm (idR G1)) (ntrans (wL G1 (nsymm ε)) (ntrans (assocI G1 P S)
    (ntrans (wR θ1 S) (ntrans (nsymm (wR θ2 S)) (ntrans (nsymm (assocI G2 P S))
      (ntrans (wL G2 ε) (idR G2)))))))⟩

theorem adj_out_unique {L : ExactFunctor C D} {R : ExactFunctor D C} (adj : Adjunction L R)
    {X : C.Ob} {Y : D.Ob} (u v : D.Hom (L.obj X) Y)
    (h : C.comp (R.map u) (adj.unit X) = C.comp (R.map v) (adj.unit X)) : u = v := by
  have key : ∀ w : D.Hom (L.obj X) Y,
      w = D.comp (adj.counit Y) (L.map (C.comp (R.map w) (adj.unit X))) := by
    intro w
    rw [L.map_comp, D.comp_assoc, ← adj.counit_nat w, ← D.comp_assoc, adj.triangle_left, D.comp_id]
  rw [key u, key v, h]

theorem adj_in_unique {L : ExactFunctor C D} {R : ExactFunctor D C} (adj : Adjunction L R)
    {X : C.Ob} {Y : D.Ob} (u v : C.Hom X (R.obj Y))
    (h : D.comp (adj.counit Y) (L.map u) = D.comp (adj.counit Y) (L.map v)) : u = v := by
  have key : ∀ w : C.Hom X (R.obj Y),
      w = C.comp (R.map (D.comp (adj.counit Y) (L.map w))) (adj.unit X) := by
    intro w
    rw [R.map_comp, ← C.comp_assoc, adj.unit_nat w, C.comp_assoc, adj.triangle_right, C.id_comp]
  rw [key u, key v, h]

noncomputable def cinv {L : ExactFunctor C D} {R : ExactFunctor D C} (adj : Adjunction L R)
    (hR : IsFullyFaithful R) (Y : D.Ob) : D.Hom Y (L.obj (R.obj Y)) :=
  Classical.choose ((hR Y (L.obj (R.obj Y))).2 (adj.unit (R.obj Y)))

theorem cinv_spec {L : ExactFunctor C D} {R : ExactFunctor D C} (adj : Adjunction L R)
    (hR : IsFullyFaithful R) (Y : D.Ob) : R.map (cinv adj hR Y) = adj.unit (R.obj Y) :=
  Classical.choose_spec ((hR Y (L.obj (R.obj Y))).2 (adj.unit (R.obj Y)))

theorem cinv_hom {L : ExactFunctor C D} {R : ExactFunctor D C} (adj : Adjunction L R)
    (hR : IsFullyFaithful R) (Y : D.Ob) :
    D.comp (cinv adj hR Y) (adj.counit Y) = D.id (L.obj (R.obj Y)) := by
  apply adj_out_unique adj
  rw [R.map_comp, ← C.comp_assoc, adj.triangle_right, C.comp_id, cinv_spec, R.map_id, C.id_comp]

theorem hom_cinv {L : ExactFunctor C D} {R : ExactFunctor D C} (adj : Adjunction L R)
    (hR : IsFullyFaithful R) (Y : D.Ob) :
    D.comp (adj.counit Y) (cinv adj hR Y) = D.id Y := by
  apply (hR Y Y).1
  rw [R.map_comp, cinv_spec, adj.triangle_right, R.map_id]

noncomputable def counitIso {L : ExactFunctor C D} {R : ExactFunctor D C} (adj : Adjunction L R)
    (hR : IsFullyFaithful R) : NatIso (ExactFunctor.comp L R) (ExactFunctor.id D) where
  app := fun Y =>
    { hom := adj.counit Y
      inv := cinv adj hR Y
      inv_hom := cinv_hom adj hR Y
      hom_inv := hom_cinv adj hR Y }
  naturality := fun f => (adj.counit_nat f).symm

noncomputable def uinv {L : ExactFunctor C D} {R : ExactFunctor D C} (adj : Adjunction L R)
    (hL : IsFullyFaithful L) (X : C.Ob) : C.Hom (R.obj (L.obj X)) X :=
  Classical.choose ((hL (R.obj (L.obj X)) X).2 (adj.counit (L.obj X)))

theorem uinv_spec {L : ExactFunctor C D} {R : ExactFunctor D C} (adj : Adjunction L R)
    (hL : IsFullyFaithful L) (X : C.Ob) : L.map (uinv adj hL X) = adj.counit (L.obj X) :=
  Classical.choose_spec ((hL (R.obj (L.obj X)) X).2 (adj.counit (L.obj X)))

theorem uinv_hom {L : ExactFunctor C D} {R : ExactFunctor D C} (adj : Adjunction L R)
    (hL : IsFullyFaithful L) (X : C.Ob) :
    C.comp (uinv adj hL X) (adj.unit X) = C.id X := by
  apply (hL X X).1
  rw [L.map_comp, uinv_spec, adj.triangle_left, L.map_id]

theorem hom_uinv {L : ExactFunctor C D} {R : ExactFunctor D C} (adj : Adjunction L R)
    (hL : IsFullyFaithful L) (X : C.Ob) :
    C.comp (adj.unit X) (uinv adj hL X) = C.id (R.obj (L.obj X)) := by
  apply adj_in_unique adj
  rw [L.map_comp, D.comp_assoc, adj.triangle_left, D.id_comp, uinv_spec, L.map_id, D.comp_id]

noncomputable def unitIso {L : ExactFunctor C D} {R : ExactFunctor D C} (adj : Adjunction L R)
    (hL : IsFullyFaithful L) : NatIso (ExactFunctor.id C) (ExactFunctor.comp R L) where
  app := fun X =>
    { hom := adj.unit X
      inv := uinv adj hL X
      inv_hom := uinv_hom adj hL X
      hom_inv := hom_uinv adj hL X }
  naturality := fun f => (adj.unit_nat f).symm

def zeroIso (K : ExactFunctor A C) (h : ∀ X, ZL C (K.obj X)) : NatIso K (zeroFunctor A C) where
  app := fun X =>
    { hom := C.toZero (K.obj X)
      inv := C.fromZero (K.obj X)
      inv_hom := (h X).symm
      hom_inv := by
        show C.comp (C.toZero _) (C.fromZero _) = C.id C.zero
        rw [C.toZero_unique (C.comp _ _), C.toZero_unique (C.id C.zero)] }
  naturality := fun _ => by
    show C.comp (C.toZero _) (K.map _) = C.comp (C.id C.zero) (C.toZero _)
    rw [C.toZero_unique (C.comp _ (K.map _)), C.toZero_unique (C.comp _ (C.toZero _))]

end Gen

end OMA.P429229

namespace OMA.P429229

section Cof

variable {A B C E : StableCat}

noncomputable def extIsoL (i : ExactFunctor A B) (j : ExactFunctor C B) (iR : ExactFunctor B A)
    (jL : ExactFunctor B C) (adjI : Adjunction i iR) (adjJ : Adjunction jL j)
    (hex : ∀ b : B.Ob, B.ExactSeq (adjI.counit b) (adjJ.unit b))
    (F : ExactFunctor B E) (θ : NatIso (ExactFunctor.comp F i) (zeroFunctor A E)) :
    NatIso F (ExactFunctor.comp (ExactFunctor.comp F j) jL) where
  app := fun b =>
    have hz : ZL E (F.obj (i.obj (iR.obj b))) :=
      zl_retract E (zl_zero E) (θ.app (iR.obj b)).hom (θ.app (iR.obj b)).inv (θ.app (iR.obj b)).inv_hom
    have hs := exact_left_iso E (F.map_exact (hex b)) hz
    { hom := F.map (adjJ.unit b)
      inv := Classical.choose hs
      inv_hom := (Classical.choose_spec hs).1
      hom_inv := (Classical.choose_spec hs).2 }
  naturality := fun {X Y} f => by
    show E.comp (F.map (adjJ.unit Y)) (F.map f) = E.comp (F.map (j.map (jL.map f))) (F.map (adjJ.unit X))
    rw [← F.map_comp, ← F.map_comp, adjJ.unit_nat f]

noncomputable def extIsoR (i : ExactFunctor A B) (j : ExactFunctor C B) (iR : ExactFunctor B A)
    (jL : ExactFunctor B C) (adjI : Adjunction i iR) (adjJ : Adjunction jL j)
    (hex : ∀ b : B.Ob, B.ExactSeq (adjI.counit b) (adjJ.unit b))
    (F : ExactFunctor B E) (θ : NatIso (ExactFunctor.comp F j) (zeroFunctor C E)) :
    NatIso (ExactFunctor.comp (ExactFunctor.comp F i) iR) F where
  app := fun b =>
    have hz : ZL E (F.obj (j.obj (jL.obj b))) :=
      zl_retract E (zl_zero E) (θ.app (jL.obj b)).hom (θ.app (jL.obj b)).inv (θ.app (jL.obj b)).inv_hom
    have hs := exact_right_iso E (F.map_exact (hex b)) hz
    { hom := F.map (adjI.counit b)
      inv := Classical.choose hs
      inv_hom := (Classical.choose_spec hs).1
      hom_inv := (Classical.choose_spec hs).2 }
  naturality := fun {X Y} f => by
    show E.comp (F.map (adjI.counit Y)) (F.map (i.map (iR.map f))) = E.comp (F.map f) (F.map (adjI.counit X))
    rw [← F.map_comp, ← F.map_comp, adjI.counit_nat f]

end Cof

theorem part5 (A B C : StableCat) (i : ExactFunctor A B) (j : ExactFunctor C B)
    (h : IsSubtractionSeq i j) :
    ∃ (iR : ExactFunctor B A) (jL : ExactFunctor B C),
      Nonempty (Adjunction i iR) ∧ Nonempty (Adjunction jL j) ∧
      IsCofiberOf i jL ∧ IsCofiberOf j iR := by
  obtain ⟨hi, hj, iR, jL, adjI, adjJ, horth, hex⟩ := h
  have hZ1 : ∀ a, ZL C (jL.obj (i.obj a)) := by
    intro a
    apply adj_out_unique adjJ
    rw [horth a _ (B.comp (j.map _) (adjJ.unit (i.obj a))), horth a _ (B.comp (j.map _) _)]
  have hZ2 : ∀ c, ZL A (iR.obj (j.obj c)) := by
    intro c
    apply adj_in_unique adjI
    rw [horth _ c (B.comp (adjI.counit (j.obj c)) (i.map _)), horth _ c (B.comp _ (i.map _))]
  refine ⟨iR, jL, ⟨adjI⟩, ⟨adjJ⟩, ⟨⟨zeroIso (ExactFunctor.comp jL i) hZ1⟩, ?_⟩,
    ⟨⟨zeroIso (ExactFunctor.comp iR j) hZ2⟩, ?_⟩⟩
  · intro E F hF
    refine ⟨⟨ExactFunctor.comp F j, ⟨nsymm (extIsoL i j iR jL adjI adjJ hex F hF.some)⟩⟩, ?_⟩
    intro G1 G2 h1 h2
    exact uniq jL j (counitIso adjJ hj) F G1 G2 h1.some h2.some
  · intro E F hF
    refine ⟨⟨ExactFunctor.comp F i, ⟨extIsoR i j iR jL adjI adjJ hex F hF.some⟩⟩, ?_⟩
    intro G1 G2 h1 h2
    exact uniq iR i (nsymm (unitIso adjI hi)) F G1 G2 h1.some h2.some

end OMA.P429229

namespace OMA.P429229

/-! Products -/

def fstF (A B : StableCat) : ExactFunctor (ProdCat A B) A where
  obj := fun X => Prod.fst X
  map := fun f => Prod.fst f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  presZero := ⟨A.id A.zero, A.id A.zero, A.id_comp _, A.id_comp _⟩
  presShift := fun _ => ⟨A.id _, A.id _, A.id_comp _, A.id_comp _⟩
  presShift_nat := fun _ => (A.id_comp _).trans (A.comp_id _).symm
  presUnshift := fun _ => ⟨A.id _, A.id _, A.id_comp _, A.id_comp _⟩
  presUnshift_nat := fun _ => (A.id_comp _).trans (A.comp_id _).symm
  presSU := fun _ => by
    show A.comp (A.suHom _) (A.comp (A.shiftMap (A.id _)) (A.id _)) = A.suHom _
    rw [A.shiftMap_id, A.id_comp, A.comp_id]
  presUS := fun _ => by
    show A.comp (A.usHom _) (A.comp (A.unshiftMap (A.id _)) (A.id _)) = A.usHom _
    rw [A.unshiftMap_id, A.id_comp, A.comp_id]
  map_exact := fun h => h.1

def sndF (A B : StableCat) : ExactFunctor (ProdCat A B) B where
  obj := fun X => Prod.snd X
  map := fun f => Prod.snd f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  presZero := ⟨B.id B.zero, B.id B.zero, B.id_comp _, B.id_comp _⟩
  presShift := fun _ => ⟨B.id _, B.id _, B.id_comp _, B.id_comp _⟩
  presShift_nat := fun _ => (B.id_comp _).trans (B.comp_id _).symm
  presUnshift := fun _ => ⟨B.id _, B.id _, B.id_comp _, B.id_comp _⟩
  presUnshift_nat := fun _ => (B.id_comp _).trans (B.comp_id _).symm
  presSU := fun _ => by
    show B.comp (B.suHom _) (B.comp (B.shiftMap (B.id _)) (B.id _)) = B.suHom _
    rw [B.shiftMap_id, B.id_comp, B.comp_id]
  presUS := fun _ => by
    show B.comp (B.usHom _) (B.comp (B.unshiftMap (B.id _)) (B.id _)) = B.usHom _
    rw [B.unshiftMap_id, B.id_comp, B.comp_id]
  map_exact := fun h => h.2

def adjInl (A B : StableCat) : Adjunction (prodInl A B) (fstF A B) where
  unit := fun a => A.id a
  counit := fun X => ((A.id (Prod.fst X), B.fromZero (Prod.snd X)) :
    A.Hom (Prod.fst X) (Prod.fst X) × B.Hom B.zero (Prod.snd X))
  unit_nat := fun _ => (A.comp_id _).trans (A.id_comp _).symm
  counit_nat := fun g => Prod.ext
    (by
      show A.comp (Prod.fst g) (A.id _) = A.comp (A.id _) (Prod.fst g)
      rw [A.id_comp, A.comp_id])
    (by
      show B.comp (Prod.snd g) (B.fromZero _) = B.comp (B.fromZero _) (B.id B.zero)
      rw [B.fromZero_unique (B.comp _ _), B.fromZero_unique (B.comp _ (B.id B.zero))])
  triangle_left := fun _ => Prod.ext (A.id_comp _)
    (by
      show B.comp (B.fromZero B.zero) (B.id B.zero) = B.id B.zero
      rw [B.fromZero_unique (B.comp _ _), B.fromZero_unique (B.id B.zero)])
  triangle_right := fun _ => A.id_comp _

def adjInr (A B : StableCat) : Adjunction (sndF A B) (prodInr A B) where
  unit := fun X => ((A.toZero (Prod.fst X), B.id (Prod.snd X)) :
    A.Hom (Prod.fst X) A.zero × B.Hom (Prod.snd X) (Prod.snd X))
  counit := fun b => B.id b
  unit_nat := fun g => Prod.ext
    (by
      show A.comp (A.id A.zero) (A.toZero _) = A.comp (A.toZero _) (Prod.fst g)
      rw [A.toZero_unique (A.comp _ _), A.toZero_unique (A.comp (A.toZero _) _)])
    (by
      show B.comp (Prod.snd g) (B.id _) = B.comp (B.id _) (Prod.snd g)
      rw [B.id_comp, B.comp_id])
  counit_nat := fun _ => (B.comp_id _).trans (B.id_comp _).symm
  triangle_left := fun _ => B.id_comp _
  triangle_right := fun _ => Prod.ext
    (by
      show A.comp (A.id A.zero) (A.toZero A.zero) = A.id A.zero
      rw [A.toZero_unique (A.comp _ _), A.toZero_unique (A.id A.zero)])
    (B.id_comp _)

theorem part4 (A B : StableCat) : IsSubtractionSeq (prodInl A B) (prodInr A B) := by
  refine ⟨?_, ?_, fstF A B, sndF A B, adjInl A B, adjInr A B, ?_, ?_⟩
  · intro X Y
    refine ⟨fun f1 f2 h => congrArg Prod.fst h, fun g => ⟨Prod.fst g, Prod.ext rfl ?_⟩⟩
    show B.id B.zero = Prod.snd g
    rw [B.fromZero_unique (B.id B.zero), B.fromZero_unique (Prod.snd g)]; rfl
  · intro X Y
    refine ⟨fun f1 f2 h => congrArg Prod.snd h, fun g => ⟨Prod.snd g, Prod.ext ?_ rfl⟩⟩
    show A.id A.zero = Prod.fst g
    rw [A.fromZero_unique (A.id A.zero), A.fromZero_unique (Prod.fst g)]; rfl
  · intro a c f
    apply Prod.ext
    · show Prod.fst f = A.comp (A.fromZero A.zero) (A.toZero a)
      rw [A.toZero_unique (Prod.fst f), A.toZero_unique (A.comp _ _)]; rfl
    · show Prod.snd f = B.comp (B.fromZero c) (B.toZero B.zero)
      rw [B.fromZero_unique (Prod.snd f), B.fromZero_unique (B.comp _ _)]; rfl
  · intro b
    exact ⟨A.exact_id_zero _, B.exact_zero_id _⟩

/-! Equivalences -/

section Eqv

variable {A B C D : StableCat}

def cl {F : ExactFunctor C D} {G : ExactFunctor D C}
    (α : NatIso (ExactFunctor.comp G F) (ExactFunctor.id C)) (X : C.Ob) :
    CatIso C (G.obj (F.obj X)) X := α.app X

theorem cl_nat {F : ExactFunctor C D} {G : ExactFunctor D C}
    (α : NatIso (ExactFunctor.comp G F) (ExactFunctor.id C)) {X Y : C.Ob} (f : C.Hom X Y) :
    C.comp (cl α Y).hom (G.map (F.map f)) = C.comp f (cl α X).hom := α.naturality f

theorem cl_nat_inv {F : ExactFunctor C D} {G : ExactFunctor D C}
    (α : NatIso (ExactFunctor.comp G F) (ExactFunctor.id C)) {X Y : C.Ob} (f : C.Hom X Y) :
    C.comp (cl α Y).inv f = C.comp (G.map (F.map f)) (cl α X).inv := (nsymm α).naturality f

theorem faithful_of (F : ExactFunctor C D) (G : ExactFunctor D C)
    (α : NatIso (ExactFunctor.comp G F) (ExactFunctor.id C)) :
    ∀ X Y : C.Ob, ∀ f1 f2 : C.Hom X Y, F.map f1 = F.map f2 → f1 = f2 := by
  intro X Y f1 f2 h
  have key : ∀ f : C.Hom X Y,
      f = C.comp (C.comp (cl α Y).hom (G.map (F.map f))) (cl α X).inv := by
    intro f
    rw [cl_nat, ← C.comp_assoc, (cl α X).hom_inv, C.comp_id]
  rw [key f1, key f2, h]

theorem full_of (F : ExactFunctor C D) (G : ExactFunctor D C)
    (α : NatIso (ExactFunctor.comp G F) (ExactFunctor.id C))
    (β : NatIso (ExactFunctor.comp F G) (ExactFunctor.id D)) :
    ∀ X Y : C.Ob, ∀ g : D.Hom (F.obj X) (F.obj Y), ∃ f : C.Hom X Y, F.map f = g := by
  intro X Y g
  refine ⟨C.comp (C.comp (cl α Y).hom (G.map g)) (cl α X).inv, ?_⟩
  apply faithful_of G F β
  have hn := cl_nat α (C.comp (C.comp (cl α Y).hom (G.map g)) (cl α X).inv)
  have e1 : G.map (F.map (C.comp (C.comp (cl α Y).hom (G.map g)) (cl α X).inv)) =
      C.comp (C.comp (cl α Y).inv (cl α Y).hom)
        (G.map (F.map (C.comp (C.comp (cl α Y).hom (G.map g)) (cl α X).inv))) := by
    rw [(cl α Y).inv_hom, C.id_comp]
  rw [e1, ← C.comp_assoc, hn, ← C.comp_assoc (C.comp (cl α Y).hom (G.map g)), (cl α X).inv_hom,
    C.comp_id, C.comp_assoc, (cl α Y).inv_hom, C.id_comp]

noncomputable def eunit (F : ExactFunctor C D) (G : ExactFunctor D C) (hF : IsFullyFaithful F)
    (β : NatIso (ExactFunctor.comp F G) (ExactFunctor.id D)) (X : C.Ob) :
    C.Hom X (G.obj (F.obj X)) :=
  Classical.choose ((hF X (G.obj (F.obj X))).2 (cl β (F.obj X)).inv)

theorem eunit_spec (F : ExactFunctor C D) (G : ExactFunctor D C) (hF : IsFullyFaithful F)
    (β : NatIso (ExactFunctor.comp F G) (ExactFunctor.id D)) (X : C.Ob) :
    F.map (eunit F G hF β X) = (cl β (F.obj X)).inv :=
  Classical.choose_spec ((hF X (G.obj (F.obj X))).2 (cl β (F.obj X)).inv)

noncomputable def adj_of_ff (F : ExactFunctor C D) (G : ExactFunctor D C) (hF : IsFullyFaithful F)
    (β : NatIso (ExactFunctor.comp F G) (ExactFunctor.id D)) : Adjunction F G where
  unit := eunit F G hF β
  counit := fun Y => (cl β Y).hom
  unit_nat := fun {X X'} f => by
    apply (hF _ _).1
    rw [F.map_comp, F.map_comp, eunit_spec, eunit_spec]
    exact (cl_nat_inv β (F.map f)).symm
  counit_nat := fun g => (cl_nat β g).symm
  triangle_left := fun X => by
    show D.comp (cl β (F.obj X)).hom (F.map (eunit F G hF β X)) = D.id (F.obj X)
    rw [eunit_spec]
    exact (cl β (F.obj X)).hom_inv
  triangle_right := fun Y => by
    apply (hF _ _).1
    show F.map (C.comp (G.map (cl β Y).hom) (eunit F G hF β (G.obj Y))) = F.map (C.id (G.obj Y))
    rw [F.map_comp, eunit_spec, F.map_id]
    have hn := cl_nat β (cl β Y).hom
    have hc : F.map (G.map (cl β Y).hom) = (cl β (F.obj (G.obj Y))).hom := by
      have := congrArg (D.comp (cl β Y).inv) hn
      rw [D.comp_assoc, D.comp_assoc, (cl β Y).inv_hom, D.id_comp, D.id_comp] at this
      exact this
    rw [hc]
    exact (cl β (F.obj (G.obj Y))).hom_inv

theorem part1 (F : ExactFunctor A B) (h : IsEquiv F) : IsCofibration F ∧ IsFibration F := by
  obtain ⟨G, ⟨α⟩, ⟨β⟩⟩ := h
  have hF : IsFullyFaithful F := fun X Y => ⟨faithful_of F G α X Y, full_of F G α β X Y⟩
  have hG : IsFullyFaithful G := fun X Y => ⟨faithful_of G F β X Y, full_of G F β α X Y⟩
  exact ⟨⟨hF, G, ⟨adj_of_ff F G hF β⟩⟩, ⟨hF, G, ⟨adj_of_ff G F hG α⟩⟩⟩

end Eqv

section Cmp

variable {A B C : StableCat}

def adj_comp {F : ExactFunctor A B} {R1 : ExactFunctor B A} {G : ExactFunctor B C}
    {R2 : ExactFunctor C B} (a1 : Adjunction F R1) (a2 : Adjunction G R2) :
    Adjunction (ExactFunctor.comp G F) (ExactFunctor.comp R1 R2) where
  unit := fun X => A.comp (R1.map (a2.unit (F.obj X))) (a1.unit X)
  counit := fun Z => C.comp (a2.counit Z) (G.map (a1.counit (R2.obj Z)))
  unit_nat := fun {X X'} f => by
    show A.comp (R1.map (R2.map (G.map (F.map f)))) (A.comp (R1.map (a2.unit (F.obj X))) (a1.unit X)) =
      A.comp (A.comp (R1.map (a2.unit (F.obj X'))) (a1.unit X')) f
    rw [A.comp_assoc, ← R1.map_comp, a2.unit_nat (F.map f), R1.map_comp, ← A.comp_assoc,
      a1.unit_nat f, A.comp_assoc]
  counit_nat := fun {Z Z'} g => by
    show C.comp g (C.comp (a2.counit Z) (G.map (a1.counit (R2.obj Z)))) =
      C.comp (C.comp (a2.counit Z') (G.map (a1.counit (R2.obj Z')))) (G.map (F.map (R1.map (R2.map g))))
    rw [C.comp_assoc, a2.counit_nat g, ← C.comp_assoc, ← G.map_comp, a1.counit_nat (R2.map g),
      G.map_comp, C.comp_assoc]
  triangle_left := fun X => by
    show C.comp (C.comp (a2.counit (G.obj (F.obj X))) (G.map (a1.counit (R2.obj (G.obj (F.obj X))))))
      (G.map (F.map (A.comp (R1.map (a2.unit (F.obj X))) (a1.unit X)))) = C.id (G.obj (F.obj X))
    rw [F.map_comp, ← C.comp_assoc, ← G.map_comp, B.comp_assoc, ← a1.counit_nat (a2.unit (F.obj X)),
      ← B.comp_assoc, a1.triangle_left, B.comp_id, a2.triangle_left]
  triangle_right := fun Z => by
    show A.comp (R1.map (R2.map (C.comp (a2.counit Z) (G.map (a1.counit (R2.obj Z))))))
      (A.comp (R1.map (a2.unit (F.obj (R1.obj (R2.obj Z))))) (a1.unit (R1.obj (R2.obj Z)))) =
        A.id (R1.obj (R2.obj Z))
    rw [R2.map_comp, R1.map_comp, A.comp_assoc, ← R1.map_comp, ← R1.map_comp, ← B.comp_assoc,
      a2.unit_nat (a1.counit (R2.obj Z)), B.comp_assoc, a2.triangle_right, B.id_comp,
      a1.triangle_right]

theorem ff_comp {F : ExactFunctor A B} {G : ExactFunctor B C} (hF : IsFullyFaithful F)
    (hG : IsFullyFaithful G) : IsFullyFaithful (ExactFunctor.comp G F) := by
  intro X Y
  refine ⟨fun f1 f2 h => (hF X Y).1 _ _ ((hG _ _).1 _ _ h), fun g => ?_⟩
  obtain ⟨g', hg'⟩ := (hG (F.obj X) (F.obj Y)).2 g
  obtain ⟨f, hf⟩ := (hF X Y).2 g'
  exact ⟨f, by show G.map (F.map f) = g; rw [hf, hg']⟩

theorem part2 (F : ExactFunctor A B) (G : ExactFunctor B C) (hF : IsCofibration F)
    (hG : IsCofibration G) : IsCofibration (ExactFunctor.comp G F) := by
  obtain ⟨hF1, R1, ⟨a1⟩⟩ := hF
  obtain ⟨hG1, R2, ⟨a2⟩⟩ := hG
  exact ⟨ff_comp hF1 hG1, ExactFunctor.comp R1 R2, ⟨adj_comp a1 a2⟩⟩

theorem part3 (F : ExactFunctor A B) (G : ExactFunctor B C) (hF : IsFibration F)
    (hG : IsFibration G) : IsFibration (ExactFunctor.comp G F) := by
  obtain ⟨hF1, L1, ⟨a1⟩⟩ := hF
  obtain ⟨hG1, L2, ⟨a2⟩⟩ := hG
  exact ⟨ff_comp hF1 hG1, ExactFunctor.comp L1 L2, ⟨adj_comp a2 a1⟩⟩

end Cmp

end OMA.P429229

theorem OMA.solution : type_of% @OMA.S_mo_429229.main :=
  ⟨fun _ _ F h => OMA.P429229.part1 F h,
   fun _ _ _ F G hF hG => OMA.P429229.part2 F G hF hG,
   fun _ _ _ F G hF hG => OMA.P429229.part3 F G hF hG,
   OMA.P429229.part4,
   OMA.P429229.part5,
   OMA.P429229.part6,
   OMA.P429229.part7,
   fun D hD => ⟨OMA.P429229.part8a D hD, OMA.P429229.part8b D hD⟩,
   OMA.P429229.part9,
   OMA.P429229.part10,
   OMA.P429229.part11⟩
