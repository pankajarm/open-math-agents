import OMAStatements.S_mo_512002
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_512002

theorem pshHomExt' {C : SmallCat} {X Y : Presheaf C} {f g : PShHom X Y}
    (h : ∀ A x, f.app A x = g.app A x) : f = g := by
  cases f with
  | mk fa fn =>
    cases g with
    | mk ga gn =>
      have : fa = ga := funext fun A => funext fun x => h A x
      subst this
      rfl

theorem yRelLift {J C : SmallCat} (D : Functor J C) (A : C.Obj) {β : Type}
    (F : ((j : J.Obj) × C.Hom A (D.obj j)) → β)
    (hF : ∀ {j k : J.Obj} (u : J.Hom j k) (f : C.Hom A (D.obj j)),
      F ⟨j, f⟩ = F ⟨k, C.comp f (D.map u)⟩)
    {a b : (j : J.Obj) × C.Hom A (D.obj j)} (h : YonedaColimRel D A a b) : F a = F b := by
  induction h with
  | step u f => exact hF u f
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def pFactor {J C : SmallCat} {D : Functor J C} {Y : Presheaf C} (d : PShCocone D Y) :
    PShHom (yonedaColim D) Y where
  app := fun A => Quotient.lift (fun p => (d.leg p.1).app A p.2) (fun _ _ h =>
    yRelLift D A (fun p => (d.leg p.1).app A p.2) (fun {j k} u f => by
      have := congrArg (fun φ => PShHom.app φ A f) (d.comm u)
      exact this.symm) h)
  naturality := fun {A B} f x => by
    induction x using Quotient.ind with
    | _ p => exact (d.leg p.1).naturality f p.2

def pColim {J C : SmallCat} (D : Functor J C) : IsPShColimit (yonedaColimCocone D) where
  factor := fun d => pFactor d
  factor_comm := by
    intro Y d j
    apply pshHomExt'
    intro A x
    rfl
  uniq := by
    intro Y d f hf
    apply pshHomExt'
    intro A x
    induction x using Quotient.ind with
    | _ p =>
      have := congrArg (fun φ => PShHom.app φ A p.2) (hf p.1)
      exact this

def pFilt {K : SmallCat → Type} {C : SmallCat} (P : YonedaColimPreservesFiltered K C)
    {J : SmallCat} (hJ : IsFilteredBy K J) (D : Functor J C) :
    IsFilteredBy K (ElemCat (yonedaColim D)) := by
  intro I kI D'
  let r := P hJ D kI D'
  exact ⟨Sigma.mk (D.obj r.1) (Quotient.mk (yonedaColimSetoid D _) ⟨r.1, C.id _⟩),
     { leg := fun i => Subtype.mk (r.2.1 i) (by
          show Quotient.mk (yonedaColimSetoid D _) ⟨r.1, C.comp (r.2.1 i) (C.id _)⟩ = _
          rw [C.comp_id]; exact r.2.2.1 i)
       comm := fun u => Subtype.ext (r.2.2.2 u) }⟩

theorem splitAux {C : SmallCat} {A R B : C.Obj} (s : C.Hom R A) (r : C.Hom A R)
    (e : C.Hom A A) (he : C.comp r s = e) (hsr : C.comp s r = C.id R) (f : C.Hom B R) :
    C.comp (C.comp (C.comp f s) e) r = f := by
  subst he
  simp only [C.comp_assoc, hsr, C.comp_id]

theorem invAux {C : SmallCat} {X : Presheaf C} {A B R : C.Obj} (x : X.obj A) (l : C.Hom B A)
    (r : C.Hom A R) (s : C.Hom R A) (e : C.Hom A A) (he : C.comp r s = e)
    (hx : X.map e x = x) : X.map (C.comp (C.comp l r) s) x = X.map l x := by
  subst he
  rw [C.comp_assoc, X.map_comp, hx]

def repAux {C : SmallCat} (X : Presheaf C) (A : C.Obj) (x : X.obj A)
    (c : Cocone (idFunctor (ElemCat X)) (⟨A, x⟩ : (ElemCat X).Obj))
    (sp : IdempotentSplit (c.leg (⟨A, x⟩ : (ElemCat X).Obj)).1) :
    IsRepresentable X where
  rep := sp.target
  iso :=
    { hom :=
        { app := fun _ f => X.map (C.comp f sp.section_) x
          naturality := fun g f =>
            (congrArg (fun z => X.map z x) (C.comp_assoc g f sp.section_)).trans
              (X.map_comp g _ x) }
      inv :=
        { app := fun B y => C.comp (c.leg ⟨B, y⟩).1 sp.retract
          naturality := fun {B B'} g y => by
            have H := congrArg Subtype.val
              (@Cocone.comm _ _ _ _ c ⟨B, X.map g y⟩ ⟨B', y⟩ ⟨g, rfl⟩)
            exact (congrArg (fun z => C.comp z sp.retract) H.symm).trans (C.comp_assoc _ _ _) }
      hom_inv := pshHomExt' fun B f => by
        have h1 := congrArg Subtype.val
          (@Cocone.comm _ _ _ _ c ⟨B, X.map (C.comp f sp.section_) x⟩ ⟨A, x⟩
            ⟨C.comp f sp.section_, rfl⟩)
        exact (congrArg (fun z => C.comp z sp.retract) h1.symm).trans
          (splitAux sp.section_ sp.retract _ sp.retr_sect sp.sect_retr f)
      inv_hom := pshHomExt' fun B y =>
        (invAux x (c.leg ⟨B, y⟩).1 sp.retract sp.section_ _ sp.retr_sect
          (c.leg (⟨A, x⟩ : (ElemCat X).Obj)).2).trans (c.leg ⟨B, y⟩).2 }

def repOfSelf {C : SmallCat} (X : Presheaf C) (hS : HasSplitIdempotents C)
    (sc : HasSelfCocone (ElemCat X)) : IsRepresentable X := by
  obtain ⟨⟨A, x⟩, c⟩ := sc
  have he : C.comp (c.leg ⟨A, x⟩).1 (c.leg ⟨A, x⟩).1 = (c.leg ⟨A, x⟩).1 :=
    congrArg Subtype.val (c.comm (c.leg ⟨A, x⟩))
  exact repAux X A x c (hS _ he)

section
variable {J C : SmallCat} (D : Functor J C)

def mkp (j : J.Obj) : (yonedaColim D).obj (D.obj j) :=
  Quotient.mk (yonedaColimSetoid D (D.obj j)) ⟨j, C.id (D.obj j)⟩

def phiF {B : C.Obj} (d : Cocone D B) (A' : C.Obj) : (yonedaColim D).obj A' → C.Hom A' B :=
  Quotient.lift (fun p => C.comp p.2 (d.leg p.1)) (fun _ _ h =>
    yRelLift D A' (fun p => C.comp p.2 (d.leg p.1)) (fun {j k} u f => by
      show C.comp f (d.leg j) = C.comp (C.comp f (D.map u)) (d.leg k)
      rw [C.comp_assoc, d.comm u]) h)

theorem phiF_nat {B : C.Obj} (d : Cocone D B) {A' A'' : C.Obj} (g : C.Hom A' A'')
    (y : (yonedaColim D).obj A'') :
    phiF D d A' ((yonedaColim D).map g y) = C.comp g (phiF D d A'' y) := by
  induction y using Quotient.ind with
  | _ p =>
    show C.comp (C.comp g p.2) (d.leg p.1) = C.comp g (C.comp p.2 (d.leg p.1))
    rw [C.comp_assoc]

theorem phiF_mk {B : C.Obj} (d : Cocone D B) {A' : C.Obj} (j : J.Obj) (g : C.Hom A' (D.obj j)) :
    phiF D d A' (Quotient.mk (yonedaColimSetoid D A') ⟨j, g⟩) = C.comp g (d.leg j) := rfl

theorem mkp_map {j : J.Obj} {A' : C.Obj} (g : C.Hom A' (D.obj j)) :
    (yonedaColim D).map g (mkp D j) = Quotient.mk (yonedaColimSetoid D A') ⟨j, g⟩ := by
  show Quotient.mk (yonedaColimSetoid D A') ⟨j, C.comp g (C.id _)⟩ = _
  rw [C.comp_id]

def chiA {R : C.Obj} (χ : PShHom (yonedaColim D) (yo C R)) (A : C.Obj)
    (y : (yonedaColim D).obj A) : C.Hom A R := χ.app A y

theorem chiA_nat {R : C.Obj} (χ : PShHom (yonedaColim D) (yo C R)) {A B : C.Obj}
    (g : C.Hom A B) (y : (yonedaColim D).obj B) :
    chiA D χ A ((yonedaColim D).map g y) = C.comp g (chiA D χ B y) := χ.naturality g y

def psiA {R : C.Obj} (ψ : PShHom (yo C R) (yonedaColim D)) (A : C.Obj)
    (f : C.Hom A R) : (yonedaColim D).obj A := ψ.app A f

theorem psiA_nat {R : C.Obj} (ψ : PShHom (yo C R) (yonedaColim D)) {A B : C.Obj}
    (g : C.Hom A B) (f : C.Hom B R) :
    psiA D ψ A (C.comp g f) = (yonedaColim D).map g (psiA D ψ B f) := ψ.naturality g f

def colimOfRep (R : IsRepresentable (yonedaColim D)) : ColimitCocone D := by
  obtain ⟨Rr, ⟨ψ, χ, hψχ, hχψ⟩⟩ := R
  have e1 : ∀ A (y : C.Hom A Rr), chiA D χ A (psiA D ψ A y) = y := by
    intro A y
    have := congrArg (fun φ => PShHom.app φ A y) hψχ
    exact this
  have e2 : ∀ A (y : (yonedaColim D).obj A), psiA D ψ A (chiA D χ A y) = y := by
    intro A y
    have := congrArg (fun φ => PShHom.app φ A y) hχψ
    exact this
  have legc : ∀ {j k : J.Obj} (u : J.Hom j k),
      C.comp (D.map u) (chiA D χ _ (mkp D k)) = chiA D χ _ (mkp D j) := by
    intro j k u
    rw [← chiA_nat, mkp_map]
    congr 1
    rw [← C.id_comp (D.map u)]
    exact Quotient.sound (YonedaColimRel.symm (YonedaColimRel.step u _))
  have keyc : ∀ {B : C.Obj} (d : Cocone D B) (f : C.Hom Rr B),
      (∀ j, C.comp (chiA D χ _ (mkp D j)) f = d.leg j) →
      ∀ A' y, C.comp (chiA D χ A' y) f = phiF D d A' y := by
    intro B d f hf A' y
    induction y using Quotient.ind with
    | _ p =>
      obtain ⟨j, g⟩ := p
      rw [← mkp_map, chiA_nat, phiF_nat, C.comp_assoc, hf j]
      congr 1
      exact (C.id_comp _).symm
  exact
    { apex := Rr
      cocone := { leg := fun j => chiA D χ _ (mkp D j), comm := fun u => legc u }
      isColimit :=
        { factor := fun d => phiF D d Rr (psiA D ψ Rr (C.id Rr))
          factor_comm := fun d j => by
            show C.comp (chiA D χ _ (mkp D j)) (phiF D d Rr (psiA D ψ Rr (C.id Rr))) = d.leg j
            rw [← phiF_nat, ← psiA_nat, C.comp_id, e2]
            exact C.id_comp _
          uniq := fun d f hf => by
            have := keyc d f hf Rr (psiA D ψ Rr (C.id Rr))
            rw [e1, C.id_comp] at this
            exact this } }

def elemSelf (t : J.Obj) (lam : Cocone (idFunctor J) t) :
    HasSelfCocone (ElemCat (yonedaColim D)) := by
  let legF : (A' : C.Obj) → (yonedaColim D).obj A' → C.Hom A' (D.obj t) := fun A' =>
    Quotient.lift (fun p => C.comp p.2 (D.map (lam.leg p.1))) (fun _ _ h =>
      yRelLift D A' (fun p => C.comp p.2 (D.map (lam.leg p.1))) (fun {j k} u f => by
        show C.comp f (D.map (lam.leg j)) = C.comp (C.comp f (D.map u)) (D.map (lam.leg k))
        rw [C.comp_assoc]
        exact congrArg (C.comp f) ((congrArg D.map (lam.comm u).symm).trans
          (D.map_comp u (lam.leg k)))) h)
  have legNat : ∀ (B B' : C.Obj) (g : C.Hom B B') (y : (yonedaColim D).obj B'),
      C.comp g (legF B' y) = legF B ((yonedaColim D).map g y) := by
    intro B B' g y
    induction y using Quotient.ind with
    | _ p =>
      show C.comp g (C.comp p.2 (D.map (lam.leg p.1))) =
        C.comp (C.comp g p.2) (D.map (lam.leg p.1))
      rw [C.comp_assoc]
  exact Sigma.mk (Sigma.mk (D.obj t) (mkp D t) : (ElemCat (yonedaColim D)).Obj)
   { leg := fun q => Subtype.mk (legF q.1 q.2) (by
        obtain ⟨B, y⟩ := q
        induction y using Quotient.ind with
        | _ p =>
          show Quotient.mk _ ⟨t, C.comp (C.comp p.2 (D.map (lam.leg p.1))) (C.id _)⟩ =
            Quotient.mk _ p
          rw [C.comp_id]
          exact Quotient.sound (YonedaColimRel.symm (YonedaColimRel.step (lam.leg p.1) p.2)))
     comm := fun {q q'} h => Subtype.ext
        ((legNat q.1 q'.1 h.1 q'.2).trans (congrArg (legF q.1) h.2)) }

end

def splitHS : HasSplitIdempotents splitIdemCat := fun {A} e _ => by
  cases A with
  | unitObj =>
    change Mon2 at e
    cases e with
    | one => exact ⟨SplitObj.unitObj, Mon2.one, Mon2.one, rfl, rfl⟩
    | idem => exact ⟨SplitObj.idemObj, (), (), rfl, rfl⟩
  | idemObj =>
    change Unit at e
    cases e
    exact ⟨SplitObj.idemObj, (), (), rfl, rfl⟩

theorem nonSplitNo : HasSplitIdempotents nonSplitCat → False := by
  intro h
  have sp := @h () Mon2.idem rfl
  obtain ⟨t, r, s, h1, h2⟩ := sp
  change Mon2 at r s
  change mon2Mul s r = Mon2.one at h1
  change mon2Mul r s = Mon2.idem at h2
  cases r <;> cases s <;> simp_all [mon2Mul]

theorem chainLeg (B : nonSplitCat.Obj) (d : Cocone nonSplitChain B) (j : Nat) :
    d.leg j = Mon2.idem := by
  have h := d.comm (j := j) (k := j + 1) ⟨Nat.le_succ j⟩
  rw [← h]
  have hb : Nat.beq j (j + 1) = false := by
    cases hq : Nat.beq j (j + 1)
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hq) (Nat.ne_of_lt (Nat.lt_succ_self j))
  show mon2Mul (if Nat.beq j (j + 1) then Mon2.one else Mon2.idem) _ = _
  rw [hb]
  simp only [Bool.false_eq_true, ite_false]
  cases d.leg (j + 1) <;> rfl

theorem nonSplitChainNo : ColimitCocone nonSplitChain → False := by
  intro h
  obtain ⟨a, c, hc⟩ := h
  have h1 := hc.uniq c Mon2.one (fun j => by
    show mon2Mul (c.leg j) Mon2.one = c.leg j
    cases c.leg j <;> rfl)
  have h2 := hc.uniq c Mon2.idem (fun j => by
    show mon2Mul (c.leg j) Mon2.idem = c.leg j
    rw [chainLeg a c j]; rfl)
  have := h1.trans h2.symm
  cases this

theorem splitChainLeg (d : Cocone splitChain SplitObj.unitObj) (j : Nat) :
    d.leg j = Mon2.idem := by
  have h := d.comm (j := j) (k := j + 1) ⟨Nat.le_succ j⟩
  rw [← h]
  have hb : Nat.beq j (j + 1) = false := by
    cases hq : Nat.beq j (j + 1)
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hq) (Nat.ne_of_lt (Nat.lt_succ_self j))
  show mon2Mul (if Nat.beq j (j + 1) then Mon2.one else Mon2.idem) _ = _
  rw [hb]
  simp only [Bool.false_eq_true, ite_false]
  cases d.leg (j + 1) <;> rfl

def splitChainColim : ColimitCocone splitChain where
  apex := SplitObj.idemObj
  cocone := { leg := fun _ => (), comm := fun _ => rfl }
  isColimit :=
    { factor := fun {B} _ => by cases B <;> exact ()
      factor_comm := fun {B} d j => by
        cases B with
        | unitObj =>
          rw [splitChainLeg d j]
          rfl
        | idemObj => rfl
      uniq := fun {B} d f _ => by
        cases B <;> rfl }

end OMA.S_mo_512002

open OMA.S_mo_512002 in
theorem OMA.solution : type_of% @OMA.S_mo_512002.main := by
  refine ⟨?_, ?_, ?_, ?_, nonSplitNo, nonSplitChainNo, ⟨splitHS⟩, ⟨splitChainColim⟩, ?_⟩
  · intro J C D
    exact ⟨pColim D⟩
  · intro K C hP J hJ D
    obtain ⟨P⟩ := hP
    obtain ⟨hJ⟩ := hJ
    exact ⟨pFilt P hJ D⟩
  · intro J C D hS hsc
    obtain ⟨hS⟩ := hS
    obtain ⟨sc⟩ := hsc
    exact ⟨⟨repOfSelf _ hS sc⟩, ⟨colimOfRep D (repOfSelf _ hS sc)⟩⟩
  · intro K C hS hP hB hpr
    obtain ⟨hS⟩ := hS
    obtain ⟨P⟩ := hP
    obtain ⟨B⟩ := hB
    obtain ⟨pr⟩ := hpr
    exact ⟨⟨fun hJ D => colimOfRep D (repOfSelf _ hS (B hJ D (pFilt P hJ D))), pr⟩⟩
  · intro J hfJ hJ D
    obtain ⟨fJ⟩ := hfJ
    obtain ⟨hJ⟩ := hJ
    obtain ⟨t, lam⟩ := hJ fJ (idFunctor J)
    exact ⟨colimOfRep D (repOfSelf _ splitHS (elemSelf D t lam))⟩
