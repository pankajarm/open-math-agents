import OMAStatements.S_mo_477553
import Mathlib
-- Credit: @pankajarm
namespace X268W2B
open OMA.S_mo_477553

/-! Part 1 -/

def emptyCat : SmallCat where
  Obj := Empty
  Hom _ _ := Empty
  id X := X.elim
  comp {X} _ _ := X.elim
  id_comp {X} _ := X.elim
  comp_id {X} _ := X.elim
  assoc {W} _ _ _ := W.elim

theorem part1 : ∀ (T : Type 1) (Hom : T → T → Type 1) (idT : ∀ E, Hom E E)
    (UObj : T → Type 1) (hasTerm : ∀ E, UObj E) (R : SmallCat → T),
    (∀ (E : T) (C : SmallCat), Hom E (R C) → (UObj E → C.Obj)) → False := by
  intro T Hom idT UObj hasTerm R h
  exact (h (R emptyCat) emptyCat (idT _) (hasTerm _)).elim

/-! Basic extensionality -/

theorem pshMor_ext {C : SmallCat} {P Q : PshObj C} {f g : PshMor P Q}
    (h : ∀ X x, f.app X x = g.app X x) : f = g := by
  cases f; cases g
  congr
  funext X x
  exact h X x

theorem coPshMor_ext {C : SmallCat} {P Q : CoPshObj C} {f g : CoPshMor P Q}
    (h : ∀ X x, f.app X x = g.app X x) : f = g := by
  cases f; cases g
  congr
  funext X x
  exact h X x

/-- build an iso from mutually inverse maps -/
def mkIso {C : SmallCat} {P Q : PshObj C} (f : PshMor P Q) (g : PshMor Q P)
    (h1 : ∀ X x, f.app X (g.app X x) = x) (h2 : ∀ X x, g.app X (f.app X x) = x) :
    PshIso P Q where
  hom := f
  inv := g
  hom_inv := pshMor_ext h1
  inv_hom := pshMor_ext h2

/-! Yoneda fully faithful -/

theorem yoneda_ff (D : SmallCat) (X Y : D.Obj) :
    ∃ inv : PshMor ((yoneda D).obj X) ((yoneda D).obj Y) → D.Hom X Y,
      (∀ f, inv ((yoneda D).map f) = f) ∧ (∀ g, (yoneda D).map (inv g) = g) := by
  refine ⟨fun α => α.app X (D.id X), fun f => D.comp_id f, fun g => pshMor_ext ?_⟩
  intro Z (h : D.Hom Z X)
  show D.comp (g.app X (D.id X)) h = g.app Z h
  have := g.nat h (D.id X)
  change g.app Z (D.comp (D.id X) h) = D.comp (g.app X (D.id X)) h at this
  rw [D.id_comp] at this
  exact this.symm

def yTermIso (D : SmallCat) (hD : HasFinLim D) :
    PshIso ((yoneda D).obj hD.term) (pshTerm D) :=
  mkIso ⟨fun _ _ => PUnit.unit, fun _ _ => rfl⟩
    ⟨fun X _ => hD.isTerm.to X, fun f x => by
      show hD.isTerm.to _ = D.comp (hD.isTerm.to _) f
      exact (hD.isTerm.uniq _ _).symm⟩
    (fun _ _ => rfl) (fun X x => (hD.isTerm.uniq X x).symm)

theorem yoneda_lex (D : SmallCat) (hD : HasFinLim D) :
    Nonempty (DiagPreservesFinLim hD (yoneda D)) := by
  refine ⟨⟨yTermIso D hD, ?_, ?_⟩⟩
  · intro X Y
    let P := hD.isProd X Y
    refine ⟨mkIso ⟨fun _ x => (D.comp P.fst x, D.comp P.snd x), fun f x => ?_⟩
      ⟨fun _ x => P.lift x.1 x.2, fun f x => ?_⟩ ?_ ?_, fun _ _ => rfl⟩
    · show (D.comp P.fst (D.comp x f), D.comp P.snd (D.comp x f)) =
        (D.comp (D.comp P.fst x) f, D.comp (D.comp P.snd x) f)
      erw [D.assoc, D.assoc]
    · show P.lift (D.comp x.1 f) (D.comp x.2 f) = D.comp (P.lift x.1 x.2) f
      erw [P.uniq (D.comp (P.lift x.1 x.2) f)]
      erw [← D.assoc, ← D.assoc, P.fst_lift, P.snd_lift]
    · intro Z x
      show (D.comp P.fst (P.lift x.1 x.2), D.comp P.snd (P.lift x.1 x.2)) = x
      erw [P.fst_lift, P.snd_lift]
      rfl
    · intro Z x
      exact (P.uniq x).symm
  · intro X Y f g
    let E := hD.isEq f g
    refine ⟨mkIso ⟨fun _ x => ⟨D.comp E.ι x, ?_⟩, fun u x => ?_⟩
      ⟨fun _ x => E.lift x.1 x.2, fun u x => ?_⟩ ?_ ?_, fun _ _ => rfl⟩
    · show D.comp f (D.comp E.ι x) = D.comp g (D.comp E.ι x)
      erw [← D.assoc, ← D.assoc, E.cond]
    · apply Subtype.ext
      show D.comp E.ι (D.comp x u) = D.comp (D.comp E.ι x) u
      erw [D.assoc]
    · show E.lift (D.comp x.1 u) _ = D.comp (E.lift x.1 x.2) u
      have h1 : D.comp f (D.comp E.ι (D.comp (E.lift x.1 x.2) u)) =
          D.comp g (D.comp E.ι (D.comp (E.lift x.1 x.2) u)) := by
        rw [← D.assoc f E.ι, ← D.assoc g E.ι, E.cond]
      erw [E.uniq (D.comp (E.lift x.1 x.2) u) h1]
      congr 1
      erw [← D.assoc, E.ι_lift]
    · intro Z x
      apply Subtype.ext
      exact E.ι_lift x.1 x.2
    · intro Z x
      exact (E.uniq x (by erw [← D.assoc, ← D.assoc, E.cond])).symm

/-! coYoneda fully faithful -/

theorem coYoneda_ff (C : SmallCat) (X Y : C.Obj) :
    ∃ inv : (freeLexCat C).Hom ((coYoneda C).obj X) ((coYoneda C).obj Y) → C.Hom X Y,
      (∀ f, inv ((coYoneda C).map f) = f) ∧ (∀ g, (coYoneda C).map (inv g) = g) := by
  let ev : (realize (repDiag C X)).val Y → C.Hom X Y :=
    Quot.lift (fun p => p.2) (fun _ _ h => match h with | RealizeRel.edge e _ => Fin.elim0 e)
  refine ⟨fun g => ev (g.app Y (Quot.mk _ ⟨(⟨0, Nat.zero_lt_one⟩ : Fin 1), C.id Y⟩)), ?_, ?_⟩
  · intro f
    show C.comp (C.id Y) f = f
    exact C.id_comp f
  · intro g
    change CoPshMor (realize (repDiag C Y)) (realize (repDiag C X)) at g
    apply coPshMor_ext
    intro Z x
    induction x using Quot.ind with
    | _ p =>
      obtain ⟨⟨iv, hiv⟩, h⟩ := p
      change iv < 1 at hiv
      obtain rfl : iv = 0 := by omega
      change C.Hom Y Z at h
      let e0 : (realize (repDiag C Y)).val Y :=
        Quot.mk (RealizeRel (repDiag C Y) Y) (⟨⟨0, Nat.zero_lt_one⟩, C.id Y⟩ : Σ _ : Fin 1, C.Hom Y Y)
      let eh : (realize (repDiag C Y)).val Z :=
        Quot.mk (RealizeRel (repDiag C Y) Z) (⟨⟨0, hiv⟩, h⟩ : Σ _ : Fin 1, C.Hom Y Z)
      have e1 : eh = (realize (repDiag C Y)).map h e0 := by
        show _ = Quot.mk (RealizeRel (repDiag C Y) Z)
          (⟨⟨0, Nat.zero_lt_one⟩, C.comp h (C.id Y)⟩ : Σ _ : Fin 1, C.Hom Y Z)
        rw [C.comp_id]
      have key : g.app Z eh = (realize (repDiag C X)).map h (g.app Y e0) := by
        rw [e1]; exact g.nat h _
      change coYonedaApp (ev (g.app Y e0)) Z eh = g.app Z eh
      rw [key]
      generalize g.app Y e0 = w
      induction w using Quot.ind with
      | _ q =>
        obtain ⟨⟨jv, hjv⟩, k⟩ := q
        change jv < 1 at hjv
        obtain rfl : jv = 0 := by omega
        rfl


/-! Generic presheaf helpers -/

noncomputable def isoOfBij {C : SmallCat} {P Q : PshObj C} (f : PshMor P Q)
    (hb : ∀ X, Function.Bijective (f.app X)) : PshIso P Q :=
  let e : ∀ X, P.val X ≃ Q.val X := fun X => Equiv.ofBijective _ (hb X)
  mkIso f ⟨fun X x => (e X).symm x, fun {X Y} u x => by
      apply (e X).injective
      rw [Equiv.apply_symm_apply]
      show Q.map u x = f.app X (P.map u ((e Y).symm x))
      rw [f.nat]
      congr 1
      exact ((e Y).apply_symm_apply x).symm⟩
    (fun X x => (e X).apply_symm_apply x) (fun X x => (e X).symm_apply_apply x)

theorem iso_hom_inv_app {C : SmallCat} {P Q : PshObj C} (i : PshIso P Q) (X : C.Obj)
    (x : Q.val X) : i.hom.app X (i.inv.app X x) = x := by
  have := congrArg (fun m : PshMor Q Q => m.app X x) i.hom_inv
  exact this

theorem iso_inv_hom_app {C : SmallCat} {P Q : PshObj C} (i : PshIso P Q) (X : C.Obj)
    (x : P.val X) : i.inv.app X (i.hom.app X x) = x := by
  have := congrArg (fun m : PshMor P P => m.app X x) i.inv_hom
  exact this

def pshPair {C : SmallCat} {R P Q : PshObj C} (α : PshMor R P) (β : PshMor R Q) :
    PshMor R (pshProd P Q) where
  app X x := (α.app X x, β.app X x)
  nat f x := by
    show (α.app _ (R.map f x), β.app _ (R.map f x)) = (P.map f (α.app _ x), Q.map f (β.app _ x))
    rw [α.nat, β.nat]

theorem assocA {C : SmallCat} {A B B' T E E' : C.Obj} (x : C.Hom B T) (y : C.Hom A B)
    (x' : C.Hom B' T) (y' : C.Hom A B') (i : C.Hom E A) (j : C.Hom E' E)
    (h : C.comp (C.comp x y) i = C.comp (C.comp x' y') i) :
    C.comp x (C.comp y (C.comp i j)) = C.comp x' (C.comp y' (C.comp i j)) := by
  rw [← C.assoc y, ← C.assoc x, ← C.assoc x y, h, C.assoc x', C.assoc, C.assoc]

theorem assocB {C : SmallCat} {A B B' T E E' : C.Obj} (x : C.Hom B T) (y : C.Hom A B)
    (x' : C.Hom B' T) (y' : C.Hom A B') (i : C.Hom E A) (j : C.Hom E' E)
    (h : C.comp (C.comp x (C.comp y i)) j = C.comp (C.comp x' (C.comp y' i)) j) :
    C.comp x (C.comp y (C.comp i j)) = C.comp x' (C.comp y' (C.comp i j)) := by
  rw [← C.assoc y, ← C.assoc x, h, C.assoc x', C.assoc y']

section diac
variable {D S : SmallCat} (F : DiagFunc D S)

theorem Fcomp {X Y Z : D.Obj} (g : D.Hom Y Z) (f : D.Hom X Y) (s : S.Obj) (y : (F.obj X).val s) :
    (F.map (D.comp g f)).app s y = (F.map g).app s ((F.map f).app s y) := by
  rw [F.map_comp]; rfl

theorem Fid (X : D.Obj) (s : S.Obj) (y : (F.obj X).val s) : (F.map (D.id X)).app s y = y := by
  rw [F.map_id]; rfl

def tk {P : PshObj D} {s : S.Obj} (d : D.Obj) (p : P.val d) (y : (F.obj d).val s) :
    ((diaconescuInv F).obj P).val s := Quot.mk _ ⟨d, p, y⟩

theorem tk_step {P : PshObj D} {s : S.Obj} {d d' : D.Obj} (f : D.Hom d d') (x : P.val d')
    (y : (F.obj d).val s) : tk F d (P.map f x) y = tk F d' x ((F.map f).app s y) :=
  Quot.sound (TensorRel.step f x y)

theorem tk_surj {P : PshObj D} {s : S.Obj} (x : ((diaconescuInv F).obj P).val s) :
    ∃ d p y, x = tk F (P := P) d p y := by
  induction x using Quot.ind with
  | _ a => exact ⟨a.1, a.2.1, a.2.2, rfl⟩

/-- span relation -/
def Sp (P : PshObj D) (s : S.Obj) (d : D.Obj) (p : P.val d) (y : (F.obj d).val s)
    (d' : D.Obj) (p' : P.val d') (y' : (F.obj d').val s) : Prop :=
  ∃ (e : D.Obj) (z : (F.obj e).val s) (f : D.Hom e d) (g : D.Hom e d'),
    (F.map f).app s z = y ∧ (F.map g).app s z = y' ∧ P.map f p = P.map g p'

def coYonHom (d : D.Obj) : PshMor ((diaconescuInv F).obj ((yoneda D).obj d)) (F.obj d) where
  app s := Quot.lift (fun a => (F.map a.2.1).app s a.2.2) (by
    intro a b h
    cases h with
    | step f x y =>
      exact Fcomp F (X := _) (Y := _) (Z := d) x f s y)
  nat u x := by
    induction x using Quot.ind with
    | _ a => exact (F.map a.2.1).nat u a.2.2

def coYonIsoApp (d : D.Obj) : PshIso ((diaconescuInv F).obj ((yoneda D).obj d)) (F.obj d) :=
  mkIso (coYonHom F d) ⟨fun s y => tk F d (D.id d) y, fun _ _ => rfl⟩
    (fun s y => Fid F d s y)
    (fun s x => by
      induction x using Quot.ind with
      | _ a =>
        obtain ⟨d', h, y⟩ := a
        change D.Hom d' d at h
        have e1 := tk_step F (P := (yoneda D).obj d) (s := s) h (D.id d) y
        have e2 : ((yoneda D).obj d).map h (D.id d) = h := D.id_comp h
        rw [e2] at e1
        exact e1.symm)

def coYonIso : DiagNatIso (compPshDiag (diaconescuInv F) (yoneda D)) F where
  app d := coYonIsoApp F d
  nat {X Y} f := by
    apply pshMor_ext; intro s x
    induction x using Quot.ind with
    | _ a =>
      obtain ⟨d', h, y⟩ := a
      exact Fcomp F (Z := Y) f h s y

variable {F} (hD : HasFinLim D) (hF : DiagPreservesFinLim hD F)
include hF

theorem fl_prod {s : S.Obj} {d d' : D.Obj} (y : (F.obj d).val s) (y' : (F.obj d').val s) :
    ∃ z : (F.obj (hD.prod d d')).val s, (F.map (hD.isProd d d').fst).app s z = y ∧
      (F.map (hD.isProd d d').snd).app s z = y' := by
  obtain ⟨iso, hiso⟩ := hF.prodIso d d'
  refine ⟨iso.inv.app s (y, y'), ?_⟩
  have := iso_hom_inv_app iso s (y, y')
  rw [hiso] at this
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem fl_eq {s : S.Obj} {d d' : D.Obj} (f g : D.Hom d d') (y : (F.obj d).val s)
    (h : (F.map f).app s y = (F.map g).app s y) :
    ∃ z : (F.obj (hD.eqObj f g)).val s, (F.map (hD.isEq f g).ι).app s z = y := by
  obtain ⟨iso, hiso⟩ := hF.eqIso f g
  refine ⟨iso.inv.app s ⟨y, h⟩, ?_⟩
  have := congrArg Subtype.val
    (iso_hom_inv_app iso s (⟨y, h⟩ : (pshEq (F.map f) (F.map g)).val s))
  rw [← hiso]
  exact this

theorem fl_term_sub (s : S.Obj) (a b : (F.obj hD.term).val s) : a = b := by
  rw [← iso_inv_hom_app hF.termIso s a, ← iso_inv_hom_app hF.termIso s b]
  rfl

theorem sp_trans {P : PshObj D} {s : S.Obj} {d1 d2 d3 : D.Obj} {p1 : P.val d1} {p2 : P.val d2}
    {p3 : P.val d3} {y1 : (F.obj d1).val s} {y2 : (F.obj d2).val s} {y3 : (F.obj d3).val s}
    (h1 : Sp F P s d1 p1 y1 d2 p2 y2) (h2 : Sp F P s d2 p2 y2 d3 p3 y3) :
    Sp F P s d1 p1 y1 d3 p3 y3 := by
  obtain ⟨e1, z1, f1, g1, hf1, hg1, hp1⟩ := h1
  obtain ⟨e2, z2, f2, g2, hf2, hg2, hp2⟩ := h2
  obtain ⟨w, hw1, hw2⟩ := fl_prod hD hF z1 z2
  let pr := hD.isProd e1 e2
  have hc : (F.map (D.comp g1 pr.fst)).app s w = (F.map (D.comp f2 pr.snd)).app s w := by
    rw [Fcomp, Fcomp, hw1, hw2, hg1, hf2]
  obtain ⟨v, hv⟩ := fl_eq hD hF _ _ w hc
  let E := hD.isEq (D.comp g1 pr.fst) (D.comp f2 pr.snd)
  refine ⟨_, v, D.comp f1 (D.comp pr.fst E.ι), D.comp g2 (D.comp pr.snd E.ι), ?_, ?_, ?_⟩
  · rw [Fcomp, Fcomp, hv, hw1, hf1]
  · rw [Fcomp, Fcomp, hv, hw2, hg2]
  · rw [P.map_comp, hp1, ← P.map_comp, ← D.assoc, E.cond, D.assoc, P.map_comp, hp2,
      ← P.map_comp]

theorem eqvGen_sp {P : PshObj D} {s : S.Obj} {a b : Σ d : D.Obj, P.val d × (F.obj d).val s}
    (h : Relation.EqvGen (TensorRel P F s) a b) :
    Sp F P s a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 := by
  induction h with
  | rel a b r =>
    cases r with
    | step f x y0 =>
      exact ⟨_, y0, D.id _, f, Fid F _ _ _, rfl, by rw [P.map_id]⟩
  | refl a => exact ⟨a.1, a.2.2, D.id _, D.id _, Fid F _ _ _, Fid F _ _ _, rfl⟩
  | symm a b _ ih =>
    obtain ⟨e, z, f, g, h1, h2, h3⟩ := ih
    exact ⟨e, z, g, f, h2, h1, h3.symm⟩
  | trans a b c _ _ ih1 ih2 => exact sp_trans hD hF ih1 ih2

theorem tk_eq_iff {P : PshObj D} {s : S.Obj} {d d' : D.Obj} (p : P.val d) (y : (F.obj d).val s)
    (p' : P.val d') (y' : (F.obj d').val s) :
    tk F d p y = tk F d' p' y' ↔ Sp F P s d p y d' p' y' := by
  constructor
  · intro h
    exact eqvGen_sp hD hF (Quot.eqvGen_exact h)
  · rintro ⟨e, z, f, g, h1, h2, h3⟩
    rw [← h1, ← h2, ← tk_step, ← tk_step, h3]


theorem combine {s : S.Obj} {d1 d2 e e' : D.Obj} {y1 : (F.obj d1).val s} {y2 : (F.obj d2).val s}
    (z : (F.obj e).val s) (f : D.Hom e d1) (g : D.Hom e d2)
    (hf : (F.map f).app s z = y1) (hg : (F.map g).app s z = y2)
    (z' : (F.obj e').val s) (f' : D.Hom e' d1) (g' : D.Hom e' d2)
    (hf' : (F.map f').app s z' = y1) (hg' : (F.map g').app s z' = y2) :
    ∃ (E : D.Obj) (w : (F.obj E).val s) (k1 : D.Hom E e) (k2 : D.Hom E e'),
      (F.map k1).app s w = z ∧ (F.map k2).app s w = z' ∧
      D.comp f k1 = D.comp f' k2 ∧ D.comp g k1 = D.comp g' k2 := by
  obtain ⟨w0, hw1, hw2⟩ := fl_prod hD hF z z'
  let pr := hD.isProd e e'
  have c1 : (F.map (D.comp f pr.fst)).app s w0 = (F.map (D.comp f' pr.snd)).app s w0 := by
    rw [Fcomp, Fcomp, hw1, hw2, hf, hf']
  obtain ⟨w1, hv1⟩ := fl_eq hD hF _ _ w0 c1
  let E1 := hD.isEq (D.comp f pr.fst) (D.comp f' pr.snd)
  have c2 : (F.map (D.comp g (D.comp pr.fst E1.ι))).app s w1 =
      (F.map (D.comp g' (D.comp pr.snd E1.ι))).app s w1 := by
    rw [Fcomp, Fcomp, Fcomp, Fcomp, hv1, hw1, hw2, hg, hg']
  obtain ⟨w2, hv2⟩ := fl_eq hD hF _ _ w1 c2
  let E2 := hD.isEq (D.comp g (D.comp pr.fst E1.ι)) (D.comp g' (D.comp pr.snd E1.ι))
  refine ⟨_, w2, D.comp pr.fst (D.comp E1.ι E2.ι), D.comp pr.snd (D.comp E1.ι E2.ι), ?_, ?_, ?_, ?_⟩
  · rw [Fcomp, Fcomp, hv2, hv1, hw1]
  · rw [Fcomp, Fcomp, hv2, hv1, hw2]
  · exact assocA _ _ _ _ _ _ E1.cond
  · exact assocB _ _ _ _ _ _ E2.cond

/-- the right adjoint -/
def dirObj (X : PshObj S) : PshObj D where
  val d := PshMor (F.obj d) X
  map f η := pshComp η (F.map f)
  map_id η := by
    apply pshMor_ext; intro s y
    show η.app s ((F.map (D.id _)).app s y) = η.app s y
    rw [Fid]
  map_comp g f η := by
    apply pshMor_ext; intro s y
    show η.app s ((F.map (D.comp g f)).app s y) = η.app s ((F.map g).app s ((F.map f).app s y))
    rw [Fcomp]

def dirF : PshFunc S D where
  obj := dirObj (F := F)
  map v := ⟨fun _ η => pshComp v η, fun _ _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def adjTo' {P : PshObj D} {X : PshObj S} (φ : PshMor ((diaconescuInv F).obj P) X) :
    PshMor P (dirObj (F := F) X) where
  app d p := ⟨fun s y => φ.app s (tk F d p y), fun u y => φ.nat u (tk F d p y)⟩
  nat f p := by
    apply pshMor_ext; intro s y
    show φ.app s (tk F _ (P.map f p) y) = φ.app s (tk F _ p ((F.map f).app s y))
    rw [tk_step]

def adjFrom' {P : PshObj D} {X : PshObj S} (ψ : PshMor P (dirObj (F := F) X)) :
    PshMor ((diaconescuInv F).obj P) X where
  app s := Quot.lift (fun a => (ψ.app a.1 a.2.1).app s a.2.2) (by
    intro a b h
    cases h with
    | step f x y =>
      show (ψ.app _ (P.map f x)).app s y = (ψ.app _ x).app s ((F.map f).app s y)
      rw [ψ.nat]; rfl)
  nat u x := by
    induction x using Quot.ind with
    | _ a => exact (ψ.app a.1 a.2.1).nat u a.2.2

noncomputable def diacLex : PshPreservesFinLim (diaconescuInv F) where
  termIso := by
    refine isoOfBij ⟨fun _ _ => PUnit.unit, fun _ _ => rfl⟩ (fun s => ⟨?_, ?_⟩)
    · have key : ∀ x : ((diaconescuInv F).obj (pshTerm D)).val s,
          x = tk F hD.term PUnit.unit (hF.termIso.inv.app s PUnit.unit) := by
        intro x
        obtain ⟨d, p, y, rfl⟩ := tk_surj F x
        have := tk_step F (P := pshTerm D) (hD.isTerm.to d) PUnit.unit y
        refine this.trans ?_
        rw [fl_term_sub hD hF s ((F.map (hD.isTerm.to d)).app s y)]
      intro a b _
      rw [key a, key b]
    · intro u
      exact ⟨tk F hD.term PUnit.unit (hF.termIso.inv.app s PUnit.unit), rfl⟩
  prodIso P Q := by
    refine ⟨isoOfBij (pshPair ((diaconescuInv F).map (pshFst P Q))
      ((diaconescuInv F).map (pshSnd P Q))) (fun s => ⟨?_, ?_⟩), fun _ _ => rfl⟩
    · intro x1 x2 h
      obtain ⟨d1, ⟨p1, q1⟩, y1, rfl⟩ := tk_surj F x1
      obtain ⟨d2, ⟨p2, q2⟩, y2, rfl⟩ := tk_surj F x2
      have h1 : tk F d1 p1 y1 = tk F d2 p2 y2 := congrArg Prod.fst h
      have h2 : tk F d1 q1 y1 = tk F d2 q2 y2 := congrArg Prod.snd h
      obtain ⟨e, z, f, g, hf, hg, hp⟩ := (tk_eq_iff hD hF _ _ _ _).1 h1
      obtain ⟨e', z', f', g', hf', hg', hq⟩ := (tk_eq_iff hD hF _ _ _ _).1 h2
      obtain ⟨E, w, k1, k2, hk1, hk2, c1, c2⟩ := combine hD hF z f g hf hg z' f' g' hf' hg'
      refine (tk_eq_iff hD hF _ _ _ _).2 ⟨E, w, D.comp f k1, D.comp g k1, ?_, ?_, ?_⟩
      · rw [Fcomp, hk1, hf]
      · rw [Fcomp, hk1, hg]
      · show (P.map _ p1, Q.map _ q1) = (P.map _ p2, Q.map _ q2)
        rw [P.map_comp, P.map_comp, hp, c1, c2, Q.map_comp, Q.map_comp, hq]
    · rintro ⟨x1, x2⟩
      obtain ⟨d1, p1, y1, rfl⟩ := tk_surj F x1
      obtain ⟨d2, p2, y2, rfl⟩ := tk_surj F x2
      obtain ⟨w, hw1, hw2⟩ := fl_prod hD hF y1 y2
      refine ⟨tk F (P := pshProd P Q) (hD.prod d1 d2)
        (P.map (hD.isProd d1 d2).fst p1, Q.map (hD.isProd d1 d2).snd p2) w, ?_⟩
      show (tk F _ (P.map _ p1) w, tk F _ (Q.map _ p2) w) = _
      rw [tk_step, tk_step, hw1, hw2]
  eqIso {P Q} α β := by
    refine ⟨isoOfBij ⟨fun s x => ⟨((diaconescuInv F).map (pshEqIncl α β)).app s x, ?_⟩,
      fun u x => ?_⟩ (fun s => ⟨?_, ?_⟩), fun _ _ => rfl⟩
    · obtain ⟨d, ⟨p, hp⟩, y, rfl⟩ := tk_surj F x
      show tk F d (α.app d p) y = tk F d (β.app d p) y
      rw [hp]
    · apply Subtype.ext
      exact ((diaconescuInv F).map (pshEqIncl α β)).nat u x
    · intro x1 x2 h
      obtain ⟨d1, ⟨p1, hp1⟩, y1, rfl⟩ := tk_surj F x1
      obtain ⟨d2, ⟨p2, hp2⟩, y2, rfl⟩ := tk_surj F x2
      have h1 : tk F d1 p1 y1 = tk F d2 p2 y2 := congrArg Subtype.val h
      obtain ⟨e, z, f, g, hf, hg, hp⟩ := (tk_eq_iff hD hF _ _ _ _).1 h1
      exact (tk_eq_iff hD hF _ _ _ _).2 ⟨e, z, f, g, hf, hg, Subtype.ext hp⟩
    · rintro ⟨x, hx⟩
      obtain ⟨d, p, y, rfl⟩ := tk_surj F x
      have hx' : tk F d (α.app d p) y = tk F d (β.app d p) y := hx
      obtain ⟨e, z, f, g, hf, hg, hq⟩ := (tk_eq_iff hD hF _ _ _ _).1 hx'
      have hfz : (F.map f).app s z = (F.map g).app s z := hf.trans hg.symm
      obtain ⟨w, hw⟩ := fl_eq hD hF f g z hfz
      let E := hD.isEq f g
      have hmem : α.app _ (P.map (D.comp f E.ι) p) = β.app _ (P.map (D.comp f E.ι) p) := by
        rw [α.nat, β.nat, Q.map_comp, Q.map_comp, hq, ← Q.map_comp, ← Q.map_comp, E.cond]
      refine ⟨tk F (P := pshEq α β) _ ⟨P.map (D.comp f E.ι) p, hmem⟩ w, ?_⟩
      apply Subtype.ext
      show tk F _ (P.map (D.comp f E.ι) p) w = tk F d p y
      rw [tk_step, Fcomp, hw, hf]

noncomputable def geomOf : GeomMor S D where
  inv := diaconescuInv F
  dir := dirF (F := F)
  adjTo := adjTo'
  adjFrom := adjFrom'
  adj_left_inv f := by
    apply pshMor_ext; intro s x
    induction x using Quot.ind with
    | _ a => rfl
  adj_right_inv g := rfl
  adj_nat_left u f := rfl
  adj_nat_right f v := rfl
  inv_finLim := diacLex hD hF

end diac

theorem part3c {D : SmallCat} (hD : HasFinLim D) (S : SmallCat) (F : DiagFunc D S)
    (hF : DiagPreservesFinLim hD F) : ∃ g : GeomMor S D,
      g.inv = diaconescuInv F ∧ Nonempty (DiagNatIso (compPshDiag g.inv (yoneda D)) F) :=
  ⟨geomOf hD hF, rfl, ⟨coYonIso F⟩⟩

/-! Part 3(d) -/

section conv
variable {D S : SmallCat}

theorem Φcomp_app (Φ : PshFunc D S) {P Q R : PshObj D} (g : PshMor Q R) (f : PshMor P Q)
    (s : S.Obj) (x : (Φ.obj P).val s) :
    (Φ.map (pshComp g f)).app s x = (Φ.map g).app s ((Φ.map f).app s x) := by
  rw [Φ.map_comp]; rfl

theorem Φid_app (Φ : PshFunc D S) (P : PshObj D) (s : S.Obj) (x : (Φ.obj P).val s) :
    (Φ.map (pshId P)).app s x = x := by
  rw [Φ.map_id]; rfl

def yel {P : PshObj D} {d : D.Obj} (p : P.val d) : PshMor ((yoneda D).obj d) P where
  app d' h := P.map h p
  nat f h := P.map_comp h f p

variable (g : GeomMor S D)

abbrev FF (g : GeomMor S D) : DiagFunc D S := compPshDiag g.inv (yoneda D)

def cmp (P : PshObj D) : PshMor ((diaconescuInv (FF g)).obj P) (g.inv.obj P) where
  app s := Quot.lift (fun a => (g.inv.map (yel a.2.1)).app s a.2.2) (by
    intro a b h
    cases h with
    | step f x y =>
      show (g.inv.map (yel (P.map f x))).app s y =
        (g.inv.map (yel x)).app s ((g.inv.map ((yoneda D).map f)).app s y)
      have e : g.inv.map (yel (P.map f x)) = g.inv.map (pshComp (yel x) ((yoneda D).map f)) :=
        congrArg _ (pshMor_ext fun d' h => (P.map_comp f h x).symm)
      exact (congrArg (fun m => PshMor.app m s y) e).trans (Φcomp_app g.inv _ _ s y))
  nat u x := by
    induction x using Quot.ind with
    | _ a => exact (g.inv.map (yel a.2.1)).nat u a.2.2

def iota {P : PshObj D} {d : D.Obj} (p : P.val d) :
    PshMor (g.inv.obj ((yoneda D).obj d)) ((diaconescuInv (FF g)).obj P) where
  app s y := tk (FF g) d p y
  nat _ _ := rfl

def sig (P : PshObj D) : PshMor P (g.dir.obj ((diaconescuInv (FF g)).obj P)) where
  app d p := (g.adjTo (iota g p)).app d (D.id d)
  nat {d' d} f p := by
    have e1 : iota g (P.map f p) = pshComp (iota g p) (g.inv.map ((yoneda D).map f)) := by
      apply pshMor_ext; intro s y
      exact tk_step (FF g) f p y
    rw [e1, g.adj_nat_left]
    show (g.adjTo (iota g p)).app d' (D.comp f (D.id d')) = _
    rw [← (g.adjTo (iota g p)).nat f (D.id d)]
    exact congrArg ((g.adjTo (iota g p)).app d') ((D.comp_id f).trans (D.id_comp f).symm)

def rho (P : PshObj D) : PshMor (g.inv.obj P) ((diaconescuInv (FF g)).obj P) :=
  g.adjFrom (sig g P)

theorem adjFrom_nat_left {P' P : PshObj D} {X : PshObj S} (u : PshMor P' P)
    (f : PshMor P (g.dir.obj X)) : g.adjFrom (pshComp f u) = pshComp (g.adjFrom f) (g.inv.map u) := by
  have := g.adj_nat_left u (g.adjFrom f)
  rw [g.adj_right_inv] at this
  rw [← this, g.adj_left_inv]

theorem sig_yel {P : PshObj D} {d : D.Obj} (p : P.val d) :
    pshComp (sig g P) (yel p) = g.adjTo (iota g p) := by
  apply pshMor_ext; intro d' h
  show (g.adjTo (iota g (P.map h p))).app d' (D.id d') = (g.adjTo (iota g p)).app d' h
  have e1 : iota g (P.map h p) = pshComp (iota g p) (g.inv.map ((yoneda D).map h)) := by
    apply pshMor_ext; intro s y
    exact tk_step (FF g) h p y
  rw [e1, g.adj_nat_left]
  show (g.adjTo (iota g p)).app d' (D.comp h (D.id d')) = _
  exact congrArg ((g.adjTo (iota g p)).app d') (D.comp_id (h : D.Hom d' d))

theorem rho_cmp (P : PshObj D) (s : S.Obj) (x : ((diaconescuInv (FF g)).obj P).val s) :
    (rho g P).app s ((cmp g P).app s x) = x := by
  induction x using Quot.ind with
  | _ a =>
    obtain ⟨d, p, y⟩ := a
    show (g.adjFrom (sig g P)).app s ((g.inv.map (yel p)).app s y) = tk (FF g) d p y
    have := adjFrom_nat_left g (yel p) (sig g P)
    rw [sig_yel, g.adj_left_inv] at this
    have h2 := congrArg (fun m => PshMor.app m s y) this
    exact h2.symm

theorem cmp_rho (P : PshObj D) (s : S.Obj) (x : (g.inv.obj P).val s) :
    (cmp g P).app s ((rho g P).app s x) = x := by
  have key : pshComp (cmp g P) (rho g P) = pshId _ := by
    have e1 : g.adjTo (pshComp (cmp g P) (rho g P)) = g.adjTo (pshId (g.inv.obj P)) := by
      rw [rho, g.adj_nat_right, g.adj_right_inv]
      apply pshMor_ext; intro d p
      have e2 : g.adjTo (pshComp (cmp g P) (iota g p)) =
          pshComp (g.dir.map (cmp g P)) (g.adjTo (iota g p)) := g.adj_nat_right _ _
      have e3 : pshComp (cmp g P) (iota g p) = pshComp (pshId _) (g.inv.map (yel p)) := by
        apply pshMor_ext; intro s y; rfl
      rw [e3, g.adj_nat_left] at e2
      calc (pshComp (g.dir.map (cmp g P)) (sig g P)).app d p
          = (pshComp (g.dir.map (cmp g P)) (g.adjTo (iota g p))).app d (D.id d) := rfl
        _ = (pshComp (g.adjTo (pshId _)) (yel p)).app d (D.id d) := by rw [e2]
        _ = (g.adjTo (pshId _)).app d (P.map (D.id d) p) := rfl
        _ = _ := by rw [P.map_id]
    have := congrArg g.adjFrom e1
    rwa [g.adj_left_inv, g.adj_left_inv] at this
  exact congrArg (fun m => PshMor.app m s x) key

theorem cmp_nat {P Q : PshObj D} (u : PshMor P Q) :
    pshComp (cmp g Q) ((diaconescuInv (FF g)).map u) = pshComp (g.inv.map u) (cmp g P) := by
  apply pshMor_ext; intro s x
  induction x using Quot.ind with
  | _ a =>
    obtain ⟨d, p, y⟩ := a
    show (g.inv.map (yel (u.app d p))).app s y = (g.inv.map u).app s ((g.inv.map (yel p)).app s y)
    have e : g.inv.map (yel (u.app d p)) = g.inv.map (pshComp u (yel p)) :=
      congrArg _ (pshMor_ext fun d' h => (u.nat h p).symm)
    exact (congrArg (fun m => PshMor.app m s y) e).trans (Φcomp_app g.inv _ _ s y)

def convIso : PshNatIso g.inv (diaconescuInv (FF g)) where
  app P := mkIso (rho g P) (cmp g P) (rho_cmp g P) (cmp_rho g P)
  nat {P Q} u := by
    apply pshMor_ext; intro s x
    show (rho g Q).app s ((g.inv.map u).app s x) =
      ((diaconescuInv (FF g)).map u).app s ((rho g P).app s x)
    conv_lhs => rw [← cmp_rho g P s x]
    have := congrArg (fun m => PshMor.app m s ((rho g P).app s x)) (cmp_nat g u)
    change (rho g Q).app s ((pshComp (g.inv.map u) (cmp g P)).app s ((rho g P).app s x)) = _
    rw [← this]
    exact rho_cmp g Q s _

end conv

section complex
variable {C D S : SmallCat}

def isoMap (Φ : PshFunc D S) {P Q : PshObj D} (i : PshIso P Q) : PshIso (Φ.obj P) (Φ.obj Q) where
  hom := Φ.map i.hom
  inv := Φ.map i.inv
  hom_inv := by rw [← Φ.map_comp, i.hom_inv, Φ.map_id]
  inv_hom := by rw [← Φ.map_comp, i.inv_hom, Φ.map_id]

def isoComp {P Q R : PshObj S} (i : PshIso P Q) (j : PshIso Q R) : PshIso P R :=
  mkIso (pshComp j.hom i.hom) (pshComp i.inv j.inv)
    (fun X x => by
      show j.hom.app X (i.hom.app X (i.inv.app X (j.inv.app X x))) = x
      rw [iso_hom_inv_app, iso_hom_inv_app])
    (fun X x => by
      show i.inv.app X (j.inv.app X (j.hom.app X (i.hom.app X x))) = x
      rw [iso_inv_hom_app, iso_inv_hom_app])

def isoSymm {P Q : PshObj S} (i : PshIso P Q) : PshIso Q P :=
  ⟨i.inv, i.hom, i.inv_hom, i.hom_inv⟩

theorem compLex (Φ : PshFunc D S) (L : PshPreservesFinLim Φ) (hC : HasFinLim C)
    (K : DiagFunc C D) (hK : DiagPreservesFinLim hC K) :
    Nonempty (DiagPreservesFinLim hC (compPshDiag Φ K)) := by
  refine ⟨⟨isoComp (isoMap Φ hK.termIso) L.termIso, ?_, ?_⟩⟩
  · intro X Y
    obtain ⟨i, hi⟩ := hK.prodIso X Y
    obtain ⟨j, hj⟩ := L.prodIso (K.obj X) (K.obj Y)
    refine ⟨isoComp (isoMap Φ i) j, fun s (x : (Φ.obj (K.obj (hC.prod X Y))).val s) => ?_⟩
    show j.hom.app s ((Φ.map i.hom).app s x) = _
    rw [hj, ← Φcomp_app, ← Φcomp_app]
    have e1 : pshComp (pshFst (K.obj X) (K.obj Y)) i.hom = K.map (hC.isProd X Y).fst :=
      pshMor_ext fun s x => congrArg Prod.fst (hi s x)
    have e2 : pshComp (pshSnd (K.obj X) (K.obj Y)) i.hom = K.map (hC.isProd X Y).snd :=
      pshMor_ext fun s x => congrArg Prod.snd (hi s x)
    rw [e1, e2]
    rfl
  · intro X Y f g
    obtain ⟨i, hi⟩ := hK.eqIso f g
    obtain ⟨j, hj⟩ := L.eqIso (K.map f) (K.map g)
    refine ⟨isoComp (isoMap Φ i) j, fun s (x : (Φ.obj (K.obj (hC.eqObj f g))).val s) => ?_⟩
    show (j.hom.app s ((Φ.map i.hom).app s x)).1 = _
    rw [hj, ← Φcomp_app]
    have e1 : pshComp (pshEqIncl (K.map f) (K.map g)) i.hom = K.map (hC.isEq f g).ι :=
      pshMor_ext fun s x => hi s x
    rw [e1]
    rfl

end complex

theorem part3 : ∀ (D : SmallCat) (hD : HasFinLim D),
       (∀ X Y : D.Obj,
          ∃ inv : PshMor ((yoneda D).obj X) ((yoneda D).obj Y) → D.Hom X Y,
            (∀ f, inv ((yoneda D).map f) = f) ∧
            (∀ g, (yoneda D).map (inv g) = g)) ∧
       Nonempty (DiagPreservesFinLim hD (yoneda D)) ∧
       (∀ (S : SmallCat) (F : DiagFunc D S),
          DiagPreservesFinLim hD F →
          ∃ g : GeomMor S D,
            g.inv = diaconescuInv F ∧
            Nonempty (DiagNatIso (compPshDiag g.inv (yoneda D)) F)) ∧
       (∀ (S : SmallCat) (g : GeomMor S D),
          Nonempty (DiagPreservesFinLim hD (compPshDiag g.inv (yoneda D))) ∧
          Nonempty (PshNatIso g.inv (diaconescuInv (compPshDiag g.inv (yoneda D))))) := by
  intro D hD
  obtain ⟨hy⟩ := yoneda_lex D hD
  exact ⟨yoneda_ff D, ⟨hy⟩, fun S F hF => part3c hD S F hF,
    fun S g => ⟨compLex g.inv g.inv_finLim hD (yoneda D) hy, ⟨convIso g⟩⟩⟩

/-! Natural isomorphism algebra -/

section natiso
variable {C D S : SmallCat}

theorem natApp {F G : DiagFunc C S} (α : DiagNatIso F G) {X Y : C.Obj} (f : C.Hom X Y)
    (s : S.Obj) (x : (F.obj X).val s) :
    (α.app Y).hom.app s ((F.map f).app s x) = (G.map f).app s ((α.app X).hom.app s x) :=
  congrArg (fun m => PshMor.app m s x) (α.nat f)

theorem natApp_inv {F G : DiagFunc C S} (α : DiagNatIso F G) {X Y : C.Obj} (f : C.Hom X Y)
    (s : S.Obj) (x : (G.obj X).val s) :
    (α.app Y).inv.app s ((G.map f).app s x) = (F.map f).app s ((α.app X).inv.app s x) := by
  conv_lhs => rw [← iso_hom_inv_app (α.app X) s x, ← natApp α f s, iso_inv_hom_app]

def dnComp {F G H : DiagFunc C S} (α : DiagNatIso F G) (β : DiagNatIso G H) : DiagNatIso F H where
  app X := isoComp (α.app X) (β.app X)
  nat f := pshMor_ext fun s x => by
    show (β.app _).hom.app s ((α.app _).hom.app s ((F.map f).app s x)) = _
    rw [natApp α, natApp β]; rfl

def dnSymm {F G : DiagFunc C S} (α : DiagNatIso F G) : DiagNatIso G F where
  app X := isoSymm (α.app X)
  nat f := pshMor_ext fun s x => natApp_inv α f s x

def dnWhisker {F G : DiagFunc D S} (α : DiagNatIso F G) (J : SmallFunctor C D) :
    DiagNatIso (compDiagSmall F J) (compDiagSmall G J) where
  app X := α.app (J.obj X)
  nat f := α.nat (J.map f)

theorem pnApp {Φ Ψ : PshFunc D S} (α : PshNatIso Φ Ψ) {P Q : PshObj D} (u : PshMor P Q)
    (s : S.Obj) (x : (Φ.obj P).val s) :
    (α.app Q).hom.app s ((Φ.map u).app s x) = (Ψ.map u).app s ((α.app P).hom.app s x) :=
  congrArg (fun m => PshMor.app m s x) (α.nat u)

def pnComp {Φ Ψ Θ : PshFunc D S} (α : PshNatIso Φ Ψ) (β : PshNatIso Ψ Θ) : PshNatIso Φ Θ where
  app P := isoComp (α.app P) (β.app P)
  nat u := pshMor_ext fun s x => by
    show (β.app _).hom.app s ((α.app _).hom.app s ((Φ.map u).app s x)) = _
    rw [pnApp α, pnApp β]; rfl

def pnSymm {Φ Ψ : PshFunc D S} (α : PshNatIso Φ Ψ) : PshNatIso Ψ Φ where
  app P := isoSymm (α.app P)
  nat {P Q} u := pshMor_ext fun s x => by
    show (α.app Q).inv.app s ((Ψ.map u).app s x) = (Φ.map u).app s ((α.app P).inv.app s x)
    conv_lhs => rw [← iso_hom_inv_app (α.app P) s x, ← pnApp α u s, iso_inv_hom_app]

def diacMap {F F' : DiagFunc D S} (β : ∀ d, PshMor (F.obj d) (F'.obj d))
    (hβ : ∀ {X Y} (f : D.Hom X Y) (s : S.Obj) (x : (F.obj X).val s),
      (β Y).app s ((F.map f).app s x) = (F'.map f).app s ((β X).app s x))
    (P : PshObj D) : PshMor ((diaconescuInv F).obj P) ((diaconescuInv F').obj P) where
  app s := Quot.lift (fun a => tk F' a.1 a.2.1 ((β a.1).app s a.2.2)) (by
    intro a b h
    cases h with
    | step f x y =>
      show tk F' _ (P.map f x) _ = tk F' _ x _
      rw [tk_step, hβ])
  nat u x := by
    induction x using Quot.ind with
    | _ a =>
      show tk F' a.1 a.2.1 ((β a.1).app _ ((F.obj a.1).map u a.2.2)) =
        tk F' a.1 a.2.1 ((F'.obj a.1).map u ((β a.1).app _ a.2.2))
      rw [(β a.1).nat]

def diacIso {F F' : DiagFunc D S} (α : DiagNatIso F F') :
    PshNatIso (diaconescuInv F) (diaconescuInv F') where
  app P := mkIso (diacMap (fun d => (α.app d).hom) (fun f s x => natApp α f s x) P)
    (diacMap (fun d => (α.app d).inv) (fun f s x => natApp_inv α f s x) P)
    (fun s x => by
      induction x using Quot.ind with
      | _ a =>
        show tk F' a.1 a.2.1 ((α.app a.1).hom.app s ((α.app a.1).inv.app s a.2.2)) = _
        rw [iso_hom_inv_app]; rfl)
    (fun s x => by
      induction x using Quot.ind with
      | _ a =>
        show tk F a.1 a.2.1 ((α.app a.1).inv.app s ((α.app a.1).hom.app s a.2.2)) = _
        rw [iso_inv_hom_app]; rfl)
  nat u := pshMor_ext fun s x => by
    induction x using Quot.ind with
    | _ a => rfl

end natiso

/-- Part 4 follows from Part 2 and Part 3. -/
theorem part4_of_part2
    (P2 : ∀ (C : SmallCat),
       (∀ X Y : C.Obj,
          ∃ inv : (freeLexCat C).Hom ((coYoneda C).obj X) ((coYoneda C).obj Y) → C.Hom X Y,
            (∀ f, inv ((coYoneda C).map f) = f) ∧
            (∀ g, (coYoneda C).map (inv g) = g)) ∧
       ∃ hLex : HasFinLim (freeLexCat C),
         ∀ (S : SmallCat) (G : DiagFunc C S),
           Nonempty (DiagPreservesFinLim hLex (lexExt G)) ∧
           Nonempty (DiagNatIso (compDiagSmall (lexExt G) (coYoneda C)) G) ∧
           (∀ (K : DiagFunc (freeLexCat C) S),
              DiagPreservesFinLim hLex K →
              DiagNatIso (compDiagSmall K (coYoneda C)) G →
              Nonempty (DiagNatIso K (lexExt G)))) :
    ∀ (C S : SmallCat) (G : DiagFunc C S),
       (∃ g : GeomMor S (freeLexCat C),
          Nonempty (DiagNatIso (compPshDiag g.inv (doubleYoneda C)) G)) ∧
       (∀ (g₁ g₂ : GeomMor S (freeLexCat C)),
          DiagNatIso (compPshDiag g₁.inv (doubleYoneda C)) G →
          DiagNatIso (compPshDiag g₂.inv (doubleYoneda C)) G →
          Nonempty (PshNatIso g₁.inv g₂.inv)) := by
  intro C S G
  obtain ⟨-, hLex, H⟩ := P2 C
  obtain ⟨⟨hlexG⟩, ⟨isoG⟩, huniq⟩ := H S G
  refine ⟨⟨geomOf hLex hlexG, ⟨dnComp (dnWhisker (coYonIso (lexExt G)) (coYoneda C)) isoG⟩⟩, ?_⟩
  intro g₁ g₂ h₁ h₂
  obtain ⟨hy⟩ := yoneda_lex (freeLexCat C) hLex
  obtain ⟨l₁⟩ := compLex g₁.inv g₁.inv_finLim hLex (yoneda (freeLexCat C)) hy
  obtain ⟨l₂⟩ := compLex g₂.inv g₂.inv_finLim hLex (yoneda (freeLexCat C)) hy
  obtain ⟨a₁⟩ := huniq _ l₁ h₁
  obtain ⟨a₂⟩ := huniq _ l₂ h₂
  exact ⟨pnComp (convIso g₁) (pnComp (diacIso (dnComp a₁ (dnSymm a₂))) (pnSymm (convIso g₂)))⟩

/-! Part 2: lexExt G restricted along coYoneda is G -/

section lexrest
variable {C S : SmallCat} (G : DiagFunc C S)

def e0 (c : C.Obj) : (realize (repDiag C c)).val c :=
  Quot.mk (RealizeRel (repDiag C c) c) (⟨⟨0, Nat.zero_lt_one⟩, C.id c⟩ : Σ _ : Fin 1, C.Hom c c)

def lrHom (c : C.Obj) : PshMor ((lexExt G).obj (repDiag C c)) (G.obj c) where
  app s η := η.app c (e0 c)
  nat _ _ := rfl

def lrInvApp (c : C.Obj) (s : S.Obj) (y : (G.obj c).val s) : ((lexExt G).obj (repDiag C c)).val s where
  app Z := Quot.lift (fun p => (G.map p.2).app s y)
    (fun _ _ h => match h with | RealizeRel.edge e _ => Fin.elim0 e)
  nat {Z Z'} f x := by
    induction x using Quot.ind with
    | _ p => exact Fcomp G f p.2 s y

def lrInv (c : C.Obj) : PshMor (G.obj c) ((lexExt G).obj (repDiag C c)) where
  app s y := lrInvApp G c s y
  nat u y := coPshMor_ext fun Z x => by
    induction x using Quot.ind with
    | _ p => exact (G.map p.2).nat u y

theorem rep_eq {c Z : C.Obj} (h : C.Hom c Z) (hiv : 0 < 1) :
    (Quot.mk (RealizeRel (repDiag C c) Z)
      (⟨⟨0, Nat.zero_lt_one⟩, C.comp h (C.id c)⟩ : Σ _ : Fin 1, C.Hom c Z) :
      (realize (repDiag C c)).val Z) =
    Quot.mk (RealizeRel (repDiag C c) Z) (⟨⟨0, hiv⟩, h⟩ : Σ _ : Fin 1, C.Hom c Z) := by
  rw [C.comp_id]

theorem rep_eq2 {X Y : C.Obj} (f : C.Hom X Y) :
    (Quot.mk (RealizeRel (repDiag C X) Y)
      (⟨⟨0, Nat.zero_lt_one⟩, C.comp (C.id Y) f⟩ : Σ _ : Fin 1, C.Hom X Y) :
      (realize (repDiag C X)).val Y) =
    Quot.mk (RealizeRel (repDiag C X) Y)
      (⟨⟨0, Nat.zero_lt_one⟩, C.comp f (C.id X)⟩ : Σ _ : Fin 1, C.Hom X Y) := by
  rw [C.comp_id, C.id_comp]

def lrIso : DiagNatIso (compDiagSmall (lexExt G) (coYoneda C)) G where
  app c := mkIso (lrHom G c) (lrInv G c) (fun s y => Fid G c s y) (fun s η => by
    apply coPshMor_ext
    intro Z x
    induction x using Quot.ind with
    | _ p =>
      obtain ⟨⟨iv, hiv⟩, h⟩ := p
      change iv < 1 at hiv
      obtain rfl : iv = 0 := by omega
      change C.Hom c Z at h
      show (G.map h).app s (η.app c (e0 c)) = _
      have := η.nat h (e0 c)
      refine this.symm.trans ?_
      exact congrArg (η.app Z) (rep_eq h hiv))
  nat {X Y} f := pshMor_ext fun s η => by
    show η.app Y (Quot.mk _ ⟨_, C.comp (C.id Y) f⟩) = (G.map f).app s (η.app X (e0 X))
    have := η.nat f (e0 X)
    refine Eq.trans ?_ this
    exact congrArg (η.app Y) (rep_eq2 f)

end lexrest


/-! Part 2: finite limits in freeLexCat -/

section flim
variable {C : SmallCat}

def eltD (D : FinDiag C) (v : Fin D.n) : (realize D).val (D.obj v) :=
  Quot.mk (RealizeRel D (D.obj v)) ⟨v, C.id _⟩

theorem mk_eq_map (D : FinDiag C) {X : C.Obj} (v : Fin D.n) (k : C.Hom (D.obj v) X) :
    (Quot.mk (RealizeRel D X) ⟨v, k⟩ : (realize D).val X) = (realize D).map k (eltD D v) := by
  show _ = Quot.mk (RealizeRel D X) ⟨v, C.comp k (C.id _)⟩
  rw [C.comp_id]

theorem eltD_edge (D : FinDiag C) (e : Fin D.m) :
    (realize D).map (D.edge e) (eltD D (D.src e)) = eltD D (D.tgt e) := by
  show Quot.mk (RealizeRel D _) ⟨D.src e, C.comp (D.edge e) (C.id _)⟩ =
    Quot.mk (RealizeRel D _) ⟨D.tgt e, C.id _⟩
  have := Quot.sound (RealizeRel.edge (D := D) e (C.id _))
  rw [C.id_comp] at this
  rw [C.comp_id]
  exact this

def liftD (D : FinDiag C) (T : CoPshObj C) (a : ∀ v, T.val (D.obj v))
    (ha : ∀ e, T.map (D.edge e) (a (D.src e)) = a (D.tgt e)) : CoPshMor (realize D) T where
  app X := Quot.lift (fun p => T.map p.2 (a p.1)) (by
    intro x y h
    cases h with
    | edge e g =>
      show T.map (C.comp g (D.edge e)) (a (D.src e)) = T.map g (a (D.tgt e))
      rw [T.map_comp, ha])
  nat f x := by
    induction x using Quot.ind with
    | _ p => exact T.map_comp f p.2 (a p.1)

theorem liftD_elt (D : FinDiag C) (T : CoPshObj C) (a : ∀ v, T.val (D.obj v))
    (ha : ∀ e, T.map (D.edge e) (a (D.src e)) = a (D.tgt e)) (v : Fin D.n) :
    (liftD D T a ha).app _ (eltD D v) = a v := T.map_id _

theorem extD (D : FinDiag C) {T : CoPshObj C} (φ ψ : CoPshMor (realize D) T)
    (h : ∀ v, φ.app _ (eltD D v) = ψ.app _ (eltD D v)) : φ = ψ := by
  apply coPshMor_ext
  intro X x
  induction x using Quot.ind with
  | _ p =>
    obtain ⟨v, k⟩ := p
    rw [mk_eq_map, φ.nat, ψ.nat, h]

def cc {P Q T : CoPshObj C} (η : CoPshMor Q T) (φ : CoPshMor P Q) : CoPshMor P T where
  app X x := η.app X (φ.app X x)
  nat f x := by rw [φ.nat, η.nat]

theorem cc_app {P Q T : CoPshObj C} (η : CoPshMor Q T) (φ : CoPshMor P Q) (X : C.Obj)
    (x : P.val X) : (cc η φ).app X x = η.app X (φ.app X x) := rfl

theorem fcomp_app {X Y Z : FinDiag C} (g : (freeLexCat C).Hom Y Z) (f : (freeLexCat C).Hom X Y)
    (W : C.Obj) (x : (realize Z).val W) :
    ((freeLexCat C).comp g f).app W x = f.app W (g.app W x) := rfl

/-! general diagrams -/

structure GD (C : SmallCat) where
  V : Type
  E : Type
  src : E → V
  tgt : E → V
  obj : V → C.Obj
  edge : ∀ e, C.Hom (obj (src e)) (obj (tgt e))
  nV : Nat
  nE : Nat
  eV : V ≃ Fin nV
  eE : E ≃ Fin nE

def idC {a b : C.Obj} (h : a = b) : C.Hom a b := Eq.rec (motive := fun b _ => C.Hom a b) (C.id a) h

theorem idC_self {a : C.Obj} (h : a = a) : idC h = C.id a := rfl

theorem idC_trans {a b c : C.Obj} (h : a = b) (h' : b = c) :
    C.comp (idC h') (idC h) = idC (h.trans h') := by
  subst h; subst h'; exact C.id_comp _

theorem tmap_idC {T : CoPshObj C} {V : Type} (o : V → C.Obj) (a : ∀ v, T.val (o v)) {v v' : V}
    (h : v' = v) : T.map (idC (congrArg o h)) (a v') = a v := by
  subst h; exact T.map_id _

def toFin (G : GD C) : FinDiag C where
  n := G.nV
  m := G.nE
  src i := G.eV (G.src (G.eE.symm i))
  tgt i := G.eV (G.tgt (G.eE.symm i))
  obj w := G.obj (G.eV.symm w)
  edge i := C.comp (idC (congrArg G.obj (G.eV.symm_apply_apply (G.tgt (G.eE.symm i))).symm))
    (C.comp (G.edge (G.eE.symm i)) (idC (congrArg G.obj (G.eV.symm_apply_apply (G.src (G.eE.symm i))))))

def eltG (G : GD C) (v : G.V) : (realize (toFin G)).val (G.obj v) :=
  Quot.mk (RealizeRel (toFin G) (G.obj v)) ⟨G.eV v, idC (congrArg G.obj (G.eV.symm_apply_apply v))⟩

def liftG (G : GD C) (T : CoPshObj C) (a : ∀ v, T.val (G.obj v))
    (ha : ∀ e, T.map (G.edge e) (a (G.src e)) = a (G.tgt e)) : CoPshMor (realize (toFin G)) T :=
  liftD (toFin G) T (fun w => a (G.eV.symm w)) (fun i => by
    dsimp only [toFin]
    rw [T.map_comp, T.map_comp, tmap_idC G.obj a (G.eV.symm_apply_apply _), ha,
      tmap_idC G.obj a (G.eV.symm_apply_apply _).symm])

theorem liftG_elt (G : GD C) (T : CoPshObj C) (a : ∀ v, T.val (G.obj v))
    (ha : ∀ e, T.map (G.edge e) (a (G.src e)) = a (G.tgt e)) (v : G.V) :
    (liftG G T a ha).app _ (eltG G v) = a v :=
  tmap_idC G.obj a (G.eV.symm_apply_apply v)

theorem mk_congr (D : FinDiag C) {X : C.Obj} {w w' : Fin D.n} (h : w' = w) (k : C.Hom (D.obj w) X) :
    (Quot.mk (RealizeRel D X) ⟨w', C.comp k (idC (congrArg D.obj h))⟩ : (realize D).val X) =
      Quot.mk (RealizeRel D X) ⟨w, k⟩ := by
  subst h
  show Quot.mk (RealizeRel D X) ⟨w', C.comp k (C.id _)⟩ = _
  rw [C.comp_id]

theorem eltG_eq (G : GD C) (w : Fin G.nV) : eltG G (G.eV.symm w) = eltD (toFin G) w := by
  have := mk_congr (toFin G) (G.eV.apply_symm_apply w) (C.id _)
  rw [C.id_comp] at this
  exact this

theorem extG (G : GD C) {T : CoPshObj C} (φ ψ : CoPshMor (realize (toFin G)) T)
    (h : ∀ v, φ.app _ (eltG G v) = ψ.app _ (eltG G v)) : φ = ψ :=
  extD _ φ ψ (fun w => by
    have := h (G.eV.symm w)
    have e := eltG_eq G w
    rw [e] at this
    exact this)

theorem eltG_edge (G : GD C) (e : G.E) :
    (realize (toFin G)).map (G.edge e) (eltG G (G.src e)) = eltG G (G.tgt e) := by
  have key : ∀ i, (realize (toFin G)).map (G.edge (G.eE.symm i)) (eltG G (G.src (G.eE.symm i))) =
      eltG G (G.tgt (G.eE.symm i)) := by
    intro i
    have h1 : (realize (toFin G)).map ((toFin G).edge i) (eltD (toFin G) (G.eV (G.src (G.eE.symm i))))
        = eltD (toFin G) (G.eV (G.tgt (G.eE.symm i))) := eltD_edge (toFin G) i
    have hs : eltG G (G.src (G.eE.symm i)) = (realize (toFin G)).map
        (idC (congrArg G.obj (G.eV.symm_apply_apply _))) (eltD (toFin G) (G.eV (G.src (G.eE.symm i)))) :=
      mk_eq_map (toFin G) _ _
    have ht : eltG G (G.tgt (G.eE.symm i)) = (realize (toFin G)).map
        (idC (congrArg G.obj (G.eV.symm_apply_apply _))) (eltD (toFin G) (G.eV (G.tgt (G.eE.symm i)))) :=
      mk_eq_map (toFin G) _ _
    rw [hs, ht, ← h1]
    refine ((realize (toFin G)).map_comp _ _ _).symm.trans
      (Eq.trans ?_ ((realize (toFin G)).map_comp _ _ _))
    congr 1
    dsimp only [toFin]
    rw [← C.assoc, idC_trans, idC_self, C.id_comp]
  have := key (G.eE e)
  rwa [Equiv.symm_apply_apply] at this

/-! union -/

def unionEdge (X Y : FinDiag C) : ∀ e : Fin X.m ⊕ Fin Y.m,
    C.Hom (Sum.elim X.obj Y.obj (Sum.map X.src Y.src e)) (Sum.elim X.obj Y.obj (Sum.map X.tgt Y.tgt e))
  | .inl e => X.edge e
  | .inr e => Y.edge e

def unionG (X Y : FinDiag C) : GD C where
  V := Fin X.n ⊕ Fin Y.n
  E := Fin X.m ⊕ Fin Y.m
  src := Sum.map X.src Y.src
  tgt := Sum.map X.tgt Y.tgt
  obj := Sum.elim X.obj Y.obj
  edge := unionEdge X Y
  nV := X.n + Y.n
  nE := X.m + Y.m
  eV := finSumFinEquiv
  eE := finSumFinEquiv

section union
variable (X Y : FinDiag C)

def ufst : CoPshMor (realize X) (realize (toFin (unionG X Y))) :=
  liftD X _ (fun w => eltG (unionG X Y) (.inl w)) (fun e => eltG_edge (unionG X Y) (.inl e))

def usnd : CoPshMor (realize Y) (realize (toFin (unionG X Y))) :=
  liftD Y _ (fun w => eltG (unionG X Y) (.inr w)) (fun e => eltG_edge (unionG X Y) (.inr e))

theorem ufst_elt (w : Fin X.n) : (ufst X Y).app _ (eltD X w) = eltG (unionG X Y) (.inl w) :=
  liftD_elt _ _ _ _ _

theorem usnd_elt (w : Fin Y.n) : (usnd X Y).app _ (eltD Y w) = eltG (unionG X Y) (.inr w) :=
  liftD_elt _ _ _ _ _

def uFam {T : CoPshObj C} (α : CoPshMor (realize X) T) (β : CoPshMor (realize Y) T) :
    ∀ v : Fin X.n ⊕ Fin Y.n, T.val (Sum.elim X.obj Y.obj v)
  | .inl w => α.app _ (eltD X w)
  | .inr w => β.app _ (eltD Y w)

def uLift {T : CoPshObj C} (α : CoPshMor (realize X) T) (β : CoPshMor (realize Y) T) :
    CoPshMor (realize (toFin (unionG X Y))) T :=
  liftG (unionG X Y) T (uFam X Y α β) (by
    intro e
    rcases e with e | e
    · show T.map (X.edge e) (α.app _ (eltD X (X.src e))) = α.app _ (eltD X (X.tgt e))
      rw [← α.nat, eltD_edge]
    · show T.map (Y.edge e) (β.app _ (eltD Y (Y.src e))) = β.app _ (eltD Y (Y.tgt e))
      rw [← β.nat, eltD_edge])

theorem uLift_fst {T : CoPshObj C} (α : CoPshMor (realize X) T) (β : CoPshMor (realize Y) T) :
    cc (uLift X Y α β) (ufst X Y) = α :=
  extD X _ _ (fun w => by rw [cc_app, ufst_elt]; exact liftG_elt _ _ _ _ _)

theorem uLift_snd {T : CoPshObj C} (α : CoPshMor (realize X) T) (β : CoPshMor (realize Y) T) :
    cc (uLift X Y α β) (usnd X Y) = β :=
  extD Y _ _ (fun w => by rw [cc_app, usnd_elt]; exact liftG_elt _ _ _ _ _)

theorem u_ext {T : CoPshObj C} (η η' : CoPshMor (realize (toFin (unionG X Y))) T)
    (h1 : cc η (ufst X Y) = cc η' (ufst X Y)) (h2 : cc η (usnd X Y) = cc η' (usnd X Y)) :
    η = η' := by
  apply extG
  intro v
  rcases v with w | w
  · rw [← ufst_elt]; exact congrArg (fun m : CoPshMor _ _ => m.app _ (eltD X w)) h1
  · rw [← usnd_elt]; exact congrArg (fun m : CoPshMor _ _ => m.app _ (eltD Y w)) h2

end union

/-! equalizer -/

section eqz
variable {X Y : FinDiag C} (f g : (freeLexCat C).Hom X Y)

noncomputable def repr' (v : Fin Y.n) : Σ w : Fin X.n, C.Hom (X.obj w) (Y.obj v) :=
  Quot.out (f.app (Y.obj v) (eltD Y v))

theorem repr'_spec (v : Fin Y.n) :
    f.app _ (eltD Y v) = (realize X).map (repr' f v).2 (eltD X (repr' f v).1) := by
  rw [← mk_eq_map]
  exact (Quot.out_eq _).symm

noncomputable def eqSrc : Fin X.m ⊕ (Fin Y.n ⊕ Fin Y.n) → Fin X.n ⊕ Fin Y.n
  | .inl e => .inl (X.src e)
  | .inr (.inl v) => .inl (repr' f v).1
  | .inr (.inr v) => .inl (repr' g v).1

def eqTgt : Fin X.m ⊕ (Fin Y.n ⊕ Fin Y.n) → Fin X.n ⊕ Fin Y.n
  | .inl e => .inl (X.tgt e)
  | .inr (.inl v) => .inr v
  | .inr (.inr v) => .inr v

noncomputable def eqEdge : ∀ e : Fin X.m ⊕ (Fin Y.n ⊕ Fin Y.n),
    C.Hom (Sum.elim X.obj Y.obj (eqSrc f g e)) (Sum.elim X.obj Y.obj (eqTgt e))
  | .inl e => X.edge e
  | .inr (.inl v) => (repr' f v).2
  | .inr (.inr v) => (repr' g v).2

noncomputable def eqG : GD C where
  V := Fin X.n ⊕ Fin Y.n
  E := Fin X.m ⊕ (Fin Y.n ⊕ Fin Y.n)
  src := eqSrc f g
  tgt := eqTgt
  obj := Sum.elim X.obj Y.obj
  edge := eqEdge f g
  nV := X.n + Y.n
  nE := X.m + (Y.n + Y.n)
  eV := finSumFinEquiv
  eE := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

noncomputable def eι : CoPshMor (realize X) (realize (toFin (eqG f g))) :=
  liftD X _ (fun w => eltG (eqG f g) (.inl w)) (fun e => eltG_edge (eqG f g) (.inl e))

theorem eι_elt (w : Fin X.n) : (eι f g).app _ (eltD X w) = eltG (eqG f g) (.inl w) :=
  liftD_elt _ _ _ _ _

theorem eι_f (v : Fin Y.n) : (eι f g).app _ (f.app _ (eltD Y v)) = eltG (eqG f g) (.inr v) := by
  rw [repr'_spec, (eι f g).nat, eι_elt]
  exact eltG_edge (eqG f g) (.inr (.inl v))

theorem eι_g (v : Fin Y.n) : (eι f g).app _ (g.app _ (eltD Y v)) = eltG (eqG f g) (.inr v) := by
  rw [repr'_spec g, (eι f g).nat, eι_elt]
  exact eltG_edge (eqG f g) (.inr (.inr v))

theorem econd : cc (eι f g) f = cc (eι f g) g :=
  extD Y _ _ (fun v => by
    show (eι f g).app _ (f.app _ (eltD Y v)) = (eι f g).app _ (g.app _ (eltD Y v))
    rw [eι_f, eι_g])

def eFam {T : CoPshObj C} (η : CoPshMor (realize X) T) :
    ∀ u : Fin X.n ⊕ Fin Y.n, T.val (Sum.elim X.obj Y.obj u)
  | .inl w => η.app _ (eltD X w)
  | .inr v => η.app _ (f.app _ (eltD Y v))

noncomputable def eLift {T : CoPshObj C} (η : CoPshMor (realize X) T) (hη : cc η f = cc η g) :
    CoPshMor (realize (toFin (eqG f g))) T :=
  liftG (eqG f g) T (eFam f η) (by
    intro e
    rcases e with e | v | v
    · show T.map (X.edge e) (η.app _ (eltD X (X.src e))) = η.app _ (eltD X (X.tgt e))
      rw [← η.nat, eltD_edge]
    · show T.map (repr' f v).2 (η.app _ (eltD X (repr' f v).1)) = η.app _ (f.app _ (eltD Y v))
      rw [← η.nat, ← repr'_spec]
    · show T.map (repr' g v).2 (η.app _ (eltD X (repr' g v).1)) = η.app _ (f.app _ (eltD Y v))
      rw [← η.nat, ← repr'_spec]
      exact (congrArg (fun m : CoPshMor _ _ => m.app _ (eltD Y v)) hη).symm)

theorem eLift_ι {T : CoPshObj C} (η : CoPshMor (realize X) T) (hη : cc η f = cc η g) :
    cc (eLift f g η hη) (eι f g) = η :=
  extD X _ _ (fun w => by rw [cc_app, eι_elt]; exact liftG_elt _ _ _ _ _)

theorem e_ext {T : CoPshObj C} (η η' : CoPshMor (realize (toFin (eqG f g))) T)
    (h : cc η (eι f g) = cc η' (eι f g)) : η = η' := by
  apply extG
  intro u
  rcases u with w | v
  · rw [← eι_elt]; exact congrArg (fun m : CoPshMor _ _ => m.app _ (eltD X w)) h
  · rw [← eι_f]; exact congrArg (fun m : CoPshMor _ _ => m.app _ (f.app _ (eltD Y v))) h

end eqz

def termD : FinDiag C := ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun e => e.elim0⟩

def isTermOf (D : FinDiag C) (hn : D.n = 0) : IsTerminal (freeLexCat C) D :=
  ⟨fun Z => liftD D (realize Z) (fun v => absurd v.2 (by omega)) (fun e => absurd (D.src e).2 (by omega)),
   fun Z f => extD D _ _ (fun v => absurd v.2 (by omega))⟩

noncomputable def freeHasFinLim (C : SmallCat) : HasFinLim (freeLexCat C) where
  term := termD
  isTerm := isTermOf termD rfl
  prod X Y := toFin (unionG X Y)
  isProd X Y := {
    fst := ufst X Y
    snd := usnd X Y
    lift := fun α β => uLift X Y α β
    fst_lift := fun α β => uLift_fst X Y α β
    snd_lift := fun α β => uLift_snd X Y α β
    uniq := fun h => u_ext X Y _ _ (uLift_fst X Y _ _).symm (uLift_snd X Y _ _).symm }
  eqObj f g := toFin (eqG f g)
  isEq f g := {
    ι := eι f g
    cond := econd f g
    lift := fun h hh => eLift f g h hh
    ι_lift := fun h hh => eLift_ι f g h hh
    uniq := fun k hh => e_ext f g _ _ (eLift_ι f g _ hh).symm }

end flim

section lexpres
variable {C S : SmallCat} (G : DiagFunc C S)

theorem lexProd_bij (X Y : FinDiag C) (s : S.Obj) :
    Function.Bijective (fun η : ((lexExt G).obj (toFin (unionG X Y))).val s =>
      (((lexExt G).map (ufst X Y)).app s η, ((lexExt G).map (usnd X Y)).app s η)) := by
  constructor
  · intro η η' h
    exact u_ext X Y η η' (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rintro ⟨α, β⟩
    exact ⟨uLift X Y α β, Prod.ext (uLift_fst X Y α β) (uLift_snd X Y α β)⟩

noncomputable def lexEqHom {X Y : FinDiag C} (f g : (freeLexCat C).Hom X Y) :
    PshMor ((lexExt G).obj (toFin (eqG f g))) (pshEq ((lexExt G).map f) ((lexExt G).map g)) where
  app s η := ⟨((lexExt G).map (eι f g)).app s η, by
    show cc η (cc (eι f g) f) = cc η (cc (eι f g) g)
    rw [econd]⟩
  nat _ _ := rfl

theorem lexEq_bij {X Y : FinDiag C} (f g : (freeLexCat C).Hom X Y) (s : S.Obj) :
    Function.Bijective ((lexEqHom G f g).app s) := by
  constructor
  · intro η η' h
    exact e_ext f g η η' (congrArg Subtype.val h)
  · rintro ⟨η, hη⟩
    exact ⟨eLift f g η hη, Subtype.ext (eLift_ι f g η hη)⟩

theorem lexTerm_sub (s : S.Obj) (a b : ((lexExt G).obj (termD : FinDiag C)).val s) : a = b :=
  extD termD _ _ (fun v => v.elim0)

noncomputable def lexPres : DiagPreservesFinLim (freeHasFinLim C) (lexExt G) where
  termIso := isoOfBij ⟨fun _ _ => PUnit.unit, fun _ _ => rfl⟩ (fun s =>
    ⟨fun a b _ => lexTerm_sub G s a b,
     fun _ => ⟨liftD termD _ (fun v => v.elim0) (fun e => e.elim0), rfl⟩⟩)
  prodIso X Y := ⟨isoOfBij (pshPair ((lexExt G).map (ufst X Y)) ((lexExt G).map (usnd X Y)))
    (fun s => lexProd_bij G X Y s), fun _ _ => rfl⟩
  eqIso f g := ⟨isoOfBij (lexEqHom G f g) (fun s => lexEq_bij G f g s), fun _ _ => rfl⟩

end lexpres

/-! uniqueness -/

section yo
variable {C : SmallCat}

def yo (D : FinDiag C) {c : C.Obj} (x : (realize D).val c) : (freeLexCat C).Hom D (repDiag C c) :=
  liftD (repDiag C c) (realize D) (fun _ => x) (fun e => e.elim0)

theorem yo_elt (D : FinDiag C) {c : C.Obj} (x : (realize D).val c) (v : Fin 1) :
    (yo D x).app _ (eltD (repDiag C c) v) = x :=
  liftD_elt _ _ _ _ _

theorem yo_map (D : FinDiag C) {c c' : C.Obj} (f : C.Hom c c') (x : (realize D).val c) :
    yo D ((realize D).map f x) = (freeLexCat C).comp ((coYoneda C).map f) (yo D x) := by
  refine extD _ _ _ (fun v => ?_)
  rw [yo_elt]
  show _ = (yo D x).app _ (Quot.mk (RealizeRel (repDiag C c) c') ⟨v, C.comp (C.id c') f⟩)
  rw [C.id_comp, mk_eq_map, (yo D x).nat, yo_elt]

theorem yo_comp {D D' : FinDiag C} (φ : (freeLexCat C).Hom D D') {c : C.Obj}
    (x' : (realize D').val c) : yo D (φ.app c x') = (freeLexCat C).comp (yo D' x') φ := by
  refine extD _ _ _ (fun v => ?_)
  show _ = φ.app _ ((yo D' x').app _ (eltD _ v))
  rw [yo_elt, yo_elt]

theorem yo_e0 (c : C.Obj) : yo (repDiag C c) (e0 c) = (freeLexCat C).id _ := by
  refine extD _ _ _ (fun v => ?_)
  rw [yo_elt]
  have : v = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
  subst this
  rfl

end yo

section limuniq
variable {D : SmallCat}

theorem prod_maps {X Y P P' : D.Obj} (p1 : IsBinProd D X Y P) (p2 : IsBinProd D X Y P') :
    D.comp (p1.lift p2.fst p2.snd) (p2.lift p1.fst p1.snd) = D.id P := by
  have a1 : D.comp p1.fst (D.comp (p1.lift p2.fst p2.snd) (p2.lift p1.fst p1.snd)) = p1.fst := by
    rw [← D.assoc, p1.fst_lift, p2.fst_lift]
  have a2 : D.comp p1.snd (D.comp (p1.lift p2.fst p2.snd) (p2.lift p1.fst p1.snd)) = p1.snd := by
    rw [← D.assoc, p1.snd_lift, p2.snd_lift]
  calc _ = p1.lift _ _ := p1.uniq _
    _ = p1.lift p1.fst p1.snd := by rw [a1, a2]
    _ = p1.lift (D.comp p1.fst (D.id P)) (D.comp p1.snd (D.id P)) := by rw [D.comp_id, D.comp_id]
    _ = D.id P := (p1.uniq _).symm

theorem eq_lift_congr {X Y E : D.Obj} {f g : D.Hom X Y} (e : IsEqualizer D f g E) {Z : D.Obj}
    {h h' : D.Hom Z X} (p : h = h') (hh : D.comp f h = D.comp g h)
    (hh' : D.comp f h' = D.comp g h') : e.lift h hh = e.lift h' hh' := by
  subst p; rfl

theorem eq_maps {X Y E E' : D.Obj} {f g : D.Hom X Y} (e1 : IsEqualizer D f g E)
    (e2 : IsEqualizer D f g E') :
    D.comp (e1.lift e2.ι e2.cond) (e2.lift e1.ι e1.cond) = D.id E := by
  have a : D.comp e1.ι (D.comp (e1.lift e2.ι e2.cond) (e2.lift e1.ι e1.cond)) = e1.ι := by
    rw [← D.assoc, e1.ι_lift, e2.ι_lift]
  have hh1 : D.comp f (D.comp e1.ι (D.comp (e1.lift e2.ι e2.cond) (e2.lift e1.ι e1.cond))) =
      D.comp g (D.comp e1.ι (D.comp (e1.lift e2.ι e2.cond) (e2.lift e1.ι e1.cond))) := by
    rw [a]; exact e1.cond
  have hh2 : D.comp f (D.comp e1.ι (D.id E)) = D.comp g (D.comp e1.ι (D.id E)) := by
    rw [D.comp_id]; exact e1.cond
  calc _ = e1.lift _ hh1 := e1.uniq _ hh1
    _ = e1.lift _ hh2 := eq_lift_congr e1 (a.trans (D.comp_id _).symm) _ _
    _ = D.id E := (e1.uniq _ hh2).symm

theorem term_maps {T T' : D.Obj} (t1 : IsTerminal D T) (t2 : IsTerminal D T') :
    D.comp (t1.to T') (t2.to T) = D.id T :=
  (t1.uniq _ _).trans (t1.uniq _ _).symm

end limuniq

section uniq
variable {C S : SmallCat} (G : DiagFunc C S) (K : DiagFunc (freeLexCat C) S)
  (θ : DiagNatIso (compDiagSmall K (coYoneda C)) G)

def tauApp (D : FinDiag C) (s : S.Obj) (y : (K.obj D).val s) : ((lexExt G).obj D).val s where
  app c x := (θ.app c).hom.app s ((K.map (yo D x)).app s y)
  nat {c c'} f x := by
    show (θ.app c').hom.app s ((K.map (yo D ((realize D).map f x))).app s y) =
      (G.map f).app s ((θ.app c).hom.app s ((K.map (yo D x)).app s y))
    refine (congrArg (fun φ => (θ.app c').hom.app s ((K.map φ).app s y)) (yo_map D f x)).trans ?_
    refine (congrArg (fun m : PshMor _ _ => (θ.app c').hom.app s (m.app s y))
      (K.map_comp ((coYoneda C).map f) (yo D x))).trans ?_
    exact natApp θ f s _

def tau (D : FinDiag C) : PshMor (K.obj D) ((lexExt G).obj D) where
  app s y := tauApp G K θ D s y
  nat {s s'} u y := coPshMor_ext (fun c x => by
    show (θ.app c).hom.app s ((K.map (yo D x)).app s ((K.obj D).map u y)) =
      (G.obj c).map u ((θ.app c).hom.app s' ((K.map (yo D x)).app s' y))
    exact (congrArg ((θ.app c).hom.app s) ((K.map (yo D x)).nat u y)).trans
      ((θ.app c).hom.nat u _))

theorem tau_natD {D D' : FinDiag C} (φ : (freeLexCat C).Hom D D') (s : S.Obj) (y : (K.obj D).val s) :
    tauApp G K θ D' s ((K.map φ).app s y) = ((lexExt G).map φ).app s (tauApp G K θ D s y) :=
  coPshMor_ext (fun c x' => by
    show (θ.app c).hom.app s ((K.map (yo D' x')).app s ((K.map φ).app s y)) =
      (θ.app c).hom.app s ((K.map (yo D (φ.app c x'))).app s y)
    refine Eq.trans ?_ (congrArg (fun ψ => (θ.app c).hom.app s ((K.map ψ).app s y))
      (yo_comp φ x')).symm
    exact congrArg ((θ.app c).hom.app s)
      (congrArg (fun m : PshMor _ _ => m.app s y) (K.map_comp (yo D' x') φ)).symm)

def Bij (D : FinDiag C) : Prop := ∀ s, Function.Bijective (tauApp G K θ D s)

theorem dfBij {D' : SmallCat} (F : DiagFunc D' S) {A B : D'.Obj} (u : D'.Hom A B) (v : D'.Hom B A)
    (h1 : D'.comp v u = D'.id A) (h2 : D'.comp u v = D'.id B) (s : S.Obj) :
    Function.Bijective ((F.map u).app s) := by
  refine Function.bijective_iff_has_inverse.2 ⟨(F.map v).app s, fun x => ?_, fun x => ?_⟩
  · have : (F.map (D'.comp v u)).app s x = (F.map (D'.id A)).app s x := by rw [h1]
    rw [F.map_comp, F.map_id] at this
    exact this
  · have : (F.map (D'.comp u v)).app s x = (F.map (D'.id B)).app s x := by rw [h2]
    rw [F.map_comp, F.map_id] at this
    exact this

theorem bij_transfer {A B : FinDiag C} (u : (freeLexCat C).Hom A B) (v : (freeLexCat C).Hom B A)
    (h1 : (freeLexCat C).comp v u = (freeLexCat C).id A)
    (h2 : (freeLexCat C).comp u v = (freeLexCat C).id B) (hA : Bij G K θ A) : Bij G K θ B := by
  intro s
  have e : (tauApp G K θ B s) ∘ (K.map u).app s = ((lexExt G).map u).app s ∘ tauApp G K θ A s :=
    funext (tau_natD G K θ u s)
  have hb : Function.Bijective ((tauApp G K θ B s) ∘ (K.map u).app s) := by
    rw [e]; exact (dfBij (lexExt G) u v h1 h2 s).comp (hA s)
  exact (Function.Bijective.of_comp_iff _ (dfBij K u v h1 h2 s)).1 hb

theorem isoBij {D' : SmallCat} {P Q : PshObj D'} (i : PshIso P Q) (s : D'.Obj) :
    Function.Bijective (i.hom.app s) :=
  Function.bijective_iff_has_inverse.2 ⟨i.inv.app s, iso_inv_hom_app i s, iso_hom_inv_app i s⟩

variable (hK : DiagPreservesFinLim (freeHasFinLim C) K)
include hK

theorem bij_chosenProd (X Y : FinDiag C) (hX : Bij G K θ X) (hY : Bij G K θ Y) :
    Bij G K θ (toFin (unionG X Y)) := by
  intro s
  obtain ⟨iK, hiK⟩ := hK.prodIso X Y
  have eK : (fun y : (K.obj (toFin (unionG X Y))).val s =>
      ((K.map (ufst X Y)).app s y, (K.map (usnd X Y)).app s y)) = iK.hom.app s :=
    funext fun y => (hiK s y).symm
  have bK : Function.Bijective (fun y : (K.obj (toFin (unionG X Y))).val s =>
      ((K.map (ufst X Y)).app s y, (K.map (usnd X Y)).app s y)) := by
    rw [eK]; exact isoBij iK s
  have e : (fun η : ((lexExt G).obj (toFin (unionG X Y))).val s =>
      (((lexExt G).map (ufst X Y)).app s η, ((lexExt G).map (usnd X Y)).app s η)) ∘
        tauApp G K θ (toFin (unionG X Y)) s =
      Prod.map (tauApp G K θ X s) (tauApp G K θ Y s) ∘ (fun y : (K.obj (toFin (unionG X Y))).val s =>
      ((K.map (ufst X Y)).app s y, (K.map (usnd X Y)).app s y)) :=
    funext fun y => Prod.ext (tau_natD G K θ (ufst X Y) s y).symm (tau_natD G K θ (usnd X Y) s y).symm
  have hb : Function.Bijective ((fun η : ((lexExt G).obj (toFin (unionG X Y))).val s =>
      (((lexExt G).map (ufst X Y)).app s η, ((lexExt G).map (usnd X Y)).app s η)) ∘
        tauApp G K θ (toFin (unionG X Y)) s) := by
    rw [e]; exact ((hX s).prodMap (hY s)).comp bK
  exact (Function.Bijective.of_comp_iff' (lexProd_bij G X Y s) _).1 hb

theorem bij_chosenEq {X Y : FinDiag C} (f g : (freeLexCat C).Hom X Y) (hX : Bij G K θ X)
    (hY : Bij G K θ Y) : Bij G K θ (toFin (eqG f g)) := by
  intro s
  obtain ⟨iK, hiK⟩ := hK.eqIso f g
  let tS : {x : (K.obj X).val s // (K.map f).app s x = (K.map g).app s x} →
      {η : ((lexExt G).obj X).val s // ((lexExt G).map f).app s η = ((lexExt G).map g).app s η} :=
    fun x => ⟨tauApp G K θ X s x.1, by rw [← tau_natD, ← tau_natD, x.2]⟩
  have btS : Function.Bijective tS := by
    constructor
    · intro a b h
      exact Subtype.ext ((hX s).1 (congrArg Subtype.val h))
    · rintro ⟨η, hη⟩
      obtain ⟨x, rfl⟩ := (hX s).2 η
      refine ⟨⟨x, (hY s).1 ?_⟩, rfl⟩
      rw [tau_natD, tau_natD]
      exact hη
  have e : (lexEqHom G f g).app s ∘ tauApp G K θ (toFin (eqG f g)) s =
      tS ∘ iK.hom.app s := by
    funext y
    apply Subtype.ext
    show ((lexExt G).map (eι f g)).app s (tauApp G K θ (toFin (eqG f g)) s y) =
      tauApp G K θ X s (iK.hom.app s y).1
    exact ((congrArg (tauApp G K θ X s) (hiK s y)).trans (tau_natD G K θ (eι f g) s y)).symm
  have hb : Function.Bijective ((lexEqHom G f g).app s ∘ tauApp G K θ (toFin (eqG f g)) s) := by
    rw [e]; exact btS.comp (isoBij iK s)
  exact (Function.Bijective.of_comp_iff' (lexEq_bij G f g s) _).1 hb

theorem bij_chosenTerm : Bij G K θ (termD : FinDiag C) := by
  intro s
  have hsub : ∀ a b : (K.obj termD).val s, a = b := fun a b => by
    rw [← iso_inv_hom_app hK.termIso s a, ← iso_inv_hom_app hK.termIso s b]
    rfl
  exact ⟨fun a b _ => hsub a b, fun b => ⟨hK.termIso.inv.app s PUnit.unit, lexTerm_sub G s _ _⟩⟩

omit hK in
theorem bij_rep (c : C.Obj) : Bij G K θ (repDiag C c) := by
  intro s
  have e : (lrHom G c).app s ∘ tauApp G K θ (repDiag C c) s = (θ.app c).hom.app s := by
    funext y
    show (θ.app c).hom.app s ((K.map (yo (repDiag C c) (e0 c))).app s y) = _
    exact congrArg ((θ.app c).hom.app s) ((congrArg (fun m => (K.map m).app s y) (yo_e0 c)).trans
      (congrArg (fun m : PshMor _ _ => m.app s y) (K.map_id _)))
  have hb : Function.Bijective ((lrHom G c).app s ∘ tauApp G K θ (repDiag C c) s) := by
    rw [e]; exact isoBij (θ.app c) s
  exact (Function.Bijective.of_comp_iff' (isoBij ((lrIso G).app c) s) _).1 hb

theorem bij_prod_of {X Y P : FinDiag C} (p : IsBinProd (freeLexCat C) X Y P) (hX : Bij G K θ X)
    (hY : Bij G K θ Y) : Bij G K θ P :=
  bij_transfer G K θ (p.lift ((freeHasFinLim C).isProd X Y).fst ((freeHasFinLim C).isProd X Y).snd)
    (((freeHasFinLim C).isProd X Y).lift p.fst p.snd)
    (prod_maps ((freeHasFinLim C).isProd X Y) p) (prod_maps p ((freeHasFinLim C).isProd X Y))
    (bij_chosenProd G K θ hK X Y hX hY)

theorem bij_eq_of {X Y E : FinDiag C} {f g : (freeLexCat C).Hom X Y}
    (p : IsEqualizer (freeLexCat C) f g E) (hX : Bij G K θ X) (hY : Bij G K θ Y) : Bij G K θ E :=
  bij_transfer G K θ (p.lift ((freeHasFinLim C).isEq f g).ι ((freeHasFinLim C).isEq f g).cond)
    (((freeHasFinLim C).isEq f g).lift p.ι p.cond)
    (eq_maps ((freeHasFinLim C).isEq f g) p) (eq_maps p ((freeHasFinLim C).isEq f g))
    (bij_chosenEq G K θ hK f g hX hY)

theorem bij_term_of {T : FinDiag C} (t : IsTerminal (freeLexCat C) T) : Bij G K θ T :=
  bij_transfer G K θ (t.to _) (((freeHasFinLim C).isTerm).to T)
    (term_maps ((freeHasFinLim C).isTerm) t) (term_maps t ((freeHasFinLim C).isTerm))
    (bij_chosenTerm G K θ hK)

end uniq

/-! presentations: vertex removal and edge removal -/

section vrem
variable {C : SmallCat} (n : Nat) (src tgt : Fin 0 → Fin (n + 1)) (obj : Fin (n + 1) → C.Obj)
  (edge : ∀ e : Fin 0, C.Hom (obj (src e)) (obj (tgt e)))

abbrev dropV : FinDiag C := ⟨n, 0, Fin.elim0, Fin.elim0, fun v => obj v.castSucc, fun e => e.elim0⟩

abbrev VD : FinDiag C := FinDiag.mk (n + 1) 0 src tgt obj edge

def vfst : CoPshMor (realize (dropV n obj)) (realize (VD n src tgt obj edge)) :=
  liftD (dropV n obj) (realize (VD n src tgt obj edge))
    (fun v => eltD (VD n src tgt obj edge) v.castSucc) (fun e => e.elim0)

def vsnd : CoPshMor (realize (repDiag C (obj (Fin.last n)))) (realize (VD n src tgt obj edge)) :=
  liftD (repDiag C (obj (Fin.last n))) (realize (VD n src tgt obj edge))
    (fun _ => eltD (VD n src tgt obj edge) (Fin.last n)) (fun e => e.elim0)

def vlift {Z : FinDiag C} (α : CoPshMor (realize (dropV n obj)) (realize Z))
    (β : CoPshMor (realize (repDiag C (obj (Fin.last n)))) (realize Z)) :
    CoPshMor (realize (VD n src tgt obj edge)) (realize Z) :=
  liftD (VD n src tgt obj edge) (realize Z)
    (fun v => Fin.lastCases (motive := fun v => (realize Z).val (obj v))
      (β.app _ (eltD (repDiag C (obj (Fin.last n))) 0)) (fun i => α.app _ (eltD (dropV n obj) i)) v)
    (fun e => e.elim0)

theorem vfst_elt (i : Fin n) : (vfst n src tgt obj edge).app _ (eltD (dropV n obj) i) =
    eltD (VD n src tgt obj edge) i.castSucc := liftD_elt _ _ _ _ _

theorem vsnd_elt (i : Fin 1) : (vsnd n src tgt obj edge).app _ (eltD (repDiag C (obj (Fin.last n))) i) =
    eltD (VD n src tgt obj edge) (Fin.last n) := liftD_elt _ _ _ _ _

theorem vlift_elt {Z : FinDiag C} (α : CoPshMor (realize (dropV n obj)) (realize Z))
    (β : CoPshMor (realize (repDiag C (obj (Fin.last n)))) (realize Z)) (v : Fin (n + 1)) :
    (vlift n src tgt obj edge α β).app _ (eltD (VD n src tgt obj edge) v) =
      Fin.lastCases (motive := fun v => (realize Z).val (obj v))
      (β.app _ (eltD (repDiag C (obj (Fin.last n))) 0)) (fun i => α.app _ (eltD (dropV n obj) i)) v :=
  liftD_elt _ _ _ _ _

theorem vlift_fst {Z : FinDiag C} (α : CoPshMor (realize (dropV n obj)) (realize Z))
    (β : CoPshMor (realize (repDiag C (obj (Fin.last n)))) (realize Z)) :
    cc (vlift n src tgt obj edge α β) (vfst n src tgt obj edge) = α :=
  extD _ _ _ (fun i => by rw [cc_app, vfst_elt, vlift_elt, Fin.lastCases_castSucc])

theorem vlift_snd {Z : FinDiag C} (α : CoPshMor (realize (dropV n obj)) (realize Z))
    (β : CoPshMor (realize (repDiag C (obj (Fin.last n)))) (realize Z)) :
    cc (vlift n src tgt obj edge α β) (vsnd n src tgt obj edge) = β :=
  extD _ _ _ (fun i => by
    rw [cc_app, vsnd_elt, vlift_elt, Fin.lastCases_last]
    exact congrArg (fun j => β.app _ (eltD _ j)) (Subsingleton.elim _ _))

theorem v_uniq {Z : FinDiag C} (h : CoPshMor (realize (VD n src tgt obj edge)) (realize Z)) :
    h = vlift n src tgt obj edge (cc h (vfst n src tgt obj edge)) (cc h (vsnd n src tgt obj edge)) :=
  extD _ _ _ (fun (v : Fin (n + 1)) => by
    rw [vlift_elt]
    induction v using Fin.lastCases with
    | last => rw [Fin.lastCases_last, cc_app, vsnd_elt]
    | cast i => rw [Fin.lastCases_castSucc, cc_app, vfst_elt])

def vProd : IsBinProd (freeLexCat C) (dropV n obj) (repDiag C (obj (Fin.last n)))
    (VD n src tgt obj edge) where
  fst := vfst n src tgt obj edge
  snd := vsnd n src tgt obj edge
  lift α β := vlift n src tgt obj edge α β
  fst_lift α β := vlift_fst n src tgt obj edge α β
  snd_lift α β := vlift_snd n src tgt obj edge α β
  uniq h := v_uniq n src tgt obj edge h

end vrem

section erem
variable {C : SmallCat} (n m : Nat) (src tgt : Fin (m + 1) → Fin n) (obj : Fin n → C.Obj)
  (edge : ∀ e : Fin (m + 1), C.Hom (obj (src e)) (obj (tgt e)))

abbrev dropE : FinDiag C :=
  ⟨n, m, fun e => src e.castSucc, fun e => tgt e.castSucc, obj, fun e => edge e.castSucc⟩

abbrev ED : FinDiag C := FinDiag.mk n (m + 1) src tgt obj edge

def ef : CoPshMor (realize (repDiag C (obj (tgt (Fin.last m))))) (realize (dropE n m src tgt obj edge)) :=
  yo (dropE n m src tgt obj edge) ((realize (dropE n m src tgt obj edge)).map (edge (Fin.last m))
    (eltD (dropE n m src tgt obj edge) (src (Fin.last m))))

def eg : CoPshMor (realize (repDiag C (obj (tgt (Fin.last m))))) (realize (dropE n m src tgt obj edge)) :=
  yo (dropE n m src tgt obj edge) (eltD (dropE n m src tgt obj edge) (tgt (Fin.last m)))

def eιE : CoPshMor (realize (dropE n m src tgt obj edge)) (realize (ED n m src tgt obj edge)) :=
  liftD (dropE n m src tgt obj edge) (realize (ED n m src tgt obj edge))
    (fun v => eltD (ED n m src tgt obj edge) v)
    (fun e => eltD_edge (ED n m src tgt obj edge) e.castSucc)

theorem eιE_elt (v : Fin n) : (eιE n m src tgt obj edge).app _ (eltD (dropE n m src tgt obj edge) v) =
    eltD (ED n m src tgt obj edge) v :=
  liftD_elt _ _ _ _ _

theorem ef_elt (v : Fin 1) : (ef n m src tgt obj edge).app _ (eltD _ v) =
    (realize (dropE n m src tgt obj edge)).map (edge (Fin.last m))
      (eltD (dropE n m src tgt obj edge) (src (Fin.last m))) := yo_elt _ _ _

theorem eg_elt (v : Fin 1) : (eg n m src tgt obj edge).app _ (eltD _ v) =
    eltD (dropE n m src tgt obj edge) (tgt (Fin.last m)) := yo_elt _ _ _

def eliftE {Z : FinDiag C} (h : CoPshMor (realize (dropE n m src tgt obj edge)) (realize Z))
    (hh : cc h (ef n m src tgt obj edge) = cc h (eg n m src tgt obj edge)) :
    CoPshMor (realize (ED n m src tgt obj edge)) (realize Z) :=
  liftD (ED n m src tgt obj edge) (realize Z)
    (fun v => h.app _ (eltD (dropE n m src tgt obj edge) v)) (by
      intro (e : Fin (m + 1))
      refine Fin.lastCases ?_ (fun i => ?_) e
      · show (realize Z).map (edge (Fin.last m)) (h.app _ (eltD (dropE n m src tgt obj edge) (src (Fin.last m)))) =
          h.app _ (eltD (dropE n m src tgt obj edge) (tgt (Fin.last m)))
        rw [← h.nat, ← ef_elt n m src tgt obj edge 0, ← eg_elt n m src tgt obj edge 0]
        exact congrArg (fun k : CoPshMor _ _ => k.app _ (eltD _ 0)) hh
      · show (realize Z).map (edge i.castSucc) (h.app _ (eltD (dropE n m src tgt obj edge) (src i.castSucc))) =
          h.app _ (eltD (dropE n m src tgt obj edge) (tgt i.castSucc))
        rw [← h.nat]
        exact congrArg (h.app _) (eltD_edge (dropE n m src tgt obj edge) i))

theorem eliftE_elt {Z : FinDiag C} (h : CoPshMor (realize (dropE n m src tgt obj edge)) (realize Z))
    (hh : cc h (ef n m src tgt obj edge) = cc h (eg n m src tgt obj edge)) (v : Fin n) :
    (eliftE n m src tgt obj edge h hh).app _ (eltD (ED n m src tgt obj edge) v) =
      h.app _ (eltD (dropE n m src tgt obj edge) v) :=
  liftD_elt _ _ _ _ _

theorem ecnd : cc (eιE n m src tgt obj edge) (ef n m src tgt obj edge) =
    cc (eιE n m src tgt obj edge) (eg n m src tgt obj edge) :=
  extD _ _ _ (fun v => by
    rw [cc_app, cc_app, ef_elt, eg_elt, (eιE n m src tgt obj edge).nat, eιE_elt, eιE_elt]
    exact eltD_edge (ED n m src tgt obj edge) (Fin.last m))

theorem eliftE_ι {Z : FinDiag C} (h : CoPshMor (realize (dropE n m src tgt obj edge)) (realize Z))
    (hh : cc h (ef n m src tgt obj edge) = cc h (eg n m src tgt obj edge)) :
    cc (eliftE n m src tgt obj edge h hh) (eιE n m src tgt obj edge) = h :=
  extD _ _ _ (fun v => by rw [cc_app, eιE_elt, eliftE_elt])

theorem e_uniq {Z : FinDiag C} (k : CoPshMor (realize (ED n m src tgt obj edge)) (realize Z))
    (hh : cc (cc k (eιE n m src tgt obj edge)) (ef n m src tgt obj edge) =
      cc (cc k (eιE n m src tgt obj edge)) (eg n m src tgt obj edge)) :
    k = eliftE n m src tgt obj edge (cc k (eιE n m src tgt obj edge)) hh :=
  extD _ _ _ (fun v => by rw [eliftE_elt, cc_app, eιE_elt])

def eEq : IsEqualizer (freeLexCat C) (ef n m src tgt obj edge) (eg n m src tgt obj edge)
    (ED n m src tgt obj edge) where
  ι := eιE n m src tgt obj edge
  cond := ecnd n m src tgt obj edge
  lift h hh := eliftE n m src tgt obj edge h hh
  ι_lift h hh := eliftE_ι n m src tgt obj edge h hh
  uniq k hh := e_uniq n m src tgt obj edge k hh

end erem

section uniq2
variable {C S : SmallCat} (G : DiagFunc C S) (K : DiagFunc (freeLexCat C) S)
  (θ : DiagNatIso (compDiagSmall K (coYoneda C)) G) (hK : DiagPreservesFinLim (freeHasFinLim C) K)
include hK

theorem bij_all (D : FinDiag C) : Bij G K θ D := by
  have hV : ∀ n (D : FinDiag C), D.n = n → D.m = 0 → Bij G K θ D := by
    intro n
    induction n with
    | zero => intro D hn _; exact bij_term_of G K θ hK (isTermOf D hn)
    | succ n ih =>
      intro D hn hm
      obtain ⟨n', m', src, tgt, obj, edge⟩ := D
      dsimp only at hn hm
      subst hn hm
      exact bij_prod_of G K θ hK (vProd n src tgt obj edge) (ih _ rfl rfl) (bij_rep G K θ _)
  have hE : ∀ m (D : FinDiag C), D.m = m → Bij G K θ D := by
    intro m
    induction m with
    | zero => intro D hm; exact hV D.n D rfl hm
    | succ m ih =>
      intro D hm
      obtain ⟨n', m', src, tgt, obj, edge⟩ := D
      dsimp only at hm
      subst hm
      exact bij_eq_of G K θ hK (eEq n' m src tgt obj edge) (ih _ rfl) (bij_rep G K θ _)
  exact hE D.m D rfl

noncomputable def uniqIso : DiagNatIso K (lexExt G) where
  app D := isoOfBij (tau G K θ D) (bij_all G K θ hK D)
  nat f := pshMor_ext (fun s y => tau_natD G K θ f s y)

end uniq2

theorem part2 : ∀ (C : SmallCat),
       (∀ X Y : C.Obj,
          ∃ inv : (freeLexCat C).Hom ((coYoneda C).obj X) ((coYoneda C).obj Y) → C.Hom X Y,
            (∀ f, inv ((coYoneda C).map f) = f) ∧
            (∀ g, (coYoneda C).map (inv g) = g)) ∧
       ∃ hLex : HasFinLim (freeLexCat C),
         ∀ (S : SmallCat) (G : DiagFunc C S),
           Nonempty (DiagPreservesFinLim hLex (lexExt G)) ∧
           Nonempty (DiagNatIso (compDiagSmall (lexExt G) (coYoneda C)) G) ∧
           (∀ (K : DiagFunc (freeLexCat C) S),
              DiagPreservesFinLim hLex K →
              DiagNatIso (compDiagSmall K (coYoneda C)) G →
              Nonempty (DiagNatIso K (lexExt G))) :=
  fun C => ⟨coYoneda_ff C, freeHasFinLim C, fun _ G =>
    ⟨⟨lexPres G⟩, ⟨lrIso G⟩, fun K hK θ => ⟨uniqIso G K θ hK⟩⟩⟩

end X268W2B

theorem OMA.solution : type_of% @OMA.S_mo_477553.main :=
  ⟨X268W2B.part1, X268W2B.part2, X268W2B.part3, X268W2B.part4_of_part2 X268W2B.part2⟩
