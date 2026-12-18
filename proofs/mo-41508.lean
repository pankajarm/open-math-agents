import OMAStatements.S_mo_41508
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_41508

namespace P41508

theorem cm_ext {X Y : TopSp} {f g : ContMap X Y} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; simp only [ContMap.mk.injEq]; funext x; exact h x

theorem isOpen_const (X : TopSp) (P : Prop) : X.IsOpen (fun _ => P) := by
  by_cases hP : P
  · have e : (fun _ : X.Carrier => P) = fun _ => True := funext fun _ => propext ⟨fun _ => trivial, fun _ => hP⟩
    rw [e]; exact X.isOpen_univ
  · have h := X.isOpen_sUnion (fun _ => False) (fun _ h => h.elim)
    have e : (fun x => ∃ U, (fun _ : X.Carrier → Prop => False) U ∧ U x) = fun _ => P := by
      funext x; apply propext; constructor
      · rintro ⟨_, h, _⟩; exact h.elim
      · intro h; exact (hP h).elim
    rwa [e] at h

def ptCont (X : TopSp) : ContMap X ptTop := ⟨fun _ => PUnit.unit, fun U _ => isOpen_const X (U PUnit.unit)⟩

theorem pt_uniq {X : TopSp} (f g : ContMap X ptTop) : f = g := cm_ext fun _ => rfl

theorem pair_open {Z X Y : TopSp} (f : ContMap Z X) (g : ContMap Z Y) (W : (prodTop X Y).Carrier → Prop)
    (hW : (prodTop X Y).IsOpen W) : Z.IsOpen (fun z => W (f.fn z, g.fn z)) := by
  have h := Z.isOpen_sUnion
    (fun U' => ∃ U V, X.IsOpen U ∧ Y.IsOpen V ∧ (∀ q : X.Carrier × Y.Carrier, U q.1 → V q.2 → W q) ∧
      U' = fun z => U (f.fn z) ∧ V (g.fn z))
    (by
      rintro U' ⟨U, V, hU, hV, -, rfl⟩
      exact Z.isOpen_inter _ _ (f.continuous U hU) (g.continuous V hV))
  have e : (fun z => ∃ U', (∃ U V, X.IsOpen U ∧ Y.IsOpen V ∧
      (∀ q : X.Carrier × Y.Carrier, U q.1 → V q.2 → W q) ∧
      U' = fun z => U (f.fn z) ∧ V (g.fn z)) ∧ U' z) = fun z => W (f.fn z, g.fn z) := by
    funext z; apply propext; constructor
    · rintro ⟨_, ⟨U, V, -, -, hsub, rfl⟩, h1, h2⟩
      exact hsub (f.fn z, g.fn z) h1 h2
    · intro hz
      obtain ⟨U, V, hU, hV, h1, h2, hsub⟩ := hW (f.fn z, g.fn z) hz
      exact ⟨_, ⟨U, V, hU, hV, hsub, rfl⟩, h1, h2⟩
  rw [e] at h; exact h

def pairCont {Z X Y : TopSp} (f : ContMap Z X) (g : ContMap Z Y) : ContMap Z (prodTop X Y) :=
  ⟨fun z => (f.fn z, g.fn z), fun W hW => pair_open f g W hW⟩

def diagCont (X : TopSp) : ContMap X (prodTop X X) := pairCont (idCont X) (idCont X)

/-! Pillar 1a, 1b -/

theorem pair_comp (B : CartCat) {W Z X Y : B.Obj} (f : B.Hom Z X) (g : B.Hom Z Y) (h : B.Hom W Z) :
    B.comp (B.pair f g) h = B.pair (B.comp f h) (B.comp g h) :=
  B.pair_uniq _ _ _ (by rw [B.comp_assoc, B.fst_pair]) (by rw [B.comp_assoc, B.snd_pair])

theorem fst_pair' (B : CartCat) {W Z X Y : B.Obj} (f : B.Hom Z X) (g : B.Hom Z Y) (h : B.Hom W Z) :
    B.comp (B.fst X Y) (B.comp (B.pair f g) h) = B.comp f h := by
  rw [B.comp_assoc, B.fst_pair]

theorem snd_pair' (B : CartCat) {W Z X Y : B.Obj} (f : B.Hom Z X) (g : B.Hom Z Y) (h : B.Hom W Z) :
    B.comp (B.snd X Y) (B.comp (B.pair f g) h) = B.comp g h := by
  rw [B.comp_assoc, B.snd_pair]

def fromBase (B : CartCat) (X Y : B.Obj) (a : B.Hom Y X) : CartLeftComod B X Y where
  coact := B.pair a (B.id Y)
  counit_act := B.snd_pair _ _
  coassoc_act := by
    simp only [CartCat.diag, pair_comp, B.fst_pair, B.snd_pair, ← B.comp_assoc, 
      B.id_comp, B.comp_id]

theorem part1a : ∀ (B : CartCat) (X : B.Obj) (C : CartComonoid B X),
    C.comul = B.diag X ∧ C.counit = B.termMap X := fun B X C =>
  ⟨B.pair_uniq _ _ _ C.right_counit C.left_counit, B.term_uniq _⟩

theorem part1b : ∀ (B : CartCat) (X Y : B.Obj),
    ∃ (toBase : CartLeftComod B X Y → B.Hom Y X)
      (fromBase : B.Hom Y X → CartLeftComod B X Y),
      (∀ M, fromBase (toBase M) = M) ∧
      (∀ a, toBase (fromBase a) = a) := by
  intro B X Y
  refine ⟨fun M => B.comp (B.fst X Y) M.coact, fromBase B X Y, ?_, ?_⟩
  · rintro ⟨c, h1, h2⟩
    simp only [fromBase, CartLeftComod.mk.injEq]
    exact (B.pair_uniq _ _ c rfl h1).symm
  · intro a; exact B.fst_pair _ _

/-! Pillar 1c -/

theorem comul_eq (T : TotMonoid) : T.comul = diagCont T.space := by
  apply cm_ext; intro x
  have h1 := congrArg (fun f => ContMap.fn f x) T.left_counit
  have h2 := congrArg (fun f => ContMap.fn f x) T.right_counit
  exact Prod.ext h2 h1

theorem cast_add' {α : Type} (F : α → AbGrp) {x y : α} (h : x = y) (b c : (F x).Carrier) :
    (h ▸ (F x).add b c : (F y).Carrier) = (F y).add (h ▸ b) (h ▸ c) := by
  subst h; rfl

def toR (T : TotMonoid) : RingedTopSp where
  space := T.space
  ring x :=
    have h1 : x = (T.comul.fn x).1 := by rw [comul_eq]; rfl
    have h2 : x = (T.comul.fn x).2 := by rw [comul_eq]; rfl
    { toAbGrp := T.fiber x
      one := T.one x
      mul := fun a b => T.mul x (h1 ▸ a) (h2 ▸ b)
      mul_assoc := fun a b c => T.mul_assoc x a b c h1 h2
      one_mul := fun a => T.one_mul x a h1 h2
      mul_one := fun a => T.mul_one x a h1 h2
      mul_add := fun a b c => by
        rw [cast_add' T.fiber h2]
        exact T.mul_add x _ _ _
      add_mul := fun a b c => by
        rw [cast_add' T.fiber h1]
        exact T.add_mul x _ _ _ }

def fromR (R : RingedTopSp) : TotMonoid where
  space := R.space
  fiber x := (R.ring x).toAbGrp
  comul := diagCont R.space
  counit := ptCont R.space
  left_counit := cm_ext fun _ => rfl
  right_counit := cm_ext fun _ => rfl
  mul x a b := (R.ring x).mul a b
  one x := (R.ring x).one
  mul_assoc x a b c _ _ := (R.ring x).mul_assoc a b c
  one_mul x a _ _ := (R.ring x).one_mul a
  mul_one x a _ _ := (R.ring x).mul_one a
  mul_add x a b c := (R.ring x).mul_add a b c
  add_mul x a b c := (R.ring x).add_mul a b c

theorem part1c : ∃ (toRinged : TotMonoid → RingedTopSp)
        (fromRinged : RingedTopSp → TotMonoid),
        (∀ T, fromRinged (toRinged T) = T) ∧
        (∀ R, toRinged (fromRinged R) = R) := by
  refine ⟨toR, fromR, ?_, ?_⟩
  · intro T
    have hc := comul_eq T
    obtain ⟨sp, fib, comul, counit, lc, rc, mul, one, ma, om, mo, mad, adm⟩ := T
    simp only at hc
    subst hc
    have hu : counit = ptCont sp := pt_uniq _ _
    subst hu
    rfl
  · intro R
    rfl

/-! Pillar 1d -/

theorem coact_eq {R : RingedTopSp} (T : TotLeftMod R) :
    T.coact = pairCont (compCont (fstTop _ _) T.coact) (idCont T.space) := by
  apply cm_ext; intro y
  have h1 := congrArg (fun f => ContMap.fn f y) T.counit_act
  exact Prod.ext rfl h1

def toV {R : RingedTopSp} (T : TotLeftMod R) : VarMod R where
  space := T.space
  baseMap := compCont (fstTop _ _) T.coact
  mod y :=
    have hy : y = (T.coact.fn y).2 := by rw [coact_eq]; rfl
    { toAbGrp := T.fiber y
      smul := fun r m => T.act y r (hy ▸ m)
      one_smul := fun m => T.one_act y m hy
      mul_smul := fun r s m => T.mul_act y r s m hy
      smul_add := fun r m n => by
        rw [cast_add' T.fiber hy]
        exact T.act_add y _ _ _
      add_smul := fun r s m => T.add_act y r s _ }

def fromV {R : RingedTopSp} (M : VarMod R) : TotLeftMod R where
  space := M.space
  fiber y := (M.mod y).toAbGrp
  coact := pairCont M.baseMap (idCont M.space)
  counit_act := cm_ext fun _ => rfl
  act y r m := (M.mod y).smul r m
  one_act y m _ := (M.mod y).one_smul m
  mul_act y r s m _ := (M.mod y).mul_smul r s m
  act_add y r m n := (M.mod y).smul_add r m n
  add_act y r s m := (M.mod y).add_smul r s m

theorem part1d : ∀ (R : RingedTopSp),
        ∃ (toVar : TotLeftMod R → VarMod R)
          (fromVar : VarMod R → TotLeftMod R),
          (∀ T, fromVar (toVar T) = T) ∧
          (∀ M, toVar (fromVar M) = M) := by
  intro R
  refine ⟨toV, fromV, ?_, ?_⟩
  · intro T
    have hc := coact_eq T
    obtain ⟨sp, fib, coact, ca, act, oa, ma, aa, ada⟩ := T
    simp only at hc
    generalize compCont (fstTop R.space sp) coact = b at hc
    subst hc
    rfl
  · intro M
    rfl


/-! Pillar 2 -/

def zeroMod (A : AssocRing) : LeftMod A where
  Carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_neg _ := rfl
  smul _ _ := PUnit.unit
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl

def emptyTop : TopSp where
  Carrier := Empty
  IsOpen _ := True
  isOpen_univ := trivial
  isOpen_inter _ _ _ _ := trivial
  isOpen_sUnion _ _ := trivial

def Mpt : VarMod ptIntRingedSp := ⟨ptTop, idCont ptTop, fun _ => zeroMod intRing⟩

def Mempty : VarMod ptIntRingedSp :=
  ⟨emptyTop, ⟨fun e => e.elim, fun _ _ => trivial⟩, fun y => y.elim⟩

def ptCat : CatOn (VarMod ptIntRingedSp) VarModHom where
  id M := ⟨idCont M.space, rfl, fun y => ⟨fun m => m, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  comp g f := ⟨compCont g.map f.map, pt_uniq _ _, fun y =>
    ⟨fun m => (g.fiberHom (f.map.fn y)).fn ((f.fiberHom y).fn m),
     fun m1 m2 => by
       show (g.fiberHom (f.map.fn y)).fn ((f.fiberHom y).fn _) = _
       rw [(f.fiberHom y).map_add]; exact (g.fiberHom (f.map.fn y)).map_add _ _,
     fun r m => by
       show (g.fiberHom (f.map.fn y)).fn ((f.fiberHom y).fn _) = _
       rw [(f.fiberHom y).map_smul]; exact (g.fiberHom (f.map.fn y)).map_smul _ _⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

theorem no_hom : VarModHom Mpt Mempty → False := fun f => (f.map.fn PUnit.unit).elim

theorem part2a : ∀ (R : RingedTopSp) (C : CatOn (VarMod R) VarModHom) (M N : VarMod R),
        (¬ ∃ f : ContMap M.space N.space, compCont N.baseMap f = M.baseMap) →
        ((VarModHom M N → False) ∧ (PreadditiveCat C → False)) := by
  intro R C M N h
  have h1 : VarModHom M N → False := fun f => h ⟨f.map, f.overBase⟩
  exact ⟨h1, fun P => h1 (P.zero M N)⟩

theorem part2b : ∃ (C : CatOn (VarMod ptIntRingedSp) VarModHom),
        (∃ M N : VarMod ptIntRingedSp, (VarModHom M N → False)) ∧
        (PreadditiveCat C → False) ∧
        (¬ ∃ Z : VarMod ptIntRingedSp, IsZeroObj C Z) := by
  refine ⟨ptCat, ⟨Mpt, Mempty, no_hom⟩, fun P => no_hom (P.zero Mpt Mempty), ?_⟩
  rintro ⟨Z, h1, h2⟩
  obtain ⟨f, -⟩ := h1 Mempty
  obtain ⟨g, -⟩ := h2 Mpt
  exact (f.map.fn (g.map.fn PUnit.unit)).elim

/-! Pillar 3 -/

def abAcg (A : AbGrp) : AddCommGroup A.Carrier :=
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  { add := A.add, zero := A.zero, neg := A.neg, add_assoc := A.add_assoc, zero_add := A.zero_add,
    add_zero := fun a => (A.add_comm a A.zero).trans (A.zero_add a),
    nsmul := nsmulRec, zsmul := zsmulRec,
    neg_add_cancel := fun a => (A.add_comm (A.neg a) a).trans (A.add_neg a),
    add_comm := A.add_comm }

theorem g_aaac (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  let _ := abAcg A; exact add_add_add_comm a b c d

theorem g_neg_add (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  let _ := abAcg A; exact neg_add a b

theorem g_cancel (A : AbGrp) (a b c : A.Carrier) (h : A.add a b = A.add a c) : b = c := by
  let _ := abAcg A; exact add_left_cancel h

theorem g_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a :=
  (A.add_comm a A.zero).trans (A.zero_add a)

theorem g_neg_uniq (A : AbGrp) (a b : A.Carrier) (h : A.add a b = A.zero) : b = A.neg a := by
  apply g_cancel A a; rw [h, A.add_neg]

theorem m_smul_zero {R : AssocRing} (M : LeftMod R) (r : R.Carrier) : M.smul r M.zero = M.zero := by
  have h := M.smul_add r M.zero M.zero
  rw [M.zero_add] at h
  apply g_cancel M.toAbGrp (M.smul r M.zero)
  rw [g_add_zero]; exact h.symm

theorem m_smul_neg {R : AssocRing} (M : LeftMod R) (r : R.Carrier) (m : M.Carrier) :
    M.smul r (M.neg m) = M.neg (M.smul r m) := by
  apply g_neg_uniq
  rw [← M.smul_add, M.add_neg, m_smul_zero]

theorem h_zero {R : AssocRing} {M N : LeftMod R} (f : LeftModHom M N) : f.fn M.zero = N.zero := by
  have h := f.map_add M.zero M.zero
  rw [M.zero_add] at h
  apply g_cancel N.toAbGrp (f.fn M.zero)
  rw [g_add_zero]; exact h.symm

theorem lmh_ext {R : AssocRing} {M N : LeftMod R} {f g : LeftModHom M N} (h : ∀ m, f.fn m = g.fn m) :
    f = g := by
  cases f; cases g; simp only [LeftModHom.mk.injEq]; funext m; exact h m

theorem fmh_ext {R : RingedTopSp} {Y : TopSp} {a : ContMap Y R.space} {M N : FiberModObj R a}
    {f g : FiberModHom M N} (h : ∀ y m, (f.fiberHom y).fn m = (g.fiberHom y).fn m) : f = g := by
  cases f; cases g; simp only [FiberModHom.mk.injEq]; funext y; exact lmh_ext (h y)

def fibCat (R : RingedTopSp) (Y : TopSp) (a : ContMap Y R.space) :
    CatOn (FiberModObj R a) FiberModHom where
  id M := ⟨fun y => ⟨fun m => m, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  comp g f := ⟨fun y => ⟨fun m => (g.fiberHom y).fn ((f.fiberHom y).fn m),
    fun m1 m2 => by simp only [LeftModHom.map_add],
    fun r m => by simp only [LeftModHom.map_smul]⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def fibPre (R : RingedTopSp) (Y : TopSp) (a : ContMap Y R.space) : PreadditiveCat (fibCat R Y a) where
  zero M N := ⟨fun y => ⟨fun _ => (N.mod y).zero, fun _ _ => ((N.mod y).zero_add _).symm,
    fun r _ => (m_smul_zero (N.mod y) r).symm⟩⟩
  add f g := ⟨fun y => ⟨fun m => _root_.OMA.S_mo_41508.AbGrp.add _ ((f.fiberHom y).fn m) ((g.fiberHom y).fn m),
    fun m1 m2 => by simp only [LeftModHom.map_add]; exact g_aaac _ _ _ _ _,
    fun r m => by simp only [LeftModHom.map_smul]; exact ((LeftMod.smul_add _ _ _ _)).symm⟩⟩
  neg f := ⟨fun y => ⟨fun m => _root_.OMA.S_mo_41508.AbGrp.neg _ ((f.fiberHom y).fn m),
    fun m1 m2 => by simp only [LeftModHom.map_add]; exact g_neg_add _ _ _,
    fun r m => by simp only [LeftModHom.map_smul]; exact (m_smul_neg _ _ _).symm⟩⟩
  add_assoc _ _ _ := fmh_ext fun _ _ => AbGrp.add_assoc _ _ _ _
  add_comm _ _ := fmh_ext fun _ _ => AbGrp.add_comm _ _ _
  zero_add _ := fmh_ext fun _ _ => AbGrp.zero_add _ _
  add_neg _ := fmh_ext fun _ _ => AbGrp.add_neg _ _
  comp_zero g := fmh_ext fun _ _ => h_zero _
  zero_comp _ := rfl
  comp_add _ _ _ := fmh_ext fun _ _ => LeftModHom.map_add _ _ _
  add_comp _ _ _ := rfl

theorem part3 : ∀ (R : RingedTopSp) (Y : TopSp) (a : ContMap Y R.space),
      ∃ (C : CatOn (FiberModObj R a) FiberModHom),
        Nonempty (PreadditiveCat C) ∧
        ∃ Z : FiberModObj R a, IsZeroObj C Z := by
  intro R Y a
  refine ⟨fibCat R Y a, ⟨fibPre R Y a⟩, ⟨fun y => zeroMod _⟩, ?_, ?_⟩
  · intro X
    refine ⟨(fibPre R Y a).zero _ X, fun g => fmh_ext fun y m => ?_⟩
    exact h_zero (g.fiberHom y)
  · intro X
    exact ⟨⟨fun y => ⟨fun _ => PUnit.unit, fun _ _ => rfl, fun _ _ => rfl⟩⟩, fun g => fmh_ext fun _ _ => rfl⟩

/-! Pillar 4 -/

theorem part4a : ∃ (toRing : { R : RingedTopSp // R.space = ptTop } → AssocRing)
        (fromRing : AssocRing → { R : RingedTopSp // R.space = ptTop }),
        (∀ R, fromRing (toRing R) = R) ∧
        (∀ A, toRing (fromRing A) = A) := by
  refine ⟨fun R => R.1.ring (cast (congrArg TopSp.Carrier R.2).symm PUnit.unit),
    fun A => ⟨⟨ptTop, fun _ => A⟩, rfl⟩, ?_, fun _ => rfl⟩
  rintro ⟨⟨sp, ring⟩, h⟩
  revert h; intro (h : sp = ptTop)
  subst h
  apply Subtype.ext
  congr 1

theorem part4b : ∀ (A B : AssocRing),
        let RA : RingedTopSp := ⟨ptTop, fun _ => A⟩
        let RB : RingedTopSp := ⟨ptTop, fun _ => B⟩
        ∃ (toBimod : { M : SpaceBimodule RA RB // M.space = ptTop } → ClassicalBimodule A B)
          (fromBimod : ClassicalBimodule A B → { M : SpaceBimodule RA RB // M.space = ptTop }),
          (∀ M, fromBimod (toBimod M) = M) ∧
          (∀ N, toBimod (fromBimod N) = N) := by
  intro A B RA RB
  refine ⟨fun M => M.1.bimod (cast (congrArg TopSp.Carrier M.2).symm PUnit.unit),
    fun N => ⟨⟨ptTop, idCont ptTop, idCont ptTop, fun _ => N⟩, rfl⟩, ?_, fun _ => rfl⟩
  rintro ⟨⟨sp, tl, tr, bm⟩, h⟩
  revert h; intro (h : sp = ptTop)
  subst h
  have e1 : tl = idCont ptTop := cm_ext fun _ => rfl
  have e2 : tr = idCont ptTop := cm_ext fun _ => rfl
  subst e1; subst e2
  apply Subtype.ext
  congr 1

theorem part4c : ∀ {W Z X T : TopSp} (a : ContMap W X) (pX : ContMap Z X)
        (g1 : ContMap T W) (g2 : ContMap T Z),
        compCont a g1 = compCont pX g2 →
        ∃ h : ContMap T (fiberProdTop a pX),
          compCont (fiberProdFst a pX) h = g1 ∧
          compCont (fiberProdSnd a pX) h = g2 ∧
          ∀ h' : ContMap T (fiberProdTop a pX),
            compCont (fiberProdFst a pX) h' = g1 →
            compCont (fiberProdSnd a pX) h' = g2 → h' = h := by
  intro W Z X T a pX g1 g2 hg
  have hfn : ∀ t, a.fn (g1.fn t) = pX.fn (g2.fn t) := fun t => congrArg (fun f => ContMap.fn f t) hg
  refine ⟨⟨fun t => ⟨(g1.fn t, g2.fn t), hfn t⟩, fun U hU => ?_⟩, cm_ext fun _ => rfl,
    cm_ext fun _ => rfl, ?_⟩
  · obtain ⟨V, hV, hUV⟩ := hU
    have e : (fun t => U ⟨(g1.fn t, g2.fn t), hfn t⟩) = fun t => V (g1.fn t, g2.fn t) :=
      funext fun t => propext (hUV _)
    rw [e]; exact pair_open g1 g2 V hV
  · intro h' h1 h2
    apply cm_ext; intro t
    apply Subtype.ext
    exact Prod.ext (congrArg (fun f => ContMap.fn f t) h1) (congrArg (fun f => ContMap.fn f t) h2)

theorem part4d : ∃ (toPt : ContMap (fiberProdTop (idCont ptTop) (idCont ptTop)) ptTop)
        (fromPt : ContMap ptTop (fiberProdTop (idCont ptTop) (idCont ptTop))),
        compCont fromPt toPt = idCont (fiberProdTop (idCont ptTop) (idCont ptTop)) ∧
        compCont toPt fromPt = idCont ptTop := by
  refine ⟨⟨fun _ => PUnit.unit, fun U _ => ⟨fun _ => U PUnit.unit, fun _ hp =>
      ⟨fun _ => True, fun _ => True, trivial, trivial, trivial, trivial, fun _ _ _ => hp⟩,
      fun _ => Iff.rfl⟩⟩,
    ⟨fun _ => ⟨(PUnit.unit, PUnit.unit), rfl⟩, fun _ _ => trivial⟩, ?_, cm_ext fun _ => rfl⟩
  apply cm_ext; intro x
  apply Subtype.ext; rfl

end P41508

open P41508 in
theorem OMA.solution : type_of% @OMA.S_mo_41508.main :=
  ⟨⟨part1a, part1b, part1c, part1d⟩, ⟨part2a, part2b⟩, part3, ⟨part4a, part4b, part4c, part4d⟩⟩
