import OMAStatements.S_mo_451766
import Mathlib
-- Credit: @pankajarm
-- Proof: K(Ab) built on chain maps mod homotopy; H_0 with Z and Z/2 coefficients;
-- coproduct preservation via Q/Z-character test complexes.
open OMA.S_mo_451766

namespace X192M451

instance abAdd (G : AbGrp) : Add G.Carrier := ⟨G.add⟩
instance abZero (G : AbGrp) : Zero G.Carrier := ⟨G.zero⟩
instance abNeg (G : AbGrp) : Neg G.Carrier := ⟨G.neg⟩

instance abInst (G : AbGrp) : AddCommGroup G.Carrier :=
  { AddGroup.ofLeftAxioms G.add_assoc G.zero_add G.add_left_neg with
    add_comm := G.add_comm }

@[simp] theorem ab_add (G : AbGrp) (x y : G.Carrier) : G.add x y = x + y := rfl
@[simp] theorem ab_zero (G : AbGrp) : G.zero = (0 : G.Carrier) := rfl
@[simp] theorem ab_neg (G : AbGrp) (x : G.Carrier) : G.neg x = -x := rfl

def toAM {A B : AbGrp} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

@[simp] theorem toAM_apply {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    toAM f x = f.toFun x := rfl

@[simp] theorem hom_add' {A B : AbGrp} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y
@[simp] theorem hom_zero {A B : AbGrp} (f : AbHom A B) : f.toFun 0 = 0 := (toAM f).map_zero
@[simp] theorem hom_neg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (-x) = -(f.toFun x) := (toAM f).map_neg x
@[simp] theorem hom_sub {A B : AbGrp} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := (toAM f).map_sub x y
@[simp] theorem hom_zsmul {A B : AbGrp} (f : AbHom A B) (n : ℤ) (x : A.Carrier) :
    f.toFun (n • x) = n • f.toFun x := map_zsmul (toAM f) n x

theorem hom_ext' {A B : AbGrp} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

/-- generic part 1 -/
theorem exact_wc_iff {A X B : AbGrp} (F : AbHom A X) (G : AbHom X B)
    (hex : IsExactAt F G) :
    IsWeakCokernel F G ↔ ImageSplits G := by
  have hGF : ∀ a, G.toFun (F.toFun a) = 0 := fun a => (hex _).2 ⟨a, rfl⟩
  constructor
  · rintro ⟨-, hw⟩
    let u : AbHom X (imageSubgroup G) :=
      ⟨fun x => ⟨G.toFun x, x, rfl⟩, fun x y => Subtype.ext (G.map_add x y)⟩
    obtain ⟨v, hv⟩ := hw (imageSubgroup G) u (hom_ext' fun a => Subtype.ext (hGF a))
    refine ⟨v, hom_ext' ?_⟩
    rintro ⟨b, x, rfl⟩
    exact congrArg (fun w => w.toFun x) hv
  · rintro ⟨r, hr⟩
    refine ⟨hom_ext' fun a => hGF a, ?_⟩
    intro T u hu
    have hu' : ∀ a, u.toFun (F.toFun a) = 0 := fun a => congrArg (fun w => w.toFun a) hu
    have key : ∀ x y, G.toFun x = G.toFun y → u.toFun x = u.toFun y := by
      intro x y hxy
      obtain ⟨a, ha⟩ := (hex (x - y)).1 (by simp [hxy])
      have h1 := hu' a
      rw [ha, hom_sub] at h1
      exact sub_eq_zero.mp h1
    let c : B.Carrier → X.Carrier := fun b => Classical.choose (r.toFun b).property
    have hc : ∀ b, G.toFun (c b) = (r.toFun b).val :=
      fun b => Classical.choose_spec (r.toFun b).property
    refine ⟨⟨fun b => u.toFun (c b), fun b1 b2 => ?_⟩, hom_ext' fun x => ?_⟩
    · show u.toFun (c (b1 + b2)) = u.toFun (c b1) + u.toFun (c b2)
      rw [← hom_add']
      apply key
      rw [hc, hom_add' G, hc, hc, hom_add' r]; rfl
    · show u.toFun (c (G.toFun x)) = u.toFun x
      apply key
      rw [hc]
      have := congrArg (fun w => w.toFun ⟨G.toFun x, x, rfl⟩) hr
      exact congrArg Subtype.val this

/-- generic part 2 -/
theorem split_of_two {X B : AbGrp} (G : AbHom X B) (h2 : ∀ x : B.Carrier, x + x = 0) :
    ImageSplits G := by
  let _ : Module (ZMod 2) B.Carrier :=
    AddCommGroup.zmodModule (n := 2) (fun x => by rw [two_nsmul]; exact h2 x)
  let S : AddSubgroup B.Carrier := (toAM G).range
  let S' : Submodule (ZMod 2) B.Carrier := AddSubgroup.toZModSubmodule 2 S
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl S'
  let p := Submodule.projectionOnto S' q hq
  have hmem : ∀ b, ∃ x, G.toFun x = (p b).val := by
    intro b
    have h := (p b).2
    rw [AddSubgroup.mem_toZModSubmodule] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨x, hx⟩
  refine ⟨⟨fun b => ⟨(p b).val, hmem b⟩, fun b1 b2 => ?_⟩, hom_ext' ?_⟩
  · apply Subtype.ext
    show (p (b1 + b2)).val = (p b1).val + (p b2).val
    rw [map_add]; rfl
  · rintro ⟨b, x, rfl⟩
    apply Subtype.ext
    show (p (G.toFun x)).val = G.toFun x
    have hm : G.toFun x ∈ S' := by
      rw [AddSubgroup.mem_toZModSubmodule]; exact ⟨x, rfl⟩
    have := Submodule.projectionOnto_apply_left hq ⟨G.toFun x, hm⟩
    exact congrArg Subtype.val this

end X192M451

namespace X192M451

def castG (G : ℤ → AbGrp) {a b : ℤ} (e : a = b) (x : (G a).Carrier) : (G b).Carrier :=
  @Eq.rec ℤ a (fun k _ => (G k).Carrier) x b e

@[simp] theorem castG_self (G : ℤ → AbGrp) {a : ℤ} (e : a = a) (x : (G a).Carrier) :
    castG G e x = x := rfl
@[simp] theorem castG_castG (G : ℤ → AbGrp) {a b c : ℤ} (e1 : a = b) (e2 : b = c)
    (x : (G a).Carrier) : castG G e2 (castG G e1 x) = castG G (e1.trans e2) x := by
  subst e1; subst e2; rfl
@[simp] theorem castG_add (G : ℤ → AbGrp) {a b : ℤ} (e : a = b) (x y : (G a).Carrier) :
    castG G e (x + y) = castG G e x + castG G e y := by subst e; rfl
@[simp] theorem castG_zero (G : ℤ → AbGrp) {a b : ℤ} (e : a = b) :
    castG G e 0 = 0 := by subst e; rfl
@[simp] theorem castG_neg (G : ℤ → AbGrp) {a b : ℤ} (e : a = b) (x : (G a).Carrier) :
    castG G e (-x) = -castG G e x := by subst e; rfl
@[simp] theorem castG_zsmul (G : ℤ → AbGrp) {a b : ℤ} (e : a = b) (m : ℤ) (x : (G a).Carrier) :
    castG G e (m • x) = m • castG G e x := by subst e; rfl
theorem castG_fn {A B : ChainComplex} (f : ChainMap A B) {a b : ℤ} (e : a = b)
    (x : (A.grp a).Carrier) :
    castG B.grp e ((f.fn a).toFun x) = (f.fn b).toFun (castG A.grp e x) := by subst e; rfl
theorem castG_d (X : ChainComplex) {a b : ℤ} (e : a = b) (e' : a - 1 = b - 1)
    (y : (X.grp a).Carrier) :
    castG X.grp e' ((X.d a).toFun y) = (X.d b).toFun (castG X.grp e y) := by subst e; rfl
theorem castG_s {A B : ChainComplex} (s : ∀ n, AbHom (A.grp n) (B.grp (n + 1))) {a b : ℤ}
    (e : a = b) (e' : a + 1 = b + 1) (x : (A.grp a).Carrier) :
    castG B.grp e' ((s a).toFun x) = (s b).toFun (castG A.grp e x) := by subst e; rfl

theorem castG_cone {A X : ChainComplex} (f : ChainMap A X) {a b : ℤ} (e : a = b)
    (e' : a - 1 = b - 1) (p : ((mappingCone f).grp a).Carrier) :
    castG (mappingCone f).grp e p = (castG X.grp e p.1, castG A.grp e' p.2) := by
  subst e; rfl

@[simp] theorem cone_add_fst {A X : ChainComplex} (f : ChainMap A X) (n : ℤ)
    (p q : ((mappingCone f).grp n).Carrier) : (p + q).1 = p.1 + q.1 := rfl
@[simp] theorem cone_add_snd {A X : ChainComplex} (f : ChainMap A X) (n : ℤ)
    (p q : ((mappingCone f).grp n).Carrier) : (p + q).2 = p.2 + q.2 := rfl
@[simp] theorem cone_neg_fst {A X : ChainComplex} (f : ChainMap A X) (n : ℤ)
    (p : ((mappingCone f).grp n).Carrier) : (-p).1 = -p.1 := rfl
@[simp] theorem cone_neg_snd {A X : ChainComplex} (f : ChainMap A X) (n : ℤ)
    (p : ((mappingCone f).grp n).Carrier) : (-p).2 = -p.2 := rfl
@[simp] theorem cone_zero_fst {A X : ChainComplex} (f : ChainMap A X) (n : ℤ) :
    (0 : ((mappingCone f).grp n).Carrier).1 = 0 := rfl
@[simp] theorem cone_zero_snd {A X : ChainComplex} (f : ChainMap A X) (n : ℤ) :
    (0 : ((mappingCone f).grp n).Carrier).2 = 0 := rfl
@[simp] theorem cone_d_fst {A X : ChainComplex} (f : ChainMap A X) (n : ℤ)
    (p : ((mappingCone f).grp n).Carrier) :
    (((mappingCone f).d n).toFun p).1 = (X.d n).toFun p.1 + (f.fn (n - 1)).toFun p.2 := rfl
@[simp] theorem cone_d_snd {A X : ChainComplex} (f : ChainMap A X) (n : ℤ)
    (p : ((mappingCone f).grp n).Carrier) :
    (((mappingCone f).d n).toFun p).2 = -(A.d (n - 1)).toFun p.2 := rfl
@[simp] theorem cone_incl_fst {A X : ChainComplex} (f : ChainMap A X) (n : ℤ)
    (x : (X.grp n).Carrier) : (((mappingConeIncl f).fn n).toFun x).1 = x := rfl
@[simp] theorem cone_incl_snd {A X : ChainComplex} (f : ChainMap A X) (n : ℤ)
    (x : (X.grp n).Carrier) : (((mappingConeIncl f).fn n).toFun x).2 = 0 := rfl
@[simp] theorem castG_cone_fst {A X : ChainComplex} (f : ChainMap A X) {a b : ℤ} (e : a = b)
    (p : ((mappingCone f).grp a).Carrier) :
    (castG (mappingCone f).grp e p).1 = castG X.grp e p.1 := by subst e; rfl
@[simp] theorem castG_cone_snd {A X : ChainComplex} (f : ChainMap A X) {a b : ℤ} (e : a = b)
    (p : ((mappingCone f).grp a).Carrier) :
    (castG (mappingCone f).grp e p).2 = castG A.grp (congrArg (fun k => k - 1) e) p.2 := by
  subst e; rfl

theorem htpy_iff {A B : ChainComplex} (f g : ChainMap A B) :
    ChainHomotopy f g ↔ ∃ s : ∀ n, AbHom (A.grp n) (B.grp (n + 1)), ∀ n x,
      (f.fn n).toFun x + -((g.fn n).toFun x) =
        castG B.grp (Int.add_sub_cancel n 1) ((B.d (n + 1)).toFun ((s n).toFun x)) +
        castG B.grp (Int.sub_add_cancel n 1) ((s (n - 1)).toFun ((A.d n).toFun x)) := Iff.rfl

theorem chain_ext {A B : ChainComplex} {f g : ChainMap A B}
    (h : ∀ n x, (f.fn n).toFun x = (g.fn n).toFun x) : f = g := by
  cases f; cases g; congr; funext n; exact hom_ext' (h n)

def homNeg {A B : AbGrp} (s : AbHom A B) : AbHom A B :=
  ⟨fun x => -(s.toFun x), fun x y => by simp only [ab_add, hom_add', neg_add]⟩
def homAdd {A B : AbGrp} (s t : AbHom A B) : AbHom A B :=
  ⟨fun x => s.toFun x + t.toFun x, fun x y => by simp only [ab_add, hom_add']; abel⟩

@[simp] theorem homNeg_apply {A B : AbGrp} (s : AbHom A B) (x : A.Carrier) :
    (homNeg s).toFun x = -(s.toFun x) := rfl
@[simp] theorem homAdd_apply {A B : AbGrp} (s t : AbHom A B) (x : A.Carrier) :
    (homAdd s t).toFun x = s.toFun x + t.toFun x := rfl
@[simp] theorem zero_apply {A B : AbGrp} (x : A.Carrier) :
    (AbHom.zero A B).toFun x = 0 := rfl
@[simp] theorem comp_apply' {A B D : AbGrp} (g : AbHom B D) (f : AbHom A B) (x : A.Carrier) :
    (AbHom.comp g f).toFun x = g.toFun (f.toFun x) := rfl
@[simp] theorem chain_comp_apply {A B D : ChainComplex} (g : ChainMap B D) (f : ChainMap A B)
    (n : ℤ) (x : (A.grp n).Carrier) :
    ((ChainMap.comp g f).fn n).toFun x = (g.fn n).toFun ((f.fn n).toFun x) := rfl
@[simp] theorem chain_zero_apply {A B : ChainComplex} (n : ℤ) (x : (A.grp n).Carrier) :
    ((ChainMap.zero A B).fn n).toFun x = 0 := rfl
@[simp] theorem chain_id_apply {A : ChainComplex} (n : ℤ) (x : (A.grp n).Carrier) :
    ((ChainMap.id A).fn n).toFun x = x := rfl

theorem htpy_equiv {A B : ChainComplex} : Equivalence (@ChainHomotopy A B) where
  refl f := by
    rw [htpy_iff]
    refine ⟨fun n => AbHom.zero _ _, fun n x => ?_⟩
    simp
  symm := by
    intro f g h
    rw [htpy_iff] at h ⊢
    obtain ⟨s, hs⟩ := h
    refine ⟨fun n => homNeg (s n), fun n x => ?_⟩
    simp only [homNeg_apply, hom_neg, castG_neg]
    rw [← neg_add, ← hs n x]
    abel
  trans := by
    intro f g k h1 h2
    rw [htpy_iff] at h1 h2 ⊢
    obtain ⟨s, hs⟩ := h1
    obtain ⟨t, ht⟩ := h2
    refine ⟨fun n => homAdd (s n) (t n), fun n x => ?_⟩
    simp only [homAdd_apply, hom_add', castG_add]
    have e1 := hs n x
    have e2 := ht n x
    calc (f.fn n).toFun x + -(k.fn n).toFun x
        = ((f.fn n).toFun x + -(g.fn n).toFun x) + ((g.fn n).toFun x + -(k.fn n).toFun x) := by
          abel
      _ = _ := by rw [e1, e2]; abel

theorem htpy_of_eq {A B : ChainComplex} {f g : ChainMap A B}
    (h : (Quot.mk _ f : ChainHoHom A B) = Quot.mk _ g) : ChainHomotopy f g :=
  htpy_equiv.eqvGen_iff.mp (Quot.eqvGen_exact h)

theorem htpy_comp_left {A B D : ChainComplex} (g : ChainMap B D) {f f' : ChainMap A B}
    (h : ChainHomotopy f f') : ChainHomotopy (ChainMap.comp g f) (ChainMap.comp g f') := by
  rw [htpy_iff] at h ⊢
  obtain ⟨s, hs⟩ := h
  refine ⟨fun n => AbHom.comp (g.fn (n + 1)) (s n), fun n x => ?_⟩
  simp only [chain_comp_apply, comp_apply']
  rw [g.comm, castG_fn g, castG_fn g, ← hom_add', ← hs n x, hom_add', hom_neg]

theorem htpy_comp_right {A B D : ChainComplex} {g g' : ChainMap B D} (f : ChainMap A B)
    (h : ChainHomotopy g g') : ChainHomotopy (ChainMap.comp g f) (ChainMap.comp g' f) := by
  rw [htpy_iff] at h ⊢
  obtain ⟨s, hs⟩ := h
  refine ⟨fun n => AbHom.comp (s n) (f.fn n), fun n x => ?_⟩
  simp only [chain_comp_apply, comp_apply']
  rw [← f.comm]
  exact hs n ((f.fn n).toFun x)

def Kcomp {A B D : ChainComplex} : ChainHoHom B D → ChainHoHom A B → ChainHoHom A D :=
  Quot.map₂ (fun g f => ChainMap.comp g f) (fun g _ _ h => htpy_comp_left g h)
    (fun _ _ f h => htpy_comp_right f h)

theorem Kcomp_mk {A B D : ChainComplex} (g : ChainMap B D) (f : ChainMap A B) :
    Kcomp (Quot.mk _ g) (Quot.mk _ f) = Quot.mk _ (ChainMap.comp g f) := rfl

end X192M451

namespace X192M451

def inclH {A X : ChainComplex} (f0 : ChainMap A X) (n : ℤ) :
    AbHom (A.grp n) ((mappingCone f0).grp (n + 1)) :=
  ⟨fun a => ((0 : (X.grp (n + 1)).Carrier), castG A.grp (Int.add_sub_cancel n 1).symm a),
    fun a b => by
      apply Prod.ext
      · show (0 : (X.grp (n + 1)).Carrier) = 0 + 0
        simp
      · show castG A.grp _ (a + b) = castG A.grp _ a + castG A.grp _ b
        simp⟩

@[simp] theorem inclH_fst {A X : ChainComplex} (f0 : ChainMap A X) (n : ℤ) (a : (A.grp n).Carrier) :
    ((inclH f0 n).toFun a).1 = 0 := rfl
@[simp] theorem inclH_snd {A X : ChainComplex} (f0 : ChainMap A X) (n : ℤ) (a : (A.grp n).Carrier) :
    ((inclH f0 n).toFun a).2 = castG A.grp (Int.add_sub_cancel n 1).symm a := rfl

theorem incl_comp_htpy {A X : ChainComplex} (f0 : ChainMap A X) :
    ChainHomotopy (ChainMap.comp (mappingConeIncl f0) f0) (ChainMap.zero A (mappingCone f0)) := by
  rw [htpy_iff]
  refine ⟨inclH f0, fun n x => ?_⟩
  · apply Prod.ext
    · simp only [chain_comp_apply, cone_incl_fst, chain_zero_apply, cone_add_fst, cone_neg_fst,
        cone_zero_fst, castG_cone_fst, cone_d_fst, inclH_fst, inclH_snd, hom_zero, zero_add, castG_add, castG_zero,
        neg_zero, add_zero]
      rw [castG_fn f0]
      simp
    · simp only [chain_comp_apply, cone_incl_snd, chain_zero_apply, cone_add_snd, cone_neg_snd,
        cone_zero_snd, castG_cone_snd, cone_d_snd, inclH_fst, inclH_snd, castG_add, castG_neg, neg_zero, add_zero]
      rw [castG_d A (Int.add_sub_cancel n 1)]
      simp

/-- the homotopy category structure -/
def KC : CofiberCategory ChainComplex ChainHoHom where
  id X := Quot.mk _ (ChainMap.id X)
  comp := Kcomp
  id_comp := by
    intro X Y f
    induction f using Quot.ind
    rfl
  comp_id := by
    intro X Y f
    induction f using Quot.ind
    rfl
  comp_assoc := by
    intro W X Y Z h g f
    induction h using Quot.ind
    induction g using Quot.ind
    induction f using Quot.ind
    rfl
  zeroMor X Y := Quot.mk _ (ChainMap.zero X Y)
  comp_zero := by
    intro X Y Z f
    induction f using Quot.ind
    rfl
  zero_comp := by
    intro X Y Z g
    induction g using Quot.ind
    show Quot.mk _ _ = Quot.mk _ _
    congr 1
    exact chain_ext fun n x => by simp
  CofiberSeq := fun {A X B} f g =>
      ∃ (f0 : ChainMap A X) (hB : B = mappingCone f0),
        f = Quot.mk _ f0 ∧ hB ▸ g = Quot.mk _ (mappingConeIncl f0)
  cofiber_is_weak_cokernel := by
    intro A X B f g hfg
    obtain ⟨f0, hB, rfl, hg⟩ := hfg
    subst hB
    obtain rfl : g = _ := hg
    refine ⟨Quot.sound (incl_comp_htpy f0), ?_⟩
    intro T u hu
    induction u using Quot.ind with
    | mk u0 =>
    have hh := htpy_of_eq hu
    rw [htpy_iff] at hh
    obtain ⟨s, hs⟩ := hh
    let v : ChainMap (mappingCone f0) T :=
      { fn := fun n => ⟨fun p => (u0.fn n).toFun p.1 +
            castG T.grp (Int.sub_add_cancel n 1) ((s (n - 1)).toFun p.2), fun p q => by
              simp only [ab_add, cone_add_fst, cone_add_snd, hom_add', castG_add]; abel⟩
        comm := fun n p => by
          have H := hs (n - 1) p.2
          simp only [chain_comp_apply, chain_zero_apply, neg_zero, add_zero] at H
          show (T.d n).toFun ((u0.fn n).toFun p.1 +
              castG T.grp (Int.sub_add_cancel n 1) ((s (n - 1)).toFun p.2)) =
            (u0.fn (n - 1)).toFun (((mappingCone f0).d n).toFun p).1 +
              castG T.grp (Int.sub_add_cancel (n - 1) 1)
                ((s (n - 1 - 1)).toFun (((mappingCone f0).d n).toFun p).2)
          simp only [cone_d_fst, cone_d_snd, hom_add', hom_neg, castG_neg, u0.comm]
          rw [H, ← castG_d T (Int.sub_add_cancel n 1) (by omega)]
          abel }
    refine ⟨Quot.mk _ v, ?_⟩
    show Quot.mk _ _ = Quot.mk _ _
    congr 1
    refine chain_ext fun n x => ?_
    show (u0.fn n).toFun x + castG T.grp _ ((s (n - 1)).toFun 0) = (u0.fn n).toFun x
    simp
  HasCoprod := fun ι F S inj =>
      ∀ (T : ChainComplex) (u : ∀ i, ChainHoHom (F i) T),
        ∃ h : ChainHoHom S T,
          (∀ i, Kcomp h (inj i) = u i) ∧
          (∀ h' : ChainHoHom S T, (∀ i, Kcomp h' (inj i) = u i) → h' = h)

theorem KC_std : IsStandardChainHoCat KC :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

end X192M451

namespace X192M451

def ofACG (M : Type) [AddCommGroup M] : AbGrp :=
  ⟨M, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_comm, neg_add_cancel⟩

def toAbHom {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) :
    AbHom (ofACG M) (ofACG N) :=
  ⟨f, f.map_add⟩

def d1 (X : ChainComplex) : AbHom (X.grp 1) (X.grp 0) := X.d 1

theorem d0_d1 (X : ChainComplex) (y : (X.grp 1).Carrier) :
    (X.d 0).toFun ((d1 X).toFun y) = 0 := X.d_sq 1 y

def Zs (m : ℤ) (X : ChainComplex) : AddSubgroup (X.grp 0).Carrier where
  carrier := {x | ∃ y, (X.d 0).toFun x = m • y}
  add_mem' := by
    rintro a b ⟨y, hy⟩ ⟨z, hz⟩
    exact ⟨y + z, by rw [hom_add', hy, hz, smul_add]⟩
  zero_mem' := ⟨0, by rw [hom_zero, smul_zero]⟩
  neg_mem' := by
    rintro a ⟨y, hy⟩
    exact ⟨-y, by rw [hom_neg, hy, smul_neg]⟩

def Bs (m : ℤ) (X : ChainComplex) : AddSubgroup (X.grp 0).Carrier where
  carrier := {x | ∃ y z, x = (d1 X).toFun y + m • z}
  add_mem' := by
    rintro a b ⟨y, z, rfl⟩ ⟨y', z', rfl⟩
    exact ⟨y + y', z + z', by rw [hom_add', smul_add]; abel⟩
  zero_mem' := ⟨0, 0, by rw [hom_zero, smul_zero, add_zero]⟩
  neg_mem' := by
    rintro a ⟨y, z, rfl⟩
    exact ⟨-y, -z, by rw [hom_neg, smul_neg, neg_add]⟩

theorem Bs_le (m : ℤ) (X : ChainComplex) : Bs m X ≤ Zs m X := by
  rintro x ⟨y, z, rfl⟩
  refine ⟨(X.d 0).toFun z, ?_⟩
  rw [hom_add', hom_zsmul, d0_d1, zero_add]

abbrev Hgrp (m : ℤ) (X : ChainComplex) : Type :=
  ↥(Zs m X) ⧸ (Bs m X).addSubgroupOf (Zs m X)

def hobj (m : ℤ) (X : ChainComplex) : AbGrp := ofACG (Hgrp m X)

def resZ (m : ℤ) {X Y : ChainComplex} (φ : ChainMap X Y) : Zs m X →+ Zs m Y :=
  ((toAM (φ.fn 0)).comp (Zs m X).subtype).codRestrict (Zs m Y) (by
    rintro ⟨x, y, hy⟩
    refine ⟨(φ.fn (0 - 1)).toFun y, ?_⟩
    show (Y.d 0).toFun ((φ.fn 0).toFun x) = _
    rw [φ.comm, hy, hom_zsmul])

theorem resZ_le (m : ℤ) {X Y : ChainComplex} (φ : ChainMap X Y) :
    (Bs m X).addSubgroupOf (Zs m X) ≤ ((Bs m Y).addSubgroupOf (Zs m Y)).comap (resZ m φ) := by
  rintro ⟨x, hx⟩ hb
  rw [AddSubgroup.mem_addSubgroupOf] at hb
  obtain ⟨y, z, hyz⟩ := hb
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
  refine ⟨(φ.fn 1).toFun y, (φ.fn 0).toFun z, ?_⟩
  show (φ.fn 0).toFun x = _
  simp only at hyz
  rw [hyz, hom_add', hom_zsmul]
  congr 1
  exact (φ.comm 1 y).symm

def Hmap0 (m : ℤ) {X Y : ChainComplex} (φ : ChainMap X Y) : Hgrp m X →+ Hgrp m Y :=
  QuotientAddGroup.map _ _ (resZ m φ) (resZ_le m φ)

theorem Hmap0_mk (m : ℤ) {X Y : ChainComplex} (φ : ChainMap X Y) (x : (X.grp 0).Carrier)
    (hx : x ∈ Zs m X) :
    Hmap0 m φ (QuotientAddGroup.mk ⟨x, hx⟩) =
      QuotientAddGroup.mk ⟨(φ.fn 0).toFun x, (resZ m φ ⟨x, hx⟩).2⟩ := rfl

theorem Hmap0_htpy (m : ℤ) {X Y : ChainComplex} {φ ψ : ChainMap X Y}
    (h : ChainHomotopy φ ψ) : Hmap0 m φ = Hmap0 m ψ := by
  rw [htpy_iff] at h
  obtain ⟨s, hs⟩ := h
  apply QuotientAddGroup.addMonoidHom_ext
  ext ⟨x, hx⟩
  show Hmap0 m φ (QuotientAddGroup.mk ⟨x, hx⟩) = Hmap0 m ψ (QuotientAddGroup.mk ⟨x, hx⟩)
  rw [Hmap0_mk, Hmap0_mk, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  obtain ⟨y, hy⟩ := hx
  have H := hs 0 x
  rw [hy, hom_zsmul, castG_zsmul] at H
  have e1 : castG Y.grp (Int.add_sub_cancel 0 1) ((Y.d (0 + 1)).toFun ((s 0).toFun x)) =
      (d1 Y).toFun ((s 0).toFun x) := rfl
  rw [e1] at H
  refine ⟨-(s 0).toFun x, -castG Y.grp (Int.sub_add_cancel 0 1) ((s (0 - 1)).toFun y), ?_⟩
  show -(φ.fn 0).toFun x + (ψ.fn 0).toFun x = _
  rw [hom_neg, smul_neg, ← neg_add, ← H]
  abel

def hmap (m : ℤ) {X Y : ChainComplex} : ChainHoHom X Y → AbHom (hobj m X) (hobj m Y) :=
  Quot.lift (fun φ => toAbHom (Hmap0 m φ)) (fun _ _ h => by rw [Hmap0_htpy m h])

theorem hmap_mk (m : ℤ) {X Y : ChainComplex} (φ : ChainMap X Y) :
    hmap m (Quot.mk _ φ) = toAbHom (Hmap0 m φ) := rfl

theorem hmap_comp (m : ℤ) {X Y Z : ChainComplex} (g : ChainHoHom Y Z) (f : ChainHoHom X Y) :
    hmap m (Kcomp g f) = AbHom.comp (hmap m g) (hmap m f) := by
  induction g using Quot.ind
  induction f using Quot.ind
  apply hom_ext'
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H z => rfl

theorem hmap_id (m : ℤ) (X : ChainComplex) :
    hmap m (Quot.mk _ (ChainMap.id X)) = AbHom.id (hobj m X) := by
  apply hom_ext'
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H z => rfl

theorem hmap_zero (m : ℤ) (X Y : ChainComplex) :
    hmap m (Quot.mk _ (ChainMap.zero X Y)) = AbHom.zero (hobj m X) (hobj m Y) := by
  apply hom_ext'
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H z => rfl

end X192M451

namespace X192M451

def coneFst {A X : ChainComplex} (f : ChainMap A X) (n : ℤ) :
    ((mappingCone f).grp n).Carrier →+ (X.grp n).Carrier :=
  AddMonoidHom.mk' (fun p => p.1) (fun _ _ => rfl)
def coneSnd {A X : ChainComplex} (f : ChainMap A X) (n : ℤ) :
    ((mappingCone f).grp n).Carrier →+ (A.grp (n - 1)).Carrier :=
  AddMonoidHom.mk' (fun p => p.2) (fun _ _ => rfl)

theorem cone_zsmul_fst {A X : ChainComplex} (f : ChainMap A X) (n : ℤ) (m : ℤ)
    (p : ((mappingCone f).grp n).Carrier) : (m • p).1 = m • p.1 :=
  map_zsmul (coneFst f n) m p
theorem cone_zsmul_snd {A X : ChainComplex} (f : ChainMap A X) (n : ℤ) (m : ℤ)
    (p : ((mappingCone f).grp n).Carrier) : (m • p).2 = m • p.2 :=
  map_zsmul (coneSnd f n) m p

theorem H_exact (m : ℤ) {A X : ChainComplex} (f0 : ChainMap A X) (x : Hgrp m X)
    (h : Hmap0 m (mappingConeIncl f0) x = 0) : ∃ a, Hmap0 m f0 a = x := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
  obtain ⟨x, hx⟩ := z
  rw [Hmap0_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
  obtain ⟨y, z, hyz⟩ := h
  have h1 := congrArg Prod.fst hyz
  have h2 := congrArg Prod.snd hyz
  let a0 : (A.grp 0).Carrier := y.2
  let x1 : (X.grp 1).Carrier := y.1
  change x = (d1 X).toFun x1 + (f0.fn 0).toFun a0 + (m • z).1 at h1
  change (0 : (A.grp (0 - 1)).Carrier) = -(A.d 0).toFun a0 + (m • z).2 at h2
  rw [cone_zsmul_fst] at h1
  rw [cone_zsmul_snd] at h2
  have ha0 : a0 ∈ Zs m A := ⟨z.2, by
    have := congrArg (fun t => (A.d 0).toFun a0 + t) h2
    simp only [add_zero, add_neg_cancel_left] at this
    exact this⟩
  refine ⟨QuotientAddGroup.mk ⟨a0, ha0⟩, ?_⟩
  rw [Hmap0_mk, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  refine ⟨x1, z.1, ?_⟩
  show -(f0.fn 0).toFun a0 + x = _
  rw [h1]
  abel

theorem h_exact (m : ℤ) {A X B : ChainComplex} (f : ChainHoHom A X) (g : ChainHoHom X B)
    (hc : KC.CofiberSeq f g) : IsExactAt (hmap m f) (hmap m g) := by
  obtain ⟨f0, hB, rfl, hg⟩ := hc
  subst hB
  obtain rfl : g = _ := hg
  intro x
  constructor
  · intro h
    exact H_exact m f0 x h
  · rintro ⟨a, rfl⟩
    have h1 : Kcomp (Quot.mk _ (mappingConeIncl f0)) (Quot.mk _ f0) =
        Quot.mk _ (ChainMap.zero A (mappingCone f0)) := Quot.sound (incl_comp_htpy f0)
    have h2 : (hmap m (Kcomp (Quot.mk _ (mappingConeIncl f0)) (Quot.mk _ f0))).toFun a =
        (hmap m (Quot.mk _ (ChainMap.zero A (mappingCone f0)))).toFun a := by rw [h1]
    have h3 := congrArg (fun w : AbHom _ _ => w.toFun a)
      (hmap_comp m (Quot.mk _ (mappingConeIncl f0) : ChainHoHom X (mappingCone f0))
        (Quot.mk _ f0 : ChainHoHom A X))
    have h4 := congrArg (fun w : AbHom _ _ => w.toFun a) (hmap_zero m A (mappingCone f0))
    exact h3.symm.trans (h2.trans h4)

theorem H_tors (m : ℤ) (X : ChainComplex) (h : Hgrp m X) : m • h = 0 := by
  induction h using QuotientAddGroup.induction_on with
  | H z =>
  rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  refine ⟨0, z.1, ?_⟩
  rw [hom_zero, zero_add, AddSubgroup.coe_zsmul]

end X192M451

namespace X192M451

abbrev QZ : Type := AddCircle (1 : ℚ)

def tor (m : ℤ) : AddSubgroup QZ where
  carrier := {q | m • q = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [smul_add, ha, hb, add_zero]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [smul_neg, ha, neg_zero]

abbrev Rm (m : ℤ) : Type := ↥(tor m)

theorem Rm_tors (m : ℤ) (r : Rm m) : m • r = 0 := Subtype.ext (by
  rw [AddSubgroup.coe_zsmul]; exact r.2)

abbrev RcG (m : ℤ) (n : ℤ) : Type := PLift (n = 0) → Rm m

def Rc (m : ℤ) : ChainComplex where
  grp := fun n => ofACG (RcG m n)
  d := fun n => AbHom.zero _ _
  d_sq := fun _ _ => rfl

def appR (m : ℤ) {n : ℤ} (v : ((Rc m).grp n).Carrier) (h : n = 0) : Rm m :=
  (show RcG m n from v) ⟨h⟩

def mkR (m : ℤ) {n : ℤ} (f : PLift (n = 0) → Rm m) : ((Rc m).grp n).Carrier := f

@[simp] theorem appR_mkR (m : ℤ) {n : ℤ} (f : PLift (n = 0) → Rm m) (h : n = 0) :
    appR m (mkR m f) h = f ⟨h⟩ := rfl

theorem R_ext (m : ℤ) {n : ℤ} {v w : ((Rc m).grp n).Carrier}
    (h : ∀ hn : n = 0, (appR m v hn).val = (appR m w hn).val) : v = w := by
  funext ⟨hn⟩
  exact Subtype.ext (h hn)

@[simp] theorem appR_add (m : ℤ) {n : ℤ} (v w : ((Rc m).grp n).Carrier) (h : n = 0) :
    appR m (v + w) h = appR m v h + appR m w h := rfl
@[simp] theorem appR_zero (m : ℤ) {n : ℤ} (h : n = 0) :
    appR m (0 : ((Rc m).grp n).Carrier) h = 0 := rfl

def evR (m : ℤ) : ((Rc m).grp 0).Carrier →+ Rm m :=
  AddMonoidHom.mk' (fun v => appR m v rfl) (fun _ _ => rfl)

def Psi0 (m : ℤ) {X : ChainComplex} (φ : ChainMap X (Rc m)) : (X.grp 0).Carrier →+ Rm m :=
  (evR m).comp (toAM (φ.fn 0))

theorem Psi0_apply (m : ℤ) {X : ChainComplex} (φ : ChainMap X (Rc m)) (x : (X.grp 0).Carrier) :
    Psi0 m φ x = appR m ((φ.fn 0).toFun x) rfl := rfl

theorem Psi0_kill (m : ℤ) {X : ChainComplex} (φ : ChainMap X (Rc m)) :
    (Bs m X).addSubgroupOf (Zs m X) ≤ ((Psi0 m φ).comp (Zs m X).subtype).ker := by
  rintro ⟨x, hx⟩ hb
  rw [AddSubgroup.mem_addSubgroupOf] at hb
  obtain ⟨y, z, hyz⟩ := hb
  rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype]
  simp only at hyz
  subst hyz
  rw [map_add, map_zsmul, Rm_tors, add_zero]
  have hc := φ.comm 1 y
  have : (φ.fn 0).toFun ((d1 X).toFun y) = 0 := by
    rw [← show ((Rc m).d 1).toFun ((φ.fn 1).toFun y) = 0 from rfl]
    exact hc.symm
  rw [Psi0_apply, this]
  rfl

def Phi0 (m : ℤ) {X : ChainComplex} (φ : ChainMap X (Rc m)) : Hgrp m X →+ Rm m :=
  QuotientAddGroup.lift _ ((Psi0 m φ).comp (Zs m X).subtype) (Psi0_kill m φ)

theorem Phi0_mk (m : ℤ) {X : ChainComplex} (φ : ChainMap X (Rc m)) (x : (X.grp 0).Carrier)
    (hx : x ∈ Zs m X) :
    Phi0 m φ (QuotientAddGroup.mk ⟨x, hx⟩) = appR m ((φ.fn 0).toFun x) rfl := rfl

theorem Phi0_htpy (m : ℤ) {X : ChainComplex} {φ ψ : ChainMap X (Rc m)}
    (h : ChainHomotopy φ ψ) : Phi0 m φ = Phi0 m ψ := by
  rw [htpy_iff] at h
  obtain ⟨s, hs⟩ := h
  apply QuotientAddGroup.addMonoidHom_ext
  ext ⟨x, hx⟩
  show (Phi0 m φ (QuotientAddGroup.mk ⟨x, hx⟩)).val = (Phi0 m ψ (QuotientAddGroup.mk ⟨x, hx⟩)).val
  rw [Phi0_mk, Phi0_mk]
  obtain ⟨y, hy⟩ := hx
  have H := congrArg (evR m) (hs 0 x)
  rw [hy, hom_zsmul, castG_zsmul] at H
  have e1 : ((Rc m).d (0 + 1)).toFun ((s 0).toFun x) = 0 := rfl
  rw [e1, castG_zero, zero_add, map_add, map_neg, map_zsmul, Rm_tors] at H
  have H2 := congrArg Subtype.val H
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, ZeroMemClass.coe_zero] at H2
  have : (evR m ((φ.fn 0).toFun x)).val = (evR m ((ψ.fn 0).toFun x)).val := by
    rw [← sub_eq_zero, sub_eq_add_neg]; exact H2
  exact this

def Phi (m : ℤ) {X : ChainComplex} : ChainHoHom X (Rc m) → (Hgrp m X →+ Rm m) :=
  Quot.lift (Phi0 m) (fun _ _ h => Phi0_htpy m h)

theorem Phi_nat (m : ℤ) {X Y : ChainComplex} (ρ : ChainHoHom Y (Rc m)) (ψ : ChainHoHom X Y)
    (x : Hgrp m X) : Phi m (Kcomp ρ ψ) x = Phi m ρ ((hmap m ψ).toFun x) := by
  induction ρ using Quot.ind
  induction ψ using Quot.ind
  induction x using QuotientAddGroup.induction_on with
  | H z => rfl

theorem Phi_zero (m : ℤ) {X : ChainComplex} (x : Hgrp m X) :
    Phi m (Quot.mk _ (ChainMap.zero X (Rc m))) x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    show appR m (0 : ((Rc m).grp 0).Carrier) rfl = 0
    rfl

theorem Phi_surj (m : ℤ) {X : ChainComplex} (χ : Hgrp m X →+ Rm m) :
    ∃ ρ : ChainHoHom X (Rc m), Phi m ρ = χ := by
  let χ' : Zs m X →+ QZ := (tor m).subtype.comp (χ.comp (QuotientAddGroup.mk' _))
  obtain ⟨e, he⟩ := (Module.Baer.of_divisible QZ).extension_property_addMonoidHom
    (Zs m X).subtype Subtype.val_injective χ'
  have he1 : ∀ (x : (X.grp 0).Carrier) (hx : x ∈ Zs m X),
      e x = (χ (QuotientAddGroup.mk ⟨x, hx⟩)).val := fun x hx =>
    DFunLike.congr_fun he ⟨x, hx⟩
  have hB : ∀ (x : (X.grp 0).Carrier) (hx : x ∈ Bs m X), e x = 0 := by
    intro x hx
    rw [he1 x (Bs_le m X hx)]
    have : (QuotientAddGroup.mk ⟨x, Bs_le m X hx⟩ : Hgrp m X) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]; exact hx
    rw [this, map_zero]; rfl
  have he' : ∀ x, e x ∈ tor m := by
    intro x
    show m • e x = 0
    rw [← map_zsmul]
    apply hB
    exact ⟨0, x, by rw [hom_zero, zero_add]⟩
  let φ : ChainMap X (Rc m) :=
    { fn := fun n => ⟨fun x => mkR m (fun h => ⟨e (castG X.grp h.down x), he' _⟩), fun x y => by
        apply R_ext
        intro h
        show e (castG X.grp h (x + y)) = e (castG X.grp h x) + e (castG X.grp h y)
        rw [castG_add, map_add]⟩
      comm := fun n x => by
        apply R_ext
        intro h
        have hn : n = 1 := by omega
        subst hn
        show (0 : QZ) = e ((d1 X).toFun x)
        rw [hB]
        exact ⟨x, 0, by rw [smul_zero, add_zero]⟩ }
  refine ⟨Quot.mk _ φ, ?_⟩
  apply QuotientAddGroup.addMonoidHom_ext
  ext ⟨x, hx⟩
  show e x = (χ (QuotientAddGroup.mk ⟨x, hx⟩)).val
  exact he1 x hx

end X192M451

namespace X192M451

def mX (m : ℤ) (X : ChainComplex) : AddSubgroup (X.grp (0 - 1)).Carrier :=
  (zsmulAddGroupHom m).range

theorem Phi_inj (m : ℤ) {X : ChainComplex} (ρ : ChainHoHom X (Rc m)) (h : Phi m ρ = 0) :
    ρ = Quot.mk _ (ChainMap.zero X (Rc m)) := by
  induction ρ using Quot.ind with
  | mk φ =>
  apply Quot.sound
  let φ0' : (X.grp 0).Carrier →+ QZ := (tor m).subtype.comp (Psi0 m φ)
  have hφZ : ∀ x, x ∈ Zs m X → φ0' x = 0 := by
    intro x hx
    have := DFunLike.congr_fun h (QuotientAddGroup.mk ⟨x, hx⟩)
    exact congrArg Subtype.val this
  let D : (X.grp 0).Carrier →+ (X.grp (0 - 1)).Carrier ⧸ mX m X :=
    (QuotientAddGroup.mk' (mX m X)).comp (toAM (X.d 0))
  have hle : D.ker ≤ φ0'.ker := by
    intro x hx
    rw [AddMonoidHom.mem_ker] at hx ⊢
    apply hφZ
    simp only [D, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, by rw [← toAM_apply, ← hy]; rfl⟩
  let g : (X.grp 0).Carrier ⧸ D.ker →+ QZ := QuotientAddGroup.lift D.ker φ0' hle
  obtain ⟨hh, hhh⟩ := (Module.Baer.of_divisible QZ).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift D) (QuotientAddGroup.kerLift_injective D) g
  let s' : (X.grp (0 - 1)).Carrier →+ QZ := hh.comp (QuotientAddGroup.mk' (mX m X))
  have hs'd : ∀ x, s' ((X.d 0).toFun x) = φ0' x := by
    intro x
    have := DFunLike.congr_fun hhh (QuotientAddGroup.mk x)
    simp only [AddMonoidHom.comp_apply, QuotientAddGroup.kerLift_mk, g,
      QuotientAddGroup.lift_mk] at this
    exact this
  have hs't : ∀ y, s' y ∈ tor m := by
    intro y
    show m • s' y = 0
    rw [← map_zsmul]
    show hh (QuotientAddGroup.mk (m • y)) = 0
    have h0 : (QuotientAddGroup.mk (m • y) : (X.grp (0 - 1)).Carrier ⧸ mX m X) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)
    rw [h0, map_zero]
  rw [htpy_iff]
  refine ⟨fun n => ⟨fun x => mkR m (fun h => ⟨s' (castG X.grp (by have := h.down; omega) x),
      hs't _⟩), fun x y => by
        apply R_ext
        intro h
        show s' (castG X.grp _ (x + y)) = s' (castG X.grp _ x) + s' (castG X.grp _ y)
        rw [castG_add, map_add]⟩, fun n x => ?_⟩
  have e1 : ((Rc m).d (n + 1)).toFun = fun _ => 0 := rfl
  rw [e1, castG_zero, zero_add, chain_zero_apply, neg_zero, add_zero]
  apply R_ext
  intro hn
  clear e1
  revert x
  subst n
  intro x
  show (Psi0 m φ x).val = s' ((X.d 0).toFun x)
  rw [hs'd]
  rfl

end X192M451

namespace X192M451

theorem coprod_char {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] {N : Type}
    [AddCommGroup N] (inj : ∀ i, M i →+ N)
    (hU : ∀ χ : N →+ QZ, (∀ i, χ.comp (inj i) = 0) → χ = 0)
    (hE : ∀ χs : ∀ i, M i →+ QZ, ∃ χ : N →+ QZ, ∀ i, χ.comp (inj i) = χs i)
    {T : Type} [AddCommGroup T] (u : ∀ i, M i →+ T) :
    ∃ φ : N →+ T, (∀ i, φ.comp (inj i) = u i) ∧
      ∀ φ' : N →+ T, (∀ i, φ'.comp (inj i) = u i) → φ' = φ := by
  have uniq : ∀ φ1 φ2 : N →+ T, (∀ i, φ1.comp (inj i) = φ2.comp (inj i)) → φ1 = φ2 := by
    intro φ1 φ2 h
    ext y
    rw [← sub_eq_zero]
    apply CharacterModule.eq_zero_of_character_apply
    intro c
    let c' : T →+ QZ := c
    have := hU (c'.comp (φ1 - φ2)) (fun i => by
      ext x
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.zero_apply]
      rw [← AddMonoidHom.comp_apply φ1, ← AddMonoidHom.comp_apply φ2, h i, sub_self, map_zero])
    have h2 := DFunLike.congr_fun this y
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.zero_apply] at h2
    exact h2
  let cc : CharacterModule T → (T →+ QZ) := fun c => c
  let ψ : CharacterModule T → (N →+ QZ) := fun c =>
    Classical.choose (hE (fun i => (cc c).comp (u i)))
  have hψ : ∀ c i, (ψ c).comp (inj i) = (cc c).comp (u i) := fun c =>
    Classical.choose_spec (hE (fun i => (cc c).comp (u i)))
  let Ψ : N →+ (CharacterModule T → QZ) := AddMonoidHom.pi ψ
  let ev : T →+ (CharacterModule T → QZ) := AddMonoidHom.pi cc
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    apply CharacterModule.eq_zero_of_character_apply
    intro c
    exact congrFun ht c
  have hΨ : ∀ i x, Ψ (inj i x) = ev (u i x) := by
    intro i x
    funext c
    exact DFunLike.congr_fun (hψ c i) x
  have hrange : ∀ y, Ψ y ∈ ev.range := by
    intro y
    by_contra hy
    have hne : (QuotientAddGroup.mk (Ψ y) : (CharacterModule T → QZ) ⧸ ev.range) ≠ 0 := by
      rwa [Ne, QuotientAddGroup.eq_zero_iff]
    obtain ⟨d, hd⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
    let d' : (CharacterModule T → QZ) ⧸ ev.range →+ QZ := d
    have hz := hU (d'.comp ((QuotientAddGroup.mk' ev.range).comp Ψ)) (fun i => by
      ext x
      simp only [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, AddMonoidHom.zero_apply]
      rw [hΨ]
      have : (QuotientAddGroup.mk (ev (u i x)) : (CharacterModule T → QZ) ⧸ ev.range) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨u i x, rfl⟩
      rw [this, map_zero])
    exact hd (DFunLike.congr_fun hz y)
  let φ : N →+ T := (AddMonoidHom.ofInjective hinj).symm.toAddMonoidHom.comp
    (Ψ.codRestrict ev.range hrange)
  have hφ : ∀ y, ev (φ y) = Ψ y := by
    intro y
    have := congrArg Subtype.val
      ((AddMonoidHom.ofInjective hinj).apply_symm_apply (Ψ.codRestrict ev.range hrange y))
    rw [AddMonoidHom.ofInjective_apply] at this
    exact this
  have hφu : ∀ i, φ.comp (inj i) = u i := by
    intro i
    ext x
    apply hinj
    rw [AddMonoidHom.comp_apply, hφ, hΨ]
  exact ⟨φ, hφu, fun φ' h' => uniq φ' φ (fun i => by rw [h', hφu])⟩

def injM (m : ℤ) {X Y : ChainComplex} (q : ChainHoHom X Y) : Hgrp m X →+ Hgrp m Y :=
  AddMonoidHom.mk' (hmap m q).toFun (hmap m q).map_add

def corestr (m : ℤ) {X : ChainComplex} (χ : Hgrp m X →+ QZ) : Hgrp m X →+ Rm m :=
  χ.codRestrict (tor m) (fun h => by
    show m • χ h = 0
    rw [← map_zsmul, H_tors, map_zero])

theorem h_coprod (m : ℤ) {ι : Type} {F : ι → ChainComplex} {S : ChainComplex}
    {inj : ∀ i, ChainHoHom (F i) S} (hc : KC.HasCoprod ι F S inj) :
    IsAbCoproduct ι (fun i => hobj m (F i)) (hobj m S) (fun i => hmap m (inj i)) := by
  have hc' : ∀ (T : ChainComplex) (u : ∀ i, ChainHoHom (F i) T),
      ∃ h : ChainHoHom S T, (∀ i, Kcomp h (inj i) = u i) ∧
        (∀ h' : ChainHoHom S T, (∀ i, Kcomp h' (inj i) = u i) → h' = h) := hc
  have hU : ∀ χ : Hgrp m S →+ QZ, (∀ i, χ.comp (injM m (inj i)) = 0) → χ = 0 := by
    intro χ hχ
    obtain ⟨ρ, hρ⟩ := Phi_surj m (corestr m χ)
    have hz : ∀ i, Kcomp ρ (inj i) = Quot.mk _ (ChainMap.zero (F i) (Rc m)) := by
      intro i
      apply Phi_inj
      refine AddMonoidHom.ext fun x => ?_
      rw [Phi_nat, hρ]
      exact Subtype.ext (DFunLike.congr_fun (hχ i) x)
    obtain ⟨h0, _, h0u⟩ := hc' (Rc m) (fun i => Quot.mk _ (ChainMap.zero (F i) (Rc m)))
    have e1 := h0u ρ hz
    have e2 := h0u (Quot.mk _ (ChainMap.zero S (Rc m))) (fun i => by
      induction (inj i) using Quot.ind
      rfl)
    refine AddMonoidHom.ext fun x => ?_
    have := DFunLike.congr_fun hρ x
    rw [e1, ← e2, Phi_zero] at this
    exact (congrArg Subtype.val this).symm
  have hE : ∀ χs : ∀ i, Hgrp m (F i) →+ QZ, ∃ χ : Hgrp m S →+ QZ,
      ∀ i, χ.comp (injM m (inj i)) = χs i := by
    intro χs
    have := fun i => Phi_surj m (corestr m (χs i))
    choose ρ hρ using this
    obtain ⟨h0, h0s, _⟩ := hc' (Rc m) ρ
    refine ⟨(tor m).subtype.comp (Phi m h0), fun i => ?_⟩
    refine AddMonoidHom.ext fun x => ?_
    show (Phi m h0 ((hmap m (inj i)).toFun x)).val = χs i x
    rw [← Phi_nat, h0s i, hρ i]
    rfl
  intro T u
  let u' : ∀ i, Hgrp m (F i) →+ T.Carrier := fun i => AddMonoidHom.mk' (u i).toFun (u i).map_add
  obtain ⟨φ, hφ1, hφ2⟩ := coprod_char (injM m <| inj ·) hU hE u'
  refine ⟨⟨φ, φ.map_add⟩, fun i => hom_ext' fun x => DFunLike.congr_fun (hφ1 i) x,
    fun h' hh' => ?_⟩
  have := hφ2 (AddMonoidHom.mk' h'.toFun h'.map_add) (fun i => by
    refine AddMonoidHom.ext fun x => ?_
    exact congrArg (fun w => w.toFun x) (hh' i))
  exact hom_ext' fun x => DFunLike.congr_fun this x

def Hfun (m : ℤ) : KainenHomologyFunctor KC where
  obj := hobj m
  map := hmap m
  map_id := hmap_id m
  map_comp := hmap_comp m
  map_zero := hmap_zero m
  exact_on_cofiber := fun hc => h_exact m _ _ hc
  preserves_coprod := fun hc => h_coprod m hc

end X192M451

namespace X192M451

def toZ (x : (ofACG ℤ).Carrier) : ℤ := x

def zc (dd : ℤ → ℤ) (hdd : ∀ n, dd (n - 1) * dd n = 0) : ChainComplex where
  grp := fun _ => ofACG ℤ
  d := fun n => ⟨fun x => dd n * toZ x, fun x y => mul_add (dd n) (toZ x) (toZ y)⟩
  d_sq := fun n x => by
    show dd (n - 1) * (dd n * toZ x) = 0
    rw [← mul_assoc, hdd, zero_mul]


def asH (m : ℤ) (X : ChainComplex) (x : (hobj m X).Carrier) : Hgrp m X := x

/-! nontrivial example -/
def X0 : ChainComplex := zc (fun _ => 0) (fun _ => by simp)

theorem X0_nontriv : ∃ X : ChainComplex, ∃ x : (hobj 2 X).Carrier, x ≠ (hobj 2 X).zero := by
  have hmem : (1 : ℤ) ∈ Zs 2 X0 := ⟨0, by rw [smul_zero]; show (0 : ℤ) * _ = 0; simp⟩
  refine ⟨X0, (QuotientAddGroup.mk ⟨(1 : ℤ), hmem⟩ : Hgrp 2 X0), ?_⟩
  intro h
  change (QuotientAddGroup.mk ⟨(1 : ℤ), hmem⟩ : Hgrp 2 X0) = 0 at h
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
  obtain ⟨y, z, hyz⟩ := h
  change (1 : ℤ) = 0 * toZ y + ((0 + toZ z) + toZ z) at hyz
  omega

/-! non-split example -/
def ddA (n : ℤ) : ℤ := if n = 0 then 2 else 0
def ddX (n : ℤ) : ℤ := if n = 1 then 2 else 0
def cf (n : ℤ) : ℤ := if n = 0 then 1 else 0

def EA : ChainComplex := zc ddA (fun n => by unfold ddA; split_ifs <;> omega)
def EX : ChainComplex := zc ddX (fun n => by unfold ddX; split_ifs <;> omega)

def Ef : ChainMap EA EX where
  fn := fun n => ⟨fun x => cf n * toZ x, fun x y => mul_add (cf n) (toZ x) (toZ y)⟩
  comm := fun n x => by
    show ddX n * (cf n * toZ x) = cf (n - 1) * (ddA n * toZ x)
    unfold ddX cf ddA
    split_ifs <;> omega

theorem Ef_cofib : KC.CofiberSeq (Quot.mk _ Ef : ChainHoHom EA EX)
    (Quot.mk _ (mappingConeIncl Ef) : ChainHoHom EX (mappingCone Ef)) :=
  ⟨Ef, rfl, rfl, rfl⟩

abbrev EB : ChainComplex := mappingCone Ef

def cz (a b : ℤ) : (EB.grp 0).Carrier := (a, b)
def cz1 (a b : ℤ) : (EB.grp 1).Carrier := (a, b)

theorem EB_d1 (a b : ℤ) : (d1 EB).toFun (cz1 a b) = cz (2 * a + b) (-(2 * b)) := by
  show ((if (1 : ℤ) = 1 then (2 : ℤ) else 0) * toZ a + (if (1 : ℤ) - 1 = 0 then (1 : ℤ) else 0) * toZ b,
    -((if (1 : ℤ) - 1 = 0 then (2 : ℤ) else 0) * toZ b)) = (2 * a + b, -(2 * b))
  simp [toZ]

theorem EB_d0 (a b : ℤ) : (EB.d 0).toFun (cz a b) = 0 := by
  show ((if (0 : ℤ) = 1 then (2 : ℤ) else 0) * toZ a + (if (0 : ℤ) - 1 = 0 then (1 : ℤ) else 0) * toZ b,
    -((if (0 : ℤ) - 1 = 0 then (2 : ℤ) else 0) * toZ b)) = ((0 : ℤ), (0 : ℤ))
  simp

theorem EB_Zs (a b : ℤ) : cz a b ∈ Zs 0 EB := ⟨0, by rw [EB_d0, zero_smul]⟩

theorem EX_Zs (a : ℤ) : (a : (EX.grp 0).Carrier) ∈ Zs 0 EX :=
  ⟨0, by rw [zero_smul]; show (if (0 : ℤ) = 1 then (2 : ℤ) else 0) * toZ a = 0; simp⟩

theorem EB_cz_add (a b c d : ℤ) : cz a b + cz c d = cz (a + c) (b + d) := rfl
theorem EB_cz_neg (a b : ℤ) : -cz a b = cz (-a) (-b) := rfl

theorem EB_Bs_iff (a b : ℤ) : cz a b ∈ Bs 0 EB → ∃ y1 y2 : ℤ, a = 2 * y1 + y2 ∧ b = -(2 * y2) := by
  rintro ⟨y, z, hyz⟩
  rw [zero_smul, add_zero] at hyz
  obtain ⟨y1, y2⟩ := y
  have := hyz.trans (EB_d1 y1 y2)
  refine ⟨y1, y2, ?_, ?_⟩
  · exact congrArg Prod.fst this
  · exact congrArg Prod.snd this

theorem EB_Bs_of (a b y1 y2 : ℤ) (h1 : a = 2 * y1 + y2) (h2 : b = -(2 * y2)) :
    cz a b ∈ Bs 0 EB :=
  ⟨cz1 y1 y2, 0, by rw [zero_smul, add_zero, EB_d1, h1, h2]⟩

theorem EX_tors (w : Hgrp 0 EX) : w + w = 0 := by
  induction w using QuotientAddGroup.induction_on with
  | H z =>
  rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  refine ⟨z.1, 0, ?_⟩
  rw [zero_smul, add_zero]
  show toZ z.1 + toZ z.1 = (if (1 : ℤ) = 1 then (2 : ℤ) else 0) * toZ z.1
  simp only [if_true]
  ring

theorem Ef_nosplit :
    ¬ ImageSplits (hmap 0 (Quot.mk _ (mappingConeIncl Ef) : ChainHoHom EX EB)) := by
  rintro ⟨r, hr⟩
  let G := hmap 0 (Quot.mk _ (mappingConeIncl Ef) : ChainHoHom EX EB)
  have key : ∀ t : (imageSubgroup G).Carrier, t + t = 0 := by
    rintro ⟨b, w, rfl⟩
    apply Subtype.ext
    show G.toFun w + G.toFun w = (0 : Hgrp 0 EB)
    rw [← hom_add']
    have := EX_tors w
    change w + w = (0 : (hobj 0 EX).Carrier) at this
    rw [this, hom_zero]
    rfl
  let w1 : (hobj 0 EX).Carrier := (QuotientAddGroup.mk ⟨(1 : ℤ), EX_Zs 1⟩ : Hgrp 0 EX)
  let e : (hobj 0 EB).Carrier := (QuotientAddGroup.mk ⟨cz 0 1, EB_Zs 0 1⟩ : Hgrp 0 EB)
  have hGw : G.toFun w1 = e + e := by
    show (QuotientAddGroup.mk ⟨cz 1 0, EB_Zs 1 0⟩ : Hgrp 0 EB) =
      QuotientAddGroup.mk ⟨cz 0 1, EB_Zs 0 1⟩ + QuotientAddGroup.mk ⟨cz 0 1, EB_Zs 0 1⟩
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    show -cz 1 0 + (cz 0 1 + cz 0 1) ∈ Bs 0 EB
    rw [EB_cz_neg, EB_cz_add, EB_cz_add]
    exact EB_Bs_of _ _ 0 (-1) (by norm_num) (by norm_num)
  let y0 : (imageSubgroup G).Carrier := ⟨G.toFun w1, w1, rfl⟩
  have h1 : r.toFun (G.toFun w1) = y0 := congrArg (fun φ => φ.toFun y0) hr
  rw [hGw, hom_add', key] at h1
  have h2 := congrArg Subtype.val h1
  change (0 : Hgrp 0 EB) = QuotientAddGroup.mk ⟨cz 1 0, EB_Zs 1 0⟩ at h2
  rw [eq_comm, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h2
  obtain ⟨y1, y2, h3, h4⟩ := EB_Bs_iff 1 0 h2
  omega

end X192M451

open X192M451 in
theorem OMA.solution : type_of% @OMA.S_mo_451766.main := by
  have part1 : ∀ {Obj : Type 1} {Hom : Obj → Obj → Type}
      (C : CofiberCategory Obj Hom) (h : KainenHomologyFunctor C)
      {A X B : Obj} (f : Hom A X) (g : Hom X B),
      C.CofiberSeq f g →
      (IsWeakCokernel (h.map f) (h.map g) ↔ ImageSplits (h.map g)) :=
    by
      intro Obj Hom C h A X B f g hc
      exact exact_wc_iff _ _ (h.exact_on_cofiber hc)
  have part2 : ∀ {Obj : Type 1} {Hom : Obj → Obj → Type}
      (C : CofiberCategory Obj Hom) (h : KainenHomologyFunctor C),
      IsF2Valued h →
      ∀ {A X B : Obj} (f : Hom A X) (g : Hom X B),
        C.CofiberSeq f g →
        ImageSplits (h.map g) ∧ IsWeakCokernel (h.map f) (h.map g) := by
    intro Obj Hom C h hF A X B f g hc
    have hs := split_of_two (h.map g) (fun x => hF B x)
    exact ⟨hs, (part1 C h f g hc).2 hs⟩
  refine ⟨part1, part2, KC, KC_std, ⟨Hfun 2, X0_nontriv, fun f g hc => ?_⟩, ?_⟩
  · refine part2 KC (Hfun 2) ?_ f g hc
    intro X x
    show x + x = 0
    have := H_tors 2 X (asH 2 X x)
    rw [two_zsmul] at this
    exact this
  · refine ⟨Hfun 0, EA, EX, EB, Quot.mk _ Ef, Quot.mk _ (mappingConeIncl Ef), Ef_cofib,
      Ef_nosplit, fun hw => Ef_nosplit ((part1 KC (Hfun 0) _ _ Ef_cofib).1 hw)⟩
