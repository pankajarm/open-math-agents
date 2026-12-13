import OMAStatements.S_mo_310736
import Mathlib
-- Credit: @pankajarm

namespace X310736
open OMA.S_mo_310736

instance gacg {G : Type} [Group G] (M : GMod G) : AddCommGroup M.carrier :=
  letI : Add M.carrier := ⟨M.add⟩
  letI : Zero M.carrier := ⟨M.zero⟩
  letI : Neg M.carrier := ⟨M.neg⟩
  { AddGroup.ofLeftAxioms M.add_assoc M.zero_add M.neg_add_cancel with add_comm := M.add_comm }

section
variable {G : Type} [Group G]

theorem hadd {M N : GMod G} (f : GModHom M N) (x y : M.carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y

theorem hzero {M N : GMod G} (f : GModHom M N) : f.toFun 0 = 0 := f.map_zero

theorem hneg {M N : GMod G} (f : GModHom M N) (x : M.carrier) : f.toFun (-x) = -f.toFun x :=
  f.map_neg x

theorem hsub {M N : GMod G} (f : GModHom M N) (x y : M.carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := by
  rw [sub_eq_add_neg, hadd, hneg, ← sub_eq_add_neg]

def toAH (M : GMod G) (g : G) : M.carrier →+ M.carrier :=
  AddMonoidHom.mk' (M.act g) (M.act_add g)

theorem act_sub' (M : GMod G) (g : G) (x y : M.carrier) :
    M.act g (x - y) = M.act g x - M.act g y := (toAH M g).map_sub x y

theorem act_neg' (M : GMod G) (g : G) (x : M.carrier) :
    M.act g (-x) = -M.act g x := (toAH M g).map_neg x

theorem act_zero' (M : GMod G) (g : G) : M.act g 0 = 0 := (toAH M g).map_zero

def mkHom {M N : GMod G} (f : M.carrier → N.carrier) (ha : ∀ x y, f (x + y) = f x + f y)
    (hg : ∀ g x, f (M.act g x) = N.act g (f x)) : GModHom M N where
  toFun := f
  map_zero := (AddMonoidHom.mk' f ha).map_zero
  map_add := ha
  map_neg := (AddMonoidHom.mk' f ha).map_neg
  map_act := hg

def compH {A B C : GMod G} (f : GModHom A B) (g : GModHom B C) : GModHom A C :=
  mkHom (fun x => g.toFun (f.toFun x)) (fun x y => by rw [hadd, hadd])
    (fun g' x => by rw [f.map_act, g.map_act])

def subH {A B : GMod G} (f g : GModHom A B) : GModHom A B :=
  mkHom (fun x => f.toFun x - g.toFun x) (fun x y => by rw [hadd, hadd]; abel)
    (fun g' x => by rw [f.map_act, g.map_act, act_sub'])

def addH {A B : GMod G} (f g : GModHom A B) : GModHom A B :=
  mkHom (fun x => f.toFun x + g.toFun x) (fun x y => by rw [hadd, hadd]; abel)
    (fun g' x => by rw [f.map_act, g.map_act]; exact (B.act_add g' _ _).symm)

def negH {A B : GMod G} (f : GModHom A B) : GModHom A B :=
  mkHom (fun x => -f.toFun x) (fun x y => by rw [hadd]; abel)
    (fun g' x => by rw [f.map_act, act_neg'])

def zeroH {A B : GMod G} : GModHom A B :=
  mkHom (fun _ => 0) (fun _ _ => (add_zero 0).symm) (fun g _ => (act_zero' B g).symm)

theorem proj_lift {P A B : GMod G} (hP : IsProjective P) (a : GModHom A B) (u : GModHom P B)
    (hu : ∀ x, ∃ z, a.toFun z = u.toFun x) :
    ∃ h : GModHom P A, ∀ x, a.toFun (h.toFun x) = u.toFun x := by
  let a' : GModHom A a.im.toGMod :=
    mkHom (fun z => ⟨a.toFun z, z, rfl⟩) (fun x y => Subtype.ext (hadd a x y))
      (fun g x => Subtype.ext (a.map_act g x))
  let u' : GModHom P a.im.toGMod :=
    mkHom (fun x => ⟨u.toFun x, hu x⟩) (fun x y => Subtype.ext (hadd u x y))
      (fun g x => Subtype.ext (u.map_act g x))
  obtain ⟨h, hh⟩ := hP A _ a' (fun b => ⟨b.2.choose, Subtype.ext b.2.choose_spec⟩) u'
  exact ⟨h, fun x => congrArg Subtype.val (hh x)⟩

theorem quot_mem {M : GMod G} (S : GModSub M) {a b : M.carrier}
    (h : Quot.mk (GModQuotRel M S) a = Quot.mk (GModQuotRel M S) b) : S.mem (a - b) := by
  have hh := Quot.eqvGen_exact h
  clear h
  induction hh with
  | rel x y hxy => exact hxy
  | refl x => rw [sub_self]; exact S.zero_mem
  | symm x y _ ih =>
    have := S.neg_mem ih
    rwa [show M.neg (x - y) = y - x from neg_sub x y] at this
  | trans x y z _ _ ih1 ih2 =>
    have := S.add_mem ih1 ih2
    rwa [show M.add (x - y) (y - z) = x - z from sub_add_sub_cancel x y z] at this

theorem cohom_of_eq {P : AugChainComplex G} {M : GMod G} {k : Nat}
    {θ₁ θ₂ : Cocycle P M (k + 1)} (h : cohomClass θ₁ = cohomClass θ₂) :
    Cohomologous P M k θ₁ θ₂ := by
  have hh := Quot.eqvGen_exact h
  clear h
  induction hh with
  | rel x y hxy => exact hxy
  | refl x =>
    refine ⟨zeroH, fun y => ?_⟩
    show x.toHom.toFun y + -x.toHom.toFun y = 0
    exact add_neg_cancel _
  | symm x y _ ih =>
    obtain ⟨α, hα⟩ := ih
    refine ⟨negH α, fun z => ?_⟩
    have e : x.toHom.toFun z + -y.toHom.toFun z = α.toFun ((P.d k).toFun z) := hα z
    show y.toHom.toFun z + -x.toHom.toFun z = -α.toFun ((P.d k).toFun z)
    rw [← e]; abel
  | trans x y w _ _ ih1 ih2 =>
    obtain ⟨α, hα⟩ := ih1
    obtain ⟨β, hβ⟩ := ih2
    refine ⟨addH α β, fun z => ?_⟩
    have e1 : x.toHom.toFun z + -y.toHom.toFun z = α.toFun ((P.d k).toFun z) := hα z
    have e2 : y.toHom.toFun z + -w.toHom.toFun z = β.toFun ((P.d k).toFun z) := hβ z
    show x.toHom.toFun z + -w.toHom.toFun z =
      α.toFun ((P.d k).toFun z) + β.toFun ((P.d k).toFun z)
    rw [← e1, ← e2]; abel


def Ker {M : GMod G} {m : Nat} (E : YonedaExt G M m) :
    (k : Nat) → (hk : k ≤ m) → (E.low ⟨k, Nat.lt_succ_of_le hk⟩).carrier → Prop
  | 0, _, y => E.aug.toFun y = 0
  | k + 1, hk, y => (E.dLow ⟨k, hk⟩).toFun y = 0

theorem exactLow {M : GMod G} {m : Nat} (E : YonedaExt G M m) (k : Nat) (hk : k + 1 ≤ m)
    (y : (E.low ⟨k, by omega⟩).carrier) (hy : Ker E k (by omega) y) :
    ∃ z : (E.low ⟨k + 1, by omega⟩).carrier, (E.dLow ⟨k, hk⟩).toFun z = y := by
  cases k with
  | zero => exact (E.exact_zero_succ hk y).mp hy
  | succ j => exact (E.exact_low j hk y).mp hy

theorem exactTop {M : GMod G} {m : Nat} (E : YonedaExt G M m)
    (y : (E.low (Fin.last m)).carrier) (hy : Ker E m le_rfl y) :
    ∃ z, E.dTop.toFun z = y := by
  cases m with
  | zero => exact (E.exact_zero_base rfl y).mp hy
  | succ k => exact (E.exact_mid_top (Nat.succ_pos k) y).mp hy

noncomputable def liftLow (P : AugChainComplex G) (hP : ∀ q, IsProjective (P.obj q))
    {M : GMod G} {m : Nat} (E : YonedaExt G M m) :
    (k : Nat) → (hk : k ≤ m) → {f : GModHom (P.obj k) (E.low ⟨k, Nat.lt_succ_of_le hk⟩) //
      ∀ x, Ker E k hk (f.toFun ((P.d k).toFun x))}
  | 0, _ => ⟨Classical.choose (proj_lift (hP 0) E.aug P.aug (fun _ => E.aug_surj _)), fun x => by
      have h := Classical.choose_spec (proj_lift (hP 0) E.aug P.aug (fun _ => E.aug_surj _))
        ((P.d 0).toFun x)
      show E.aug.toFun _ = 0
      rw [h]; exact P.aug_comp_d x⟩
  | k + 1, hk =>
    ⟨Classical.choose (proj_lift (hP (k + 1)) (E.dLow ⟨k, hk⟩)
        (compH (P.d k) (liftLow P hP E k (by omega)).1)
        (fun x => exactLow E k hk _ ((liftLow P hP E k (by omega)).2 x))), fun x => by
      have h := Classical.choose_spec (proj_lift (hP (k + 1)) (E.dLow ⟨k, hk⟩)
        (compH (P.d k) (liftLow P hP E k (by omega)).1)
        (fun x => exactLow E k hk _ ((liftLow P hP E k (by omega)).2 x))) ((P.d (k + 1)).toFun x)
      show (E.dLow ⟨k, hk⟩).toFun _ = 0
      rw [h]
      show (liftLow P hP E k (by omega)).1.toFun ((P.d k).toFun ((P.d (k + 1)).toFun x)) = 0
      rw [P.d_comp_d]; exact hzero _⟩

theorem liftLow_aug (P : AugChainComplex G) (hP : ∀ q, IsProjective (P.obj q))
    {M : GMod G} {m : Nat} (E : YonedaExt G M m) (x : (P.obj 0).carrier) :
    E.aug.toFun ((liftLow P hP E 0 (Nat.zero_le m)).1.toFun x) = P.aug.toFun x :=
  Classical.choose_spec (proj_lift (hP 0) E.aug P.aug (fun _ => E.aug_surj _)) x

theorem liftLow_comm (P : AugChainComplex G) (hP : ∀ q, IsProjective (P.obj q))
    {M : GMod G} {m : Nat} (E : YonedaExt G M m) (k : Nat) (hk : k + 1 ≤ m)
    (x : (P.obj (k + 1)).carrier) :
    (E.dLow ⟨k, hk⟩).toFun ((liftLow P hP E (k + 1) hk).1.toFun x) =
      (liftLow P hP E k (by omega)).1.toFun ((P.d k).toFun x) :=
  Classical.choose_spec (proj_lift (hP (k + 1)) (E.dLow ⟨k, hk⟩)
        (compH (P.d k) (liftLow P hP E k (by omega)).1)
        (fun x => exactLow E k hk _ ((liftLow P hP E k (by omega)).2 x))) x

theorem lift_exists (P : AugChainComplex G) (hP : ∀ q, IsProjective (P.obj q))
    {M : GMod G} {m : Nat} (E : YonedaExt G M m) : Nonempty (ExtLift P E) := by
  obtain ⟨T, hT⟩ := proj_lift (hP (m + 1)) E.dTop (compH (P.d m) (liftLow P hP E m le_rfl).1)
    (fun x => exactTop E _ ((liftLow P hP E m le_rfl).2 x))
  obtain ⟨c, hc⟩ := proj_lift (hP (m + 2)) E.incl (compH (P.d (m + 1)) T)
    (fun x => (E.exact_top _).mp (by
      show E.dTop.toFun (T.toFun ((P.d (m + 1)).toFun x)) = _
      rw [hT]
      show (liftLow P hP E m le_rfl).1.toFun ((P.d m).toFun ((P.d (m + 1)).toFun x)) = _
      rw [P.d_comp_d]; exact hzero _))
  refine ⟨{ mapLow := fun q => (liftLow P hP E q.val (Nat.le_of_lt_succ q.isLt)).1
            mapTop := T
            aug_comm := fun x => liftLow_aug P hP E x
            low_comm := fun q x => liftLow_comm P hP E q.val q.isLt x
            top_comm := fun x => hT x
            cocycle := ⟨c, fun x => ?_⟩
            incl_cocycle := fun x => hc x }⟩
  apply E.incl_inj
  rw [hc]
  show T.toFun ((P.d (m + 1)).toFun ((P.d (m + 2)).toFun x)) = _
  rw [P.d_comp_d, T.map_zero, E.incl.map_zero]

theorem lift_unique (P : AugChainComplex G) (hP : ∀ q, IsProjective (P.obj q))
    {M : GMod G} {m : Nat} (E : YonedaExt G M m) (L1 L2 : ExtLift P E) :
    cohomClass L1.cocycle = cohomClass L2.cocycle := by
  have claim : ∀ k (hk : k ≤ m), ∃ v : GModHom (P.obj k) (E.low ⟨k, Nat.lt_succ_of_le hk⟩),
      (∀ x, Ker E k hk (v.toFun x)) ∧ ∀ y, v.toFun ((P.d k).toFun y) =
        (L1.mapLow ⟨k, Nat.lt_succ_of_le hk⟩).toFun ((P.d k).toFun y) -
          (L2.mapLow ⟨k, Nat.lt_succ_of_le hk⟩).toFun ((P.d k).toFun y) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨subH (L1.mapLow ⟨0, _⟩) (L2.mapLow ⟨0, _⟩), fun x => ?_, fun y => rfl⟩
      show E.aug.toFun ((L1.mapLow _).toFun x - (L2.mapLow _).toFun x) = 0
      rw [hsub, L1.aug_comm, L2.aug_comm, sub_self]
    | succ k ih =>
      intro hk
      obtain ⟨v, hv1, hv2⟩ := ih (by omega)
      obtain ⟨h, hh⟩ : ∃ h : GModHom (P.obj k) (E.low ⟨k + 1, Nat.lt_succ_of_le hk⟩),
          ∀ x, (E.dLow ⟨k, hk⟩).toFun (h.toFun x) = v.toFun x :=
        proj_lift (hP k) (E.dLow ⟨k, hk⟩) v (fun x => exactLow E k hk _ (hv1 x))
      refine ⟨subH (subH (L1.mapLow ⟨k + 1, _⟩) (L2.mapLow ⟨k + 1, _⟩)) (compH (P.d k) h),
        fun x => ?_, fun y => ?_⟩
      · show (E.dLow ⟨k, hk⟩).toFun ((L1.mapLow ⟨k + 1, _⟩).toFun x -
          (L2.mapLow ⟨k + 1, _⟩).toFun x - h.toFun ((P.d k).toFun x)) = 0
        rw [hsub, hsub, hh]
        have e1 : (E.dLow ⟨k, hk⟩).toFun ((L1.mapLow ⟨k + 1, Nat.lt_succ_of_le hk⟩).toFun x) =
            (L1.mapLow ⟨k, by omega⟩).toFun ((P.d k).toFun x) := L1.low_comm ⟨k, hk⟩ x
        have e2 : (E.dLow ⟨k, hk⟩).toFun ((L2.mapLow ⟨k + 1, Nat.lt_succ_of_le hk⟩).toFun x) =
            (L2.mapLow ⟨k, by omega⟩).toFun ((P.d k).toFun x) := L2.low_comm ⟨k, hk⟩ x
        rw [e1, e2, hv2]
        exact sub_self _
      · show (L1.mapLow ⟨k + 1, _⟩).toFun ((P.d (k + 1)).toFun y) -
          (L2.mapLow ⟨k + 1, _⟩).toFun ((P.d (k + 1)).toFun y) -
          h.toFun ((P.d k).toFun ((P.d (k + 1)).toFun y)) = _
        rw [P.d_comp_d, h.map_zero]
        exact sub_zero _
  obtain ⟨v, hv1, hv2⟩ := claim m le_rfl
  obtain ⟨h, hh⟩ := proj_lift (hP m) E.dTop v (fun x => exactTop E _ (hv1 x))
  obtain ⟨α, hα⟩ := proj_lift (hP (m + 1)) E.incl
    (subH (subH L1.mapTop L2.mapTop) (compH (P.d m) h)) (fun x => (E.exact_top _).mp (by
      show E.dTop.toFun (L1.mapTop.toFun x - L2.mapTop.toFun x - h.toFun ((P.d m).toFun x)) = _
      rw [hsub, hsub, hh, L1.top_comm, L2.top_comm, hv2]
      exact sub_self _))
  apply Quot.sound
  refine ⟨α, fun x => ?_⟩
  apply E.incl_inj
  show E.incl.toFun (L1.cocycle.toHom.toFun x - L2.cocycle.toHom.toFun x) =
    E.incl.toFun (α.toFun ((P.d (m + 1)).toFun x))
  rw [hsub, L1.incl_cocycle, L2.incl_cocycle, hα]
  show _ = L1.mapTop.toFun _ - L2.mapTop.toFun _ - h.toFun ((P.d m).toFun ((P.d (m + 1)).toFun x))
  rw [P.d_comp_d, h.map_zero]
  exact (sub_zero _).symm


def EC (C : AugChainComplex G) (m : Nat) (hC : IsNMinusOneConnected C m) :
    YonedaExt G (homologyAt C m) m where
  low := fun q => C.obj q.val
  top := coimAt C m
  incl := homologyIncl C m
  dTop := coimDiff C m
  dLow := fun q => C.d q.val
  aug := C.aug
  incl_inj := fun x y h => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    have h' : Quot.mk (GModQuotRel (C.obj (m + 1)) (C.d (m + 1)).im) a.1 =
      Quot.mk (GModQuotRel (C.obj (m + 1)) (C.d (m + 1)).im) b.1 := h
    exact Quot.sound (quot_mem (C.d (m + 1)).im h')
  exact_top := fun x => by
    induction x using Quot.ind with | _ y =>
    constructor
    · intro h
      exact ⟨Quot.mk _ ⟨y, h⟩, rfl⟩
    · rintro ⟨a, ha⟩
      rw [← ha]
      induction a using Quot.ind with | _ z =>
      exact z.2
  exact_mid_top := fun hm x => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    show (C.d k).toFun x = (C.obj k).zero ↔ ∃ y, (coimDiff C (k + 1)).toFun y = x
    constructor
    · intro h
      obtain ⟨y, hy⟩ := hC.2.2 k (by omega) x h
      exact ⟨Quot.mk _ y, hy⟩
    · rintro ⟨y, rfl⟩
      induction y using Quot.ind with | _ w =>
      exact C.d_comp_d k w
  exact_low := fun q hq x => by
    constructor
    · intro h
      exact hC.2.2 q (by omega) x h
    · rintro ⟨y, rfl⟩
      exact C.d_comp_d q y
  exact_zero_succ := fun hm x => by
    constructor
    · intro h
      exact hC.2.1 x h
    · rintro ⟨y, rfl⟩
      exact C.aug_comp_d y
  exact_zero_base := fun hm x => by
    subst hm
    show C.aug.toFun x = _ ↔ ∃ y, (coimDiff C 0).toFun y = x
    constructor
    · intro h
      obtain ⟨y, hy⟩ := hC.2.1 x h
      exact ⟨Quot.mk _ y, hy⟩
    · rintro ⟨y, rfl⟩
      induction y using Quot.ind with | _ w =>
      exact C.aug_comp_d w
  aug_surj := hC.1

theorem inv_comm {C P : AugChainComplex G} {m : Nat} (adj : CellAdjunction C P m) (q : Nat)
    (hq : q + 1 ≤ m + 1) (x : (P.obj (q + 1)).carrier) :
    (C.d q).toFun ((adj.inv (q + 1) hq).toFun x) = (adj.inv q (by omega)).toFun ((P.d q).toFun x) := by
  have h1 := adj.inc_comm q ((adj.inv (q + 1) hq).toFun x)
  rw [adj.inc_inv] at h1
  have h2 := congrArg (adj.inv q (by omega)).toFun h1
  rw [adj.inv_inc] at h2
  exact h2.symm

theorem inv_aug {C P : AugChainComplex G} {m : Nat} (adj : CellAdjunction C P m)
    (x : (P.obj 0).carrier) : C.aug.toFun ((adj.inv 0 (Nat.zero_le _)).toFun x) = P.aug.toFun x := by
  rw [← adj.inc_aug, adj.inc_inv]

def adjLift (C P : AugChainComplex G) (m : Nat) (hC : IsNMinusOneConnected C m)
    (adj : CellAdjunction C P m) : ExtLift P (EC C m hC) where
  mapLow := fun q => adj.inv q.val (Nat.le_succ_of_le (Nat.le_of_lt_succ q.isLt))
  mapTop := compH (adj.inv (m + 1) le_rfl) (GModQuot.mk (C.obj (m + 1)) (C.d (m + 1)).im)
  aug_comm := fun x => inv_aug adj x
  low_comm := fun q x => inv_comm adj q.val (by omega) x
  top_comm := fun x => inv_comm adj m le_rfl x
  cocycle := kInvariantCocycle C P m adj
  incl_cocycle := fun _ => rfl

theorem coimDiff_incl (C : AugChainComplex G) (m : Nat) (a : (homologyAt C m).carrier) :
    (coimDiff C m).toFun ((homologyIncl C m).toFun a) = 0 := by
  induction a using Quot.ind with | _ z =>
  exact z.2

theorem sol (G : Type) [Group G] (m : Nat) (C P : AugChainComplex G)
    (hC : IsNMinusOneConnected C m) (hP : IsProjectiveResolution P)
    (adj : CellAdjunction C P m) :
      (∀ (M : GMod G) (E' : YonedaExt G M m),
        Nonempty (ExtLift P E') ∧
        ∀ (L₁ L₂ : ExtLift P E'), cohomClass L₁.cocycle = cohomClass L₂.cocycle) ∧
      (∃ E : YonedaExt G (homologyAt C m) m,
        E.low = (fun q => C.obj q.val) ∧
        E.top = coimAt C m ∧
        HEq E.incl (homologyIncl C m) ∧
        HEq E.dTop (coimDiff C m) ∧
        (∀ q : Fin m, HEq (E.dLow q) (C.d q.val)) ∧
        HEq E.aug C.aug ∧
        (∀ L : ExtLift P E, cohomClass L.cocycle = kInvariantClass C P m adj)) ∧
      (kInvariantClass C P m adj = cohomClass (zeroCocycle P (homologyAt C m) (m + 2)) ↔
        Nonempty (PostnikovSection C P m)) ∧
      (∀ (Q : AugChainComplex G),
        IsProjectiveResolution Q →
        ∀ (adjQ : CellAdjunction C Q m) (φ : AugChainMap Q P),
          φ.pullbackCohom (m + 1) (kInvariantClass C P m adj) =
            kInvariantClass C Q m adjQ) := by
  refine ⟨fun M E' => ⟨lift_exists P hP.1 E', fun L1 L2 => lift_unique P hP.1 E' L1 L2⟩,
    ⟨EC C m hC, rfl, rfl, HEq.rfl, HEq.rfl, fun q => HEq.rfl, HEq.rfl,
      fun L => lift_unique P hP.1 _ L (adjLift C P m hC adj)⟩, ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · obtain ⟨α, hα⟩ := cohom_of_eq h
    refine ⟨{ sLow := fun q => adj.inv q.val (Nat.le_succ_of_le (Nat.le_of_lt_succ q.isLt))
              sTop := subH (compH (adj.inv (m + 1) le_rfl)
                (GModQuot.mk (C.obj (m + 1)) (C.d (m + 1)).im)) (compH α (homologyIncl C m))
              aug_comm := fun x => inv_aug adj x
              low_comm := fun q x => inv_comm adj q.val (by omega) x
              top_comm := fun x => ?_
              vanish_above := fun x => ?_ }⟩
    · show (coimDiff C m).toFun (_ -
        (homologyIncl C m).toFun (α.toFun x)) = _
      rw [hsub, coimDiff_incl, sub_zero]
      exact inv_comm adj m le_rfl x
    · have e : (kInvariantCocycle C P m adj).toHom.toFun x + -(0 : (homologyAt C m).carrier) =
          α.toFun ((P.d (m + 1)).toFun x) := hα x
      rw [neg_zero, add_zero] at e
      show _ -
        (homologyIncl C m).toFun (α.toFun ((P.d (m + 1)).toFun x)) = (0 : (coimAt C m).carrier)
      rw [← e]
      exact sub_self _
  · obtain ⟨s⟩ := h
    let L : ExtLift P (EC C m hC) :=
      { mapLow := s.sLow
        mapTop := s.sTop
        aug_comm := s.aug_comm
        low_comm := s.low_comm
        top_comm := s.top_comm
        cocycle := zeroCocycle P _ (m + 2)
        incl_cocycle := fun x => by
          rw [s.vanish_above]
          exact (homologyIncl C m).map_zero }
    exact lift_unique P hP.1 _ (adjLift C P m hC adj) L
  · intro Q hQ adjQ φ
    let L : ExtLift Q (EC C m hC) :=
      { mapLow := fun q => compH (φ.f q.val) (adj.inv q.val (Nat.le_succ_of_le (Nat.le_of_lt_succ q.isLt)))
        mapTop := compH (φ.f (m + 1)) (compH (adj.inv (m + 1) le_rfl)
          (GModQuot.mk (C.obj (m + 1)) (C.d (m + 1)).im))
        aug_comm := fun x => by
          show C.aug.toFun ((adj.inv 0 _).toFun ((φ.f 0).toFun x)) = Q.aug.toFun x
          rw [inv_aug, φ.aug_comm]
        low_comm := fun q x => by
          show (C.d q.val).toFun ((adj.inv (q.val + 1) (by omega)).toFun
            ((φ.f (q.val + 1)).toFun x)) =
            (adj.inv q.val (by omega)).toFun ((φ.f q.val).toFun ((Q.d q.val).toFun x))
          rw [inv_comm, φ.comm]
        top_comm := fun x => by
          show (C.d m).toFun ((adj.inv (m + 1) le_rfl).toFun ((φ.f (m + 1)).toFun x)) =
            (adj.inv m (by omega)).toFun ((φ.f m).toFun ((Q.d m).toFun x))
          rw [inv_comm, φ.comm]
        cocycle := φ.pullbackCocycle (m + 2) (kInvariantCocycle C P m adj)
        incl_cocycle := fun x => by
          show Quot.mk _ ((adj.inv (m + 1) le_rfl).toFun ((P.d (m + 1)).toFun
            ((φ.f (m + 2)).toFun x))) = Quot.mk _ ((adj.inv (m + 1) le_rfl).toFun
            ((φ.f (m + 1)).toFun ((Q.d (m + 1)).toFun x)))
          rw [φ.comm] }
    exact lift_unique Q hQ.1 _ L (adjLift C Q m hC adjQ)

end
end X310736

theorem OMA.solution : type_of% @OMA.S_mo_310736.main := by
  intro G _ m C P hC hP adj
  exact X310736.sol G m C P hC hP adj
