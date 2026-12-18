import OMAStatements.S_mo_487159
import Mathlib.Tactic.Ring

namespace MO487159Proof

open OMA.S_mo_487159

/-! ### Basic Vector Space & Linear Map Helpers -/

private lemma vec_add_neg_cancel {k : Type} [Field k] (V : VecSpace k) (a : V.carrier) :
    V.add a (V.neg a) = V.zero := by
  rw [V.add_comm, V.neg_add_cancel]

private lemma vec_add_left_cancel {k : Type} [Field k] (V : VecSpace k) {a b c : V.carrier}
    (h : V.add a b = V.add a c) : b = c := by
  calc b = V.add V.zero b := (V.zero_add b).symm
       _ = V.add (V.add (V.neg a) a) b := by rw [V.neg_add_cancel]
       _ = V.add (V.neg a) (V.add a b) := V.add_assoc _ _ _
       _ = V.add (V.neg a) (V.add a c) := by rw [h]
       _ = V.add (V.add (V.neg a) a) c := (V.add_assoc _ _ _).symm
       _ = V.add V.zero c := by rw [V.neg_add_cancel]
       _ = c := V.zero_add c

private lemma vec_neg_add {k : Type} [Field k] (V : VecSpace k) (a b : V.carrier) :
    V.neg (V.add a b) = V.add (V.neg a) (V.neg b) := by
  apply vec_add_left_cancel V (a := V.add a b)
  rw [vec_add_neg_cancel]
  calc V.zero = V.add (V.add a (V.neg a)) (V.add b (V.neg b)) := by
        rw [vec_add_neg_cancel, vec_add_neg_cancel, V.add_zero]
       _ = V.add a (V.add (V.neg a) (V.add b (V.neg b))) := V.add_assoc _ _ _
       _ = V.add a (V.add b (V.add (V.neg a) (V.neg b))) := by
        rw [← V.add_assoc (V.neg a) b, V.add_comm (V.neg a) b, V.add_assoc b]
       _ = V.add (V.add a b) (V.add (V.neg a) (V.neg b)) := (V.add_assoc _ _ _).symm

private lemma vec_zero_smul {k : Type} [Field k] (V : VecSpace k) (a : V.carrier) :
    V.smul 0 a = V.zero := by
  apply vec_add_left_cancel V (a := V.smul 0 a)
  rw [← V.add_smul, zero_add, V.add_zero]

private lemma vec_smul_zero {k : Type} [Field k] (V : VecSpace k) (c : k) :
    V.smul c V.zero = V.zero :=
  ((linZero V V).map_smul c V.zero).symm

private lemma vec_neg_zero {k : Type} [Field k] (V : VecSpace k) :
    V.neg V.zero = V.zero := by
  have h := V.neg_add_cancel V.zero
  rw [V.add_zero] at h
  exact h

private lemma vec_neg_neg {k : Type} [Field k] (V : VecSpace k) (a : V.carrier) :
    V.neg (V.neg a) = a := by
  apply vec_add_left_cancel V (a := V.neg a)
  rw [vec_add_neg_cancel, V.neg_add_cancel]

private lemma vec_smul_neg {k : Type} [Field k] (V : VecSpace k) (c : k) (a : V.carrier) :
    V.smul c (V.neg a) = V.neg (V.smul c a) := by
  apply vec_add_left_cancel V (a := V.smul c a)
  rw [← V.smul_add, vec_add_neg_cancel, vec_smul_zero, vec_add_neg_cancel]

private lemma linMap_map_zero {k : Type} [Field k] {V W : VecSpace k} (f : LinMap V W) :
    f.fn V.zero = W.zero := by
  apply vec_add_left_cancel W (a := f.fn V.zero)
  rw [← f.map_add, V.add_zero, W.add_zero]

private lemma linMap_map_neg {k : Type} [Field k] {V W : VecSpace k} (f : LinMap V W)
    (a : V.carrier) : f.fn (V.neg a) = W.neg (f.fn a) := by
  apply vec_add_left_cancel W (a := f.fn a)
  rw [← f.map_add, vec_add_neg_cancel, linMap_map_zero, vec_add_neg_cancel]

/-! ### Polynomial Operator Commutativity -/

private lemma linPow_comm {k : Type} [Field k] {V W : VecSpace k}
    (zV : LinMap V V) (zW : LinMap W W) (f : LinMap V W)
    (hcomm : ∀ x, f.fn (zV.fn x) = zW.fn (f.fn x)) :
    ∀ m x, f.fn ((linPow zV m).fn x) = (linPow zW m).fn (f.fn x)
  | 0, _ => rfl
  | m + 1, x => by
    change f.fn (zV.fn ((linPow zV m).fn x)) = zW.fn ((linPow zW m).fn (f.fn x))
    rw [hcomm, linPow_comm zV zW f hcomm m x]

private lemma linEvalPoly_comm {k : Type} [Field k] {V W : VecSpace k}
    (zV : LinMap V V) (zW : LinMap W W) (f : LinMap V W)
    (hcomm : ∀ x, f.fn (zV.fn x) = zW.fn (f.fn x)) :
    ∀ p x, f.fn ((linEvalPoly zV p).fn x) = (linEvalPoly zW p).fn (f.fn x)
  | [], _ => linMap_map_zero f
  | c :: cs, x => by
    change f.fn (V.add (V.smul c x) (zV.fn ((linEvalPoly zV cs).fn x))) =
      W.add (W.smul c (f.fn x)) (zW.fn ((linEvalPoly zW cs).fn (f.fn x)))
    rw [f.map_add, f.map_smul, hcomm, linEvalPoly_comm zV zW f hcomm cs x]

private lemma linSub_smul_id_comm {k : Type} [Field k] {V W : VecSpace k}
    (zV : LinMap V V) (zW : LinMap W W) (f : LinMap V W) (chi : k)
    (hcomm : ∀ x, f.fn (zV.fn x) = zW.fn (f.fn x)) (x : V.carrier) :
    f.fn ((linSub zV (linSmul chi (linId V))).fn x) =
      (linSub zW (linSmul chi (linId W))).fn (f.fn x) := by
  change f.fn (V.add (zV.fn x) (V.neg (V.smul chi x))) =
    W.add (zW.fn (f.fn x)) (W.neg (W.smul chi (f.fn x)))
  rw [f.map_add, linMap_map_neg, f.map_smul, hcomm]

private lemma linEvalPoly_self_comm {k : Type} [Field k] {V : VecSpace k}
    (z : LinMap V V) (p : List k) (x : V.carrier) :
    (linEvalPoly z p).fn (z.fn x) = z.fn ((linEvalPoly z p).fn x) :=
  (linEvalPoly_comm z z z (fun _ => rfl) p x).symm

private lemma linPow_sub_self_comm {k : Type} [Field k] {V : VecSpace k}
    (z : LinMap V V) (chi : k) (m : ℕ) (x : V.carrier) :
    (linPow (linSub z (linSmul chi (linId V))) m).fn (z.fn x) =
      z.fn ((linPow (linSub z (linSmul chi (linId V))) m).fn x) := by
  have h1 : ∀ y, z.fn ((linSub z (linSmul chi (linId V))).fn y) =
      (linSub z (linSmul chi (linId V))).fn (z.fn y) :=
    linSub_smul_id_comm z z z chi (fun _ => rfl)
  exact (linPow_comm _ _ z h1 m x).symm

/-! ### Part 1: Direct Central-Character Splitting & SDR -/

private def subVecSpace {k : Type} [Field k] (V : VecSpace k) (e : LinMap V V)
    (he : ∀ x, e.fn (e.fn x) = e.fn x) : VecSpace k where
  carrier := { x : V.carrier // e.fn x = x }
  zero := ⟨V.zero, linMap_map_zero e⟩
  add a b := ⟨V.add a.val b.val, by rw [e.map_add, a.property, b.property]⟩
  neg a := ⟨V.neg a.val, by rw [linMap_map_neg, a.property]⟩
  smul c a := ⟨V.smul c a.val, by rw [e.map_smul, a.property]⟩
  add_assoc a b c := Subtype.ext (V.add_assoc a.val b.val c.val)
  zero_add a := Subtype.ext (V.zero_add a.val)
  add_zero a := Subtype.ext (V.add_zero a.val)
  neg_add_cancel a := Subtype.ext (V.neg_add_cancel a.val)
  add_comm a b := Subtype.ext (V.add_comm a.val b.val)
  smul_add c a b := Subtype.ext (V.smul_add c a.val b.val)
  add_smul c d a := Subtype.ext (V.add_smul c d a.val)
  mul_smul c d a := Subtype.ext (V.mul_smul c d a.val)
  one_smul a := Subtype.ext (V.one_smul a.val)

private def zeroVecSpace (k : Type) [Field k] : VecSpace k where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  neg_add_cancel _ := rfl
  add_comm _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

private theorem part1 {k : Type} [Field k] (C : AugChainComplex k) (S : CentralSplittingData C) :
    ∃ (B A : AugChainComplex k)
      (inclB : ChainMap B C) (projB : ChainMap C B)
      (inclA : ChainMap A C) (projA : ChainMap C A),
      B.V = C.V ∧
      (∀ n x, (projB.f n).fn ((inclB.f n).fn x) = x) ∧
      (∀ n x, (projA.f n).fn ((inclA.f n).fn x) = x) ∧
      (∀ n x, (projA.f n).fn ((inclB.f n).fn x) = (A.C n).zero) ∧
      (∀ n x, (projB.f n).fn ((inclA.f n).fn x) = (B.C n).zero) ∧
      (∀ n x, (C.C n).add ((inclB.f n).fn ((projB.f n).fn x))
        ((inclA.f n).fn ((projA.f n).fn x)) = x) ∧
      (∀ n x, (inclB.f n).fn ((projB.f n).fn x) =
        (linComp (linEvalPoly (S.z n) S.b) (linEvalPoly (S.z n) S.q)).fn x) ∧
      (∀ n x, (linPow (linSub (S.z n) (linSmul S.chi (linId (C.C n)))) S.m).fn
        ((inclB.f n).fn x) = (C.C n).zero) ∧
      (∀ n x, (linEvalPoly (S.z n) S.q).fn ((inclA.f n).fn x) = (C.C n).zero) ∧
      (∀ x, C.aug.fn ((inclB.f 0).fn ((projB.f 0).fn x)) = C.aug.fn x) ∧
      (∀ x, C.aug.fn ((inclA.f 0).fn x) = C.V.zero) ∧
      (IsExactAug C → IsExactAug B ∧ IsAcyclic A) ∧
      (∀ (hA : ∀ n, LinMap (A.C n) (A.C (n + 1))),
        (∀ x, (A.d 0).fn ((hA 0).fn x) = x) →
        (∀ n x, (A.C (n + 1)).add ((A.d (n + 1)).fn ((hA (n + 1)).fn x))
          ((hA n).fn ((A.d n).fn x)) = x) →
        ∃ sdr : ChainSDR C B,
          (∀ n x, (sdr.incl.f n).fn x = (inclB.f n).fn x) ∧
          (∀ n x, (sdr.proj.f n).fn x = (projB.f n).fn x)) := by
  let powZ := fun n => linPow (linSub (S.z n) (linSmul S.chi (linId (C.C n)))) S.m
  let qZ := fun n => linEvalPoly (S.z n) S.q
  let aZ := fun n => linEvalPoly (S.z n) S.a
  let bZ := fun n => linEvalPoly (S.z n) S.b
  let pi := fun n => linComp (bZ n) (qZ n)
  let rho := fun n => linComp (aZ n) (powZ n)
  have hbez : ∀ n x, (C.C n).add ((rho n).fn x) ((pi n).fn x) = x := S.bezout
  have hbez' : ∀ n x, (C.C n).add ((pi n).fn x) ((rho n).fn x) = x := fun n x => by
    rw [(C.C n).add_comm]; exact hbez n x
  -- Commutativity of all polynomial operators with z
  have hq_pow : ∀ n x, (qZ n).fn ((powZ n).fn x) = (C.C n).zero := fun n x => by
    have h1 := linEvalPoly_comm (S.z n) (S.z n) (powZ n)
      (fun y => linPow_sub_self_comm (S.z n) S.chi S.m y) S.q x
    rw [← h1]
    exact S.annihil n x
  have hpow_pi : ∀ n x, (powZ n).fn ((pi n).fn x) = (C.C n).zero := fun n x => by
    change (powZ n).fn ((bZ n).fn ((qZ n).fn x)) = (C.C n).zero
    have h1 := linEvalPoly_comm (S.z n) (S.z n) (powZ n)
      (fun y => linPow_sub_self_comm (S.z n) S.chi S.m y) S.b ((qZ n).fn x)
    rw [h1]
    change (bZ n).fn ((linComp (powZ n) (qZ n)).fn x) = (C.C n).zero
    rw [S.annihil n x, linMap_map_zero]
  have hq_rho : ∀ n x, (qZ n).fn ((rho n).fn x) = (C.C n).zero := fun n x => by
    change (qZ n).fn ((aZ n).fn ((powZ n).fn x)) = (C.C n).zero
    have h1 := linEvalPoly_comm (S.z n) (S.z n) (qZ n)
      (fun y => linEvalPoly_self_comm (S.z n) S.q y) S.a ((powZ n).fn x)
    rw [h1, hq_pow n x, linMap_map_zero]
  have hrho_pi : ∀ n x, (rho n).fn ((pi n).fn x) = (C.C n).zero := fun n x => by
    change (aZ n).fn ((powZ n).fn ((pi n).fn x)) = (C.C n).zero
    rw [hpow_pi n x, linMap_map_zero]
  have hpi_rho : ∀ n x, (pi n).fn ((rho n).fn x) = (C.C n).zero := fun n x => by
    change (bZ n).fn ((qZ n).fn ((rho n).fn x)) = (C.C n).zero
    rw [hq_rho n x, linMap_map_zero]
  have hpi_idem : ∀ n x, (pi n).fn ((pi n).fn x) = (pi n).fn x := fun n x => by
    have h := congrArg (pi n).fn (hbez' n x)
    rw [(pi n).map_add, hpi_rho n x, (C.C n).add_zero] at h
    exact h
  have hrho_idem : ∀ n x, (rho n).fn ((rho n).fn x) = (rho n).fn x := fun n x => by
    have h := congrArg (rho n).fn (hbez n x)
    rw [(rho n).map_add, hrho_pi n x, (C.C n).add_zero] at h
    exact h
  -- Commutativity with d
  have hpi_d : ∀ n x, (pi n).fn ((C.d n).fn x) = (C.d n).fn ((pi (n + 1)).fn x) := fun n x => by
    have hd : ∀ y, (C.d n).fn ((S.z (n + 1)).fn y) = (S.z n).fn ((C.d n).fn y) :=
      fun y => (S.comm_d n y).symm
    change (bZ n).fn ((qZ n).fn ((C.d n).fn x)) = (C.d n).fn ((bZ (n + 1)).fn ((qZ (n + 1)).fn x))
    rw [← linEvalPoly_comm (S.z (n + 1)) (S.z n) (C.d n) hd S.q x,
        ← linEvalPoly_comm (S.z (n + 1)) (S.z n) (C.d n) hd S.b]
  have hrho_d : ∀ n x, (rho n).fn ((C.d n).fn x) = (C.d n).fn ((rho (n + 1)).fn x) := fun n x => by
    have hd : ∀ y, (C.d n).fn ((S.z (n + 1)).fn y) = (S.z n).fn ((C.d n).fn y) :=
      fun y => (S.comm_d n y).symm
    have hsub : ∀ y, (C.d n).fn ((linSub (S.z (n + 1)) (linSmul S.chi (linId (C.C (n + 1))))).fn y) =
        (linSub (S.z n) (linSmul S.chi (linId (C.C n)))).fn ((C.d n).fn y) :=
      linSub_smul_id_comm (S.z (n + 1)) (S.z n) (C.d n) S.chi hd
    change (aZ n).fn ((powZ n).fn ((C.d n).fn x)) = (C.d n).fn ((aZ (n + 1)).fn ((powZ (n + 1)).fn x))
    rw [← linPow_comm _ _ (C.d n) hsub S.m x,
        ← linEvalPoly_comm (S.z (n + 1)) (S.z n) (C.d n) hd S.a]
  -- Augmentation on rho_0 and pi_0
  have haug_sub : ∀ x, C.aug.fn ((linSub (S.z 0) (linSmul S.chi (linId (C.C 0)))).fn x) = C.V.zero := by
    intro x
    change C.aug.fn ((C.C 0).add ((S.z 0).fn x) ((C.C 0).neg ((C.C 0).smul S.chi x))) = C.V.zero
    rw [C.aug.map_add, linMap_map_neg, C.aug.map_smul, S.comm_aug, vec_add_neg_cancel]
  have haug_pow : ∀ x, C.aug.fn ((powZ 0).fn x) = C.V.zero := by
    intro x
    obtain ⟨r, hr⟩ : ∃ r, S.m = r + 1 := ⟨S.m - 1, (Nat.sub_add_cancel S.hm).symm⟩
    change C.aug.fn ((linPow (linSub (S.z 0) (linSmul S.chi (linId (C.C 0)))) S.m).fn x) = C.V.zero
    rw [hr]
    exact haug_sub _
  have haug_rho : ∀ x, C.aug.fn ((rho 0).fn x) = C.V.zero := by
    intro x
    change C.aug.fn ((aZ 0).fn ((powZ 0).fn x)) = C.V.zero
    have hcomm_aug : ∀ p y, C.aug.fn ((linEvalPoly (S.z 0) p).fn y) =
        (linEvalPoly (linSmul S.chi (linId C.V)) p).fn (C.aug.fn y) :=
      linEvalPoly_comm (S.z 0) (linSmul S.chi (linId C.V)) C.aug S.comm_aug
    rw [hcomm_aug S.a ((powZ 0).fn x), haug_pow x, linMap_map_zero]
  have haug_pi : ∀ x, C.aug.fn ((pi 0).fn x) = C.aug.fn x := by
    intro x
    have h := congrArg C.aug.fn (hbez' 0 x)
    rw [C.aug.map_add, haug_rho x, C.V.add_zero] at h
    exact h
  -- Build B and A
  let B : AugChainComplex k := {
    C := fun n => subVecSpace (C.C n) (pi n) (hpi_idem n)
    d := fun n => {
      fn := fun x => ⟨(C.d n).fn x.val, by rw [hpi_d n x.val, x.property]⟩
      map_add := fun a b => Subtype.ext ((C.d n).map_add a.val b.val)
      map_smul := fun c a => Subtype.ext ((C.d n).map_smul c a.val)
    }
    d_sq := fun n x => Subtype.ext (C.d_sq n x.val)
    V := C.V
    aug := {
      fn := fun x => C.aug.fn x.val
      map_add := fun a b => C.aug.map_add a.val b.val
      map_smul := fun c a => C.aug.map_smul c a.val
    }
    aug_d := fun x => C.aug_d x.val
  }
  let A : AugChainComplex k := {
    C := fun n => subVecSpace (C.C n) (rho n) (hrho_idem n)
    d := fun n => {
      fn := fun x => ⟨(C.d n).fn x.val, by rw [hrho_d n x.val, x.property]⟩
      map_add := fun a b => Subtype.ext ((C.d n).map_add a.val b.val)
      map_smul := fun c a => Subtype.ext ((C.d n).map_smul c a.val)
    }
    d_sq := fun n x => Subtype.ext (C.d_sq n x.val)
    V := zeroVecSpace k
    aug := linZero (subVecSpace (C.C 0) (rho 0) (hrho_idem 0)) (zeroVecSpace k)
    aug_d := fun _ => rfl
  }
  let inclB : ChainMap B C := {
    f := fun n => { fn := fun x => x.val, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
    comm_d := fun _ _ => rfl
    fV := linId C.V
    comm_aug := fun _ => rfl
  }
  let projB : ChainMap C B := {
    f := fun n => {
      fn := fun x => ⟨(pi n).fn x, hpi_idem n x⟩
      map_add := fun a b => Subtype.ext ((pi n).map_add a b)
      map_smul := fun c a => Subtype.ext ((pi n).map_smul c a)
    }
    comm_d := fun n x => Subtype.ext (hpi_d n x)
    fV := linId C.V
    comm_aug := fun x => (haug_pi x).symm
  }
  let inclA : ChainMap A C := {
    f := fun n => { fn := fun x => x.val, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
    comm_d := fun _ _ => rfl
    fV := linZero (zeroVecSpace k) C.V
    comm_aug := fun x => by
      change C.V.zero = C.aug.fn x.val
      rw [← x.property, haug_rho x.val]
  }
  let projA : ChainMap C A := {
    f := fun n => {
      fn := fun x => ⟨(rho n).fn x, hrho_idem n x⟩
      map_add := fun a b => Subtype.ext ((rho n).map_add a b)
      map_smul := fun c a => Subtype.ext ((rho n).map_smul c a)
    }
    comm_d := fun n x => Subtype.ext (hrho_d n x)
    fV := linZero C.V (zeroVecSpace k)
    comm_aug := fun _ => rfl
  }
  refine ⟨B, A, inclB, projB, inclA, projA, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x; exact Subtype.ext x.property
  · intro n x; exact Subtype.ext x.property
  · intro n x; exact Subtype.ext (by change (rho n).fn x.val = (C.C n).zero; rw [← x.property, hrho_pi n x.val])
  · intro n x; exact Subtype.ext (by change (pi n).fn x.val = (C.C n).zero; rw [← x.property, hpi_rho n x.val])
  · intro n x; exact hbez' n x
  · intro n x; rfl
  · intro n x; change (powZ n).fn x.val = (C.C n).zero; rw [← x.property, hpow_pi n x.val]
  · intro n x; change (qZ n).fn x.val = (C.C n).zero; rw [← x.property, hq_rho n x.val]
  · intro x; exact haug_pi x
  · intro x; change C.aug.fn x.val = C.V.zero; rw [← x.property, haug_rho x.val]
  · rintro ⟨hsurj, hex0, hexS⟩
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro v
      rcases hsurj v with ⟨x, hx⟩
      exact ⟨(projB.f 0).fn x, by change C.aug.fn ((pi 0).fn x) = v; rw [haug_pi, hx]⟩
    · intro x hx
      rcases hex0 x.val hx with ⟨y, hy⟩
      exact ⟨(projB.f 1).fn y, Subtype.ext (by change (C.d 0).fn ((pi 1).fn y) = x.val; rw [← hpi_d 0 y, hy, x.property])⟩
    · intro n x hx
      have hx' : (C.d n).fn x.val = (C.C n).zero := congrArg Subtype.val hx
      rcases hexS n x.val hx' with ⟨y, hy⟩
      exact ⟨(projB.f (n + 2)).fn y, Subtype.ext (by
        change (C.d (n + 1)).fn ((pi (n + 2)).fn y) = x.val
        rw [← hpi_d (n + 1) y, hy, x.property])⟩
    · intro x
      have hx0 : C.aug.fn x.val = C.V.zero := by rw [← x.property, haug_rho x.val]
      rcases hex0 x.val hx0 with ⟨y, hy⟩
      exact ⟨(projA.f 1).fn y, Subtype.ext (by
        change (C.d 0).fn ((rho 1).fn y) = x.val
        rw [← hrho_d 0 y, hy, x.property])⟩
    · intro n x hx
      have hx' : (C.d n).fn x.val = (C.C n).zero := congrArg Subtype.val hx
      rcases hexS n x.val hx' with ⟨y, hy⟩
      exact ⟨(projA.f (n + 2)).fn y, Subtype.ext (by
        change (C.d (n + 1)).fn ((rho (n + 2)).fn y) = x.val
        rw [← hrho_d (n + 1) y, hy, x.property])⟩
  · intro hA hA0 hAS
    have hsub_eq : ∀ n x, (C.C n).add x ((C.C n).neg ((pi n).fn x)) = (rho n).fn x := fun n x => by
      apply vec_add_left_cancel (C.C n) (a := (pi n).fn x)
      rw [hbez' n x, (C.C n).add_comm ((pi n).fn x), (C.C n).add_assoc,
          (C.C n).neg_add_cancel, (C.C n).add_zero]
    let hC : ∀ n, LinMap (C.C n) (C.C (n + 1)) := fun n =>
      linComp (inclA.f (n + 1)) (linComp (hA n) (projA.f n))
    refine ⟨{
      incl := inclB
      proj := projB
      h := hC
      proj_incl := fun n x => Subtype.ext x.property
      homotopy_zero := fun x => by
        change (C.C 0).add x ((C.C 0).neg ((pi 0).fn x)) = (C.d 0).fn ((hA 0).fn ((projA.f 0).fn x)).val
        rw [hsub_eq 0 x]
        exact (congrArg Subtype.val (hA0 ((projA.f 0).fn x))).symm
      homotopy_succ := fun n x => by
        change (C.C (n + 1)).add x ((C.C (n + 1)).neg ((pi (n + 1)).fn x)) =
          (C.C (n + 1)).add ((C.d (n + 1)).fn ((hA (n + 1)).fn ((projA.f (n + 1)).fn x)).val)
            ((hA n).fn ((projA.f n).fn ((C.d n).fn x))).val
        rw [hsub_eq (n + 1) x]
        have h1 := congrArg Subtype.val (hAS n ((projA.f (n + 1)).fn x))
        have h2 : (projA.f n).fn ((C.d n).fn x) = (A.d n).fn ((projA.f (n + 1)).fn x) :=
          projA.comm_d n x
        rw [h2]
        exact h1.symm
      h_incl := fun n x => by
        change ((hA n).fn ((projA.f n).fn x.val)).val = (C.C (n + 1)).zero
        have hz : (projA.f n).fn x.val = (A.C n).zero :=
          Subtype.ext (by change (rho n).fn x.val = (C.C n).zero; rw [← x.property, hrho_pi n x.val])
        rw [hz, linMap_map_zero]
        rfl
      proj_h := fun n x => by
        apply Subtype.ext
        change (pi (n + 1)).fn ((hA n).fn ((projA.f n).fn x)).val = (C.C (n + 1)).zero
        rw [← ((hA n).fn ((projA.f n).fn x)).property, hpi_rho]
    }, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ### Part 2: Chevalley-Eilenberg Differential Identity -/

private theorem part2 {k : Type} [Field k] (g : LieAlg k) (M : LieMod g)
    (x y : g.space.carrier) (m : M.space.carrier) :
    M.space.add
      (M.space.add (M.act x (M.act y m)) (M.space.neg (M.act y (M.act x m))))
      (M.space.neg (M.act (g.bracket x y) m)) = M.space.zero := by
  rw [M.act_bracket x y m, vec_add_neg_cancel]

/-! ### Part 3: Constructive Comparison Theorem for Resolutions -/

private def liftChainRec {k : Type} [Field k] (P Q : AugChainComplex k)
    (L : ProjectiveLiftData P Q) (φ : LinMap P.V Q.V) :
    (n : ℕ) → Σ' (f : (m : ℕ) → m ≤ n → LinMap (P.C m) (Q.C m)),
      (∀ x, Q.aug.fn ((f 0 (Nat.zero_le n)).fn x) = φ.fn (P.aug.fn x)) ∧
      (∀ m (hm : m + 1 ≤ n) x,
        (Q.d m).fn ((f (m + 1) hm).fn x) = (f m (Nat.le_of_succ_le hm)).fn ((P.d m).fn x)) :=
  Nat.rec
    (let r0 := L.lift_aug (linComp φ P.aug)
     ⟨fun m hm => (Nat.eq_zero_of_le_zero hm).symm ▸ r0.1,
      ⟨r0.2, fun _ hm => False.elim (Nat.not_succ_le_zero _ hm)⟩⟩)
    (fun n prev =>
      let next : Σ' (fn1 : LinMap (P.C (n + 1)) (Q.C (n + 1))),
          ∀ x, (Q.d n).fn (fn1.fn x) = (prev.1 n (le_refl n)).fn ((P.d n).fn x) :=
        match n, prev with
        | 0, prev =>
          let g := linComp (prev.1 0 (le_refl 0)) (P.d 0)
          let hg : ∀ x, Q.aug.fn (g.fn x) = Q.V.zero := fun x => by
            change Q.aug.fn ((prev.1 0 (le_refl 0)).fn ((P.d 0).fn x)) = Q.V.zero
            rw [prev.2.1, P.aug_d, linMap_map_zero]
          L.lift_d0 1 g hg
        | r + 1, prev =>
          let g := linComp (prev.1 (r + 1) (le_refl (r + 1))) (P.d (r + 1))
          let hg : ∀ x, (Q.d r).fn (g.fn x) = (Q.C r).zero := fun x => by
            change (Q.d r).fn ((prev.1 (r + 1) (le_refl (r + 1))).fn ((P.d (r + 1)).fn x)) = (Q.C r).zero
            rw [prev.2.2 r (le_refl (r + 1)), P.d_sq, linMap_map_zero]
          L.lift_d_succ (r + 2) r g hg
      let f : (m : ℕ) → m ≤ n + 1 → LinMap (P.C m) (Q.C m) := fun m hm =>
        if h : m ≤ n then prev.1 m h else (Nat.le_antisymm hm (Nat.lt_of_not_ge h)).symm ▸ next.1
      ⟨f,
       ⟨fun x => by
          have h0 : f 0 (Nat.zero_le (n + 1)) = prev.1 0 (Nat.zero_le n) := dif_pos (Nat.zero_le n)
          rw [h0]; exact prev.2.1 x,
        fun m hm x => by
          by_cases hmn : m + 1 ≤ n
          · have h1 : f (m + 1) hm = prev.1 (m + 1) hmn := dif_pos hmn
            have h2 : f m (Nat.le_of_succ_le hm) = prev.1 m (Nat.le_of_succ_le hmn) :=
              dif_pos (Nat.le_of_succ_le hmn)
            rw [h1, h2]; exact prev.2.2 m hmn x
          · have heq : m = n := Nat.succ.inj (Nat.le_antisymm hm (Nat.lt_of_not_ge hmn))
            subst heq
            have h1 : f (m + 1) hm = next.1 := dif_neg (Nat.not_succ_le_self m)
            have h2 : f m (Nat.le_of_succ_le hm) = prev.1 m (le_refl m) := dif_pos (le_refl m)
            rw [h1, h2]; exact next.2 x⟩⟩)

private def liftHomotopyRec {k : Type} [Field k] (P Q : AugChainComplex k)
    (L : ProjectiveLiftData P Q) (f g : ChainMap P Q)
    (hfg : ∀ v, f.fV.fn v = g.fV.fn v) :
    (n : ℕ) → Σ' (s : (m : ℕ) → m ≤ n → LinMap (P.C m) (Q.C (m + 1))),
      (∀ x, (Q.d 0).fn ((s 0 (Nat.zero_le n)).fn x) = (linSub (f.f 0) (g.f 0)).fn x) ∧
      (∀ m (hm : m + 1 ≤ n) x,
        (Q.d (m + 1)).fn ((s (m + 1) hm).fn x) =
          (linSub (linSub (f.f (m + 1)) (g.f (m + 1)))
            (linComp (s m (Nat.le_of_succ_le hm)) (P.d m))).fn x) :=
  Nat.rec
    (let d0 := linSub (f.f 0) (g.f 0)
     let hd0 : ∀ x, Q.aug.fn (d0.fn x) = Q.V.zero := fun x => by
       change Q.aug.fn ((Q.C 0).add ((f.f 0).fn x) ((Q.C 0).neg ((g.f 0).fn x))) = Q.V.zero
       rw [Q.aug.map_add, linMap_map_neg, ← f.comm_aug, ← g.comm_aug, hfg, vec_add_neg_cancel]
     let r0 := L.lift_d0 0 d0 hd0
     ⟨fun m hm => (Nat.eq_zero_of_le_zero hm).symm ▸ r0.1,
      ⟨r0.2, fun _ hm => False.elim (Nat.not_succ_le_zero _ hm)⟩⟩)
    (fun n prev =>
      let next : Σ' (sn1 : LinMap (P.C (n + 1)) (Q.C (n + 2))),
          ∀ x, (Q.d (n + 1)).fn (sn1.fn x) =
            (linSub (linSub (f.f (n + 1)) (g.f (n + 1))) (linComp (prev.1 n (le_refl n)) (P.d n))).fn x :=
        match n, prev with
        | 0, prev =>
          let target := linSub (linSub (f.f 1) (g.f 1)) (linComp (prev.1 0 (le_refl 0)) (P.d 0))
          let htarget : ∀ x, (Q.d 0).fn (target.fn x) = (Q.C 0).zero := fun x => by
            change (Q.d 0).fn ((Q.C 1).add ((Q.C 1).add ((f.f 1).fn x) ((Q.C 1).neg ((g.f 1).fn x)))
              ((Q.C 1).neg ((prev.1 0 (le_refl 0)).fn ((P.d 0).fn x)))) = (Q.C 0).zero
            rw [(Q.d 0).map_add, (Q.d 0).map_add, linMap_map_neg, linMap_map_neg,
                ← f.comm_d 0 x, ← g.comm_d 0 x, prev.2.1 ((P.d 0).fn x)]
            exact vec_add_neg_cancel (Q.C 0) _
          L.lift_d_succ 1 0 target htarget
        | r + 1, prev =>
          let target := linSub (linSub (f.f (r + 2)) (g.f (r + 2)))
            (linComp (prev.1 (r + 1) (le_refl (r + 1))) (P.d (r + 1)))
          let htarget : ∀ x, (Q.d (r + 1)).fn (target.fn x) = (Q.C (r + 1)).zero := fun x => by
            change (Q.d (r + 1)).fn ((Q.C (r + 2)).add
              ((Q.C (r + 2)).add ((f.f (r + 2)).fn x) ((Q.C (r + 2)).neg ((g.f (r + 2)).fn x)))
              ((Q.C (r + 2)).neg ((prev.1 (r + 1) (le_refl (r + 1))).fn ((P.d (r + 1)).fn x)))) =
              (Q.C (r + 1)).zero
            rw [(Q.d (r + 1)).map_add, (Q.d (r + 1)).map_add, linMap_map_neg, linMap_map_neg,
                ← f.comm_d (r + 1) x, ← g.comm_d (r + 1) x, prev.2.2 r (le_refl (r + 1)) ((P.d (r + 1)).fn x)]
            change (Q.C (r + 1)).add
              ((Q.C (r + 1)).add ((f.f (r + 1)).fn ((P.d (r + 1)).fn x))
                ((Q.C (r + 1)).neg ((g.f (r + 1)).fn ((P.d (r + 1)).fn x))))
              ((Q.C (r + 1)).neg ((Q.C (r + 1)).add
                ((Q.C (r + 1)).add ((f.f (r + 1)).fn ((P.d (r + 1)).fn x))
                  ((Q.C (r + 1)).neg ((g.f (r + 1)).fn ((P.d (r + 1)).fn x))))
                ((Q.C (r + 1)).neg ((prev.1 r (Nat.le_succ r)).fn ((P.d r).fn ((P.d (r + 1)).fn x)))))) =
              (Q.C (r + 1)).zero
            rw [P.d_sq r x, linMap_map_zero, vec_neg_zero, (Q.C (r + 1)).add_zero, vec_add_neg_cancel]
          L.lift_d_succ (r + 2) (r + 1) target htarget
      let s : (m : ℕ) → m ≤ n + 1 → LinMap (P.C m) (Q.C (m + 1)) := fun m hm =>
        if h : m ≤ n then prev.1 m h else (Nat.le_antisymm hm (Nat.lt_of_not_ge h)).symm ▸ next.1
      ⟨s,
       ⟨fun x => by
          have h0 : s 0 (Nat.zero_le (n + 1)) = prev.1 0 (Nat.zero_le n) := dif_pos (Nat.zero_le n)
          rw [h0]; exact prev.2.1 x,
        fun m hm x => by
          by_cases hmn : m + 1 ≤ n
          · have h1 : s (m + 1) hm = prev.1 (m + 1) hmn := dif_pos hmn
            have h2 : s m (Nat.le_of_succ_le hm) = prev.1 m (Nat.le_of_succ_le hmn) :=
              dif_pos (Nat.le_of_succ_le hmn)
            rw [h1, h2]; exact prev.2.2 m hmn x
          · have heq : m = n := Nat.succ.inj (Nat.le_antisymm hm (Nat.lt_of_not_ge hmn))
            subst heq
            have h1 : s (m + 1) hm = next.1 := dif_neg (Nat.not_succ_le_self m)
            have h2 : s m (Nat.le_of_succ_le hm) = prev.1 m (le_refl m) := dif_pos (le_refl m)
            rw [h1, h2]; exact next.2 x⟩⟩)

private theorem part3 {k : Type} [Field k] (P Q : AugChainComplex k)
    (L : ProjectiveLiftData P Q) :
    (∀ (φ : LinMap P.V Q.V),
      ∃ f : ChainMap P Q, ∀ v, f.fV.fn v = φ.fn v) ∧
    (∀ (f g : ChainMap P Q),
      (∀ v, f.fV.fn v = g.fV.fn v) →
      ∃ s : ∀ n, LinMap (P.C n) (Q.C (n + 1)),
        (∀ x, (Q.C 0).add ((f.f 0).fn x) ((Q.C 0).neg ((g.f 0).fn x)) =
          (Q.d 0).fn ((s 0).fn x)) ∧
        (∀ n x, (Q.C (n + 1)).add ((f.f (n + 1)).fn x) ((Q.C (n + 1)).neg ((g.f (n + 1)).fn x)) =
          (Q.C (n + 1)).add ((Q.d (n + 1)).fn ((s (n + 1)).fn x))
            ((s n).fn ((P.d n).fn x)))) := by
  constructor
  · intro φ
    refine ⟨{
      f := fun n => (liftChainRec P Q L φ n).1 n (le_refl n)
      comm_d := fun n x => by
        have h := (liftChainRec P Q L φ (n + 1)).2.2 n (le_refl (n + 1)) x
        have hprev : (liftChainRec P Q L φ (n + 1)).1 n (Nat.le_succ n) =
            (liftChainRec P Q L φ n).1 n (le_refl n) := dif_pos (le_refl n)
        rw [hprev] at h
        exact h.symm
      fV := φ
      comm_aug := fun x => ((liftChainRec P Q L φ 0).2.1 x).symm
    }, fun _ => rfl⟩
  · intro f g hfg
    refine ⟨fun n => (liftHomotopyRec P Q L f g hfg n).1 n (le_refl n), ?_, ?_⟩
    · intro x; exact ((liftHomotopyRec P Q L f g hfg 0).2.1 x).symm
    · intro n x
      have h := (liftHomotopyRec P Q L f g hfg (n + 1)).2.2 n (le_refl (n + 1)) x
      have hprev : (liftHomotopyRec P Q L f g hfg (n + 1)).1 n (Nat.le_succ n) =
          (liftHomotopyRec P Q L f g hfg n).1 n (le_refl n) := dif_pos (le_refl n)
      rw [hprev] at h
      change (Q.d (n + 1)).fn ((liftHomotopyRec P Q L f g hfg (n + 1)).1 (n + 1) (le_refl (n + 1)) |>.fn x) =
        (Q.C (n + 1)).add
          ((Q.C (n + 1)).add ((f.f (n + 1)).fn x) ((Q.C (n + 1)).neg ((g.f (n + 1)).fn x)))
          ((Q.C (n + 1)).neg ((liftHomotopyRec P Q L f g hfg n).1 n (le_refl n) |>.fn ((P.d n).fn x))) at h
      rw [h, (Q.C (n + 1)).add_assoc, (Q.C (n + 1)).neg_add_cancel, (Q.C (n + 1)).add_zero]

/-! ### Part 4: Explicit `sl_2(k)` Verma-Module Witness -/

private def prodVecSpace {k : Type} [Field k] (V W : VecSpace k) : VecSpace k where
  carrier := V.carrier × W.carrier
  zero := (V.zero, W.zero)
  add a b := (V.add a.1 b.1, W.add a.2 b.2)
  neg a := (V.neg a.1, W.neg a.2)
  smul c a := (V.smul c a.1, W.smul c a.2)
  add_assoc a b c := Prod.ext (V.add_assoc a.1 b.1 c.1) (W.add_assoc a.2 b.2 c.2)
  zero_add a := Prod.ext (V.zero_add a.1) (W.zero_add a.2)
  add_zero a := Prod.ext (V.add_zero a.1) (W.add_zero a.2)
  neg_add_cancel a := Prod.ext (V.neg_add_cancel a.1) (W.neg_add_cancel a.2)
  add_comm a b := Prod.ext (V.add_comm a.1 b.1) (W.add_comm a.2 b.2)
  smul_add c a b := Prod.ext (V.smul_add c a.1 b.1) (W.smul_add c a.2 b.2)
  add_smul c d a := Prod.ext (V.add_smul c d a.1) (W.add_smul c d a.2)
  mul_smul c d a := Prod.ext (V.mul_smul c d a.1) (W.mul_smul c d a.2)
  one_smul a := Prod.ext (V.one_smul a.1) (W.one_smul a.2)

private def fieldVecSpace (k : Type) [Field k] : VecSpace k where
  carrier := k
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  smul_add := mul_add
  add_smul := add_mul
  mul_smul := mul_assoc
  one_smul := one_mul

private def seqVecSpace (k : Type) [Field k] : VecSpace k where
  carrier := ℕ → k
  zero := fun _ => 0
  add f g := fun n => f n + g n
  neg f := fun n => - f n
  smul c f := fun n => c * f n
  add_assoc a b c := funext fun n => add_assoc (a n) (b n) (c n)
  zero_add a := funext fun n => zero_add (a n)
  add_zero a := funext fun n => add_zero (a n)
  neg_add_cancel a := funext fun n => neg_add_cancel (a n)
  add_comm a b := funext fun n => add_comm (a n) (b n)
  smul_add c a b := funext fun n => mul_add c (a n) (b n)
  add_smul c d a := funext fun n => add_mul c d (a n)
  mul_smul c d a := funext fun n => mul_assoc c d (a n)
  one_smul a := funext fun n => one_mul (a n)

private def sl2Space (k : Type) [Field k] : VecSpace k where
  carrier := k × k × k
  zero := (0, (0, 0))
  add a b := (a.1 + b.1, (a.2.1 + b.2.1, a.2.2 + b.2.2))
  neg a := (-a.1, (-a.2.1, -a.2.2))
  smul c a := (c * a.1, (c * a.2.1, c * a.2.2))
  add_assoc _ _ _ := Prod.ext (add_assoc _ _ _) (Prod.ext (add_assoc _ _ _) (add_assoc _ _ _))
  zero_add _ := Prod.ext (zero_add _) (Prod.ext (zero_add _) (zero_add _))
  add_zero _ := Prod.ext (add_zero _) (Prod.ext (add_zero _) (add_zero _))
  neg_add_cancel _ := Prod.ext (neg_add_cancel _) (Prod.ext (neg_add_cancel _) (neg_add_cancel _))
  add_comm _ _ := Prod.ext (add_comm _ _) (Prod.ext (add_comm _ _) (add_comm _ _))
  smul_add _ _ _ := Prod.ext (mul_add _ _ _) (Prod.ext (mul_add _ _ _) (mul_add _ _ _))
  add_smul _ _ _ := Prod.ext (add_mul _ _ _) (Prod.ext (add_mul _ _ _) (add_mul _ _ _))
  mul_smul _ _ _ := Prod.ext (mul_assoc _ _ _) (Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _))
  one_smul _ := Prod.ext (one_mul _) (Prod.ext (one_mul _) (one_mul _))

private def sl2Alg (k : Type) [Field k] : LieAlg k where
  space := sl2Space k
  bracket a b :=
    ((1 + 1) * (a.2.1 * b.1 - a.1 * b.2.1),
     (a.1 * b.2.2 - a.2.2 * b.1,
      -((1 + 1) * (a.2.1 * b.2.2 - a.2.2 * b.2.1))))
  bracket_add_left a b c := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp [sl2Space]; ring)
  bracket_add_right a b c := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp [sl2Space]; ring)
  bracket_smul_left c a b := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp [sl2Space]; ring)
  bracket_smul_right c a b := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp [sl2Space]; ring)
  bracket_self a := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp [sl2Space]; ring)
  jacobi a b c := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp [sl2Space]; ring)

private def v1Space (k : Type) [Field k] : VecSpace k where
  carrier := k × k
  zero := (0, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  smul c a := (c * a.1, c * a.2)
  add_assoc _ _ _ := Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Prod.ext (zero_add _) (zero_add _)
  add_zero _ := Prod.ext (add_zero _) (add_zero _)
  neg_add_cancel _ := Prod.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := Prod.ext (add_comm _ _) (add_comm _ _)
  smul_add _ _ _ := Prod.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := Prod.ext (add_mul _ _ _) (add_mul _ _ _)
  mul_smul _ _ _ := Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_smul _ := Prod.ext (one_mul _) (one_mul _)

private def sl2V1 (k : Type) [Field k] : LieMod (sl2Alg k) where
  space := v1Space k
  act x v := (x.2.1 * v.1 + x.1 * v.2, x.2.2 * v.1 - x.2.1 * v.2)
  act_add_left x y v := by refine Prod.ext ?_ ?_ <;> (dsimp [sl2Alg, sl2Space, v1Space]; ring)
  act_add_right x u v := by refine Prod.ext ?_ ?_ <;> (dsimp [v1Space]; ring)
  act_smul_left c x v := by refine Prod.ext ?_ ?_ <;> (dsimp [sl2Alg, sl2Space, v1Space]; ring)
  act_smul_right c x v := by refine Prod.ext ?_ ?_ <;> (dsimp [v1Space]; ring)
  act_bracket x y v := by refine Prod.ext ?_ ?_ <;> (dsimp [sl2Alg, sl2Space, v1Space]; ring)

private def vermaCoeff {k : Type} [Field k] (lam : k) (n : ℕ) : k :=
  ((n + 1 : ℕ) : k) * (lam - (n : k))

private def vermaWeight {k : Type} [Field k] (lam : k) (n : ℕ) : k :=
  lam - (1 + 1) * (n : k)

private def vermaMod {k : Type} [Field k] (lam : k) : LieMod (sl2Alg k) where
  space := seqVecSpace k
  act x v := fun n =>
    x.2.1 * (vermaWeight lam n * v n) +
    x.1 * (vermaCoeff lam n * v (n + 1)) +
    match n with
    | 0 => 0
    | m + 1 => x.2.2 * v m
  act_add_left x y v := funext fun n => by
    cases n <;> (dsimp [sl2Alg, sl2Space, seqVecSpace]; ring)
  act_add_right x u v := funext fun n => by
    cases n <;> (dsimp [seqVecSpace]; ring)
  act_smul_left c x v := funext fun n => by
    cases n <;> (dsimp [sl2Alg, sl2Space, seqVecSpace]; ring)
  act_smul_right c x v := funext fun n => by
    cases n <;> (dsimp [seqVecSpace]; ring)
  act_bracket x y v := funext fun n => by
    cases n with
    | zero =>
      dsimp [sl2Alg, sl2Space, seqVecSpace, vermaWeight, vermaCoeff]
      push_cast
      ring
    | succ m =>
      cases m with
      | zero =>
        dsimp [sl2Alg, sl2Space, seqVecSpace, vermaWeight, vermaCoeff]
        push_cast
        ring
      | succ r =>
        dsimp [sl2Alg, sl2Space, seqVecSpace, vermaWeight, vermaCoeff]
        push_cast
        ring

private lemma verma_casimir {k : Type} [Field k] (lam : k) (v : (vermaMod lam).space.carrier) :
    let sl2 := sl2Alg k
    let e : sl2.space.carrier := (1, (0, 0))
    let h : sl2.space.carrier := (0, (1, 0))
    let f : sl2.space.carrier := (0, (0, 1))
    (vermaMod lam).space.add
      ((vermaMod lam).space.add ((vermaMod lam).act h ((vermaMod lam).act h v))
        ((vermaMod lam).space.smul (1 + 1) ((vermaMod lam).act h v)))
      ((vermaMod lam).space.smul ((1 + 1) * (1 + 1)) ((vermaMod lam).act f ((vermaMod lam).act e v))) =
      (vermaMod lam).space.smul (lam * (lam + (1 + 1))) v := by
  funext n
  cases n with
  | zero =>
    dsimp [vermaMod, seqVecSpace, vermaWeight, vermaCoeff]
    push_cast
    ring
  | succ m =>
    cases m <;> (dsimp [vermaMod, seqVecSpace, vermaWeight, vermaCoeff]; push_cast; ring)

private theorem part4 {k : Type} [Field k] (h2 : (1 + 1 : k) ≠ 0) :
    ∃ (sl2 : LieAlg k) (V1 : LieMod sl2)
      (M1 Mm1 Mm3 : LieMod sl2)
      (D B A : AugChainComplex k) (S : CentralSplittingData D) (sdr : ChainSDR D B),
      D.V = V1.space ∧ B.V = V1.space ∧
      B.C 0 = M1.space ∧ B.C 1 = Mm3.space ∧
      A.C 0 = Mm1.space ∧ A.C 1 = Mm1.space ∧
      S.chi = 1 + 1 + 1 ∧
      IsExactAug D ∧ IsExactAug B ∧ IsAcyclic A ∧
      (∃ a0 : (A.C 0).carrier, a0 ≠ (A.C 0).zero) ∧
      (∃ b0 : (B.C 0).carrier, B.aug.fn b0 ≠ B.V.zero) ∧
      (∃ b1 : (B.C 1).carrier, (B.d 0).fn b1 ≠ (B.C 0).zero) ∧
      (∀ n x, (sdr.incl.f n).fn ((sdr.proj.f n).fn x) =
        (linComp (linEvalPoly (S.z n) S.b) (linEvalPoly (S.z n) S.q)).fn x) ∧
      (∃ e h f : sl2.space.carrier,
        sl2.bracket h e = sl2.space.smul (1 + 1) e ∧
        sl2.bracket h f = sl2.space.neg (sl2.space.smul (1 + 1) f) ∧
        sl2.bracket e f = h ∧
        (∀ v : M1.space.carrier,
          M1.space.add (M1.space.add (M1.act h (M1.act h v))
            (M1.space.smul (1 + 1) (M1.act h v)))
            (M1.space.smul ((1 + 1) * (1 + 1)) (M1.act f (M1.act e v))) =
            M1.space.smul (1 + 1 + 1) v) ∧
        (∀ v : Mm1.space.carrier,
          Mm1.space.add (Mm1.space.add (Mm1.act h (Mm1.act h v))
            (Mm1.space.smul (1 + 1) (Mm1.act h v)))
            (Mm1.space.smul ((1 + 1) * (1 + 1)) (Mm1.act f (Mm1.act e v))) =
            Mm1.space.neg v) ∧
        (∀ v : Mm3.space.carrier,
          Mm3.space.add (Mm3.space.add (Mm3.act h (Mm3.act h v))
            (Mm3.space.smul (1 + 1) (Mm3.act h v)))
            (Mm3.space.smul ((1 + 1) * (1 + 1)) (Mm3.act f (Mm3.act e v))) =
            Mm3.space.smul (1 + 1 + 1) v)) := by
  let sl2 := sl2Alg k
  let V1 := sl2V1 k
  let M1 := vermaMod (1 : k)
  let Mm1 := vermaMod (-1 : k)
  let Mm3 := vermaMod (-(1 + 1 + 1 : k))
  let h4 : ((1 + 1) * (1 + 1) : k) ≠ 0 := mul_ne_zero h2 h2
  let inv4 : k := ((1 + 1) * (1 + 1))⁻¹
  let B : AugChainComplex k := {
    C := fun n => match n with
      | 0 => M1.space
      | 1 => Mm3.space
      | _ + 2 => zeroVecSpace k
    d := fun n => match n with
      | 0 => {
          fn := fun v m => match m with
            | 0 => 0
            | 1 => 0
            | r + 2 => v r
          map_add := fun a b => funext fun m => by cases m with
            | zero => simp [M1, vermaMod, seqVecSpace]
            | succ m' => cases m' with
              | zero => simp [M1, vermaMod, seqVecSpace]
              | succ r => rfl
          map_smul := fun c a => funext fun m => by cases m with
            | zero => simp [M1, vermaMod, seqVecSpace]
            | succ m' => cases m' with
              | zero => simp [M1, vermaMod, seqVecSpace]
              | succ r => rfl
        }
      | _ + 1 => linZero _ _
    d_sq := fun n x => match n with
      | 0 => funext fun m => by cases m with
        | zero => rfl
        | succ m' => cases m' with
          | zero => rfl
          | succ r => rfl
      | _ + 1 => rfl
    V := V1.space
    aug := {
      fn := fun v => (v 0, v 1)
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
    }
    aug_d := fun _ => rfl
  }
  let A : AugChainComplex k := {
    C := fun n => match n with
      | 0 => Mm1.space
      | 1 => Mm1.space
      | _ + 2 => zeroVecSpace k
    d := fun n => match n with
      | 0 => linId Mm1.space
      | _ + 1 => linZero _ _
    d_sq := fun n _ => match n with
      | 0 => rfl
      | _ + 1 => rfl
    V := zeroVecSpace k
    aug := linZero _ _
    aug_d := fun _ => rfl
  }
  let D : AugChainComplex k := {
    C := fun n => prodVecSpace (B.C n) (A.C n)
    d := fun n => {
      fn := fun x => ((B.d n).fn x.1, (A.d n).fn x.2)
      map_add := fun a b => Prod.ext ((B.d n).map_add a.1 b.1) ((A.d n).map_add a.2 b.2)
      map_smul := fun c a => Prod.ext ((B.d n).map_smul c a.1) ((A.d n).map_smul c a.2)
    }
    d_sq := fun n x => Prod.ext (B.d_sq n x.1) (A.d_sq n x.2)
    V := V1.space
    aug := {
      fn := fun x => B.aug.fn x.1
      map_add := fun a b => B.aug.map_add a.1 b.1
      map_smul := fun c a => B.aug.map_smul c a.1
    }
    aug_d := fun x => B.aug_d x.1
  }
  let zD : ∀ n, LinMap (D.C n) (D.C n) := fun n => {
    fn := fun x => ((B.C n).smul (1 + 1 + 1) x.1, (A.C n).neg x.2)
    map_add := fun a b => Prod.ext ((B.C n).smul_add _ a.1 b.1) (vec_neg_add (A.C n) a.2 b.2)
    map_smul := fun c a => Prod.ext
      (((B.C n).mul_smul (1 + 1 + 1) c a.1).symm.trans
        ((congrArg (fun r => (B.C n).smul r a.1) (mul_comm (1 + 1 + 1) c)).trans
          ((B.C n).mul_smul c (1 + 1 + 1) a.1)))
      (vec_smul_neg (A.C n) c a.2).symm
  }
  have h4eq : (1 + 1 + 1 : k) + 1 = (1 + 1) * (1 + 1) := by ring
  have hpiD : ∀ n (x : (D.C n).carrier),
      (linComp (linEvalPoly (zD n) [inv4]) (linEvalPoly (zD n) [1, 1])).fn x = (x.1, (A.C n).zero) := by
    intro n x
    apply Prod.ext
    · change (B.C n).add
        ((B.C n).smul inv4 ((B.C n).add ((B.C n).smul 1 x.1)
          ((B.C n).smul (1 + 1 + 1) ((B.C n).add ((B.C n).smul 1 x.1) ((B.C n).smul (1 + 1 + 1) (B.C n).zero)))))
        ((B.C n).smul (1 + 1 + 1) (B.C n).zero) = x.1
      rw [vec_smul_zero, (B.C n).add_zero, (B.C n).add_zero, (B.C n).one_smul]
      have h12 : (B.C n).add x.1 ((B.C n).smul (1 + 1 + 1) x.1) =
          (B.C n).smul ((1 + 1) * (1 + 1)) x.1 := by
        have h := ((B.C n).add_smul 1 (1 + 1 + 1) x.1).symm
        rw [(B.C n).one_smul, add_comm 1 (1 + 1 + 1), h4eq] at h
        exact h
      rw [h12, ← (B.C n).mul_smul, inv_mul_cancel₀ h4, (B.C n).one_smul]
    · change (A.C n).add
        ((A.C n).smul inv4 ((A.C n).add ((A.C n).smul 1 x.2)
          ((A.C n).neg ((A.C n).add ((A.C n).smul 1 x.2) ((A.C n).neg (A.C n).zero)))))
        ((A.C n).neg (A.C n).zero) = (A.C n).zero
      rw [vec_neg_zero, (A.C n).add_zero, (A.C n).add_zero, (A.C n).one_smul,
          vec_add_neg_cancel, vec_smul_zero]
  let S : CentralSplittingData D := {
    z := zD
    comm_d := fun n x => Prod.ext
      ((B.d n).map_smul (1 + 1 + 1) x.1).symm (linMap_map_neg (A.d n) x.2).symm
    chi := 1 + 1 + 1
    comm_aug := fun x => B.aug.map_smul (1 + 1 + 1) x.1
    m := 1
    hm := le_refl 1
    q := [1, 1]
    a := [-inv4]
    b := [inv4]
    annihil := fun n x => by
      apply Prod.ext
      · change (B.C n).add
          ((B.C n).smul (1 + 1 + 1) ((B.C n).add ((B.C n).smul 1 x.1)
            ((B.C n).smul (1 + 1 + 1) ((B.C n).add ((B.C n).smul 1 x.1) ((B.C n).smul (1 + 1 + 1) (B.C n).zero)))))
          ((B.C n).neg ((B.C n).smul (1 + 1 + 1) ((B.C n).add ((B.C n).smul 1 x.1)
            ((B.C n).smul (1 + 1 + 1) ((B.C n).add ((B.C n).smul 1 x.1) ((B.C n).smul (1 + 1 + 1) (B.C n).zero)))))) =
          (B.C n).zero
        exact vec_add_neg_cancel (B.C n) _
      · change (A.C n).add
          ((A.C n).neg ((A.C n).add ((A.C n).smul 1 x.2)
            ((A.C n).neg ((A.C n).add ((A.C n).smul 1 x.2) ((A.C n).neg (A.C n).zero)))))
          ((A.C n).neg ((A.C n).smul (1 + 1 + 1) ((A.C n).add ((A.C n).smul 1 x.2)
            ((A.C n).neg ((A.C n).add ((A.C n).smul 1 x.2) ((A.C n).neg (A.C n).zero)))))) =
          (A.C n).zero
        rw [vec_neg_zero, (A.C n).add_zero, (A.C n).one_smul, vec_add_neg_cancel,
            vec_neg_zero, vec_smul_zero, vec_neg_zero, (A.C n).add_zero]
    bezout := fun n x => by
      have h1 := hpiD n x
      have hrho : (linComp (linEvalPoly (zD n) [-inv4])
          (linPow (linSub (zD n) (linSmul (1 + 1 + 1) (linId (D.C n)))) 1)).fn x =
          ((B.C n).zero, x.2) := by
        apply Prod.ext
        · change (B.C n).add
            ((B.C n).smul (-inv4) ((B.C n).add ((B.C n).smul (1 + 1 + 1) x.1)
              ((B.C n).neg ((B.C n).smul (1 + 1 + 1) x.1))))
            ((B.C n).smul (1 + 1 + 1) (B.C n).zero) = (B.C n).zero
          rw [vec_add_neg_cancel, vec_smul_zero, vec_smul_zero, (B.C n).add_zero]
        · change (A.C n).add
            ((A.C n).smul (-inv4) ((A.C n).add ((A.C n).neg x.2)
              ((A.C n).neg ((A.C n).smul (1 + 1 + 1) x.2))))
            ((A.C n).neg (A.C n).zero) = x.2
          rw [vec_neg_zero, (A.C n).add_zero, ← vec_neg_add]
          have h12 : (A.C n).add x.2 ((A.C n).smul (1 + 1 + 1) x.2) =
              (A.C n).smul ((1 + 1) * (1 + 1)) x.2 := by
            have h := ((A.C n).add_smul 1 (1 + 1 + 1) x.2).symm
            rw [(A.C n).one_smul, add_comm 1 (1 + 1 + 1), h4eq] at h
            exact h
          rw [h12, vec_smul_neg, ← (A.C n).mul_smul, neg_mul, inv_mul_cancel₀ h4]
          have hneg1 : ∀ u, (A.C n).smul (-1) u = (A.C n).neg u := fun u => by
            apply vec_add_left_cancel (A.C n) (a := u)
            have h := ((A.C n).add_smul 1 (-1) u).symm
            rw [(A.C n).one_smul, add_neg_cancel, vec_zero_smul] at h
            rw [h, vec_add_neg_cancel]
          rw [hneg1, vec_neg_neg]
      change (D.C n).add
        ((linComp (linEvalPoly (zD n) [-inv4])
          (linPow (linSub (zD n) (linSmul (1 + 1 + 1) (linId (D.C n)))) 1)).fn x)
        ((linComp (linEvalPoly (zD n) [inv4]) (linEvalPoly (zD n) [1, 1])).fn x) = x
      rw [hrho, h1]
      exact Prod.ext ((B.C n).zero_add x.1) ((A.C n).add_zero x.2)
  }
  let sdr : ChainSDR D B := {
    incl := {
      f := fun n => {
        fn := fun b => (b, (A.C n).zero)
        map_add := fun a b => Prod.ext rfl ((A.C n).add_zero _).symm
        map_smul := fun c a => Prod.ext rfl (vec_smul_zero (A.C n) c).symm
      }
      comm_d := fun n x => Prod.ext rfl (linMap_map_zero (A.d n)).symm
      fV := linId V1.space
      comm_aug := fun _ => rfl
    }
    proj := {
      f := fun n => {
        fn := fun x => x.1
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl
      }
      comm_d := fun _ _ => rfl
      fV := linId V1.space
      comm_aug := fun _ => rfl
    }
    h := fun n => match n with
      | 0 => {
          fn := fun x => ((B.C 1).zero, x.2)
          map_add := fun a b => Prod.ext ((B.C 1).add_zero _).symm rfl
          map_smul := fun c a => Prod.ext (vec_smul_zero (B.C 1) c).symm rfl
        }
      | _ + 1 => linZero _ _
    proj_incl := fun _ _ => rfl
    homotopy_zero := fun x => Prod.ext
      ((vec_add_neg_cancel (B.C 0) x.1).trans (linMap_map_zero (B.d 0)).symm)
      (by change (A.C 0).add x.2 ((A.C 0).neg (A.C 0).zero) = x.2
          rw [vec_neg_zero, (A.C 0).add_zero])
    homotopy_succ := fun n x => match n with
      | 0 => Prod.ext
          (by change (B.C 1).add x.1 ((B.C 1).neg x.1) = (B.C 1).add (B.C 1).zero (B.C 1).zero
              rw [vec_add_neg_cancel, (B.C 1).add_zero])
          (by change (A.C 1).add x.2 ((A.C 1).neg (A.C 1).zero) = (A.C 1).add (A.C 1).zero x.2
              rw [vec_neg_zero, (A.C 1).add_zero, (A.C 1).zero_add])
      | _ + 1 => Prod.ext rfl rfl
    h_incl := fun n x => match n with
      | 0 => rfl
      | _ + 1 => rfl
    proj_h := fun n x => match n with
      | 0 => rfl
      | _ + 1 => rfl
  }
  have hB_exact : IsExactAug B := by
    refine ⟨?_, ?_, ?_⟩
    · intro v
      refine ⟨fun n => match n with | 0 => v.1 | 1 => v.2 | _ + 2 => 0, rfl⟩
    · intro x hx
      have hx0 : x 0 = 0 := congrArg Prod.fst hx
      have hx1 : x 1 = 0 := congrArg Prod.snd hx
      refine ⟨fun r => x (r + 2), funext fun m => ?_⟩
      cases m with
      | zero => exact hx0.symm
      | succ m' => cases m' with
        | zero => exact hx1.symm
        | succ r => rfl
    · intro n x hx
      cases n with
      | zero =>
        refine ⟨(), funext fun r => ?_⟩
        exact (congrFun hx (r + 2)).symm
      | succ m => exact ⟨(), rfl⟩
  have hA_acyc : IsAcyclic A := by
    refine ⟨fun x => ⟨x, rfl⟩, fun n x hx => ?_⟩
    cases n with
    | zero => exact ⟨(), hx.symm⟩
    | succ m => exact ⟨(), rfl⟩
  have hD_exact : IsExactAug D := by
    refine ⟨?_, ?_, ?_⟩
    · intro v
      rcases hB_exact.1 v with ⟨b, hb⟩
      exact ⟨(b, (A.C 0).zero), hb⟩
    · intro x hx
      rcases hB_exact.2.1 x.1 hx with ⟨b, hb⟩
      exact ⟨(b, x.2), Prod.ext hb rfl⟩
    · intro n x hx
      rcases hB_exact.2.2 n x.1 (congrArg Prod.fst hx) with ⟨b, hb⟩
      rcases hA_acyc.2 n x.2 (congrArg Prod.snd hx) with ⟨a, ha⟩
      exact ⟨(b, a), Prod.ext hb ha⟩
  refine ⟨sl2, V1, M1, Mm1, Mm3, D, B, A, S, sdr,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hD_exact, hB_exact, hA_acyc, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0)⟩
  · refine ⟨fun _ => 1, fun h => one_ne_zero (congrArg Prod.fst h)⟩
  · refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 2)⟩
  · intro n x; exact (hpiD n x).symm
  · refine ⟨(1, (0, 0)), (0, (1, 0)), (0, (0, 1)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [sl2, sl2Alg, sl2Space]
    · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [sl2, sl2Alg, sl2Space]
    · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [sl2, sl2Alg, sl2Space]
    · intro v
      have h := verma_casimir (1 : k) v
      have h1 : (1 : k) * (1 + (1 + 1)) = 1 + 1 + 1 := by rw [one_mul, add_assoc]
      rw [h1] at h
      exact h
    · intro v
      have h := verma_casimir (-1 : k) v
      have h1 : (-1 : k) * (-1 + (1 + 1)) = -1 := by
        rw [← add_assoc, neg_add_cancel, zero_add, mul_one]
      rw [h1] at h
      refine h.trans (funext fun n => ?_)
      simp [Mm1, vermaMod, seqVecSpace]
    · intro v
      have h := verma_casimir (-(1 + 1 + 1 : k)) v
      have h1 : (-(1 + 1 + 1 : k)) * (-(1 + 1 + 1 : k) + (1 + 1)) = 1 + 1 + 1 := by
        have h2' : -(1 + 1 + 1 : k) + (1 + 1) = -1 := by
          simp only [neg_add]
          calc -(1 : k) + -1 + -1 + (1 + 1)
              = -(1 : k) + (-1 + 1) + (-1 + 1) := by ac_rfl
            _ = -1 := by rw [neg_add_cancel, add_zero, add_zero]
        rw [h2', mul_neg, mul_one, neg_neg]
      rw [h1] at h
      exact h

end MO487159Proof

theorem OMA.solution : type_of% @OMA.S_mo_487159.main :=
  ⟨fun C S => MO487159Proof.part1 C S,
   fun g M x y m => MO487159Proof.part2 g M x y m,
   fun P Q L => MO487159Proof.part3 P Q L,
   fun h2 => MO487159Proof.part4 h2⟩
