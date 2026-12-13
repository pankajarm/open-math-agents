import OMAStatements.S_mo_233860
import Mathlib
-- Credit: @pankajarm

namespace OMA.X224W4D
open OMA.S_mo_233860

instance kAdd (k : OMA.S_mo_233860.CommRing) : Add k.carrier := ⟨k.add⟩
instance kZero (k : OMA.S_mo_233860.CommRing) : Zero k.carrier := ⟨k.zero⟩
instance kNeg (k : OMA.S_mo_233860.CommRing) : Neg k.carrier := ⟨k.neg⟩
instance kMul (k : OMA.S_mo_233860.CommRing) : Mul k.carrier := ⟨k.mul⟩
instance kOne (k : OMA.S_mo_233860.CommRing) : One k.carrier := ⟨k.one⟩
instance kNatCast (k : OMA.S_mo_233860.CommRing) : NatCast k.carrier := ⟨natCast k⟩
instance kIntCast (k : OMA.S_mo_233860.CommRing) : IntCast k.carrier := ⟨intCast k⟩

instance crInst (k : OMA.S_mo_233860.CommRing) : _root_.CommRing k.carrier where
  add_assoc := k.add_assoc
  zero_add := k.zero_add
  add_zero a := by
    show k.add a k.zero = a
    rw [k.add_comm]; exact k.zero_add a
  add_comm := k.add_comm
  neg_add_cancel := k.add_left_neg
  mul_assoc := k.mul_assoc
  one_mul := k.one_mul
  mul_one a := by
    show k.mul a k.one = a
    rw [k.mul_comm]; exact k.one_mul a
  left_distrib := k.left_distrib
  right_distrib a b c := by
    show k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c)
    rw [k.mul_comm, k.left_distrib, k.mul_comm c, k.mul_comm c]
  zero_mul a := by
    show k.mul k.zero a = k.zero
    have h0 : k.add (k.mul k.zero a) (k.mul k.zero a) = k.mul k.zero a := by
      rw [k.mul_comm, ← k.left_distrib, k.zero_add, k.mul_comm]
    have h1 := congrArg (fun z => k.add (k.neg (k.mul k.zero a)) z) h0
    rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h1
    exact h1
  mul_zero a := by
    show k.mul a k.zero = k.zero
    rw [k.mul_comm]
    have h0 : k.add (k.mul k.zero a) (k.mul k.zero a) = k.mul k.zero a := by
      rw [k.mul_comm, ← k.left_distrib, k.zero_add, k.mul_comm]
    have h1 := congrArg (fun z => k.add (k.neg (k.mul k.zero a)) z) h0
    rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h1
    exact h1
  mul_comm := k.mul_comm
  natCast_zero := rfl
  natCast_succ _ := rfl
  intCast_ofNat _ := rfl
  intCast_negSucc _ := rfl
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  sub_eq_add_neg _ _ := rfl

section basic
variable (k : OMA.S_mo_233860.CommRing)
theorem k_add (a b : k.carrier) : k.add a b = a + b := rfl
theorem k_mul (a b : k.carrier) : k.mul a b = a * b := rfl
theorem k_neg (a : k.carrier) : k.neg a = -a := rfl
theorem k_zero : k.zero = 0 := rfl
theorem k_one : k.one = 1 := rfl
theorem k_natCast (n : ℕ) : natCast k n = (n : k.carrier) := rfl
theorem k_intCast (n : ℤ) : intCast k n = (n : k.carrier) := rfl
end basic

theorem part1a (k : OMA.S_mo_233860.CommRing) (A : AssocAlg k) (φ : LieLinearForm (commutatorLie A)) :
    IsCE1Cocycle (commutatorLie A) φ ↔
      ∀ a b : A.carrier, φ.toFun (A.mul a b) = φ.toFun (A.mul b a) := by
  have hadd : ∀ x y, φ.toFun (A.add x y) = φ.toFun x + φ.toFun y := φ.map_add
  have hzero : φ.toFun A.zero = 0 := by
    have := hadd A.zero A.zero
    rw [A.zero_add] at this
    linear_combination -this
  have hneg : ∀ x, φ.toFun (A.neg x) = -φ.toFun x := by
    intro x
    have := hadd (A.neg x) x
    rw [A.add_left_neg, hzero] at this
    linear_combination -this
  have hbr : ∀ a b, φ.toFun ((commutatorLie A).bracket a b) =
      φ.toFun (A.mul a b) - φ.toFun (A.mul b a) := by
    intro a b
    show φ.toFun (A.add (A.mul a b) (A.neg (A.mul b a))) = _
    rw [hadd, hneg]; ring
  constructor
  · intro h a b
    have := (hbr a b).symm.trans (h a b)
    exact sub_eq_zero.mp this
  · intro h a b
    exact (hbr a b).trans (by rw [h a b, sub_self]; rfl)

section lie
variable {k : OMA.S_mo_233860.CommRing} (g : LieAlg k)

theorem lam_zero (lam : LieLinearForm g) : lam.toFun g.zero = 0 := by
  have := lam.map_add g.zero g.zero
  rw [g.zero_add] at this
  have h : lam.toFun g.zero = lam.toFun g.zero + lam.toFun g.zero := this
  linear_combination -h

theorem lam_anti (lam : LieLinearForm g) (u v : g.carrier) :
    lam.toFun (g.bracket u v) = -lam.toFun (g.bracket v u) := by
  have h := congrArg lam.toFun (g.bracket_self (g.add u v))
  rw [g.bracket_add_left, g.bracket_add_right, g.bracket_add_right, g.bracket_self,
    g.bracket_self, lam_zero] at h
  have e : ∀ x y, lam.toFun (g.add x y) = lam.toFun x + lam.toFun y := lam.map_add
  rw [e, e, e, lam_zero] at h
  linear_combination h

theorem om_anti (ω : CE2Cocycle g) (u v : g.carrier) : ω.toFun u v = -ω.toFun v u := by
  have h := ω.alt (g.add u v)
  rw [ω.map_add_left, ω.map_add_right, ω.map_add_right, ω.alt, ω.alt] at h
  have h' : (0 + ω.toFun u v) + (ω.toFun v u + 0) = 0 := h
  linear_combination h'

def cobd (lam : LieLinearForm g) : CE2Cocycle g where
  toFun x y := lam.toFun (g.bracket x y)
  map_add_left x y z := by rw [g.bracket_add_left]; exact lam.map_add _ _
  map_add_right x y z := by rw [g.bracket_add_right]; exact lam.map_add _ _
  map_smul_left r x y := by rw [g.bracket_smul_left]; exact lam.map_smul _ _
  map_smul_right r x y := by rw [g.bracket_smul_right]; exact lam.map_smul _ _
  alt x := by rw [g.bracket_self, lam_zero]; rfl
  cocycle x y z := by
    have e : ∀ x y, lam.toFun (g.add x y) = lam.toFun x + lam.toFun y := lam.map_add
    have hj := congrArg lam.toFun (g.jacobi x y z)
    rw [e, e, lam_zero] at hj
    show lam.toFun (g.bracket (g.bracket x y) z) + lam.toFun (g.bracket (g.bracket y z) x) +
      lam.toFun (g.bracket (g.bracket z x) y) = 0
    rw [lam_anti g lam (g.bracket x y), lam_anti g lam (g.bracket y z),
      lam_anti g lam (g.bracket z x)]
    linear_combination -hj

def centExt (ω : CE2Cocycle g) : LieAlg k where
  carrier := g.carrier × k.carrier
  zero := (g.zero, 0)
  add p q := (g.add p.1 q.1, p.2 + q.2)
  neg p := (g.neg p.1, -p.2)
  smul r p := (g.smul r p.1, r * p.2)
  bracket p q := (g.bracket p.1 q.1, ω.toFun p.1 q.1)
  add_assoc a b c := Prod.ext (g.add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := Prod.ext (g.zero_add _) (zero_add _)
  add_comm a b := Prod.ext (g.add_comm _ _) (add_comm _ _)
  add_left_neg a := Prod.ext (g.add_left_neg _) (neg_add_cancel _)
  one_smul a := Prod.ext (g.one_smul _) (one_mul _)
  mul_smul r s a := Prod.ext (g.mul_smul _ _ _) (mul_assoc _ _ _)
  smul_add r a b := Prod.ext (g.smul_add _ _ _) (mul_add _ _ _)
  add_smul r s a := Prod.ext (g.add_smul _ _ _) (add_mul _ _ _)
  bracket_add_left a b c := Prod.ext (g.bracket_add_left _ _ _) (ω.map_add_left _ _ _)
  bracket_add_right a b c := Prod.ext (g.bracket_add_right _ _ _) (ω.map_add_right _ _ _)
  bracket_smul_left r a b := Prod.ext (g.bracket_smul_left _ _ _) (ω.map_smul_left _ _ _)
  bracket_smul_right r a b := Prod.ext (g.bracket_smul_right _ _ _) (ω.map_smul_right _ _ _)
  bracket_self a := Prod.ext (g.bracket_self _) (ω.alt _)
  jacobi a b c := by
    refine Prod.ext (g.jacobi _ _ _) ?_
    show ω.toFun a.1 (g.bracket b.1 c.1) + ω.toFun b.1 (g.bracket c.1 a.1) +
      ω.toFun c.1 (g.bracket a.1 b.1) = 0
    have h : ω.toFun (g.bracket a.1 b.1) c.1 + ω.toFun (g.bracket b.1 c.1) a.1 +
      ω.toFun (g.bracket c.1 a.1) b.1 = 0 := ω.cocycle _ _ _
    rw [om_anti g ω (g.bracket a.1 b.1), om_anti g ω (g.bracket b.1 c.1),
      om_anti g ω (g.bracket c.1 a.1)] at h
    linear_combination -h

end lie

theorem part1bc :
    (∀ (k : OMA.S_mo_233860.CommRing) (g : LieAlg k) (lam : LieLinearForm g),
      ∃ ω : CE2Cocycle g, (∀ x y, ω.toFun x y = lam.toFun (g.bracket x y)) ∧ IsCE2Coboundary g ω) ∧
    (∀ (k : OMA.S_mo_233860.CommRing) (g : LieAlg k) (ω : CE2Cocycle g),
      ∃ (ext : LieAlg k) (h : ext.carrier = (g.carrier × k.carrier)),
        ∀ (x y : g.carrier) (c d : k.carrier),
          Eq.mp h (ext.bracket (Eq.mpr h (x, c)) (Eq.mpr h (y, d))) = (g.bracket x y, ω.toFun x y)) :=
  ⟨fun _ g lam => ⟨cobd g lam, fun _ _ => rfl, ⟨lam, fun _ _ => rfl⟩⟩,
   fun _ g ω => ⟨centExt g ω, rfl, fun _ _ _ _ => rfl⟩⟩

section alg
variable {k : OMA.S_mo_233860.CommRing} (A : AssocAlg k)

instance aAdd : Add A.carrier := ⟨A.add⟩
instance aZero : Zero A.carrier := ⟨A.zero⟩
instance aNeg : Neg A.carrier := ⟨A.neg⟩
instance aMul : Mul A.carrier := ⟨A.mul⟩
instance aOne : One A.carrier := ⟨A.one⟩
instance aNatCast : NatCast A.carrier := ⟨Nat.unaryCast⟩
instance aIntCast : IntCast A.carrier := ⟨Int.castDef⟩

theorem a_mul_zero_aux (a : A.carrier) : A.mul A.zero a = A.zero := by
  have h0 : A.add (A.mul A.zero a) (A.mul A.zero a) = A.mul A.zero a := by
    rw [← A.right_distrib, A.zero_add]
  have h1 := congrArg (fun z => A.add (A.neg (A.mul A.zero a)) z) h0
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h1
  exact h1

theorem a_zero_mul_aux (a : A.carrier) : A.mul a A.zero = A.zero := by
  have h0 : A.add (A.mul a A.zero) (A.mul a A.zero) = A.mul a A.zero := by
    rw [← A.left_distrib, A.zero_add]
  have h1 := congrArg (fun z => A.add (A.neg (A.mul a A.zero)) z) h0
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h1
  exact h1

instance aRing : Ring A.carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero a := by
    show A.add a A.zero = a
    rw [A.add_comm]; exact A.zero_add a
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  mul_assoc := A.mul_assoc
  one_mul := A.one_mul
  mul_one := A.mul_one
  left_distrib := A.left_distrib
  right_distrib := A.right_distrib
  zero_mul := a_mul_zero_aux A
  mul_zero := a_zero_mul_aux A
  natCast_zero := rfl
  natCast_succ _ := rfl
  intCast_ofNat _ := rfl
  intCast_negSucc _ := rfl
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  sub_eq_add_neg _ _ := rfl

theorem algPow_eq (a : A.carrier) (n : ℕ) : algPow A a n = a ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => show A.mul (algPow A a n) a = _; rw [ih, pow_succ]; rfl

theorem smul_zero' (w : A.carrier) : A.smul k.zero w = 0 := by
  have h0 : A.add (A.smul k.zero w) (A.smul k.zero w) = A.smul k.zero w := by
    rw [← A.add_smul, k.zero_add]
  have h1 := congrArg (fun z => A.add (A.neg (A.smul k.zero w)) z) h0
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h1
  exact h1

theorem smul_natCast (n : ℕ) (w : A.carrier) : A.smul (natCast k n) w = (n : A.carrier) * w := by
  induction n with
  | zero => show A.smul k.zero w = _; rw [smul_zero', Nat.cast_zero, zero_mul]
  | succ n ih =>
    show A.smul (k.add (natCast k n) k.one) w = _
    rw [A.add_smul, ih, A.one_smul, Nat.cast_succ, add_mul, one_mul]; rfl

end alg

theorem part2 (k : CharZeroBase) (A : AssocAlg k.toCommRing) (x d : A.carrier)
    (hxd : A.add (A.mul d x) (A.neg (A.mul x d)) = A.one) :
      (∀ m n : Nat,
        A.add (A.mul d (A.mul (algPow A x (m + 1)) (algPow A d n)))
              (A.neg (A.mul (A.mul (algPow A x (m + 1)) (algPow A d n)) d)) =
        A.smul (natCast k.toCommRing (m + 1)) (A.mul (algPow A x m) (algPow A d n))) ∧
      (∀ (φ : LieLinearForm (commutatorLie A)),
        IsCE1Cocycle (commutatorLie A) φ →
        ∀ a : A.carrier, WeylSubalg A x d a → φ.toFun a = k.zero) := by
  have hc : d * x - x * d = 1 := hxd
  have key : ∀ m : ℕ, d * x ^ (m + 1) - x ^ (m + 1) * d = ((m + 1 : ℕ) : A.carrier) * x ^ m := by
    intro m
    induction m with
    | zero => simp only [zero_add, pow_one, pow_zero, Nat.cast_one, mul_one]; exact hc
    | succ m ih =>
      have e1 : d * x ^ (m + 1 + 1) - x ^ (m + 1 + 1) * d =
          (d * x ^ (m + 1) - x ^ (m + 1) * d) * x + x ^ (m + 1) * (d * x - x * d) := by
        rw [pow_succ x (m + 1)]; noncomm_ring
      rw [e1, ih, hc, pow_succ x m]
      push_cast
      noncomm_ring
  have mono : ∀ m n : ℕ, A.add (A.mul d (A.mul (algPow A x (m + 1)) (algPow A d n)))
              (A.neg (A.mul (A.mul (algPow A x (m + 1)) (algPow A d n)) d)) =
        A.smul (natCast k.toCommRing (m + 1)) (A.mul (algPow A x m) (algPow A d n)) := by
    intro m n
    rw [smul_natCast, algPow_eq, algPow_eq, algPow_eq]
    show d * (x ^ (m + 1) * d ^ n) - x ^ (m + 1) * d ^ n * d =
      (((m + 1 : ℕ)) : A.carrier) * (x ^ m * d ^ n)
    have e : d * (x ^ (m + 1) * d ^ n) - x ^ (m + 1) * d ^ n * d =
        (d * x ^ (m + 1) - x ^ (m + 1) * d) * d ^ n := by
      have hdd : d ^ n * d = d * d ^ n := (pow_succ d n).symm.trans (pow_succ' d n)
      rw [mul_assoc (x ^ (m + 1)) (d ^ n) d, hdd]; noncomm_ring
    rw [e, key, mul_assoc]
  refine ⟨mono, ?_⟩
  intro φ hφ a ha
  have hadd : ∀ x y, φ.toFun (A.add x y) = φ.toFun x + φ.toFun y := φ.map_add
  have hsmul : ∀ r x, φ.toFun (A.smul r x) = r * φ.toFun x := φ.map_smul
  induction ha with
  | mono m n =>
    have h1 := hφ d (A.mul (algPow A x (m + 1)) (algPow A d n))
    have h2 : φ.toFun (A.add (A.mul d (A.mul (algPow A x (m + 1)) (algPow A d n)))
              (A.neg (A.mul (A.mul (algPow A x (m + 1)) (algPow A d n)) d))) = 0 := h1
    rw [mono, hsmul] at h2
    obtain ⟨u, hu⟩ := k.invNat (m + 1) (by omega)
    have hu' : (natCast k.toCommRing (m + 1)) * u = 1 := hu
    calc φ.toFun (A.mul (algPow A x m) (algPow A d n))
        = (natCast k.toCommRing (m + 1) * u) * φ.toFun (A.mul (algPow A x m) (algPow A d n)) := by
          rw [hu', one_mul]
      _ = u * (natCast k.toCommRing (m + 1) * φ.toFun (A.mul (algPow A x m) (algPow A d n))) := by
          ring
      _ = 0 := by rw [h2, mul_zero]
  | add _ _ iha ihb =>
    rw [hadd, iha, ihb]; exact add_zero _
  | smul r _ ih =>
    rw [hsmul, ih]; exact mul_zero _

section band
variable (k : OMA.S_mo_233860.CommRing)

theorem intSum_range (lo : ℤ) (n : ℕ) (f : ℤ → k.carrier) :
    intSum k lo n f = ∑ i ∈ Finset.range n, f (lo + i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem band_t_tinv : BandOpEq (bandMul (shiftOp k 1) (shiftOp k (-1))) (shiftOp k 0) := by
  intro r c
  simp only [bandMul, shiftOp, intSum_range, k_mul, k_one, k_zero, k_add]
  simp only [Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero, Nat.reduceMul, Nat.reduceAdd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  split_ifs <;> first | omega | simp

theorem band_tinv_t : BandOpEq (bandMul (shiftOp k (-1)) (shiftOp k 1)) (shiftOp k 0) := by
  intro r c
  simp only [bandMul, shiftOp, intSum_range, k_mul, k_one, k_zero, k_add]
  simp only [Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero, Nat.reduceMul, Nat.reduceAdd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  split_ifs <;> first | omega | simp

theorem band_d_t : BandOpEq (bandBracket (derivOp k) (shiftOp k 1)) (shiftOp k 0) := by
  intro r c
  simp only [bandBracket, bandAdd, bandNeg, bandMul, shiftOp, derivOp, intSum_range,
    k_mul, k_one, k_zero, k_add,
    k_neg, k_intCast]
  simp only [Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero, Nat.reduceMul, Nat.reduceAdd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  split_ifs <;> first | omega | (push_cast; ring)

theorem band_D_t : BandOpEq (bandBracket (eulerOp k) (shiftOp k 1)) (shiftOp k 1) := by
  intro r c
  simp only [bandBracket, bandAdd, bandNeg, bandMul, shiftOp, eulerOp, intSum_range,
    k_mul, k_one, k_zero, k_add,
    k_neg, k_intCast]
  simp only [Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero, Nat.reduceMul, Nat.reduceAdd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  split_ifs <;> first | omega | (push_cast; ring)

theorem band_D_tinv : BandOpEq (bandBracket (eulerOp k) (shiftOp k (-1)))
    (bandNeg (shiftOp k (-1))) := by
  intro r c
  simp only [bandBracket, bandAdd, bandNeg, bandMul, shiftOp, eulerOp, intSum_range,
    k_mul, k_one, k_zero, k_add,
    k_neg, k_intCast]
  simp only [Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero, Nat.reduceMul, Nat.reduceAdd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  split_ifs <;> first | omega | (push_cast; ring)

theorem band_t_tinv_br : BandOpEq (bandBracket (shiftOp k 1) (shiftOp k (-1)))
    (bandSmul k.zero (shiftOp k 0)) := by
  intro r c
  simp only [bandBracket, bandAdd, bandNeg, bandMul, bandSmul, shiftOp, intSum_range,
    k_mul, k_one, k_zero, k_add,
    k_neg]
  simp only [Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero, Nat.reduceMul, Nat.reduceAdd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  split_ifs <;> first | omega | simp

theorem kp_t_tinv : kacPetersonCocycle (shiftOp k 1) (shiftOp k (-1)) = k.one := by
  simp only [kacPetersonCocycle, shiftOp, intSum_range,
    k_mul, k_one, k_zero, k_add,
    k_neg]
  simp only [Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero, Nat.reduceMul, Nat.reduceAdd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem kp_self (A : BandOp k) : kacPetersonCocycle A A = k.zero := by
  simp only [kacPetersonCocycle, intSum_range, k_mul, k_add, k_neg, add_neg_cancel,
    Finset.sum_const_zero]
  rfl

theorem kp_skew (A B : BandOp k) :
    kacPetersonCocycle A B = k.neg (kacPetersonCocycle B A) := by
  simp only [kacPetersonCocycle, intSum_range, k_mul, k_add, k_neg]
  rw [Nat.add_comm B.width A.width, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

def Pi (x : ℤ) : k.carrier := if 0 ≤ x then 1 else 0

noncomputable def JJ (M : ℕ) : Finset ℤ := Finset.Ico (-(M : ℤ)) M

theorem intSum_ind (lo : ℤ) (n : ℕ) (f : ℤ → k.carrier) (J : Finset ℤ)
    (hJ : ∀ i : ℕ, i < n → lo + i ∈ J) :
    intSum k lo n f = ∑ s ∈ J, if lo ≤ s ∧ s < lo + n then f s else 0 := by
  rw [intSum_range, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun i _ => lo + i) (fun s _ => (s - lo).toNat) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter]
    exact ⟨hJ i hi, by omega, by omega⟩
  · intro s hs
    rw [Finset.mem_filter] at hs
    rw [Finset.mem_range]
    omega
  · intro i _
    omega
  · intro s hs
    rw [Finset.mem_filter] at hs
    omega
  · intro i _
    rfl

theorem van (A : BandOp k) (r c : ℤ) (h : (A.width : ℤ) < r - c ∨ (A.width : ℤ) < c - r) :
    A.val r c = 0 := A.vanish r c h

theorem mul_val (A B : BandOp k) (M : ℕ) (r c : ℤ)
    (hc : -(M : ℤ) ≤ c - B.width ∧ c + B.width < M) :
    (bandMul A B).val r c = ∑ t ∈ JJ M, A.val r t * B.val t c := by
  show intSum k (c - (B.width : ℤ)) (2 * B.width + 1) (fun s => k.mul (A.val r s) (B.val s c)) = _
  rw [intSum_ind k _ _ _ (JJ M) (fun i hi => by
    rw [JJ, Finset.mem_Ico]; push_cast at hi ⊢; omega)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  split_ifs with h
  · rfl
  · rw [van k B t c (by push_cast at h ⊢; omega), mul_zero]

theorem br_val (A B : BandOp k) (M : ℕ) (r c : ℤ)
    (hc : -(M : ℤ) ≤ c - (A.width + B.width) ∧ c + (A.width + B.width) < M) :
    (bandBracket A B).val r c = ∑ t ∈ JJ M, (A.val r t * B.val t c - B.val r t * A.val t c) := by
  show (bandMul A B).val r c + -(bandMul B A).val r c = _
  rw [mul_val k A B M r c (by omega), mul_val k B A M r c (by omega), ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib]

theorem kp_eq (X Y : BandOp k) (M : ℕ) (hM : X.width + Y.width ≤ M) :
    kacPetersonCocycle X Y = ∑ r ∈ JJ M, ∑ s ∈ JJ M,
      Pi k r * (1 - Pi k s) * (X.val r s * Y.val s r + -(Y.val r s * X.val s r)) := by
  have hJ : ∀ (lo : ℤ) (i : ℕ), 0 ≤ lo + (X.width + Y.width : ℕ) → lo ≤ 0 →
      i < X.width + Y.width → lo + i ∈ JJ M := by
    intro lo i h1 h2 hi
    rw [JJ, Finset.mem_Ico]; push_cast at h1 hi ⊢; omega
  show intSum k 0 (X.width + Y.width) (fun r => intSum k (-((X.width + Y.width : ℕ) : ℤ))
      (X.width + Y.width) (fun s => X.val r s * Y.val s r + -(Y.val r s * X.val s r))) = _
  rw [intSum_ind k _ _ _ (JJ M) (fun i hi => hJ 0 i (by omega) le_rfl hi)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [intSum_ind k _ _ _ (JJ M) (fun i hi => hJ _ i (by omega) (by omega) hi)]
  split_ifs with hr
  · refine Finset.sum_congr rfl (fun s _ => ?_)
    split_ifs with hs
    · simp only [Pi, if_pos hr.1, if_neg (show ¬ (0 ≤ s) by push_cast at hs; omega)]
      ring
    · by_cases h0 : 0 ≤ s
      · simp [Pi, h0]
      · rw [van k X r s (by push_cast at hs hr; omega), van k Y r s (by push_cast at hs hr; omega)]
        ring
  · symm
    refine Finset.sum_eq_zero (fun s _ => ?_)
    by_cases h1 : 0 ≤ r
    · by_cases h0 : 0 ≤ s
      · simp [Pi, h0]
      · rw [van k X r s (by push_cast at hr; omega), van k Y r s (by push_cast at hr; omega)]
        ring
    · simp [Pi, h1]

theorem step2 (X Y Z : BandOp k) (M : ℕ) (hM : X.width + Y.width + Z.width < M) (r s : ℤ) :
    Pi k r * (1 - Pi k s) * ((bandBracket X Y).val r s * Z.val s r +
      -(Z.val r s * (bandBracket X Y).val s r)) =
    ∑ t ∈ JJ M, Pi k r * (1 - Pi k s) * (X.val r t * Y.val t s * Z.val s r -
      Y.val r t * X.val t s * Z.val s r - Z.val r s * X.val s t * Y.val t r +
      Z.val r s * Y.val s t * X.val t r) := by
  by_cases h1 : 0 ≤ r
  · by_cases h2 : s < 0
    · by_cases h3 : r - s ≤ Z.width
      · rw [br_val k X Y M r s (by omega), br_val k X Y M s r (by omega)]
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        ring
      · rw [van k Z s r (by omega), van k Z r s (by omega)]
        simp
    · simp [Pi, show 0 ≤ s by omega]
  · simp [Pi, h1]

noncomputable def S3 (M : ℕ) (f : ℤ → ℤ → ℤ → k.carrier) : k.carrier :=
  ∑ x ∈ JJ M, ∑ y ∈ JJ M, ∑ z ∈ JJ M, f x y z

theorem s12 (M : ℕ) (f : ℤ → ℤ → ℤ → k.carrier) : S3 k M f = S3 k M (fun x y z => f y x z) :=
  Finset.sum_comm

theorem s23 (M : ℕ) (f : ℤ → ℤ → ℤ → k.carrier) : S3 k M f = S3 k M (fun x y z => f x z y) :=
  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem s_add (M : ℕ) (f g : ℤ → ℤ → ℤ → k.carrier) :
    S3 k M f + S3 k M g = S3 k M (fun x y z => f x y z + g x y z) := by
  simp only [S3, ← Finset.sum_add_distrib]

theorem s_zero (M : ℕ) (f : ℤ → ℤ → ℤ → k.carrier) (h : ∀ x y z, f x y z = 0) : S3 k M f = 0 := by
  simp only [S3, h, Finset.sum_const_zero]

theorem s_six (M : ℕ) (f : ℤ → ℤ → ℤ → k.carrier)
    (h : ∀ x y z, f x y z + f y x z + f x z y + f y z x + f z x y + f z y x = 0) :
    6 * S3 k M f = 0 := by
  have e1 := s12 k M f
  have e2 := s23 k M f
  have e3 := s12 k M (fun x y z => f x z y)
  have e4 := s23 k M (fun x y z => f y x z)
  have e5 := s23 k M (fun x y z => f y z x)
  rw [← e2] at e3
  rw [← e1] at e4
  rw [← e3] at e5
  have : 6 * S3 k M f = S3 k M f + S3 k M (fun x y z => f y x z) + S3 k M (fun x y z => f x z y) +
      S3 k M (fun x y z => f z x y) + S3 k M (fun x y z => f y z x) +
      S3 k M (fun x y z => f z y x) := by
    rw [← e1, ← e2, ← e3, ← e4, ← e5]; ring
  rw [this, s_add, s_add, s_add, s_add, s_add]
  apply s_zero
  intro x y z
  linear_combination h x y z

def fT (X Y Z : BandOp k) (r s t : ℤ) : k.carrier :=
  Pi k r * (1 - Pi k s) * (X.val r t * Y.val t s * Z.val s r -
      Y.val r t * X.val t s * Z.val s r - Z.val r s * X.val s t * Y.val t r +
      Z.val r s * Y.val s t * X.val t r)

theorem kp_br (X Y Z : BandOp k) (M : ℕ) (hM : 2 * (X.width + Y.width + Z.width) + 1 = M) :
    kacPetersonCocycle (bandBracket X Y) Z = S3 k M (fun r s t => fT k X Y Z r s t) := by
  rw [kp_eq k _ _ M (by
    show (X.width + Y.width) + (Y.width + X.width) + Z.width ≤ M; omega)]
  exact Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ =>
    step2 k X Y Z M (by omega) r s))

end band

theorem kp_jacobi (k : CharZeroBase) (A B C : BandOp k.toCommRing) :
    k.add (k.add (kacPetersonCocycle (bandBracket A B) C)
                 (kacPetersonCocycle (bandBracket B C) A))
          (kacPetersonCocycle (bandBracket C A) B) = k.zero := by
  show kacPetersonCocycle (bandBracket A B) C + kacPetersonCocycle (bandBracket B C) A +
    kacPetersonCocycle (bandBracket C A) B = (0 : k.toCommRing.carrier)
  rw [kp_br k.toCommRing A B C (2 * (A.width + B.width + C.width) + 1) (by omega), kp_br k.toCommRing B C A (2 * (A.width + B.width + C.width) + 1) (by omega), kp_br k.toCommRing C A B (2 * (A.width + B.width + C.width) + 1) (by omega),
    s_add, s_add]
  have six := s_six k.toCommRing (2 * (A.width + B.width + C.width) + 1) (fun r s t => fT k.toCommRing A B C r s t + fT k.toCommRing B C A r s t + fT k.toCommRing C A B r s t)
    (fun x y z => by simp only [fT]; ring)
  obtain ⟨u, hu⟩ := k.invNat 6 (by norm_num)
  have hu' : (6 : k.toCommRing.carrier) * u = 1 := by
    have h := hu
    rw [k_mul, k_natCast] at h
    exact_mod_cast h
  calc _ = u * (6 * S3 k.toCommRing (2 * (A.width + B.width + C.width) + 1) (fun r s t => fT k.toCommRing A B C r s t + fT k.toCommRing B C A r s t + fT k.toCommRing C A B r s t)) := by
        rw [← mul_assoc, mul_comm u, hu', one_mul]
    _ = 0 := by rw [six, mul_zero]


theorem no_cobd (k : CharZeroBase) (lam : BandOp k.toCommRing → k.carrier)
    (hl : ∀ X Y, BandOpEq X Y → lam X = lam Y)
    (ha : ∀ X Y, lam (bandAdd X Y) = k.add (lam X) (lam Y)) :
    ¬ (∀ X Y, kacPetersonCocycle X Y = lam (bandBracket X Y)) := by
  intro h
  have h1 := h (shiftOp k.toCommRing 1) (shiftOp k.toCommRing (-1))
  rw [kp_t_tinv, hl _ _ (band_t_tinv_br _)] at h1
  have hzz := ha (bandSmul k.zero (shiftOp k.toCommRing 0)) (bandSmul k.zero (shiftOp k.toCommRing 0))
  rw [hl _ (bandSmul k.zero (shiftOp k.toCommRing 0)) (fun r c => by
    show (0 : k.toCommRing.carrier) * _ + 0 * _ = 0 * _
    ring)] at hzz
  have hz : lam (bandSmul k.zero (shiftOp k.toCommRing 0)) = (0 : k.toCommRing.carrier) := by
    have h' : lam (bandSmul k.zero (shiftOp k.toCommRing 0)) =
      lam (bandSmul k.zero (shiftOp k.toCommRing 0)) + lam (bandSmul k.zero (shiftOp k.toCommRing 0)) :=
      hzz
    linear_combination -h'
  rw [hz] at h1
  exact k.one_ne_zero h1

end OMA.X224W4D

open OMA.X224W4D in
theorem OMA.solution : type_of% @OMA.S_mo_233860.main :=
  ⟨fun k A φ => part1a k A φ, part1bc.1, part1bc.2,
   fun k A x d hxd => part2 k A x d hxd,
   fun k => ⟨band_t_tinv _, band_tinv_t _, band_d_t _, band_D_t _, band_D_tinv _,
     fun A B => ⟨kp_self _ A, kp_skew _ A B⟩,
     fun A B C => kp_jacobi k A B C,
     ⟨band_t_tinv_br _, kp_t_tinv _, fun lam hl ha => no_cobd k lam hl ha⟩⟩⟩
