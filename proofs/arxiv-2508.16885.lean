import OMAStatements.S_arxiv_2508_16885
import Mathlib

namespace OMA.W286H2508

open Polynomial

def F9 : Type := ZMod 3 × ZMod 3

instance : DecidableEq F9 := inferInstanceAs (DecidableEq (ZMod 3 × ZMod 3))
instance : Fintype F9 := inferInstanceAs (Fintype (ZMod 3 × ZMod 3))

def add9 (x y : F9) : F9 := ((x : ZMod 3 × ZMod 3).1 + (y : ZMod 3 × ZMod 3).1,
  (x : ZMod 3 × ZMod 3).2 + (y : ZMod 3 × ZMod 3).2)
def neg9 (x : F9) : F9 := (-(x : ZMod 3 × ZMod 3).1, -(x : ZMod 3 × ZMod 3).2)
def mul9 (x y : F9) : F9 :=
  ((x : ZMod 3 × ZMod 3).1 * (y : ZMod 3 × ZMod 3).1 -
      (x : ZMod 3 × ZMod 3).2 * (y : ZMod 3 × ZMod 3).2,
    (x : ZMod 3 × ZMod 3).1 * (y : ZMod 3 × ZMod 3).2 +
      (x : ZMod 3 × ZMod 3).2 * (y : ZMod 3 × ZMod 3).1)
def zero9 : F9 := ((0 : ZMod 3), (0 : ZMod 3))
def one9 : F9 := ((1 : ZMod 3), (0 : ZMod 3))

theorem ext9 {x y : F9} (h1 : (x : ZMod 3 × ZMod 3).1 = (y : ZMod 3 × ZMod 3).1)
    (h2 : (x : ZMod 3 × ZMod 3).2 = (y : ZMod 3 × ZMod 3).2) : x = y := Prod.ext h1 h2

instance : Zero F9 := ⟨zero9⟩
instance : One F9 := ⟨one9⟩
instance : Add F9 := ⟨add9⟩
instance : Neg F9 := ⟨neg9⟩
instance : Mul F9 := ⟨mul9⟩

instance cr9 : CommRing F9 where
  add := add9
  zero := zero9
  neg := neg9
  mul := mul9
  one := one9
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by
    show add9 (add9 a b) c = add9 a (add9 b c)
    apply ext9 <;> simp [add9] <;> ring
  zero_add a := by
    show add9 zero9 a = a
    apply ext9 <;> simp [add9, zero9]
  add_zero a := by
    show add9 a zero9 = a
    apply ext9 <;> simp [add9, zero9]
  add_comm a b := by
    show add9 a b = add9 b a
    apply ext9 <;> simp [add9] <;> ring
  neg_add_cancel a := by
    show add9 (neg9 a) a = zero9
    apply ext9 <;> simp [add9, neg9, zero9]
  mul_assoc a b c := by
    show mul9 (mul9 a b) c = mul9 a (mul9 b c)
    apply ext9 <;> simp [mul9] <;> ring
  one_mul a := by
    show mul9 one9 a = a
    apply ext9 <;> simp [mul9, one9]
  mul_one a := by
    show mul9 a one9 = a
    apply ext9 <;> simp [mul9, one9]
  zero_mul a := by
    show mul9 zero9 a = zero9
    apply ext9 <;> simp [mul9, zero9]
  mul_zero a := by
    show mul9 a zero9 = zero9
    apply ext9 <;> simp [mul9, zero9]
  left_distrib a b c := by
    show mul9 a (add9 b c) = add9 (mul9 a b) (mul9 a c)
    apply ext9 <;> simp [mul9, add9] <;> ring
  right_distrib a b c := by
    show mul9 (add9 a b) c = add9 (mul9 a c) (mul9 b c)
    apply ext9 <;> simp [mul9, add9] <;> ring
  mul_comm a b := by
    show mul9 a b = mul9 b a
    apply ext9 <;> simp [mul9] <;> ring

instance fd9 : Field F9 where
  __ := cr9
  inv x := x ^ 7
  exists_pair_ne := ⟨0, 1, by decide +kernel⟩
  mul_inv_cancel := by
    show ∀ a : F9, a ≠ 0 → a * a ^ 7 = 1
    decide +kernel
  inv_zero := by
    show (0 : F9) ^ 7 = 0
    decide +kernel
  nnqsmul := _
  qsmul := _

def emb9 : ZMod 3 →+* F9 where
  toFun c := (c, (0 : ZMod 3))
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by
    show ((a + b, (0 : ZMod 3)) : F9) = add9 (a, (0 : ZMod 3)) (b, (0 : ZMod 3))
    apply ext9 <;> simp [add9]
  map_mul' a b := by
    show ((a * b, (0 : ZMod 3)) : F9) = mul9 (a, (0 : ZMod 3)) (b, (0 : ZMod 3))
    apply ext9 <;> simp [mul9]

instance al9 : Algebra (ZMod 3) F9 := RingHom.toAlgebra emb9

def F27 : Type := ZMod 3 × ZMod 3 × ZMod 3

instance : DecidableEq F27 := inferInstanceAs (DecidableEq (ZMod 3 × ZMod 3 × ZMod 3))
instance : Fintype F27 := inferInstanceAs (Fintype (ZMod 3 × ZMod 3 × ZMod 3))

def c0 (x : F27) : ZMod 3 := (x : ZMod 3 × ZMod 3 × ZMod 3).1
def c1 (x : F27) : ZMod 3 := (x : ZMod 3 × ZMod 3 × ZMod 3).2.1
def c2 (x : F27) : ZMod 3 := (x : ZMod 3 × ZMod 3 × ZMod 3).2.2
def mk27 (a b c : ZMod 3) : F27 := (a, b, c)

theorem ext27 {x y : F27} (h0 : c0 x = c0 y) (h1 : c1 x = c1 y) (h2 : c2 x = c2 y) :
    x = y := Prod.ext h0 (Prod.ext h1 h2)

@[simp] theorem c0_mk (a b c : ZMod 3) : c0 (mk27 a b c) = a := rfl
@[simp] theorem c1_mk (a b c : ZMod 3) : c1 (mk27 a b c) = b := rfl
@[simp] theorem c2_mk (a b c : ZMod 3) : c2 (mk27 a b c) = c := rfl

def add27 (x y : F27) : F27 := mk27 (c0 x + c0 y) (c1 x + c1 y) (c2 x + c2 y)
def neg27 (x : F27) : F27 := mk27 (-c0 x) (-c1 x) (-c2 x)
def mul27 (x y : F27) : F27 :=
  mk27 (c0 x * c0 y + c1 x * c2 y + c2 x * c1 y)
    (c0 x * c1 y + c1 x * c0 y + c1 x * c2 y + c2 x * c1 y + c2 x * c2 y)
    (c0 x * c2 y + c1 x * c1 y + c2 x * c0 y + c2 x * c2 y)
def zero27 : F27 := mk27 0 0 0
def one27 : F27 := mk27 1 0 0

instance : Zero F27 := ⟨zero27⟩
instance : One F27 := ⟨one27⟩
instance : Add F27 := ⟨add27⟩
instance : Neg F27 := ⟨neg27⟩
instance : Mul F27 := ⟨mul27⟩

instance cr27 : CommRing F27 where
  add := add27
  zero := zero27
  neg := neg27
  mul := mul27
  one := one27
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by
    show add27 (add27 a b) c = add27 a (add27 b c)
    apply ext27 <;> simp [add27] <;> ring
  zero_add a := by
    show add27 zero27 a = a
    apply ext27 <;> simp [add27, zero27]
  add_zero a := by
    show add27 a zero27 = a
    apply ext27 <;> simp [add27, zero27]
  add_comm a b := by
    show add27 a b = add27 b a
    apply ext27 <;> simp [add27] <;> ring
  neg_add_cancel a := by
    show add27 (neg27 a) a = zero27
    apply ext27 <;> simp [add27, neg27, zero27]
  mul_assoc a b c := by
    show mul27 (mul27 a b) c = mul27 a (mul27 b c)
    apply ext27 <;> simp [mul27] <;> ring
  one_mul a := by
    show mul27 one27 a = a
    apply ext27 <;> simp [mul27, one27]
  mul_one a := by
    show mul27 a one27 = a
    apply ext27 <;> simp [mul27, one27]
  zero_mul a := by
    show mul27 zero27 a = zero27
    apply ext27 <;> simp [mul27, zero27]
  mul_zero a := by
    show mul27 a zero27 = zero27
    apply ext27 <;> simp [mul27, zero27]
  left_distrib a b c := by
    show mul27 a (add27 b c) = add27 (mul27 a b) (mul27 a c)
    apply ext27 <;> simp [mul27, add27] <;> ring
  right_distrib a b c := by
    show mul27 (add27 a b) c = add27 (mul27 a c) (mul27 b c)
    apply ext27 <;> simp [mul27, add27] <;> ring
  mul_comm a b := by
    show mul27 a b = mul27 b a
    apply ext27 <;> simp [mul27] <;> ring

instance fd27 : Field F27 where
  __ := cr27
  inv x := x ^ 25
  exists_pair_ne := ⟨0, 1, by decide +kernel⟩
  mul_inv_cancel := by
    show ∀ a : F27, a ≠ 0 → a * a ^ 25 = 1
    decide +kernel
  inv_zero := by
    show (0 : F27) ^ 25 = 0
    decide +kernel
  nnqsmul := _
  qsmul := _

def emb27 : ZMod 3 →+* F27 where
  toFun c := mk27 c 0 0
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by
    show mk27 (a + b) 0 0 = add27 (mk27 a 0 0) (mk27 b 0 0)
    apply ext27 <;> simp [add27]
  map_mul' a b := by
    show mk27 (a * b) 0 0 = mul27 (mk27 a 0 0) (mk27 b 0 0)
    apply ext27 <;> simp [mul27]

instance al27 : Algebra (ZMod 3) F27 := RingHom.toAlgebra emb27

noncomputable def fpol : (ZMod 3)[X] := X ^ 7 + 2 * X ^ 6 + X ^ 4 + 2 * X ^ 3 + 2 * X

theorem fpol_deg : fpol.natDegree = 7 := by
  unfold fpol
  compute_degree!

theorem fpol_sep : fpol.Separable := by
  refine ⟨-1, X - 1, ?_⟩
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    simpa using (CharP.cast_eq_zero (ZMod 3)[X] 3)
  unfold fpol
  simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_X,
    derivative_ofNat, zero_mul, zero_add, map_natCast]
  push_cast
  linear_combination (2 * X ^ 7 + X ^ 6 - 4 * X ^ 5 + X ^ 4 - 2 * X ^ 2 - 1) * h3

theorem eval_f (E : Type) [Field E] [Algebra (ZMod 3) E] (x : E) :
    (fpol.map (algebraMap (ZMod 3) E)).eval x = x ^ 7 + 2 * x ^ 6 + x ^ 4 + 2 * x ^ 3 + 2 * x := by
  simp [fpol]

theorem count3 : OMA.S_arxiv_2508_16885.pointCount (ZMod 3) (ZMod 3) fpol = 4 := by
  unfold OMA.S_arxiv_2508_16885.pointCount
  rw [if_pos fpol_deg]
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun pt => by rw [eval_f])),
    Nat.card_eq_fintype_card]
  decide +kernel

theorem count9 : OMA.S_arxiv_2508_16885.pointCount (ZMod 3) F9 fpol = 10 := by
  unfold OMA.S_arxiv_2508_16885.pointCount
  rw [if_pos fpol_deg]
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun pt => by rw [eval_f])),
    Nat.card_eq_fintype_card]
  decide +kernel

theorem count27 : OMA.S_arxiv_2508_16885.pointCount (ZMod 3) F27 fpol = 10 := by
  unfold OMA.S_arxiv_2508_16885.pointCount
  rw [if_pos fpol_deg]
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun pt => by rw [eval_f])),
    Nat.card_eq_fintype_card]
  decide +kernel

end OMA.W286H2508

namespace OMA.W286H2508

open Complex

noncomputable def zeta : ℂ := (-1 + (Real.sqrt 3 : ℂ) * I) / 2
noncomputable def z0 : ℂ := 3 + 3 * (Real.sqrt 2 : ℂ) * I

theorem z0_def : z0 = 3 + 3 * (Real.sqrt 2 : ℂ) * I := rfl

theorem hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem hI : I ^ 2 = -1 := I_sq

theorem hz : zeta ^ 2 + zeta + 1 = 0 := by
  unfold zeta
  linear_combination (I ^ 2 / 4) * hs3 + (3 / 4) * hI

theorem hz3 : zeta ^ 3 = 1 := by
  linear_combination (zeta - 1) * hz

theorem hzc : (starRingEnd ℂ) zeta ^ 2 + (starRingEnd ℂ) zeta + 1 = 0 := by
  have := congrArg (starRingEnd ℂ) hz
  simpa using this

theorem hz3c : (starRingEnd ℂ) zeta ^ 3 = 1 := by
  linear_combination ((starRingEnd ℂ) zeta - 1) * hzc

theorem z0c : (starRingEnd ℂ) z0 = 3 - 3 * (Real.sqrt 2 : ℂ) * I := by
  simp [z0, map_add, map_mul, conj_ofReal, map_ofNat]
  ring

theorem normSq_zeta : normSq zeta = 1 := by
  have h : normSq zeta ^ 3 = 1 := by rw [← map_pow, hz3, map_one]
  exact (pow_eq_one_iff_of_nonneg (normSq_nonneg _) (by norm_num)).1 h

theorem normSq_z0 : normSq z0 = 27 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp [z0, normSq_apply]
  nlinarith [h2]

end OMA.W286H2508

open Complex OMA.W286H2508 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_16885.main) := by
  intro h
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq z0 (by norm_num : 0 < 3)
  have hcc : (starRingEnd ℂ) c ^ 3 = 3 - 3 * (Real.sqrt 2 : ℂ) * I := by
    rw [← map_pow, hc, z0c]
  have hnc : normSq c = 3 := by
    have h1 : normSq c ^ 3 = 27 := by rw [← map_pow, hc, normSq_z0]
    have h0 := normSq_nonneg c
    nlinarith [sq_nonneg (normSq c - 3), sq_nonneg (normSq c + 3)]
  set w : Fin 3 → ℂ := fun j => zeta ^ (j : ℕ) * c with hw
  have hw3 : ∀ i, w i ^ 3 = z0 := by
    intro i
    simp only [hw, mul_pow, ← pow_mul]
    rw [mul_comm (i : ℕ) 3, pow_mul, hz3, one_pow, one_mul, hc]
  have card3 : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  have card9 : Nat.card F9 = 9 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have card27 : Nat.card F27 = 27 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have H := h (ZMod 3) F9 F27 3 1 6 Nat.prime_three (by decide) (by norm_num) (by norm_num)
    (by rw [card3]; norm_num) (by rw [card9, card3]; norm_num) (by rw [card27, card3]; norm_num) fpol fpol_sep
    (Or.inl fpol_deg) w
    (by
      intro i
      rw [card3]
      simp only [hw, map_mul, map_pow, normSq_zeta, one_pow, one_mul, hnc]
      norm_num)
    (by
      rw [count3, card3]
      simp only [OMA.S_arxiv_2508_16885.powerSum, Fin.sum_univ_three, hw, map_mul, map_pow,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      push_cast
      linear_combination c * hz + (starRingEnd ℂ) c * hzc)
    (by
      rw [count9, card3]
      simp only [OMA.S_arxiv_2508_16885.powerSum, Fin.sum_univ_three, hw, map_mul, map_pow,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      push_cast
      linear_combination c ^ 2 * hz + c ^ 2 * zeta * hz3 + (starRingEnd ℂ) c ^ 2 * hzc +
        (starRingEnd ℂ) c ^ 2 * (starRingEnd ℂ) zeta * hz3c)
    (by
      rw [count27, card3]
      simp only [OMA.S_arxiv_2508_16885.powerSum, Fin.sum_univ_three, hw, map_mul, map_pow,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      push_cast
      linear_combination c ^ 3 * (zeta ^ 3 + 2) * hz3 + 3 * hc +
        (starRingEnd ℂ) c ^ 3 * ((starRingEnd ℂ) zeta ^ 3 + 2) * hz3c + 3 * hcc +
        3 * z0_def)
    (fun _ => 18) monotone_const
    (by
      intro i
      have e1 : w i ^ 6 = z0 ^ 2 := by rw [show 6 = 3 * 2 by rfl, pow_mul, hw3]
      have e2 : (starRingEnd ℂ) (w i) ^ 6 = (3 - 3 * (Real.sqrt 2 : ℂ) * I) ^ 2 := by
        rw [← map_pow, e1, map_pow, z0c]
      rw [e1, e2]
      unfold z0
      push_cast
      linear_combination 18 * I ^ 2 * hs2 + 36 * hI)
    (by intro i; norm_num)
  exact H (Or.inr ⟨by norm_num, by norm_num⟩)
