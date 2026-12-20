import OMAStatements.S_mo_414876
import Mathlib
-- Credit: @pankajarm

namespace OMA.P414876
open OMA.S_mo_414876

theorem cr_add_zero (R : CRing) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm]; exact R.zero_add a

theorem cr_mul_one (R : CRing) (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm]; exact R.one_mul a

theorem cr_right_distrib (R : CRing) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem cr_cancel (R : CRing) (x : R.carrier) (h : R.add x x = x) : x = R.zero := by
  have h2 : R.add (R.add x x) (R.neg x) = R.add x (R.neg x) := by rw [h]
  rw [R.add_assoc, R.add_comm x (R.neg x), R.add_left_neg, cr_add_zero] at h2
  exact h2

theorem cr_mul_zero (R : CRing) (a : R.carrier) : R.mul a R.zero = R.zero := by
  apply cr_cancel
  rw [← R.left_distrib, R.zero_add]

theorem cr_zero_mul (R : CRing) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm]; exact cr_mul_zero R a

instance crInst (R : CRing) : CommRing R.carrier where
  zero := R.zero
  one := R.one
  add := R.add
  neg := R.neg
  mul := R.mul
  sub a b := R.add a (R.neg b)
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := cr_add_zero R
  add_comm := R.add_comm
  neg_add_cancel := R.add_left_neg
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := cr_mul_one R
  left_distrib := R.left_distrib
  right_distrib := cr_right_distrib R
  zero_mul := cr_zero_mul R
  mul_zero := cr_mul_zero R
  mul_comm := R.mul_comm
  nsmul := @nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩
  zsmul := @zsmulRec _ ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub_eq_add_neg := fun _ _ => rfl

instance crNontriv (R : CRing) : Nontrivial R.carrier := ⟨⟨R.one, R.zero, R.one_ne_zero⟩⟩

section
variable {R : CRing}
@[simp] theorem eq_add (a b : R.carrier) : R.add a b = a + b := rfl
@[simp] theorem eq_mul (a b : R.carrier) : R.mul a b = a * b := rfl
@[simp] theorem eq_neg (a : R.carrier) : R.neg a = -a := rfl
@[simp] theorem eq_zero : R.zero = (0 : R.carrier) := rfl
@[simp] theorem eq_one : R.one = (1 : R.carrier) := rfl

@[simp] theorem finSum_eq : ∀ {n : Nat} (f : Fin n → R.carrier), finSum R f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by rw [Fin.sum_univ_castSucc, ← finSum_eq]; rfl

@[simp] theorem finProd_eq : ∀ {n : Nat} (f : Fin n → R.carrier), finProd R f = ∏ i, f i
  | 0, f => by simp [finProd]
  | n + 1, f => by rw [Fin.prod_univ_castSucc, ← finProd_eq]; rfl

@[simp] theorem powNat_eq (x : R.carrier) : ∀ n, powNat R x n = x ^ n
  | 0 => by simp [powNat]
  | n + 1 => by rw [pow_succ, ← powNat_eq x n]; rfl

theorem powInt_mul (x y xI yI : R.carrier) (z : Int) :
    powInt R (x * y) (xI * yI) z = powInt R x xI z * powInt R y yI z := by
  cases z <;> simp [powInt, mul_pow]

theorem powInt_eps (ε : R.carrier) (h : ε * ε = 1) (z : Int) :
    powInt R ε ε z = ε ^ (z.natAbs % 2) := by
  have key : ∀ n : Nat, ε ^ n = ε ^ (n % 2) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, sq, h, one_pow, one_mul]
  cases z with
  | ofNat n => simp [powInt, key n]
  | negSucc n => simp only [powInt, powNat_eq]; rw [key]; rfl

theorem colorSum_eq (n : Nat) : ∀ (c : Nat) (f : (Fin c → Fin n) → R.carrier),
    colorSum R n c f = ∑ col, f col
  | 0, f => by
    simp only [colorSum]
    rw [Fintype.sum_unique]
    congr 1
  | c + 1, f => by
    simp only [colorSum, finSum_eq]
    rw [← (Fin.snocEquiv (fun _ : Fin (c+1) => Fin n)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [colorSum_eq n c]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    congr 1

end
end OMA.P414876
namespace OMA.P414876
open OMA.S_mo_414876

section
variable {R : CRing}

def pe {n1 n2 N : Nat} (h : N = n1 * n2) : Fin n1 × Fin n2 ≃ Fin N :=
  (finProdFinEquiv).trans (finCongr h.symm)

theorem pe_apply {n1 n2 N : Nat} (h : N = n1 * n2) (i : Fin n1) (j : Fin n2) :
    pe h (i, j) = castIdx h (pairIdx i j) := by
  apply Fin.ext; simp [pe, castIdx, pairIdx, finProdFinEquiv]; ring

theorem sum_pair {n1 n2 N : Nat} (h : N = n1 * n2) (f : Fin N → R.carrier) :
    ∑ x, f x = ∑ i, ∑ j, f (castIdx h (pairIdx i j)) := by
  rw [← (pe h).sum_comp, Fintype.sum_prod_type]; simp [pe_apply]

theorem pair_inj {n1 n2 N : Nat} (h : N = n1 * n2) (i i' : Fin n1) (j j' : Fin n2) :
    castIdx h (pairIdx i j) = castIdx h (pairIdx i' j') ↔ i = i' ∧ j = j' := by
  rw [← pe_apply, ← pe_apply, (pe h).apply_eq_iff_eq, Prod.mk.injEq]

theorem zero_pair (C D E : ModularDatum R) (h : C.rank = D.rank * E.rank) :
    (⟨0, C.rank_pos⟩ : Fin C.rank) = castIdx h (pairIdx ⟨0, D.rank_pos⟩ ⟨0, E.rank_pos⟩) := by
  apply Fin.ext; simp [castIdx, pairIdx]

theorem inv_unique {a b c : R.carrier} (hb : a * b = 1) (hc : a * c = 1) : b = c := by
  calc b = b * (a * c) := by rw [hc, mul_one]
    _ = (a * b) * c := by ring
    _ = c := by rw [hb, one_mul]

theorem pow_mod2 (ε : R.carrier) (h : ε * ε = 1) (n : Nat) : ε ^ n = ε ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, sq, h, one_pow, one_mul]

variable {C D E : ModularDatum R} {ε : R.carrier}

theorem dp_rank (hP : IsDeligneProduct C D E ε) : C.rank = D.rank * E.rank := by
  obtain ⟨_, h, _⟩ := hP; exact h

theorem dp_eps (hP : IsDeligneProduct C D E ε) : ε * ε = 1 := hP.1

theorem dp_D (hP : IsDeligneProduct C D E ε) : C.D = ε * (D.D * E.D) := by
  obtain ⟨_, _, h, _⟩ := hP; exact h

theorem dp_S (hP : IsDeligneProduct C D E ε) (h : C.rank = D.rank * E.rank) (i1 j1 i2 j2) :
    C.S (castIdx h (pairIdx i1 j1)) (castIdx h (pairIdx i2 j2)) = D.S i1 i2 * E.S j1 j2 := by
  obtain ⟨_, _, _, hS, _⟩ := hP; exact hS i1 j1 i2 j2

theorem dp_theta (hP : IsDeligneProduct C D E ε) (h : C.rank = D.rank * E.rank) (i j) :
    C.theta (castIdx h (pairIdx i j)) = D.theta i * E.theta j := by
  obtain ⟨_, _, _, _, hT, _⟩ := hP; exact hT i j

theorem dp_dual (hP : IsDeligneProduct C D E ε) (h : C.rank = D.rank * E.rank) (i j) :
    C.dual (castIdx h (pairIdx i j)) = castIdx h (pairIdx (D.dual i) (E.dual j)) := by
  obtain ⟨_, _, _, _, _, hd⟩ := hP; exact hd i j

theorem dp_qdim (hP : IsDeligneProduct C D E ε) (h : C.rank = D.rank * E.rank) (i j) :
    qdim C (castIdx h (pairIdx i j)) = qdim D i * qdim E j := by
  unfold qdim; rw [zero_pair C D E h, dp_S hP h]

theorem dp_dInv (hP : IsDeligneProduct C D E ε) (h : C.rank = D.rank * E.rank) (i j) :
    C.dInv (castIdx h (pairIdx i j)) = D.dInv i * E.dInv j := by
  apply inv_unique (C.d_mul_dInv _)
  have h1 : qdim D i * D.dInv i = 1 := D.d_mul_dInv i
  have h2 : qdim E j * E.dInv j = 1 := E.d_mul_dInv j
  show qdim C _ * _ = 1
  rw [dp_qdim hP h]
  linear_combination (qdim E j * E.dInv j) * h1 + h2

theorem dp_thetaInv (hP : IsDeligneProduct C D E ε) (h : C.rank = D.rank * E.rank) (i j) :
    C.thetaInv (castIdx h (pairIdx i j)) = D.thetaInv i * E.thetaInv j := by
  apply inv_unique (C.theta_mul_inv _)
  have h1 : D.theta i * D.thetaInv i = 1 := D.theta_mul_inv i
  have h2 : E.theta j * E.thetaInv j = 1 := E.theta_mul_inv j
  rw [dp_theta hP h]
  linear_combination (E.theta j * E.thetaInv j) * h1 + h2

theorem dp_DInv (hP : IsDeligneProduct C D E ε) : C.DInv = ε * (D.DInv * E.DInv) := by
  apply inv_unique C.D_mul_DInv
  have h1 : D.D * D.DInv = 1 := D.D_mul_DInv
  have h2 : E.D * E.DInv = 1 := E.D_mul_DInv
  have h3 := dp_eps hP
  rw [dp_D hP]
  linear_combination (E.D * E.DInv * ε * ε) * h1 + (ε * ε) * h2 + h3

theorem dp_gaussPlus (hP : IsDeligneProduct C D E ε) :
    gaussPlus C = gaussPlus D * gaussPlus E := by
  have h := dp_rank hP
  simp only [gaussPlus, finSum_eq, eq_mul]
  rw [sum_pair h, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [dp_qdim hP h, dp_theta hP h]; ring

theorem dp_gaussMinus (hP : IsDeligneProduct C D E ε) :
    gaussMinus C = gaussMinus D * gaussMinus E := by
  have h := dp_rank hP
  simp only [gaussMinus, finSum_eq, eq_mul]
  rw [sum_pair h, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [dp_qdim hP h, dp_thetaInv hP h]; ring

theorem dp_anomaly (hP : IsDeligneProduct C D E ε) :
    anomaly C = ε * (anomaly D * anomaly E) := by
  simp only [anomaly, eq_mul]; rw [dp_gaussPlus hP, dp_DInv hP]; ring

theorem dp_anomalyInv (hP : IsDeligneProduct C D E ε) :
    anomalyInv C = ε * (anomalyInv D * anomalyInv E) := by
  simp only [anomalyInv, eq_mul]; rw [dp_gaussMinus hP, dp_DInv hP]; ring

theorem dp_verlinde (hP : IsDeligneProduct C D E ε) (g : Nat) :
    verlindeDim C g = verlindeDim D g * verlindeDim E g := by
  have h := dp_rank hP
  cases g with
  | zero => simp [verlindeDim]
  | succ g' =>
    simp only [verlindeDim, finSum_eq, powNat_eq, eq_mul]
    rw [sum_pair h, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hε := dp_eps hP
    have e1 : C.D * C.D = (D.D * D.D) * (E.D * E.D) := by
      rw [dp_D hP]; linear_combination (D.D * D.D * E.D * E.D) * hε
    rw [dp_dInv hP h, e1, mul_pow, mul_pow, mul_pow]; ring

theorem sCount_cons (gn : SL2Gen) (ws : List SL2Gen) :
    sCount (gn :: ws) = sCount ws + sCount [gn] := by
  cases gn <;> rfl

theorem dp_gen (hP : IsDeligneProduct C D E ε) (h : C.rank = D.rank * E.rank)
    (gn : SL2Gen) (i1 j1 i2 j2) :
    sl2GenMat C gn (castIdx h (pairIdx i1 j1)) (castIdx h (pairIdx i2 j2)) =
      ε ^ (sCount [gn]) * (sl2GenMat D gn i1 i2 * sl2GenMat E gn j1 j2) := by
  cases gn with
  | S => simp only [sl2GenMat, sCount, eq_mul]; rw [dp_DInv hP, dp_S hP h]; ring
  | SInv =>
    simp only [sl2GenMat, sCount, eq_mul]; rw [dp_DInv hP, dp_dual hP h, dp_S hP h]; ring
  | T =>
    simp only [sl2GenMat, sCount, pow_zero, one_mul, eq_zero]
    simp only [pair_inj, dp_theta hP h]
    by_cases a : i1 = i2 <;> by_cases b : j1 = j2 <;> simp [a, b]
  | TInv =>
    simp only [sl2GenMat, sCount, pow_zero, one_mul, eq_zero]
    simp only [pair_inj, dp_thetaInv hP h]
    by_cases a : i1 = i2 <;> by_cases b : j1 = j2 <;> simp [a, b]

theorem dp_rep (hP : IsDeligneProduct C D E ε) (h : C.rank = D.rank * E.rank) :
    ∀ (w : List SL2Gen) (i1 j1 i2 j2),
    sl2Rep C w (castIdx h (pairIdx i1 j1)) (castIdx h (pairIdx i2 j2)) =
      ε ^ (sCount w) * (sl2Rep D w i1 i2 * sl2Rep E w j1 j2)
  | [], i1, j1, i2, j2 => by
    simp only [sl2Rep, sCount, pow_zero, one_mul, eq_zero, eq_one]
    simp only [pair_inj]
    by_cases a : i1 = i2 <;> by_cases b : j1 = j2 <;> simp [a, b]
  | gn :: ws, i1, j1, i2, j2 => by
    simp only [sl2Rep, matMul, finSum_eq, eq_mul]
    rw [sum_pair h, Finset.sum_mul_sum, Finset.mul_sum, sCount_cons]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dp_gen hP h, dp_rep hP h ws]; ring

theorem dp_torus (hP : IsDeligneProduct C D E ε) (w : List SL2Gen) :
    torusBundleInv C w = ε ^ (sCount w) * (torusBundleInv D w * torusBundleInv E w) := by
  have h := dp_rank hP
  simp only [torusBundleInv, matTrace, finSum_eq]
  rw [sum_pair h, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dp_rep hP h]

theorem color_pair (h : C.rank = D.rank * E.rank) (c : Nat)
    (F : (Fin c → Fin C.rank) → R.carrier) :
    ∑ col, F col = ∑ cD : Fin c → Fin D.rank, ∑ cE : Fin c → Fin E.rank,
      F (fun a => castIdx h (pairIdx (cD a) (cE a))) := by
  let e : (Fin c → Fin D.rank) × (Fin c → Fin E.rank) ≃ (Fin c → Fin C.rank) :=
    (Equiv.arrowProdEquivProdArrow (Fin c) (fun _ => Fin D.rank) (fun _ => Fin E.rank)).symm.trans
      (Equiv.arrowCongr (Equiv.refl _) (pe h))
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun cD _ => Finset.sum_congr rfl fun cE _ => ?_
  congr 1
  funext a
  simp [e, Equiv.arrowProdEquivProdArrow, pe_apply]

theorem dp_wrt (hP : IsDeligneProduct C D E ε) (c : Nat) (σ : Int)
    (h : C.rank = D.rank * E.rank)
    (J_D : (Fin c → Fin D.rank) → R.carrier)
    (J_E : (Fin c → Fin E.rank) → R.carrier)
    (J_C : (Fin c → Fin C.rank) → R.carrier)
    (hJ : ∀ (colD : Fin c → Fin D.rank) (colE : Fin c → Fin E.rank),
      J_C (fun a => castIdx h (pairIdx (colD a) (colE a))) = R.mul (J_D colD) (J_E colE)) :
    wrtInv C c σ J_C =
      R.mul (powInt R ε ε (-σ - Int.ofNat (c + 1)))
        (R.mul (wrtInv D c σ J_D) (wrtInv E c σ J_E)) := by
  have hε := dp_eps hP
  have hsum : ∑ col, (∏ a, qdim C (col a)) * J_C col =
      (∑ cD, (∏ a, qdim D (cD a)) * J_D cD) * (∑ cE, (∏ a, qdim E (cE a)) * J_E cE) := by
    rw [color_pair h, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun cD _ => Finset.sum_congr rfl fun cE _ => ?_
    rw [hJ]
    simp only [dp_qdim hP h, Finset.prod_mul_distrib, eq_mul]; ring
  have e1 : ε ^ (σ.natAbs % 2) * ε ^ (c + 1) = ε ^ ((-σ - Int.ofNat (c + 1)).natAbs % 2) := by
    rw [← pow_add, pow_mod2 ε hε (σ.natAbs % 2 + (c + 1))]
    congr 1
    simp only [Int.ofNat_eq_natCast]
    omega
  simp only [wrtInv, colorSum_eq, finProd_eq, powNat_eq, eq_mul]
  rw [hsum, dp_anomaly hP, dp_anomalyInv hP, dp_DInv hP, powInt_mul, powInt_mul,
    powInt_eps ε hε, powInt_eps ε hε, ← e1]
  ring

theorem dp_lens (hP : IsDeligneProduct C D E ε) (p σ : Int) :
    lensSpaceInv C p σ =
      R.mul (powInt R ε ε (-σ - 2)) (R.mul (lensSpaceInv D p σ) (lensSpaceInv E p σ)) := by
  have h := dp_rank hP
  unfold lensSpaceInv
  rw [dp_wrt hP 1 σ h]
  · rfl
  · intro colD colE
    simp only [eq_mul]
    rw [dp_qdim hP h, dp_theta hP h, dp_thetaInv hP h, powInt_mul]; ring

theorem mug_core (D : ModularDatum R) (i : Fin D.rank) :
    (∀ i', D.S i' i = qdim D i' * qdim D i) ↔ i = ⟨0, D.rank_pos⟩ := by
  constructor
  · intro H
    by_contra hi
    have hm := D.S_modularity i ⟨0, D.rank_pos⟩
    rw [if_neg hi, D.dual_zero] at hm
    simp only [finSum_eq, eq_mul, eq_zero] at hm
    have hsq : D.D * D.D = ∑ k, qdim D k * qdim D k := by
      have := D.D_sq; simpa [qdim] using this
    have key : ∑ k, D.S i k * D.S k ⟨0, D.rank_pos⟩ = qdim D i * (D.D * D.D) := by
      rw [hsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [D.S_symm i k, H k, D.S_symm k]; unfold qdim; ring
    rw [key] at hm
    have h1 : qdim D i * D.dInv i = 1 := D.d_mul_dInv i
    have h2 : D.D * D.DInv = 1 := D.D_mul_DInv
    apply R.one_ne_zero
    show (1 : R.carrier) = 0
    linear_combination (D.dInv i * D.DInv * D.DInv) * hm - h1
      - (qdim D i * D.dInv i * (1 + D.D * D.DInv)) * h2
  · rintro rfl i'
    unfold qdim; rw [D.S_symm, D.S_zero_zero]; simp

end
end OMA.P414876
namespace OMA.P414876
open OMA.S_mo_414876

section
variable {R : CRing}
variable {C D E : ModularDatum R} {ε : R.carrier}

theorem dp_mug1 (hP : IsDeligneProduct C D E ε) (h : C.rank = D.rank * E.rank)
    (i : Fin D.rank) (j : Fin E.rank) :
    inMugerCentralizer C
      (fun x => ∃ i' : Fin D.rank, x = castIdx h (pairIdx i' ⟨0, E.rank_pos⟩))
      (castIdx h (pairIdx i j)) ↔ i = ⟨0, D.rank_pos⟩ := by
  rw [← mug_core D i]
  unfold inMugerCentralizer
  have hE0 : qdim E ⟨0, E.rank_pos⟩ = 1 := E.S_zero_zero
  have hEj : E.S ⟨0, E.rank_pos⟩ j = qdim E j := rfl
  have h1 : qdim E j * E.dInv j = 1 := E.d_mul_dInv j
  constructor
  · intro H i'
    have := H _ ⟨i', rfl⟩
    simp only [eq_mul] at this
    rw [dp_S hP h, dp_qdim hP h, dp_qdim hP h, hE0, hEj] at this
    linear_combination (E.dInv j) * this - (D.S i' i - qdim D i' * qdim D i) * h1
  · rintro H x ⟨i', rfl⟩
    simp only [eq_mul]
    rw [dp_S hP h, dp_qdim hP h, dp_qdim hP h, hE0, hEj, H i']; ring

theorem dp_mug2 (hP : IsDeligneProduct C D E ε) (h : C.rank = D.rank * E.rank)
    (i : Fin D.rank) (j : Fin E.rank) :
    inMugerCentralizer C
      (fun x => ∃ j' : Fin E.rank, x = castIdx h (pairIdx ⟨0, D.rank_pos⟩ j'))
      (castIdx h (pairIdx i j)) ↔ j = ⟨0, E.rank_pos⟩ := by
  rw [← mug_core E j]
  unfold inMugerCentralizer
  have hD0 : qdim D ⟨0, D.rank_pos⟩ = 1 := D.S_zero_zero
  have hDi : D.S ⟨0, D.rank_pos⟩ i = qdim D i := rfl
  have h1 : qdim D i * D.dInv i = 1 := D.d_mul_dInv i
  constructor
  · intro H j'
    have := H _ ⟨j', rfl⟩
    simp only [eq_mul] at this
    rw [dp_S hP h, dp_qdim hP h, dp_qdim hP h, hD0, hDi] at this
    linear_combination (D.dInv i) * this - (E.S j' j - qdim E j' * qdim E j) * h1
  · rintro H x ⟨j', rfl⟩
    simp only [eq_mul]
    rw [dp_S hP h, dp_qdim hP h, dp_qdim hP h, hD0, hDi, H j']; ring

end

section
variable {n1 n2 : Nat}

def mkI (i : Fin n1) (j : Fin n2) : Fin (n1 * n2) := pe rfl (i, j)
def fsI (x : Fin (n1 * n2)) : Fin n1 := ((pe (rfl : n1 * n2 = n1 * n2)).symm x).1
def snI (x : Fin (n1 * n2)) : Fin n2 := ((pe (rfl : n1 * n2 = n1 * n2)).symm x).2

@[simp] theorem fs_mk (i : Fin n1) (j : Fin n2) : fsI (mkI i j) = i := by
  simp [fsI, mkI]
@[simp] theorem sn_mk (i : Fin n1) (j : Fin n2) : snI (mkI i j) = j := by
  simp [snI, mkI]
@[simp] theorem mk_fs_sn (x : Fin (n1 * n2)) : mkI (fsI x) (snI x) = x := by
  simp [fsI, snI, mkI]

theorem mk_eq_pair (i : Fin n1) (j : Fin n2) : mkI i j = castIdx rfl (pairIdx i j) := by
  rw [mkI, pe_apply]

theorem fs_sn_ext (x y : Fin (n1 * n2)) : x = y ↔ fsI x = fsI y ∧ snI x = snI y := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨a, b⟩; rw [← mk_fs_sn x, ← mk_fs_sn y, a, b]

theorem mk00 (h1 : 0 < n1) (h2 : 0 < n2) (hp : 0 < n1 * n2) :
    mkI (⟨0, h1⟩ : Fin n1) (⟨0, h2⟩ : Fin n2) = ⟨0, hp⟩ := by
  rw [mk_eq_pair]; apply Fin.ext; simp [castIdx, pairIdx]

theorem fs0 (h1 : 0 < n1) (h2 : 0 < n2) (hp : 0 < n1 * n2) :
    fsI (⟨0, hp⟩ : Fin (n1 * n2)) = ⟨0, h1⟩ := by
  rw [← mk00 h1 h2 hp, fs_mk]

theorem sn0 (h1 : 0 < n1) (h2 : 0 < n2) (hp : 0 < n1 * n2) :
    snI (⟨0, hp⟩ : Fin (n1 * n2)) = ⟨0, h2⟩ := by
  rw [← mk00 h1 h2 hp, sn_mk]

theorem sum_mk {R : CRing} (f : Fin (n1 * n2) → R.carrier) :
    ∑ x, f x = ∑ i, ∑ j, f (mkI i j) := by
  rw [sum_pair rfl]; simp [mk_eq_pair]

end

section
variable {R : CRing}

def dpC (D E : ModularDatum R) (ε : R.carrier) (hε : R.mul ε ε = R.one) : ModularDatum R where
  rank := D.rank * E.rank
  rank_pos := Nat.mul_pos D.rank_pos E.rank_pos
  dual x := mkI (D.dual (fsI x)) (E.dual (snI x))
  dual_zero := by
    rw [fs0 D.rank_pos E.rank_pos, sn0 D.rank_pos E.rank_pos, D.dual_zero, E.dual_zero, mk00]
  dual_invol x := by simp [D.dual_invol, E.dual_invol]
  S x y := R.mul (D.S (fsI x) (fsI y)) (E.S (snI x) (snI y))
  S_symm x y := by simp only [D.S_symm (fsI x), E.S_symm (snI x)]
  S_zero_zero := by
    rw [fs0 D.rank_pos E.rank_pos, sn0 D.rank_pos E.rank_pos, D.S_zero_zero, E.S_zero_zero]
    exact R.one_mul _
  S_dual x y := by simp only [fs_mk, sn_mk, D.S_dual, E.S_dual]
  dInv x := R.mul (D.dInv (fsI x)) (E.dInv (snI x))
  d_mul_dInv x := by
    rw [fs0 D.rank_pos E.rank_pos, sn0 D.rank_pos E.rank_pos]
    have h1 : qdim D (fsI x) * D.dInv (fsI x) = 1 := D.d_mul_dInv _
    have h2 : qdim E (snI x) * E.dInv (snI x) = 1 := E.d_mul_dInv _
    show qdim D (fsI x) * qdim E (snI x) * (D.dInv (fsI x) * E.dInv (snI x)) = 1
    linear_combination (qdim E (snI x) * E.dInv (snI x)) * h1 + h2
  theta x := R.mul (D.theta (fsI x)) (E.theta (snI x))
  thetaInv x := R.mul (D.thetaInv (fsI x)) (E.thetaInv (snI x))
  theta_zero := by
    rw [fs0 D.rank_pos E.rank_pos, sn0 D.rank_pos E.rank_pos, D.theta_zero, E.theta_zero]
    exact R.one_mul _
  theta_dual x := by simp only [fs_mk, sn_mk, D.theta_dual, E.theta_dual]
  theta_mul_inv x := by
    have h1 : D.theta (fsI x) * D.thetaInv (fsI x) = 1 := D.theta_mul_inv _
    have h2 : E.theta (snI x) * E.thetaInv (snI x) = 1 := E.theta_mul_inv _
    show D.theta (fsI x) * E.theta (snI x) * (D.thetaInv (fsI x) * E.thetaInv (snI x)) = 1
    linear_combination (E.theta (snI x) * E.thetaInv (snI x)) * h1 + h2
  D := R.mul ε (R.mul D.D E.D)
  DInv := R.mul ε (R.mul D.DInv E.DInv)
  D_mul_DInv := by
    have h1 : D.D * D.DInv = 1 := D.D_mul_DInv
    have h2 : E.D * E.DInv = 1 := E.D_mul_DInv
    have h3 : ε * ε = 1 := hε
    show ε * (D.D * E.D) * (ε * (D.DInv * E.DInv)) = 1
    linear_combination (E.D * E.DInv * ε * ε) * h1 + (ε * ε) * h2 + h3
  D_sq := by
    have h1 : D.D * D.D = ∑ k, qdim D k * qdim D k := by have := D.D_sq; simpa [qdim] using this
    have h2 : E.D * E.D = ∑ k, qdim E k * qdim E k := by have := E.D_sq; simpa [qdim] using this
    have h3 : ε * ε = 1 := hε
    simp only [finSum_eq, eq_mul]
    rw [sum_mk, fs0 D.rank_pos E.rank_pos, sn0 D.rank_pos E.rank_pos]
    simp only [fs_mk, sn_mk]
    have : ∑ i, ∑ j, qdim D i * qdim E j * (qdim D i * qdim E j) =
        (D.D * D.D) * (E.D * E.D) := by
      rw [h1, h2, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    unfold qdim at this
    rw [this]
    linear_combination (D.D * D.D * E.D * E.D) * h3
  S_modularity x y := by
    have h3 : ε * ε = 1 := hε
    simp only [finSum_eq, eq_mul]
    rw [sum_mk]
    simp only [fs_mk, sn_mk]
    have hD := D.S_modularity (fsI x) (fsI y)
    have hE := E.S_modularity (snI x) (snI y)
    simp only [finSum_eq, eq_mul] at hD hE
    have : ∑ i, ∑ j, D.S (fsI x) i * E.S (snI x) j * (D.S i (D.dual (fsI y)) * E.S j (E.dual (snI y)))
        = (∑ i, D.S (fsI x) i * D.S i (D.dual (fsI y))) *
          (∑ j, E.S (snI x) j * E.S j (E.dual (snI y))) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this, hD, hE]
    by_cases hxy : x = y
    · subst hxy; simp only [if_true]
      linear_combination (-(D.D * D.D * E.D * E.D)) * h3
    · rw [if_neg hxy]
      rw [fs_sn_ext] at hxy
      by_cases a : fsI x = fsI y
      · rw [if_pos a, if_neg (fun b => hxy ⟨a, b⟩)]; simp
      · rw [if_neg a]; simp
  gauss_prod := by
    have h3 : ε * ε = 1 := hε
    have hD := D.gauss_prod
    have hE := E.gauss_prod
    simp only [finSum_eq, eq_mul] at hD hE ⊢
    rw [sum_mk, sum_mk, fs0 D.rank_pos E.rank_pos, sn0 D.rank_pos E.rank_pos]
    simp only [fs_mk, sn_mk]
    have e1 : ∀ (f : Fin D.rank → R.carrier) (g : Fin E.rank → R.carrier),
        ∑ i, ∑ j, f i * g j = (∑ i, f i) * (∑ j, g j) := by
      intro f g; rw [Finset.sum_mul_sum]
    have e2 : ∀ (u : Fin D.rank → Fin D.rank → R.carrier) (v : Fin E.rank → Fin E.rank → R.carrier)
        (t : Fin D.rank → R.carrier) (s : Fin E.rank → R.carrier),
        ∑ i, ∑ j, u ⟨0, D.rank_pos⟩ i * v ⟨0, E.rank_pos⟩ j * (u ⟨0, D.rank_pos⟩ i * v ⟨0, E.rank_pos⟩ j)
          * (t i * s j) =
        (∑ i, u ⟨0, D.rank_pos⟩ i * u ⟨0, D.rank_pos⟩ i * t i) *
          (∑ j, v ⟨0, E.rank_pos⟩ j * v ⟨0, E.rank_pos⟩ j * s j) := by
      intro u v t s; rw [← e1]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e2, e2]
    linear_combination (∑ j, E.S ⟨0, E.rank_pos⟩ j * E.S ⟨0, E.rank_pos⟩ j * E.theta j) *
      (∑ j, E.S ⟨0, E.rank_pos⟩ j * E.S ⟨0, E.rank_pos⟩ j * E.thetaInv j) * hD
      + (D.D * D.D) * hE - (D.D * D.D * E.D * E.D) * h3

theorem cast_mk {n1 n2 : Nat} (h : n1 * n2 = n1 * n2) (i : Fin n1) (j : Fin n2) :
    castIdx h (pairIdx i j) = mkI i j := (mk_eq_pair i j).symm

theorem dpC_isDP (D E : ModularDatum R) (ε : R.carrier) (hε : R.mul ε ε = R.one) :
    IsDeligneProduct (dpC D E ε hε) D E ε := by
  refine ⟨hε, rfl, rfl, ?_, ?_, ?_⟩
  · intro i1 j1 i2 j2
    show R.mul (D.S (fsI _) (fsI _)) (E.S (snI _) (snI _)) = _
    erw [cast_mk, cast_mk]; simp only [fs_mk, sn_mk]
  · intro i j
    show R.mul (D.theta (fsI _)) (E.theta (snI _)) = _
    erw [cast_mk]; simp only [fs_mk, sn_mk]
  · intro i j
    show mkI (D.dual (fsI _)) (E.dual (snI _)) = _
    erw [cast_mk, cast_mk]; simp only [fs_mk, sn_mk]

end
end OMA.P414876
namespace OMA.P414876
open OMA.S_mo_414876

def hS4 : Fin 4 → Fin 4 → ℚ := ![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]
def thT : Fin 4 → ℚ := ![1, 1, 1, -1]
def thF : Fin 4 → ℚ := ![1, -1, -1, -1]

theorem rmul (a b : ℚ) : ratCRing.mul a b = a * b := rfl
theorem radd (a b : ℚ) : ratCRing.add a b = a + b := rfl
theorem rone : ratCRing.one = (1 : ℚ) := rfl
theorem rzero : ratCRing.zero = (0 : ℚ) := rfl
theorem rsum : ∀ {n : Nat} (f : Fin n → ℚ), finSum ratCRing f = ∑ i, f i
  | 0, f => by simp only [finSum, Finset.univ_eq_empty, Finset.sum_empty]
  | n + 1, f => by rw [Fin.sum_univ_castSucc, ← rsum]; rfl
theorem rpow (x : ℚ) : ∀ n, powNat ratCRing x n = x ^ n
  | 0 => by simp only [powNat, pow_zero]
  | n + 1 => by rw [pow_succ, ← rpow x n]; rfl

def TC : ModularDatum ratCRing where
  rank := 4
  rank_pos := by norm_num
  dual := id
  dual_zero := rfl
  dual_invol := fun _ => rfl
  S := hS4
  S_symm := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  S_zero_zero := rfl
  S_dual := fun _ _ => rfl
  dInv := fun _ => 1
  d_mul_dInv := by intro i; fin_cases i <;> simp [rmul, rone, hS4]
  theta := thT
  thetaInv := thT
  theta_zero := rfl
  theta_dual := fun _ => rfl
  theta_mul_inv := by intro i; fin_cases i <;> simp [rmul, rone, thT, thF]
  D := 2
  DInv := 1 / 2
  D_mul_DInv := by simp only [rmul, rone]; norm_num
  D_sq := by simp only [rmul, rsum, Fin.sum_univ_four]; simp [hS4]; norm_num
  S_modularity := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [rmul, rsum, rzero, Fin.sum_univ_four, hS4] <;> norm_num
  gauss_prod := by simp only [rmul, rsum, Fin.sum_univ_four]; simp [hS4, thT, thF]; norm_num

def FC : ModularDatum ratCRing where
  rank := 4
  rank_pos := by norm_num
  dual := id
  dual_zero := rfl
  dual_invol := fun _ => rfl
  S := hS4
  S_symm := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  S_zero_zero := rfl
  S_dual := fun _ _ => rfl
  dInv := fun _ => 1
  d_mul_dInv := by intro i; fin_cases i <;> simp [rmul, rone, hS4]
  theta := thF
  thetaInv := thF
  theta_zero := rfl
  theta_dual := fun _ => rfl
  theta_mul_inv := by intro i; fin_cases i <;> simp [rmul, rone, thT, thF]
  D := 2
  DInv := 1 / 2
  D_mul_DInv := by simp only [rmul, rone]; norm_num
  D_sq := by simp only [rmul, rsum, Fin.sum_univ_four]; simp [hS4]; norm_num
  S_modularity := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [rmul, rsum, rzero, Fin.sum_univ_four, hS4] <;> norm_num
  gauss_prod := by simp only [rmul, rsum, Fin.sum_univ_four]; simp [hS4, thT, thF]; norm_num

theorem anomT : anomaly TC = 1 := by
  simp only [anomaly, gaussPlus, qdim, rmul, rsum]
  erw [Fin.sum_univ_four]; simp [TC, hS4, thT, Fin.sum_univ_four]; norm_num
theorem anomF : anomaly FC = -1 := by
  simp only [anomaly, gaussPlus, qdim, rmul, rsum]
  erw [Fin.sum_univ_four]; simp [FC, hS4, thF, Fin.sum_univ_four]; norm_num
theorem lensT : lensSpaceInv TC 2 1 = 1 := by
  simp only [lensSpaceInv, wrtInv, colorSum, anomaly, anomalyInv, gaussMinus, gaussPlus, powInt, qdim, rmul, rsum, rpow]
  erw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp [TC, hS4, thT, Fin.sum_univ_four]; norm_num
theorem lensF : lensSpaceInv FC 2 1 = -1 := by
  simp only [lensSpaceInv, wrtInv, colorSum, anomaly, anomalyInv, gaussMinus, gaussPlus, powInt, qdim, rmul, rsum, rpow]
  erw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp [FC, hS4, thF, Fin.sum_univ_four]; norm_num

end OMA.P414876
namespace OMA.P414876
open OMA.S_mo_414876

theorem rat_eps1 : ratCRing.mul (1 : ℚ) 1 = ratCRing.one := by simp only [rmul, rone]; norm_num
theorem rat_eps2 : ratCRing.mul (-1 : ℚ) (-1) = ratCRing.one := by simp only [rmul, rone]; norm_num

theorem verlT (g : Nat) : verlindeDim TC g = powNat ratCRing 4 g := by
  cases g with
  | zero => rfl
  | succ g' =>
    simp only [verlindeDim, rsum, rmul, rpow]
    erw [Fin.sum_univ_four]
    simp [TC]; ring

theorem verlF (g : Nat) : verlindeDim FC g = powNat ratCRing 4 g := by
  cases g with
  | zero => rfl
  | succ g' =>
    simp only [verlindeDim, rsum, rmul, rpow]
    erw [Fin.sum_univ_four]
    simp [FC]; ring

theorem part4 : ∃ (T F C C' : ModularDatum ratCRing),
      T.rank = 4 ∧ F.rank = 4 ∧ C.rank = 16 ∧ C'.rank = 16 ∧
      IsDeligneProduct C T F 1 ∧
      IsDeligneProduct C' T F (-1) ∧
      anomaly T = 1 ∧ anomaly F = -1 ∧
      anomaly C = -1 ∧ anomaly C' = 1 ∧
      anomaly C ≠ anomaly C' ∧
      C.DInv = (1 : Rat) / 4 ∧ C'.DInv = -(1 : Rat) / 4 ∧
      lensSpaceInv T 2 1 = 1 ∧
      lensSpaceInv F 2 1 = -1 ∧
      lensSpaceInv C 2 1 = -1 ∧
      (∀ g : Nat,
        verlindeDim T g = powNat ratCRing 4 g ∧
        verlindeDim F g = powNat ratCRing 4 g ∧
        verlindeDim C g = powNat ratCRing 16 g) := by
  have h1 := dpC_isDP TC FC 1 rat_eps1
  have h2 := dpC_isDP TC FC (-1) rat_eps2
  have aC : anomaly (dpC TC FC 1 rat_eps1) = -1 := by
    rw [dp_anomaly h1, anomT, anomF]; norm_num
  have aC' : anomaly (dpC TC FC (-1) rat_eps2) = 1 := by
    rw [dp_anomaly h2, anomT, anomF]; norm_num
  refine ⟨TC, FC, dpC TC FC 1 rat_eps1, dpC TC FC (-1) rat_eps2, rfl, rfl, rfl, rfl, h1, h2,
    anomT, anomF, aC, aC', ?_, ?_, ?_, lensT, lensF, ?_, ?_⟩
  · rw [aC, aC']; norm_num
  · show ratCRing.mul 1 (ratCRing.mul (1 / 2) (1 / 2)) = (1 : ℚ) / 4
    simp only [rmul]; norm_num
  · show ratCRing.mul (-1) (ratCRing.mul (1 / 2) (1 / 2)) = -(1 : ℚ) / 4
    simp only [rmul]; norm_num
  · rw [dp_lens h1, lensT, lensF]
    show powInt ratCRing 1 1 (Int.negSucc 2) * (1 * -1) = (-1 : ℚ)
    simp only [powInt, rpow]; norm_num
  · intro g
    refine ⟨verlT g, verlF g, ?_⟩
    rw [dp_verlinde h1, verlT, verlF, rpow, rpow]
    show (4 : ℚ) ^ g * 4 ^ g = 16 ^ g
    rw [← mul_pow]; norm_num

end OMA.P414876

open OMA.P414876 in
theorem OMA.solution : type_of% @OMA.S_mo_414876.main := by
  refine ⟨?_, ?_, ?_, part4⟩
  · intro R D E ε hε
    exact ⟨dpC D E ε hε, dpC_isDP D E ε hε⟩
  · intro R C D E ε hP
    exact ⟨⟨dp_gaussPlus hP, dp_gaussMinus hP, dp_anomaly hP⟩, dp_verlinde hP,
      fun w => by rw [dp_torus hP w, ← powNat_eq]; rfl,
      ⟨fun c σ h JD JE JC hJ => dp_wrt hP c σ h JD JE JC hJ, dp_lens hP⟩,
      fun h => ⟨dp_mug1 hP h, dp_mug2 hP h⟩⟩
  · intro R C₁ C₂ D E ε h1 h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dp_gaussPlus h1, dp_gaussPlus h2]
    · rw [dp_gaussMinus h1, dp_gaussMinus h2]
    · rw [dp_anomaly h1, dp_anomaly h2]
    · intro g; rw [dp_verlinde h1, dp_verlinde h2]
    · intro w; rw [dp_torus h1, dp_torus h2]
    · intro p σ; rw [dp_lens h1, dp_lens h2]
