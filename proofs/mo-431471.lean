import OMAStatements.S_mo_431471
import Mathlib

namespace OMA.S_mo_431471

theorem W16_cext {K : EuclideanField} {z w : ComplexOver K} (h1 : z.re = w.re) (h2 : z.im = w.im) :
    z = w := by
  cases z; cases w; simp only at h1 h2; rw [h1, h2]

theorem W16_cancel (K : EuclideanField) (x : K.carrier) (h : x = K.add x x) : x = K.zero := by
  have h2 : K.add x (K.neg x) = K.add (K.add x x) (K.neg x) := by rw [← h]
  rw [K.add_neg_cancel, K.add_assoc, K.add_neg_cancel, K.add_comm, K.zero_add] at h2
  exact h2.symm

theorem W16_zero_mul (K : EuclideanField) (a : K.carrier) : K.mul K.zero a = K.zero := by
  apply W16_cancel
  conv_lhs => rw [← K.zero_add K.zero]
  rw [K.mul_comm, K.left_distrib, K.mul_comm a]

instance W16iz (K : EuclideanField) : Zero K.carrier := ⟨K.zero⟩
instance W16io (K : EuclideanField) : One K.carrier := ⟨K.one⟩
instance W16ia (K : EuclideanField) : Add K.carrier := ⟨K.add⟩
instance W16in (K : EuclideanField) : Neg K.carrier := ⟨K.neg⟩
instance W16im (K : EuclideanField) : Mul K.carrier := ⟨K.mul⟩
open Classical in
noncomputable instance W16ii (K : EuclideanField) : Inv K.carrier :=
  ⟨fun a => if a = 0 then 0 else K.inv a⟩

open Classical in
noncomputable instance W16F (K : EuclideanField) : Field K.carrier where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  mul := (· * ·)
  one := 1
  inv := Inv.inv
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero a := by show K.add a K.zero = a; rw [K.add_comm]; exact K.zero_add a
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by show K.add (K.neg a) a = K.zero; rw [K.add_comm]; exact K.add_neg_cancel a
  add_comm := K.add_comm
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one a := by show K.mul a K.one = a; rw [K.mul_comm]; exact K.one_mul a
  left_distrib := K.left_distrib
  right_distrib a b c := by
    show K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c)
    rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
  zero_mul := W16_zero_mul K
  mul_zero a := by show K.mul a K.zero = K.zero; rw [K.mul_comm]; exact W16_zero_mul K a
  mul_comm := K.mul_comm
  exists_pair_ne := ⟨K.zero, K.one, K.zero_ne_one⟩
  mul_inv_cancel a ha := by
    show a * (if a = 0 then 0 else K.inv a) = 1
    rw [if_neg ha]
    show K.mul a (K.inv a) = K.one
    rw [K.mul_comm]; exact K.inv_mul_cancel a ha
  inv_zero := by show (if (0 : K.carrier) = 0 then 0 else K.inv 0) = 0; rw [if_pos rfl]
  nnqsmul := _
  qsmul := _

section
variable (K : EuclideanField)
theorem W16_add (a b : K.carrier) : K.add a b = a + b := rfl
theorem W16_mul (a b : K.carrier) : K.mul a b = a * b := rfl
theorem W16_neg (a : K.carrier) : K.neg a = -a := rfl
theorem W16_zero : K.zero = 0 := rfl
theorem W16_one : K.one = 1 := rfl
theorem W16_sub (a b : K.carrier) : sub K a b = a - b := rfl
theorem W16_two : two K = 2 := by show K.add K.one K.one = 2; rw [W16_add, W16_one]; norm_num
end

instance W16sto (K : EuclideanField) : IsStrictTotalOrder K.carrier K.lt where
  trichotomous a b h1 h2 := by
    rcases K.lt_trichotomy a b with h | h | h
    · exact absurd h h1
    · exact h
    · exact absurd h h2
  irrefl := K.lt_irrefl
  trans := K.lt_trans

open Classical in
noncomputable instance W16LO (K : EuclideanField) : LinearOrder K.carrier := linearOrderOfSTO K.lt

theorem W16_lt_iff (K : EuclideanField) (a b : K.carrier) : a < b ↔ K.lt a b := Iff.rfl

theorem W16_add_lt (K : EuclideanField) (a b c : K.carrier) (h : a < b) : c + a < c + b :=
  K.add_lt_add_left a b c h

theorem W16_zero_lt_one (K : EuclideanField) : (0 : K.carrier) < 1 := by
  rcases K.lt_trichotomy K.zero K.one with h | h | h
  · exact h
  · exact absurd h K.zero_ne_one
  · exfalso
    have h1 : (0 : K.carrier) < -1 := by
      have := W16_add_lt K 1 0 (-1) h
      simpa using this
    have h2 := K.mul_pos _ _ h1 h1
    have h3 : (-1 : K.carrier) * -1 = 1 := by ring
    rw [← W16_mul] at h3
    rw [h3] at h2
    exact K.lt_irrefl _ (K.lt_trans _ _ _ h2 h)

instance W16OAM (K : EuclideanField) : IsOrderedAddMonoid K.carrier where
  add_le_add_left a b hab c := by
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · apply le_of_lt; rw [add_comm a c, add_comm b c]; exact W16_add_lt K a b c h

instance W16ZLO (K : EuclideanField) : ZeroLEOneClass K.carrier where
  zero_le_one := le_of_lt (W16_zero_lt_one K)

instance W16SOR (K : EuclideanField) : IsStrictOrderedRing K.carrier :=
  IsStrictOrderedRing.of_mul_pos (fun a b ha hb => K.mul_pos a b ha hb)

theorem W16_part1 : ∀ (K : EuclideanField) (L : RealLieAlgebra K),
      Nonempty (NegDefInvariantForm K L) →
      ∀ (h e f : L.carrier),
        L.bracket h e = L.smul (two K) e →
        L.bracket h f = L.smul (K.neg (two K)) f →
        L.bracket e f = h →
        h = L.zero ∧ e = L.zero ∧ f = L.zero := by
  intro K L ⟨B⟩ h e f he hf hef
  have ke : e = L.zero := by
    have := B.invariant h e e
    rw [he, B.map_smul_left, B.symm e (L.smul (two K) e), B.map_smul_left] at this
    simp only [W16_two, W16_mul, W16_neg] at this
    have h0 : B.form e e = 0 := by linarith
    rcases B.neg_def e with h1 | h1
    · rw [h0] at h1; exact absurd h1 (K.lt_irrefl _)
    · exact h1
  have kf : f = L.zero := by
    have := B.invariant h f f
    rw [hf, B.map_smul_left, B.symm f (L.smul (K.neg (two K)) f), B.map_smul_left] at this
    simp only [W16_two, W16_mul, W16_neg] at this
    have h0 : B.form f f = 0 := by linarith
    rcases B.neg_def f with h1 | h1
    · rw [h0] at h1; exact absurd h1 (K.lt_irrefl _)
    · exact h1
  refine ⟨?_, ke, kf⟩
  rw [← hef, ke]
  have hb : L.bracket L.zero f = L.add (L.bracket L.zero f) (L.bracket L.zero f) := by
    rw [← L.bracket_add_left, L.zero_add]
  generalize L.bracket L.zero f = b at hb
  have h2 := congrArg (fun x => L.add x (L.neg b)) hb
  simp only [L.add_neg_cancel, L.add_assoc] at h2
  rw [h2, L.add_comm, L.zero_add]

section CF
variable {K : EuclideanField}
instance W16cz : Zero (ComplexOver K) := ⟨cZero K⟩
instance W16co : One (ComplexOver K) := ⟨cOne K⟩
instance W16ca : Add (ComplexOver K) := ⟨cAdd K⟩
instance W16cn : Neg (ComplexOver K) := ⟨cNeg K⟩
instance W16cm : Mul (ComplexOver K) := ⟨cMul K⟩
noncomputable instance W16ci : Inv (ComplexOver K) :=
  ⟨fun z => ⟨z.re / (z.re * z.re + z.im * z.im), -z.im / (z.re * z.re + z.im * z.im)⟩⟩

@[simp] theorem W16_re0 : (0 : ComplexOver K).re = 0 := rfl
@[simp] theorem W16_im0 : (0 : ComplexOver K).im = 0 := rfl
@[simp] theorem W16_re1 : (1 : ComplexOver K).re = 1 := rfl
@[simp] theorem W16_im1 : (1 : ComplexOver K).im = 0 := rfl
@[simp] theorem W16_reA (z w : ComplexOver K) : (z + w).re = z.re + w.re := rfl
@[simp] theorem W16_imA (z w : ComplexOver K) : (z + w).im = z.im + w.im := rfl
@[simp] theorem W16_reN (z : ComplexOver K) : (-z).re = -z.re := rfl
@[simp] theorem W16_imN (z : ComplexOver K) : (-z).im = -z.im := rfl
@[simp] theorem W16_reM (z w : ComplexOver K) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem W16_imM (z w : ComplexOver K) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem W16_reI (z : ComplexOver K) :
    z⁻¹.re = z.re / (z.re * z.re + z.im * z.im) := rfl
@[simp] theorem W16_imI (z : ComplexOver K) :
    z⁻¹.im = -z.im / (z.re * z.re + z.im * z.im) := rfl
@[simp] theorem W16_reR (a : K.carrier) : (cOfReal K a).re = a := rfl
@[simp] theorem W16_imR (a : K.carrier) : (cOfReal K a).im = 0 := rfl
@[simp] theorem W16_rei : (cI K).re = 0 := rfl
@[simp] theorem W16_imi : (cI K).im = 1 := rfl
@[simp] theorem W16_reC (z : ComplexOver K) : (cConj K z).re = z.re := rfl
@[simp] theorem W16_imC (z : ComplexOver K) : (cConj K z).im = -z.im := rfl
theorem W16_cZ : cZero K = 0 := rfl
theorem W16_cO : cOne K = 1 := rfl
theorem W16_cA (z w : ComplexOver K) : cAdd K z w = z + w := rfl
theorem W16_cM (z w : ComplexOver K) : cMul K z w = z * w := rfl
theorem W16_cN (z : ComplexOver K) : cNeg K z = -z := rfl

theorem W16c_inv (a : ComplexOver K) (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  have hD : a.re * a.re + a.im * a.im ≠ 0 := by
    intro hD; apply ha
    have h1 : a.re * a.re = 0 := by nlinarith [mul_self_nonneg a.re, mul_self_nonneg a.im]
    have h2 : a.im * a.im = 0 := by nlinarith [mul_self_nonneg a.re, mul_self_nonneg a.im]
    exact W16_cext (by simpa using h1) (by simpa using h2)
  apply W16_cext
  · simp only [W16_reM, W16_reI, W16_imI, W16_re1]
    rw [show a.re * (a.re / (a.re * a.re + a.im * a.im)) - a.im * (-a.im / (a.re * a.re +
      a.im * a.im)) = (a.re * a.re + a.im * a.im) / (a.re * a.re + a.im * a.im) by ring]
    exact div_self hD
  · simp only [W16_imM, W16_reI, W16_imI, W16_im1]; ring

noncomputable instance W16CF : Field (ComplexOver K) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  mul := (· * ·)
  one := 1
  inv := Inv.inv
  add_assoc a b c := W16_cext (by simp; ring) (by simp; ring)
  zero_add a := W16_cext (by simp) (by simp)
  add_zero a := W16_cext (by simp) (by simp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := W16_cext (by simp) (by simp)
  add_comm a b := W16_cext (by simp; ring) (by simp; ring)
  mul_assoc a b c := W16_cext (by simp; ring) (by simp; ring)
  one_mul a := W16_cext (by simp) (by simp)
  mul_one a := W16_cext (by simp) (by simp)
  left_distrib a b c := W16_cext (by simp; ring) (by simp; ring)
  right_distrib a b c := W16_cext (by simp; ring) (by simp; ring)
  zero_mul a := W16_cext (by simp) (by simp)
  mul_zero a := W16_cext (by simp) (by simp)
  mul_comm a b := W16_cext (by simp; ring) (by simp; ring)
  exists_pair_ne := ⟨0, 1, fun h => by
    have := congrArg ComplexOver.re h; simp at this⟩
  mul_inv_cancel := W16c_inv
  inv_zero := W16_cext (by simp) (by simp)
  nnqsmul := _
  qsmul := _

theorem W16_ii : cI K * cI K = -1 := W16_cext (by simp) (by simp)

theorem W16_finSum {α : Type} [AddCommMonoid α] :
    ∀ {n : ℕ} (f : Fin n → α), finSum 0 (· + ·) f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by rw [finSum, W16_finSum, Fin.sum_univ_castSucc]

theorem W16_cfs {n : ℕ} (f : Fin n → ComplexOver K) : finSum (cZero K) (cAdd K) f = ∑ i, f i :=
  W16_finSum f
theorem W16_cfs' {n : ℕ} (f : Fin n → ComplexOver K) : finSum (0 : ComplexOver K) (cAdd K) f = ∑ i, f i :=
  W16_finSum f
theorem W16_rfs' {n : ℕ} (f : Fin n → K.carrier) : finSum (0 : K.carrier) K.add f = ∑ i, f i :=
  W16_finSum f
theorem W16_rfs {n : ℕ} (f : Fin n → K.carrier) : finSum K.zero K.add f = ∑ i, f i :=
  W16_finSum f
end CF

theorem W16_part5 : ∀ (K : EuclideanField),
      (∃ G Ginv : CMat K 2,
        IsInSL2Complex K G ∧
        cMatMul K 2 Ginv G = cMatId K 2 ∧ cMatMul K 2 G Ginv = cMatId K 2 ∧
        cMatMul K 2 G (cMatOfReal K 2 (sl2E K)) =
          cMatMul K 2 (cMatNeg K 2 (cMatOfReal K 2 (sl2E K))) G) ∧
      (∀ G : RMat K 2,
        IsInSL2Real K G →
        rMatMul K 2 G (sl2E K) ≠ rMatMul K 2 (rMatNeg K 2 (sl2E K)) G) := by
  intro K
  refine ⟨⟨fun i j => if i = j then (if i = 0 then cI K else -cI K) else 0,
          fun i j => if i = j then (if i = 0 then -cI K else cI K) else 0, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show cAdd K (cMul K _ _) (cNeg K (cMul K _ _)) = cOne K
    simp only [W16_cA, W16_cM, W16_cN, W16_cO]
    apply W16_cext <;> simp
  · funext i j
    simp only [cMatMul, cMatId, W16_cfs, W16_cfs', Fin.sum_univ_two, W16_cO, W16_cZ, W16_cM]
    fin_cases i <;> fin_cases j <;> apply W16_cext <;> simp
  · funext i j
    simp only [cMatMul, cMatId, W16_cfs, W16_cfs', Fin.sum_univ_two, W16_cO, W16_cZ, W16_cM]
    fin_cases i <;> fin_cases j <;> apply W16_cext <;> simp
  · funext i j
    simp only [cMatMul, cMatNeg, cMatOfReal, sl2E, W16_cfs, W16_cfs', Fin.sum_univ_two, W16_cM, W16_cN]
    fin_cases i <;> fin_cases j <;> apply W16_cext <;> simp [W16_one, W16_zero]
  · intro G hG h
    have h11 := congrFun (congrFun h 1) 1
    have h01 := congrFun (congrFun h 0) 1
    simp only [rMatMul, rMatNeg, sl2E, W16_rfs, W16_rfs', Fin.sum_univ_two, W16_mul, W16_neg, W16_one,
      W16_zero] at h11 h01
    simp at h11 h01
    unfold IsInSL2Real at hG
    simp only [W16_sub, W16_mul, W16_one] at hG
    rw [h11, h01] at hG
    nlinarith [mul_self_nonneg (G 1 1)]

set_option maxHeartbeats 2000000 in
theorem W16_part6 : ∀ (K : EuclideanField),
      ∃ (X₁ X₂ X₃ H E F : RMat K 3) (P Pinv : CMat K 3),
        rMatTrace K 3 X₁ = K.zero ∧ rMatTrace K 3 X₂ = K.zero ∧ rMatTrace K 3 X₃ = K.zero ∧
        rMatComm K 3 X₁ X₂ = X₃ ∧ rMatComm K 3 X₂ X₃ = X₁ ∧ rMatComm K 3 X₃ X₁ = X₂ ∧
        rMatTrace K 3 H = K.zero ∧ rMatTrace K 3 E = K.zero ∧ rMatTrace K 3 F = K.zero ∧
        rMatComm K 3 H E = rMatSmul K 3 (two K) E ∧
        rMatComm K 3 H F = rMatSmul K 3 (K.neg (two K)) F ∧
        rMatComm K 3 E F = H ∧
        E ≠ rMatZero K 3 ∧
        cMatMul K 3 Pinv P = cMatId K 3 ∧ cMatMul K 3 P Pinv = cMatId K 3 ∧
        cMatMul K 3 Pinv
          (cMatMul K 3
            (cMatSmul K 3 (cNeg K (cMul K (cOfReal K (two K)) (cI K))) (cMatOfReal K 3 X₃)) P) =
          cMatOfReal K 3 H ∧
        cMatMul K 3 Pinv
          (cMatMul K 3
            (cMatAdd K 3 (cMatOfReal K 3 X₂) (cMatSmul K 3 (cI K) (cMatOfReal K 3 X₁))) P) =
          cMatOfReal K 3 E ∧
        cMatMul K 3 Pinv
          (cMatMul K 3
            (cMatAdd K 3 (cMatNeg K 3 (cMatOfReal K 3 X₂))
              (cMatSmul K 3 (cI K) (cMatOfReal K 3 X₁))) P) =
          cMatOfReal K 3 F := by
  intro K
  refine ⟨![![0, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]],
    ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]], ![![2, 0, 0], ![0, 0, 0], ![0, 0, -2]],
    ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]], ![![0, 0, 0], ![2, 0, 0], ![0, 2, 0]],
    ![![⟨-2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ![⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩]],
    ![![⟨-1/4, 0⟩, ⟨0, -1/4⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1/2, 0⟩],
      ![⟨1/2, 0⟩, ⟨0, -1/2⟩, ⟨0, 0⟩]], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp only [rMatTrace, W16_rfs, W16_rfs', Fin.sum_univ_three]; simp [W16_zero]
  · simp only [rMatTrace, W16_rfs, W16_rfs', Fin.sum_univ_three]; simp [W16_zero]
  · simp only [rMatTrace, W16_rfs, W16_rfs', Fin.sum_univ_three]; simp [W16_zero]
  · funext i j
    simp only [rMatComm, rMatAdd, rMatNeg, rMatMul, rMatSmul, W16_rfs, W16_rfs', Fin.sum_univ_three,
      W16_add, W16_mul, W16_neg, W16_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf
  · funext i j
    simp only [rMatComm, rMatAdd, rMatNeg, rMatMul, rMatSmul, W16_rfs, W16_rfs', Fin.sum_univ_three,
      W16_add, W16_mul, W16_neg, W16_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf
  · funext i j
    simp only [rMatComm, rMatAdd, rMatNeg, rMatMul, rMatSmul, W16_rfs, W16_rfs', Fin.sum_univ_three,
      W16_add, W16_mul, W16_neg, W16_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf
  · simp only [rMatTrace, W16_rfs, W16_rfs', Fin.sum_univ_three]; simp [W16_zero]
  · simp only [rMatTrace, W16_rfs, W16_rfs', Fin.sum_univ_three]; simp [W16_zero]
  · simp only [rMatTrace, W16_rfs, W16_rfs', Fin.sum_univ_three]; simp [W16_zero]
  · funext i j
    simp only [rMatComm, rMatAdd, rMatNeg, rMatMul, rMatSmul, W16_rfs, W16_rfs', Fin.sum_univ_three,
      W16_add, W16_mul, W16_neg, W16_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf
  · funext i j
    simp only [rMatComm, rMatAdd, rMatNeg, rMatMul, rMatSmul, W16_rfs, W16_rfs', Fin.sum_univ_three,
      W16_add, W16_mul, W16_neg, W16_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf
  · funext i j
    simp only [rMatComm, rMatAdd, rMatNeg, rMatMul, rMatSmul, W16_rfs, W16_rfs', Fin.sum_univ_three,
      W16_add, W16_mul, W16_neg, W16_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [rMatZero, W16_zero] at this
  · funext i j
    simp only [cMatMul, cMatSmul, cMatAdd, cMatNeg, cMatOfReal, cMatId, W16_cfs, W16_cfs',
      Fin.sum_univ_three, W16_cM, W16_cA, W16_cN, W16_cO, W16_cZ]
    fin_cases i <;> fin_cases j <;> apply W16_cext <;> simp [W16_two] <;> norm_num
  · funext i j
    simp only [cMatMul, cMatSmul, cMatAdd, cMatNeg, cMatOfReal, cMatId, W16_cfs, W16_cfs',
      Fin.sum_univ_three, W16_cM, W16_cA, W16_cN, W16_cO, W16_cZ]
    fin_cases i <;> fin_cases j <;> apply W16_cext <;> simp [W16_two] <;> norm_num
  · funext i j
    simp only [cMatMul, cMatSmul, cMatAdd, cMatNeg, cMatOfReal, cMatId, W16_cfs, W16_cfs',
      Fin.sum_univ_three, W16_cM, W16_cA, W16_cN, W16_cO, W16_cZ]
    fin_cases i <;> fin_cases j <;> apply W16_cext <;> simp [W16_two] <;> norm_num
  · funext i j
    simp only [cMatMul, cMatSmul, cMatAdd, cMatNeg, cMatOfReal, cMatId, W16_cfs, W16_cfs',
      Fin.sum_univ_three, W16_cM, W16_cA, W16_cN, W16_cO, W16_cZ]
    fin_cases i <;> fin_cases j <;> apply W16_cext <;> simp [W16_two] <;> norm_num
  · funext i j
    simp only [cMatMul, cMatSmul, cMatAdd, cMatNeg, cMatOfReal, cMatId, W16_cfs, W16_cfs',
      Fin.sum_univ_three, W16_cM, W16_cA, W16_cN, W16_cO, W16_cZ]
    fin_cases i <;> fin_cases j <;> apply W16_cext <;> simp [W16_two] <;> norm_num

section G
variable {K : EuclideanField}
instance W16gz (g : ComplexLieAlgebra K) : Zero g.carrier := ⟨g.zero⟩
instance W16ga (g : ComplexLieAlgebra K) : Add g.carrier := ⟨g.add⟩
instance W16gn (g : ComplexLieAlgebra K) : Neg g.carrier := ⟨g.neg⟩
instance W16gs (g : ComplexLieAlgebra K) : SMul (ComplexOver K) g.carrier := ⟨g.smul⟩

instance W16gAG (g : ComplexLieAlgebra K) : AddCommGroup g.carrier where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  add_assoc := g.add_assoc
  zero_add := g.zero_add
  add_zero a := by show g.add a g.zero = a; rw [g.add_comm]; exact g.zero_add a
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by show g.add (g.neg a) a = g.zero; rw [g.add_comm]; exact g.add_neg_cancel a
  add_comm := g.add_comm

theorem W16g_zs (g : ComplexLieAlgebra K) (x : g.carrier) : g.smul 0 x = g.zero := by
  have h := g.add_smul 0 0 x
  rw [show cAdd K 0 0 = 0 from add_zero (0 : ComplexOver K)] at h
  exact add_left_cancel (a := g.smul 0 x) (h.symm.trans (add_zero _).symm)

theorem W16g_sz (g : ComplexLieAlgebra K) (a : ComplexOver K) : g.smul a g.zero = g.zero := by
  have h := g.smul_add a g.zero g.zero
  rw [g.zero_add] at h
  exact add_left_cancel (a := g.smul a g.zero) (h.symm.trans (add_zero _).symm)

instance W16gM (g : ComplexLieAlgebra K) : Module (ComplexOver K) g.carrier where
  one_smul := g.one_smul
  mul_smul := g.mul_smul
  smul_zero := W16g_sz g
  smul_add := g.smul_add
  add_smul := g.add_smul
  zero_smul := W16g_zs g

variable (g : ComplexLieAlgebra K)
theorem W16_bAl (x y z : g.carrier) : g.bracket (x + y) z = g.bracket x z + g.bracket y z :=
  g.bracket_add_left x y z
theorem W16_bSl (a : ComplexOver K) (x y : g.carrier) : g.bracket (a • x) y = a • g.bracket x y :=
  g.bracket_smul_left a x y
theorem W16_bAs (x y : g.carrier) : g.bracket x y = -g.bracket y x := g.bracket_antisymm x y
theorem W16_bAr (x y z : g.carrier) : g.bracket x (y + z) = g.bracket x y + g.bracket x z := by
  rw [W16_bAs g x (y + z), W16_bAl, W16_bAs g y x, W16_bAs g z x]; abel
theorem W16_bSr (a : ComplexOver K) (x y : g.carrier) : g.bracket x (a • y) = a • g.bracket x y := by
  rw [W16_bAs g x (a • y), W16_bSl, W16_bAs g y x, smul_neg, neg_neg]
theorem W16_bNl (x y : g.carrier) : g.bracket (-x) y = -g.bracket x y := by
  rw [← neg_one_smul (ComplexOver K) x, W16_bSl, neg_one_smul]
theorem W16_bNr (x y : g.carrier) : g.bracket x (-y) = -g.bracket x y := by
  rw [← neg_one_smul (ComplexOver K) y, W16_bSr, neg_one_smul]
theorem W16_bself (x : g.carrier) : g.bracket x x = 0 := g.bracket_self x
end G

theorem W16_part2 : ∀ (K : EuclideanField) (g : ComplexLieAlgebra K) (σ : CompactInvolution K g)
       (t : Sl2Triple K g),
      IsTauSymmetricTriple K g σ t →
      ∃ u₁ u₂ u₃ : g.carrier,
        σ.tau u₁ = u₁ ∧ σ.tau u₂ = u₂ ∧ σ.tau u₃ = u₃ ∧
        g.bracket u₁ u₂ = u₃ ∧ g.bracket u₂ u₃ = u₁ ∧ g.bracket u₃ u₁ = u₂ ∧
        t.h = g.smul (cNeg K (cMul K (cOfReal K (two K)) (cI K))) u₁ ∧
        t.e = g.add u₂ (g.neg (g.smul (cI K) u₃)) ∧
        t.f = g.add (g.neg u₂) (g.neg (g.smul (cI K) u₃)) := by
  intro K g σ t ⟨h1, h2, h3⟩
  have h1' : σ.tau t.h = -t.h := h1
  have h2' : σ.tau t.e = -t.f := h2
  have h3' : σ.tau t.f = -t.e := h3
  have tA : ∀ x y : g.carrier, σ.tau (x + y) = σ.tau x + σ.tau y := σ.map_add
  have tS : ∀ (a : ComplexOver K) (x : g.carrier), σ.tau (a • x) = cConj K a • σ.tau x :=
    σ.map_smul
  have tN : ∀ x : g.carrier, σ.tau (-x) = -σ.tau x := by
    intro x
    rw [← neg_one_smul (ComplexOver K) x, tS]
    have : cConj K (-1) = -1 := W16_cext (by simp) (by simp)
    rw [this, neg_one_smul]
  have he : g.bracket t.h t.e = cOfReal K (two K) • t.e := t.br_he
  have hf : g.bracket t.h t.f = (-cOfReal K (two K)) • t.f := t.br_hf
  have hef : g.bracket t.e t.f = t.h := t.br_ef
  have hfe : g.bracket t.f t.e = -t.h := by rw [W16_bAs, hef]
  have heh : g.bracket t.e t.h = -(cOfReal K (two K) • t.e) := by rw [W16_bAs, he]
  have hfh : g.bracket t.f t.h = -((-cOfReal K (two K)) • t.f) := by rw [W16_bAs, hf]
  refine ⟨(⟨0, 1/2⟩ : ComplexOver K) • t.h, (⟨1/2, 0⟩ : ComplexOver K) • (t.e + -t.f),
    (⟨0, 1/2⟩ : ComplexOver K) • (t.e + t.f), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [tA, tS, tN, h1', h2', h3']
    match_scalars <;> apply W16_cext <;> simp <;> ring
  · simp only [tA, tS, tN, h1', h2', h3']
    match_scalars <;> apply W16_cext <;> simp <;> ring
  · simp only [tA, tS, tN, h1', h2', h3']
    match_scalars <;> apply W16_cext <;> simp <;> ring
  · simp only [W16_bAl, W16_bAr, W16_bSl, W16_bSr, W16_bNl, W16_bNr, he, hf, hef, hfe, heh, hfh,
      W16_bself]
    match_scalars <;> apply W16_cext <;> simp [W16_two] <;> ring
  · simp only [W16_bAl, W16_bAr, W16_bSl, W16_bSr, W16_bNl, W16_bNr, he, hf, hef, hfe, heh, hfh,
      W16_bself]
    match_scalars <;> apply W16_cext <;> simp [W16_two] <;> ring
  · simp only [W16_bAl, W16_bAr, W16_bSl, W16_bSr, W16_bNl, W16_bNr, he, hf, hef, hfe, heh, hfh,
      W16_bself]
    match_scalars <;> apply W16_cext <;> simp [W16_two] <;> ring
  · show t.h = (cNeg K (cMul K (cOfReal K (two K)) (cI K))) • ((⟨0, 1/2⟩ : ComplexOver K) • t.h)
    match_scalars <;> apply W16_cext <;> simp [W16_two, W16_cN, W16_cM] <;> ring
  · show t.e = (⟨1/2, 0⟩ : ComplexOver K) • (t.e + -t.f) +
      -(cI K • ((⟨0, 1/2⟩ : ComplexOver K) • (t.e + t.f)))
    match_scalars <;> apply W16_cext <;> simp [W16_two, W16_cN, W16_cM] <;> ring
  · show t.f = -((⟨1/2, 0⟩ : ComplexOver K) • (t.e + -t.f)) +
      -(cI K • ((⟨0, 1/2⟩ : ComplexOver K) • (t.e + t.f)))
    match_scalars <;> apply W16_cext <;> simp [W16_two, W16_cN, W16_cM] <;> ring

open scoped Matrix

section MB
variable {K : EuclideanField}

instance W16sr : StarRing (ComplexOver K) where
  star := cConj K
  star_involutive := fun z => W16_cext (show (cConj K (cConj K z)).re = z.re by simp)
    (show (cConj K (cConj K z)).im = z.im by simp)
  star_mul := fun a b => W16_cext (show (cConj K (a * b)).re = (cConj K b * cConj K a).re by
      simp; ring) (show (cConj K (a * b)).im = (cConj K b * cConj K a).im by simp; ring)
  star_add := fun a b => W16_cext (show (cConj K (a + b)).re = (cConj K a + cConj K b).re by
      simp) (show (cConj K (a + b)).im = (cConj K a + cConj K b).im by simp; ring)

theorem W16_star (z : ComplexOver K) : star z = cConj K z := rfl

theorem W16_mm {n : ℕ} (A B : CMat K n) :
    Matrix.of (cMatMul K n A B) = Matrix.of A * Matrix.of B := by
  ext i j; simp only [cMatMul, W16_cfs, Matrix.of_apply, Matrix.mul_apply, W16_cM]
theorem W16_mid {n : ℕ} : Matrix.of (cMatId K n) = 1 := by
  ext i j; simp only [cMatId, Matrix.of_apply, Matrix.one_apply, W16_cO, W16_cZ]
theorem W16_msm {n : ℕ} (c : ComplexOver K) (A : CMat K n) :
    Matrix.of (cMatSmul K n c A) = c • Matrix.of A := by
  ext i j; simp only [cMatSmul, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, W16_cM]
theorem W16_mng {n : ℕ} (A : CMat K n) : Matrix.of (cMatNeg K n A) = -Matrix.of A := by
  ext i j; simp only [cMatNeg, Matrix.of_apply, Matrix.neg_apply, W16_cN]
theorem W16_mad {n : ℕ} (A B : CMat K n) :
    Matrix.of (cMatAdd K n A B) = Matrix.of A + Matrix.of B := by
  ext i j; simp only [cMatAdd, Matrix.of_apply, Matrix.add_apply, W16_cA]
theorem W16_mct {n : ℕ} (A : CMat K n) :
    Matrix.of (cMatConjTranspose K n A) = (Matrix.of A)ᴴ := by
  ext i j; simp only [cMatConjTranspose, Matrix.of_apply, Matrix.conjTranspose_apply, W16_star]

def W16reH : ComplexOver K →+ K.carrier where
  toFun := ComplexOver.re
  map_zero' := rfl
  map_add' := fun _ _ => rfl
def W16imH : ComplexOver K →+ K.carrier where
  toFun := ComplexOver.im
  map_zero' := rfl
  map_add' := fun _ _ => rfl
theorem W16_reSum {ι : Type} (s : Finset ι) (f : ι → ComplexOver K) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := map_sum W16reH f s
theorem W16_imSum {ι : Type} (s : Finset ι) (f : ι → ComplexOver K) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := map_sum W16imH f s
end MB

theorem W16_part4 : ∀ (K : EuclideanField) (n : Nat), 1 ≤ n →
      ∀ (u₁ u₂ u₃ v₁ v₂ v₃ : CMat K n),
        IsInSu K n u₁ → IsInSu K n u₂ → IsInSu K n u₃ →
        IsInSu K n v₁ → IsInSu K n v₂ → IsInSu K n v₃ →
        IsSchurIrreducible K n (fun A => A = u₁ ∨ A = u₂ ∨ A = u₃) →
        (∃ G Ginv : CMat K n,
          cMatMul K n Ginv G = cMatId K n ∧ cMatMul K n G Ginv = cMatId K n ∧
          cMatMul K n G u₁ = cMatMul K n v₁ G ∧
          cMatMul K n G u₂ = cMatMul K n v₂ G ∧
          cMatMul K n G u₃ = cMatMul K n v₃ G) →
        ∃ U : CMat K n,
          IsUnitary K n U ∧
          cMatMul K n U u₁ = cMatMul K n v₁ U ∧
          cMatMul K n U u₂ = cMatMul K n v₂ U ∧
          cMatMul K n U u₃ = cMatMul K n v₃ U := by
  intro K n hn u₁ u₂ u₃ v₁ v₂ v₃ hu₁ hu₂ hu₃ hv₁ hv₂ hv₃ hS ⟨G, Gi, hGi1, hGi2, hc₁, hc₂, hc₃⟩
  have sk : ∀ A : CMat K n, IsInSu K n A → (Matrix.of A)ᴴ = -Matrix.of A := by
    intro A hA
    rw [← W16_mct, ← W16_mng, hA.1]
  have key : ∀ u v : CMat K n, IsInSu K n u → IsInSu K n v →
      cMatMul K n G u = cMatMul K n v G →
      cMatMul K n (cMatMul K n (cMatConjTranspose K n G) G) u =
        cMatMul K n u (cMatMul K n (cMatConjTranspose K n G) G) := by
    intro u v hu hv h
    apply Matrix.of.injective
    have h' := congrArg Matrix.of h
    rw [W16_mm, W16_mm] at h'
    have h'' := congrArg Matrix.conjTranspose h'
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, sk u hu, sk v hv] at h''
    simp only [W16_mm, W16_mct]
    rw [Matrix.mul_assoc, h', ← Matrix.mul_assoc]
    have : (Matrix.of G)ᴴ * Matrix.of v = Matrix.of u * (Matrix.of G)ᴴ := by
      rw [Matrix.neg_mul, Matrix.mul_neg] at h''
      exact (neg_inj.mp h'').symm
    rw [this, Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := hS (cMatMul K n (cMatConjTranspose K n G) G) (by
    rintro A (rfl | rfl | rfl)
    · exact key _ v₁ hu₁ hv₁ hc₁
    · exact key _ v₂ hu₂ hv₂ hc₂
    · exact key _ v₃ hu₃ hv₃ hc₃)
  have hc' := congrArg Matrix.of hc
  rw [W16_mm, W16_mct, W16_msm, W16_mid] at hc'
  have i0 : Fin n := ⟨0, by omega⟩
  have hc0 := congrFun (congrFun hc' i0) i0
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply, W16_star] at hc0
  have hre : c.re = ∑ k, ((G k i0).re * (G k i0).re + (G k i0).im * (G k i0).im) := by
    rw [← hc0, W16_reSum]; apply Finset.sum_congr rfl; intro k _; simp <;> ring
  have him : c.im = 0 := by
    rw [← hc0, W16_imSum]; apply Finset.sum_eq_zero; intro k _; simp <;> ring
  have hpos : (0 : K.carrier) < c.re := by
    rw [hre]
    by_contra hneg
    have hneg := le_of_not_gt hneg
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        add_nonneg (mul_self_nonneg (G k i0).re) (mul_self_nonneg (G k i0).im))).mp
      (le_antisymm hneg (Finset.sum_nonneg (fun k _ =>
        add_nonneg (mul_self_nonneg (G k i0).re) (mul_self_nonneg (G k i0).im))))
    have hG0 : ∀ k, G k i0 = 0 := by
      intro k
      have := hz k (Finset.mem_univ _)
      have a1 := mul_self_nonneg (G k i0).re
      have a2 := mul_self_nonneg (G k i0).im
      have hr : (G k i0).re * (G k i0).re = 0 := by linarith
      have hi : (G k i0).im * (G k i0).im = 0 := by linarith
      exact W16_cext (mul_self_eq_zero.mp hr) (mul_self_eq_zero.mp hi)
    have h1 := congrArg Matrix.of hGi1
    rw [W16_mm, W16_mid] at h1
    have := congrFun (congrFun h1 i0) i0
    simp only [Matrix.mul_apply, Matrix.of_apply, hG0, mul_zero, Finset.sum_const_zero,
      Matrix.one_apply_eq] at this
    exact zero_ne_one this
  have hpos' : K.lt K.zero c.re := hpos
  have hs0 : (0 : K.carrier) < K.sqrt c.re hpos' := K.sqrt_pos c.re hpos'
  have hss : K.sqrt c.re hpos' * K.sqrt c.re hpos' = c.re := K.sqrt_sq c.re hpos'
  have hsne : K.sqrt c.re hpos' ≠ 0 := ne_of_gt hs0
  set s := K.sqrt c.re hpos' with hs_def
  set w : ComplexOver K := ⟨s⁻¹, 0⟩ with hw_def
  have hcw : c = ⟨c.re, 0⟩ := W16_cext rfl him
  have hww : star w * w * c = 1 := by
    rw [hcw]; apply W16_cext
    · simp [W16_star, hw_def]; rw [← hss]; field_simp
    · simp [W16_star, hw_def]
  have hws : w * ⟨s, 0⟩ = 1 := by
    apply W16_cext
    · simp [hw_def]; field_simp
    · simp [hw_def]
  refine ⟨fun i j => w * G i j, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals apply Matrix.of.injective
  all_goals simp only [W16_mm, W16_mct, W16_mid]
  all_goals have hU : Matrix.of (fun i j => w * G i j) = w • Matrix.of G := by ext i j; rfl
  all_goals rw [hU]
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc', smul_smul,
      hww, one_smul]
  · have hUU : (w • Matrix.of G)ᴴ * (w • Matrix.of G) = 1 := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc', smul_smul,
        hww, one_smul]
    have hR : (w • Matrix.of G) * ((⟨s, 0⟩ : ComplexOver K) • Matrix.of Gi) = 1 := by
      have h2 := congrArg Matrix.of hGi2
      rw [W16_mm, W16_mid] at h2
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2, hws, one_smul]
    have : (w • Matrix.of G)ᴴ = (⟨s, 0⟩ : ComplexOver K) • Matrix.of Gi := by
      calc (w • Matrix.of G)ᴴ = (w • Matrix.of G)ᴴ * ((w • Matrix.of G) *
            ((⟨s, 0⟩ : ComplexOver K) • Matrix.of Gi)) := by rw [hR, Matrix.mul_one]
        _ = (⟨s, 0⟩ : ComplexOver K) • Matrix.of Gi := by rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [this, hR]
  · have h := congrArg Matrix.of hc₁
    rw [W16_mm, W16_mm] at h
    rw [Matrix.smul_mul, h, Matrix.mul_smul]
  · have h := congrArg Matrix.of hc₂
    rw [W16_mm, W16_mm] at h
    rw [Matrix.smul_mul, h, Matrix.mul_smul]
  · have h := congrArg Matrix.of hc₃
    rw [W16_mm, W16_mm] at h
    rw [Matrix.smul_mul, h, Matrix.mul_smul]

section P3
variable {K : EuclideanField}

theorem W16_cRm (a b : K.carrier) : cOfReal K a * cOfReal K b = cOfReal K (a * b) :=
  W16_cext (by simp) (by simp)
theorem W16_cRa (a b : K.carrier) : cOfReal K a + cOfReal K b = cOfReal K (a + b) :=
  W16_cext (by simp) (by simp)
theorem W16_cRs (a b : K.carrier) : cOfReal K a - cOfReal K b = cOfReal K (a - b) :=
  W16_cext (by rw [sub_eq_add_neg, sub_eq_add_neg]; simp) (by rw [sub_eq_add_neg]; simp)
theorem W16_cR0 : cOfReal K 0 = 0 := rfl
theorem W16_conjR (a : K.carrier) : cConj K (cOfReal K a) = cOfReal K a :=
  W16_cext (by simp) (by simp)
theorem W16_of {n : ℕ} (A : Matrix (Fin n) (Fin n) (ComplexOver K)) : Matrix.of A = A := rfl

theorem W16_npos (n b : ℕ) (h : b + 1 < n) :
    K.lt K.zero (((b : K.carrier) + 1) * ((n : K.carrier) - 1 - (b : K.carrier))) := by
  have h' : ((b : K.carrier) + 1) < (n : K.carrier) := by exact_mod_cast h
  have h0 : (0 : K.carrier) ≤ (b : K.carrier) := Nat.cast_nonneg b
  show (0 : K.carrier) < _
  apply mul_pos <;> linarith

noncomputable def W16cs (K : EuclideanField) (n b : ℕ) : K.carrier :=
  if h : b + 1 < n then K.sqrt _ (W16_npos n b h) else 0

theorem W16_cs_sq (n b : ℕ) (h : b + 1 < n) :
    W16cs K n b * W16cs K n b = ((b : K.carrier) + 1) * ((n : K.carrier) - 1 - (b : K.carrier)) := by
  unfold W16cs; rw [dif_pos h]; exact K.sqrt_sq _ _
theorem W16_cs_ne (n b : ℕ) (h : b + 1 < n) : W16cs K n b ≠ 0 := by
  unfold W16cs; rw [dif_pos h]; exact ne_of_gt (K.sqrt_pos _ _)
theorem W16_cs_out (n b : ℕ) (h : ¬ b + 1 < n) : W16cs K n b = 0 := by
  unfold W16cs; rw [dif_neg h]

noncomputable def W16S (K : EuclideanField) (n : ℕ) : Matrix (Fin n) (Fin n) (ComplexOver K) :=
  Matrix.of fun i j => if (j : ℕ) = (i : ℕ) + 1 then cOfReal K (W16cs K n i) else 0
noncomputable def W16T (K : EuclideanField) (n : ℕ) : Matrix (Fin n) (Fin n) (ComplexOver K) :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) + 1 then cOfReal K (W16cs K n j) else 0
noncomputable def W16d (K : EuclideanField) (n : ℕ) (i : Fin n) : ComplexOver K :=
  cOfReal K (((n : K.carrier) - 1) / 2 - ((i : ℕ) : K.carrier))
noncomputable def W16Z (K : EuclideanField) (n : ℕ) : Matrix (Fin n) (Fin n) (ComplexOver K) :=
  Matrix.diagonal (W16d K n)

theorem W16_mulS (n : ℕ) (A : Matrix (Fin n) (Fin n) (ComplexOver K)) (i j : Fin n) :
    (A * W16S K n) i j = if h : 0 < (j : ℕ) then
      A i ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ *
        cOfReal K (W16cs K n ((j : ℕ) - 1)) else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩]
    · simp only [W16S, Matrix.of_apply, Fin.val_mk]
      rw [if_pos (by omega)]
    · intro k _ hk
      simp only [W16S, Matrix.of_apply]
      rw [if_neg, mul_zero]
      intro e; exact hk (Fin.ext (by simp only [Fin.val_mk]; omega))
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro k _
    simp only [W16S, Matrix.of_apply]
    rw [if_neg, mul_zero]
    omega

theorem W16_mulT (n : ℕ) (A : Matrix (Fin n) (Fin n) (ComplexOver K)) (i j : Fin n) :
    (A * W16T K n) i j = if h : (j : ℕ) + 1 < n then
      A i ⟨(j : ℕ) + 1, h⟩ * cOfReal K (W16cs K n j) else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, h⟩]
    · simp only [W16T, Matrix.of_apply, Fin.val_mk, if_true]
    · intro k _ hk
      simp only [W16T, Matrix.of_apply]
      rw [if_neg, mul_zero]
      intro e; exact hk (Fin.ext (by simp only [Fin.val_mk]; omega))
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro k _
    simp only [W16T, Matrix.of_apply]
    have := k.isLt
    rw [if_neg, mul_zero]
    omega

theorem W16_Smul (n : ℕ) (A : Matrix (Fin n) (Fin n) (ComplexOver K)) (i j : Fin n) :
    (W16S K n * A) i j = if h : (i : ℕ) + 1 < n then
      cOfReal K (W16cs K n i) * A ⟨(i : ℕ) + 1, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩]
    · simp only [W16S, Matrix.of_apply, Fin.val_mk, if_true]
    · intro k _ hk
      simp only [W16S, Matrix.of_apply]
      rw [if_neg, zero_mul]
      intro e; exact hk (Fin.ext (by simp only [Fin.val_mk]; omega))
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro k _
    simp only [W16S, Matrix.of_apply]
    have := k.isLt
    rw [if_neg, zero_mul]
    omega

theorem W16_STd (n : ℕ) (i : Fin n) :
    (W16S K n * W16T K n) i i = cOfReal K (W16cs K n i * W16cs K n i) := by
  rw [W16_mulT]
  split_ifs with h
  · simp only [W16S, Matrix.of_apply, Fin.val_mk, if_true]
    rw [W16_cRm]
  · rw [W16_cs_out n i h, mul_zero, W16_cR0]

theorem W16_TSd (n : ℕ) (i : Fin n) :
    (W16T K n * W16S K n) i i = if 0 < (i : ℕ) then
      cOfReal K (W16cs K n ((i : ℕ) - 1) * W16cs K n ((i : ℕ) - 1)) else 0 := by
  rw [W16_mulS]
  split_ifs with h
  · simp only [W16T, Matrix.of_apply, Fin.val_mk]
    rw [if_pos (by omega), W16_cRm]
  · rfl

theorem W16_STo (n : ℕ) (i j : Fin n) (hij : i ≠ j) : (W16S K n * W16T K n) i j = 0 := by
  rw [W16_mulT]
  split_ifs with h
  · simp only [W16S, Matrix.of_apply, Fin.val_mk]
    rw [if_neg, zero_mul]
    intro e; exact hij (Fin.ext (by omega))
  · rfl

theorem W16_TSo (n : ℕ) (i j : Fin n) (hij : i ≠ j) : (W16T K n * W16S K n) i j = 0 := by
  rw [W16_mulS]
  split_ifs with h
  · simp only [W16T, Matrix.of_apply, Fin.val_mk]
    rw [if_neg, zero_mul]
    intro e; exact hij (Fin.ext (by omega))
  · rfl

theorem W16_R1 (n : ℕ) : W16Z K n * W16S K n = W16S K n * W16Z K n + W16S K n := by
  ext i j
  simp only [W16Z, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, W16S,
    Matrix.of_apply]
  split_ifs with h
  · unfold W16d
    rw [W16_cRm, W16_cRm, W16_cRa]
    have hj : ((j : ℕ) : K.carrier) = ((i : ℕ) : K.carrier) + 1 := by rw [h]; push_cast; ring
    rw [hj]; congr 1; ring
  · simp

theorem W16_R2 (n : ℕ) : W16Z K n * W16T K n = W16T K n * W16Z K n - W16T K n := by
  ext i j
  simp only [W16Z, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply, W16T,
    Matrix.of_apply]
  split_ifs with h
  · unfold W16d
    rw [W16_cRm, W16_cRm, W16_cRs]
    have hi : ((i : ℕ) : K.carrier) = ((j : ℕ) : K.carrier) + 1 := by rw [h]; push_cast; ring
    rw [hi]; congr 1; ring
  · simp

theorem W16_R3 (n : ℕ) : W16S K n * W16T K n = W16T K n * W16S K n + (W16Z K n + W16Z K n) := by
  ext i j
  rw [Matrix.add_apply, Matrix.add_apply]
  by_cases hij : i = j
  · subst hij
    rw [W16_STd, W16_TSd]
    simp only [W16Z, Matrix.diagonal_apply_eq]
    unfold W16d
    rw [W16_cRa]
    have hi := i.isLt
    by_cases h1 : (i : ℕ) + 1 < n
    · rw [W16_cs_sq n i h1]
      split_ifs with h2
      · rw [W16_cs_sq n ((i : ℕ) - 1) (by omega), W16_cRa]
        have hc : (((i : ℕ) - 1 : ℕ) : K.carrier) = ((i : ℕ) : K.carrier) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hc]; congr 1; ring
      · rw [zero_add]
        have hi0 : ((i : ℕ) : K.carrier) = 0 := by rw [show (i : ℕ) = 0 by omega]; simp
        rw [hi0]; congr 1; ring
    · rw [W16_cs_out n i h1]
      have hn' : n = (i : ℕ) + 1 := by omega
      have hn : (n : K.carrier) = ((i : ℕ) : K.carrier) + 1 := by exact_mod_cast hn'
      split_ifs with h2
      · rw [W16_cs_sq n ((i : ℕ) - 1) (by omega), W16_cRa]
        have hc : (((i : ℕ) - 1 : ℕ) : K.carrier) = ((i : ℕ) : K.carrier) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hc, hn]; congr 1; ring
      · rw [zero_add]
        have hi0 : ((i : ℕ) : K.carrier) = 0 := by rw [show (i : ℕ) = 0 by omega]; simp
        rw [hn, hi0]; congr 1; ring
  · rw [W16_STo n i j hij, W16_TSo n i j hij]
    simp only [W16Z, Matrix.diagonal_apply_ne _ hij]
    simp

theorem W16_Sct (n : ℕ) : (W16S K n)ᴴ = W16T K n := by
  ext i j
  simp only [Matrix.conjTranspose_apply, W16S, W16T, Matrix.of_apply]
  split_ifs with h
  · rw [W16_star, W16_conjR]
  · simp

theorem W16_Tct (n : ℕ) : (W16T K n)ᴴ = W16S K n := by
  rw [← W16_Sct, Matrix.conjTranspose_conjTranspose]

theorem W16_Zct (n : ℕ) : (W16Z K n)ᴴ = W16Z K n := by
  rw [W16Z, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  show cConj K (W16d K n i) = W16d K n i
  exact W16_conjR _

theorem W16_trZ (n : ℕ) :
    ∑ i : Fin n, (((n : K.carrier) - 1) / 2 - ((i : ℕ) : K.carrier)) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (∑ i : Fin n, ((i : ℕ) : K.carrier)) * 2 = (n : K.carrier) * ((n : K.carrier) - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℕ) : K.carrier)) n]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have := Finset.sum_range_id_mul_two n
      have h' := congrArg (fun m : ℕ => (m : K.carrier)) this
      simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h'
      rw [h', Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  linear_combination (-1 / 2 : K.carrier) * h1

theorem W16_sumd (n : ℕ) : ∑ i : Fin n, W16d K n i = 0 := by
  apply W16_cext
  · rw [W16_reSum]; simp only [W16d, W16_reR, W16_re0]; exact W16_trZ n
  · rw [W16_imSum]; simp [W16d]

end P3

theorem W16_part3 : ∀ (K : EuclideanField) (n : Nat), 2 ≤ n →
      ∃ u₁ u₂ u₃ : CMat K n,
        IsInSu K n u₁ ∧ IsInSu K n u₂ ∧ IsInSu K n u₃ ∧
        cMatComm K n u₁ u₂ = u₃ ∧ cMatComm K n u₂ u₃ = u₁ ∧ cMatComm K n u₃ u₁ = u₂ ∧
        IsSchurIrreducible K n (fun A => A = u₁ ∨ A = u₂ ∨ A = u₃) := by
  intro K n hn
  have R1 := W16_R1 (K := K) n
  have R2 := W16_R2 (K := K) n
  have R3 := W16_R3 (K := K) n
  refine ⟨Matrix.of.symm ((⟨0, -1/2⟩ : ComplexOver K) • (W16S K n + W16T K n)),
    Matrix.of.symm ((⟨1/2, 0⟩ : ComplexOver K) • (W16T K n - W16S K n)),
    Matrix.of.symm ((⟨0, -1⟩ : ComplexOver K) • W16Z K n),
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · apply Matrix.of.injective
    simp only [W16_mct, W16_mng, Equiv.apply_symm_apply]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, W16_Sct, W16_Tct]
    match_scalars <;> apply W16_cext <;> simp [W16_star] <;> ring
  · unfold cMatTrace; rw [W16_cfs, W16_cZ]
    apply Finset.sum_eq_zero; intro i _
    simp [Matrix.of_symm_apply, Matrix.smul_apply, Matrix.add_apply, W16S, W16T]
  · apply Matrix.of.injective
    simp only [W16_mct, W16_mng, Equiv.apply_symm_apply]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, W16_Sct, W16_Tct]
    match_scalars <;> apply W16_cext <;> simp [W16_star] <;> ring
  · unfold cMatTrace; rw [W16_cfs, W16_cZ]
    apply Finset.sum_eq_zero; intro i _
    simp [Matrix.of_symm_apply, Matrix.smul_apply, Matrix.sub_apply, W16S, W16T]
  · apply Matrix.of.injective
    simp only [W16_mct, W16_mng, Equiv.apply_symm_apply]
    rw [Matrix.conjTranspose_smul, W16_Zct]
    match_scalars <;> apply W16_cext <;> simp [W16_star] <;> ring
  · unfold cMatTrace; rw [W16_cfs, W16_cZ]
    simp only [Matrix.of_symm_apply, Matrix.smul_apply, W16Z, Matrix.diagonal_apply_eq, smul_eq_mul]
    rw [← Finset.mul_sum, W16_sumd, mul_zero]
  · apply Matrix.of.injective
    simp only [cMatComm, W16_mad, W16_mng, W16_mm, Equiv.apply_symm_apply]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, smul_add, smul_sub, R1, R2, R3]
    match_scalars <;> apply W16_cext <;> simp <;> ring
  · apply Matrix.of.injective
    simp only [cMatComm, W16_mad, W16_mng, W16_mm, Equiv.apply_symm_apply]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, smul_add, smul_sub, R1, R2, R3]
    match_scalars <;> apply W16_cext <;> simp <;> ring
  · apply Matrix.of.injective
    simp only [cMatComm, W16_mad, W16_mng, W16_mm, Equiv.apply_symm_apply]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, smul_add, smul_sub, R1, R2, R3]
    match_scalars <;> apply W16_cext <;> simp <;> ring
  · intro M hM
    set M' : Matrix (Fin n) (Fin n) (ComplexOver K) := Matrix.of M with hM'
    have ex : ∀ A : CMat K n,
        (A = Matrix.of.symm ((⟨0, -1/2⟩ : ComplexOver K) • (W16S K n + W16T K n)) ∨
         A = Matrix.of.symm ((⟨1/2, 0⟩ : ComplexOver K) • (W16T K n - W16S K n)) ∨
         A = Matrix.of.symm ((⟨0, -1⟩ : ComplexOver K) • W16Z K n)) →
         M' * Matrix.of A = Matrix.of A * M' := by
      intro A hA
      have := congrArg Matrix.of (hM A hA)
      rw [W16_mm, W16_mm, ← hM'] at this
      exact this
    have canc : ∀ (a : ComplexOver K) (X Y : Matrix (Fin n) (Fin n) (ComplexOver K)), a ≠ 0 →
        M' * (a • X) = (a • X) * M' → M' * X = X * M' := by
      intro a X Y ha h
      rw [Matrix.mul_smul, Matrix.smul_mul] at h
      have := congrArg (fun Z => a⁻¹ • Z) h
      simp only [inv_smul_smul₀ ha] at this
      exact this
    have ne1 : (⟨0, -1/2⟩ : ComplexOver K) ≠ 0 := by
      intro h; have := congrArg ComplexOver.im h; simp at this
    have ne2 : (⟨1/2, 0⟩ : ComplexOver K) ≠ 0 := by
      intro h; have := congrArg ComplexOver.re h; simp at this
    have ne3 : (⟨0, -1⟩ : ComplexOver K) ≠ 0 := by
      intro h; have := congrArg ComplexOver.im h; simp at this
    have e1' := ex _ (Or.inl rfl)
    have e2' := ex _ (Or.inr (Or.inl rfl))
    have eZ' := ex _ (Or.inr (Or.inr rfl))
    simp only [Equiv.apply_symm_apply] at e1' e2' eZ'
    have e1 := canc _ _ M' ne1 e1'
    have e2 := canc _ _ M' ne2 e2'
    have eZ := canc _ _ M' ne3 eZ'
    have eS : M' * W16S K n = W16S K n * M' := by
      rw [Matrix.mul_add, Matrix.add_mul] at e1
      rw [Matrix.mul_sub, Matrix.sub_mul] at e2
      calc M' * W16S K n = (⟨1/2, 0⟩ : ComplexOver K) •
            ((M' * W16S K n + M' * W16T K n) - (M' * W16T K n - M' * W16S K n)) := by
            match_scalars <;> apply W16_cext <;> simp <;> ring
        _ = (⟨1/2, 0⟩ : ComplexOver K) •
            ((W16S K n * M' + W16T K n * M') - (W16T K n * M' - W16S K n * M')) := by
            rw [e1, e2]
        _ = W16S K n * M' := by
            match_scalars <;> apply W16_cext <;> simp <;> ring
    have hoff : ∀ i j : Fin n, i ≠ j → M' i j = 0 := by
      intro i j hij
      have h := congrFun (congrFun eZ i) j
      simp only [W16Z, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      have hd : W16d K n j - W16d K n i ≠ 0 := by
        unfold W16d
        rw [W16_cRs]
        intro h0
        have h3 := congrArg ComplexOver.re h0
        simp only [W16_reR, W16_re0] at h3
        have h4 : ((i : ℕ) : K.carrier) = ((j : ℕ) : K.carrier) := by linarith
        exact hij (Fin.ext (Nat.cast_injective h4))
      have h5 : M' i j * (W16d K n j - W16d K n i) = 0 := by rw [mul_sub, h]; ring
      rcases mul_eq_zero.mp h5 with h6 | h6
      · exact h6
      · exact absurd h6 hd
    have hdiag : ∀ b (hb : b + 1 < n), M' ⟨b, by omega⟩ ⟨b, by omega⟩ = M' ⟨b + 1, hb⟩ ⟨b + 1, hb⟩ := by
      intro b hb
      have h := congrFun (congrFun eS ⟨b, by omega⟩) ⟨b + 1, hb⟩
      rw [W16_mulS, W16_Smul] at h
      simp only [Fin.val_mk] at h
      rw [dif_pos (by omega), dif_pos hb] at h
      simp only [Nat.add_sub_cancel] at h
      have hc : cOfReal K (W16cs K n b) ≠ 0 := by
        intro h0; have h3 := congrArg ComplexOver.re h0
        simp only [W16_reR, W16_re0] at h3
        exact W16_cs_ne n b hb h3
      rw [mul_comm] at h
      exact mul_left_cancel₀ hc h
    have hind : ∀ b (hb : b < n), M' ⟨b, hb⟩ ⟨b, hb⟩ = M' ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      intro b
      induction b with
      | zero => intro hb; rfl
      | succ b ih => intro hb; rw [← hdiag b hb]; exact ih (by omega)
    refine ⟨M' ⟨0, by omega⟩ ⟨0, by omega⟩, ?_⟩
    apply Matrix.of.injective
    rw [W16_msm, W16_mid]
    ext i j
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, mul_one]; exact hind i i.isLt
    · rw [if_neg hij, mul_zero]; exact hoff i j hij

end OMA.S_mo_431471

open OMA.S_mo_431471

theorem OMA.solution : type_of% @OMA.S_mo_431471.main :=
  ⟨W16_part1, W16_part2, W16_part3, W16_part4, W16_part5, W16_part6⟩
