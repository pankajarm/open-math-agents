import OMAStatements.S_mo_464660

namespace OMA.S_mo_464660_Proof

open OMA.S_mo_464660

/-! ### Part 1: Smooth family `F_4 ~> F_0` and Birkhoff trivialization -/

private lemma birkhoffC_regInf :
    IsRegInf birkhoffC.a ∧ IsRegInf birkhoffC.b ∧ IsRegInf birkhoffC.c ∧ IsRegInf birkhoffC.d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk; dsimp [birkhoffC, laurMono]; rw [if_neg (by omega)]
  · intro k _; rfl
  · intro k hk; dsimp [birkhoffC, laurMono]; rw [if_neg (by omega)]
  · intro k hk; dsimp [birkhoffC, laurMono]; rw [if_neg (by omega)]

private lemma birkhoffA_reg0 :
    IsReg0 birkhoffA.a ∧ IsReg0 birkhoffA.b ∧ IsReg0 birkhoffA.c ∧ IsReg0 birkhoffA.d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _; rfl
  · intro k hk; dsimp [birkhoffA, laurMono]; rw [if_neg (by omega)]
  · intro k hk; dsimp [birkhoffA, laurMono]; rw [if_neg (by omega)]
  · intro k hk; dsimp [birkhoffA, laurMono]; rw [if_neg (by omega)]

private lemma glueE_b_evalZero (k : Int) : polyEvalZero (glueE.b k) = 0 := by
  dsimp [glueE, laurMono, polyEvalZero]
  split
  · rfl
  · rfl

private lemma birkhoff_eval (z zInv t : Int) (hz : z * zInv = 1) :
    mat2IntDet (glueEval z zInv t) = 1 ∧
    mat2IntDet (birkhoffCEval zInv t) = t ∧
    mat2IntDet (birkhoffAEval z t) = t ∧
    mat2IntMul (glueEval z zInv t) (birkhoffCEval zInv t) = birkhoffAEval z t := by
  have hsq : zInv * zInv * (z * z) = 1 := by
    have h1 : zInv * z = 1 := by rw [Int.mul_comm, hz]
    calc zInv * zInv * (z * z)
        = zInv * ((zInv * z) * z) := by rw [Int.mul_assoc, Int.mul_assoc]
      _ = zInv * (1 * z) := by rw [h1]
      _ = zInv * z := by rw [Int.one_mul]
      _ = 1 := h1
  have hsq2 : z * z * (zInv * zInv) = 1 := by
    rw [Int.mul_comm, hsq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [mat2IntDet, glueEval]
    rw [hsq, Int.mul_zero, Int.sub_zero]
  · dsimp [mat2IntDet, birkhoffCEval]
    rw [Int.mul_one, Int.zero_mul, Int.sub_zero]
  · dsimp [mat2IntDet, birkhoffAEval]
    rw [Int.zero_mul, Int.mul_neg, Int.mul_one, Int.sub_neg, Int.zero_add]
  · dsimp [mat2IntMul, glueEval, birkhoffCEval, birkhoffAEval]
    congr 1
    · rw [Int.mul_neg, Int.mul_comm (zInv * zInv) t, ← Int.sub_eq_add_neg, Int.sub_self]
    · rw [Int.mul_zero, Int.zero_add, Int.mul_one]
    · rw [Int.zero_mul, Int.zero_add, Int.mul_neg, hsq2]
    · rw [Int.zero_add, Int.mul_one]

/-! ### Part 2: Explicit nonzero `t`-torsion in `R^2 f_* O_X(2 K_{X/A^1})` -/

private lemma omegaVec_t_torsion : InCechImage (vec3MulT omegaVec) := by
  let p : Vec3 := (laurZero, laurZero, laurMono 0 (polyConst (-1)))
  let q : Vec3 := (laurZero, laurZero, laurMono 0 (polyConst (-1)))
  refine ⟨p, q, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun k hk => ?_⟩
    dsimp [p, laurMono]; rw [if_neg (by omega)]
  · refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun k hk => ?_⟩
    dsimp [q, laurMono]; rw [if_neg (by omega)]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext k d
      dsimp [cechDiff, vec3Sub, applyM, vec3MulT, omegaVec, p, q,
             laurSub, laurAdd, laurShiftZ, laurMulT, laurZero, laurMono,
             polySub, polyAdd, polyMulT, polyZero, polyConst, polyT]
      by_cases hk : k = -4
      · subst hk
        have h0 : (-4 : Int) - (-4 : Int) = 0 := rfl
        rw [if_pos h0, if_pos rfl]
        cases d with
        | zero => rfl
        | succ d1 =>
          cases d1 with
          | zero => rfl
          | succ d2 =>
            cases d2 with
            | zero => rfl
            | succ d3 => rfl
      · have hne : k - (-4 : Int) ≠ 0 := by omega
        rw [if_neg hne, if_neg hk]
        cases d with
        | zero => rfl
        | succ d1 =>
          cases d1 with
          | zero => rfl
          | succ d2 => rfl
    · funext k d
      dsimp [cechDiff, vec3Sub, applyM, vec3MulT, omegaVec, p, q,
             laurSub, laurAdd, laurShiftZ, laurMulT, laurScale, laurZero, laurMono,
             polySub, polyAdd, polyMulT, polyScale, polyZero, polyConst]
      by_cases hk : k = -2
      · subst hk
        have h0 : (-2 : Int) - (-2 : Int) = 0 := rfl
        rw [if_pos h0, if_pos rfl]
        cases d with
        | zero => rfl
        | succ d1 =>
          cases d1 with
          | zero => rfl
          | succ d2 => rfl
      · have hne : k - (-2 : Int) ≠ 0 := by omega
        rw [if_neg hne, if_neg hk]
        cases d with
        | zero => rfl
        | succ d1 => rfl
    · funext k d
      dsimp [cechDiff, vec3Sub, applyM, vec3MulT, omegaVec, p, q,
             laurSub, laurMulT, laurZero, laurMono, polySub, polyMulT, polyZero, polyConst]
      by_cases hk : k = 0
      · subst hk; rw [if_pos rfl, Int.sub_self]; cases d <;> rfl
      · rw [if_neg hk]; cases d <;> rfl

private lemma omegaVec_nontrivial (n : Int) (hn : n ≠ 0) :
    ¬ InCechImage (vec3Scale n omegaVec) := by
  rintro ⟨p, q, hp, hq, heq⟩
  have h2 := congrFun (congrFun (congrArg (fun v : Vec3 => v.2.1) heq) (-2)) 0
  have hp2 : p.2.1 (-2) 0 = 0 := congrFun (hp.2.1 (-2) (by decide)) 0
  have hq2 : q.2.1 2 0 = 0 := congrFun (hq.2.1 2 (by decide)) 0
  dsimp [cechDiff, vec3Sub, applyM, vec3Scale, omegaVec,
         laurSub, laurAdd, laurShiftZ, laurMulT, laurScale, laurMono,
         polySub, polyAdd, polyMulT, polyScale, polyConst] at h2
  rw [hp2, hq2] at h2
  omega

/-! ### Part 3: All `m >= 2`, HRR invariance, and all `i >= 2` Kunneth jumps -/

private lemma sumNat_zero (n : Nat) (f : Nat → Nat) (hf : ∀ j ≤ n, f j = 0) :
    sumNat n f = 0 := by
  induction n with
  | zero => exact hf 0 (Nat.le_refl 0)
  | succ k ih =>
    dsimp [sumNat]
    rw [ih (fun j hj => hf j (Nat.le_succ_of_le hj)), hf (k + 1) (Nat.le_refl _)]

private lemma sumNat_ge_last (n : Nat) (f : Nat → Nat) : f n ≤ sumNat n f := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ k => dsimp [sumNat]; omega

private lemma h1Hirz_0 (m : Nat) (_hm : 2 ≤ m) : h1HirzPluricanon 0 m = 0 := by
  dsimp [h1HirzPluricanon]
  apply sumNat_zero
  intro j _
  dsimp [h1P1]
  rw [if_neg (by omega)]

private lemma h1Hirz_4_lb (m : Nat) (hm : 2 ≤ m) :
    2 * m - 3 ≤ h1HirzPluricanon 4 m ∧ 1 ≤ h1HirzPluricanon 4 m := by
  have hlast : h1P1 (Int.ofNat ((m - 1) * (2 + 4)) - Int.ofNat ((2 * m - 2) * 4)) ≤
      h1HirzPluricanon 4 m :=
    sumNat_ge_last (2 * m - 2)
      (fun j => h1P1 (Int.ofNat ((m - 1) * (2 + 4)) - Int.ofNat (j * 4)))
  have hval : h1P1 (Int.ofNat ((m - 1) * (2 + 4)) - Int.ofNat ((2 * m - 2) * 4)) = 2 * m - 3 := by
    dsimp [h1P1]
    rw [if_pos (by omega)]
    omega
  rw [hval] at hlast
  exact ⟨hlast, by omega⟩

private lemma h0_sub_h1_P1 (d : Int) :
    Int.ofNat (h0P1 d) - Int.ofNat (h1P1 d) = d + 1 := by
  dsimp [h0P1, h1P1]
  by_cases h0 : 0 ≤ d
  · rw [if_pos h0, if_neg (by omega)]; omega
  · by_cases h1 : d ≤ -2
    · rw [if_neg h0, if_pos h1]; omega
    · rw [if_neg h0, if_neg h1]; omega

private lemma hrr_hirzebruch (e m : Nat) (hm : 1 ≤ m) :
    Int.ofNat (h2HirzPluricanon e m) - Int.ofNat (h1HirzPluricanon e m) =
    Int.ofNat ((2 * m - 1) * (2 * m - 1)) := by
  have hsum : ∀ (k : Nat) (A : Int),
      Int.ofNat (sumNat k (fun j => h0P1 (A - Int.ofNat (j * e)))) -
      Int.ofNat (sumNat k (fun j => h1P1 (A - Int.ofNat (j * e)))) =
      Int.ofNat (k + 1) * (A + 1) - Int.ofNat (k * (k + 1) / 2) * Int.ofNat e := by
    intro k A
    induction k with
    | zero =>
      dsimp only [sumNat]
      rw [h0_sub_h1_P1]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.zero_div, Int.ofNat_eq_natCast]
      omega
    | succ r ih =>
      dsimp only [sumNat]
      have hterm := h0_sub_h1_P1 (A - Int.ofNat ((r + 1) * e))
      have htri : (r + 1) * (r + 2) / 2 = r * (r + 1) / 2 + (r + 1) := by
        have h2 : (r + 1) * (r + 2) = r * (r + 1) + 2 * (r + 1) := by
          rw [Nat.mul_add, Nat.mul_comm (r + 1) r, Nat.mul_comm (r + 1) 2]
        rw [h2, Nat.add_mul_div_left _ _ (by decide)]
      have hstep : ∀ a b c d : Nat,
          Int.ofNat (a + b) - Int.ofNat (c + d) =
          (Int.ofNat a - Int.ofNat c) + (Int.ofNat b - Int.ofNat d) := fun a b c d => by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [hstep, ih, hterm, htri]
      have hmul1 : Int.ofNat (r + 1 + 1) * (A + 1) =
          Int.ofNat (r + 1) * (A + 1) + (A + 1) := by
        rw [show Int.ofNat (r + 1 + 1) = Int.ofNat (r + 1) + 1 from rfl, Int.add_mul, Int.one_mul]
      have hmul2 : Int.ofNat (r * (r + 1) / 2 + (r + 1)) * Int.ofNat e =
          Int.ofNat (r * (r + 1) / 2) * Int.ofNat e + Int.ofNat ((r + 1) * e) := by
        simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.add_mul]
      rw [hmul1, hmul2]
      omega
  dsimp only [h2HirzPluricanon, h1HirzPluricanon]
  rw [hsum (2 * m - 2) (Int.ofNat ((m - 1) * (2 + e)))]
  have h1 : 2 * m - 2 + 1 = 2 * m - 1 := by omega
  have h2 : (2 * m - 2) * (2 * m - 1) / 2 = (m - 1) * (2 * m - 1) := by
    have hev : 2 * m - 2 = 2 * (m - 1) := by omega
    rw [hev, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  rw [h1, h2]
  have hA : Int.ofNat ((m - 1) * (2 + e)) + 1 =
      Int.ofNat (2 * m - 1) + Int.ofNat (m - 1) * Int.ofNat e := by
    have hnat : (m - 1) * (2 + e) + 1 = (2 * m - 1) + (m - 1) * e := by
      rw [Nat.mul_add]; omega
    calc Int.ofNat ((m - 1) * (2 + e)) + 1
        = Int.ofNat ((m - 1) * (2 + e) + 1) := rfl
      _ = Int.ofNat ((2 * m - 1) + (m - 1) * e) := by rw [hnat]
      _ = Int.ofNat (2 * m - 1) + Int.ofNat (m - 1) * Int.ofNat e := by
          simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
  rw [hA, Int.mul_add]
  simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
  rw [Int.mul_comm ((m - 1 : Nat) : Int) ((2 * m - 1 : Nat) : Int), Int.mul_assoc]
  omega

private lemma kunneth_jump (i m : Nat) (hi : 2 ≤ i) (hm : 2 ≤ m) :
    kunnethJumpDim i 0 m < kunnethJumpDim i 4 m := by
  have h10 := h1Hirz_0 m hm
  have h14 := (h1Hirz_4_lb m hm).2
  have hrr0 := hrr_hirzebruch 0 m (by omega)
  have hrr4 := hrr_hirzebruch 4 m (by omega)
  have hrr_eq : Int.ofNat (h2HirzPluricanon 0 m) - Int.ofNat (h1HirzPluricanon 0 m) =
      Int.ofNat (h2HirzPluricanon 4 m) - Int.ofNat (h1HirzPluricanon 4 m) := hrr0.trans hrr4.symm
  simp only [Int.ofNat_eq_natCast] at hrr_eq
  have h2le : h2HirzPluricanon 0 m ≤ h2HirzPluricanon 4 m := by omega
  dsimp [kunnethJumpDim]
  by_cases hi3 : 3 ≤ i
  · rw [if_pos hi3, if_pos hi3]
    have hmul : (i - 2) * h2HirzPluricanon 0 m ≤ (i - 2) * h2HirzPluricanon 4 m :=
      Nat.mul_le_mul_left (i - 2) h2le
    omega
  · rw [if_neg hi3, if_neg hi3]
    omega

end OMA.S_mo_464660_Proof

theorem OMA.solution : type_of% @OMA.S_mo_464660.main :=
  ⟨⟨OMA.S_mo_464660_Proof.birkhoffC_regInf,
    OMA.S_mo_464660_Proof.birkhoffA_reg0,
    OMA.S_mo_464660_Proof.glueE_b_evalZero,
    OMA.S_mo_464660_Proof.birkhoff_eval⟩,
   ⟨OMA.S_mo_464660_Proof.omegaVec_t_torsion,
    OMA.S_mo_464660_Proof.omegaVec_nontrivial⟩,
   ⟨OMA.S_mo_464660_Proof.h1Hirz_0,
    OMA.S_mo_464660_Proof.h1Hirz_4_lb,
    rfl,
    OMA.S_mo_464660_Proof.hrr_hirzebruch,
    OMA.S_mo_464660_Proof.kunneth_jump⟩⟩
