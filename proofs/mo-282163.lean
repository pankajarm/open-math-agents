import OMAStatements.S_mo_282163

namespace OMA.S_mo_282163_Proof

open OMA.S_mo_282163

/-! ### Basic AbGrp & AbHom Lemmas -/

private lemma add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private lemma add_neg (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add]

private lemma add_left_cancel (A : AbGrp) {a b c : A.Carrier} (h : A.add a b = A.add a c) :
    b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.neg_add, A.zero_add, A.zero_add] at h1
  exact h1

private lemma neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  apply add_left_cancel A (a := A.zero)
  rw [add_neg, A.zero_add]

private lemma neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a := by
  apply add_left_cancel A (a := A.neg a)
  rw [add_neg, A.neg_add]

private lemma neg_add_rev (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply add_left_cancel A (a := A.add a b)
  rw [add_neg, A.add_assoc, ← A.add_assoc b (A.neg a) (A.neg b), A.add_comm b (A.neg a),
      A.add_assoc (A.neg a) b (A.neg b), add_neg, add_zero, add_neg]

private lemma eq_of_add_neg_eq_zero (A : AbGrp) {a b : A.Carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun t => A.add t b) h
  rw [A.add_assoc, A.neg_add, add_zero, A.zero_add] at h1
  exact h1

private lemma abHom_map_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply add_left_cancel B (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, add_zero]

private lemma abHom_map_neg {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply add_left_cancel B (a := f.toFun a)
  rw [← f.map_add, add_neg, abHom_map_zero, add_neg]

private lemma abHom_map_nsmul {A B : AbGrp} (f : AbHom A B) (k : Nat) (a : A.Carrier) :
    f.toFun (A.nsmul k a) = B.nsmul k (f.toFun a) := by
  induction k with
  | zero => exact abHom_map_zero f
  | succ m ih => simp only [AbGrp.nsmul, f.map_add, ih]

private lemma abHom_map_zsmul {A B : AbGrp} (f : AbHom A B) (z : Int) (a : A.Carrier) :
    f.toFun (A.zsmul z a) = B.zsmul z (f.toFun a) := by
  cases z with
  | ofNat k => exact abHom_map_nsmul f k a
  | negSucc k =>
    simp only [AbGrp.zsmul]
    rw [abHom_map_neg, abHom_map_nsmul]

private lemma nsmul_zero (A : AbGrp) (k : Nat) : A.nsmul k A.zero = A.zero := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [AbGrp.nsmul, ih, A.zero_add]

private lemma nsmul_add (A : AbGrp) (k : Nat) (a b : A.Carrier) :
    A.nsmul k (A.add a b) = A.add (A.nsmul k a) (A.nsmul k b) := by
  induction k with
  | zero => exact (A.zero_add A.zero).symm
  | succ m ih =>
    simp only [AbGrp.nsmul, ih]
    rw [A.add_assoc a b, ← A.add_assoc b (A.nsmul m a) (A.nsmul m b),
        A.add_comm b (A.nsmul m a), A.add_assoc (A.nsmul m a) b (A.nsmul m b),
        ← A.add_assoc a (A.nsmul m a)]

private lemma nsmul_neg (A : AbGrp) (k : Nat) (a : A.Carrier) :
    A.nsmul k (A.neg a) = A.neg (A.nsmul k a) := by
  induction k with
  | zero => exact (neg_zero A).symm
  | succ m ih => simp only [AbGrp.nsmul, ih, neg_add_rev]

private lemma zsmul_zero_left (A : AbGrp) (a : A.Carrier) : A.zsmul 0 a = A.zero := rfl

private lemma zsmul_add_one (A : AbGrp) (z : Int) (a : A.Carrier) :
    A.zsmul (z + 1) a = A.add (A.zsmul z a) a := by
  cases z with
  | ofNat k =>
    change A.nsmul (k + 1) a = A.add (A.nsmul k a) a
    simp only [AbGrp.nsmul, A.add_comm]
  | negSucc k =>
    cases k with
    | zero =>
      change A.zero = A.add (A.neg (A.add a A.zero)) a
      rw [add_zero, A.neg_add]
    | succ m =>
      have h : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [h]
      simp only [AbGrp.zsmul, AbGrp.nsmul, neg_add_rev]
      rw [A.add_assoc (A.neg a), A.add_assoc (A.neg a),
          A.add_comm (A.neg (A.nsmul m a)) a, ← A.add_assoc (A.neg a) a, A.neg_add, A.zero_add]

private lemma zsmul_sub_one (A : AbGrp) (z : Int) (a : A.Carrier) :
    A.zsmul (z - 1) a = A.add (A.zsmul z a) (A.neg a) := by
  have h := zsmul_add_one A (z - 1) a
  have hz : z - 1 + 1 = z := by omega
  rw [hz] at h
  have h2 := congrArg (fun t => A.add t (A.neg a)) h
  rw [A.add_assoc, add_neg, add_zero] at h2
  exact h2.symm

private lemma zsmul_add_left (A : AbGrp) (z1 z2 : Int) (a : A.Carrier) :
    A.zsmul (z1 + z2) a = A.add (A.zsmul z1 a) (A.zsmul z2 a) := by
  cases z2 with
  | ofNat k =>
    induction k with
    | zero =>
      change A.zsmul (z1 + 0) a = A.add (A.zsmul z1 a) (A.zsmul 0 a)
      rw [Int.add_zero, zsmul_zero_left, add_zero]
    | succ m ih =>
      have h1 : z1 + Int.ofNat (m + 1) = (z1 + Int.ofNat m) + 1 := by
        change z1 + ((m + 1 : Nat) : Int) = (z1 + (m : Int)) + 1; omega
      have h2 : Int.ofNat (m + 1) = Int.ofNat m + 1 := by
        change ((m + 1 : Nat) : Int) = (m : Int) + 1; omega
      rw [h1, zsmul_add_one, ih, h2, zsmul_add_one, A.add_assoc]
  | negSucc k =>
    induction k with
    | zero =>
      have h1 : z1 + Int.negSucc 0 = z1 - 1 := by omega
      rw [h1, zsmul_sub_one]
      change A.add (A.zsmul z1 a) (A.neg a) = A.add (A.zsmul z1 a) (A.neg (A.add a A.zero))
      rw [add_zero]
    | succ m ih =>
      have h1 : z1 + Int.negSucc (m + 1) = (z1 + Int.negSucc m) - 1 := by omega
      have h2 : Int.negSucc (m + 1) = Int.negSucc m - 1 := by omega
      rw [h1, zsmul_sub_one, ih, h2, zsmul_sub_one, A.add_assoc]

private lemma zsmul_add_right (A : AbGrp) (z : Int) (a b : A.Carrier) :
    A.zsmul z (A.add a b) = A.add (A.zsmul z a) (A.zsmul z b) := by
  cases z with
  | ofNat k => exact nsmul_add A k a b
  | negSucc k => simp only [AbGrp.zsmul, nsmul_add, neg_add_rev]

private lemma zsmul_mul_nat (A : AbGrp) (k : Nat) (z : Int) (a : A.Carrier) :
    A.nsmul k (A.zsmul z a) = A.zsmul ((k : Int) * z) a := by
  induction k with
  | zero => simp [AbGrp.nsmul, zsmul_zero_left]
  | succ m ih =>
    simp only [AbGrp.nsmul, ih]
    have hmul : ((m + 1 : Nat) : Int) * z = z + (m : Int) * z := by
      have h1 : ((m + 1 : Nat) : Int) = 1 + (m : Int) := by omega
      rw [h1, Int.add_mul, Int.one_mul]
    rw [hmul, zsmul_add_left]

/-! ### Part 1: CyclicModule Basics and Acyclicity -/

private lemma act_zero {n : Nat} (M : CyclicModule n) : M.act M.ab.zero = M.ab.zero :=
  abHom_map_zero ⟨M.act, M.act_add⟩

private lemma act_neg {n : Nat} (M : CyclicModule n) (x : M.ab.Carrier) :
    M.act (M.ab.neg x) = M.ab.neg (M.act x) :=
  abHom_map_neg ⟨M.act, M.act_add⟩ x

private lemma act_nsmul {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier) :
    M.act (M.ab.nsmul k x) = M.ab.nsmul k (M.act x) :=
  abHom_map_nsmul ⟨M.act, M.act_add⟩ k x

private lemma act_zsmul {n : Nat} (M : CyclicModule n) (z : Int) (x : M.ab.Carrier) :
    M.act (M.ab.zsmul z x) = M.ab.zsmul z (M.act x) :=
  abHom_map_zsmul ⟨M.act, M.act_add⟩ z x

private lemma aug_nsmul {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier) :
    M.aug (M.ab.nsmul k x) = M.ab.nsmul k (M.aug x) := by
  unfold CyclicModule.aug
  rw [act_nsmul, ← nsmul_neg, ← nsmul_add]

private lemma iterFun_add {n : Nat} (M : CyclicModule n) (k : Nat) (x y : M.ab.Carrier) :
    iterFun M.act k (M.ab.add x y) = M.ab.add (iterFun M.act k x) (iterFun M.act k y) := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [iterFun, ih, M.act_add]

private lemma iterFun_neg {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier) :
    iterFun M.act k (M.ab.neg x) = M.ab.neg (iterFun M.act k x) := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [iterFun, ih, act_neg]

private lemma iterFun_act_comm {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier) :
    iterFun M.act k (M.act x) = M.act (iterFun M.act k x) := by
  induction k with
  | zero => rfl
  | succ m ih => exact congrArg M.act ih

private lemma normSum_add {n : Nat} (M : CyclicModule n) (k : Nat) (x y : M.ab.Carrier) :
    M.normSum k (M.ab.add x y) = M.ab.add (M.normSum k x) (M.normSum k y) := by
  induction k with
  | zero => exact (M.ab.zero_add M.ab.zero).symm
  | succ m ih =>
    simp only [CyclicModule.normSum, iterFun_add, ih]
    rw [M.ab.add_assoc (iterFun M.act m x),
        ← M.ab.add_assoc (iterFun M.act m y) (M.normSum m x),
        M.ab.add_comm (iterFun M.act m y) (M.normSum m x),
        M.ab.add_assoc (M.normSum m x) (iterFun M.act m y),
        ← M.ab.add_assoc (iterFun M.act m x)]

private lemma normSum_neg {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier) :
    M.normSum k (M.ab.neg x) = M.ab.neg (M.normSum k x) := by
  induction k with
  | zero => exact (neg_zero M.ab).symm
  | succ m ih => simp only [CyclicModule.normSum, iterFun_neg, ih, neg_add_rev]

private lemma act_normSum {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier) :
    M.act (M.normSum k x) = M.normSum k (M.act x) := by
  induction k with
  | zero => exact act_zero M
  | succ m ih => simp only [CyclicModule.normSum, M.act_add, ih, iterFun_act_comm]

private lemma normSum_aug {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier) :
    M.normSum k (M.aug x) = M.ab.add (iterFun M.act k x) (M.ab.neg x) := by
  induction k with
  | zero => exact (add_neg M.ab x).symm
  | succ m ih =>
    rw [CyclicModule.normSum, ih]
    simp only [CyclicModule.aug, iterFun_add, iterFun_neg, iterFun_act_comm]
    rw [M.ab.add_assoc (M.act (iterFun M.act m x)),
        ← M.ab.add_assoc (M.ab.neg (iterFun M.act m x)) (iterFun M.act m x),
        M.ab.neg_add, M.ab.zero_add]
    rfl

private lemma norm_aug {n : Nat} (M : CyclicModule n) (x : M.ab.Carrier) :
    M.norm (M.aug x) = M.ab.zero := by
  unfold CyclicModule.norm
  rw [normSum_aug, M.act_pow_n, add_neg]

private lemma act_norm {n : Nat} (M : CyclicModule n) (x : M.ab.Carrier) :
    M.act (M.norm x) = M.norm x := by
  apply eq_of_add_neg_eq_zero M.ab
  have h : M.ab.add (M.act (M.norm x)) (M.ab.neg (M.norm x)) = M.norm (M.aug x) := by
    unfold CyclicModule.norm CyclicModule.aug
    rw [normSum_add, normSum_neg, act_normSum]
  rw [h, norm_aug]

private lemma normSum_fixed {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier)
    (hx : M.act x = x) : M.normSum k x = M.ab.nsmul k x := by
  have hiter : ∀ j : Nat, iterFun M.act j x = x := by
    intro j
    induction j with
    | zero => rfl
    | succ m ih => simp only [iterFun, ih, hx]
  induction k with
  | zero => rfl
  | succ m ih => simp only [CyclicModule.normSum, AbGrp.nsmul, hiter m, ih]

private def weightSum {n : Nat} (M : CyclicModule n) : Nat → M.ab.Carrier → M.ab.Carrier
  | 0, _ => M.ab.zero
  | k + 1, x => M.ab.add (M.ab.nsmul k (iterFun M.act k x)) (weightSum M k x)

private lemma aug_weightSum {n : Nat} (M : CyclicModule n) (k : Nat) (x : M.ab.Carrier) :
    M.aug (weightSum M k x) =
      M.ab.add (M.ab.nsmul k (iterFun M.act k x)) (M.ab.neg (M.normSum k (M.act x))) := by
  induction k with
  | zero =>
    unfold weightSum CyclicModule.aug CyclicModule.normSum AbGrp.nsmul
    rw [act_zero, neg_zero, M.ab.zero_add]
  | succ m ih =>
    unfold weightSum CyclicModule.aug
    rw [M.act_add, neg_add_rev,
        M.ab.add_assoc (M.act (M.ab.nsmul m (iterFun M.act m x))),
        ← M.ab.add_assoc (M.act (weightSum M m x)) (M.ab.neg (M.ab.nsmul m (iterFun M.act m x))),
        M.ab.add_comm (M.act (weightSum M m x)) (M.ab.neg (M.ab.nsmul m (iterFun M.act m x))),
        M.ab.add_assoc (M.ab.neg (M.ab.nsmul m (iterFun M.act m x))),
        ← M.ab.add_assoc (M.act (M.ab.nsmul m (iterFun M.act m x)))]
    change M.ab.add (M.ab.add (M.act (M.ab.nsmul m (iterFun M.act m x)))
        (M.ab.neg (M.ab.nsmul m (iterFun M.act m x)))) (M.aug (weightSum M m x)) = _
    rw [ih, act_nsmul]
    rw [M.ab.add_assoc (M.ab.nsmul m (M.act (iterFun M.act m x))),
        ← M.ab.add_assoc (M.ab.neg (M.ab.nsmul m (iterFun M.act m x))) (M.ab.nsmul m (iterFun M.act m x)),
        M.ab.neg_add, M.ab.zero_add]
    simp only [CyclicModule.normSum, AbGrp.nsmul, iterFun, iterFun_act_comm, neg_add_rev]
    -- LHS: m • σ^{m+1} x - normSum m (σ x)
    -- RHS: (σ^{m+1} x + m • σ^{m+1} x) + (- σ^{m+1} x - normSum m (σ x))
    rw [M.ab.add_assoc (M.act (iterFun M.act m x)) (M.ab.nsmul m (M.act (iterFun M.act m x))),
        ← M.ab.add_assoc (M.ab.nsmul m (M.act (iterFun M.act m x))) (M.ab.neg (M.act (iterFun M.act m x))),
        M.ab.add_comm (M.ab.nsmul m (M.act (iterFun M.act m x))) (M.ab.neg (M.act (iterFun M.act m x))),
        M.ab.add_assoc (M.ab.neg (M.act (iterFun M.act m x))),
        ← M.ab.add_assoc (M.act (iterFun M.act m x)) (M.ab.neg (M.act (iterFun M.act m x))),
        add_neg, M.ab.zero_add]

private lemma acyclic_of_uniq_div {n : Nat} (M : CyclicModule n)
    (hdiv : M.ab.IsDivisible n) (htf : M.ab.IsTorsionFree n) :
    M.H1Zero ∧ M.H2Zero := by
  constructor
  · intro x hx
    rcases hdiv (weightSum M n x) with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    apply eq_of_add_neg_eq_zero M.ab
    apply htf
    rw [nsmul_add, nsmul_neg, ← aug_nsmul, hy, aug_weightSum, M.act_pow_n, ← act_normSum]
    change M.ab.add (M.ab.add (M.ab.nsmul n x) (M.ab.neg (M.act (M.norm x))))
        (M.ab.neg (M.ab.nsmul n x)) = M.ab.zero
    rw [hx, act_zero, neg_zero, add_zero, add_neg]
  · intro x hx
    rcases hdiv x with ⟨y, hy⟩
    have hy_fix : M.act y = y := by
      apply eq_of_add_neg_eq_zero M.ab
      apply htf
      rw [nsmul_add, nsmul_neg, ← act_nsmul, hy, hx, add_neg]
    refine ⟨y, ?_⟩
    unfold CyclicModule.norm
    rw [normSum_fixed M n y hy_fix, hy]

/-! ### Part 2: Hilbert 90 & Norm Surjectivity on `KummerLaurentUnits n` -/

private lemma kummer_iter_u {n : Nat} (K : KummerLaurentUnits n) (k : Nat) :
    iterFun K.M.act k K.u = K.M.ab.add K.u (K.inclA.toFun (K.AUnits.nsmul k K.zeta)) := by
  induction k with
  | zero =>
    simp only [iterFun, AbGrp.nsmul, abHom_map_zero, add_zero]
  | succ m ih =>
    simp only [iterFun, ih, K.M.act_add, K.act_u, K.inclA_act, AbGrp.nsmul, K.inclA.map_add,
               K.M.ab.add_assoc]

private lemma kummer_iter_zsmul_u {n : Nat} (K : KummerLaurentUnits n) (k : Nat) (m : Int) :
    iterFun K.M.act k (K.M.ab.zsmul m K.u) =
      K.M.ab.add (K.M.ab.zsmul m K.u)
        (K.inclA.toFun (K.AUnits.zsmul ((k : Int) * m) K.zeta)) := by
  induction k with
  | zero =>
    simp only [iterFun, Int.ofNat_zero, Int.zero_mul, zsmul_zero_left, abHom_map_zero, add_zero]
  | succ j ih =>
    simp only [iterFun, ih, K.M.act_add, K.inclA_act, act_zsmul, K.act_u, zsmul_add_right,
               K.M.ab.add_assoc, ← abHom_map_zsmul, ← K.inclA.map_add, ← zsmul_add_left]
    have hmul : m + (j : Int) * m = ((j + 1 : Nat) : Int) * m := by
      have h1 : ((j + 1 : Nat) : Int) = 1 + (j : Int) := by omega
      rw [h1, Int.add_mul, Int.one_mul]
    rw [hmul]

private def triInt : Nat → Int
  | 0 => 0
  | k + 1 => (k : Int) + triInt k

private lemma kummer_normSum_zsmul_u {n : Nat} (K : KummerLaurentUnits n) (k : Nat) (m : Int) :
    K.M.normSum k (K.M.ab.zsmul m K.u) =
      K.M.ab.add (K.M.ab.zsmul ((k : Int) * m) K.u)
        (K.inclA.toFun (K.AUnits.zsmul (triInt k * m) K.zeta)) := by
  induction k with
  | zero =>
    simp only [CyclicModule.normSum, Int.ofNat_zero, Int.zero_mul, triInt, zsmul_zero_left,
               abHom_map_zero, add_zero]
  | succ j ih =>
    simp only [CyclicModule.normSum, kummer_iter_zsmul_u, ih, triInt]
    rw [K.M.ab.add_assoc (K.M.ab.zsmul m K.u),
        ← K.M.ab.add_assoc (K.inclA.toFun _) (K.M.ab.zsmul ((j : Int) * m) K.u),
        K.M.ab.add_comm (K.inclA.toFun _) (K.M.ab.zsmul ((j : Int) * m) K.u),
        K.M.ab.add_assoc (K.M.ab.zsmul ((j : Int) * m) K.u),
        ← K.M.ab.add_assoc (K.M.ab.zsmul m K.u),
        ← zsmul_add_left, ← K.inclA.map_add, ← zsmul_add_left]
    have h1 : m + (j : Int) * m = ((j + 1 : Nat) : Int) * m := by
      have h' : ((j + 1 : Nat) : Int) = 1 + (j : Int) := by omega
      rw [h', Int.add_mul, Int.one_mul]
    have h2 : (j : Int) * m + triInt j * m = ((j : Int) + triInt j) * m :=
      (Int.add_mul (j : Int) (triInt j) m).symm
    rw [h1, h2]

private lemma kummer_normSum_inclA {n : Nat} (K : KummerLaurentUnits n) (k : Nat)
    (a : K.AUnits.Carrier) :
    K.M.normSum k (K.inclA.toFun a) = K.inclA.toFun (K.AUnits.nsmul k a) := by
  rw [normSum_fixed K.M k (K.inclA.toFun a) (K.inclA_act a), abHom_map_nsmul]

private lemma kummer_iter_inclP {n : Nat} (K : KummerLaurentUnits n) (k : Nat)
    (p : K.P.ab.Carrier) :
    iterFun K.M.act k (K.inclP.toFun p) = K.inclP.toFun (iterFun K.P.act k p) := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [iterFun, ih, K.inclP_act]

private lemma kummer_normSum_inclP {n : Nat} (K : KummerLaurentUnits n) (k : Nat)
    (p : K.P.ab.Carrier) :
    K.M.normSum k (K.inclP.toFun p) = K.inclP.toFun (K.P.normSum k p) := by
  induction k with
  | zero => exact (abHom_map_zero K.inclP).symm
  | succ m ih =>
    simp only [CyclicModule.normSum, kummer_iter_inclP, ih, K.inclP.map_add]

private lemma kummer_norm_decomp {n : Nat} (K : KummerLaurentUnits n)
    (m : Int) (a : K.AUnits.Carrier) (p : K.P.ab.Carrier) :
    K.M.norm (K.M.ab.add (K.M.ab.zsmul m K.u) (K.M.ab.add (K.inclA.toFun a) (K.inclP.toFun p))) =
      K.M.ab.add (K.M.ab.zsmul ((n : Int) * m) K.u)
        (K.M.ab.add (K.inclA.toFun (K.AUnits.add (K.AUnits.zsmul (triInt n * m) K.zeta)
            (K.AUnits.nsmul n a)))
          (K.inclP.toFun (K.P.norm p))) := by
  unfold CyclicModule.norm
  rw [normSum_add, normSum_add, kummer_normSum_zsmul_u, kummer_normSum_inclA,
      kummer_normSum_inclP, K.M.ab.add_assoc, ← K.M.ab.add_assoc (K.inclA.toFun _),
      ← K.inclA.map_add]

private lemma kummer_act_decomp {n : Nat} (K : KummerLaurentUnits n)
    (m : Int) (a : K.AUnits.Carrier) (p : K.P.ab.Carrier) :
    K.M.act (K.M.ab.add (K.M.ab.zsmul m K.u) (K.M.ab.add (K.inclA.toFun a) (K.inclP.toFun p))) =
      K.M.ab.add (K.M.ab.zsmul m K.u)
        (K.M.ab.add (K.inclA.toFun (K.AUnits.add (K.AUnits.zsmul m K.zeta) a))
          (K.inclP.toFun (K.P.act p))) := by
  rw [K.M.act_add, K.M.act_add, act_zsmul, K.act_u, zsmul_add_right, ← abHom_map_zsmul,
      K.inclA_act, K.inclP_act, K.M.ab.add_assoc, ← K.M.ab.add_assoc (K.inclA.toFun _),
      ← K.inclA.map_add]

private lemma kummer_zero_decomp {n : Nat} (K : KummerLaurentUnits n) :
    K.M.ab.zero =
      K.M.ab.add (K.M.ab.zsmul 0 K.u)
        (K.M.ab.add (K.inclA.toFun K.AUnits.zero) (K.inclP.toFun K.P.ab.zero)) := by
  rw [zsmul_zero_left, abHom_map_zero, abHom_map_zero, K.M.ab.zero_add, K.M.ab.zero_add]

private lemma kummer_cohom_zero {n : Nat} (hn : 1 ≤ n) (K : KummerLaurentUnits n) :
    K.M.H1Zero ∧ K.M.H2Zero := by
  have hP := acyclic_of_uniq_div K.P K.P_div K.P_tf
  constructor
  · -- H1Zero
    intro x hx
    rcases K.decomp x with ⟨m, a, p, rfl⟩
    rw [kummer_norm_decomp, kummer_zero_decomp K] at hx
    rcases K.decomp_unique _ _ _ _ _ _ hx with ⟨hm, ha, hp⟩
    have hm0 : m = 0 := by
      rcases Int.mul_eq_zero.mp hm with hn0 | hm0
      · omega
      · exact hm0
    subst hm0
    simp only [Int.mul_zero, zsmul_zero_left, K.AUnits.zero_add] at ha
    rcases K.AUnits_ntors a ha with ⟨r, hr⟩
    rcases hP.1 p hp with ⟨q, hq⟩
    refine ⟨K.M.ab.add (K.M.ab.zsmul r K.u) (K.M.ab.add (K.inclA.toFun K.AUnits.zero) (K.inclP.toFun q)), ?_⟩
    unfold CyclicModule.aug
    rw [kummer_act_decomp, add_zero, neg_add_rev, neg_add_rev, abHom_map_zero, neg_zero,
        K.M.ab.zero_add]
    rw [zsmul_zero_left, K.M.ab.zero_add]
    rw [K.M.ab.add_assoc (K.M.ab.zsmul r K.u),
        ← K.M.ab.add_assoc (K.M.ab.add (K.inclA.toFun (K.AUnits.zsmul r K.zeta))
          (K.inclP.toFun (K.P.act q))) (K.M.ab.neg (K.M.ab.zsmul r K.u)),
        K.M.ab.add_comm (K.M.ab.add (K.inclA.toFun (K.AUnits.zsmul r K.zeta))
          (K.inclP.toFun (K.P.act q))) (K.M.ab.neg (K.M.ab.zsmul r K.u)),
        K.M.ab.add_assoc (K.M.ab.neg (K.M.ab.zsmul r K.u)),
        ← K.M.ab.add_assoc (K.M.ab.zsmul r K.u) (K.M.ab.neg (K.M.ab.zsmul r K.u)),
        add_neg, K.M.ab.zero_add, K.M.ab.add_assoc, ← abHom_map_neg, ← K.inclP.map_add]
    rw [hr]
    change K.M.ab.add (K.inclA.toFun (K.AUnits.zsmul r K.zeta)) (K.inclP.toFun (K.P.aug q)) = _
    rw [hq]
  · -- H2Zero
    intro x hx
    rcases K.decomp x with ⟨m, a, p, rfl⟩
    rw [kummer_act_decomp] at hx
    rcases K.decomp_unique _ _ _ _ _ _ hx with ⟨_, ha, hp⟩
    have hm_zeta : K.AUnits.zsmul m K.zeta = K.AUnits.zero := by
      apply add_left_cancel K.AUnits (a := a)
      rw [K.AUnits.add_comm a (K.AUnits.zsmul m K.zeta), ha, add_zero]
    rcases (K.zeta_order m).mp hm_zeta with ⟨q, hq⟩
    rcases K.AUnits_div (K.AUnits.add a (K.AUnits.neg (K.AUnits.zsmul (triInt n * q) K.zeta))) with ⟨b, hb⟩
    rcases hP.2 p hp with ⟨p', hp'⟩
    refine ⟨K.M.ab.add (K.M.ab.zsmul q K.u) (K.M.ab.add (K.inclA.toFun b) (K.inclP.toFun p')), ?_⟩
    rw [kummer_norm_decomp, ← hq, hb, hp']
    have ha' : K.AUnits.add (K.AUnits.zsmul (triInt n * q) K.zeta)
        (K.AUnits.add a (K.AUnits.neg (K.AUnits.zsmul (triInt n * q) K.zeta))) = a := by
      rw [K.AUnits.add_comm a, ← K.AUnits.add_assoc, add_neg, K.AUnits.zero_add]
    rw [ha']

/-! ### Part 3: Split Torus `G_m^r` and Anisotropic Norm-1 Torus `R^(1) G_m` -/

private lemma splitTorus_cohom_zero {n : Nat} (M : CyclicModule n) (r : Nat)
    (h1 : M.H1Zero) (h2 : M.H2Zero) :
    (splitTorusModule M r).H1Zero ∧ (splitTorusModule M r).H2Zero := by
  have hnorm_eq : ∀ (k : Nat) (f : Fin r → M.ab.Carrier) (i : Fin r),
      (splitTorusModule M r).normSum k f i = M.normSum k (f i) := by
    intro k f i
    induction k with
    | zero => rfl
    | succ m ih =>
      have hiter : ∀ j, iterFun (splitTorusModule M r).act j f i = iterFun M.act j (f i) := by
        intro j
        induction j with
        | zero => rfl
        | succ l ihl => exact congrArg M.act ihl
      change M.ab.add (iterFun (splitTorusModule M r).act m f i)
          ((splitTorusModule M r).normSum m f i) = M.ab.add (iterFun M.act m (f i)) (M.normSum m (f i))
      rw [hiter m, ih]
  constructor
  · intro f hf
    have hcomp : ∀ i : Fin r, ∃ y : M.ab.Carrier, M.aug y = f i := by
      intro i
      apply h1
      have hi := congrFun hf i
      unfold CyclicModule.norm
      rw [← hnorm_eq n f i]
      exact hi
    refine ⟨fun i => Classical.choose (hcomp i), funext fun i => Classical.choose_spec (hcomp i)⟩
  · intro f hf
    have hcomp : ∀ i : Fin r, ∃ y : M.ab.Carrier, M.norm y = f i := by
      intro i
      apply h2
      exact congrFun hf i
    refine ⟨fun i => Classical.choose (hcomp i), funext fun i => ?_⟩
    change (splitTorusModule M r).normSum n (fun j => Classical.choose (hcomp j)) i = f i
    rw [hnorm_eq n]
    exact Classical.choose_spec (hcomp i)

private lemma signTwist_cohom_zero (M : CyclicModule 2) (h1 : M.H1Zero) (h2 : M.H2Zero) :
    (signTwistModule M).H1Zero ∧ (signTwistModule M).H2Zero := by
  have hnorm_tw : ∀ x : M.ab.Carrier, (signTwistModule M).norm x = M.ab.neg (M.aug x) := by
    intro x
    change M.ab.add (M.ab.neg (M.act x)) (M.ab.add x M.ab.zero) =
      M.ab.neg (M.ab.add (M.act x) (M.ab.neg x))
    rw [add_zero, neg_add_rev, neg_neg]
  have haug_tw : ∀ x : M.ab.Carrier, (signTwistModule M).aug x = M.ab.neg (M.norm x) := by
    intro x
    change M.ab.add (M.ab.neg (M.act x)) (M.ab.neg x) =
      M.ab.neg (M.ab.add (M.act x) (M.ab.add x M.ab.zero))
    rw [add_zero, neg_add_rev]
  constructor
  · intro (x : M.ab.Carrier) hx
    rw [hnorm_tw x] at hx
    change M.ab.neg (M.aug x) = M.ab.zero at hx
    have haug0 : M.aug x = M.ab.zero := by
      have h := congrArg M.ab.neg hx
      rw [neg_neg, neg_zero] at h
      exact h
    have hfix : M.act x = x := eq_of_add_neg_eq_zero M.ab haug0
    rcases h2 x hfix with ⟨y, hy⟩
    refine ⟨M.ab.neg y, ?_⟩
    rw [haug_tw (M.ab.neg y)]
    unfold CyclicModule.norm
    rw [normSum_neg, neg_neg]
    exact hy
  · intro (x : M.ab.Carrier) hx
    have hnorm0 : M.norm x = M.ab.zero := by
      change M.ab.add (M.act x) (M.ab.add x M.ab.zero) = M.ab.zero
      rw [add_zero M.ab x]
      have h : M.act x = M.ab.neg x := by
        have h' := congrArg M.ab.neg hx
        change M.ab.neg (M.ab.neg (M.act x)) = M.ab.neg x at h'
        rw [neg_neg] at h'
        exact h'
      rw [h, M.ab.neg_add]
    rcases h1 x hnorm0 with ⟨y, hy⟩
    refine ⟨M.ab.neg y, ?_⟩
    rw [hnorm_tw (M.ab.neg y)]
    unfold CyclicModule.aug
    rw [act_neg, neg_neg, neg_add_rev, neg_neg]
    exact hy

/-! ### Part 4: Hochschild-Serre Exact Sequence -/

private lemma hs_iso {H1Gal H1Et PicInv H2Gal : AbGrp}
    (S : HSExactSeq H1Gal H1Et PicInv H2Gal)
    (h1 : H1Gal.IsTrivial) (h2 : H2Gal.IsTrivial) :
    S.res.IsIso ∧ (PicInv.IsTrivial → H1Et.IsTrivial) := by
  have hinj : ∀ x y : H1Et.Carrier, S.res.toFun x = S.res.toFun y → x = y := by
    intro x y hxy
    apply eq_of_add_neg_eq_zero H1Et
    have hres0 : S.res.toFun (H1Et.add x (H1Et.neg y)) = PicInv.zero := by
      rw [S.res.map_add, abHom_map_neg, hxy, add_neg]
    rcases (S.exact_at_H1Et _).mp hres0 with ⟨a, ha⟩
    rw [h1 a, abHom_map_zero] at ha
    exact ha.symm
  have hsurj : ∀ b : PicInv.Carrier, ∃ a : H1Et.Carrier, S.res.toFun a = b := by
    intro b
    exact (S.exact_at_PicInv b).mp (h2 (S.d2.toFun b))
  refine ⟨⟨hinj, hsurj⟩, ?_⟩
  intro hpic x
  apply hinj x H1Et.zero
  rw [hpic (S.res.toFun x), abHom_map_zero]

/-! ### Part 5: Concrete `KummerLaurentUnits n` (via `ℤ[1/n] / ℤ`) -/

private def powNat (n : Nat) : Nat → Int
  | 0 => 1
  | k + 1 => (n : Int) * powNat n k

private lemma powNat_add (n a b : Nat) : powNat n (a + b) = powNat n a * powNat n b := by
  induction a with
  | zero => simp [powNat]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [powNat, ih, Int.mul_assoc]

private lemma powNat_pos {n : Nat} (hn : 1 ≤ n) (e : Nat) : 0 < powNat n e := by
  induction e with
  | zero => simp [powNat]
  | succ m ih =>
    simp only [powNat]
    exact Int.mul_pos (by omega) ih

private def pruferRel (n : Nat) (x y : Int × Nat) : Prop :=
  ∃ q : Int, x.1 * powNat n y.2 - y.1 * powNat n x.2 = q * powNat n (x.2 + y.2)

private lemma pruferRel_refl (n : Nat) (x : Int × Nat) : pruferRel n x x :=
  ⟨0, by simp⟩

private lemma pruferRel_symm (n : Nat) {x y : Int × Nat} (h : pruferRel n x y) :
    pruferRel n y x := by
  rcases h with ⟨q, hq⟩
  refine ⟨-q, ?_⟩
  rw [Nat.add_comm y.2 x.2, Int.neg_mul, ← hq]
  omega

private lemma pruferRel_trans {n : Nat} (hn : 1 ≤ n) {x y z : Int × Nat}
    (hxy : pruferRel n x y) (hyz : pruferRel n y z) : pruferRel n x z := by
  rcases hxy with ⟨q1, hq1⟩
  rcases hyz with ⟨q2, hq2⟩
  refine ⟨q1 + q2, ?_⟩
  have hpos : powNat n y.2 ≠ 0 := by have := powNat_pos hn y.2; omega
  apply Int.eq_of_mul_eq_mul_right hpos
  have h1 : (x.1 * powNat n z.2 - z.1 * powNat n x.2) * powNat n y.2 =
      (x.1 * powNat n y.2 - y.1 * powNat n x.2) * powNat n z.2 +
      (y.1 * powNat n z.2 - z.1 * powNat n y.2) * powNat n x.2 := by
    rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
    rw [Int.mul_assoc x.1, Int.mul_comm (powNat n z.2) (powNat n y.2), ← Int.mul_assoc x.1]
    rw [Int.mul_assoc z.1, Int.mul_comm (powNat n x.2) (powNat n y.2), ← Int.mul_assoc z.1]
    rw [Int.mul_assoc y.1, Int.mul_comm (powNat n x.2) (powNat n z.2), ← Int.mul_assoc y.1]
    omega
  rw [h1, hq1, hq2, Int.mul_assoc, Int.mul_assoc, ← powNat_add, ← powNat_add]
  have he1 : x.2 + y.2 + z.2 = x.2 + z.2 + y.2 := by omega
  have he2 : y.2 + z.2 + x.2 = x.2 + z.2 + y.2 := by omega
  rw [he1, he2, ← Int.add_mul, powNat_add, ← Int.mul_assoc]

private def pruferSetoid {n : Nat} (hn : 1 ≤ n) : Setoid (Int × Nat) where
  r := pruferRel n
  iseqv := ⟨pruferRel_refl n, pruferRel_symm n, pruferRel_trans hn⟩

private def pruferAdd (n : Nat) (x y : Int × Nat) : Int × Nat :=
  (x.1 * powNat n y.2 + y.1 * powNat n x.2, x.2 + y.2)

private def pruferNeg (x : Int × Nat) : Int × Nat := (-x.1, x.2)

private lemma pruferAdd_compat (n : Nat) {x1 x2 y1 y2 : Int × Nat}
    (hx : pruferRel n x1 x2) (hy : pruferRel n y1 y2) :
    pruferRel n (pruferAdd n x1 y1) (pruferAdd n x2 y2) := by
  rcases hx with ⟨q1, hq1⟩
  rcases hy with ⟨q2, hq2⟩
  refine ⟨q1 + q2, ?_⟩
  simp only [pruferAdd]
  rw [Int.add_mul, Int.add_mul, powNat_add, powNat_add]
  have h1 : x1.1 * powNat n y1.2 * (powNat n x2.2 * powNat n y2.2) -
      x2.1 * powNat n y2.2 * (powNat n x1.2 * powNat n y1.2) =
      (x1.1 * powNat n x2.2 - x2.1 * powNat n x1.2) * (powNat n y1.2 * powNat n y2.2) := by
    rw [Int.sub_mul]
    have ha : x1.1 * powNat n y1.2 * (powNat n x2.2 * powNat n y2.2) =
        x1.1 * powNat n x2.2 * (powNat n y1.2 * powNat n y2.2) := by
      rw [Int.mul_assoc x1.1, ← Int.mul_assoc (powNat n y1.2),
          Int.mul_comm (powNat n y1.2) (powNat n x2.2), Int.mul_assoc (powNat n x2.2),
          ← Int.mul_assoc x1.1]
    have hb : x2.1 * powNat n y2.2 * (powNat n x1.2 * powNat n y1.2) =
        x2.1 * powNat n x1.2 * (powNat n y1.2 * powNat n y2.2) := by
      rw [Int.mul_assoc x2.1, ← Int.mul_assoc (powNat n y2.2),
          Int.mul_comm (powNat n y2.2) (powNat n x1.2), Int.mul_assoc (powNat n x1.2),
          Int.mul_comm (powNat n y2.2) (powNat n y1.2), ← Int.mul_assoc x2.1]
    rw [ha, hb]
  have h2 : y1.1 * powNat n x1.2 * (powNat n x2.2 * powNat n y2.2) -
      y2.1 * powNat n x2.2 * (powNat n x1.2 * powNat n y1.2) =
      (y1.1 * powNat n y2.2 - y2.1 * powNat n y1.2) * (powNat n x1.2 * powNat n x2.2) := by
    rw [Int.sub_mul]
    have ha : y1.1 * powNat n x1.2 * (powNat n x2.2 * powNat n y2.2) =
        y1.1 * powNat n y2.2 * (powNat n x1.2 * powNat n x2.2) := by
      rw [Int.mul_assoc y1.1, Int.mul_comm (powNat n x2.2) (powNat n y2.2),
          ← Int.mul_assoc (powNat n x1.2), Int.mul_comm (powNat n x1.2) (powNat n y2.2),
          Int.mul_assoc (powNat n y2.2), ← Int.mul_assoc y1.1]
    have hb : y2.1 * powNat n x2.2 * (powNat n x1.2 * powNat n y1.2) =
        y2.1 * powNat n y1.2 * (powNat n x1.2 * powNat n x2.2) := by
      rw [Int.mul_assoc y2.1, ← Int.mul_assoc (powNat n x2.2),
          Int.mul_comm (powNat n x2.2) (powNat n x1.2), Int.mul_assoc (powNat n x1.2),
          Int.mul_comm (powNat n x2.2) (powNat n y1.2), ← Int.mul_assoc (powNat n x1.2),
          Int.mul_comm (powNat n x1.2) (powNat n y1.2), Int.mul_assoc (powNat n y1.2),
          ← Int.mul_assoc y2.1]
    rw [ha, hb]
  have hsub : ∀ a b c d : Int, a + b - (c + d) = (a - c) + (b - d) := fun _ _ _ _ => by omega
  rw [hsub, h1, h2, hq1, hq2, Int.mul_assoc, Int.mul_assoc, ← powNat_add, ← powNat_add,
      ← powNat_add, ← powNat_add]
  have he1 : x1.2 + x2.2 + (y1.2 + y2.2) = x1.2 + y1.2 + (x2.2 + y2.2) := by omega
  have he2 : y1.2 + y2.2 + (x1.2 + x2.2) = x1.2 + y1.2 + (x2.2 + y2.2) := by omega
  rw [he1, he2, ← Int.add_mul]

private lemma pruferNeg_compat (n : Nat) {x y : Int × Nat} (h : pruferRel n x y) :
    pruferRel n (pruferNeg x) (pruferNeg y) := by
  rcases h with ⟨q, hq⟩
  refine ⟨-q, ?_⟩
  simp only [pruferNeg, Int.neg_mul, ← hq]
  omega

private def pruferAbGrp {n : Nat} (hn : 1 ≤ n) : AbGrp where
  Carrier := Quotient (pruferSetoid hn)
  zero := Quotient.mk (pruferSetoid hn) (0, 0)
  add := Quotient.lift₂ (fun x y => Quotient.mk (pruferSetoid hn) (pruferAdd n x y))
    (fun _ _ _ _ hx hy => Quotient.sound (pruferAdd_compat n hx hy))
  neg := Quotient.lift (fun x => Quotient.mk (pruferSetoid hn) (pruferNeg x))
    (fun _ _ h => Quotient.sound (pruferNeg_compat n h))
  add_assoc := fun a b c => by
    refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ⟨0, ?_⟩
    simp only [pruferAdd, powNat_add, Int.add_mul, Int.zero_mul]
    grind
  add_comm := fun a b => by
    refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ⟨0, ?_⟩
    simp only [pruferAdd, Int.zero_mul]
    have h1 : powNat n (y.2 + x.2) = powNat n (x.2 + y.2) := by congr 1; omega
    rw [h1, Int.add_comm (x.1 * powNat n y.2)]
    omega
  zero_add := fun a => by
    refine Quotient.inductionOn a fun x => Quotient.sound ⟨0, ?_⟩
    simp only [pruferAdd, powNat, Int.zero_mul, Int.zero_add, Int.mul_one, Nat.zero_add]
    omega
  neg_add := fun a => by
    refine Quotient.inductionOn a fun x => Quotient.sound ⟨0, ?_⟩
    simp only [pruferAdd, pruferNeg, powNat, Int.neg_mul, Int.zero_mul, Int.mul_one]
    omega

private lemma prufer_nsmul {n : Nat} (hn : 1 ≤ n) (k : Nat) (x : Int × Nat) :
    (pruferAbGrp hn).nsmul k (Quotient.mk (pruferSetoid hn) x) =
      Quotient.mk (pruferSetoid hn) ((k : Int) * x.1, x.2) := by
  induction k with
  | zero =>
    apply Quotient.sound
    exact ⟨0, by simp [powNat]⟩
  | succ m ih =>
    simp only [AbGrp.nsmul, ih]
    apply Quotient.sound
    refine ⟨0, ?_⟩
    simp only [pruferAdd, Int.zero_mul, powNat_add]
    grind

private lemma prufer_zsmul {n : Nat} (hn : 1 ≤ n) (z : Int) (x : Int × Nat) :
    (pruferAbGrp hn).zsmul z (Quotient.mk (pruferSetoid hn) x) =
      Quotient.mk (pruferSetoid hn) (z * x.1, x.2) := by
  cases z with
  | ofNat k => exact prufer_nsmul hn k x
  | negSucc k =>
    simp only [AbGrp.zsmul, prufer_nsmul]
    apply Quotient.sound
    refine ⟨0, ?_⟩
    simp only [pruferNeg, Int.zero_mul]
    grind

private def pruferZeta {n : Nat} (hn : 1 ≤ n) : (pruferAbGrp hn).Carrier :=
  Quotient.mk (pruferSetoid hn) (1, 1)

private lemma prufer_zeta_order {n : Nat} (hn : 1 ≤ n) (k : Int) :
    (pruferAbGrp hn).zsmul k (pruferZeta hn) = (pruferAbGrp hn).zero ↔
      ∃ q : Int, k = (n : Int) * q := by
  unfold pruferZeta
  rw [prufer_zsmul]
  constructor
  · intro h
    rcases Quotient.exact h with ⟨q, hq⟩
    simp only [powNat, Int.mul_one, Int.zero_mul, Int.sub_zero, Nat.add_zero] at hq
    exact ⟨q, by rw [hq, Int.mul_comm]⟩
  · rintro ⟨q, rfl⟩
    apply Quotient.sound
    refine ⟨q, ?_⟩
    simp only [powNat, Int.mul_one, Int.mul_comm]
    omega

private lemma prufer_div {n : Nat} (hn : 1 ≤ n) : (pruferAbGrp hn).IsDivisible n := by
  intro a
  refine Quotient.inductionOn a fun x => ?_
  refine ⟨Quotient.mk (pruferSetoid hn) (x.1, x.2 + 1), ?_⟩
  rw [prufer_nsmul]
  apply Quotient.sound
  refine ⟨0, ?_⟩
  simp only [Int.zero_mul, powNat]
  rw [Int.mul_assoc (n : Int) x.1, Int.mul_comm x.1 (powNat n x.2),
      ← Int.mul_assoc (n : Int), Int.mul_comm ((n : Int) * powNat n x.2) x.1]
  omega

private lemma prufer_ntors {n : Nat} (hn : 1 ≤ n) (a : (pruferAbGrp hn).Carrier)
    (ha : (pruferAbGrp hn).nsmul n a = (pruferAbGrp hn).zero) :
    ∃ r : Int, a = (pruferAbGrp hn).zsmul r (pruferZeta hn) := by
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  rw [prufer_nsmul] at hx
  rcases Quotient.exact hx with ⟨q, hq⟩
  simp only [powNat, Int.mul_one, Int.zero_mul, Int.sub_zero, Nat.add_zero] at hq
  cases x with
  | mk num exp =>
    cases exp with
    | zero =>
      refine ⟨0, ?_⟩
      unfold pruferZeta
      rw [prufer_zsmul]
      apply Quotient.sound
      refine ⟨num, ?_⟩
      simp [powNat]
    | succ e =>
      refine ⟨q, ?_⟩
      unfold pruferZeta
      rw [prufer_zsmul]
      apply Quotient.sound
      refine ⟨0, ?_⟩
      simp only [Int.zero_mul, powNat, Int.mul_one] at hq ⊢
      have hpos : (n : Int) ≠ 0 := by omega
      apply Int.eq_of_mul_eq_mul_left hpos
      grind

/-- Trivial `C_n`-module on `Unit`. -/
private def unitCyclicModule (n : Nat) : CyclicModule n where
  ab :=
    { Carrier := Unit
      zero := ()
      add := fun _ _ => ()
      neg := fun _ => ()
      add_assoc := fun _ _ _ => rfl
      add_comm := fun _ _ => rfl
      zero_add := fun _ => rfl
      neg_add := fun _ => rfl }
  act := id
  act_add := fun _ _ => rfl
  act_pow_n := fun x => by
    have h : ∀ k, iterFun id k x = x := fun k => by induction k with | zero => rfl | succ _ ih => exact ih
    exact h n

/-- `ℤ[1/2]` with sign action `x ↦ -x` for Part 10 (`n = 2` with nontrivial `P`-action). -/
private def dyadicRel (x y : Int × Nat) : Prop :=
  x.1 * powNat 2 y.2 = y.1 * powNat 2 x.2

private def dyadicSetoid : Setoid (Int × Nat) where
  r := dyadicRel
  iseqv :=
    ⟨fun _ => rfl,
     fun h => h.symm,
     fun {x y z} hxy hyz => by
       have hpos : powNat 2 y.2 ≠ 0 := by have := powNat_pos (by omega : 1 ≤ 2) y.2; omega
       apply Int.eq_of_mul_eq_mul_right hpos
       calc x.1 * powNat 2 z.2 * powNat 2 y.2
           = x.1 * powNat 2 y.2 * powNat 2 z.2 := by
               rw [Int.mul_assoc, Int.mul_comm (powNat 2 z.2), ← Int.mul_assoc]
         _ = y.1 * powNat 2 x.2 * powNat 2 z.2 := by rw [hxy]
         _ = y.1 * powNat 2 z.2 * powNat 2 x.2 := by
               rw [Int.mul_assoc, Int.mul_comm (powNat 2 x.2), ← Int.mul_assoc]
         _ = z.1 * powNat 2 y.2 * powNat 2 x.2 := by rw [hyz]
         _ = z.1 * powNat 2 x.2 * powNat 2 y.2 := by
               rw [Int.mul_assoc, Int.mul_comm (powNat 2 y.2), ← Int.mul_assoc]⟩

private def dyadicAbGrp : AbGrp where
  Carrier := Quotient dyadicSetoid
  zero := Quotient.mk dyadicSetoid (0, 0)
  add := Quotient.lift₂ (fun x y => Quotient.mk dyadicSetoid (pruferAdd 2 x y))
    (fun x1 y1 x2 y2 hx hy => Quotient.sound (by
      change dyadicRel x1 x2 at hx
      change dyadicRel y1 y2 at hy
      change dyadicRel _ _
      simp only [dyadicRel, pruferAdd, Int.add_mul, powNat_add] at hx hy ⊢
      grind))
  neg := Quotient.lift (fun x => Quotient.mk dyadicSetoid (pruferNeg x))
    (fun _ _ h => Quotient.sound (by
      change dyadicRel _ _ at h
      change dyadicRel _ _
      simp only [dyadicRel, pruferNeg, Int.neg_mul] at h ⊢
      rw [h]))
  add_assoc := fun a b c => by
    refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
      change dyadicRel _ _
      simp only [dyadicRel, pruferAdd, powNat_add, Int.add_mul]
      grind)
  add_comm := fun a b => by
    refine Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
      change dyadicRel _ _
      simp only [dyadicRel, pruferAdd]
      have h1 : powNat 2 (y.2 + x.2) = powNat 2 (x.2 + y.2) := by congr 1; omega
      rw [h1, Int.add_comm (x.1 * powNat 2 y.2)])
  zero_add := fun a => by
    refine Quotient.inductionOn a fun x => Quotient.sound (by
      change dyadicRel _ _
      simp [dyadicRel, pruferAdd, powNat])
  neg_add := fun a => by
    refine Quotient.inductionOn a fun x => Quotient.sound (by
      change dyadicRel _ _
      simp [dyadicRel, pruferAdd, pruferNeg, powNat, Int.neg_mul]
      omega)

private def dyadicSignC2 : CyclicModule 2 where
  ab := dyadicAbGrp
  act := dyadicAbGrp.neg
  act_add := fun x y => neg_add_rev dyadicAbGrp x y
  act_pow_n := fun x => neg_neg dyadicAbGrp x

private lemma dyadic_div2 : dyadicAbGrp.IsDivisible 2 := by
  intro a
  refine Quotient.inductionOn a fun x => ?_
  let q : dyadicAbGrp.Carrier := Quotient.mk dyadicSetoid (x.1, x.2 + 1)
  refine ⟨q, ?_⟩
  simp only [AbGrp.nsmul, add_zero]
  apply Quotient.sound
  change dyadicRel _ _
  simp only [dyadicRel, pruferAdd, powNat_add, powNat]
  grind

private lemma dyadic_tf2 : dyadicAbGrp.IsTorsionFree 2 := by
  intro a ha
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  simp only [AbGrp.nsmul] at hx
  have hrel : dyadicRel _ _ := Quotient.exact hx
  simp only [dyadicRel, pruferAdd, powNat, Int.mul_one, Int.zero_mul, Nat.add_zero, Int.add_zero] at hrel
  have hpos : powNat 2 x.2 ≠ 0 := by have := powNat_pos (by omega : 1 ≤ 2) x.2; omega
  have h2x : (2 * x.1) * powNat 2 x.2 = 0 := by grind
  have hx1 : x.1 = 0 := by
    rcases Int.mul_eq_zero.mp h2x with h0 | h0
    · omega
    · exact absurd h0 hpos
  apply Quotient.sound
  change dyadicRel _ _
  simp [dyadicRel, hx1, powNat]

/-- Build a `KummerLaurentUnits n` from `pruferAbGrp hn` and any uniquely `n`-divisible `P`. -/
private def mkKummer {n : Nat} (hn : 1 ≤ n) (P : CyclicModule n)
    (hPdiv : P.ab.IsDivisible n) (hPtf : P.ab.IsTorsionFree n) : KummerLaurentUnits n :=
  let A := pruferAbGrp hn
  let z := pruferZeta hn
  let abM : AbGrp :=
    { Carrier := Int × A.Carrier × P.ab.Carrier
      zero := (0, A.zero, P.ab.zero)
      add := fun x y => (x.1 + y.1, A.add x.2.1 y.2.1, P.ab.add x.2.2 y.2.2)
      neg := fun x => (-x.1, A.neg x.2.1, P.ab.neg x.2.2)
      add_assoc := fun x y w => Prod.ext (Int.add_assoc _ _ _)
        (Prod.ext (A.add_assoc _ _ _) (P.ab.add_assoc _ _ _))
      add_comm := fun x y => Prod.ext (Int.add_comm _ _)
        (Prod.ext (A.add_comm _ _) (P.ab.add_comm _ _))
      zero_add := fun x => Prod.ext (Int.zero_add _)
        (Prod.ext (A.zero_add _) (P.ab.zero_add _))
      neg_add := fun x => Prod.ext (Int.add_left_neg _)
        (Prod.ext (A.neg_add _) (P.ab.neg_add _)) }
  let actM : abM.Carrier → abM.Carrier :=
    fun x => (x.1, A.add x.2.1 (A.zsmul x.1 z), P.act x.2.2)
  have hiterM : ∀ (k : Nat) (x : abM.Carrier),
      iterFun actM k x = (x.1, A.add x.2.1 (A.zsmul ((k : Int) * x.1) z), iterFun P.act k x.2.2) := by
    intro k x
    induction k with
    | zero =>
      simp only [iterFun, Int.ofNat_zero, Int.zero_mul, zsmul_zero_left, add_zero]
      rfl
    | succ j ih =>
      simp only [iterFun, ih, actM]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      rw [A.add_assoc, ← zsmul_add_left]
      have h1 : (j : Int) * x.1 + x.1 = ((j + 1 : Nat) : Int) * x.1 := by
        have h' : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
        rw [h', Int.add_mul, Int.one_mul]
      rw [h1]
  have hact_pow : ∀ x : abM.Carrier, iterFun actM n x = x := by
    intro x
    rw [hiterM n x]
    refine Prod.ext rfl (Prod.ext ?_ (P.act_pow_n x.2.2))
    have hz : A.zsmul ((n : Int) * x.1) z = A.zero := (prufer_zeta_order hn _).mpr ⟨x.1, rfl⟩
    rw [hz, add_zero]
  have hact_add : ∀ x y : abM.Carrier, actM (abM.add x y) = abM.add (actM x) (actM y) := by
    intro x y
    refine Prod.ext rfl (Prod.ext ?_ (P.act_add _ _))
    change A.add (A.add x.2.1 y.2.1) (A.zsmul (x.1 + y.1) z) =
      A.add (A.add x.2.1 (A.zsmul x.1 z)) (A.add y.2.1 (A.zsmul y.1 z))
    rw [zsmul_add_left, A.add_assoc x.2.1 y.2.1, ← A.add_assoc y.2.1 (A.zsmul x.1 z),
        A.add_comm y.2.1 (A.zsmul x.1 z), A.add_assoc (A.zsmul x.1 z), ← A.add_assoc x.2.1]
  have hzsmul_u : ∀ m : Int, abM.zsmul m (1, A.zero, P.ab.zero) = (m, A.zero, P.ab.zero) := by
    intro m
    have hns : ∀ k : Nat, abM.nsmul k (1, A.zero, P.ab.zero) = ((k : Int), A.zero, P.ab.zero) := by
      intro k
      induction k with
      | zero => rfl
      | succ j ih =>
        simp only [AbGrp.nsmul, ih]
        dsimp only [abM]
        refine Prod.ext (by omega) (Prod.ext (A.zero_add A.zero) (P.ab.zero_add P.ab.zero))
    cases m with
    | ofNat k => exact hns k
    | negSucc k =>
      simp only [AbGrp.zsmul, hns]
      dsimp only [abM]
      refine Prod.ext (by omega) (Prod.ext (neg_zero A) (neg_zero P.ab))
  { M := ⟨abM, actM, hact_add, hact_pow⟩
    AUnits := A
    P := P
    inclA := ⟨fun a => (0, a, P.ab.zero), fun a b =>
      Prod.ext rfl (Prod.ext rfl (P.ab.zero_add _).symm)⟩
    inclP := ⟨fun p => (0, A.zero, p), fun p q =>
      Prod.ext rfl (Prod.ext (A.zero_add _).symm rfl)⟩
    inclA_act := fun a => Prod.ext rfl (Prod.ext (by change A.add a (A.zsmul 0 z) = a; rw [zsmul_zero_left, add_zero]) (act_zero P))
    inclP_act := fun p => Prod.ext rfl (Prod.ext (by change A.add A.zero (A.zsmul 0 z) = A.zero; rw [zsmul_zero_left, add_zero]) rfl)
    u := (1, A.zero, P.ab.zero)
    zeta := z
    zeta_order := prufer_zeta_order hn
    act_u := Prod.ext (by change (1 : Int) = 1 + 0; omega) (Prod.ext (by
      change A.add A.zero (A.zsmul 1 z) = A.add A.zero z
      rw [A.zero_add, A.zero_add]
      change A.add z A.zero = z
      exact add_zero A z) (by change P.act P.ab.zero = P.ab.add P.ab.zero P.ab.zero; rw [act_zero, P.ab.zero_add]))
    AUnits_div := prufer_div hn
    AUnits_ntors := prufer_ntors hn
    P_div := hPdiv
    P_tf := hPtf
    decomp := fun x => ⟨x.1, x.2.1, x.2.2, by
      rw [hzsmul_u]
      refine Prod.ext (by change x.1 = x.1 + (0 + 0); omega) (Prod.ext ?_ ?_)
      · change x.2.1 = A.add A.zero (A.add x.2.1 A.zero)
        rw [A.zero_add, add_zero]
      · change x.2.2 = P.ab.add P.ab.zero (P.ab.add P.ab.zero x.2.2)
        rw [P.ab.zero_add, P.ab.zero_add]⟩
    decomp_unique := fun m1 m2 a1 a2 p1 p2 h => by
      rw [hzsmul_u, hzsmul_u] at h
      have h1 : m1 + (0 + 0) = m2 + (0 + 0) := congrArg Prod.fst h
      have h2 : A.add A.zero (A.add a1 A.zero) = A.add A.zero (A.add a2 A.zero) :=
        congrArg (fun t => t.2.1) h
      have h3 : P.ab.add P.ab.zero (P.ab.add P.ab.zero p1) =
          P.ab.add P.ab.zero (P.ab.add P.ab.zero p2) := congrArg (fun t => t.2.2) h
      rw [A.zero_add, add_zero, A.zero_add, add_zero] at h2
      rw [P.ab.zero_add, P.ab.zero_add, P.ab.zero_add, P.ab.zero_add] at h3
      exact ⟨by omega, h2, h3⟩ }

end OMA.S_mo_282163_Proof

theorem OMA.solution : type_of% @OMA.S_mo_282163.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n M
    exact ⟨OMA.S_mo_282163_Proof.norm_aug M,
      OMA.S_mo_282163_Proof.act_norm M,
      fun _ hdiv htf => OMA.S_mo_282163_Proof.acyclic_of_uniq_div M hdiv htf⟩
  · intro n hn K
    exact OMA.S_mo_282163_Proof.kummer_cohom_zero hn K
  · intro n r hn K
    have hK := OMA.S_mo_282163_Proof.kummer_cohom_zero hn K
    exact OMA.S_mo_282163_Proof.splitTorus_cohom_zero K.M r hK.1 hK.2
  · intro K
    have hK := OMA.S_mo_282163_Proof.kummer_cohom_zero (by omega : 1 ≤ 2) K
    exact OMA.S_mo_282163_Proof.signTwist_cohom_zero K.M hK.1 hK.2
  · intro _ _ _ _ S h1 h2
    exact OMA.S_mo_282163_Proof.hs_iso S h1 h2
  · refine ⟨⟨(1 : Int), rfl⟩, ?_⟩
    intro h
    have hval : (1 : Int) = (0 : Int) := congrArg Subtype.val h
    omega
  · intro x
    apply Subtype.ext
    let m : Int := x.1
    have hm : -m = m := x.2
    change m = 0
    omega
  · refine ⟨⟨(1 : Int), Int.neg_neg (1 : Int)⟩, ?_⟩
    intro h
    have hval : (1 : Int) = (0 : Int) := congrArg Subtype.val h
    omega
  · intro n hn
    exact ⟨OMA.S_mo_282163_Proof.mkKummer hn
      (OMA.S_mo_282163_Proof.unitCyclicModule n)
      (fun _ => ⟨(), rfl⟩)
      (fun _ _ => rfl)⟩
  · refine ⟨OMA.S_mo_282163_Proof.mkKummer (by omega : 1 ≤ 2)
      OMA.S_mo_282163_Proof.dyadicSignC2
      OMA.S_mo_282163_Proof.dyadic_div2
      OMA.S_mo_282163_Proof.dyadic_tf2,
      Quotient.mk OMA.S_mo_282163_Proof.dyadicSetoid (1, 0), ?_⟩
    intro h
    have hrel := Quotient.exact h
    change (-1 : Int) * 1 = (1 : Int) * 1 at hrel
    omega
