import OMAStatements.S_mo_25407
import Mathlib.Tactic.Ring

namespace OMA.S_mo_25407_Proof

open OMA.S_mo_25407

private lemma cr_add_zero (R : CommRingData) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma cr_mul_zero (R : CommRingData) (x : R.Carrier) : R.mul x R.zero = R.zero := by
  have h : R.add (R.mul x R.zero) (R.mul x R.zero) = R.mul x R.zero := by
    rw [← R.mul_add, cr_add_zero]
  have h2 := congrArg (fun z => R.add z (R.neg (R.mul x R.zero))) h
  rw [R.add_assoc, R.add_neg, cr_add_zero] at h2
  exact h2

private def toCommRing (R : CommRingData) : _root_.CommRing R.Carrier where
  add := R.add
  zero := R.zero
  neg := R.neg
  mul := R.mul
  one := R.one
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := cr_add_zero R
  add_comm := R.add_comm
  neg_add_cancel := fun x => by change R.add (R.neg x) x = R.zero; rw [R.add_comm, R.add_neg]
  nsmul := @nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec _ ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  mul_assoc := R.mul_assoc
  mul_comm := R.mul_comm
  one_mul := R.one_mul
  mul_one := fun x => by change R.mul x R.one = x; rw [R.mul_comm, R.one_mul]
  zero_mul := fun x => by change R.mul R.zero x = R.zero; rw [R.mul_comm]; exact cr_mul_zero R x
  mul_zero := cr_mul_zero R
  left_distrib := R.mul_add
  right_distrib := fun a b c => by
    change R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

private lemma crPow_zero_of_pos (R : CommRingData) :
    ∀ k : Nat, 1 ≤ k → crPow R R.zero k = R.zero
  | 0, hk => by omega
  | k + 1, _ => by
    simp only [crPow]
    exact cr_mul_zero R _

private lemma part1 (R : CommRingData) :
    nodalCubic R R.zero R.zero R.one = R.zero ∧
    nodalCubicDx R R.zero R.zero R.one = R.zero ∧
    nodalCubicDy R R.zero R.zero R.one = R.zero ∧
    nodalCubicDz R R.zero R.zero R.one = R.zero ∧
    (∀ x y : R.Carrier,
      R.add (R.mul y y) (R.neg (R.mul x x)) =
        R.mul (R.add y (R.neg x)) (R.add y x)) ∧
    (∀ (m : Nat), 2 ≤ m → ∀ x y z : R.Carrier, nodalCubic R x y z = R.zero →
      crPow R (nodalCubic R x y z) m = R.zero ∧
      thickCubicDx R m x y z = R.zero ∧
      thickCubicDy R m x y z = R.zero ∧
      thickCubicDz R m x y z = R.zero) := by
  letI : _root_.CommRing R.Carrier := toCommRing R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (0 : R.Carrier) * 0 * 1 + -(0 * 0 * 0 + 0 * 0 * 1) = 0; ring
  · change -(crNat R 3 * ((0 : R.Carrier) * 0) + crNat R 2 * (0 * 1)) = 0; ring
  · change crNat R 2 * ((0 : R.Carrier) * 1) = 0; ring
  · change (0 : R.Carrier) * 0 + -(0 * 0) = 0; ring
  · intro x y; change y * y + -(x * x) = (y + -x) * (y + x); ring
  · intro m hm x y z h0
    have hpow : crPow R R.zero (m - 1) = R.zero := crPow_zero_of_pos R (m - 1) (by omega)
    refine ⟨by rw [h0]; exact crPow_zero_of_pos R m (by omega), ?_, ?_, ?_⟩
    · simp only [thickCubicDx, h0, hpow]
      change crNat R m * (0 : R.Carrier) * nodalCubicDx R x y z = 0; ring
    · simp only [thickCubicDy, h0, hpow]
      change crNat R m * (0 : R.Carrier) * nodalCubicDy R x y z = 0; ring
    · simp only [thickCubicDz, h0, hpow]
      change crNat R m * (0 : R.Carrier) * nodalCubicDz R x y z = 0; ring

-- Finite sum helpers for finSumR
private lemma finSumR_go_zero (R : CommRingData) (n : Nat) (f : Fin n → R.Carrier)
    (hf : ∀ i, f i = R.zero) :
    ∀ (k : Nat) (hk : k ≤ n), finSumR.go R n f k hk = R.zero
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [finSumR.go, finSumR_go_zero R n f hf k (Nat.le_of_succ_le hk),
      hf ⟨k, hk⟩, R.zero_add]

private lemma finSumR_zero (R : CommRingData) (n : Nat) (f : Fin n → R.Carrier)
    (hf : ∀ i, f i = R.zero) : finSumR R n f = R.zero :=
  finSumR_go_zero R n f hf n (Nat.le_refl n)

private lemma finSumR_go_add (R : CommRingData) (n : Nat) (f g : Fin n → R.Carrier) :
    ∀ (k : Nat) (hk : k ≤ n),
      finSumR.go R n (fun i => R.add (f i) (g i)) k hk =
        R.add (finSumR.go R n f k hk) (finSumR.go R n g k hk)
  | 0, _ => (R.zero_add R.zero).symm
  | k + 1, hk => by
    letI : _root_.CommRing R.Carrier := toCommRing R
    simp only [finSumR.go, finSumR_go_add R n f g k (Nat.le_of_succ_le hk)]
    change (finSumR.go R n f k _ + finSumR.go R n g k _) + (f ⟨k, hk⟩ + g ⟨k, hk⟩) =
      (finSumR.go R n f k _ + f ⟨k, hk⟩) + (finSumR.go R n g k _ + g ⟨k, hk⟩)
    ring

private lemma finSumR_add (R : CommRingData) (n : Nat) (f g : Fin n → R.Carrier) :
    finSumR R n (fun i => R.add (f i) (g i)) = R.add (finSumR R n f) (finSumR R n g) :=
  finSumR_go_add R n f g n (Nat.le_refl n)

private lemma finSumR_go_mul_left (R : CommRingData) (n : Nat) (c : R.Carrier)
    (f : Fin n → R.Carrier) :
    ∀ (k : Nat) (hk : k ≤ n),
      finSumR.go R n (fun i => R.mul c (f i)) k hk = R.mul c (finSumR.go R n f k hk)
  | 0, _ => (cr_mul_zero R c).symm
  | k + 1, hk => by
    simp only [finSumR.go, finSumR_go_mul_left R n c f k (Nat.le_of_succ_le hk), R.mul_add]

private lemma finSumR_mul_left (R : CommRingData) (n : Nat) (c : R.Carrier)
    (f : Fin n → R.Carrier) :
    finSumR R n (fun i => R.mul c (f i)) = R.mul c (finSumR R n f) :=
  finSumR_go_mul_left R n c f n (Nat.le_refl n)

private lemma finSumR_mul_right (R : CommRingData) (n : Nat) (f : Fin n → R.Carrier)
    (c : R.Carrier) :
    finSumR R n (fun i => R.mul (f i) c) = R.mul (finSumR R n f) c := by
  have h1 : (fun i => R.mul (f i) c) = (fun i => R.mul c (f i)) := by
    funext i; exact R.mul_comm _ _
  rw [h1, finSumR_mul_left, R.mul_comm]

private lemma finSumR_go_comm (R : CommRingData) (n : Nat) (f : Fin n → Fin n → R.Carrier) :
    ∀ (k : Nat) (hk : k ≤ n),
      finSumR.go R n (fun i => finSumR R n (fun j => f i j)) k hk =
        finSumR R n (fun j => finSumR.go R n (fun i => f i j) k hk)
  | 0, _ => (finSumR_zero R n _ (fun _ => rfl)).symm
  | k + 1, hk => by
    simp only [finSumR.go, finSumR_go_comm R n f k (Nat.le_of_succ_le hk), ← finSumR_add]

private lemma finSumR_comm (R : CommRingData) (n : Nat) (f : Fin n → Fin n → R.Carrier) :
    finSumR R n (fun i => finSumR R n (fun j => f i j)) =
      finSumR R n (fun j => finSumR R n (fun i => f i j)) :=
  finSumR_go_comm R n f n (Nat.le_refl n)

private lemma finSumR_go_single (R : CommRingData) (n : Nat) (f : Fin n → R.Carrier)
    (j : Fin n) (hf : ∀ i, i ≠ j → f i = R.zero) :
    ∀ (k : Nat) (hk : k ≤ n),
      finSumR.go R n f k hk = if j.1 < k then f j else R.zero
  | 0, _ => by simp [finSumR.go]
  | k + 1, hk => by
    simp only [finSumR.go, finSumR_go_single R n f j hf k (Nat.le_of_succ_le hk)]
    by_cases hjk : j.1 < k
    · have hjk1 : j.1 < k + 1 := by omega
      have hne : (⟨k, hk⟩ : Fin n) ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [if_pos hjk, if_pos hjk1, hf ⟨k, hk⟩ hne, cr_add_zero]
    · by_cases hjeq : j.1 = k
      · have hjk1 : j.1 < k + 1 := by omega
        have heq : (⟨k, hk⟩ : Fin n) = j := Fin.ext hjeq.symm
        rw [if_neg hjk, if_pos hjk1, heq, R.zero_add]
      · have hjk1 : ¬(j.1 < k + 1) := by omega
        have hne : (⟨k, hk⟩ : Fin n) ≠ j := fun h => hjeq (congrArg Fin.val h).symm
        rw [if_neg hjk, if_neg hjk1, hf ⟨k, hk⟩ hne, R.zero_add]

private lemma finSumR_single (R : CommRingData) (n : Nat) (f : Fin n → R.Carrier)
    (j : Fin n) (hf : ∀ i, i ≠ j → f i = R.zero) :
    finSumR R n f = f j := by
  unfold finSumR
  rw [finSumR_go_single R n f j hf n (Nat.le_refl n), if_pos j.2]

-- Matrix helpers
private lemma matAdd_zero (R : CommRingData) (n : Nat) (A : Mat R n) :
    matAdd R n A (matZero R n) = A := by
  funext i j; exact cr_add_zero R (A i j)

private lemma matZero_add (R : CommRingData) (n : Nat) (A : Mat R n) :
    matAdd R n (matZero R n) A = A := by
  funext i j; exact R.zero_add (A i j)

private lemma matMul_zero (R : CommRingData) (n : Nat) (A : Mat R n) :
    matMul R n A (matZero R n) = matZero R n := by
  funext i j
  exact finSumR_zero R n _ (fun k => cr_mul_zero R (A i k))

private lemma matZero_mul (R : CommRingData) (n : Nat) (A : Mat R n) :
    matMul R n (matZero R n) A = matZero R n := by
  funext i j
  exact finSumR_zero R n _ (fun k => by rw [R.mul_comm]; exact cr_mul_zero R (A k j))

private lemma matMul_one (R : CommRingData) (n : Nat) (A : Mat R n) :
    matMul R n A (matOne R n) = A := by
  funext i j
  simp only [matMul, matOne]
  rw [finSumR_single R n _ j (fun k hk => by simp [hk, cr_mul_zero])]
  simp only [↓reduceIte]
  rw [R.mul_comm, R.one_mul]

private lemma matOne_mul (R : CommRingData) (n : Nat) (A : Mat R n) :
    matMul R n (matOne R n) A = A := by
  funext i j
  simp only [matMul, matOne]
  rw [finSumR_single R n _ i (fun k hk => by rw [if_neg hk.symm, R.mul_comm]; exact cr_mul_zero R _)]
  simp only [↓reduceIte, R.one_mul]

private lemma matMul_assoc (R : CommRingData) (n : Nat) (A B C : Mat R n) :
    matMul R n (matMul R n A B) C = matMul R n A (matMul R n B C) := by
  funext i j
  simp only [matMul]
  trans finSumR R n (fun k => finSumR R n (fun l => R.mul (R.mul (A i l) (B l k)) (C k j)))
  · congr 1; funext k; rw [← finSumR_mul_right]
  · rw [finSumR_comm]
    congr 1; funext l
    rw [← finSumR_mul_left]
    congr 1; funext k; exact R.mul_assoc _ _ _

private lemma matVec_add (R : CommRingData) (n : Nat) (U V : Mat R n) (w : Fin n → R.Carrier) :
    matVec R n (matAdd R n U V) w = fun i => R.add (matVec R n U w i) (matVec R n V w i) := by
  funext i
  simp only [matVec, matAdd]
  rw [← finSumR_add]
  congr 1; funext k
  rw [R.mul_comm, R.mul_add, R.mul_comm (w k), R.mul_comm (w k)]

private lemma matVec_mul (R : CommRingData) (n : Nat) (U V : Mat R n) (w : Fin n → R.Carrier) :
    matVec R n U (matVec R n V w) = matVec R n (matMul R n U V) w := by
  funext i
  simp only [matVec, matMul]
  trans finSumR R n (fun k => finSumR R n (fun l => R.mul (U i k) (R.mul (V k l) (w l))))
  · congr 1; funext k; rw [← finSumR_mul_left]
  · rw [finSumR_comm]
    congr 1; funext l
    rw [← finSumR_mul_right]
    congr 1; funext k; exact (R.mul_assoc _ _ _).symm

private lemma matVec_zero (R : CommRingData) (n : Nat) (w : Fin n → R.Carrier) :
    matVec R n (matZero R n) w = fun _ => R.zero := by
  funext i
  exact finSumR_zero R n _ (fun k => by rw [R.mul_comm]; exact cr_mul_zero R (w k))

private lemma part2 (R : CommRingData) (n : Nat) (U V : Mat R n)
    (hUV : matMul R n U V = matZero R n)
    (hVU : matMul R n V U = matZero R n)
    (hinj : ∀ w : Fin n → R.Carrier, matVec R n (matAdd R n U V) w = (fun _ => R.zero) →
      w = (fun _ => R.zero))
    (y x1 x2 : Fin n → R.Carrier)
    (hy1 : y = matVec R n U x1) (hy2 : y = matVec R n V x2) :
    y = (fun _ => R.zero) := by
  apply hinj y
  rw [matVec_add]
  funext i
  have h1 : matVec R n U y i = R.zero := by
    rw [hy2, matVec_mul, hUV, matVec_zero]
  have h2 : matVec R n V y i = R.zero := by
    rw [hy1, matVec_mul, hVU, matVec_zero]
  rw [h1, h2, R.zero_add]

-- Part 3: BlockMat4 wildness
@[local simp] private lemma wildU_00 (R : CommRingData) (n : Nat) (A : Mat R n) : wildU R n A 0 0 = matZero R n := rfl
@[local simp] private lemma wildU_01 (R : CommRingData) (n : Nat) (A : Mat R n) : wildU R n A 0 1 = matZero R n := rfl
@[local simp] private lemma wildU_02 (R : CommRingData) (n : Nat) (A : Mat R n) : wildU R n A 0 2 = matZero R n := rfl
@[local simp] private lemma wildU_03 (R : CommRingData) (n : Nat) (A : Mat R n) : wildU R n A 0 3 = matZero R n := rfl
@[local simp] private lemma wildU_10 (R : CommRingData) (n : Nat) (A : Mat R n) : wildU R n A 1 0 = matOne R n := rfl
@[local simp] private lemma wildU_11 (R : CommRingData) (n : Nat) (A : Mat R n) : wildU R n A 1 1 = matZero R n := rfl
@[local simp] private lemma wildU_12 (R : CommRingData) (n : Nat) (A : Mat R n) : wildU R n A 1 2 = matZero R n := rfl
@[local simp] private lemma wildU_13 (R : CommRingData) (n : Nat) (A : Mat R n) : wildU R n A 1 3 = matZero R n := rfl
@[local simp] private lemma wildU_20 (R : CommRingData) (n : Nat) (A : Mat R n) : wildU R n A 2 0 = matZero R n := rfl
@[local simp] private lemma wildU_21 (R : CommRingData) (n : Nat) (A : Mat R n) : wildU R n A 2 1 = matZero R n := rfl
@[local simp] private lemma wildU_22 (R : CommRingData) (n : Nat) (A : Mat R n) : wildU R n A 2 2 = matZero R n := rfl
@[local simp] private lemma wildU_23 (R : CommRingData) (n : Nat) (A : Mat R n) : wildU R n A 2 3 = matZero R n := rfl
@[local simp] private lemma wildU_30 (R : CommRingData) (n : Nat) (A : Mat R n) : wildU R n A 3 0 = matZero R n := rfl
@[local simp] private lemma wildU_31 (R : CommRingData) (n : Nat) (A : Mat R n) : wildU R n A 3 1 = A := rfl
@[local simp] private lemma wildU_32 (R : CommRingData) (n : Nat) (A : Mat R n) : wildU R n A 3 2 = matOne R n := rfl
@[local simp] private lemma wildU_33 (R : CommRingData) (n : Nat) (A : Mat R n) : wildU R n A 3 3 = matZero R n := rfl

@[local simp] private lemma wildV_00 (R : CommRingData) (n : Nat) (B : Mat R n) : wildV R n B 0 0 = matZero R n := rfl
@[local simp] private lemma wildV_01 (R : CommRingData) (n : Nat) (B : Mat R n) : wildV R n B 0 1 = matZero R n := rfl
@[local simp] private lemma wildV_02 (R : CommRingData) (n : Nat) (B : Mat R n) : wildV R n B 0 2 = matZero R n := rfl
@[local simp] private lemma wildV_03 (R : CommRingData) (n : Nat) (B : Mat R n) : wildV R n B 0 3 = matZero R n := rfl
@[local simp] private lemma wildV_10 (R : CommRingData) (n : Nat) (B : Mat R n) : wildV R n B 1 0 = matZero R n := rfl
@[local simp] private lemma wildV_11 (R : CommRingData) (n : Nat) (B : Mat R n) : wildV R n B 1 1 = matZero R n := rfl
@[local simp] private lemma wildV_12 (R : CommRingData) (n : Nat) (B : Mat R n) : wildV R n B 1 2 = matZero R n := rfl
@[local simp] private lemma wildV_13 (R : CommRingData) (n : Nat) (B : Mat R n) : wildV R n B 1 3 = matZero R n := rfl
@[local simp] private lemma wildV_20 (R : CommRingData) (n : Nat) (B : Mat R n) : wildV R n B 2 0 = matOne R n := rfl
@[local simp] private lemma wildV_21 (R : CommRingData) (n : Nat) (B : Mat R n) : wildV R n B 2 1 = matZero R n := rfl
@[local simp] private lemma wildV_22 (R : CommRingData) (n : Nat) (B : Mat R n) : wildV R n B 2 2 = matZero R n := rfl
@[local simp] private lemma wildV_23 (R : CommRingData) (n : Nat) (B : Mat R n) : wildV R n B 2 3 = matZero R n := rfl
@[local simp] private lemma wildV_30 (R : CommRingData) (n : Nat) (B : Mat R n) : wildV R n B 3 0 = matZero R n := rfl
@[local simp] private lemma wildV_31 (R : CommRingData) (n : Nat) (B : Mat R n) : wildV R n B 3 1 = matOne R n := rfl
@[local simp] private lemma wildV_32 (R : CommRingData) (n : Nat) (B : Mat R n) : wildV R n B 3 2 = B := rfl
@[local simp] private lemma wildV_33 (R : CommRingData) (n : Nat) (B : Mat R n) : wildV R n B 3 3 = matZero R n := rfl

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private lemma wildU_mul_wildV (R : CommRingData) (n : Nat) (A B : Mat R n) :
    bmMul R n (wildU R n A) (wildV R n B) =
      fun i j => if i = 3 ∧ j = 0 then matOne R n else matZero R n := by
  funext i j
  revert i j
  apply fin4_cases <;> apply fin4_cases <;>
    simp [bmMul, matZero_mul, matMul_zero, matOne_mul, matZero_add, matAdd_zero]

private lemma wildV_mul_wildU (R : CommRingData) (n : Nat) (A B : Mat R n) :
    bmMul R n (wildV R n B) (wildU R n A) =
      fun i j => if i = 3 ∧ j = 0 then matOne R n else matZero R n := by
  funext i j
  revert i j
  apply fin4_cases <;> apply fin4_cases <;>
    simp [bmMul, matZero_mul, matMul_zero, matOne_mul, matZero_add, matAdd_zero]

private lemma wildU_pow_two (R : CommRingData) (n : Nat) (A : Mat R n) :
    bmPow R n (wildU R n A) 2 =
      fun i j => if i = 3 ∧ j = 0 then A else matZero R n := by
  funext i j
  revert i j
  apply fin4_cases <;> apply fin4_cases <;>
    simp [bmPow, bmMul, bmOne, matZero_mul, matMul_zero, matOne_mul, matMul_one,
      matZero_add, matAdd_zero]

private lemma wildV_pow_two (R : CommRingData) (n : Nat) (B : Mat R n) :
    bmPow R n (wildV R n B) 2 =
      fun i j => if i = 3 ∧ j = 0 then B else matZero R n := by
  funext i j
  revert i j
  apply fin4_cases <;> apply fin4_cases <;>
    simp [bmPow, bmMul, bmOne, matZero_mul, matMul_zero, matOne_mul, matMul_one,
      matZero_add, matAdd_zero]

private lemma bmZero_mul (R : CommRingData) (n : Nat) (M : BlockMat4 R n) :
    bmMul R n (bmZero R n) M = bmZero R n := by
  funext i j
  simp [bmMul, bmZero, matZero_mul, matZero_add]

private lemma bmPow_wildU_ge3 (R : CommRingData) (n : Nat) (A : Mat R n) :
    ∀ m : Nat, 3 ≤ m → bmPow R n (wildU R n A) m = bmZero R n
  | 0, hm | 1, hm | 2, hm => by omega
  | 3, _ => by
    change bmMul R n (bmPow R n (wildU R n A) 2) (wildU R n A) = bmZero R n
    rw [wildU_pow_two]
    funext i j
    revert i j
    apply fin4_cases <;> apply fin4_cases <;>
      simp [bmMul, bmZero, matZero_mul, matMul_zero, matZero_add]
  | m + 4, _ => by
    change bmMul R n (bmPow R n (wildU R n A) (m + 3)) (wildU R n A) = bmZero R n
    rw [bmPow_wildU_ge3 R n A (m + 3) (by omega), bmZero_mul]

private lemma wildU_pow_mul_wildV_pow (R : CommRingData) (n : Nat) (A B : Mat R n)
    (m : Nat) (hm : 2 ≤ m) :
    bmMul R n (bmPow R n (wildU R n A) m) (bmPow R n (wildV R n B) m) = bmZero R n := by
  by_cases hm2 : m = 2
  · subst hm2
    rw [wildU_pow_two, wildV_pow_two]
    funext i j
    revert i j
    apply fin4_cases <;> apply fin4_cases <;>
      simp [bmMul, bmZero, matZero_mul, matMul_zero, matZero_add]
  · rw [bmPow_wildU_ge3 R n A m (by omega), bmZero_mul]

private lemma wild_intertwine (R : CommRingData) (n : Nat)
    (A1 B1 A2 B2 : Mat R n) (Q : BlockMat4 R n)
    (hU : bmMul R n Q (wildU R n A1) = bmMul R n (wildU R n A2) Q)
    (hV : bmMul R n Q (wildV R n B1) = bmMul R n (wildV R n B2) Q) :
    Q 0 1 = matZero R n ∧ Q 0 2 = matZero R n ∧ Q 0 3 = matZero R n ∧
    Q 1 2 = matZero R n ∧ Q 1 3 = matZero R n ∧
    Q 2 1 = matZero R n ∧ Q 2 3 = matZero R n ∧
    Q 1 1 = Q 0 0 ∧ Q 2 2 = Q 0 0 ∧ Q 3 3 = Q 0 0 ∧
    Q 3 1 = matAdd R n (matMul R n A2 (Q 1 0)) (Q 2 0) ∧
    Q 3 2 = matAdd R n (Q 1 0) (matMul R n B2 (Q 2 0)) ∧
    matMul R n (Q 0 0) A1 = matMul R n A2 (Q 0 0) ∧
    matMul R n (Q 0 0) B1 = matMul R n B2 (Q 0 0) := by
  have hU_at : ∀ i j : Fin 4, bmMul R n Q (wildU R n A1) i j = bmMul R n (wildU R n A2) Q i j :=
    fun i j => congrFun (congrFun hU i) j
  have hV_at : ∀ i j : Fin 4, bmMul R n Q (wildV R n B1) i j = bmMul R n (wildV R n B2) Q i j :=
    fun i j => congrFun (congrFun hV i) j
  have h01 : Q 0 1 = matZero R n := by
    have h := hU_at 0 0
    simp [bmMul, matMul_zero, matZero_mul, matMul_one, matZero_add, matAdd_zero] at h
    exact h
  have h21 : Q 2 1 = matZero R n := by
    have h := hU_at 2 0
    simp [bmMul, matMul_zero, matZero_mul, matMul_one, matZero_add, matAdd_zero] at h
    exact h
  have h11 : Q 1 1 = Q 0 0 := by
    have h := hU_at 1 0
    simp [bmMul, matMul_zero, matZero_mul, matMul_one, matOne_mul, matZero_add, matAdd_zero] at h
    exact h
  have h31 : Q 3 1 = matAdd R n (matMul R n A2 (Q 1 0)) (Q 2 0) := by
    have h := hU_at 3 0
    simp [bmMul, matMul_zero, matZero_mul, matMul_one, matOne_mul, matZero_add, matAdd_zero] at h
    exact h
  have h02 : Q 0 2 = matZero R n := by
    have h := hV_at 0 0
    simp [bmMul, matMul_zero, matZero_mul, matMul_one, matZero_add, matAdd_zero] at h
    exact h
  have h12 : Q 1 2 = matZero R n := by
    have h := hV_at 1 0
    simp [bmMul, matMul_zero, matZero_mul, matMul_one, matZero_add, matAdd_zero] at h
    exact h
  have h22 : Q 2 2 = Q 0 0 := by
    have h := hV_at 2 0
    simp [bmMul, matMul_zero, matZero_mul, matMul_one, matOne_mul, matZero_add, matAdd_zero] at h
    exact h
  have h32 : Q 3 2 = matAdd R n (Q 1 0) (matMul R n B2 (Q 2 0)) := by
    have h := hV_at 3 0
    simp [bmMul, matMul_zero, matZero_mul, matMul_one, matOne_mul, matZero_add, matAdd_zero] at h
    exact h
  have h03 : Q 0 3 = matZero R n := by
    have h := hU_at 1 3
    simp [bmMul, matMul_zero, matZero_mul, matOne_mul, matZero_add, matAdd_zero] at h
    exact h.symm
  have h13 : Q 1 3 = matZero R n := by
    have h := hU_at 1 2
    simp [bmMul, matMul_zero, matZero_mul, matMul_one, matOne_mul, matZero_add, matAdd_zero, h02] at h
    exact h
  have h23 : Q 2 3 = matZero R n := by
    have h := hU_at 2 2
    simp [bmMul, matMul_zero, matZero_mul, matMul_one, matZero_add, matAdd_zero] at h
    exact h
  have h33 : Q 3 3 = Q 0 0 := by
    have h := hU_at 3 2
    simp [bmMul, matMul_zero, matZero_mul, matMul_one, matOne_mul, matZero_add, matAdd_zero, h12, h22] at h
    exact h
  have hA : matMul R n (Q 0 0) A1 = matMul R n A2 (Q 0 0) := by
    have h := hU_at 3 1
    simp [bmMul, matMul_zero, matZero_mul, matOne_mul, matZero_add, matAdd_zero, h33, h11, h21] at h
    exact h
  have hB : matMul R n (Q 0 0) B1 = matMul R n B2 (Q 0 0) := by
    have h := hV_at 3 2
    simp [bmMul, matMul_zero, matZero_mul, matOne_mul, matZero_add, matAdd_zero, h33, h12, h22] at h
    exact h
  exact ⟨h01, h02, h03, h12, h13, h21, h23, h11, h22, h33, h31, h32, hA, hB⟩

private def diagBlock (R : CommRingData) (n : Nat) (P : Mat R n) : BlockMat4 R n :=
  fun i j => if i = j then P else matZero R n

private lemma bmMul_diagBlock_left (R : CommRingData) (n : Nat) (P : Mat R n) (M : BlockMat4 R n) :
    bmMul R n (diagBlock R n P) M = fun i j => matMul R n P (M i j) := by
  funext i j
  rcases i with ⟨i, hi⟩
  match i with
  | 0 | 1 | 2 | 3 =>
    simp [bmMul, diagBlock, matZero_mul, matZero_add, matAdd_zero]

private lemma bmMul_diagBlock_right (R : CommRingData) (n : Nat) (M : BlockMat4 R n) (P : Mat R n) :
    bmMul R n M (diagBlock R n P) = fun i j => matMul R n (M i j) P := by
  funext i j
  rcases j with ⟨j, hj⟩
  match j with
  | 0 | 1 | 2 | 3 =>
    simp [bmMul, diagBlock, matMul_zero, matZero_add, matAdd_zero]

private lemma diagBlock_intertwine_U (R : CommRingData) (n : Nat) (P A1 A2 : Mat R n)
    (hA : matMul R n P A1 = matMul R n A2 P) :
    bmMul R n (diagBlock R n P) (wildU R n A1) = bmMul R n (wildU R n A2) (diagBlock R n P) := by
  rw [bmMul_diagBlock_left, bmMul_diagBlock_right]
  funext i j
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 1, 0 | 3, 2 => exact (matMul_one R n P).trans (matOne_mul R n P).symm
  | 3, 1 => exact hA
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 1 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 3 =>
    exact (matMul_zero R n P).trans (matZero_mul R n P).symm

private lemma diagBlock_intertwine_V (R : CommRingData) (n : Nat) (P B1 B2 : Mat R n)
    (hB : matMul R n P B1 = matMul R n B2 P) :
    bmMul R n (diagBlock R n P) (wildV R n B1) = bmMul R n (wildV R n B2) (diagBlock R n P) := by
  rw [bmMul_diagBlock_left, bmMul_diagBlock_right]
  funext i j
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 2, 0 | 3, 1 => exact (matMul_one R n P).trans (matOne_mul R n P).symm
  | 3, 2 => exact hB
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 3 =>
    exact (matMul_zero R n P).trans (matZero_mul R n P).symm

private lemma part3_indec (R : CommRingData) (n : Nat) (A B : Mat R n) :
    BlockIndec R n (wildU R n A) (wildV R n B) ↔ PairIndec R n A B := by
  constructor
  · intro hBI P hPP hPA hPB
    let Q := diagBlock R n P
    have hQQ : bmMul R n Q Q = Q := by
      rw [bmMul_diagBlock_left]
      funext i j
      simp only [Q, diagBlock]
      split
      · exact hPP
      · exact matMul_zero R n P
    have hQU : bmMul R n Q (wildU R n A) = bmMul R n (wildU R n A) Q :=
      diagBlock_intertwine_U R n P A A hPA
    have hQV : bmMul R n Q (wildV R n B) = bmMul R n (wildV R n B) Q :=
      diagBlock_intertwine_V R n P B B hPB
    rcases hBI Q hQQ hQU hQV with h0 | h1
    · exact Or.inl (congrFun (congrFun h0 0) 0)
    · exact Or.inr (congrFun (congrFun h1 0) 0)
  · intro hPI Q hQQ hQU hQV
    rcases wild_intertwine R n A B A B Q hQU hQV with
      ⟨h01, h02, h03, h12, h13, h21, h23, h11, h22, h33, h31, h32, hA, hB⟩
    have hQQ_at : ∀ i j : Fin 4, bmMul R n Q Q i j = Q i j :=
      fun i j => congrFun (congrFun hQQ i) j
    have h00 : matMul R n (Q 0 0) (Q 0 0) = Q 0 0 := by
      have h := hQQ_at 0 0
      simp [bmMul, h01, h02, h03, matZero_mul, matAdd_zero] at h
      exact h
    rcases hPI (Q 0 0) h00 hA hB with hP0 | hP1
    · left
      have h10 : Q 1 0 = matZero R n := by
        have h := hQQ_at 1 0
        simp [bmMul, h11, h12, h13, hP0, matZero_mul, matMul_zero, matZero_add, matAdd_zero] at h
        exact h.symm
      have h20 : Q 2 0 = matZero R n := by
        have h := hQQ_at 2 0
        simp [bmMul, h21, h22, h23, hP0, matZero_mul, matMul_zero, matZero_add, matAdd_zero] at h
        exact h.symm
      have h31' : Q 3 1 = matZero R n := by
        rw [h31, h10, h20, matMul_zero, matZero_add]
      have h32' : Q 3 2 = matZero R n := by
        rw [h32, h10, h20, matMul_zero, matZero_add]
      have h30 : Q 3 0 = matZero R n := by
        have h := hQQ_at 3 0
        simp [bmMul, h31', h32', h33, hP0, matZero_mul, matMul_zero, matZero_add, matAdd_zero] at h
        exact h.symm
      funext i j
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, j with
      | 0, 0 => exact hP0
      | 0, 1 => exact h01
      | 0, 2 => exact h02
      | 0, 3 => exact h03
      | 1, 0 => exact h10
      | 1, 1 => exact h11.trans hP0
      | 1, 2 => exact h12
      | 1, 3 => exact h13
      | 2, 0 => exact h20
      | 2, 1 => exact h21
      | 2, 2 => exact h22.trans hP0
      | 2, 3 => exact h23
      | 3, 0 => exact h30
      | 3, 1 => exact h31'
      | 3, 2 => exact h32'
      | 3, 3 => exact h33.trans hP0
    · right
      have hadd_self : ∀ X : Mat R n, matAdd R n X X = X → X = matZero R n := by
        intro X hX
        funext a b
        have h := congrFun (congrFun hX a) b
        simp only [matAdd, matZero] at h ⊢
        have h2 := congrArg (fun z => R.add z (R.neg (X a b))) h
        rw [R.add_assoc, R.add_neg, cr_add_zero] at h2
        exact h2
      have h10 : Q 1 0 = matZero R n := by
        apply hadd_self
        have h := hQQ_at 1 0
        simp [bmMul, h11, h12, h13, hP1, matZero_mul, matOne_mul, matMul_one, matAdd_zero] at h
        exact h
      have h20 : Q 2 0 = matZero R n := by
        apply hadd_self
        have h := hQQ_at 2 0
        simp [bmMul, h21, h22, h23, hP1, matZero_mul, matOne_mul, matMul_one, matZero_add, matAdd_zero] at h
        exact h
      have h31' : Q 3 1 = matZero R n := by
        rw [h31, h10, h20, matMul_zero, matZero_add]
      have h32' : Q 3 2 = matZero R n := by
        rw [h32, h10, h20, matMul_zero, matZero_add]
      have h30 : Q 3 0 = matZero R n := by
        apply hadd_self
        have h := hQQ_at 3 0
        simp [bmMul, h31', h32', h33, hP1, matZero_mul, matOne_mul, matMul_one, matZero_add, matAdd_zero] at h
        exact h
      funext i j
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      match i, j with
      | 0, 0 => exact hP1
      | 0, 1 => exact h01
      | 0, 2 => exact h02
      | 0, 3 => exact h03
      | 1, 0 => exact h10
      | 1, 1 => exact h11.trans hP1
      | 1, 2 => exact h12
      | 1, 3 => exact h13
      | 2, 0 => exact h20
      | 2, 1 => exact h21
      | 2, 2 => exact h22.trans hP1
      | 2, 3 => exact h23
      | 3, 0 => exact h30
      | 3, 1 => exact h31'
      | 3, 2 => exact h32'
      | 3, 3 => exact h33.trans hP1

private lemma part3_conj (R : CommRingData) (n : Nat) (A1 B1 A2 B2 : Mat R n) :
    BlockConj R n (wildU R n A1) (wildV R n B1) (wildU R n A2) (wildV R n B2) ↔
    PairConj R n A1 B1 A2 B2 := by
  constructor
  · rintro ⟨Q, Qinv, hL, hR, hU, hV⟩
    rcases wild_intertwine R n A1 B1 A2 B2 Q hU hV with
      ⟨h01, h02, h03, h12, h13, h21, h23, h11, h22, h33, _, _, hA, hB⟩
    have hPR : matMul R n (Q 0 0) (Qinv 0 0) = matOne R n := by
      have h := congrFun (congrFun hR 0) 0
      simp [bmMul, bmOne, h01, h02, h03, matZero_mul, matAdd_zero] at h
      exact h
    have hPL : matMul R n (Qinv 3 3) (Q 0 0) = matOne R n := by
      have h := congrFun (congrFun hL 3) 3
      simp [bmMul, bmOne, h03, h13, h23, h33, matMul_zero, matZero_add] at h
      exact h
    have hinv_eq : Qinv 3 3 = Qinv 0 0 := by
      calc Qinv 3 3 = matMul R n (Qinv 3 3) (matOne R n) := (matMul_one R n _).symm
        _ = matMul R n (Qinv 3 3) (matMul R n (Q 0 0) (Qinv 0 0)) := by rw [hPR]
        _ = matMul R n (matMul R n (Qinv 3 3) (Q 0 0)) (Qinv 0 0) := (matMul_assoc R n _ _ _).symm
        _ = Qinv 0 0 := by rw [hPL, matOne_mul]
    rw [hinv_eq] at hPL
    exact ⟨Q 0 0, Qinv 0 0, hPL, hPR, hA, hB⟩
  · rintro ⟨P, Pinv, hL, hR, hA, hB⟩
    refine ⟨diagBlock R n P, diagBlock R n Pinv, ?_, ?_,
      diagBlock_intertwine_U R n P A1 A2 hA, diagBlock_intertwine_V R n P B1 B2 hB⟩
    · rw [bmMul_diagBlock_left]
      funext i j
      simp only [diagBlock, bmOne]
      split
      · exact hL
      · exact matMul_zero R n Pinv
    · rw [bmMul_diagBlock_left]
      funext i j
      simp only [diagBlock, bmOne]
      split
      · exact hR
      · exact matMul_zero R n P

private lemma part3 (R : CommRingData) (n : Nat) (A B : Mat R n) :
    bmMul R n (wildU R n A) (wildV R n B) = bmMul R n (wildV R n B) (wildU R n A) ∧
    (∀ m : Nat, 2 ≤ m →
      bmMul R n (bmPow R n (wildU R n A) m) (bmPow R n (wildV R n B) m) = bmZero R n) ∧
    (R.one ≠ R.zero → 0 < n → bmMul R n (wildU R n A) (wildV R n B) ≠ bmZero R n) ∧
    (BlockIndec R n (wildU R n A) (wildV R n B) ↔ PairIndec R n A B) := by
  refine ⟨by rw [wildU_mul_wildV, wildV_mul_wildU],
    wildU_pow_mul_wildV_pow R n A B, ?_, part3_indec R n A B⟩
  intro h10 hn hzero
  rw [wildU_mul_wildV] at hzero
  have h := congrFun (congrFun (congrFun (congrFun hzero 3) 0) ⟨0, hn⟩) ⟨0, hn⟩
  simp [bmZero, matOne, matZero] at h
  exact h10 h

private lemma matMul_1 (R : CommRingData) (A B : Mat R 1) :
    matMul R 1 A B 0 0 = R.mul (A 0 0) (B 0 0) := by
  simp [matMul, finSumR, finSumR.go, R.zero_add]

private lemma part4_conj (R : CommRingData) (lam1 mu1 lam2 mu2 : R.Carrier) :
    BlockConj R 1 (wildU R 1 (scalarMat R lam1)) (wildV R 1 (scalarMat R mu1))
                  (wildU R 1 (scalarMat R lam2)) (wildV R 1 (scalarMat R mu2)) ↔
    (lam1 = lam2 ∧ mu1 = mu2) := by
  rw [part3_conj]
  constructor
  · rintro ⟨P, Pinv, hL, _, hA, hB⟩
    have hinv : R.mul (Pinv 0 0) (P 0 0) = R.one := by
      have h := congrFun (congrFun hL 0) 0
      rw [matMul_1] at h
      exact h
    have hA' : R.mul (P 0 0) lam1 = R.mul lam2 (P 0 0) := by
      have h := congrFun (congrFun hA 0) 0
      rw [matMul_1, matMul_1] at h
      exact h
    have hB' : R.mul (P 0 0) mu1 = R.mul mu2 (P 0 0) := by
      have h := congrFun (congrFun hB 0) 0
      rw [matMul_1, matMul_1] at h
      exact h
    constructor
    · calc lam1 = R.mul R.one lam1 := (R.one_mul _).symm
        _ = R.mul (R.mul (Pinv 0 0) (P 0 0)) lam1 := by rw [hinv]
        _ = R.mul (Pinv 0 0) (R.mul (P 0 0) lam1) := R.mul_assoc _ _ _
        _ = R.mul (Pinv 0 0) (R.mul lam2 (P 0 0)) := by rw [hA']
        _ = R.mul lam2 (R.mul (Pinv 0 0) (P 0 0)) := by
            rw [← R.mul_assoc, R.mul_comm (Pinv 0 0) lam2, R.mul_assoc]
        _ = lam2 := by rw [hinv, R.mul_comm, R.one_mul]
    · calc mu1 = R.mul R.one mu1 := (R.one_mul _).symm
        _ = R.mul (R.mul (Pinv 0 0) (P 0 0)) mu1 := by rw [hinv]
        _ = R.mul (Pinv 0 0) (R.mul (P 0 0) mu1) := R.mul_assoc _ _ _
        _ = R.mul (Pinv 0 0) (R.mul mu2 (P 0 0)) := by rw [hB']
        _ = R.mul mu2 (R.mul (Pinv 0 0) (P 0 0)) := by
            rw [← R.mul_assoc, R.mul_comm (Pinv 0 0) mu2, R.mul_assoc]
        _ = mu2 := by rw [hinv, R.mul_comm, R.one_mul]
  · rintro ⟨rfl, rfl⟩
    exact ⟨matOne R 1, matOne R 1, matOne_mul R 1 _, matOne_mul R 1 _,
      by rw [matOne_mul, matMul_one], by rw [matOne_mul, matMul_one]⟩

private lemma part4_indec (R : CommRingData)
    (hconn : ∀ e : R.Carrier, R.mul e e = e → e = R.zero ∨ e = R.one)
    (lam mu : R.Carrier) :
    BlockIndec R 1 (wildU R 1 (scalarMat R lam)) (wildV R 1 (scalarMat R mu)) := by
  rw [part3_indec]
  intro P hPP _ _
  have he : R.mul (P 0 0) (P 0 0) = P 0 0 := by
    have h := congrFun (congrFun hPP 0) 0
    rw [matMul_1] at h
    exact h
  rcases hconn (P 0 0) he with h0 | h1
  · left
    funext i j
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi; subst hj; exact h0
  · right
    funext i j
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi; subst hj; exact h1

end OMA.S_mo_25407_Proof

theorem OMA.solution : type_of% @OMA.S_mo_25407.main :=
  ⟨OMA.S_mo_25407_Proof.part1,
   OMA.S_mo_25407_Proof.part2,
   OMA.S_mo_25407_Proof.part3,
   OMA.S_mo_25407_Proof.part3_conj,
   OMA.S_mo_25407_Proof.part4_conj,
   OMA.S_mo_25407_Proof.part4_indec⟩
