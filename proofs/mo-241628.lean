import OMAStatements.S_mo_241628
import Mathlib

-- Credit: @pankajarm

namespace X184W5

open OMA.S_mo_241628

variable (R : SuperCommRing)

instance instAdd0 : Add R.E0 := ⟨R.add0⟩
instance instZero0 : Zero R.E0 := ⟨R.zero0⟩
instance instNeg0 : Neg R.E0 := ⟨R.neg0⟩

instance instAG0 : AddCommGroup R.E0 where
  add_assoc := R.add0_assoc
  zero_add := R.zero0_add
  add_zero := fun a => by
    show R.add0 a R.zero0 = a
    rw [R.add0_comm]; exact R.zero0_add a
  add_comm := R.add0_comm
  neg_add_cancel := R.add0_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

instance instAdd1 : Add R.E1 := ⟨R.add1⟩
instance instZero1 : Zero R.E1 := ⟨R.zero1⟩
instance instNeg1 : Neg R.E1 := ⟨R.neg1⟩

instance instAG1 : AddCommGroup R.E1 where
  add_assoc := R.add1_assoc
  zero_add := R.zero1_add
  add_zero := fun a => by
    show R.add1 a R.zero1 = a
    rw [R.add1_comm]; exact R.zero1_add a
  add_comm := R.add1_comm
  neg_add_cancel := R.add1_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

variable {R}

@[simp] lemma add0_eq (a b : R.E0) : R.add0 a b = a + b := rfl
@[simp] lemma add1_eq (a b : R.E1) : R.add1 a b = a + b := rfl
@[simp] lemma zero0_eq : R.zero0 = (0 : R.E0) := rfl
@[simp] lemma zero1_eq : R.zero1 = (0 : R.E1) := rfl
@[simp] lemma neg0_eq (a : R.E0) : R.neg0 a = -a := rfl
@[simp] lemma neg1_eq (a : R.E1) : R.neg1 a = -a := rfl

def h00 (a : R.E0) : R.E0 →+ R.E0 := AddMonoidHom.mk' (R.mul00 a) (R.mul00_add a)
def h01 (a : R.E0) : R.E1 →+ R.E1 := AddMonoidHom.mk' (R.mul01 a) (R.mul01_add1 a)
def h01' (x : R.E1) : R.E0 →+ R.E1 := AddMonoidHom.mk' (fun a => R.mul01 a x) (fun a b => R.mul01_add0 a b x)
def h11 (x : R.E1) : R.E1 →+ R.E0 := AddMonoidHom.mk' (R.mul11 x) (R.mul11_add_right x)
def h11' (y : R.E1) : R.E1 →+ R.E0 := AddMonoidHom.mk' (fun x => R.mul11 x y) (fun a b => R.mul11_add_left a b y)

@[simp] lemma mul00_add' (a b c : R.E0) : R.mul00 a (b + c) = R.mul00 a b + R.mul00 a c := R.mul00_add a b c
@[simp] lemma add_mul00' (a b c : R.E0) : R.mul00 (a + b) c = R.mul00 a c + R.mul00 b c := by
  rw [R.mul00_comm, mul00_add', R.mul00_comm c, R.mul00_comm c]
@[simp] lemma mul00_zero' (a : R.E0) : R.mul00 a 0 = 0 := (h00 a).map_zero
@[simp] lemma zero_mul00' (a : R.E0) : R.mul00 0 a = 0 := by rw [R.mul00_comm]; exact (h00 a).map_zero
@[simp] lemma mul00_neg' (a b : R.E0) : R.mul00 a (-b) = - R.mul00 a b := (h00 a).map_neg b
@[simp] lemma neg_mul00' (a b : R.E0) : R.mul00 (-a) b = - R.mul00 a b := by
  rw [R.mul00_comm, mul00_neg', R.mul00_comm]
@[simp] lemma mul01_add' (a : R.E0) (x y : R.E1) : R.mul01 a (x + y) = R.mul01 a x + R.mul01 a y := R.mul01_add1 a x y
@[simp] lemma add_mul01' (a b : R.E0) (x : R.E1) : R.mul01 (a + b) x = R.mul01 a x + R.mul01 b x := R.mul01_add0 a b x
@[simp] lemma mul01_zero' (a : R.E0) : R.mul01 a 0 = 0 := (h01 a).map_zero
@[simp] lemma zero_mul01' (x : R.E1) : R.mul01 0 x = 0 := (h01' x).map_zero
@[simp] lemma mul01_neg' (a : R.E0) (x : R.E1) : R.mul01 a (-x) = - R.mul01 a x := (h01 a).map_neg x
@[simp] lemma neg_mul01' (a : R.E0) (x : R.E1) : R.mul01 (-a) x = - R.mul01 a x := (h01' x).map_neg a
@[simp] lemma mul11_add' (x y z : R.E1) : R.mul11 x (y + z) = R.mul11 x y + R.mul11 x z := R.mul11_add_right x y z
@[simp] lemma add_mul11' (x y z : R.E1) : R.mul11 (x + y) z = R.mul11 x z + R.mul11 y z := R.mul11_add_left x y z
@[simp] lemma mul11_zero' (x : R.E1) : R.mul11 x 0 = 0 := (h11 x).map_zero
@[simp] lemma zero_mul11' (x : R.E1) : R.mul11 0 x = 0 := (h11' x).map_zero
@[simp] lemma mul11_neg' (x y : R.E1) : R.mul11 x (-y) = - R.mul11 x y := (h11 x).map_neg y
@[simp] lemma neg_mul11' (x y : R.E1) : R.mul11 (-x) y = - R.mul11 x y := (h11' y).map_neg x

lemma mul11_mul01_left (a : R.E0) (x y : R.E1) : R.mul11 (R.mul01 a x) y = R.mul00 a (R.mul11 x y) :=
  (R.mul00_mul11 a x y).symm
lemma mul11_mul01_right (a : R.E0) (x y : R.E1) : R.mul11 x (R.mul01 a y) = R.mul00 a (R.mul11 x y) := by
  rw [R.mul11_anticomm, mul11_mul01_left, R.mul11_anticomm y x, neg0_eq, neg0_eq, mul00_neg', neg_neg]
lemma mul01_comm' (a b : R.E0) (x : R.E1) : R.mul01 a (R.mul01 b x) = R.mul01 b (R.mul01 a x) := by
  rw [← R.mul01_assoc, ← R.mul01_assoc, R.mul00_comm]

/-- the total superalgebra -/
structure SA (R : SuperCommRing) where
  e : R.E0
  o : R.E1

lemma SA_ext {u v : SA R} (h1 : u.e = v.e) (h2 : u.o = v.o) : u = v := by
  cases u; cases v; cases h1; cases h2; rfl

instance : Add (SA R) := ⟨fun u v => ⟨u.e + v.e, u.o + v.o⟩⟩
instance : Zero (SA R) := ⟨⟨0, 0⟩⟩
instance : Neg (SA R) := ⟨fun u => ⟨-u.e, -u.o⟩⟩
instance : Mul (SA R) := ⟨fun u v => ⟨R.mul00 u.e v.e + R.mul11 u.o v.o, R.mul01 u.e v.o + R.mul01 v.e u.o⟩⟩
instance : One (SA R) := ⟨⟨R.one0, 0⟩⟩

@[simp] lemma SA_add_e (u v : SA R) : (u + v).e = u.e + v.e := rfl
@[simp] lemma SA_add_o (u v : SA R) : (u + v).o = u.o + v.o := rfl
@[simp] lemma SA_zero_e : (0 : SA R).e = 0 := rfl
@[simp] lemma SA_zero_o : (0 : SA R).o = 0 := rfl
@[simp] lemma SA_neg_e (u : SA R) : (-u).e = -u.e := rfl
@[simp] lemma SA_neg_o (u : SA R) : (-u).o = -u.o := rfl
@[simp] lemma SA_mul_e (u v : SA R) : (u * v).e = R.mul00 u.e v.e + R.mul11 u.o v.o := rfl
@[simp] lemma SA_mul_o (u v : SA R) : (u * v).o = R.mul01 u.e v.o + R.mul01 v.e u.o := rfl
@[simp] lemma SA_one_e : (1 : SA R).e = R.one0 := rfl
@[simp] lemma SA_one_o : (1 : SA R).o = 0 := rfl

lemma mul00_one' (a : R.E0) : R.mul00 a R.one0 = a := by rw [R.mul00_comm]; exact R.one0_mul00 a

instance instRingSA : Ring (SA R) where
  add_assoc := by intros; apply SA_ext <;> simp [add_assoc]
  zero_add := by intros; apply SA_ext <;> simp
  add_zero := by intros; apply SA_ext <;> simp
  add_comm := by intros; apply SA_ext <;> simp [add_comm]
  neg_add_cancel := by intros; apply SA_ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  left_distrib := by intros; apply SA_ext <;> simp <;> abel
  right_distrib := by intros; apply SA_ext <;> simp <;> abel
  zero_mul := by intros; apply SA_ext <;> simp
  mul_zero := by intros; apply SA_ext <;> simp
  one_mul := by intros; apply SA_ext <;> simp [R.one0_mul00, R.one0_mul01]
  mul_one := by intros; apply SA_ext <;> simp [mul00_one', R.one0_mul01]
  mul_assoc := by
    intro u v w
    apply SA_ext
    · simp only [SA_mul_e, SA_mul_o, add_mul00', mul00_add', add_mul11', mul11_add', R.mul00_assoc,
        mul11_mul01_left, mul11_mul01_right]
      rw [R.mul00_comm (R.mul11 u.o v.o) w.e]
      abel
    · simp only [SA_mul_e, SA_mul_o, add_mul01', mul01_add', R.mul01_assoc]
      rw [R.mul10_mul11, R.mul10_eq, mul01_comm' w.e u.e, mul01_comm' w.e v.e]
      abel

def i0 (a : R.E0) : SA R := ⟨a, 0⟩
def i1 (x : R.E1) : SA R := ⟨0, x⟩

lemma i0_inj {a b : R.E0} (h : i0 a = i0 b) : a = b := congrArg SA.e h
lemma i1_inj {a b : R.E1} (h : i1 a = i1 b) : a = b := congrArg SA.o h

@[simp] lemma i0_add (a b : R.E0) : i0 (a + b) = i0 a + i0 b := by apply SA_ext <;> simp [i0]
@[simp] lemma i1_add (a b : R.E1) : i1 (a + b) = i1 a + i1 b := by apply SA_ext <;> simp [i1]
@[simp] lemma i0_neg (a : R.E0) : i0 (-a) = - i0 a := by apply SA_ext <;> simp [i0]
@[simp] lemma i1_neg (a : R.E1) : i1 (-a) = - i1 a := by apply SA_ext <;> simp [i1]
@[simp] lemma i0_zero : i0 (0 : R.E0) = 0 := by apply SA_ext <;> simp [i0]
@[simp] lemma i1_zero : i1 (0 : R.E1) = 0 := by apply SA_ext <;> simp [i1]
@[simp] lemma i0_one : i0 R.one0 = 1 := by apply SA_ext <;> simp [i0]
lemma i0_mul00 (a b : R.E0) : i0 (R.mul00 a b) = i0 a * i0 b := by apply SA_ext <;> simp [i0]
lemma i0_mul11 (x y : R.E1) : i0 (R.mul11 x y) = i1 x * i1 y := by apply SA_ext <;> simp [i0, i1]
lemma i1_mul01 (a : R.E0) (x : R.E1) : i1 (R.mul01 a x) = i0 a * i1 x := by apply SA_ext <;> simp [i0, i1]
lemma i1_mul10 (x : R.E1) (a : R.E0) : i1 (R.mul10 x a) = i1 x * i0 a := by
  apply SA_ext <;> simp [i0, i1, R.mul10_eq]

lemma i0_sumFin (n : Nat) (f : Fin n → R.E0) : i0 (sumFin R.zero0 R.add0 n f) = ∑ t, i0 (f t) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [Fin.sum_univ_castSucc, ← ih]; simp [sumFin]
lemma i1_sumFin (n : Nat) (f : Fin n → R.E1) : i1 (sumFin R.zero1 R.add1 n f) = ∑ t, i1 (f t) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [Fin.sum_univ_castSucc, ← ih]; simp [sumFin]

def M0 {m n : Nat} (A : Mat0 R m n) : Matrix (Fin m) (Fin n) (SA R) := fun i j => i0 (A i j)
def M1 {m n : Nat} (A : Mat1 R m n) : Matrix (Fin m) (Fin n) (SA R) := fun i j => i1 (A i j)

lemma M0_inj {m n : Nat} {A B : Mat0 R m n} (h : M0 A = M0 B) : A = B := by
  funext i j; exact i0_inj (congrFun (congrFun h i) j)
lemma M1_inj {m n : Nat} {A B : Mat1 R m n} (h : M1 A = M1 B) : A = B := by
  funext i j; exact i1_inj (congrFun (congrFun h i) j)

@[simp] lemma M0_00 {m k n : Nat} (A : Mat0 R m k) (B : Mat0 R k n) :
    M0 (mat00Mul R A B) = M0 A * M0 B := by
  funext i j; simp only [M0, mat00Mul, Matrix.mul_apply]; rw [i0_sumFin]; simp only [i0_mul00]
@[simp] lemma M0_11 {m k n : Nat} (A : Mat1 R m k) (B : Mat1 R k n) :
    M0 (mat11Mul R A B) = M1 A * M1 B := by
  funext i j; simp only [M0, M1, mat11Mul, Matrix.mul_apply]; rw [i0_sumFin]; simp only [i0_mul11]
@[simp] lemma M1_01 {m k n : Nat} (A : Mat0 R m k) (B : Mat1 R k n) :
    M1 (mat01Mul R A B) = M0 A * M1 B := by
  funext i j; simp only [M0, M1, mat01Mul, Matrix.mul_apply]; rw [i1_sumFin]; simp only [i1_mul01]
@[simp] lemma M1_10 {m k n : Nat} (A : Mat1 R m k) (B : Mat0 R k n) :
    M1 (mat10Mul R A B) = M1 A * M0 B := by
  funext i j; simp only [M0, M1, mat10Mul, Matrix.mul_apply]; rw [i1_sumFin]; simp only [i1_mul10]
@[simp] lemma M0_add {m n : Nat} (A B : Mat0 R m n) : M0 (mat0Add R A B) = M0 A + M0 B := by
  funext i j; simp [M0, mat0Add]
@[simp] lemma M1_add {m n : Nat} (A B : Mat1 R m n) : M1 (mat1Add R A B) = M1 A + M1 B := by
  funext i j; simp [M1, mat1Add]
@[simp] lemma M0_neg {m n : Nat} (A : Mat0 R m n) : M0 (mat0Neg R A) = - M0 A := by
  funext i j; simp [M0, mat0Neg]
@[simp] lemma M0_id (n : Nat) : M0 (mat0Id R n) = 1 := by
  funext i j; simp only [M0, mat0Id, Matrix.one_apply]; split_ifs <;> simp
@[simp] lemma M1_zero (m n : Nat) : M1 (mat1Zero R m n) = 0 := by
  funext i j; simp [M1, mat1Zero]

def negM1 {m n : Nat} (A : Mat1 R m n) : Mat1 R m n := fun i j => - A i j
@[simp] lemma M1_neg {m n : Nat} (A : Mat1 R m n) : M1 (negM1 A) = - M1 A := by
  funext i j; simp [M1, negM1]

lemma esm_ext {m n k l : Nat} {M N : EvenSuperMat R m n k l} (h1 : M.P = N.P) (h2 : M.Xi = N.Xi)
    (h3 : M.Theta = N.Theta) (h4 : M.Q = N.Q) : M = N := by
  cases M; cases N; cases h1; cases h2; cases h3; cases h4; rfl

lemma esm_ext' {m n k l : Nat} {M N : EvenSuperMat R m n k l} (h1 : M0 M.P = M0 N.P) (h2 : M1 M.Xi = M1 N.Xi)
    (h3 : M1 M.Theta = M1 N.Theta) (h4 : M0 M.Q = M0 N.Q) : M = N :=
  esm_ext (M0_inj h1) (M1_inj h2) (M1_inj h3) (M0_inj h4)

section
variable {m n k l r s : Nat} (M : EvenSuperMat R m n k l) (N : EvenSuperMat R k l r s)
@[simp] lemma mul_P : M0 (smatMul M N).P = M0 M.P * M0 N.P + M1 M.Xi * M1 N.Theta := by simp [smatMul]
@[simp] lemma mul_Xi : M1 (smatMul M N).Xi = M0 M.P * M1 N.Xi + M1 M.Xi * M0 N.Q := by simp [smatMul]
@[simp] lemma mul_Theta : M1 (smatMul M N).Theta = M1 M.Theta * M0 N.P + M0 M.Q * M1 N.Theta := by simp [smatMul]
@[simp] lemma mul_Q : M0 (smatMul M N).Q = M1 M.Theta * M1 N.Xi + M0 M.Q * M0 N.Q := by simp [smatMul]
end

@[simp] lemma id_P (k l : Nat) : M0 (smatId R k l).P = 1 := by simp [smatId]
@[simp] lemma id_Q (k l : Nat) : M0 (smatId R k l).Q = 1 := by simp [smatId]
@[simp] lemma id_Xi (k l : Nat) : M1 (smatId R k l).Xi = 0 := by simp [smatId]
@[simp] lemma id_Theta (k l : Nat) : M1 (smatId R k l).Theta = 0 := by simp [smatId]

lemma smat_assoc {m n k l r s u v : Nat} (A : EvenSuperMat R m n k l) (B : EvenSuperMat R k l r s)
    (C : EvenSuperMat R r s u v) : smatMul (smatMul A B) C = smatMul A (smatMul B C) := by
  apply esm_ext' <;> simp only [mul_P, mul_Xi, mul_Theta, mul_Q, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc] <;> abel

lemma smat_id_mul {m n k l : Nat} (A : EvenSuperMat R m n k l) : smatMul (smatId R m n) A = A := by
  apply esm_ext' <;> simp
lemma smat_mul_id {m n k l : Nat} (A : EvenSuperMat R m n k l) : smatMul A (smatId R k l) = A := by
  apply esm_ext' <;> simp

def gid (k l : Nat) : GLSuper R k l := ⟨smatId R k l, smatId R k l, smat_id_mul _, smat_id_mul _⟩

lemma block_inv {α : Type} [Ring α] {k l : Nat} (P U : Matrix (Fin k) (Fin k) α)
    (X : Matrix (Fin k) (Fin l) α) (Θ : Matrix (Fin l) (Fin k) α) (D E : Matrix (Fin l) (Fin l) α)
    (hDE : D * E = 1) (hED : E * D = 1) (hSU : (P - X * (E * Θ)) * U = 1)
    (hUS : U * (P - X * (E * Θ)) = 1) :
    P * U + X * -(E * (Θ * U)) = 1 ∧
    P * -(U * (X * E)) + X * (E + E * (Θ * (U * (X * E)))) = 0 ∧
    Θ * U + D * -(E * (Θ * U)) = 0 ∧
    Θ * -(U * (X * E)) + D * (E + E * (Θ * (U * (X * E)))) = 1 ∧
    U * P + -(U * (X * E)) * Θ = 1 ∧
    U * X + -(U * (X * E)) * D = 0 ∧
    -(E * (Θ * U)) * P + (E + E * (Θ * (U * (X * E)))) * Θ = 0 ∧
    -(E * (Θ * U)) * X + (E + E * (Θ * (U * (X * E)))) * D = 1 := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc] at hSU hUS
  have hPU : P * U = 1 + X * (E * (Θ * U)) := by rw [← hSU]; abel
  have hUP : U * P = 1 + U * (X * (E * Θ)) := by rw [← hUS]; abel
  have hPUY : ∀ {r : Nat} (Y : Matrix (Fin k) (Fin r) α), P * (U * Y) = Y + X * (E * (Θ * (U * Y))) := by
    intro r Y
    rw [← Matrix.mul_assoc, hPU, Matrix.add_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have hDEY : ∀ {r : Nat} (Y : Matrix (Fin l) (Fin r) α), D * (E * Y) = Y := by
    intro r Y; rw [← Matrix.mul_assoc, hDE, Matrix.one_mul]
  have hYED : ∀ {r : Nat} (Y : Matrix (Fin r) (Fin l) α), Y * E * D = Y := by
    intro r Y; rw [Matrix.mul_assoc, hED, Matrix.mul_one]
  have hYUP : ∀ {r : Nat} (Y : Matrix (Fin r) (Fin k) α), Y * U * P = Y + Y * U * (X * (E * Θ)) := by
    intro r Y; rw [Matrix.mul_assoc, hUP, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPU]; simp only [Matrix.mul_neg]; abel
  · simp only [Matrix.mul_neg, Matrix.mul_add, hPUY]; abel
  · simp only [Matrix.mul_neg, hDEY]; abel
  · simp only [Matrix.mul_neg, Matrix.mul_add, hDEY, hDE]; abel
  · rw [hUP]; simp only [Matrix.neg_mul, Matrix.mul_assoc]; abel
  · have := hYED (U * X); simp only [Matrix.mul_assoc] at this
    simp only [Matrix.neg_mul, Matrix.mul_assoc, this]; abel
  · have h1 := hYUP (E * Θ)
    simp only [Matrix.mul_assoc] at h1
    simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc, h1]; abel
  · have h1 := hYED (E * (Θ * (U * X)))
    simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc, hED, Matrix.mul_one]; abel

lemma part1 : ∀ (R : SuperCommRing) (k l : Nat) (M : EvenSuperMat R k l k l) (Dinv : GL0 R l),
      Dinv.mat = M.Q →
      (∃ Sinv : GL0 R k, Sinv.mat = mat0Add R M.P (mat0Neg R (mat11Mul R M.Xi (mat01Mul R Dinv.inv M.Theta)))) →
      ∃ g : GLSuper R k l, g.mat = M := by
  rintro R k l M Dinv hD ⟨Sinv, hS⟩
  have hDE := congrArg M0 Dinv.mul_inv
  have hED := congrArg M0 Dinv.inv_mul
  have hSU := congrArg M0 Sinv.mul_inv
  have hUS := congrArg M0 Sinv.inv_mul
  rw [hD] at hDE hED
  simp only [M0_00, M0_id] at hDE hED hSU hUS
  rw [hS] at hSU hUS
  simp only [M0_add, M0_neg, M0_11, M1_01, ← sub_eq_add_neg] at hSU hUS
  let N : EvenSuperMat R k l k l :=
    { P := Sinv.inv
      Xi := negM1 (mat01Mul R Sinv.inv (mat10Mul R M.Xi Dinv.inv))
      Theta := negM1 (mat01Mul R Dinv.inv (mat10Mul R M.Theta Sinv.inv))
      Q := mat0Add R Dinv.inv (mat11Mul R (mat01Mul R Dinv.inv M.Theta)
              (mat01Mul R Sinv.inv (mat10Mul R M.Xi Dinv.inv))) }
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ :=
    block_inv (M0 M.P) (M0 Sinv.inv) (M1 M.Xi) (M1 M.Theta) (M0 M.Q) (M0 Dinv.inv) hDE hED hSU hUS
  refine ⟨⟨M, N, ?_, ?_⟩, rfl⟩
  · apply esm_ext' <;> simp only [mul_P, mul_Xi, mul_Theta, mul_Q, id_P, id_Q, id_Xi, id_Theta, N,
      M1_neg, M1_01, M1_10, M0_add, M0_11, Matrix.mul_assoc] <;> assumption
  · apply esm_ext' <;> simp only [mul_P, mul_Xi, mul_Theta, mul_Q, id_P, id_Q, id_Xi, id_Theta, N,
      M1_neg, M1_01, M1_10, M0_add, M0_11, Matrix.mul_assoc] <;> assumption

def botBlock {k l p q : Nat} (M : EvenSuperMat R (k + p) (l + q) k l) : EvenSuperMat R p q k l where
  P := fun i j => M.P ⟨k + i.val, by omega⟩ j
  Xi := fun i j => M.Xi ⟨k + i.val, by omega⟩ j
  Theta := fun i j => M.Theta ⟨l + i.val, by omega⟩ j
  Q := fun i j => M.Q ⟨l + i.val, by omega⟩ j

lemma top_mul {k l p q : Nat} (M : EvenSuperMat R (k + p) (l + q) k l) (N : EvenSuperMat R k l k l) :
    topBlock (smatMul M N) = smatMul (topBlock M) N := rfl
lemma bot_mul {k l p q : Nat} (M : EvenSuperMat R (k + p) (l + q) k l) (N : EvenSuperMat R k l k l) :
    botBlock (smatMul M N) = smatMul (botBlock M) N := rfl

lemma top_canon {k l p q : Nat} (X : Mat0 R p k) (Y : Mat0 R q l) (Xi : Mat1 R p l) (Θ : Mat1 R q k) :
    topBlock (canonicalBigCell X Y Xi Θ) = smatId R k l := by
  apply esm_ext <;> funext i j <;> simp [topBlock, canonicalBigCell, smatId, mat1Zero]

lemma bot_canon {k l p q : Nat} (X : Mat0 R p k) (Y : Mat0 R q l) (Xi : Mat1 R p l) (Θ : Mat1 R q k) :
    botBlock (canonicalBigCell X Y Xi Θ) = ⟨X, Xi, Θ, Y⟩ := by
  apply esm_ext <;> funext i j <;> simp [botBlock, canonicalBigCell]

lemma canon_inj {k l p q : Nat} {X X' : Mat0 R p k} {Y Y' : Mat0 R q l} {Xi Xi' : Mat1 R p l}
    {Θ Θ' : Mat1 R q k} (h : canonicalBigCell X Y Xi Θ = canonicalBigCell X' Y' Xi' Θ') :
    X = X' ∧ Y = Y' ∧ Xi = Xi' ∧ Θ = Θ' := by
  have := congrArg botBlock h
  rw [bot_canon, bot_canon] at this
  cases this
  exact ⟨rfl, rfl, rfl, rfl⟩

lemma canon_eq {k l p q : Nat} (M : EvenSuperMat R (k + p) (l + q) k l) (h : topBlock M = smatId R k l) :
    M = canonicalBigCell (botBlock M).P (botBlock M).Q (botBlock M).Xi (botBlock M).Theta := by
  apply esm_ext <;> funext i j <;> simp only [canonicalBigCell, botBlock] <;> split_ifs with hi
  · have := congrFun (congrFun (congrArg EvenSuperMat.P h) ⟨i.val, hi⟩) j
    exact this
  · congr 1; ext; simp; omega
  · have := congrFun (congrFun (congrArg EvenSuperMat.Xi h) ⟨i.val, hi⟩) j
    exact this
  · congr 1; ext; simp; omega
  · have := congrFun (congrFun (congrArg EvenSuperMat.Theta h) ⟨i.val, hi⟩) j
    exact this
  · congr 1; ext; simp; omega
  · have := congrFun (congrFun (congrArg EvenSuperMat.Q h) ⟨i.val, hi⟩) j
    exact this
  · congr 1; ext; simp; omega

lemma part2 : ∀ (R : SuperCommRing) (k l p q : Nat) (M : EvenSuperMat R (k + p) (l + q) k l),
      InBigCell M →
      ∃ X Y Xi Theta,
        SuperFrameEquiv M (canonicalBigCell X Y Xi Theta) ∧
        ∀ X' Y' Xi' Theta',
          SuperFrameEquiv M (canonicalBigCell X' Y' Xi' Theta') →
          X' = X ∧ Y' = Y ∧ Xi' = Xi ∧ Theta' = Theta := by
  rintro R k l p q M ⟨g, hg⟩
  have htopC : topBlock (smatMul M g.inv) = smatId R k l := by
    rw [top_mul, ← hg]; exact g.mul_inv
  refine ⟨_, _, _, _, ⟨⟨g.inv, g.mat, g.inv_mul, g.mul_inv⟩, canon_eq _ htopC⟩, ?_⟩
  rintro X' Y' Xi' Θ' ⟨h, hh⟩
  have h1 : topBlock (smatMul M h.mat) = smatId R k l := by rw [hh, top_canon]
  rw [top_mul, ← hg] at h1
  have h3 : h.mat = g.inv := by
    calc h.mat = smatMul (smatMul g.inv g.mat) h.mat := by rw [g.inv_mul, smat_id_mul]
      _ = smatMul g.inv (smatMul g.mat h.mat) := smat_assoc _ _ _
      _ = g.inv := by rw [h1, smat_mul_id]
  rw [h3] at hh
  exact canon_inj (hh.symm.trans (canon_eq _ htopC))

lemma odd_zero_mat (R : SuperCommRing) (h0 : ∀ x : R.E1, x = R.zero1) {m n : Nat} (A : Mat1 R m n) :
    M1 A = 0 := by
  funext i j; simp only [M1]; rw [h0 (A i j)]; simp

lemma part3a : ∀ (R : SuperCommRing) (m n k l : Nat),
      (∀ x : R.E1, x = R.zero1) →
      (∀ M : EvenSuperMat R m n k l, M = embedPair M.P M.Q) ∧
      (∀ M₁ M₂ : EvenSuperMat R m n k l,
        SuperFrameEquiv M₁ M₂ ↔ PairFrameEquiv M₁.P M₁.Q M₂.P M₂.Q) := by
  intro R m n k l h0
  have hz := fun {a b : Nat} (A : Mat1 R a b) => odd_zero_mat R h0 A
  refine ⟨fun M => esm_ext rfl (funext fun i => funext fun j => h0 _)
    (funext fun i => funext fun j => h0 _) rfl, fun M₁ M₂ => ⟨?_, ?_⟩⟩
  · rintro ⟨g, hg⟩
    have a1 := congrArg M0 (congrArg EvenSuperMat.P g.mul_inv)
    have a2 := congrArg M0 (congrArg EvenSuperMat.P g.inv_mul)
    have a3 := congrArg M0 (congrArg EvenSuperMat.Q g.mul_inv)
    have a4 := congrArg M0 (congrArg EvenSuperMat.Q g.inv_mul)
    have a5 := congrArg M0 (congrArg EvenSuperMat.P hg)
    have a6 := congrArg M0 (congrArg EvenSuperMat.Q hg)
    simp only [mul_P, mul_Q, id_P, id_Q, hz, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at a1 a2 a3 a4 a5 a6
    refine ⟨⟨g.mat.P, g.inv.P, M0_inj (by simpa using a1), M0_inj (by simpa using a2)⟩,
      ⟨g.mat.Q, g.inv.Q, M0_inj (by simpa using a3), M0_inj (by simpa using a4)⟩,
      M0_inj (by simpa using a5), M0_inj (by simpa using a6)⟩
  · rintro ⟨g0, g1, h1, h2⟩
    have b1 := congrArg M0 g0.mul_inv
    have b2 := congrArg M0 g0.inv_mul
    have b3 := congrArg M0 g1.mul_inv
    have b4 := congrArg M0 g1.inv_mul
    have b5 := congrArg M0 h1
    have b6 := congrArg M0 h2
    simp only [M0_00, M0_id] at b1 b2 b3 b4 b5 b6
    refine ⟨⟨embedPair g0.mat g1.mat, embedPair g0.inv g1.inv, ?_, ?_⟩, ?_⟩ <;>
      apply esm_ext' <;> simp [embedPair, hz, b1, b2, b3, b4, b5, b6]

lemma part3b : ∀ (R : SuperCommRing) (k l p q : Nat) (X₁ X₂ : Mat0 R p k) (Y₁ Y₂ : Mat0 R q l),
      SuperFrameEquiv
        (canonicalBigCell X₁ Y₁ (mat1Zero R p l) (mat1Zero R q k))
        (canonicalBigCell X₂ Y₂ (mat1Zero R p l) (mat1Zero R q k)) ↔
      X₁ = X₂ ∧ Y₁ = Y₂ := by
  intro R k l p q X₁ X₂ Y₁ Y₂
  constructor
  · rintro ⟨h, hh⟩
    have h1 := congrArg topBlock hh
    rw [top_mul, top_canon, top_canon, smat_id_mul] at h1
    rw [h1, smat_mul_id] at hh
    obtain ⟨a, b, -, -⟩ := canon_inj hh
    exact ⟨a, b⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨gid k l, smat_mul_id _⟩

lemma part4 : ∀ (R : SuperCommRing) (k l p q : Nat),
      (∃ θ : R.E1, θ ≠ R.zero1) →
      (0 < p * l + q * k) →
      ∃ M : EvenSuperMat R (k + p) (l + q) k l,
        InBigCell M ∧
        ∀ (P : Mat0 R (k + p) k) (Q : Mat0 R (l + q) l),
          ¬ SuperFrameEquiv M (embedPair P Q) := by
  rintro R k l p q ⟨θ, hθ⟩ hpos
  have hcase : (0 < p ∧ 0 < l) ∨ (0 < q ∧ 0 < k) := by
    rcases Nat.eq_zero_or_pos (p * l) with h | h
    · right
      have h' : 0 < q * k := by omega
      exact ⟨Nat.pos_of_ne_zero (fun e => by simp [e] at h'),
        Nat.pos_of_ne_zero (fun e => by simp [e] at h')⟩
    · left
      exact ⟨Nat.pos_of_ne_zero (fun e => by simp [e] at h),
        Nat.pos_of_ne_zero (fun e => by simp [e] at h)⟩
  rcases hcase with ⟨hp, hl⟩ | ⟨hq, hk⟩
  · refine ⟨canonicalBigCell (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => θ) (fun _ _ => 0),
      ⟨gid k l, (top_canon _ _ _ _).symm⟩, ?_⟩
    rintro P Q ⟨g, hg⟩
    have ht := congrArg topBlock hg
    rw [top_mul, top_canon, smat_id_mul] at ht
    have hb := congrArg botBlock hg
    rw [bot_mul, bot_canon] at hb
    have gX : M1 g.mat.Theta = 0 := by rw [ht]; exact M1_zero _ _
    have e1 := congrArg M0 (congrArg EvenSuperMat.Q g.mul_inv)
    simp only [mul_Q, id_Q, gX, Matrix.zero_mul, zero_add] at e1
    have e2 := congrArg M1 (congrArg EvenSuperMat.Xi hb)
    simp only [mul_Xi] at e2
    have e3 : M1 (fun (_ : Fin p) (_ : Fin l) => θ) * M0 g.mat.Q = 0 := by
      have z1 : M0 (fun (_ : Fin p) (_ : Fin k) => (0 : R.E0)) = 0 := by funext i j; simp [M0]
      have z2 : M1 (botBlock (embedPair P Q)).Xi = 0 := by funext i j; simp [M1, botBlock, embedPair, mat1Zero]
      rw [z1, z2, Matrix.zero_mul, zero_add] at e2; exact e2
    have e4 : M1 (fun (_ : Fin p) (_ : Fin l) => θ) = 0 := by
      rw [← Matrix.mul_one (M1 _), ← e1, ← Matrix.mul_assoc, e3, Matrix.zero_mul]
    exact hθ (i1_inj (congrFun (congrFun e4 ⟨0, hp⟩) ⟨0, hl⟩))
  · refine ⟨canonicalBigCell (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => θ),
      ⟨gid k l, (top_canon _ _ _ _).symm⟩, ?_⟩
    rintro P Q ⟨g, hg⟩
    have ht := congrArg topBlock hg
    rw [top_mul, top_canon, smat_id_mul] at ht
    have hb := congrArg botBlock hg
    rw [bot_mul, bot_canon] at hb
    have gX : M1 g.mat.Xi = 0 := by rw [ht]; exact M1_zero _ _
    have e1 := congrArg M0 (congrArg EvenSuperMat.P g.mul_inv)
    simp only [mul_P, id_P, gX, Matrix.zero_mul, add_zero] at e1
    have e2 := congrArg M1 (congrArg EvenSuperMat.Theta hb)
    simp only [mul_Theta] at e2
    have e3 : M1 (fun (_ : Fin q) (_ : Fin k) => θ) * M0 g.mat.P = 0 := by
      have z1 : M0 (fun (_ : Fin q) (_ : Fin l) => (0 : R.E0)) = 0 := by funext i j; simp [M0]
      have z2 : M1 (botBlock (embedPair P Q)).Theta = 0 := by funext i j; simp [M1, botBlock, embedPair, mat1Zero]
      rw [z1, z2, Matrix.zero_mul, add_zero] at e2; exact e2
    have e4 : M1 (fun (_ : Fin q) (_ : Fin k) => θ) = 0 := by
      rw [← Matrix.mul_one (M1 _), ← e1, ← Matrix.mul_assoc, e3, Matrix.zero_mul]
    exact hθ (i1_inj (congrFun (congrFun e4 ⟨0, hq⟩) ⟨0, hk⟩))

def RZ : SuperCommRing where
  E0 := Int
  E1 := Int
  zero0 := 0
  one0 := 1
  add0 := fun a b => a + b
  neg0 := fun a => -a
  zero1 := 0
  add1 := fun a b => a + b
  neg1 := fun a => -a
  mul00 := fun a b => a * b
  mul01 := fun a b => a * b
  mul10 := fun x a => a * x
  mul11 := fun _ _ => 0
  add0_assoc := fun a b c => Int.add_assoc a b c
  add0_comm := fun a b => Int.add_comm a b
  zero0_add := fun a => Int.zero_add a
  add0_left_neg := fun a => Int.add_left_neg a
  add1_assoc := fun a b c => Int.add_assoc a b c
  add1_comm := fun a b => Int.add_comm a b
  zero1_add := fun a => Int.zero_add a
  add1_left_neg := fun a => Int.add_left_neg a
  mul00_assoc := fun a b c => Int.mul_assoc a b c
  mul00_comm := fun a b => Int.mul_comm a b
  one0_mul00 := fun a => Int.one_mul a
  mul00_add := fun a b c => Int.mul_add a b c
  mul01_assoc := fun a b c => Int.mul_assoc a b c
  one0_mul01 := fun a => Int.one_mul a
  mul01_add0 := fun a b c => Int.add_mul a b c
  mul01_add1 := fun a b c => Int.mul_add a b c
  mul10_eq := fun _ _ => rfl
  mul11_anticomm := fun _ _ => by simp
  mul11_add_left := fun _ _ _ => by simp
  mul11_add_right := fun _ _ _ => by simp
  mul00_mul11 := fun _ _ _ => by simp
  mul10_mul11 := fun _ _ _ => by simp

lemma part5 : ∃ (R : SuperCommRing) (M : EvenSuperMat R (1 + 1) (1 + 1) 1 1),
      InBigCell M ∧
      ∀ (P : Mat0 R (1 + 1) 1) (Q : Mat0 R (1 + 1) 1),
        ¬ SuperFrameEquiv M (embedPair P Q) :=
  ⟨RZ, part4 RZ 1 1 1 1 ⟨(1 : Int), Int.one_ne_zero⟩ (by norm_num)⟩

end X184W5

theorem OMA.solution : type_of% @OMA.S_mo_241628.main :=
  ⟨X184W5.part1, X184W5.part2, X184W5.part3a, X184W5.part3b, X184W5.part4, X184W5.part5⟩
