import OMAStatements.S_mo_515429
import Mathlib
-- Credit: @pankajarm


open OMA.S_mo_515429

namespace OMA.X267w3B

def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

theorem b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

theorem b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  cases a <;> cases b <;> decide

theorem b2z_inj {a b : Bool} (h : b2z a = b2z b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem b2z_xorSum : ∀ (n : Nat) (f : Fin n → Bool), b2z (xorSum f) = ∑ i, b2z (f i)
  | 0, f => by simp [xorSum, b2z]
  | n + 1, f => by
    rw [Fin.sum_univ_succ, ← b2z_xorSum n]
    exact b2z_xor _ _

theorem b2z_decide (p : Prop) [Decidable p] : b2z (decide p) = if p then 1 else 0 := by
  by_cases h : p <;> simp [h, b2z]

def toM {n m : Nat} (A : Fin n → Fin m → Bool) : Matrix (Fin n) (Fin m) (ZMod 2) :=
  fun i j => b2z (A i j)

theorem toM_inj {n m : Nat} {A B : Fin n → Fin m → Bool} (h : toM A = toM B) : A = B := by
  funext i j
  exact b2z_inj (congrFun (congrFun h i) j)

theorem toM_mul {n m k : Nat} (A : Fin m → Fin k → Bool) (B : Fin n → Fin m → Bool) :
    toM (f2MatMul A B) = toM B * toM A := by
  ext i j
  simp only [toM, f2MatMul, b2z_xorSum, b2z_and, Matrix.mul_apply]

theorem toM_id (n : Nat) : toM (f2IdMat n) = 1 := by
  ext i j
  simp only [toM, f2IdMat, b2z_decide, Matrix.one_apply]

theorem toM_kron {n₁ m₁ n₂ m₂ : Nat}
    (A : Fin n₁ → Fin m₁ → Bool) (B : Fin n₂ → Fin m₂ → Bool) :
    toM (f2Kron A B) =
      (Matrix.kroneckerMap (· * ·) (toM A) (toM B)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
  ext i j
  have hn : n₂ ≠ 0 := by rintro rfl; exact absurd i.isLt (by simp)
  have hm : m₂ ≠ 0 := by rintro rfl; exact absurd j.isLt (by simp)
  simp only [toM, f2Kron, hn, hm, dite_false, b2z_and, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply]
  rfl

/-- matrices realizing an equality of sizes -/
def castMat (a b : Nat) : Fin a → Fin b → Bool := fun i j => decide (i.val = j.val)

theorem toM_castMat (a b : Nat) (h : a = b) :
    toM (castMat a b) = (1 : Matrix (Fin b) (Fin b) (ZMod 2)).submatrix (Fin.cast h) id := by
  subst h
  ext i j
  simp only [toM, castMat, b2z_decide, Matrix.submatrix_apply, Matrix.one_apply, Fin.cast_eq_self,
    id, Fin.val_inj]

theorem castMat_mul_left {a b c : Nat} (h : a = b) (M : Matrix (Fin b) (Fin c) (ZMod 2)) :
    toM (castMat a b) * M = M.submatrix (Fin.cast h) id := by
  subst h
  rw [toM_castMat _ _ rfl]
  ext i j
  simp

theorem castMat_mul_right {a b c : Nat} (h : a = b) (M : Matrix (Fin c) (Fin a) (ZMod 2)) :
    M * toM (castMat a b) = M.submatrix id (Fin.cast h.symm) := by
  subst h
  rw [toM_castMat _ _ rfl]
  ext i j
  simp

theorem castMat_castMat {a b c : Nat} (h1 : a = b) (h2 : b = c) :
    f2MatMul (castMat b c) (castMat a b) = castMat a c := by
  subst h1 h2
  apply toM_inj
  rw [toM_mul, toM_castMat _ _ rfl]
  simp

theorem castMat_self (a : Nat) : castMat a a = f2IdMat a := by
  apply toM_inj
  rw [toM_castMat _ _ rfl, toM_id]
  simp

theorem l_id_comp {n m : Nat} (f : Fin n → Fin m → Bool) : f2MatMul (f2IdMat m) f = f := by
  apply toM_inj; rw [toM_mul, toM_id, Matrix.mul_one]

theorem l_comp_id {n m : Nat} (f : Fin n → Fin m → Bool) : f2MatMul f (f2IdMat n) = f := by
  apply toM_inj; rw [toM_mul, toM_id, Matrix.one_mul]

theorem l_comp_assoc {a b c d : Nat} (h : Fin c → Fin d → Bool) (g : Fin b → Fin c → Bool)
    (f : Fin a → Fin b → Bool) : f2MatMul (f2MatMul h g) f = f2MatMul h (f2MatMul g f) := by
  apply toM_inj; simp only [toM_mul, Matrix.mul_assoc]

theorem l_tensor_id (a b : Nat) : f2Kron (f2IdMat a) (f2IdMat b) = f2IdMat (a * b) := by
  apply toM_inj
  rw [toM_kron, toM_id, toM_id, toM_id, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem l_tensor_comp {x₁ y₁ z₁ x₂ y₂ z₂ : Nat}
    (g₁ : Fin y₁ → Fin z₁ → Bool) (f₁ : Fin x₁ → Fin y₁ → Bool)
    (g₂ : Fin y₂ → Fin z₂ → Bool) (f₂ : Fin x₂ → Fin y₂ → Bool) :
    f2Kron (f2MatMul g₁ f₁) (f2MatMul g₂ f₂) = f2MatMul (f2Kron g₁ g₂) (f2Kron f₁ f₂) := by
  apply toM_inj
  rw [toM_kron, toM_mul, toM_mul, toM_mul, toM_kron, toM_kron, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul]

theorem l_lunit_nat {x y : Nat} (f : Fin x → Fin y → Bool) :
    f2MatMul f (castMat (1 * x) x) = f2MatMul (castMat (1 * y) y) (f2Kron (f2IdMat 1) f) := by
  apply toM_inj
  rw [toM_mul, toM_mul, castMat_mul_left (Nat.one_mul x), castMat_mul_right (Nat.one_mul y),
    toM_kron, toM_id]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id, Matrix.one_apply]
  split_ifs with hs
  swap; · exact absurd (Subsingleton.elim _ _) hs
  refine Eq.trans ?_ (one_mul _).symm
  congr 1 <;> ext <;> simp only [finProdFinEquiv_symm_apply, Fin.coe_modNat, Fin.val_cast]
  · exact (Nat.mod_eq_of_lt (by simpa using i.isLt)).symm
  · exact (Nat.mod_eq_of_lt (by simpa using j.isLt)).symm

theorem l_runit_nat {x y : Nat} (f : Fin x → Fin y → Bool) :
    f2MatMul f (castMat (x * 1) x) = f2MatMul (castMat (y * 1) y) (f2Kron f (f2IdMat 1)) := by
  apply toM_inj
  rw [toM_mul, toM_mul, castMat_mul_left (Nat.mul_one x), castMat_mul_right (Nat.mul_one y),
    toM_kron, toM_id]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id, Matrix.one_apply]
  split_ifs with hs
  swap; · exact absurd (Subsingleton.elim _ _) hs
  refine Eq.trans ?_ (mul_one _).symm
  congr 1 <;> ext <;> simp [finProdFinEquiv_symm_apply, Fin.coe_divNat]

theorem l_assoc_nat {x₁ y₁ x₂ y₂ x₃ y₃ : Nat} (f₁ : Fin x₁ → Fin y₁ → Bool)
    (f₂ : Fin x₂ → Fin y₂ → Bool) (f₃ : Fin x₃ → Fin y₃ → Bool) :
    f2MatMul (f2Kron f₁ (f2Kron f₂ f₃)) (castMat (x₁ * x₂ * x₃) (x₁ * (x₂ * x₃))) =
      f2MatMul (castMat (y₁ * y₂ * y₃) (y₁ * (y₂ * y₃))) (f2Kron (f2Kron f₁ f₂) f₃) := by
  apply toM_inj
  rw [toM_mul, toM_mul, castMat_mul_left (Nat.mul_assoc _ _ _),
    castMat_mul_right (Nat.mul_assoc _ _ _), toM_kron, toM_kron, toM_kron, toM_kron]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id]
  rw [← mul_assoc]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> congr 1 <;> ext <;>
    simp only [finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat, Fin.val_cast,
      Nat.div_div_eq_div_mul, Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod, Nat.mul_comm]

theorem l_triangle (x y : Nat) :
    f2MatMul (f2Kron (f2IdMat x) (castMat (1 * y) y)) (castMat (x * 1 * y) (x * (1 * y))) =
      f2Kron (castMat (x * 1) x) (f2IdMat y) := by
  apply toM_inj
  rw [toM_mul, castMat_mul_left (Nat.mul_assoc _ _ _), toM_kron, toM_kron, toM_id, toM_id,
    toM_castMat _ _ (Nat.one_mul y), toM_castMat _ _ (Nat.mul_one x)]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id, Matrix.one_apply]
  simp only [finProdFinEquiv_symm_apply, Fin.ext_iff, Fin.coe_divNat, Fin.coe_modNat,
    Fin.val_cast, Nat.one_mul]

theorem l_runit_tensor (x y : Nat) :
    f2MatMul (f2Kron (f2IdMat x) (castMat (y * 1) y)) (castMat (x * y * 1) (x * (y * 1))) =
      castMat (x * y * 1) (x * y) := by
  apply toM_inj
  rw [toM_mul, castMat_mul_left (Nat.mul_assoc _ _ _), toM_kron, toM_id,
    toM_castMat _ _ (Nat.mul_one y), toM_castMat _ _ (Nat.mul_one (x * y))]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id, Matrix.one_apply]
  simp only [finProdFinEquiv_symm_apply, Fin.ext_iff, Fin.coe_divNat, Fin.coe_modNat,
    Fin.val_cast, Nat.mul_one]
  by_cases h1 : (i : Nat) / y = j / y <;> by_cases h2 : (i : Nat) % y = j % y <;>
    simp only [h1, h2, if_true, if_false, mul_one, mul_zero]
  · rw [if_pos]; rw [← Nat.div_add_mod (i : Nat) y, ← Nat.div_add_mod (j : Nat) y, h1, h2]
  all_goals (rw [if_neg]; rintro h; simp_all)

def F2V : VBase where
  Obj := ULift.{1} Nat
  Hom X Y := Fin X.down → Fin Y.down → Bool
  id X := f2IdMat X.down
  comp g f := f2MatMul g f
  id_comp f := l_id_comp f
  comp_id f := l_comp_id f
  comp_assoc h g f := l_comp_assoc h g f
  unit := ULift.up 1
  tensor X Y := ULift.up (X.down * Y.down)
  tensorHom f g := f2Kron f g
  tensor_id X Y := l_tensor_id X.down Y.down
  tensor_comp g₁ f₁ g₂ f₂ := l_tensor_comp g₁ f₁ g₂ f₂
  lunit X := castMat (1 * X.down) X.down
  runit X := castMat (X.down * 1) X.down
  runitInv X := castMat X.down (X.down * 1)
  runit_inv_hom _ := (castMat_castMat (Nat.mul_one _).symm (Nat.mul_one _)).trans (castMat_self _)
  runit_hom_inv _ := (castMat_castMat (Nat.mul_one _) (Nat.mul_one _).symm).trans (castMat_self _)
  assoc X Y Z := castMat (X.down * Y.down * Z.down) (X.down * (Y.down * Z.down))
  assocInv X Y Z := castMat (X.down * (Y.down * Z.down)) (X.down * Y.down * Z.down)
  assoc_inv_hom _ _ _ :=
    (castMat_castMat (Nat.mul_assoc _ _ _).symm (Nat.mul_assoc _ _ _)).trans (castMat_self _)
  assoc_hom_inv _ _ _ :=
    (castMat_castMat (Nat.mul_assoc _ _ _) (Nat.mul_assoc _ _ _).symm).trans (castMat_self _)
  lunit_nat f := l_lunit_nat f
  runit_nat f := l_runit_nat f
  assoc_nat f₁ f₂ f₃ := l_assoc_nat f₁ f₂ f₃
  lunit_unit := rfl
  triangle X Y := l_triangle X.down Y.down
  runit_tensor X Y := l_runit_tensor X.down Y.down

theorem F2V_isFinVect : IsFinVectF2 F2V :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem F2V_not_terminal : ¬ IsTerminalUnit F2V := by
  intro h
  have := (h (ULift.up 2)).2 (fun _ _ => false) (fun _ _ => true)
  exact Bool.false_ne_true (congrFun (congrFun this (0 : Fin 2)) (0 : Fin 1))

def zeroCat : VCat F2V where
  Ob := PUnit
  hom _ _ := ULift.up 0
  id _ := fun _ j => j.elim0
  comp _ _ _ := fun _ j => j.elim0
  id_comp _ _ := funext fun _ => funext fun j => j.elim0
  comp_id _ _ := funext fun _ => funext fun j => j.elim0
  comp_assoc _ _ _ _ := funext fun _ => funext fun j => j.elim0

def unitCat : VCat F2V where
  Ob := PUnit
  hom _ _ := F2V.unit
  id _ := F2V.id F2V.unit
  comp _ _ _ := F2V.lunit F2V.unit
  id_comp _ _ := by
    show f2MatMul (castMat (1 * 1) 1) (f2Kron (f2IdMat 1) (f2IdMat 1)) = castMat (1 * 1) 1
    rw [l_tensor_id, l_comp_id]
  comp_id _ _ := by
    show f2MatMul (castMat (1 * 1) 1) (f2Kron (f2IdMat 1) (f2IdMat 1)) = castMat (1 * 1) 1
    rw [l_tensor_id, l_comp_id]
  comp_assoc _ _ _ _ := by
    show f2MatMul (f2MatMul (castMat (1 * 1) 1) (f2Kron (f2IdMat 1) (castMat (1 * 1) 1)))
        (castMat (1 * 1 * 1) (1 * (1 * 1))) =
      f2MatMul (castMat (1 * 1) 1) (f2Kron (castMat (1 * 1) 1) (f2IdMat 1))
    decide

theorem no_functor : ¬ Nonempty (VFunctor zeroCat unitCat) := by
  rintro ⟨F⟩
  have := congrFun (congrFun (F.map_id PUnit.unit) (0 : Fin 1)) (0 : Fin 1)
  exact Bool.false_ne_true this

def emptyFib : GradedVFibration F2V unitSmallCat where
  FiberOb _ := PEmpty
  hom _ x _ := x.elim
  id _ x := x.elim
  comp _ _ x _ _ := x.elim
  id_comp _ x _ := x.elim
  comp_id _ x _ := x.elim
  comp_assoc _ _ _ w _ _ _ := w.elim
  pb _ x := x
  pb_id _ _ := rfl
  pb_comp _ _ _ := rfl
  cartIso _ x _ := x.elim
  cartIso_id _ x _ := x.elim
  cartIso_comp _ _ x _ _ := x.elim

theorem part3 : IsTerminalUnit setVBase.toVBase ∧
      ∃ (V : VBase),
        IsFinVectF2 V ∧
        ¬ IsTerminalUnit V ∧
        ∃ (Z U : VCat V),
          Z.Ob = PUnit ∧ U.Ob = PUnit ∧
          (∀ x y, Z.hom x y ≠ V.unit) ∧
          (∀ x y, U.hom x y = V.unit) ∧
          Nonempty (GradedVFibration V unitSmallCat) ∧
          ¬ Nonempty (VFunctor Z U) := by
  refine ⟨fun X => ⟨⟨fun _ => PUnit.unit⟩, fun _ _ => funext fun _ => rfl⟩, F2V, F2V_isFinVect, F2V_not_terminal,
    zeroCat, unitCat, rfl, rfl, ?_, fun _ _ => rfl, ⟨emptyFib⟩, no_functor⟩
  intro _ _ h
  have : (0 : Nat) = 1 := congrArg ULift.down h
  exact absurd this (by decide)

end OMA.X267w3B


open OMA.S_mo_515429

namespace OMA.X267w3C

section Eq
variable (W : VBase)

def eqH {A B : W.Obj} (e : A = B) : W.Hom A B := e ▸ W.id A

theorem eqH_self {A : W.Obj} (e : A = A) : eqH W e = W.id A := rfl

theorem eqH_trans {A B D : W.Obj} (e1 : A = B) (e2 : B = D) :
    W.comp (eqH W e2) (eqH W e1) = eqH W (e1.trans e2) := by
  subst e1 e2; exact W.id_comp _

theorem eqH_trans_assoc {A B D E : W.Obj} (e1 : A = B) (e2 : B = D) (h : W.Hom E A) :
    W.comp (eqH W e2) (W.comp (eqH W e1) h) = W.comp (eqH W (e1.trans e2)) h := by
  rw [← W.comp_assoc, eqH_trans]

theorem eqH_comp_self {A B : W.Obj} (e1 : A = B) (e2 : B = A) :
    W.comp (eqH W e2) (eqH W e1) = W.id A := by
  rw [eqH_trans]; rfl

theorem tensor_eqH {A B A' B' : W.Obj} (e1 : A = A') (e2 : B = B') :
    W.tensorHom (eqH W e1) (eqH W e2) = eqH W (congrArg₂ W.tensor e1 e2) := by
  subst e1 e2; exact W.tensor_id _ _

theorem ndrec_tgt {ι : Sort*} (X : ι → W.Obj) {A : W.Obj} {i j : ι} (a : W.Hom A (X i))
    (e : i = j) :
    Eq.ndrec (motive := fun h => W.Hom A (X h)) a e = W.comp (eqH W (congrArg X e)) a := by
  subst e; exact (W.id_comp a).symm

theorem ndrec_src {ι : Sort*} (X : ι → W.Obj) {B : W.Obj} {i j : ι} (a : W.Hom (X i) B)
    (e : i = j) :
    Eq.ndrec (motive := fun h => W.Hom (X h) B) a e = W.comp a (eqH W (congrArg X e).symm) := by
  subst e; exact (W.comp_id a).symm

theorem comp_id' {A B : W.Obj} (f : W.Hom A B) : W.comp f (W.id A) = f := W.comp_id f
theorem id_comp' {A B : W.Obj} (f : W.Hom A B) : W.comp (W.id B) f = f := W.id_comp f

theorem tensor_comp_left {X₁ Y₁ Z₁ X₂ Y₂ : W.Obj} (g : W.Hom Y₁ Z₁) (f : W.Hom X₁ Y₁)
    (h : W.Hom X₂ Y₂) :
    W.tensorHom (W.comp g f) h = W.comp (W.tensorHom g h) (W.tensorHom f (W.id X₂)) := by
  rw [← W.tensor_comp, W.comp_id]

theorem tensor_comp_right {X₁ Y₁ X₂ Y₂ Z₂ : W.Obj} (h : W.Hom X₁ Y₁) (g : W.Hom Y₂ Z₂)
    (f : W.Hom X₂ Y₂) :
    W.tensorHom h (W.comp g f) = W.comp (W.tensorHom h g) (W.tensorHom (W.id X₁) f) := by
  rw [← W.tensor_comp, W.comp_id]

theorem tensor_swap {X₁ Y₁ X₂ Y₂ : W.Obj} (a : W.Hom X₁ Y₁) (b : W.Hom X₂ Y₂) :
    W.comp (W.tensorHom a (W.id Y₂)) (W.tensorHom (W.id X₁) b) =
      W.comp (W.tensorHom (W.id Y₁) b) (W.tensorHom a (W.id X₂)) := by
  rw [← W.tensor_comp, ← W.tensor_comp, W.id_comp, W.comp_id, W.id_comp, W.comp_id]

/-- transport inside a V-category, in the target object -/
theorem vcat_comp_eqH_left (K : VCat W) (x y : K.Ob) {z z' : K.Ob} (e : z = z') :
    W.comp (K.comp x y z') (W.tensorHom (eqH W (congrArg (K.hom y) e)) (W.id (K.hom x y))) =
      W.comp (eqH W (congrArg (K.hom x) e)) (K.comp x y z) := by
  subst e; rw [eqH_self, eqH_self, W.tensor_id, W.comp_id, W.id_comp]

theorem vfun_map_eqH {E D : VCat W} (P : VFunctor E D) (x : E.Ob) {y y' : E.Ob} (e : y = y') :
    W.comp (P.map x y') (eqH W (congrArg (E.hom x) e)) =
      W.comp (eqH W (congrArg (fun t => D.hom (P.obj x) (P.obj t)) e)) (P.map x y) := by
  subst e; rw [eqH_self, eqH_self, W.comp_id, W.id_comp]

theorem vcat_comp_eqH_mid (K : VCat W) (x : K.Ob) {y y' z z' : K.Ob} (e1 : y = y')
    (e2 : z = z') :
    W.comp (K.comp x y' z') (W.tensorHom (eqH W (congrArg₂ K.hom e1 e2))
      (eqH W (congrArg (K.hom x) e1))) =
      W.comp (eqH W (congrArg (K.hom x) e2)) (K.comp x y z) := by
  subst e1 e2; rw [eqH_self, eqH_self, eqH_self, W.tensor_id, W.comp_id, W.id_comp]

theorem vfun_id_map (E : VCat W) (x y : E.Ob) : (VFunctor.id E).map x y = W.id _ := rfl

theorem vfun_comp_map {E D K : VCat W} (G : VFunctor D K) (P : VFunctor E D) (x y : E.Ob) :
    (VFunctor.comp G P).map x y = W.comp (G.map (P.obj x) (P.obj y)) (P.map x y) := rfl

theorem vfun_obj_eq {E D : VCat W} {P Q : VFunctor E D} (h : P = Q) (x : E.Ob) :
    P.obj x = Q.obj x := by rw [h]

theorem vfun_map_of_eq {E D : VCat W} {P Q : VFunctor E D} (h : P = Q) (x y : E.Ob) :
    P.map x y = W.comp (eqH W (congrArg₂ D.hom (vfun_obj_eq W h x) (vfun_obj_eq W h y)).symm)
      (Q.map x y) := by
  subst h; rw [eqH_self, W.id_comp]

end Eq

section Free
variable (V : VBaseWithCoprod) (C : SmallCat)

theorem reassoc {A B D E : V.Obj} {a : V.Hom B D} {b : V.Hom A B} {c : V.Hom A D}
    (e : V.comp a b = c) (k : V.Hom E A) : V.comp a (V.comp b k) = V.comp c k := by
  rw [← V.comp_assoc, e]

theorem tensorDesc_inj_assoc {ι κ : Type} {X : ι → V.Obj} {Y : κ → V.Obj} {Z E : V.Obj}
    (f : ∀ i j, V.Hom (V.tensor (X i) (Y j)) Z) (i : ι) (j : κ) (k : V.Hom E _) :
    V.comp (V.tensorDesc f) (V.comp (V.tensorHom (V.inj i) (V.inj j)) k) = V.comp (f i j) k :=
  reassoc V (V.tensorDesc_inj f i j) k

theorem inj_eqH {ι : Type} {X : ι → V.Obj} {i j : ι} (e : i = j) :
    V.comp (V.inj j) (eqH V.toVBase (congrArg X e)) = V.inj i := by
  subst e; exact V.comp_id _

def freeCat : VCat V.toVBase where
  Ob := C.Obj
  hom a b := V.coprod (C.Hom a b) (fun _ => V.unit)
  id a := V.inj (X := fun _ => V.unit) (C.id a)
  comp a b c := V.tensorDesc (X := fun _ => V.unit) (Y := fun _ => V.unit)
    (fun g f => V.comp (V.inj (X := fun _ => V.unit) (C.comp g f)) (V.lunit V.unit))
  id_comp a b := by
    apply V.tensorLeft_uniq
    intro f
    rw [V.comp_assoc, ← V.tensor_comp, V.comp_id, V.id_comp, V.tensorDesc_inj, ← V.lunit_nat,
      C.id_comp]
  comp_id a b := by
    apply V.tensorRight_uniq
    intro f
    rw [V.comp_assoc, ← V.tensor_comp, V.comp_id, V.id_comp, V.tensorDesc_inj, ← V.runit_nat,
      C.comp_id, V.lunit_unit]
  comp_assoc w x y z := by
    apply V.tensor3_uniq
    intro h g f
    have e1 : V.comp (V.tensorHom (V.id _) (V.tensorDesc (X := fun _ => V.unit)
        (Y := fun _ => V.unit)
        (fun g f => V.comp (V.inj (X := fun _ => V.unit) (C.comp g f)) (V.lunit V.unit))))
        (V.tensorHom (V.inj (X := fun _ => V.unit) h)
          (V.tensorHom (V.inj (X := fun _ => V.unit) g) (V.inj (X := fun _ => V.unit) f))) =
        V.comp (V.tensorHom (V.inj (X := fun _ => V.unit) h)
          (V.inj (X := fun _ => V.unit) (C.comp g f)))
          (V.tensorHom (V.id V.unit) (V.lunit V.unit)) := by
      rw [← V.tensor_comp, ← V.tensor_comp, V.id_comp, V.comp_id, V.tensorDesc_inj]
    have e2 : V.comp (V.tensorHom (V.tensorDesc (X := fun _ => V.unit)
        (Y := fun _ => V.unit)
        (fun g f => V.comp (V.inj (X := fun _ => V.unit) (C.comp g f)) (V.lunit V.unit)))
        (V.id _))
        (V.tensorHom (V.tensorHom (V.inj (X := fun _ => V.unit) h)
          (V.inj (X := fun _ => V.unit) g)) (V.inj (X := fun _ => V.unit) f)) =
        V.comp (V.tensorHom (V.inj (X := fun _ => V.unit) (C.comp h g))
          (V.inj (X := fun _ => V.unit) f))
          (V.tensorHom (V.lunit V.unit) (V.id V.unit)) := by
      rw [← V.tensor_comp, ← V.tensor_comp, V.id_comp, V.comp_id, V.tensorDesc_inj]
    rw [V.comp_assoc, ← V.assoc_nat]
    simp only [V.comp_assoc]
    rw [reassoc V e1, e2]
    simp only [V.comp_assoc]
    rw [tensorDesc_inj_assoc, tensorDesc_inj_assoc]
    simp only [V.comp_assoc]
    rw [V.triangle, C.comp_assoc, V.lunit_unit]

end Free

section Tot
variable {V : VBase} {C : SmallCat} (F : IndexedVCat V C)

theorem hRid (c : C.Obj) (x : (F.fiber c).Ob) : (F.reindex (C.id c)).obj x = x :=
  vfun_obj_eq V (F.reindex_id c) x

theorem hRcomp {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) (z : (F.fiber c).Ob) :
    (F.reindex (C.comp g f)).obj z = (F.reindex f).obj ((F.reindex g).obj z) :=
  vfun_obj_eq V (F.reindex_comp g f) z

theorem Rid_map (c : C.Obj) (u v : (F.fiber c).Ob) :
    (F.reindex (C.id c)).map u v =
      eqH V (congrArg₂ (F.fiber c).hom (hRid F c u) (hRid F c v)).symm := by
  rw [vfun_map_of_eq V (F.reindex_id c)]
  exact V.comp_id _

def Phi {a b c : C.Obj} (x : (F.fiber a).Ob) (y : (F.fiber b).Ob) (z : (F.fiber c).Ob)
    (g : C.Hom b c) (f : C.Hom a b) :
    V.Hom (V.tensor ((F.fiber b).hom y ((F.reindex g).obj z))
      ((F.fiber a).hom x ((F.reindex f).obj y)))
      ((F.fiber a).hom x ((F.reindex (C.comp g f)).obj z)) :=
  V.comp (eqH V (congrArg ((F.fiber a).hom x) (hRcomp F g f z).symm))
    (V.comp ((F.fiber a).comp x ((F.reindex f).obj y) ((F.reindex f).obj ((F.reindex g).obj z)))
      (V.tensorHom ((F.reindex f).map y ((F.reindex g).obj z)) (V.id _)))

def sigmaId (c : C.Obj) (x : (F.fiber c).Ob) :
    V.Hom V.unit ((F.fiber c).hom x ((F.reindex (C.id c)).obj x)) :=
  V.comp (eqH V (congrArg ((F.fiber c).hom x) (hRid F c x).symm)) ((F.fiber c).id x)

theorem Phi_id_left {a b : C.Obj} (x : (F.fiber a).Ob) (y : (F.fiber b).Ob) (f : C.Hom a b) :
    V.comp (Phi F x y y (C.id b) f) (V.tensorHom (sigmaId F b y) (V.id _)) =
      V.comp (eqH V (congrArg (fun k => (F.fiber a).hom x ((F.reindex k).obj y))
        (C.id_comp f)).symm) (V.lunit _) := by
  unfold Phi sigmaId
  simp only [V.comp_assoc]
  rw [← V.tensor_comp, V.id_comp, ← V.comp_assoc ((F.reindex f).map _ _),
    vfun_map_eqH V (F.reindex f) y (hRid F b y).symm, V.comp_assoc,
    (F.reindex f).map_id, tensor_comp_left, ← V.comp_assoc ((F.fiber a).comp _ _ _)]
  erw [vcat_comp_eqH_left V (F.fiber a) x ((F.reindex f).obj y)
    (congrArg (F.reindex f).obj (hRid F b y).symm)]
  rw [V.comp_assoc, (F.fiber a).id_comp, ← V.comp_assoc, eqH_trans]

theorem Phi_id_right {a b : C.Obj} (x : (F.fiber a).Ob) (y : (F.fiber b).Ob) (f : C.Hom a b) :
    V.comp (Phi F x x y f (C.id a)) (V.tensorHom (V.id _) (sigmaId F a x)) =
      V.comp (eqH V (congrArg (fun k => (F.fiber a).hom x ((F.reindex k).obj y))
        (C.comp_id f)).symm) (V.runit _) := by
  unfold Phi sigmaId
  simp only [V.comp_assoc]
  rw [← V.tensor_comp, V.comp_id, Rid_map]
  simp only [V.id_comp]
  rw [tensor_comp_right, ← V.comp_assoc ((F.fiber a).comp _ _ _)]
  erw [vcat_comp_eqH_mid V (F.fiber a) x (hRid F a x).symm
    (hRid F a ((F.reindex f).obj y)).symm]
  rw [V.comp_assoc, (F.fiber a).comp_id, ← V.comp_assoc, eqH_trans]

end Tot

end OMA.X267w3C

namespace OMA.X271w3B
open OMA.X267w3C

section Alg
variable {V : VBase}

theorem assoc_alg {Ka Kb Kc : VCat V} (Rf : VFunctor Kb Ka) (Rg : VFunctor Kc Kb)
    (w : Ka.Ob) (x : Kb.Ob) (y z : Kc.Ob) :
    V.comp (V.comp (V.comp (Ka.comp w (Rf.obj (Rg.obj y)) (Rf.obj (Rg.obj z)))
      (V.tensorHom (V.comp (Rf.map (Rg.obj y) (Rg.obj z)) (Rg.map y z)) (V.id _)))
      (V.tensorHom (V.id _) (V.comp (Ka.comp w (Rf.obj x) (Rf.obj (Rg.obj y)))
        (V.tensorHom (Rf.map x (Rg.obj y)) (V.id _))))) (V.assoc _ _ _) =
    V.comp (V.comp (Ka.comp w (Rf.obj x) (Rf.obj (Rg.obj z)))
      (V.tensorHom (Rf.map x (Rg.obj z)) (V.id _)))
      (V.tensorHom (V.comp (Kb.comp x (Rg.obj y) (Rg.obj z))
        (V.tensorHom (Rg.map y z) (V.id _))) (V.id _)) := by
  have h1 : V.comp (V.tensorHom (V.comp (Rf.map (Rg.obj y) (Rg.obj z)) (Rg.map y z))
        (V.id (Ka.hom w (Rf.obj (Rg.obj y)))))
      (V.tensorHom (V.id (Kc.hom y z)) (V.comp (Ka.comp w (Rf.obj x) (Rf.obj (Rg.obj y)))
        (V.tensorHom (Rf.map x (Rg.obj y)) (V.id (Ka.hom w (Rf.obj x)))))) =
      V.comp (V.tensorHom (V.id _) (Ka.comp w (Rf.obj x) (Rf.obj (Rg.obj y))))
        (V.tensorHom (V.comp (Rf.map (Rg.obj y) (Rg.obj z)) (Rg.map y z))
          (V.tensorHom (Rf.map x (Rg.obj y)) (V.id _))) := by
    rw [← V.tensor_comp, ← V.tensor_comp, V.comp_id, V.id_comp, V.id_comp]
  have h2 := Ka.comp_assoc w (Rf.obj x) (Rf.obj (Rg.obj y)) (Rf.obj (Rg.obj z))
  have h3 := Rf.map_comp x (Rg.obj y) (Rg.obj z)
  conv_lhs =>
    rw [V.comp_assoc (Ka.comp w (Rf.obj (Rg.obj y)) (Rf.obj (Rg.obj z))), h1, V.comp_assoc,
      V.comp_assoc, V.assoc_nat, ← V.comp_assoc, ← V.comp_assoc, h2, V.comp_assoc,
      ← V.tensor_comp, V.id_comp]
  conv_rhs => rw [V.comp_assoc, ← V.tensor_comp, V.id_comp]
  congr 2
  rw [show V.tensorHom (V.comp (Rf.map (Rg.obj y) (Rg.obj z)) (Rg.map y z)) (Rf.map x (Rg.obj y)) =
      V.comp (V.tensorHom (Rf.map (Rg.obj y) (Rg.obj z)) (Rf.map x (Rg.obj y)))
        (V.tensorHom (Rg.map y z) (V.id _)) by rw [← V.tensor_comp, V.comp_id],
    ← V.comp_assoc, ← h3, V.comp_assoc]

end Alg
section G
variable {V : VBase}

def PhiG {K D : VCat V} (R : VFunctor D K) (x : K.Ob) (y z : D.Ob) {t : K.Ob} (e : R.obj z = t) :
    V.Hom (V.tensor (D.hom y z) (K.hom x (R.obj y))) (K.hom x t) :=
  V.comp (eqH V (congrArg (K.hom x) e))
    (V.comp (K.comp x (R.obj y) (R.obj z)) (V.tensorHom (R.map y z) (V.id _)))

theorem PhiG_assoc {Ka Kb Kc : VCat V} (Rf : VFunctor Kb Ka) (Rg : VFunctor Kc Kb)
    (P : VFunctor Kc Ka) (hP : P = Rf.comp Rg) (w : Ka.Ob) (x : Kb.Ob) (y z : Kc.Ob)
    {t1 : Ka.Ob} (e1 : P.obj z = t1) (e2 : Rf.obj (Rg.obj y) = P.obj y)
    {u : Kb.Ob} (e4 : Rg.obj z = u) {t2 : Ka.Ob} (e3 : Rf.obj u = t2)
    (e5 : Ka.hom w t2 = Ka.hom w t1) :
    V.comp (V.comp (PhiG P w y z e1) (V.tensorHom (V.id _) (PhiG Rf w x (Rg.obj y) e2)))
      (V.assoc _ _ _) =
    V.comp (eqH V e5) (V.comp (PhiG Rf w x u e3) (V.tensorHom (PhiG Rg x y z e4) (V.id _))) := by
  subst hP e1 e4 e3
  unfold PhiG
  dsimp only [VFunctor.comp] at e2 e5 ⊢
  simp only [eqH_self, V.id_comp]
  erw [eqH_self V, eqH_self V, V.id_comp, V.id_comp]
  exact assoc_alg Rf Rg w x y z

end G
section Groth
variable {V : VBase} {C : SmallCat}

def cartI (F : IndexedVCat V C) {c d : C.Obj} (f : C.Hom c d) (x : (F.fiber c).Ob)
    (y : (F.fiber d).Ob) :
    VIso V ((F.fiber c).hom x ((F.reindex (C.id c)).obj ((F.reindex f).obj y)))
      ((F.fiber c).hom x ((F.reindex f).obj y)) where
  hom := eqH V (congrArg ((F.fiber c).hom x) (hRid F c ((F.reindex f).obj y)))
  inv := eqH V (congrArg ((F.fiber c).hom x) (hRid F c ((F.reindex f).obj y))).symm
  inv_hom := eqH_comp_self V _ _
  hom_inv := eqH_comp_self V _ _

theorem cart_alg {Ka Kb : VCat V} (Rf : VFunctor Kb Ka) (y zz : Kb.Ob) :
    V.comp (V.comp (Ka.comp (Rf.obj y) (Rf.obj y) (Rf.obj zz))
      (V.tensorHom (Rf.map y zz) (V.id _)))
      (V.comp (V.tensorHom (V.id _) (Ka.id (Rf.obj y))) (V.runitInv _)) = Rf.map y zz := by
  rw [V.comp_assoc, ← V.comp_assoc (V.tensorHom (Rf.map y zz) _), tensor_swap, V.comp_assoc,
    ← V.comp_assoc (Ka.comp _ _ _), Ka.comp_id, ← V.comp_assoc, ← V.runit_nat, V.comp_assoc,
    V.runit_inv_hom, V.comp_id]

theorem cart_gen {Ka Kb : VCat V} (Rf : VFunctor Kb Ka) (Pa : VFunctor Ka Ka)
    (hPa : Pa = VFunctor.id Ka) (Pb : VFunctor Kb Kb) (hPb : Pb = VFunctor.id Kb)
    (x : Ka.Ob) (y zz : Kb.Ob) {t : Ka.Ob} (e1 : Rf.obj zz = t)
    {t2 : Ka.Ob} (e7 : Pa.obj (Pa.obj (Rf.obj zz)) = t2)
    {t3 : Ka.Ob} (e10 : Rf.obj (Pb.obj zz) = t3)
    (E2 : Kb.hom y (Pb.obj zz) = Kb.hom y zz)
    (E3 : Ka.hom x (Pa.obj (Rf.obj y)) = Ka.hom x (Rf.obj y))
    (E4 : Ka.hom x (Pa.obj t) = Ka.hom x t)
    (E5 : Ka.hom x (Pa.obj (Rf.obj zz)) = Ka.hom x (Pa.obj t))
    (E6 : Ka.hom x t2 = Ka.hom x (Pa.obj (Rf.obj zz)))
    (E8 : Ka.hom (Rf.obj y) (Rf.obj zz) = Ka.hom (Rf.obj y) (Pa.obj (Rf.obj zz)))
    (E9 : Ka.hom (Rf.obj y) t3 = Ka.hom (Rf.obj y) (Rf.obj zz))
    (E11 : Ka.hom (Rf.obj y) (Pa.obj (Rf.obj y)) = Ka.hom (Rf.obj y) (Rf.obj y))
    (E12 : Ka.hom (Rf.obj y) (Rf.obj y) = Ka.hom (Rf.obj y) (Pa.obj (Rf.obj y))) :
    V.comp
      (V.comp (eqH V (congrArg (Ka.hom x) e1))
        (V.comp (Ka.comp x (Rf.obj y) (Rf.obj zz))
          (V.tensorHom (Rf.map y zz) (V.id _))))
      (V.tensorHom (eqH V E2) (eqH V E3)) =
    V.comp (eqH V E4)
      (V.comp (eqH V E5)
        (V.comp
          (V.comp (eqH V E6)
            (V.comp (eqH V (congrArg (Ka.hom x) e7))
              (V.comp (Ka.comp x (Pa.obj (Rf.obj y)) (Pa.obj (Pa.obj (Rf.obj zz))))
                (V.tensorHom (Pa.map (Rf.obj y) (Pa.obj (Rf.obj zz))) (V.id _)))))
          (V.tensorHom
            (V.comp (eqH V E8)
              (V.comp
                (V.comp (eqH V E9)
                  (V.comp (eqH V (congrArg (Ka.hom (Rf.obj y)) e10))
                    (V.comp (Ka.comp (Rf.obj y) (Rf.obj y) (Rf.obj (Pb.obj zz)))
                      (V.tensorHom (Rf.map y (Pb.obj zz)) (V.id _)))))
                (V.comp (V.tensorHom (V.id _) (V.comp (eqH V E11) (V.comp (eqH V E12) (Ka.id (Rf.obj y)))))
                  (V.runitInv _))))
            (V.id _)))) := by
  subst hPa hPb e1 e7 e10
  unfold VFunctor.id at *
  dsimp only at *
  simp only [eqH_self, V.id_comp, V.comp_id, V.tensor_id]
  rw [cart_alg]

theorem groth_cartIso_comp (F : IndexedVCat V C) {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b)
    (x : (F.fiber a).Ob) (y : (F.fiber b).Ob) (z : (F.fiber c).Ob) :
    V.comp (Phi F x y z g f) (V.tensorHom (cartI F g y z).hom (cartI F f x y).hom) =
    V.comp (cartI F (C.comp g f) x z).hom
      (Eq.ndrec (motive := fun w => V.Hom (V.tensor
          ((F.fiber b).hom y ((F.reindex (C.id b)).obj ((F.reindex g).obj z)))
          ((F.fiber a).hom x ((F.reindex (C.id a)).obj ((F.reindex f).obj y))))
          ((F.fiber a).hom x ((F.reindex (C.id a)).obj w)))
        (V.comp
          (Eq.ndrec (motive := fun h => V.Hom (V.tensor
              ((F.fiber a).hom ((F.reindex f).obj y)
                ((F.reindex (C.id a)).obj ((F.reindex f).obj ((F.reindex g).obj z))))
              ((F.fiber a).hom x ((F.reindex (C.id a)).obj ((F.reindex f).obj y))))
              ((F.fiber a).hom x ((F.reindex h).obj ((F.reindex f).obj ((F.reindex g).obj z)))))
            (Phi F x ((F.reindex f).obj y) ((F.reindex f).obj ((F.reindex g).obj z)) (C.id a) (C.id a))
            (C.id_comp (C.id a)))
          (V.tensorHom
            (V.comp (cartI F f ((F.reindex f).obj y) ((F.reindex g).obj z)).inv
              (V.comp
                (Eq.ndrec (motive := fun h => V.Hom (V.tensor
                    ((F.fiber b).hom y ((F.reindex (C.id b)).obj ((F.reindex g).obj z)))
                    ((F.fiber a).hom ((F.reindex f).obj y) ((F.reindex f).obj y)))
                    ((F.fiber a).hom ((F.reindex f).obj y) ((F.reindex h).obj ((F.reindex g).obj z))))
                  (Phi F ((F.reindex f).obj y) y ((F.reindex g).obj z) (C.id b) f) (C.id_comp f))
                (V.comp
                  (V.tensorHom (V.id _)
                    (V.comp (cartI F f ((F.reindex f).obj y) y).hom (sigmaId F a ((F.reindex f).obj y))))
                  (V.runitInv _))))
            (V.id _)))
        (hRcomp F g f z).symm) := by
  rw [ndrec_tgt V (fun w => (F.fiber a).hom x ((F.reindex (C.id a)).obj w)),
    ndrec_tgt V (fun h => (F.fiber a).hom x ((F.reindex h).obj ((F.reindex f).obj ((F.reindex g).obj z)))),
    ndrec_tgt V (fun h => (F.fiber a).hom ((F.reindex f).obj y) ((F.reindex h).obj ((F.reindex g).obj z)))]
  unfold Phi sigmaId cartI
  dsimp only
  exact cart_gen (F.reindex f) (F.reindex (C.id a)) (F.reindex_id a) (F.reindex (C.id b))
    (F.reindex_id b) x y ((F.reindex g).obj z) (hRcomp F g f z).symm
    (hRcomp F (C.id a) (C.id a) _).symm (hRcomp F (C.id b) f _).symm _ _ _ _ _ _ _ _ _

def groth (F : IndexedVCat V C) : GradedVFibration V C where
  FiberOb c := (F.fiber c).Ob
  hom f x y := (F.fiber _).hom x ((F.reindex f).obj y)
  id c x := sigmaId F c x
  comp g f x y z := Phi F x y z g f
  id_comp f x y := by
    rw [Phi_id_left]
    exact (ndrec_tgt V (fun k => (F.fiber _).hom x ((F.reindex k).obj y)) _ _).symm
  comp_id f x y := by
    rw [Phi_id_right]
    exact (ndrec_tgt V (fun k => (F.fiber _).hom x ((F.reindex k).obj y)) _ _).symm
  comp_assoc h g f w x y z := by
    rw [ndrec_tgt V (fun k => (F.fiber _).hom w ((F.reindex k).obj z))]
    exact PhiG_assoc (F.reindex f) (F.reindex g) (F.reindex (C.comp g f)) (F.reindex_comp g f)
      w x y ((F.reindex h).obj z) (hRcomp F h (C.comp g f) z).symm (hRcomp F g f y).symm
      (hRcomp F h g z).symm (hRcomp F (C.comp h g) f z).symm
      (congrArg (fun k => (F.fiber _).hom w ((F.reindex k).obj z)) (C.comp_assoc h g f))
  pb f y := (F.reindex f).obj y
  pb_id c x := hRid F c x
  pb_comp g f z := hRcomp F g f z
  cartIso f x y := cartI F f x y
  cartIso_id c x y := by
    rw [ndrec_src V (fun z => (F.fiber c).hom x ((F.reindex (C.id c)).obj z)), V.id_comp]
    rfl
  cartIso_comp g f x y z := by
    exact groth_cartIso_comp F g f x y z

end Groth
section Tot2
variable {V : VBaseWithCoprod} {C : SmallCat} (F : IndexedVCat V.toVBase C)

def totCat : VCat V.toVBase where
  Ob := Σ c : C.Obj, (F.fiber c).Ob
  hom p q := V.coprod (C.Hom p.1 q.1) (fun f => (F.fiber p.1).hom p.2 ((F.reindex f).obj q.2))
  id p := V.comp (V.inj (X := fun f => (F.fiber p.1).hom p.2 ((F.reindex f).obj p.2)) (C.id p.1))
    (sigmaId F p.1 p.2)
  comp p q r := V.tensorDesc
    (X := fun g => (F.fiber q.1).hom q.2 ((F.reindex g).obj r.2))
    (Y := fun f => (F.fiber p.1).hom p.2 ((F.reindex f).obj q.2))
    (fun g f => V.comp (V.inj (X := fun k => (F.fiber p.1).hom p.2 ((F.reindex k).obj r.2))
      (C.comp g f)) (Phi F p.2 q.2 r.2 g f))
  id_comp p q := by
    apply V.tensorLeft_uniq
    intro f
    rw [V.comp_assoc, ← V.tensor_comp, V.comp_id, V.id_comp, tensor_comp_left, ← V.comp_assoc,
      V.tensorDesc_inj, V.comp_assoc, Phi_id_left, ← V.comp_assoc,
      inj_eqH V (X := fun k => (F.fiber p.1).hom p.2 ((F.reindex k).obj q.2)) (C.id_comp f).symm,
      ← V.lunit_nat]
  comp_id p q := by
    apply V.tensorRight_uniq
    intro f
    rw [V.comp_assoc, ← V.tensor_comp, V.comp_id, V.id_comp, tensor_comp_right, ← V.comp_assoc,
      V.tensorDesc_inj, V.comp_assoc, Phi_id_right, ← V.comp_assoc,
      inj_eqH V (X := fun k => (F.fiber p.1).hom p.2 ((F.reindex k).obj q.2)) (C.comp_id f).symm,
      ← V.runit_nat]
  comp_assoc w x y z := by
    apply V.tensor3_uniq
    intro h g f
    have hA := PhiG_assoc (F.reindex f) (F.reindex g) (F.reindex (C.comp g f)) (F.reindex_comp g f)
      w.2 x.2 y.2 ((F.reindex h).obj z.2) (hRcomp F h (C.comp g f) z.2).symm (hRcomp F g f y.2).symm
      (hRcomp F h g z.2).symm (hRcomp F (C.comp h g) f z.2).symm
      (congrArg (fun k => (F.fiber _).hom w.2 ((F.reindex k).obj z.2)) (C.comp_assoc h g f))
    rw [V.comp_assoc, ← V.assoc_nat]
    simp only [V.comp_assoc]
    rw [← V.comp_assoc (V.tensorHom (V.id _) _), ← V.tensor_comp, V.id_comp, V.tensorDesc_inj,
      tensor_comp_right, V.comp_assoc, tensorDesc_inj_assoc]
    rw [← V.tensor_comp, V.id_comp, V.tensorDesc_inj, tensor_comp_left, tensorDesc_inj_assoc]
    have hA' : V.comp (Phi F w.2 y.2 z.2 h (C.comp g f))
        (V.comp (V.tensorHom (V.id _) (Phi F w.2 x.2 y.2 g f)) (V.assoc _ _ _)) =
        V.comp (eqH V.toVBase (congrArg (fun k => (F.fiber _).hom w.2 ((F.reindex k).obj z.2))
          (C.comp_assoc h g f)))
          (V.comp (Phi F w.2 x.2 z.2 (C.comp h g) f) (V.tensorHom (Phi F x.2 y.2 z.2 h g) (V.id _))) := by
      rw [← V.comp_assoc]; exact hA
    simp only [V.comp_assoc]
    rw [hA', ← V.comp_assoc, inj_eqH V (X := fun k => (F.fiber w.1).hom w.2 ((F.reindex k).obj z.2))
      (C.comp_assoc h g f)]

end Tot2
section Pi
variable {V : VBaseWithCoprod} {C : SmallCat} (F : IndexedVCat V.toVBase C)

noncomputable def termMap {W : VBase} (hT : IsTerminalUnit W) (X : W.Obj) : W.Hom X W.unit :=
  (hT X).1.some

theorem termMap_uniq {W : VBase} (hT : IsTerminalUnit W) {X : W.Obj} (t₁ t₂ : W.Hom X W.unit) :
    t₁ = t₂ := (hT X).2 t₁ t₂

noncomputable def piF (hT : IsTerminalUnit V.toVBase) : VFunctor (totCat F) (freeCat V C) where
  obj p := p.1
  map p q := V.desc (fun f => V.comp (V.inj (X := fun _ => V.unit) f) (termMap hT _))
  map_id := fun ⟨c, x⟩ => by
    dsimp only [totCat, freeCat]
    rw [← V.comp_assoc, V.desc_inj, V.comp_assoc, termMap_uniq hT (V.comp _ _) (V.id _), V.comp_id]
  map_comp := fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ => by
    apply V.tensorDesc_uniq
    intro g f
    dsimp only [totCat, freeCat]
    conv_lhs => rw [V.comp_assoc, V.tensorDesc_inj, ← V.comp_assoc, V.desc_inj, V.comp_assoc]
    conv_rhs => rw [V.comp_assoc, ← V.tensor_comp, V.desc_inj, V.desc_inj, V.tensor_comp,
      ← V.comp_assoc, V.tensorDesc_inj, V.comp_assoc]
    congr 1
    exact termMap_uniq hT _ _

theorem part2 : ∀ (V : VBaseWithCoprod) (C : SmallCat) (F : IndexedVCat V.toVBase C),
      ∃ (tot free : VCat V.toVBase)
        (eTot : TypeEquiv tot.Ob (Σ c : C.Obj, (F.fiber c).Ob))
        (eFree : TypeEquiv free.Ob C.Obj),
        (∀ p q : tot.Ob,
          tot.hom p q = V.coprod (C.Hom (eTot.toFun p).1 (eTot.toFun q).1)
            (fun f => (F.fiber (eTot.toFun p).1).hom (eTot.toFun p).2
              ((F.reindex f).obj (eTot.toFun q).2))) ∧
        (∀ a b : free.Ob,
          free.hom a b = V.coprod (C.Hom (eFree.toFun a) (eFree.toFun b)) (fun _ => V.unit)) ∧
        (IsTerminalUnit V.toVBase →
          ∃ π : VFunctor tot free, ∀ p : tot.Ob, eFree.toFun (π.obj p) = (eTot.toFun p).1) := by
  intro V C F
  refine ⟨totCat F, freeCat V C, ⟨fun p => p, fun p => p, fun _ => rfl, fun _ => rfl⟩,
    ⟨fun p => p, fun p => p, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro hT
  exact ⟨piF F hT, fun _ => rfl⟩

end Pi
section UnG
variable {V : VBase} {C : SmallCat} (E : GradedVFibration V C)

/-- transport of a graded hom-object along an equality of morphisms -/
def eT {a b : C.Obj} {k k' : C.Hom a b} (e : k = k') (x : E.FiberOb a) (y : E.FiberOb b) :
    V.Hom (E.hom k x y) (E.hom k' x y) :=
  eqH V (congrArg (fun h => E.hom h x y) e)

theorem eT_trans {a b : C.Obj} {k k' k'' : C.Hom a b} (e : k = k') (e' : k' = k'')
    (x : E.FiberOb a) (y : E.FiberOb b) :
    V.comp (eT E e' x y) (eT E e x y) = eT E (e.trans e') x y := by
  subst e e'; exact V.id_comp _

theorem eT_rfl {a b : C.Obj} {k : C.Hom a b} (e : k = k) (x : E.FiberOb a) (y : E.FiberOb b) :
    eT E e x y = V.id _ := rfl

theorem comp_nat_right {a b c : C.Obj} (g : C.Hom b c) {k k' : C.Hom a b} (e : k = k')
    (x : E.FiberOb a) (y : E.FiberOb b) (z : E.FiberOb c) :
    V.comp (E.comp g k' x y z) (V.tensorHom (V.id _) (eT E e x y)) =
      V.comp (eT E (congrArg (C.comp g) e) x z) (E.comp g k x y z) := by
  subst e; unfold eT; rw [eqH_self, eqH_self, V.tensor_id, V.comp_id, V.id_comp]

theorem comp_nat_left {a b c : C.Obj} {k k' : C.Hom b c} (e : k = k') (f : C.Hom a b)
    (x : E.FiberOb a) (y : E.FiberOb b) (z : E.FiberOb c) :
    V.comp (E.comp k' f x y z) (V.tensorHom (eT E e y z) (V.id _)) =
      V.comp (eT E (congrArg (fun h => C.comp h f) e) x z) (E.comp k f x y z) := by
  subst e; unfold eT; rw [eqH_self, eqH_self, V.tensor_id, V.comp_id, V.id_comp]

theorem ndrec_eT {a b : C.Obj} {A : V.Obj} {k k' : C.Hom a b} (x : E.FiberOb a) (y : E.FiberOb b)
    (m : V.Hom A (E.hom k x y)) (e : k = k') :
    Eq.ndrec (motive := fun h => V.Hom A (E.hom h x y)) m e = V.comp (eT E e x y) m := by
  subst e; exact (V.id_comp m).symm

def fibCat (c : C.Obj) : VCat V where
  Ob := E.FiberOb c
  hom x y := E.hom (C.id c) x y
  id x := E.id c x
  comp x y z := V.comp (eT E (C.id_comp (C.id c)) x z) (E.comp (C.id c) (C.id c) x y z)
  id_comp x y := by
    rw [V.comp_assoc, E.id_comp, ndrec_eT, ← V.comp_assoc, eT_trans, eT_rfl, V.id_comp]
  comp_id x y := by
    rw [V.comp_assoc, E.comp_id, ndrec_eT, ← V.comp_assoc, eT_trans, eT_rfl, V.id_comp]
  comp_assoc w x y z := by
    rw [tensor_comp_right, tensor_comp_left]
    simp only [V.comp_assoc]
    rw [← V.comp_assoc (E.comp (C.id c) (C.id c) w y z), comp_nat_right,
      ← V.comp_assoc (E.comp (C.id c) (C.id c) w x z), comp_nat_left]
    simp only [V.comp_assoc]
    rw [← V.comp_assoc (E.comp (C.id c) (C.comp (C.id c) (C.id c)) w y z),
      E.comp_assoc, ndrec_eT]
    simp only [← V.comp_assoc, eT_trans]


theorem runitInv_nat {X Y : V.Obj} (k : V.Hom X Y) :
    V.comp (V.runitInv Y) k = V.comp (V.tensorHom k (V.id V.unit)) (V.runitInv X) := by
  calc V.comp (V.runitInv Y) k
      = V.comp (V.runitInv Y) (V.comp (V.comp k (V.runit X)) (V.runitInv X)) := by
        rw [V.comp_assoc, V.runit_inv_hom, V.comp_id]
    _ = V.comp (V.comp (V.runitInv Y) (V.runit Y))
          (V.comp (V.tensorHom k (V.id V.unit)) (V.runitInv X)) := by
        rw [V.runit_nat, V.comp_assoc, V.comp_assoc]
    _ = _ := by rw [V.runit_hom_inv, V.id_comp]

def Psi {c d : C.Obj} (f : C.Hom c d) (u v : E.FiberOb d) :
    V.Hom (E.hom (C.id d) u v) (E.hom (C.id c) (E.pb f u) (E.pb f v)) :=
  V.comp (E.cartIso f (E.pb f u) v).inv
    (V.comp (Eq.ndrec (motive := fun h => V.Hom (V.tensor (E.hom (C.id d) u v)
        (E.hom f (E.pb f u) u)) (E.hom h (E.pb f u) v))
        (E.comp (C.id d) f (E.pb f u) u v) (C.id_comp f))
      (V.comp (V.tensorHom (V.id _)
        (V.comp (E.cartIso f (E.pb f u) u).hom (E.id c (E.pb f u)))) (V.runitInv _)))

theorem Psi_id {c d : C.Obj} (f : C.Hom c d) (u : E.FiberOb d) :
    V.comp (Psi E f u u) (E.id d u) = E.id c (E.pb f u) := by
  unfold Psi
  rw [ndrec_eT]
  simp only [V.comp_assoc]
  rw [runitInv_nat, ← V.comp_assoc (V.tensorHom (V.id _) _), ← tensor_swap,
    V.comp_assoc, ← V.comp_assoc (E.comp _ _ _ _ _), E.id_comp, ndrec_eT,
    ← V.comp_assoc (eT E _ _ _), ← V.comp_assoc (eT E _ _ _), eT_trans, eT_rfl, V.id_comp,
    ← V.comp_assoc (V.lunit _), ← V.lunit_nat, V.comp_assoc, V.lunit_unit, V.runit_inv_hom,
    V.comp_id, ← V.comp_assoc, (E.cartIso f (E.pb f u) u).inv_hom, V.id_comp]

end UnG
end OMA.X271w3B


open OMA.S_mo_515429 OMA.X267w3C OMA.X271w3B

namespace OMA.X273w1A

section H
variable {V : VBase}

theorem vfun_ext {K D : VCat V} (P Q : VFunctor K D) (hobj : ∀ x, P.obj x = Q.obj x)
    (hmap : ∀ x y, P.map x y =
      V.comp (eqH V (congrArg₂ D.hom (hobj x) (hobj y)).symm) (Q.map x y)) : P = Q := by
  cases P with
  | mk obj map _ _ =>
  cases Q with
  | mk obj' map' _ _ =>
  dsimp only at hobj hmap
  obtain rfl : obj = obj' := funext hobj
  obtain rfl : map = map' := by
    funext x y; rw [hmap x y]; exact V.id_comp _
  rfl

theorem iso_cancel {X Y A : V.Obj} (i : VIso V X Y) {a b : V.Hom A X}
    (h : V.comp i.hom a = V.comp i.hom b) : a = b := by
  rw [← V.id_comp a, ← V.id_comp b, ← i.inv_hom, V.comp_assoc, V.comp_assoc, h]

theorem assoc_runitInv (X Y : V.Obj) :
    V.comp (V.assoc X Y V.unit) (V.runitInv (V.tensor X Y)) =
      V.tensorHom (V.id X) (V.runitInv Y) := by
  calc V.comp (V.assoc X Y V.unit) (V.runitInv (V.tensor X Y))
      = V.comp (V.comp (V.tensorHom (V.id X) (V.runitInv Y)) (V.tensorHom (V.id X) (V.runit Y)))
          (V.comp (V.assoc X Y V.unit) (V.runitInv (V.tensor X Y))) := by
        rw [← V.tensor_comp, V.id_comp, V.runit_hom_inv, V.tensor_id, V.id_comp]
    _ = V.comp (V.tensorHom (V.id X) (V.runitInv Y))
          (V.comp (V.comp (V.tensorHom (V.id X) (V.runit Y)) (V.assoc X Y V.unit))
            (V.runitInv (V.tensor X Y))) := by simp only [V.comp_assoc]
    _ = _ := by rw [V.runit_tensor, V.runit_inv_hom, V.comp_id]

theorem tensor_split2 {X₁ Y₁ X₂ Y₂ : V.Obj} (a : V.Hom X₁ Y₁) (b : V.Hom X₂ Y₂) :
    V.tensorHom a b = V.comp (V.tensorHom (V.id _) b) (V.tensorHom a (V.id _)) := by
  rw [← V.tensor_comp, V.id_comp, V.comp_id]

theorem tensor_comp_left' {X₁ Y₁ Z₁ X₂ Y₂ : V.Obj} (g : V.Hom Y₁ Z₁) (f : V.Hom X₁ Y₁)
    (h : V.Hom X₂ Y₂) :
    V.tensorHom (V.comp g f) h = V.comp (V.tensorHom g (V.id _)) (V.tensorHom f h) := by
  rw [← V.tensor_comp, V.id_comp]

end H

section E
variable {V : VBase} {C : SmallCat} (E : GradedVFibration V C)

theorem cart_Psi {c d : C.Obj} (f : C.Hom c d) (u v : E.FiberOb d) :
    V.comp (E.cartIso f (E.pb f u) v).hom (Psi E f u v) =
      V.comp (eT E (C.id_comp f) _ v) (V.comp (E.comp (C.id d) f (E.pb f u) u v)
        (V.comp (V.tensorHom (V.id _) (V.comp (E.cartIso f (E.pb f u) u).hom
          (E.id c (E.pb f u)))) (V.runitInv _))) := by
  unfold Psi
  rw [ndrec_eT, ← V.comp_assoc, (E.cartIso f (E.pb f u) v).hom_inv, V.id_comp]
  simp only [V.comp_assoc]

theorem cc {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b)
    (x : E.FiberOb a) (y : E.FiberOb b) (z : E.FiberOb c) :
    V.comp (E.comp g f x y z) (V.tensorHom (E.cartIso g y z).hom (E.cartIso f x y).hom) =
      V.comp (E.cartIso (C.comp g f) x z).hom
        (V.comp (eqH V (congrArg (E.hom (C.id a) x) (E.pb_comp g f z).symm))
          (V.comp (V.comp (eT E (C.id_comp (C.id a)) x (E.pb f (E.pb g z)))
              (E.comp (C.id a) (C.id a) x (E.pb f y) (E.pb f (E.pb g z))))
            (V.tensorHom (Psi E f y (E.pb g z)) (V.id _)))) := by
  rw [E.cartIso_comp, ndrec_tgt V (fun w => E.hom (C.id a) x w), ndrec_eT]
  rfl

theorem cart_id_eq (c : C.Obj) (x y : E.FiberOb c) :
    (E.cartIso (C.id c) x y).hom = eqH V (congrArg (E.hom (C.id c) x) (E.pb_id c y)) := by
  rw [E.cartIso_id, ndrec_src V (fun z => E.hom (C.id c) x z), V.id_comp]

theorem cart_k_nat {c d : C.Obj} {k k' : C.Hom c d} (e : k = k') (x : E.FiberOb c)
    (y : E.FiberOb d) :
    (E.cartIso k x y).hom = V.comp (eT E e.symm x y) (V.comp (E.cartIso k' x y).hom
      (eqH V (congrArg (fun h => E.hom (C.id c) x (E.pb h y)) e))) := by
  subst e; rw [eT_rfl, eqH_self, V.id_comp, V.comp_id]

theorem Psi_nat_v {c d : C.Obj} (f : C.Hom c d) (u : E.FiberOb d) {v v' : E.FiberOb d}
    (e : v = v') :
    V.comp (Psi E f u v') (eqH V (congrArg (E.hom (C.id d) u) e)) =
      V.comp (eqH V (congrArg (fun t => E.hom (C.id c) (E.pb f u) (E.pb f t)) e)) (Psi E f u v) := by
  subst e; rw [eqH_self, eqH_self, V.comp_id, V.id_comp]

theorem comp_assoc_eT {a b c d : C.Obj} (h : C.Hom c d) (g : C.Hom b c) (f : C.Hom a b)
    (w : E.FiberOb a) (x : E.FiberOb b) (y : E.FiberOb c) (z : E.FiberOb d) :
    V.comp (E.comp (C.comp h g) f w x z) (V.tensorHom (E.comp h g x y z) (V.id _)) =
      V.comp (eT E (C.comp_assoc h g f).symm w z)
        (V.comp (V.comp (E.comp h (C.comp g f) w y z)
          (V.tensorHom (V.id _) (E.comp g f w x y))) (V.assoc _ _ _)) := by
  rw [E.comp_assoc, ndrec_eT, ← V.comp_assoc, eT_trans, eT_rfl, V.id_comp]

theorem eT_trans' {a b : C.Obj} {k k' k'' : C.Hom a b} (e : k = k') (e' : k' = k'')
    (x : E.FiberOb a) (y : E.FiberOb b) {A : V.Obj} (h : V.Hom A _) :
    V.comp (eT E e' x y) (V.comp (eT E e x y) h) = V.comp (eT E (e.trans e') x y) h := by
  rw [← V.comp_assoc, eT_trans]

theorem comp_nat_z {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) (x : E.FiberOb a)
    (y : E.FiberOb b) {z z' : E.FiberOb c} (e : z = z') (p : E.hom g y z = E.hom g y z') :
    V.comp (E.comp g f x y z') (V.tensorHom (eqH V p) (V.id _)) =
      V.comp (eqH V (congrArg (E.hom (C.comp g f) x) e)) (E.comp g f x y z) := by
  subst e; rw [eqH_self, eqH_self, V.tensor_id, V.comp_id, V.id_comp]

theorem cart_Psi' {c d : C.Obj} (f : C.Hom c d) (u v : E.FiberOb d) :
    V.comp (E.comp (C.id d) f (E.pb f u) u v)
        (V.comp (V.tensorHom (V.id _) (V.comp (E.cartIso f (E.pb f u) u).hom
          (E.id c (E.pb f u)))) (V.runitInv _)) =
      V.comp (eT E (C.id_comp f).symm _ v)
        (V.comp (E.cartIso f (E.pb f u) v).hom (Psi E f u v)) := by
  rw [cart_Psi, eT_trans', eT_rfl, V.id_comp]

theorem cc_id {c d : C.Obj} (f : C.Hom c d) (x : E.FiberOb c) (v w : E.FiberOb d) :
    V.comp (E.comp (C.id d) f x v w) (V.tensorHom (V.id _) (E.cartIso f x v).hom) =
      V.comp (eT E (C.id_comp f).symm x w) (V.comp (E.cartIso f x w).hom
        (V.comp (V.comp (eT E (C.id_comp (C.id c)) x (E.pb f w))
          (E.comp (C.id c) (C.id c) x (E.pb f v) (E.pb f w)))
          (V.tensorHom (Psi E f v w) (V.id _)))) := by
  have h := cc E (C.id d) f x v w
  rw [cart_id_eq, cart_k_nat E (C.id_comp f)] at h
  have e1 : V.tensorHom (V.id (E.hom (C.id d) v w)) (E.cartIso f x v).hom =
      V.comp (V.tensorHom (eqH V (congrArg (E.hom (C.id d) v) (E.pb_id d w)))
        (E.cartIso f x v).hom)
        (V.tensorHom (eqH V (congrArg (E.hom (C.id d) v) (E.pb_id d w)).symm) (V.id _)) := by
    rw [← V.tensor_comp, eqH_trans, V.comp_id]; rfl
  rw [e1, ← V.comp_assoc, h]
  simp only [V.comp_assoc]
  rw [← V.tensor_comp, V.comp_id, Psi_nat_v E f v (E.pb_id d w).symm, tensor_comp_left,
    ← V.comp_assoc (E.comp _ _ _ _ _),
    comp_nat_z E _ _ _ _ (congrArg (E.pb f) (E.pb_id d w).symm)]
  unfold eT
  simp only [V.comp_assoc]
  rw [eqH_trans_assoc, eqH_trans_assoc, eqH_trans_assoc]

theorem Psi_comp {c d : C.Obj} (f : C.Hom c d) (u v w : E.FiberOb d) :
    V.comp (Psi E f u w) (V.comp (eT E (C.id_comp (C.id d)) u w)
        (E.comp (C.id d) (C.id d) u v w)) =
      V.comp (V.comp (eT E (C.id_comp (C.id c)) (E.pb f u) (E.pb f w))
          (E.comp (C.id c) (C.id c) (E.pb f u) (E.pb f v) (E.pb f w)))
        (V.tensorHom (Psi E f v w) (Psi E f u v)) := by
  apply iso_cancel (E.cartIso f (E.pb f u) w)
  rw [← V.comp_assoc (E.cartIso f (E.pb f u) w).hom, cart_Psi]
  simp only [V.comp_assoc]
  rw [runitInv_nat, ← V.comp_assoc (V.tensorHom (V.id _) _), ← tensor_swap, tensor_comp_left,
    V.comp_assoc]
  simp only [V.comp_assoc]
  rw [← V.comp_assoc (E.comp (C.id d) f _ _ _), comp_nat_left, V.comp_assoc,
    ← V.comp_assoc (E.comp _ f _ _ _), comp_assoc_eT]
  simp only [V.comp_assoc]
  rw [← V.tensor_id, ← V.comp_assoc (V.assoc _ _ _), ← V.assoc_nat, V.comp_assoc,
    assoc_runitInv]
  rw [← V.tensor_comp, V.id_comp, ← V.tensor_comp, V.id_comp, cart_Psi', tensor_comp_right, ← V.comp_assoc (E.comp _ _ _ _ _),
    comp_nat_right, eT_trans', eT_trans', V.comp_assoc, tensor_comp_right,
    ← V.comp_assoc (E.comp _ _ _ _ _), cc_id]
  simp only [V.comp_assoc]
  rw [eT_trans', eT_trans', eT_rfl, V.id_comp, ← V.tensor_comp, V.comp_id, V.id_comp]

theorem fib_runit (c : C.Obj) (x z : E.FiberOb c) :
    V.comp (eT E (C.id_comp (C.id c)) x z) (V.comp (E.comp (C.id c) (C.id c) x x z)
      (V.comp (V.tensorHom (V.id _) (E.id c x)) (V.runitInv _))) = V.id _ := by
  rw [← V.comp_assoc (E.comp _ _ _ _ _), E.comp_id, ndrec_eT, V.comp_assoc, V.runit_inv_hom,
    V.comp_id, eT_trans, eT_rfl]

theorem fib_runit' (c : C.Obj) (x z : E.FiberOb c) {A : V.Obj}
    (h : V.Hom A (E.hom (C.id c) x z)) :
    V.comp (eT E (C.id_comp (C.id c)) x z) (V.comp (E.comp (C.id c) (C.id c) x x z)
      (V.comp (V.tensorHom (V.id _) (E.id c x)) (V.comp (V.runitInv _) h))) = h := by
  rw [← V.comp_assoc (V.tensorHom _ _), ← V.comp_assoc (E.comp _ _ _ _ _),
    ← V.comp_assoc (eT _ _ _ _), fib_runit, V.id_comp]

theorem A1 {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) (Y : E.FiberOb b) (Z : E.FiberOb c)
    {A : V.Obj} (k : V.Hom A (E.hom (C.id b) Y (E.pb g Z))) :
    V.comp (E.comp g f (E.pb f Y) Y Z) (V.comp (V.tensorHom (V.comp (E.cartIso g Y Z).hom k)
        (V.comp (E.cartIso f (E.pb f Y) Y).hom (E.id a (E.pb f Y)))) (V.runitInv A)) =
      V.comp (E.cartIso (C.comp g f) (E.pb f Y) Z).hom
        (V.comp (eqH V (congrArg (E.hom (C.id a) (E.pb f Y)) (E.pb_comp g f Z).symm))
          (V.comp (Psi E f Y (E.pb g Z)) k)) := by
  rw [V.tensor_comp, ← V.comp_assoc (E.comp _ _ _ _ _), ← V.comp_assoc (E.comp _ _ _ _ _),
    cc]
  simp only [V.comp_assoc]
  rw [← V.comp_assoc (V.tensorHom (Psi E f Y (E.pb g Z)) _), ← V.tensor_comp, V.id_comp,
    tensor_split2, V.comp_assoc, ← runitInv_nat]
  rw [fib_runit']

theorem stepA {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) (u v : E.FiberOb c) :
    V.comp (E.cartIso (C.comp g f) (E.pb f (E.pb g u)) v).hom
      (V.comp (eqH V (congrArg (E.hom (C.id a) (E.pb f (E.pb g u))) (E.pb_comp g f v).symm))
        (V.comp (Psi E f (E.pb g u) (E.pb g v)) (Psi E g u v))) =
    V.comp (eT E (C.id_comp (C.comp g f)) (E.pb f (E.pb g u)) v)
      (V.comp (E.comp (C.id c) (C.comp g f) (E.pb f (E.pb g u)) u v)
        (V.comp (V.tensorHom (V.id _) (V.comp (E.cartIso (C.comp g f) (E.pb f (E.pb g u)) u).hom
          (V.comp (eqH V (congrArg (E.hom (C.id a) (E.pb f (E.pb g u))) (E.pb_comp g f u).symm))
            (E.id a (E.pb f (E.pb g u)))))) (V.runitInv _))) := by
  rw [← A1 E g f (E.pb g u) v, cart_Psi, tensor_comp_left', V.comp_assoc,
    ← V.comp_assoc (E.comp g f _ _ _), comp_nat_left, tensor_comp_left']
  simp only [V.comp_assoc]
  rw [← V.comp_assoc (E.comp (C.comp (C.id c) g) f _ _ _), comp_assoc_eT, tensor_comp_left]
  simp only [V.comp_assoc]
  rw [← V.comp_assoc (V.assoc _ _ _), ← V.assoc_nat, V.comp_assoc,
    ← runitInv_nat,
    ← V.comp_assoc (V.assoc _ _ _), assoc_runitInv]
  rw [← V.comp_assoc (V.tensorHom (V.id _) (V.tensorHom _ _)), ← V.tensor_comp, V.id_comp,
    ← V.comp_assoc (V.tensorHom (V.id _) (E.comp g f _ _ _)), ← V.tensor_comp, V.id_comp,
    A1, Psi_id]
  simp only [← V.comp_assoc]
  rw [eT_trans]

theorem stepB {a c : C.Obj} (k : C.Hom a c) (u v : E.FiberOb c) (X : E.FiberOb a)
    (e : E.pb k u = X) (W : E.FiberOb a)
    (pW : E.hom (C.id a) X W = E.hom (C.id a) X (E.pb k v))
    (p : E.hom (C.id a) X X = E.hom (C.id a) X (E.pb k u))
    (T : V.Hom (E.hom (C.id c) u v) (E.hom (C.id a) X W))
    (H : V.comp (E.cartIso k X v).hom (V.comp (eqH V pW) T) =
      V.comp (eT E (C.id_comp k) X v) (V.comp (E.comp (C.id c) k X u v)
        (V.comp (V.tensorHom (V.id _) (V.comp (E.cartIso k X u).hom
          (V.comp (eqH V p) (E.id a X)))) (V.runitInv _))))
    (r : E.hom (C.id a) X W = E.hom (C.id a) (E.pb k u) (E.pb k v)) :
    Psi E k u v = V.comp (eqH V r) T := by
  subst e
  rw [eqH_self, V.id_comp] at H
  apply iso_cancel (E.cartIso k (E.pb k u) v)
  rw [cart_Psi, ← H]

theorem idf_gen (c : C.Obj) (u v x' : E.FiberOb c) (e : x' = u)
    (p1 : E.hom (C.id c) x' x' = E.hom (C.id c) x' u)
    (p3 : E.hom (C.id c) u v = E.hom (C.id c) x' v) :
    V.comp (eT E (C.id_comp (C.id c)) x' v) (V.comp (E.comp (C.id c) (C.id c) x' u v)
      (V.comp (V.tensorHom (V.id _) (V.comp (eqH V p1) (E.id c x'))) (V.runitInv _))) =
      eqH V p3 := by
  subst e
  rw [eqH_self, V.id_comp, fib_runit, eqH_self]

theorem Psi_idc (c : C.Obj) (u v : E.FiberOb c)
    (p : E.hom (C.id c) u v = E.hom (C.id c) (E.pb (C.id c) u) (E.pb (C.id c) v)) :
    Psi E (C.id c) u v = V.comp (eqH V p) (V.id _) := by
  apply iso_cancel (E.cartIso (C.id c) (E.pb (C.id c) u) v)
  rw [cart_Psi, cart_id_eq, cart_id_eq, V.comp_id, eqH_trans]
  exact idf_gen E c u v _ (E.pb_id c u) _ _

def unG : IndexedVCat V C where
  fiber c := fibCat E c
  reindex f :=
    { obj := E.pb f
      map := Psi E f
      map_id := Psi_id E f
      map_comp := fun u v w => Psi_comp E f u v w }
  reindex_id c := by
    apply vfun_ext _ _ (E.pb_id c)
    intro u v
    exact Psi_idc E c u v _
  reindex_comp g f := by
    apply vfun_ext _ _ (E.pb_comp g f)
    intro u v
    exact stepB E (C.comp g f) u v _ (E.pb_comp g f u) _ _ _ _ (stepA E g f u v) _

theorem R2_id (c : C.Obj) (x : E.FiberOb c) :
    V.comp (E.cartIso (C.id c) x x).hom ((groth (unG E)).id c x) = E.id c x := by
  show V.comp _ (V.comp (eqH V (congrArg (E.hom (C.id c) x) (E.pb_id c x).symm)) (E.id c x)) =
    E.id c x
  rw [cart_id_eq, ← V.comp_assoc, eqH_trans]
  exact V.id_comp _

theorem R2_comp {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b)
    (x : E.FiberOb a) (y : E.FiberOb b) (z : E.FiberOb c) :
    V.comp (E.comp g f x y z) (V.tensorHom (E.cartIso g y z).hom (E.cartIso f x y).hom) =
      V.comp (E.cartIso (C.comp g f) x z).hom ((groth (unG E)).comp g f x y z) := by
  rw [cc]
  rfl

def isoR2 : GradedVFibIso (groth (unG E)) E where
  obEq := rfl
  homIso f x y := E.cartIso f x y
  homIso_id c x := R2_id E c x
  homIso_comp g f x y z := R2_comp E g f x y z

end E

section R1
variable {V : VBase} {C : SmallCat}

theorem idx_eq (I J : IndexedVCat V C) (hfib : ∀ c, I.fiber c = J.fiber c)
    (hre : ∀ (c d : C.Obj) (f : C.Hom c d), HEq (I.reindex f) (J.reindex f)) : I = J := by
  cases I with
  | mk fib re _ _ =>
  cases J with
  | mk fib' re' _ _ =>
  dsimp only at hfib hre
  obtain rfl : fib = fib' := funext hfib
  obtain rfl : @re = @re' := by
    funext c d f
    exact eq_of_heq (hre c d f)
  rfl

theorem vcat_eq (K K' : VCat V) (hOb : K'.Ob = K.Ob)
    (hh : ∀ x y, K'.hom x y = K.hom (cast hOb x) (cast hOb y))
    (hid : ∀ x, V.comp (eqH V (hh x x)) (K'.id x) = K.id (cast hOb x))
    (hcomp : ∀ x y z, V.comp (eqH V (hh x z)) (K'.comp x y z) =
      V.comp (K.comp (cast hOb x) (cast hOb y) (cast hOb z))
        (V.tensorHom (eqH V (hh y z)) (eqH V (hh x y)))) : K' = K := by
  cases K with
  | mk Ob hom id comp _ _ _ =>
  cases K' with
  | mk Ob' hom' id' comp' _ _ _ =>
  dsimp only at hOb hh hid hcomp
  subst hOb
  simp only [cast_eq] at hh hid hcomp
  obtain rfl : hom' = hom := funext fun x => funext fun y => hh x y
  simp only [eqH_self, V.id_comp, V.tensor_id, V.comp_id] at hid hcomp
  obtain rfl : id' = id := funext hid
  obtain rfl : comp' = comp := funext fun x => funext fun y => funext fun z => hcomp x y z
  rfl

theorem vfun_heq {K K' L L' : VCat V} (eK : K' = K) (eL : L' = L) (hK : K'.Ob = K.Ob)
    (hL : L'.Ob = L.Ob) (hhK : ∀ x y, K'.hom x y = K.hom (cast hK x) (cast hK y))
    (hhL : ∀ x y, L'.hom x y = L.hom (cast hL x) (cast hL y))
    (P : VFunctor K' L') (Q : VFunctor K L) (hobj : ∀ x, cast hL (P.obj x) = Q.obj (cast hK x))
    (hmap : ∀ x y, V.comp (eqH V (hhL _ _)) (P.map x y) =
      V.comp (eqH V (congrArg₂ L.hom (hobj x) (hobj y)).symm)
        (V.comp (Q.map _ _) (eqH V (hhK x y)))) : HEq P Q := by
  subst eK eL
  simp only [cast_eq] at hhK hhL hobj hmap
  apply heq_of_eq
  apply vfun_ext P Q hobj
  intro x y
  have h := hmap x y
  rw [eqH_self, eqH_self, V.id_comp, V.comp_id] at h
  exact h

theorem hcomp_gen (K : VCat V) (P Q : VFunctor K K) (hP : P = VFunctor.id K)
    (hQ : Q = VFunctor.id K) (x y z : K.Ob)
    (E3 : K.hom x (P.obj z) = K.hom x z) (E1 : K.hom x (Q.obj z) = K.hom x (P.obj z))
    (e2 : P.obj (P.obj z) = Q.obj z)
    (E4 : K.hom y (P.obj z) = K.hom y z) (E5 : K.hom x (P.obj y) = K.hom x y) :
    V.comp (eqH V E3) (V.comp (eqH V E1) (V.comp (eqH V (congrArg (K.hom x) e2))
      (V.comp (K.comp x (P.obj y) (P.obj (P.obj z)))
        (V.tensorHom (P.map y (P.obj z)) (V.id _))))) =
    V.comp (K.comp x y z) (V.tensorHom (eqH V E4) (eqH V E5)) := by
  subst hP hQ
  unfold VFunctor.id at *
  dsimp only at *
  simp only [eqH_self, V.id_comp, V.comp_id, V.tensor_id]

theorem fib_id (F : IndexedVCat V C) (c : C.Obj) (x : (F.fiber c).Ob)
    (p : (F.fiber c).hom x ((F.reindex (C.id c)).obj x) = (F.fiber c).hom x x) :
    V.comp (eqH V p) (sigmaId F c x) = (F.fiber c).id x := by
  unfold sigmaId
  rw [← V.comp_assoc, eqH_trans]
  exact V.id_comp _

theorem fib_comp (F : IndexedVCat V C) (c : C.Obj) (x y z : (F.fiber c).Ob)
    (p1 : (F.fiber c).hom x ((F.reindex (C.id c)).obj z) = (F.fiber c).hom x z)
    (p2 : (F.fiber c).hom y ((F.reindex (C.id c)).obj z) = (F.fiber c).hom y z)
    (p3 : (F.fiber c).hom x ((F.reindex (C.id c)).obj y) = (F.fiber c).hom x y) :
    V.comp (eqH V p1) (V.comp (eT (groth F) (C.id_comp (C.id c)) x z)
      (Phi F x y z (C.id c) (C.id c))) =
    V.comp ((F.fiber c).comp x y z) (V.tensorHom (eqH V p2) (eqH V p3)) := by
  unfold Phi eT
  exact hcomp_gen (F.fiber c) (F.reindex (C.id c)) (F.reindex (C.comp (C.id c) (C.id c)))
    (F.reindex_id c) (by rw [C.id_comp]; exact F.reindex_id c) x y z p1 _
    (hRcomp F (C.id c) (C.id c) z).symm p2 p3

theorem fib_eq (F : IndexedVCat V C) (c : C.Obj) : fibCat (groth F) c = F.fiber c :=
  vcat_eq (F.fiber c) (fibCat (groth F) c) rfl
    (fun x y => congrArg ((F.fiber c).hom x) (hRid F c y))
    (fun x => fib_id F c x _) (fun x y z => fib_comp F c x y z _ _ _)

theorem r1_gen {Ka Kb : VCat V} (Rf Q : VFunctor Kb Ka) (hQ : Q = Rf) (Pa : VFunctor Ka Ka)
    (hPa : Pa = VFunctor.id Ka) (Pb : VFunctor Kb Kb) (hPb : Pb = VFunctor.id Kb) (u v : Kb.Ob)
    (I1 : Ka.hom (Rf.obj u) (Rf.obj v) = Ka.hom (Rf.obj u) (Pa.obj (Rf.obj v)))
    (I2 : Ka.hom (Rf.obj u) (Q.obj v) = Ka.hom (Rf.obj u) (Rf.obj v))
    (e3 : Rf.obj (Pb.obj v) = Q.obj v)
    (I4 : Ka.hom (Rf.obj u) (Pa.obj (Rf.obj u)) = Ka.hom (Rf.obj u) (Rf.obj u))
    (I5 : Ka.hom (Rf.obj u) (Rf.obj u) = Ka.hom (Rf.obj u) (Pa.obj (Rf.obj u)))
    (HL : Ka.hom (Rf.obj u) (Pa.obj (Rf.obj v)) = Ka.hom (Rf.obj u) (Rf.obj v))
    (HM : Ka.hom (Rf.obj u) (Rf.obj v) = Ka.hom (Rf.obj u) (Rf.obj v))
    (HK : Kb.hom u (Pb.obj v) = Kb.hom u v) :
    V.comp (eqH V HL) (V.comp (eqH V I1)
      (V.comp (V.comp (eqH V I2) (V.comp (eqH V (congrArg (Ka.hom (Rf.obj u)) e3))
          (V.comp (Ka.comp (Rf.obj u) (Rf.obj u) (Rf.obj (Pb.obj v)))
            (V.tensorHom (Rf.map u (Pb.obj v)) (V.id _)))))
        (V.comp (V.tensorHom (V.id _) (V.comp (eqH V I4) (V.comp (eqH V I5) (Ka.id (Rf.obj u)))))
          (V.runitInv _)))) =
    V.comp (eqH V HM) (V.comp (Rf.map u v) (eqH V HK)) := by
  subst hQ hPa hPb
  unfold VFunctor.id at *
  dsimp only at *
  simp only [eqH_self, V.id_comp, V.comp_id]
  exact cart_alg _ u v

theorem r1map (F : IndexedVCat V C) {c d : C.Obj} (f : C.Hom c d) (u v : (F.fiber d).Ob)
    (HL : (F.fiber c).hom ((F.reindex f).obj u) ((F.reindex (C.id c)).obj ((F.reindex f).obj v)) =
      (F.fiber c).hom ((F.reindex f).obj u) ((F.reindex f).obj v))
    (HM : (F.fiber c).hom ((F.reindex f).obj u) ((F.reindex f).obj v) =
      (F.fiber c).hom ((F.reindex f).obj u) ((F.reindex f).obj v))
    (HK : (F.fiber d).hom u ((F.reindex (C.id d)).obj v) = (F.fiber d).hom u v) :
    V.comp (eqH V HL) (Psi (groth F) f u v) =
      V.comp (eqH V HM) (V.comp ((F.reindex f).map u v) (eqH V HK)) := by
  unfold Psi
  erw [ndrec_eT]
  unfold eT groth
  dsimp only
  unfold Phi sigmaId cartI
  dsimp only
  exact r1_gen (F.reindex f) (F.reindex (C.comp (C.id d) f)) (by rw [C.id_comp])
    (F.reindex (C.id c)) (F.reindex_id c) (F.reindex (C.id d)) (F.reindex_id d) u v
    _ _ (hRcomp F (C.id d) f v).symm _ _ HL HM HK

theorem R1 (F : IndexedVCat V C) : unG (groth F) = F := by
  apply idx_eq
  · intro c
    exact fib_eq F c
  · intro c d f
    exact vfun_heq (fib_eq F d) (fib_eq F c) rfl rfl
      (fun x y => congrArg ((F.fiber d).hom x) (hRid F d y))
      (fun x y => congrArg ((F.fiber c).hom x) (hRid F c y)) _ _ (fun _ => rfl)
      (fun u v => r1map F f u v _ _ _)

end R1

theorem part1 : ∀ (V : VBase) (C : SmallCat),
      ∃ (grothV : IndexedVCat V C → GradedVFibration V C)
        (unGrothV : GradedVFibration V C → IndexedVCat V C),
        (∀ F : IndexedVCat V C, unGrothV (grothV F) = F) ∧
        (∀ E : GradedVFibration V C, Nonempty (GradedVFibIso (grothV (unGrothV E)) E)) :=
  fun _ _ => ⟨groth, unG, R1, fun E => ⟨isoR2 E⟩⟩

end OMA.X273w1A

theorem OMA.solution : type_of% @OMA.S_mo_515429.main :=
  ⟨OMA.X273w1A.part1, OMA.X271w3B.part2, OMA.X267w3B.part3⟩
