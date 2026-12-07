import OMAStatements.S_mo_49333
import Mathlib

namespace W298

open TensorProduct Algebra.TensorProduct

abbrev G := ZMod 3
def H : Type := G → ℚ
noncomputable instance : CommRing H := Pi.commRing
noncomputable instance : Algebra ℚ H := Pi.algebra G (fun _ => ℚ)

noncomputable def ev1 (a : G) : H →ₐ[ℚ] ℚ := Pi.evalAlgHom ℚ (fun _ : G => ℚ) a
noncomputable def ev2 (p : G × G) : H ⊗[ℚ] H →ₐ[ℚ] ℚ := productMap (ev1 p.1) (ev1 p.2)
noncomputable def ev3 (p : (G × G) × G) : (H ⊗[ℚ] H) ⊗[ℚ] H →ₐ[ℚ] ℚ :=
  productMap (ev2 p.1) (ev1 p.2)
noncomputable def ev4 (p : ((G × G) × G) × G) : ((H ⊗[ℚ] H) ⊗[ℚ] H) ⊗[ℚ] H →ₐ[ℚ] ℚ :=
  productMap (ev3 p.1) (ev1 p.2)

@[simp] lemma ev2_tmul (p : G × G) (x y : H) : ev2 p (x ⊗ₜ y) = ev1 p.1 x * ev1 p.2 y := rfl
@[simp] lemma ev3_tmul (p : (G × G) × G) x (y : H) :
    ev3 p (x ⊗ₜ y) = ev2 p.1 x * ev1 p.2 y := rfl
@[simp] lemma ev4_tmul (p : ((G × G) × G) × G) x (y : H) :
    ev4 p (x ⊗ₜ y) = ev3 p.1 x * ev1 p.2 y := rfl

noncomputable def b1 : Module.Basis G ℚ H := Pi.basisFun ℚ G

lemma he1 (i : G) (x : H) : ev1 i x = b1.repr x i := rfl

lemma key {A ι : Type} [Ring A] [Algebra ℚ A] (b : Module.Basis ι ℚ A) (e : ι → A →ₐ[ℚ] ℚ)
    (he : ∀ i x, e i x = b.repr x i) (p : ι × G) (x : A ⊗[ℚ] H) :
    productMap (e p.1) (ev1 p.2) x = (b.tensorProduct b1).repr x p := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul y f =>
    obtain ⟨i, c⟩ := p
    simp [he, ← he1, mul_comm]
  | add x y hx hy => simp [hx, hy]

lemma he2 (i : G × G) x : ev2 i x = (b1.tensorProduct b1).repr x i := key b1 ev1 he1 i x
lemma he3 (i : (G × G) × G) x : ev3 i x = ((b1.tensorProduct b1).tensorProduct b1).repr x i :=
  key _ ev2 he2 i x
lemma he4 (i : ((G × G) × G) × G) x :
    ev4 i x = (((b1.tensorProduct b1).tensorProduct b1).tensorProduct b1).repr x i :=
  key _ ev3 he3 i x

noncomputable def mkE {A ι : Type} [Ring A] [Algebra ℚ A] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ A) (e : ι → A →ₐ[ℚ] ℚ)
    (he : ∀ i x, e i x = b.repr x i) : A ≃ₐ[ℚ] (ι → ℚ) :=
  AlgEquiv.ofBijective (AlgHom.pi e)
    ⟨fun x y h => b.ext_elem fun i => by
        have := congrFun h i
        simpa [he] using this,
     fun φ => ⟨b.equivFun.symm φ, funext fun i => by
        rw [AlgHom.pi_apply, he, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]⟩⟩

lemma mkE_apply {A ι : Type} [Ring A] [Algebra ℚ A] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ A) (e : ι → A →ₐ[ℚ] ℚ)
    (he : ∀ i x, e i x = b.repr x i) (φ : ι → ℚ) (i : ι) : e i ((mkE b e he).symm φ) = φ i := by
  have := congrFun ((mkE b e he).apply_symm_apply φ) i
  rw [← this]; rfl

lemma ext2 {x y : H ⊗[ℚ] H} (h : ∀ i, ev2 i x = ev2 i y) : x = y :=
  (b1.tensorProduct b1).ext_elem fun i => by rw [← he2, ← he2, h]
lemma ext3 {x y : (H ⊗[ℚ] H) ⊗[ℚ] H} (h : ∀ i, ev3 i x = ev3 i y) : x = y :=
  ((b1.tensorProduct b1).tensorProduct b1).ext_elem fun i => by rw [← he3, ← he3, h]
lemma ext4 {x y : ((H ⊗[ℚ] H) ⊗[ℚ] H) ⊗[ℚ] H} (h : ∀ i, ev4 i x = ev4 i y) : x = y :=
  (((b1.tensorProduct b1).tensorProduct b1).tensorProduct b1).ext_elem fun i => by
    rw [← he4, ← he4, h]
lemma ext1 {x y : H} (h : ∀ i, ev1 i x = ev1 i y) : x = y := b1.ext_elem fun i => h i

noncomputable def addPull : H →ₐ[ℚ] (G × G → ℚ) where
  toFun f p := f (p.1 + p.2)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

noncomputable def negPull : H →ₐ[ℚ] H where
  toFun f p := f (-p)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

noncomputable def E2 : (H ⊗[ℚ] H) ≃ₐ[ℚ] (G × G → ℚ) := mkE (b1.tensorProduct b1) ev2 he2
noncomputable def E3 : ((H ⊗[ℚ] H) ⊗[ℚ] H) ≃ₐ[ℚ] ((G × G) × G → ℚ) := mkE ((b1.tensorProduct b1).tensorProduct b1) ev3 he3

noncomputable def Δ : H →ₐ[ℚ] H ⊗[ℚ] H := E2.symm.toAlgHom.comp addPull

@[simp] lemma ev2_Δ (p : G × G) (f : H) : ev2 p (Δ f) = ev1 (p.1 + p.2) f := by
  show ev2 p ((mkE _ _ he2).symm (addPull f)) = _
  rw [mkE_apply]; rfl

noncomputable def S : H →ₐ[ℚ] Hᵐᵒᵖ := (AlgEquiv.toOpposite ℚ H).toAlgHom.comp negPull

@[simp] lemma unop_S (f : H) (c : G) : ev1 c (MulOpposite.unop (S f)) = ev1 (-c) f := rfl

noncomputable def ε : H →ₐ[ℚ] ℚ := ev1 0

def kk (p : (G × G) × G) : ℤ :=
  if p = ((1, 1), 2) ∨ p = ((2, 2), 1) then -1 else
  if p = ((1, 2), 2) ∨ p = ((2, 1), 1) then 1 else 0

noncomputable def φ (p : (G × G) × G) : ℚ := (2 : ℚ) ^ (kk p)

lemma φ_ne (p) : φ p ≠ 0 := by unfold φ; positivity

noncomputable def Φ0 : (H ⊗[ℚ] H) ⊗[ℚ] H := E3.symm φ
noncomputable def Ψ0 : (H ⊗[ℚ] H) ⊗[ℚ] H := E3.symm (fun p => (φ p)⁻¹)

@[simp] lemma ev3_Φ0 p : ev3 p Φ0 = φ p := mkE_apply _ _ he3 _ _
@[simp] lemma ev3_Ψ0 p : ev3 p Ψ0 = (φ p)⁻¹ := mkE_apply _ _ he3 (fun p => (φ p)⁻¹) _

noncomputable def Φu : ((H ⊗[ℚ] H) ⊗[ℚ] H)ˣ where
  val := Φ0
  inv := Ψ0
  val_inv := ext3 fun i => by rw [map_mul, ev3_Φ0, ev3_Ψ0, map_one, mul_inv_cancel₀ (φ_ne i)]
  inv_val := ext3 fun i => by rw [map_mul, ev3_Φ0, ev3_Ψ0, map_one, inv_mul_cancel₀ (φ_ne i)]

end W298

namespace W298
open TensorProduct Algebra.TensorProduct OMA.S_mo_49333

lemma L2 (f g : H ⊗[ℚ] H →ₗ[ℚ] ℚ) (h : ∀ a b, f (a ⊗ₜ b) = g (a ⊗ₜ b)) x : f x = g x :=
  LinearMap.congr_fun (TensorProduct.ext' h) x
lemma L3 (f g : (H ⊗[ℚ] H) ⊗[ℚ] H →ₗ[ℚ] ℚ)
    (h : ∀ a b c, f (a ⊗ₜ b ⊗ₜ c) = g (a ⊗ₜ b ⊗ₜ c)) x : f x = g x :=
  LinearMap.congr_fun (TensorProduct.ext_threefold h) x
lemma L4 (f g : ((H ⊗[ℚ] H) ⊗[ℚ] H) ⊗[ℚ] H →ₗ[ℚ] ℚ)
    (h : ∀ a b c d, f (a ⊗ₜ b ⊗ₜ c ⊗ₜ d) = g (a ⊗ₜ b ⊗ₜ c ⊗ₜ d)) x : f x = g x :=
  LinearMap.congr_fun (TensorProduct.ext_fourfold h) x

lemma ev3_assocA (p : (G × G) × G) (a : H) (y : H ⊗[ℚ] H) :
    ev3 p ((TensorProduct.AlgebraTensorModule.assoc ℚ ℚ ℚ H H H).symm (a ⊗ₜ y)) =
      ev1 p.1.1 a * ev2 (p.1.2, p.2) y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy, mul_add]

lemma ev4_assocB (p : ((G × G) × G) × G) (u : H ⊗[ℚ] H) (y : H ⊗[ℚ] H) :
    ev4 p ((TensorProduct.AlgebraTensorModule.assoc ℚ ℚ ℚ (H ⊗[ℚ] H) H H).symm (u ⊗ₜ y)) =
      ev2 p.1.1 u * ev2 (p.1.2, p.2) y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy, mul_add]

lemma ev3_p312 p x : ev3 p (perm312 ℚ H x) = ev3 ((p.2, p.1.1), p.1.2) x :=
  L3 ((ev3 p).toLinearMap ∘ₗ (perm312 ℚ H).toLinearMap) (ev3 _).toLinearMap
    (fun a b c => by simp [perm312, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring) x
lemma ev3_p132 p x : ev3 p (perm132 ℚ H x) = ev3 ((p.1.1, p.2), p.1.2) x :=
  L3 ((ev3 p).toLinearMap ∘ₗ (perm132 ℚ H).toLinearMap) (ev3 _).toLinearMap
    (fun a b c => by simp [perm132, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring) x
lemma ev3_p231 p x : ev3 p (perm231 ℚ H x) = ev3 ((p.1.2, p.2), p.1.1) x :=
  L3 ((ev3 p).toLinearMap ∘ₗ (perm231 ℚ H).toLinearMap) (ev3 _).toLinearMap
    (fun a b c => by simp [perm231, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring) x
lemma ev3_p213 p x : ev3 p (perm213 ℚ H x) = ev3 ((p.1.2, p.1.1), p.2) x :=
  L3 ((ev3 p).toLinearMap ∘ₗ (perm213 ℚ H).toLinearMap) (ev3 _).toLinearMap
    (fun a b c => by simp [perm213, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring) x

lemma ev2_idEpsId (p : G × G) x : ev2 p (idEpsId ℚ H ε x) = ev3 ((p.1, 0), p.2) x :=
  L3 ((ev2 p).toLinearMap ∘ₗ (idEpsId ℚ H ε).toLinearMap) (ev3 _).toLinearMap
    (fun a b c => by simp [idEpsId, ε, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring) x

lemma ev4_oneT p x : ev4 p (oneTensor3 ℚ H x) = ev3 ((p.1.1.2, p.1.2), p.2) x :=
  L3 ((ev4 p).toLinearMap ∘ₗ (oneTensor3 ℚ H).toLinearMap) (ev3 _).toLinearMap
    (fun a b c => by simp [oneTensor3]) x
lemma ev4_Tone p x : ev4 p (tensorOne3 ℚ H x) = ev3 p.1 x := by
  simp [tensorOne3]
lemma ev4_idDid p x : ev4 p (idDeltaId ℚ H Δ x) =
    ev3 ((p.1.1.1, p.1.1.2 + p.1.2), p.2) x :=
  L3 ((ev4 p).toLinearMap ∘ₗ (idDeltaId ℚ H Δ).toLinearMap) (ev3 _).toLinearMap
    (fun a b c => by simp [idDeltaId, ev3_assocA]) x
lemma ev4_ididD p x : ev4 p (idIdDelta ℚ H Δ x) =
    ev3 ((p.1.1.1, p.1.1.2), p.1.2 + p.2) x :=
  L3 ((ev4 p).toLinearMap ∘ₗ (idIdDelta ℚ H Δ).toLinearMap) (ev3 _).toLinearMap
    (fun a b c => by simp [idIdDelta, ev4_assocB]) x
lemma ev4_Didid p x : ev4 p (deltaIdId ℚ H Δ x) =
    ev3 ((p.1.1.1 + p.1.1.2, p.1.2), p.2) x :=
  L3 ((ev4 p).toLinearMap ∘ₗ (deltaIdId ℚ H Δ).toLinearMap) (ev3 _).toLinearMap
    (fun a b c => by simp [deltaIdId]) x

lemma ev3_coassL p y : ev3 p ((Algebra.TensorProduct.assoc ℚ ℚ ℚ H H H).symm
    (Algebra.TensorProduct.map (AlgHom.id ℚ H) Δ y)) = ev2 (p.1.1, p.1.2 + p.2) y :=
  L2 ((ev3 p).toLinearMap ∘ₗ (Algebra.TensorProduct.assoc ℚ ℚ ℚ H H H).symm.toLinearMap ∘ₗ
    (Algebra.TensorProduct.map (AlgHom.id ℚ H) Δ).toLinearMap) (ev2 _).toLinearMap
    (fun a b => by simp [ev3_assocA]) y
lemma ev3_coassR p y : ev3 p (Algebra.TensorProduct.map Δ (AlgHom.id ℚ H) y) =
    ev2 (p.1.1 + p.1.2, p.2) y :=
  L2 ((ev3 p).toLinearMap ∘ₗ (Algebra.TensorProduct.map Δ (AlgHom.id ℚ H)).toLinearMap)
    (ev2 _).toLinearMap (fun a b => by simp) y

lemma ev1_cl c y : ev1 c ((Algebra.TensorProduct.lid ℚ H)
    (Algebra.TensorProduct.map ε (AlgHom.id ℚ H) y)) = ev2 (0, c) y :=
  L2 ((ev1 c).toLinearMap ∘ₗ (Algebra.TensorProduct.lid ℚ H).toLinearMap ∘ₗ
    (Algebra.TensorProduct.map ε (AlgHom.id ℚ H)).toLinearMap) (ev2 _).toLinearMap
    (fun a b => by simp [ε]) y
lemma ev1_cr c y : ev1 c ((Algebra.TensorProduct.rid ℚ ℚ H)
    (Algebra.TensorProduct.map (AlgHom.id ℚ H) ε y)) = ev2 (c, 0) y :=
  L2 ((ev1 c).toLinearMap ∘ₗ (Algebra.TensorProduct.rid ℚ ℚ H).toLinearMap ∘ₗ
    (Algebra.TensorProduct.map (AlgHom.id ℚ H) ε).toLinearMap) (ev2 _).toLinearMap
    (fun a b => by simp [ε, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring) y
lemma ev2_comm p y : ev2 p (Algebra.TensorProduct.comm ℚ H H y) = ev2 (p.2, p.1) y :=
  L2 ((ev2 p).toLinearMap ∘ₗ (Algebra.TensorProduct.comm ℚ H H).toLinearMap)
    (ev2 _).toLinearMap (fun a b => by simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring) y

lemma ev1_aL c y : ev1 c (antipodeLeftMap ℚ H S 1 y) = ev2 (-c, c) y :=
  L2 ((ev1 c).toLinearMap ∘ₗ antipodeLeftMap ℚ H S 1) (ev2 _).toLinearMap
    (fun a b => by simp [antipodeLeftMap]) y
lemma ev1_aR c y : ev1 c (antipodeRightMap ℚ H S 1 y) = ev2 (c, -c) y :=
  L2 ((ev1 c).toLinearMap ∘ₗ antipodeRightMap ℚ H S 1) (ev2 _).toLinearMap
    (fun a b => by simp [antipodeRightMap]) y
lemma ev1_aP c y : ev1 c (antipodePhiMap ℚ H S 1 1 y) = ev3 ((c, -c), c) y :=
  L3 ((ev1 c).toLinearMap ∘ₗ antipodePhiMap ℚ H S 1 1) (ev3 _).toLinearMap
    (fun a b d => by simp [antipodePhiMap, antipodeRightMap]) y
lemma ev1_aPi c y : ev1 c (antipodePhiInvMap ℚ H S 1 1 y) = ev3 ((-c, c), -c) y :=
  L3 ((ev1 c).toLinearMap ∘ₗ antipodePhiInvMap ℚ H S 1 1) (ev3 _).toLinearMap
    (fun a b d => by simp [antipodePhiInvMap, antipodeLeftMap]) y

lemma kpent : ∀ a b c d : G, kk ((b, c), d) + kk ((a, b + c), d) + kk ((a, b), c) =
    kk ((a, b), c + d) + kk ((a + b, c), d) := by decide
lemma khexL : ∀ x y z : G, kk ((z, x), y) + -kk ((x, z), y) + kk ((x, y), z) = 0 := by decide
lemma khexR : ∀ x y z : G, -kk ((y, z), x) + kk ((y, x), z) + -kk ((x, y), z) = 0 := by decide
lemma kcount : ∀ a c : G, kk ((a, 0), c) = 0 := by decide
lemma kant : ∀ c : G, kk ((c, -c), c) = 0 := by decide
lemma kanti : ∀ c : G, kk ((-c, c), -c) = 0 := by decide
lemma kne : kk ((1, 1), 2) ≠ 0 := by decide

end W298

namespace W298
open TensorProduct Algebra.TensorProduct OMA.S_mo_49333

lemma Φu_val : Φu.val = Φ0 := rfl
lemma Φu_inv : Φu.inv = Ψ0 := rfl

lemma z3 (x y z u v : ℤ) (h : x + y + z = u + v) :
    (2:ℚ) ^ x * 2 ^ y * 2 ^ z = 2 ^ u * 2 ^ v := by
  rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero, h]

lemma z1 (x y z : ℤ) (h : x + y + z = 0) :
    (2:ℚ) ^ x * 2 ^ y * 2 ^ z = 1 := by
  rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero, h, zpow_zero]

lemma f_counit_left : ∀ h, (Algebra.TensorProduct.lid ℚ H)
    (Algebra.TensorProduct.map ε (AlgHom.id ℚ H) (Δ h)) = h :=
  fun h => ext1 fun c => by rw [ev1_cl]; simp
lemma f_counit_right : ∀ h, (Algebra.TensorProduct.rid ℚ ℚ H)
    (Algebra.TensorProduct.map (AlgHom.id ℚ H) ε (Δ h)) = h :=
  fun h => ext1 fun c => by rw [ev1_cr]; simp
lemma f_quasi_coassoc : ∀ h,
      (Algebra.TensorProduct.assoc ℚ ℚ ℚ H H H).symm
        (Algebra.TensorProduct.map (AlgHom.id ℚ H) Δ (Δ h)) * Φu.val =
      Φu.val * Algebra.TensorProduct.map Δ (AlgHom.id ℚ H) (Δ h) :=
  fun h => ext3 fun p => by
    simp only [map_mul, ev3_coassL, ev3_coassR, ev2_Δ, add_assoc, mul_comm]
lemma f_phi_counit : idEpsId ℚ H ε Φu.val = 1 := ext2 fun p => by
  rw [ev2_idEpsId, Φu_val, ev3_Φ0, map_one]; simp [φ, kcount]
lemma f_pentagon : oneTensor3 ℚ H Φu.val * idDeltaId ℚ H Δ Φu.val * tensorOne3 ℚ H Φu.val =
      idIdDelta ℚ H Δ Φu.val * deltaIdId ℚ H Δ Φu.val := ext4 fun p => by
  simp only [map_mul, ev4_oneT, ev4_idDid, ev4_Tone, ev4_ididD, ev4_Didid, Φu_val, ev3_Φ0, φ]
  exact z3 _ _ _ _ _ (kpent _ _ _ _)
lemma f_antipode_left : ∀ h, antipodeLeftMap ℚ H S 1 (Δ h) = ε h • (1 : H) :=
  fun h => ext1 fun c => by rw [ev1_aL]; simp [ε]
lemma f_antipode_right : ∀ h, antipodeRightMap ℚ H S 1 (Δ h) = ε h • (1 : H) :=
  fun h => ext1 fun c => by rw [ev1_aR]; simp [ε]
lemma f_antipode_phi : antipodePhiMap ℚ H S 1 1 Φu.val = 1 := ext1 fun c => by
  rw [ev1_aP, Φu_val, ev3_Φ0]; simp [φ, kant]
lemma f_antipode_phi_inv : antipodePhiInvMap ℚ H S 1 1 Φu.inv = 1 := ext1 fun c => by
  rw [ev1_aPi, Φu_inv, ev3_Ψ0]; simp [φ, kanti]
lemma f_quasi_cocomm : ∀ h, Algebra.TensorProduct.comm ℚ H H (Δ h) * (1 : (H ⊗[ℚ] H)ˣ).val =
    (1 : (H ⊗[ℚ] H)ˣ).val * Δ h :=
  fun h => ext2 fun p => by
    simp only [Units.val_one, mul_one, one_mul, ev2_comm, ev2_Δ, add_comm]
lemma f_hexagon_left :
    Algebra.TensorProduct.map Δ (AlgHom.id ℚ H) (1 : (H ⊗[ℚ] H)ˣ).val =
      perm312 ℚ H Φu.val * embed13 ℚ H (1 : (H ⊗[ℚ] H)ˣ).val * perm132 ℚ H Φu.inv *
        embed23 ℚ H (1 : (H ⊗[ℚ] H)ˣ).val * Φu.val := ext3 fun p => by
  simp only [Units.val_one, map_one, mul_one, one_mul, map_mul, ev3_p312, ev3_p132,
    Φu_val, Φu_inv, ev3_Φ0, ev3_Ψ0, φ, ← zpow_neg]
  exact (z1 _ _ _ (khexL _ _ _)).symm
lemma f_hexagon_right :
    (Algebra.TensorProduct.assoc ℚ ℚ ℚ H H H).symm
      (Algebra.TensorProduct.map (AlgHom.id ℚ H) Δ (1 : (H ⊗[ℚ] H)ˣ).val) =
      perm231 ℚ H Φu.inv * embed13 ℚ H (1 : (H ⊗[ℚ] H)ˣ).val * perm213 ℚ H Φu.val *
        embed12 ℚ H (1 : (H ⊗[ℚ] H)ˣ).val * Φu.inv := ext3 fun p => by
  simp only [Units.val_one, map_one, mul_one, one_mul, map_mul, ev3_p231, ev3_p213,
    Φu_val, Φu_inv, ev3_Φ0, ev3_Ψ0, φ, ← zpow_neg]
  exact (z1 _ _ _ (khexR _ _ _)).symm
lemma f_triangular : Algebra.TensorProduct.comm ℚ H H (1 : (H ⊗[ℚ] H)ˣ).val *
    (1 : (H ⊗[ℚ] H)ˣ).val = 1 := by simp

noncomputable def Q : TriangularQuasiHopfAlgebra ℚ H where
  Δ := Δ
  ε := ε
  Φ := Φu
  S := S
  α := 1
  β := 1
  R := 1
  counit_left := f_counit_left
  counit_right := f_counit_right
  quasi_coassoc := f_quasi_coassoc
  phi_counit := f_phi_counit
  pentagon := f_pentagon
  antipode_left := f_antipode_left
  antipode_right := f_antipode_right
  antipode_phi := f_antipode_phi
  antipode_phi_inv := f_antipode_phi_inv
  quasi_cocomm := f_quasi_cocomm
  hexagon_left := f_hexagon_left
  hexagon_right := f_hexagon_right
  triangular := f_triangular

end W298

theorem OMA.solution : type_of% @OMA.S_mo_49333.main :=
  ⟨W298.H, inferInstance, inferInstance, W298.Q, by
    rw [Module.finrank_eq_card_basis W298.b1]; simp, by
    intro h
    have h0 : W298.Φ0 = 1 := h
    have := congrArg (W298.ev3 ((1, 1), 2)) h0
    rw [W298.ev3_Φ0, map_one, W298.φ] at this
    exact W298.kne ((zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 this), rfl⟩
