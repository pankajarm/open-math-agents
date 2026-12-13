import OMAStatements.S_mo_370003
import Mathlib
-- Credit: @pankajarm

namespace OMA.X199w5A

open OMA.S_mo_370003

theorem nc_ext {G A : Type*} [Group G] [CommGroup A] {σ τ : NormCocycle G A}
    (h : σ.toFun = τ.toFun) : σ = τ := by
  cases σ; cases τ; cases h; rfl

def ncMul {G A : Type*} [Group G] [CommGroup A] (σ τ : NormCocycle G A) : NormCocycle G A where
  toFun := fun x => σ.toFun x * τ.toFun x
  cocycle := by
    intro g h k
    have h1 := σ.cocycle g h k
    have h2 := τ.cocycle g h k
    calc σ.toFun (g, h) * τ.toFun (g, h) * (σ.toFun (g * h, k) * τ.toFun (g * h, k))
        = (σ.toFun (g, h) * σ.toFun (g * h, k)) * (τ.toFun (g, h) * τ.toFun (g * h, k)) := by
          ac_rfl
      _ = (σ.toFun (h, k) * σ.toFun (g, h * k)) * (τ.toFun (h, k) * τ.toFun (g, h * k)) := by
          rw [h1, h2]
      _ = _ := by ac_rfl
  one_left := by intro g; simp [σ.one_left, τ.one_left]
  one_right := by intro g; simp [σ.one_right, τ.one_right]

def ncOne (G A : Type*) [Group G] [CommGroup A] : NormCocycle G A where
  toFun := fun _ => 1
  cocycle := by intro g h k; simp
  one_left := by intro g; rfl
  one_right := by intro g; rfl

def ncInv {G A : Type*} [Group G] [CommGroup A] (σ : NormCocycle G A) : NormCocycle G A where
  toFun := fun x => (σ.toFun x)⁻¹
  cocycle := by
    intro g h k
    rw [← mul_inv, ← mul_inv, σ.cocycle g h k]
  one_left := by intro g; simp [σ.one_left]
  one_right := by intro g; simp [σ.one_right]

instance ncCommGroup (G A : Type*) [Group G] [CommGroup A] : CommGroup (NormCocycle G A) where
  mul := ncMul
  one := ncOne G A
  inv := ncInv
  mul_assoc := by
    intro a b c; apply nc_ext; funext x; show _ * _ * _ = _ * (_ * _); rw [mul_assoc]
  one_mul := by
    intro a; apply nc_ext; funext x; show 1 * _ = _; rw [one_mul]
  mul_one := by
    intro a; apply nc_ext; funext x; show _ * 1 = _; rw [mul_one]
  inv_mul_cancel := by
    intro a; apply nc_ext; funext x; show (_)⁻¹ * _ = 1; rw [inv_mul_cancel]
  mul_comm := by
    intro a b; apply nc_ext; funext x; show _ * _ = _ * _; rw [mul_comm]

def twMul {G A : Type*} [Group G] [CommGroup A] (σ : NormCocycle G A) (x y : A × G) : A × G :=
  (x.1 * y.1 * σ.toFun (x.2, y.2), x.2 * y.2)

def twInv {G A : Type*} [Group G] [CommGroup A] (σ : NormCocycle G A) (x : A × G) : A × G :=
  (x.1⁻¹ * (σ.toFun (x.2⁻¹, x.2))⁻¹, x.2⁻¹)

def twGroup {G A : Type*} [Group G] [CommGroup A] (σ : NormCocycle G A) : Group (A × G) where
  mul := twMul σ
  one := (1, 1)
  inv := twInv σ
  npow := @npowRec _ ⟨(1, 1)⟩ ⟨twMul σ⟩
  zpow := @zpowRec _ ⟨(1, 1)⟩ ⟨twMul σ⟩ ⟨twInv σ⟩ (@npowRec _ ⟨(1, 1)⟩ ⟨twMul σ⟩)
  div := fun a b => twMul σ a (twInv σ b)
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  zpow_zero' := fun _ => rfl
  zpow_succ' := fun _ _ => rfl
  zpow_neg' := fun _ _ => rfl
  div_eq_mul_inv := fun _ _ => rfl
  mul_assoc := by
    rintro ⟨a, g⟩ ⟨b, h⟩ ⟨c, k⟩
    show (a * b * σ.toFun (g, h) * c * σ.toFun (g * h, k), g * h * k)
      = (a * (b * c * σ.toFun (h, k)) * σ.toFun (g, h * k), g * (h * k))
    have h1 := σ.cocycle g h k
    rw [mul_assoc g h k]
    congr 1
    calc a * b * σ.toFun (g, h) * c * σ.toFun (g * h, k)
        = a * b * c * (σ.toFun (g, h) * σ.toFun (g * h, k)) := by ac_rfl
      _ = a * b * c * (σ.toFun (h, k) * σ.toFun (g, h * k)) := by rw [h1]
      _ = _ := by ac_rfl
  one_mul := by
    rintro ⟨a, g⟩
    show (1 * a * σ.toFun (1, g), 1 * g) = (a, g)
    rw [σ.one_left, one_mul, one_mul, mul_one]
  mul_one := by
    rintro ⟨a, g⟩
    show (a * 1 * σ.toFun (g, 1), g * 1) = (a, g)
    rw [σ.one_right, mul_one, mul_one, mul_one]
  inv_mul_cancel := by
    rintro ⟨a, g⟩
    show (a⁻¹ * (σ.toFun (g⁻¹, g))⁻¹ * a * σ.toFun (g⁻¹, g), g⁻¹ * g) = (1, 1)
    rw [inv_mul_cancel]
    congr 1
    calc a⁻¹ * (σ.toFun (g⁻¹, g))⁻¹ * a * σ.toFun (g⁻¹, g)
        = (a⁻¹ * a) * ((σ.toFun (g⁻¹, g))⁻¹ * σ.toFun (g⁻¹, g)) := by ac_rfl
      _ = 1 := by rw [inv_mul_cancel, inv_mul_cancel, one_mul]

theorem solA : type_of% @OMA.S_mo_370003.main := by
  intro G A _ _
  refine ⟨⟨ncCommGroup G A, fun g h => rfl, fun σ τ g h => rfl⟩, fun σ => ⟨twGroup σ, rfl, ?_⟩⟩
  intro a b g h
  rfl

end OMA.X199w5A

theorem OMA.solution : type_of% @OMA.S_mo_370003.main := OMA.X199w5A.solA
