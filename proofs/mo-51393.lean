import OMAStatements.S_mo_51393
import Mathlib
-- Credit: @pankajarm

namespace OMA.W7_51393
open OMA.S_mo_51393

noncomputable def ψ : FreeGroup Unit →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))

lemma ψ_pow (n : ℤ) : ψ (FreeGroup.of () ^ n) = Multiplicative.ofAdd n := by
  rw [map_zpow]
  simp only [ψ, FreeGroup.lift_apply_of]
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one]

lemma ψ_inj : Function.Injective ψ := by
  have key : ∀ w : FreeGroup Unit, FreeGroup.of () ^ (FreeGroup.freeGroupUnitEquivInt w) = w :=
    fun w => FreeGroup.freeGroupUnitEquivInt.symm_apply_apply w
  intro a b h
  rw [← key a, ← key b, ψ_pow, ψ_pow] at h
  rw [← key a, ← key b, Multiplicative.ofAdd.injective h]

lemma left_hom :
    ψ.comp (sub (fun _ => (FreeGroup.of ())⁻¹) FreeGroup.of) =
      (ψ.comp (sub FreeGroup.of (fun _ => 1)))⁻¹ * ψ.comp (sub (fun _ => 1) FreeGroup.of) := by
  apply FreeGroup.ext_hom
  rintro ⟨b, u⟩
  cases b <;> simp [sub, FreeGroup.lift_apply_of]

lemma right_hom :
    ψ.comp (sub FreeGroup.of (fun _ => (FreeGroup.of ())⁻¹)) =
      ψ.comp (sub FreeGroup.of (fun _ => 1)) * (ψ.comp (sub (fun _ => 1) FreeGroup.of))⁻¹ := by
  apply FreeGroup.ext_hom
  rintro ⟨b, u⟩
  cases b <;> simp [sub, FreeGroup.lift_apply_of]

lemma part1 (c : Comult Unit) (hc : CoH c) : LeftInv c ∧ RightInv c := by
  refine ⟨⟨fun _ => (FreeGroup.of ())⁻¹, fun i => ?_⟩, ⟨fun _ => (FreeGroup.of ())⁻¹, fun i => ?_⟩⟩
  · apply ψ_inj
    have := congrArg (fun F => F (c i)) left_hom
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply] at this
    rw [this, (hc i).1, (hc i).2, map_one, inv_mul_cancel]
  · apply ψ_inj
    have := congrArg (fun F => F (c i)) right_hom
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply] at this
    rw [this, (hc i).1, (hc i).2, map_one, mul_inv_cancel]

abbrev ax : Word (Bool × Bool) := FreeGroup.of (false, false)
abbrev bx : Word (Bool × Bool) := FreeGroup.of (true, false)
abbrev ay : Word (Bool × Bool) := FreeGroup.of (false, true)
abbrev by' : Word (Bool × Bool) := FreeGroup.of (true, true)

def c2 : Comult Bool := fun i => if i then
    ay * by' * (ax * by' * ax⁻¹ * by'⁻¹) * (ay * by' * ay⁻¹ * by'⁻¹)
  else ax * bx

lemma coh2 : CoH c2 := by
  intro i
  cases i <;> simp [c2, sub, FreeGroup.lift_apply_of, mul_assoc]

def g0 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def h0 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

noncomputable def φ (g h : Equiv.Perm (Fin 3)) : FreeGroup Bool →* Equiv.Perm (Fin 3) :=
  FreeGroup.lift (fun b => if b then h else g)

end OMA.W7_51393

namespace OMA.W7_51393
open OMA.S_mo_51393

set_option maxRecDepth 100000 in
lemma obsL : ∀ u v : Equiv.Perm (Fin 3), ¬ (u * finRotate 3 = 1 ∧
    v * Equiv.swap 1 2 * (u * Equiv.swap 1 2 * u⁻¹ * (Equiv.swap 1 2)⁻¹) *
      (v * Equiv.swap 1 2 * v⁻¹ * (Equiv.swap 1 2)⁻¹) = 1) := by decide

set_option maxRecDepth 100000 in
lemma obsR : ∀ u v : Equiv.Perm (Fin 3), ¬ (finRotate 3 * u = 1 ∧
    Equiv.swap 1 2 * v * (finRotate 3 * v * (finRotate 3)⁻¹ * v⁻¹) *
      (Equiv.swap 1 2 * v * (Equiv.swap 1 2)⁻¹ * v⁻¹) = 1) := by decide

lemma noL : ¬ LeftInv c2 := by
  rintro ⟨f, hf⟩
  have h1 := congrArg (φ (finRotate 3) (Equiv.swap 1 2)) (hf false)
  have h2 := congrArg (φ (finRotate 3) (Equiv.swap 1 2)) (hf true)
  simp only [c2, sub, map_mul, map_inv, map_one, FreeGroup.lift_apply_of, φ,
    Bool.false_eq_true, ↓reduceIte] at h1 h2
  exact obsL _ _ ⟨h1, h2⟩

lemma noR : ¬ RightInv c2 := by
  rintro ⟨f, hf⟩
  have h1 := congrArg (φ (finRotate 3) (Equiv.swap 1 2)) (hf false)
  have h2 := congrArg (φ (finRotate 3) (Equiv.swap 1 2)) (hf true)
  simp only [c2, sub, map_mul, map_inv, map_one, FreeGroup.lift_apply_of, φ,
    Bool.false_eq_true, ↓reduceIte] at h1 h2
  exact obsR _ _ ⟨h1, h2⟩

end OMA.W7_51393

theorem OMA.solution : type_of% @OMA.S_mo_51393.main :=
  ⟨OMA.W7_51393.part1, OMA.W7_51393.c2, OMA.W7_51393.coh2, OMA.W7_51393.noL, OMA.W7_51393.noR⟩
