import OMAStatements.S_mo_279312_c2
import Mathlib.Algebra.Module.LinearMap.Basic

open OMA.S_mo_279312_c2

namespace TwistRecovery

variable {A : Type} [CommRing A]

private def multiply (a : A) : A →ₗ[A] A where
  toFun x := x * a
  map_add' x y := add_mul _ _ _
  map_smul' x y := mul_assoc _ _ _

private lemma free (f : A →ₗ[A] A) (x : A) : f x = x * f 1 := by
  calc
    _ = f (x • (1 : A)) := by rw [smul_eq_mul, mul_one]
    _ = _ := f.map_smul x 1

end TwistRecovery

open TwistRecovery

theorem OMA.solution : type_of% @OMA.S_mo_279312_c2.main := by
  intro A G _ D ρ h1 hm
  have atOne (n) (f : Twist D ρ n) : f.val 1 ∈ Inv D ρ n := by
    refine ⟨?_, fun g => ?_⟩
    · simpa using f.property.1 0 1 h1
    · rw [← f.property.2, map_one]
  have mult (n) (a : Inv D ρ n) : multiply a.val ∈ Twist D ρ n := by
    refine ⟨fun m x hx => hm m n x hx _ a.property.1, fun g x => ?_⟩
    change ρ g x * a.val = ρ g (x * a.val)
    rw [map_mul, a.property.2]
  let E (n : ℕ) : Twist D ρ n ≃+ Inv D ρ n :=
    { toFun := fun f => ⟨_, atOne n f⟩
      invFun := fun a => ⟨_, mult n a⟩
      left_inv := fun f => Subtype.ext (LinearMap.ext fun x => (free f.val x).symm)
      right_inv := fun a => Subtype.ext (one_mul a.val)
      map_add' := fun _ _ => rfl }
  refine ⟨E, fun _ _ => rfl, ?_, ?_⟩
  · intro m n f h
    have comp : h.val.comp f.val ∈ Twist D ρ (m+n) := by
      refine ⟨fun l x hx => ?_, fun g x => ?_⟩
      · rw [← Nat.add_assoc]
        exact h.property.1 (l+m) _ (f.property.1 l x hx)
      · simp only [LinearMap.comp_apply, f.property.2, h.property.2]
    exact ⟨⟨_, comp⟩, rfl, free h.val (f.val 1)⟩
  · intro k _ p
    constructor
    · intro hp n hn f hf x
      rw [free f x, map_mul, hp n hn _ (atOne n ⟨f, hf⟩), mul_zero]
    · intro hp n hn a ha
      have h := hp n hn _ (mult n ⟨a, ha⟩) 1
      change p (1 * a) = 0 at h
      rwa [one_mul] at h
