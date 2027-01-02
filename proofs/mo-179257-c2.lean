import OMAStatements.S_mo_179257_c2
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.RingTheory.Ideal.BigOperators

open OMA.S_mo_179257_c2

theorem OMA.solution : type_of% @OMA.S_mo_179257_c2.main := by
  intro A _ φ onto Y _
  classical
  constructor
  · intro J
    constructor
    · intro h a ha
      exact h (show (fun _ : Y => a) ∈ vanishing φ Y from fun _ => ha)
    · intro h f hf
      let δ : Y → Y → A := fun y z => if y = z then 1 else 0
      have e : f = ∑ y : Y, δ y * (fun _ : Y => f y) := by
        funext z
        simp [Finset.sum_apply,δ,ite_mul,Finset.sum_ite_eq']
      rw [e]
      exact J.sum_mem fun y _ => J.mul_mem_left (δ y) (h (f y) (hf y))
  · let F : (Y → A) →+* (Y → ℂ) := {
      toFun := fun f y => φ (f y)
      map_zero' := funext fun _ => map_zero φ
      map_one' := funext fun _ => map_one φ
      map_add' := fun f g => funext fun y => map_add φ (f y) (g y)
      map_mul' := fun f g => funext fun y => map_mul φ (f y) (g y) }
    let I := vanishing φ Y
    have kills : ∀ f : Y → A, f ∈ I → F f = 0 := fun _ hf => funext hf
    let G := Ideal.Quotient.lift I F kills
    have inj : Function.Injective G := by
      intro x y
      obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
      obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) y
      intro e
      apply Ideal.Quotient.eq.mpr
      intro z
      change φ (f z - g z) = 0
      exact (map_sub φ _ _).trans (sub_eq_zero.mpr (congrFun (show F f = F g from e) z))
    have sur : Function.Surjective G := by
      intro h
      let f := fun y => (onto (h y)).choose
      exact ⟨Ideal.Quotient.mk I f,funext fun y => (onto (h y)).choose_spec⟩
    exact ⟨RingEquiv.ofBijective G ⟨inj,sur⟩,fun _ _ => rfl⟩
