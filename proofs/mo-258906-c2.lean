import OMAStatements.S_mo_258906_c2
import Mathlib

namespace OMA.P_mo_258906_c2

open OMA.S_mo_258906_c2

theorem part1 (G : Type) [Group G] (φ : G →* G) (c : G) (hid : ∀ x, φ (φ x) = φ x)
    (hc : ∀ y, φ y * φ c = φ c * φ y) : IsSol (fun x => φ x * c) := by
  intro x y
  simp only [map_mul, hid]
  rw [hc y, ← mul_assoc (φ x) (φ c) (φ y)]

theorem part2 (G : Type) [Group G] (f : G → G) (hf : Function.Injective f) :
    IsSol f ↔ ∃ c ∈ Subgroup.center G, ∀ x, f x = x * c := by
  constructor
  · intro h
    have key : ∀ x y, x * f y = f x * y := fun x y => hf (h x y)
    have hr : ∀ x, f x = x * f 1 := fun x => by
      have := key x 1
      rw [mul_one] at this
      exact this.symm
    have hl : ∀ y, f y = f 1 * y := fun y => by
      have := key 1 y
      rwa [one_mul] at this
    refine ⟨f 1, ?_, hr⟩
    rw [Subgroup.mem_center_iff]
    intro g
    rw [← hr g, ← hl g]
  · rintro ⟨c, hc, hfc⟩ x y
    rw [Subgroup.mem_center_iff] at hc
    rw [hfc y, hfc x, hfc (x * (y * c)), hfc (x * c * y)]
    rw [mul_assoc x c y, ← hc y, ← mul_assoc]

theorem part3 (G : Type) [Group G] (φ : G →* G) (h : IsSol φ) : ∀ x, φ (φ x) = φ x := by
  intro x
  have := h 1 x
  simpa using this

theorem part4 (G : Type) [Group G] (f : G → G) (h : IsSol f) :
    ∀ x, f (f x) = f (x * f 1) ∧ f (f x) = f (f 1 * x) := by
  intro x
  refine ⟨?_, ?_⟩
  · have := h x 1
    rw [mul_one] at this
    exact this.symm
  · have := h 1 x
    rwa [one_mul] at this

theorem s3_sol : IsSol s3sol := by
  unfold IsSol s3sol
  decide

theorem s3_not : ¬ ∃ (φ : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) (c : Equiv.Perm (Fin 3)),
    ∀ x, s3sol x = φ x * c := by
  rintro ⟨φ, c, h⟩
  have h1 := h 1
  rw [map_one, one_mul] at h1
  have hc : c = 1 := by
    rw [← h1]; unfold s3sol; decide
  subst hc
  have ha := h (Equiv.swap 0 1)
  have hb := h (Equiv.swap 1 2)
  have hab := h (Equiv.swap 0 1 * Equiv.swap 1 2)
  rw [mul_one] at ha hb hab
  rw [map_mul, ← ha, ← hb] at hab
  revert hab
  unfold s3sol
  decide

end OMA.P_mo_258906_c2

open OMA.S_mo_258906_c2 OMA.P_mo_258906_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_258906_c2.main :=
  ⟨part1, part2, part3, part4, s3_sol, s3_not⟩
