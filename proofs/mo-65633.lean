import OMAStatements.S_mo_65633
import Mathlib
-- Credit: @pankajarm

theorem OMA.mo65633_expand {A : Type} [CommRing A] [Algebra ℝ A] (X Y : A) (t : ℝ) :
    (t • X + Y) * (t • X + Y) = (t * t) • (X * X) + (2 * t) • (X * Y) + Y * Y := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_comm Y X]
  module

theorem OMA.mo65633_cs {A : Type} [CommRing A] [Algebra ℝ A] (E : A →ₗ[ℝ] ℝ)
    (hpos : ∀ X : A, 0 ≤ E (X * X)) (X Y : A) :
    (E (X * Y)) ^ 2 ≤ E (X * X) * E (Y * Y) := by
  have h : ∀ t : ℝ, 0 ≤ E (X * X) * (t * t) + 2 * E (X * Y) * t + E (Y * Y) := by
    intro t
    have := hpos (t • X + Y)
    rw [OMA.mo65633_expand, map_add, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul] at this
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_65633.main := by
  intro A _ _ E h1 hpos
  refine ⟨fun X Y => OMA.mo65633_cs E hpos X Y, fun X => ?_⟩
  have key : E ((X - E X • (1 : A)) * (X - E X • (1 : A))) = E (X * X) - (E X) ^ 2 := by
    have e : (X - E X • (1 : A)) * (X - E X • (1 : A))
        = X * X - (2 * E X) • X + (E X * E X) • (1 : A) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [e, map_add, map_sub, map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul]
    ring
  exact ⟨key, key ▸ hpos _⟩
