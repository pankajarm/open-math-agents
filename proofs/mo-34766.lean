import OMAStatements.S_mo_34766
import Mathlib
-- Credit: @pankajarm

theorem OMA.x204w5_comm_iff_inv (G : Type) [Group G] :
    (∀ x y : G, x * y = y * x) ↔ ∃ i : G →* G, ∀ x : G, i x = x⁻¹ := by
  constructor
  · intro h
    refine ⟨{ toFun := fun x => x⁻¹, map_one' := inv_one, map_mul' := ?_ }, fun x => rfl⟩
    intro x y
    show (x * y)⁻¹ = x⁻¹ * y⁻¹
    rw [mul_inv_rev, h]
  · rintro ⟨i, hi⟩ x y
    have h1 := i.map_mul y⁻¹ x⁻¹
    rw [hi, hi, hi, mul_inv_rev, inv_inv, inv_inv] at h1
    exact h1

theorem OMA.x204w5_comm_iff_mul (G : Type) [Group G] :
    (∀ x y : G, x * y = y * x) ↔ ∃ m : G × G →* G, ∀ p : G × G, m p = p.1 * p.2 := by
  constructor
  · intro h
    refine ⟨{ toFun := fun p => p.1 * p.2, map_one' := by simp, map_mul' := ?_ }, fun p => rfl⟩
    intro p q
    show p.1 * q.1 * (p.2 * q.2) = p.1 * p.2 * (q.1 * q.2)
    rw [mul_assoc, mul_assoc, ← mul_assoc q.1, h q.1 p.2, mul_assoc]
  · rintro ⟨m, hm⟩ x y
    have h1 := m.map_mul ((1 : G), y) (x, (1 : G))
    rw [hm, hm, hm] at h1
    simp at h1
    exact h1

theorem OMA.solution : type_of% @OMA.S_mo_34766.main :=
  fun G _ => ⟨OMA.x204w5_comm_iff_mul G, OMA.x204w5_comm_iff_inv G⟩
