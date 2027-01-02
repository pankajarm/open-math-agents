import OMAStatements.S_mo_356494_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_356494_c2

theorem OMA.solution : type_of% @OMA.S_mo_356494_c2.main := by
  intro R A B C _ _ _ _ _ _ _ i q r s hqi hri hqs
  let v : B →ₗ[R] B := LinearMap.id - s.comp q
  let u : B →ₗ[R] A := r.comp v
  let P : B →ₗ[R] B := v - i.comp u
  have hv : ∀ x, v x = x - s (q x) := fun _ => rfl
  have hu : ∀ x, u x = r (v x) := fun _ => rfl
  have hp : ∀ x, P x = v x - i (u x) := fun _ => rfl
  have hui : ∀ a, u (i a) = a := by
    intro a
    simp [hu, hv, hqi, hri]
  have hz : ∀ x, q (P x) = 0 := by
    intro x
    rw [hp, map_sub, hqi, hv, map_sub, hqs, sub_self, sub_self]
  have hr : ∀ x, r (P x) = 0 := by
    intro x
    rw [hp, map_sub, hri, hu, sub_self]
  have fixed : ∀ y, q y = 0 → r y = 0 → P y = y := by
    intro y hq hy
    simp [hp, hu, hv, hq, hy]
  have hpi : ∀ a, P (i a) = 0 := by
    intro a
    simp [hp, hui, hv, hqi]
  refine ⟨P, u, hui, ?_, fun x => ⟨hz x, hr x, fixed _ (hz x) (hr x)⟩, hpi, ?_⟩
  · intro x
    rw [hp, hv]
    abel
  · intro x hq
    refine ⟨P x, ⟨hz x, hr x, u x, ?_⟩, ?_⟩
    · rw [hp, hv, hq, map_zero, sub_zero]
      abel
    · rintro y ⟨hy, hyr, a, ha⟩
      have he := congrArg P ha
      rw [map_sub, hpi, fixed y hy hyr, sub_eq_zero] at he
      exact he.symm
