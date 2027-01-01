import OMAStatements.S_mo_190770_c2
import Mathlib

open Equiv

namespace W2e190770

theorem sign_comm (g h : Perm (Fin 3)) : Perm.sign (g * h * g⁻¹ * h⁻¹) = 1 := by
  simp only [map_mul, map_inv]
  rw [mul_comm (Perm.sign g) (Perm.sign h)]
  group

theorem three_of_ne (σ : Perm (Fin 3)) (h1 : σ ≠ 1) (h2 : Perm.sign σ = 1) :
    σ.IsThreeCycle := by
  rw [← _root_.card_support_eq_three_iff]
  revert σ
  decide

theorem comm_of_eq_one (g h : Perm (Fin 3)) (hc : g * h * g⁻¹ * h⁻¹ = 1) : g * h = h * g := by
  calc g * h = (g * h * g⁻¹ * h⁻¹) * h * g := by group
    _ = h * g := by rw [hc]; group

theorem not_comm (g h : Perm (Fin 3)) (hgen : Subgroup.closure ({g, h} : Set (Perm (Fin 3))) = ⊤) :
    g * h ≠ h * g := by
  intro hgh
  have hS : ({g, h} : Set (Perm (Fin 3))) ⊆ Subgroup.centralizer ({g, h} : Set (Perm (Fin 3))) := by
    intro x hx
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hgh]
  have h1 := (Subgroup.closure_le _).2 hS
  rw [hgen] at h1
  have h2 : ({g, h} : Set (Perm (Fin 3))) ⊆ Subgroup.center (Perm (Fin 3)) := by
    intro x hx
    rw [SetLike.mem_coe, Subgroup.mem_center_iff]
    intro z
    have hz := h1 (Subgroup.mem_top z)
    rw [Subgroup.mem_centralizer_iff] at hz
    exact (hz x hx).symm
  have h3 := (Subgroup.closure_le _).2 h2
  rw [hgen] at h3
  have h4 := h3 (Subgroup.mem_top (swap (0 : Fin 3) 1))
  rw [Subgroup.mem_center_iff] at h4
  exact absurd (h4 (swap 1 2)) (by decide)

theorem comm_three (σ : Perm (Fin 3)) (hσ : σ.support.card = 3) :
    swap 0 (σ 0) * σ * (swap 0 (σ 0))⁻¹ * σ⁻¹ = σ := by
  revert σ
  decide

end W2e190770

open W2e190770 in
theorem OMA.solution : type_of% @OMA.S_mo_190770_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro g h hgen
    have hne : g * h * g⁻¹ * h⁻¹ ≠ 1 := fun hc => not_comm g h hgen (comm_of_eq_one g h hc)
    have h3 := three_of_ne _ hne (sign_comm g h)
    refine ⟨h3, h3.orderOf, ?_⟩
    rw [h3.orderOf, Nat.card_eq_fintype_card, Fintype.card_perm]
    decide
  · intro σ hσ
    refine ⟨swap 0 (σ 0), σ, ?_, (comm_three σ (_root_.card_support_eq_three_iff.2 hσ)).symm⟩
    have hsupp : σ.support = ⊤ := by
      apply Finset.eq_univ_of_card
      rw [_root_.card_support_eq_three_iff.2 hσ]
      rfl
    rw [Set.pair_comm]
    exact Perm.closure_cycle_adjacent_swap hσ.isCycle hsupp 0
  · intro g h
    by_cases hc : g * h * g⁻¹ * h⁻¹ = 1
    · rw [hc, orderOf_one]; decide
    · rw [(three_of_ne _ hc (sign_comm g h)).orderOf]; decide
