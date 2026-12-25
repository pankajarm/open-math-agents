import OMAStatements.S_mo_374278
import Mathlib
namespace OMA_H_O

theorem one (k A B C : Type) [Field k]
      [AddCommGroup A] [Module k A]
      [AddCommGroup B] [Module k B] [Module.Finite k B]
      [AddCommGroup C] [Module k C]
      (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : g.comp f = 0) :
      Module.finrank k (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype)
       + Module.finrank k (LinearMap.range f) +
        Module.finrank k (LinearMap.range g) = Module.finrank k B := by
  have hle : LinearMap.range f ≤ LinearMap.ker g := LinearMap.range_le_ker_iff.2 h
  have h1 := Submodule.finrank_quotient_add_finrank ((LinearMap.range f).comap (LinearMap.ker g).subtype)
  have h2 := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h3 := LinearMap.finrank_range_add_finrank_ker g
  have h2' : Module.finrank k ((LinearMap.range f).comap (LinearMap.ker g).subtype) =
    Module.finrank k (LinearMap.range f) := h2
  omega

theorem rz {k A B : Type} [Field k] [AddCommGroup A] [Module k A]
      [AddCommGroup B] [Module k B] (f : A →ₗ[k] B) [Module.Finite k (LinearMap.range f)] :
      Module.finrank k (LinearMap.range f) = 0 ↔ f = 0 := by
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]

theorem three (R : ℕ) (hR : 0 < R) (V H D : Fin R → ℕ)
    (h1 : ∀ i : Fin R, H i + 2 * D i = V i)
    (h2 : ∀ i : Fin R, (h : i.val + 1 < R) → V ⟨i.val + 1, h⟩ = H i) :
    ∀ j (hj : j < R), (∀ i (hi : i ≤ j), H ⟨j, hj⟩ + 2 * D ⟨i, by omega⟩ ≤ V ⟨0, hR⟩) ∧
      ((∀ i, D i = 0) → H ⟨j, hj⟩ = V ⟨0, hR⟩) := by
  intro j
  induction j with
  | zero =>
    intro hj
    have a := h1 ⟨0, hj⟩
    refine ⟨fun i hi => ?_, fun h => ?_⟩
    · obtain rfl : i = 0 := by omega
      omega
    · have := h ⟨0, hj⟩
      omega
  | succ j ih =>
    intro hj
    obtain ⟨p, q⟩ := ih (by omega)
    have a := h1 ⟨j+1, hj⟩
    have b : V ⟨j+1, hj⟩ = H ⟨j, by omega⟩ := h2 ⟨j, by omega⟩ hj
    refine ⟨fun i hi => ?_, fun h => ?_⟩
    · rcases Nat.lt_or_ge j i with l | l
      · obtain rfl : i = j + 1 := by omega
        have := p j le_rfl
        omega
      · have := p i l
        omega
    · have := h ⟨j+1, hj⟩
      have := q h
      omega

end OMA_H_O
open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_374278.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k A B C _ _ _ _ _ _ _ _ f g h H
    have e : Module.finrank k H + _ + _ = _ := one k A B C f g h
    refine ⟨e, by omega, ?_⟩
    rw [← rz f, ← rz g]
    omega
  · intro k V _ _ _ _ d h H
    have e : Module.finrank k H + _ + _ = _ := one k V V V d d h
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [← rz d]; omega
    · intro hd
      rw [Ne, ← rz d] at hd
      omega
  · intro R hR V H D h1 h2 dimEnd
    obtain ⟨p, q⟩ := three R hR V H D h1 h2 (R-1) (by omega)
    have p' : ∀ i : Fin R, dimEnd + 2 * D i ≤ V ⟨0, hR⟩ := fun i => p i.1 (by omega)
    refine ⟨?_, ⟨fun h i => ?_, q⟩, ?_⟩
    · have := p' ⟨0, hR⟩
      omega
    · have := p' i
      omega
    · rintro ⟨i, hi⟩
      have := p' i
      omega
