import OMAStatements.S_mo_311050_c2
import Mathlib

namespace P311050
open OMA.S_mo_311050_c2 Cardinal

theorem big (F V : Type) [Field F] [AddCommGroup V] [Module F V] (hV : Infinite V) (h : #F < #V) :
    Module.rank F V = #V := by
  rcases finite_or_infinite F with hF | hF
  · let b := Module.Free.chooseBasis F V
    have iI : Infinite (Module.Free.ChooseBasisIndex F V) := by
      by_contra hI
      have : Finite (Module.Free.ChooseBasisIndex F V) := not_infinite_iff_finite.mp hI
      exact hV.not_finite (Finite.of_equiv _ b.equivFun.symm.toEquiv)
    have e : #V = #(Module.Free.ChooseBasisIndex F V →₀ F) := Cardinal.mk_congr b.repr.toEquiv
    rw [← b.mk_eq_rank'', e, Cardinal.mk_finsupp_of_infinite, max_eq_left]
    exact (Cardinal.lt_aleph0_iff_finite.mpr hF).le.trans (Cardinal.infinite_iff.mp iI)
  · apply Module.Free.rank_eq_mk_of_infinite_lt
    simpa using h

theorem bigc (F : Type) [Field F] (κ : Cardinal.{0}) (h0 : ℵ₀ ≤ κ) (h : #F < κ) : Classifies F κ := by
  intro V W _ _ _ _ hV hW
  have iV : Infinite V := Cardinal.infinite_iff.mpr (by rw [hV]; exact h0)
  have iW : Infinite W := Cardinal.infinite_iff.mpr (by rw [hW]; exact h0)
  apply nonempty_linearEquiv_of_rank_eq
  rw [big F V iV (by rw [hV]; exact h), big F W iW (by rw [hW]; exact h), hV, hW]

theorem same (F : Type) [Field F] (hF : Infinite F) : #(F × F) = #F := by
  rw [← Cardinal.mul_def]
  exact Cardinal.mul_eq_self (Cardinal.infinite_iff.mp hF)

theorem noiso (F : Type) [Field F] : ¬ Nonempty (F ≃ₗ[F] F × F) := by
  rintro ⟨e⟩
  have h := e.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at h
  omega

theorem small (F : Type) [Field F] (hF : Finite F) (κ : Cardinal.{0}) (h0 : κ < ℵ₀) :
    Classifies F κ := by
  intro V W _ _ _ _ hV hW
  have iV : Finite V := Cardinal.lt_aleph0_iff_finite.mp (by rw [hV]; exact h0)
  have iW : Finite W := Cardinal.lt_aleph0_iff_finite.mp (by rw [hW]; exact h0)
  have hc : Nat.card V = Nat.card W := by rw [Nat.card, Nat.card, hV, hW]
  rw [Module.natCard_eq_pow_finrank (K := F) (V := V),
    Module.natCard_eq_pow_finrank (K := F) (V := W)] at hc
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (Nat.pow_right_injective (Finite.one_lt_card (α := F)) hc)

end P311050

open OMA.S_mo_311050_c2 Cardinal P311050 in
theorem OMA.solution : type_of% @OMA.S_mo_311050_c2.main := by
  have two : ∀ (F : Type) [Field F], Infinite F → ¬ Classifies F #F := fun F _ hF H =>
    noiso F (H F (F × F) rfl (same F hF))
  refine ⟨fun F V _ _ _ hV h => ⟨big F V hV h, bigc F _ (Cardinal.infinite_iff.mp hV) h⟩,
    fun F _ hF => ⟨same F hF, noiso F, two F hF⟩, fun F _ => ⟨fun H => ?_, fun hF κ => ?_⟩⟩
  · by_contra h
    exact two F (not_finite_iff_infinite.mp h) (H _)
  · rcases lt_or_ge κ ℵ₀ with h | h
    · exact small F hF κ h
    · exact bigc F κ h (lt_of_lt_of_le (Cardinal.lt_aleph0_iff_finite.mpr hF) h)
