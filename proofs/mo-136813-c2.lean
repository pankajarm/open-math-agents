import OMAStatements.S_mo_136813_c2
import Mathlib

namespace MO136813C2

open OMA.S_mo_136813_c2

lemma cf_eq_iff {X : Type} [TopologicalSpace X] (x y : X) : cf x = cf y ↔ Inseparable x y := by
  constructor
  · intro h
    have hx : closure ({x} : Set X) ∈ cf x := ⟨isClosed_closure, subset_closure rfl⟩
    have hy : closure ({y} : Set X) ∈ cf y := ⟨isClosed_closure, subset_closure rfl⟩
    rw [h] at hx
    rw [← h] at hy
    rw [inseparable_iff_specializes_and, specializes_iff_mem_closure, specializes_iff_mem_closure]
    exact ⟨hx.2, hy.2⟩
  · intro h
    ext F
    simp only [cf, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hF, hxF⟩; exact ⟨hF, (h.mem_closed_iff hF).1 hxF⟩
    · rintro ⟨hF, hyF⟩; exact ⟨hF, (h.mem_closed_iff hF).2 hyF⟩

lemma ultra_iff {X : Type} [TopologicalSpace X] : (∀ x : X, IsClosedUltra (cf x)) ↔ R0Space X := by
  constructor
  · intro hU
    refine ⟨⟨fun x y hxy => ?_⟩⟩
    have hG : closure ({y} : Set X) ∈ cf x := by
      apply hU x _ isClosed_closure
      rintro F ⟨hF, hxF⟩
      exact ⟨y, subset_closure rfl, hxy.mem_closed hF hxF⟩
    exact specializes_iff_mem_closure.mpr hG.2
  · intro hR x G hG hmeet
    obtain ⟨z, hzG, hzx⟩ := hmeet (closure {x}) ⟨isClosed_closure, subset_closure rfl⟩
    have hxz : x ⤳ z := specializes_iff_mem_closure.mpr hzx
    exact ⟨hG, hxz.symm.mem_closed hG hzG⟩

end MO136813C2

theorem OMA.solution : type_of% @OMA.S_mo_136813_c2.main := by
  intro X _
  refine ⟨MO136813C2.cf_eq_iff, MO136813C2.ultra_iff, ?_⟩
  refine ⟨SeparationQuotient.lift OMA.S_mo_136813_c2.cf
    (fun x y h => (MO136813C2.cf_eq_iff x y).mpr h), ?_, fun x => SeparationQuotient.lift_mk _ x⟩
  intro a b hab
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk b
  rw [SeparationQuotient.lift_mk, SeparationQuotient.lift_mk] at hab
  exact SeparationQuotient.mk_eq_mk.mpr ((MO136813C2.cf_eq_iff x y).mp hab)
