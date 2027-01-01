import OMAStatements.S_mo_424624_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_424624_c2

theorem OMA.solution : type_of% @OMA.S_mo_424624_c2.main := by
  intro K G V _ _ _ _ ρ A ha hi splitRep spanRep
  constructor
  · intro irr
    have stableFixed : stable ρ (fun x => A x = x) := by
      refine ⟨map_zero A, ?_, ?_, ?_⟩
      · intro x y hx hy
        rw [map_add, hx, hy]
      · intro a x hx
        rw [map_smul, hx]
      · intro g x hx
        rw [ha g x, hx]
    rcases irr _ stableFixed with hz | hall
    · right
      intro x
      have hx : A (x + A x) = x + A x := by rw [map_add, hi, add_comm]
      exact eq_neg_of_add_eq_zero_right (hz _ hx)
    · exact Or.inl hall
  · intro h W hw
    obtain ⟨B, hb, im⟩ := splitRep W hw
    obtain ⟨a,b,he⟩ := spanRep B hb
    have scalar : ∃ c : K, ∀ x, B x = c • x := by
      rcases h with hp | hm
      · exact ⟨a+b, fun x => by rw [he, hp, add_smul]⟩
      · exact ⟨a-b, fun x => by rw [he, hm, smul_neg, sub_smul, sub_eq_add_neg]⟩
    obtain ⟨c,hc⟩ := scalar
    by_cases hzero : c = 0
    · left
      intro x hx
      obtain ⟨y,rfl⟩ := (im x).mp hx
      rw [hc, hzero, zero_smul]
    · right
      intro x
      apply (im x).mpr
      exact ⟨c⁻¹ • x, by rw [hc, smul_smul, mul_inv_cancel₀ hzero, one_smul]⟩
