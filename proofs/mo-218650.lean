import OMAStatements.S_mo_218650
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_218650

theorem x200w6_finite (r m : ℕ) : Finite (DehnPres r m) := by
  let S : Set (Word r × Word r) :=
    {l : Word r | l.length ≤ m} ×ˢ {l : Word r | l.length ≤ m}
  have hS : S.Finite := (List.finite_length_le (Sym r) m).prod (List.finite_length_le (Sym r) m)
  haveI : Finite S := hS.to_subtype
  let f : DehnPres r m → Set S := fun P => {q : S | q.1 ∈ P.rules}
  apply Finite.of_injective f
  intro P Q h
  have hr : P.rules = Q.rules := by
    ext p
    have key : ∀ (P' : DehnPres r m), p ∈ P'.rules → p ∈ S := by
      intro P' hp
      have := P'.valid p hp
      exact ⟨by simp only [Set.mem_setOf_eq]; omega, by simp only [Set.mem_setOf_eq]; omega⟩
    constructor
    · intro hp
      have h1 : (⟨p, key P hp⟩ : S) ∈ f P := hp
      rw [h] at h1
      exact h1
    · intro hp
      have h1 : (⟨p, key Q hp⟩ : S) ∈ f Q := hp
      rw [← h] at h1
      exact h1
  cases P
  cases Q
  simp only at hr
  subst hr
  rfl

theorem x200w6_steps (r m : ℕ) (P : DehnPres r m) (k : ℕ) (w₁ w₂ : Word r)
    (h : DehnSteps P k w₁ w₂) : k + w₂.length ≤ w₁.length := by
  induction h with
  | refl w => simp
  | step hs _ ih =>
    obtain ⟨pre, suf, rule, hmem, h1, h2⟩ := hs
    have hv := (P.valid rule hmem).1
    subst h1
    subst h2
    simp only [List.length_append] at ih ⊢
    omega

theorem x200w6_sol : type_of% @main := by
  refine ⟨fun r m => ⟨x200w6_finite r m, fun δ => ?_⟩, fun r m P k w₁ w₂ h => x200w6_steps r m P k w₁ w₂ h⟩
  haveI := x200w6_finite r m
  obtain ⟨B, hB⟩ := (Set.finite_range δ).bddAbove
  exact ⟨B, fun P => hB (Set.mem_range_self P)⟩

end OMA.S_mo_218650

theorem OMA.solution : type_of% @OMA.S_mo_218650.main := OMA.S_mo_218650.x200w6_sol
