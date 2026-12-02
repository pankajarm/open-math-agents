import OMAStatements.S_mo_266241
import Mathlib

namespace OMA.W295_266241

open OMA.S_mo_266241

theorem mem_reachable_iff {V : Type} [DecidableEq V] (skip : Bool)
    (groups : List (Finset (Finset V))) (s p : Finset V × ℕ) :
    p ∈ reachable skip groups s ↔ ∃ cs, valid skip groups cs ∧ applyChoices s cs = p := by
  induction groups generalizing s with
  | nil =>
    constructor
    · intro h
      rw [reachable, Finset.mem_singleton] at h
      exact ⟨[], trivial, h.symm⟩
    · rintro ⟨cs, hv, hc⟩
      cases cs with
      | nil =>
        rw [reachable, Finset.mem_singleton]
        exact hc.symm
      | cons b bs => exact absurd hv (by simp [valid])
  | cons A rest ih =>
    have htake : p ∈ A.biUnion (fun B => reachable skip rest (s.1 ∪ B, s.2 + 1)) ↔
        ∃ B ∈ A, ∃ bs, valid skip rest bs ∧ applyChoices (s.1 ∪ B, s.2 + 1) bs = p := by
      simp only [Finset.mem_biUnion, ih]
    have hiff : (∃ cs, valid skip (A :: rest) cs ∧ applyChoices s cs = p) ↔
        ((∃ B ∈ A, ∃ bs, valid skip rest bs ∧ applyChoices (s.1 ∪ B, s.2 + 1) bs = p) ∨
          (skip = true ∧ ∃ bs, valid skip rest bs ∧ applyChoices s bs = p)) := by
      constructor
      · rintro ⟨cs, hv, hc⟩
        cases cs with
        | nil => exact absurd hv (by simp [valid])
        | cons b bs =>
          cases b with
          | none =>
            simp only [valid] at hv
            exact Or.inr ⟨hv.1, bs, hv.2, hc⟩
          | some B =>
            simp only [valid] at hv
            exact Or.inl ⟨B, hv.1, bs, hv.2, hc⟩
      · rintro (⟨B, hB, bs, hv, hc⟩ | ⟨hs, bs, hv, hc⟩)
        · exact ⟨some B :: bs, ⟨hB, hv⟩, hc⟩
        · exact ⟨none :: bs, ⟨hs, hv⟩, hc⟩
    rw [hiff, ← htake]
    cases skip with
    | true =>
      simp only [reachable, if_true, Finset.mem_union, ih, true_and]
    | false =>
      simp only [reachable, Bool.false_eq_true, if_false, false_and, or_false]

end OMA.W295_266241

theorem OMA.solution : type_of% @OMA.S_mo_266241.main := by
  intro V _ U groups _
  refine ⟨?_, ?_⟩
  · intro n
    simp only [Finset.mem_image, Finset.mem_filter, OMA.W295_266241.mem_reachable_iff]
    constructor
    · rintro ⟨p, ⟨⟨cs, hv, hc⟩, hp⟩, rfl⟩
      refine ⟨cs, hv, ?_⟩
      rw [hc, ← hp]
    · rintro ⟨cs, hv, hc⟩
      exact ⟨(U, n), ⟨⟨cs, hv, hc⟩, rfl⟩, rfl⟩
  · intro n
    simp only [Finset.mem_image, OMA.W295_266241.mem_reachable_iff]
    constructor
    · rintro ⟨p, ⟨cs, hv, hc⟩, rfl⟩
      exact ⟨cs, hv, by rw [hc]⟩
    · rintro ⟨cs, hv, hc⟩
      exact ⟨_, ⟨cs, hv, rfl⟩, hc⟩
