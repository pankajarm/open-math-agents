import OMAStatements.S_mo_219450_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_219450_c2

theorem OMA.solution : type_of% @OMA.S_mo_219450_c2.main := by
  intro K _
  have vanish : ∀ d : ℤ, 0 < d → ∀ s t : ℤ → K × K, column d s t →
      ∀ n, s n = (0,0) ∧ t n = (0,0) := by
    rintro d hd s t ⟨hs,ht,h⟩
    have s0 : ∀ n, s n = (0,0) := by
      intro n
      by_cases h' : n < 0
      · exact hs _ h'
      · rw [h, ht _ (by omega)]
    intro n
    refine ⟨s0 n, ?_⟩
    have eq := h (n-d)
    rw [sub_add_cancel] at eq
    exact eq.symm.trans (s0 _)
  refine ⟨?_, ?_, vanish, ?_, ?_, ?_⟩
  · intro z
    constructor
    · refine ⟨fun _ _ h => congrArg Prod.snd h, ?_, ?_, ?_⟩
      · intro a
        exact ⟨(a,0), by simp [q₀]⟩
      · intro p
        constructor
        · intro h
          have e : p.1 = -(z*p.2) := eq_neg_of_add_eq_zero_left h
          exact ⟨p.2, Prod.ext ((neg_mul z p.2).trans e.symm) rfl⟩
        · rintro ⟨x,rfl⟩
          simp [q₀, i₀]
      · intro p x
        dsimp [q₀, det, i₀]
        ring
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro x y h
        exact neg_injective (congrArg Prod.fst h)
      · intro a
        exact ⟨(0,a), by simp [qInf]⟩
      · intro p
        constructor
        · intro h
          have e : p.2 = -(z*p.1) := eq_neg_of_add_eq_zero_right h
          exact ⟨-p.1, Prod.ext (neg_neg _) ((mul_neg z p.1).trans e.symm)⟩
        · rintro ⟨x,rfl⟩
          simp [qInf, iInf]
      · intro p x
        dsimp [qInf, det, iInf]
        ring
  · intro z w h
    constructor
    · intro x
      have h' : w*z = 1 := (mul_comm _ _).trans h
      simp [i₀, iInf, ← mul_assoc, h']
    · intro p
      simp [q₀, qInf, mul_add, ← mul_assoc, h]
  · rintro ⟨s,t,h,hs⟩
    have v := vanish 1 (by decide) s t h
    have e := hs 0
    rw [(v 0).1, (v (0-1)).1] at e
    simp at e
  · refine ⟨?_, ?_, ?_⟩
    · intro n hn
      simp [e, ne_of_lt hn]
    · intro n hn
      simp [e, ne_of_gt hn]
    · intro n
      simp
  · intro x
    simp [e]
