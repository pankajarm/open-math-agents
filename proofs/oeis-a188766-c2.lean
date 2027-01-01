import OMAStatements.S_oeis_a188766_c2
import Mathlib.Init

open OMA.S_oeis_a188766_c2

private theorem positive (n : Nat) :
    0 < count n ↔ ∃ p : Nat, p ≤ n ∧ allowed p ∧ allowed (2*n-p) := by
  unfold count
  simp only [List.length_pos_iff_exists_mem,List.mem_filter,List.mem_range,
    decide_eq_true_eq,Nat.lt_succ_iff]

private theorem test (n : Nat) (hn : 2 ≤ n) :
    (member n ↔ ¬prime (count n)) ↔ 0 < count n := by
  have small : prime (count n) → 2 ≤ count n := fun h => h.1
  unfold member
  constructor
  · intro h
    by_cases hp : prime (count n)
    · have := small hp
      omega
    · have h' := (h.mpr hp).2
      omega
  · intro h
    constructor
    · rintro ⟨_,h₁ | ⟨_,h₂⟩⟩
      · intro hp
        have := small hp
        omega
      · exact h₂
    · intro hn'
      refine ⟨by omega, ?_⟩
      by_cases he : count n = 1
      · exact Or.inl he
      · exact Or.inr ⟨by omega,hn'⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a188766_c2.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro n hn
  rw [test n hn, positive]
  constructor
  · rintro ⟨p,hp,h₁,h₂⟩
    have hq : prime (2*n-p) := h₂.resolve_left (by omega)
    rcases h₁ with h | h
    · subst p
      exact Or.inl hq
    · exact Or.inr ⟨p,2*n-p,h,hq,by omega⟩
  · rintro (h | ⟨p,q,hp,hq,he⟩)
    · exact ⟨1,by omega,Or.inl rfl,Or.inr h⟩
    · by_cases h : p ≤ n
      · refine ⟨p,h,Or.inr hp,Or.inr ?_⟩
        rw [show 2*n-p = q by omega]
        exact hq
      · refine ⟨q,by omega,Or.inr hq,Or.inr ?_⟩
        rw [show 2*n-q = p by omega]
        exact hp
