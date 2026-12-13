import OMAStatements.S_mo_369026
import Mathlib
-- Credit: @pankajarm

namespace X198w6C

theorem lexIcc_iff {L : Type} [LinearOrder L] (a b : L ×ₗ ℤ) (hab : a ≤ b) :
    (Set.Icc a b).Finite ↔ (ofLex a).1 = (ofLex b).1 := by
  obtain ⟨⟨l1, n1⟩, rfl⟩ : ∃ p : L × ℤ, toLex p = a := ⟨ofLex a, rfl⟩
  obtain ⟨⟨l2, n2⟩, rfl⟩ : ∃ p : L × ℤ, toLex p = b := ⟨ofLex b, rfl⟩
  simp only [ofLex_toLex]
  constructor
  · intro hfin
    by_contra hne
    have hlt : l1 < l2 := by
      rcases (Prod.Lex.le_iff).1 hab with h | ⟨h, _⟩
      · exact h
      · exact absurd h hne
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => toLex (l1, n1 + (k : ℤ))) _ _ hfin
    · intro x y hxy
      simp only [toLex_inj, Prod.mk.injEq, add_right_inj, Nat.cast_inj] at hxy
      exact hxy.2
    · intro k
      refine ⟨?_, ?_⟩
      · exact (Prod.Lex.le_iff).2 (Or.inr ⟨rfl, by simp⟩)
      · exact (Prod.Lex.le_iff).2 (Or.inl hlt)
  · intro h
    subst h
    apply ((Set.finite_Icc n1 n2).image (fun k : ℤ => toLex (l1, k))).subset
    rintro w ⟨hw1, hw2⟩
    obtain ⟨⟨l, m⟩, rfl⟩ : ∃ p : L × ℤ, toLex p = w := ⟨ofLex w, rfl⟩
    rcases (Prod.Lex.le_iff).1 hw1 with h1 | ⟨h1, h1'⟩
    · rcases (Prod.Lex.le_iff).1 hw2 with h2 | ⟨h2, h2'⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · simp at h1 h2; subst h2; exact absurd h1 (lt_irrefl _)
    · simp at h1 h1'; subst h1
      rcases (Prod.Lex.le_iff).1 hw2 with h2 | ⟨h2, h2'⟩
      · simp at h2
      · simp at h2'
        exact ⟨m, ⟨h1', h2'⟩, rfl⟩

end X198w6C

theorem OMA.solution : type_of% @OMA.S_mo_369026.main := by
  intro L _
  refine ⟨fun u => ?_, fun u v => ?_⟩
  · obtain ⟨⟨l, n⟩, rfl⟩ : ∃ p : L × ℤ, toLex p = u := ⟨ofLex u, rfl⟩
    refine ⟨⟨toLex (l, n + 1), ?_, ?_⟩, ⟨toLex (l, n - 1), ?_, ?_⟩⟩
    · exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, by simp⟩)
    · intro w hw
      obtain ⟨⟨l', m⟩, rfl⟩ : ∃ p : L × ℤ, toLex p = w := ⟨ofLex w, rfl⟩
      rcases Prod.Lex.lt_iff.1 hw with h | ⟨h, h'⟩
      · exact (Prod.Lex.le_iff).2 (Or.inl h)
      · exact (Prod.Lex.le_iff).2 (Or.inr ⟨h, by simpa using h'⟩)
    · exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, by simp⟩)
    · intro w hw
      obtain ⟨⟨l', m⟩, rfl⟩ : ∃ p : L × ℤ, toLex p = w := ⟨ofLex w, rfl⟩
      rcases Prod.Lex.lt_iff.1 hw with h | ⟨h, h'⟩
      · exact (Prod.Lex.le_iff).2 (Or.inl h)
      · exact (Prod.Lex.le_iff).2 (Or.inr ⟨h, by simp at h' ⊢; omega⟩)
  · rw [X198w6C.lexIcc_iff _ _ min_le_max]
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; exact eq_comm
