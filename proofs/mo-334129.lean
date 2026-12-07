import OMAStatements.S_mo_334129
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334129.main := by
  intro Γ A B R hR
  refine ⟨?_, ?_, ?_⟩
  · intro γ
    refine ⟨{q | ((γ, q.1), q.2) ∈ R}, rfl, ?_⟩
    intro G hG
    exact hG
  · intro γ G hG
    have hG' : G = {q | ((γ, q.1), q.2) ∈ R} := hG
    subst hG'
    refine ⟨fun a => hR (γ, a), fun a => rfl⟩
  · refine ⟨OMA.S_mo_334129.abstraction R, ⟨?_, ?_⟩, ?_⟩
    · intro γ
      exact ⟨{q | ((γ, q.1), q.2) ∈ R}, rfl, fun G hG => hG⟩
    · intro γ G hG a
      have hG' : G = {q | ((γ, q.1), q.2) ∈ R} := hG
      subst hG'
      rfl
    · rintro S ⟨hS1, hS2⟩
      ext ⟨γ, G⟩
      constructor
      · intro h
        show G = {q | ((γ, q.1), q.2) ∈ R}
        ext ⟨a, b⟩
        have := hS2 γ G h a
        exact Set.ext_iff.mp this b
      · intro h
        have h' : G = {q | ((γ, q.1), q.2) ∈ R} := h
        obtain ⟨G0, hG0, -⟩ := hS1 γ
        have e : G0 = {q | ((γ, q.1), q.2) ∈ R} := by
          ext ⟨a, b⟩
          exact Set.ext_iff.mp (hS2 γ G0 hG0 a) b
        rw [h', ← e]
        exact hG0
