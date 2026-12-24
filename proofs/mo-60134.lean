import OMAStatements.S_mo_60134
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_60134.main := by
  intro L _ M p h
  constructor
  · intro hM x _
    rw [hM]
    exact AddSubgroup.mem_top x
  · intro hs
    have key : ∀ (n : ℕ) (x : L), (p^n) • x ∈ M → x ∈ M := by
      intro n
      induction n with
      | zero => intro x hx; simpa using hx
      | succ k ih =>
        intro x hx
        apply hs
        apply ih
        rw [← mul_nsmul', ← pow_succ]
        exact hx
    rw [eq_top_iff]
    intro x _
    obtain ⟨n, hn⟩ := h x
    exact key n x hn
