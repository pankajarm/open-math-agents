import OMAStatements.S_oeis_a349179_c2
import Mathlib.Init

open OMA.S_oeis_a349179_c2

private theorem best (f : Nat → Nat) (n b : Nat) :
    (scan f n).1 ≤ b ↔ ∀ j, 0 < j → j ≤ n → f j ≤ b := by
  induction n with
  | zero =>
    constructor
    · intro _ j hj hl
      omega
    · intro _
      exact Nat.zero_le _
  | succ n ih =>
    have h : (∀ j, 0 < j → j ≤ n+1 → f j ≤ b) ↔
        (scan f n).1 ≤ b ∧ f (n+1) ≤ b := by
      rw [ih]
      constructor
      · intro hs
        exact ⟨fun j hj hl => hs j hj (by omega), hs (n+1) (by omega) (by omega)⟩
      · rintro ⟨hs,hf⟩ j hj hl
        by_cases he : j = n+1
        · exact he.symm ▸ hf
        · exact hs _ hj (by omega)
    rw [h]
    by_cases hn : n = 0
    · subst n
      simp [scan]
    · simp only [scan,hn,false_or]
      split <;> omega

private theorem newRecord (f : Nat → Nat) (n : Nat) :
    record f (n+1) ↔ n = 0 ∨ (scan f n).1 < f (n+1) := by
  unfold record
  by_cases hn : n = 0
  · subst n
    constructor
    · intro _
      exact Or.inl rfl
    · intro _
      refine ⟨by omega,?_⟩
      intro j hj hl
      omega
  have hp : 0 < n := by omega
  constructor
  · intro h
    have hpos := h.2 n hp (by omega)
    have hb : (scan f n).1 ≤ f (n+1)-1 := by
      apply (best _ _ _).mpr
      intro j hj hl
      have := h.2 j hj (by omega)
      omega
    omega
  · intro h
    refine ⟨by omega,?_⟩
    intro j hj hl
    have he := (best f n (scan f n).1).mp (Nat.le_refl _) j hj (by omega)
    omega

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a349179_c2.main := by
  refine ⟨?_, by decide +kernel⟩
  intro f n k
  induction n with
  | zero =>
    simp only [scan, List.not_mem_nil, record]
    grind
  | succ n ih =>
    have hr := newRecord f n
    simp only [scan]
    split <;> simp only [List.mem_cons,ih] <;> grind
