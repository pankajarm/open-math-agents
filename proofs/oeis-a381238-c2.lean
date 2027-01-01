import OMAStatements.S_oeis_a381238_c2
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Nat.Cast.Order.Ring

open OMA.S_oeis_a381238_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a381238_c2.main := by
  intro R inst₁ inst₂ inst₃ c b a hc h₀ hs hf
  have floorZero (n : Nat) : a n = 0 ↔ b n < 1 := by
    constructor
    · intro h
      simpa [h] using (hf n).2
    · intro h
      have hl : (a n : R) < 1 := (hf n).1.trans_lt h
      have hn : a n < 1 := by
        simpa using hl
      omega
  have hz (n : Nat) : a n = 0 ↔ ∃ m, n = m+1 ∧ c (b m) = 0 := by
    rw [floorZero]
    cases n with
    | zero => simp [h₀]
    | succ n =>
      rcases hs n with ⟨hc₀,hb⟩ | he
      · simp [hc₀,hb]
      · have hn : c (b n) ≠ 0 := by
          intro h
          simp [h] at he
        have hpos := sq_pos_of_ne_zero hn
        have hbound : ¬b (n+1) < 1 := by
          intro hl
          have ht := mul_lt_mul_of_pos_right hl hpos
          rw [he, one_mul] at ht
          exact (not_lt_of_ge (hc _)) ht
        simp [hbound,hn]
  refine ⟨hz, ?_⟩
  intro hp ha
  obtain ⟨n,hn⟩ := ha 0
  obtain ⟨m,_,hm⟩ := (hz n).mp hn
  exact hp m hm
