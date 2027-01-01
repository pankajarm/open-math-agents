import OMAStatements.S_mo_421221_c2
import Mathlib.Order.SuccPred.Basic
import Mathlib.Data.Nat.Basic

open OMA.S_mo_421221_c2

private theorem finiteGap421221 (n : ℕ) (hn : 1 < n) : n + 1 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 1 < n
    · have := ih h
      rw [Nat.pow_succ]
      omega
    · have : n = 1 := by omega
      subst n
      decide

theorem OMA.solution : type_of% @OMA.S_mo_421221_c2.main := by
  intro K inst C M family gch large
  constructor
  · intro b
    obtain ⟨N,hN,hb⟩ := large (M.pow b)
    refine ⟨N,hN,?_⟩
    intro κ hκ hk
    rcases lt_or_ge κ C.omega with small|big
    · obtain ⟨n,rfl⟩ := (C.finite _).mp small
      have hn : 1 < n := C.strict.lt_iff_lt.mp hκ
      refine ⟨C.fin (n + 1), C.strict (Nat.lt_succ_self n), ?_⟩
      rw [N.finite]
      exact C.strict (finiteGap421221 n hn)
    · exact ⟨M.pow b, lt_of_le_of_lt hk (M.cantor b), lt_of_lt_of_le hb (N.mono big)⟩
  · intro N κ hκ
    constructor
    · rintro ⟨μ,hμ,h⟩
      have hle : M.pow κ ≤ μ := le_of_not_gt (fun t => gch κ hκ ⟨μ,hμ,t⟩)
      exact lt_of_le_of_lt hle h
    · exact fun h => ⟨M.pow κ, M.cantor κ, h⟩
