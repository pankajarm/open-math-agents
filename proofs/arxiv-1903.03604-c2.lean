import OMAStatements.S_arxiv_1903_03604_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_1903_03604_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03604_c2.main := by
  intro A B Ay Bx n s
  have eval (d : ℝ) : scalarAt A B Ay Bx s d ↔ symbol Bx d - symbol Ay d = s := by
    constructor
    · intro h
      have e := congrArg Prod.snd (h (1,0) 0 0 0)
      simp [twice,J] at e
      linarith
    · intro h u ux uy uxy
      rw [← h]
      apply Prod.ext <;> simp [twice,J] <;> ring
  have three (h : ∀ j : Nat, j ≤ 2 → scalarAt A B Ay Bx s (n+j : ℝ)) :
      Bx.1 = Ay.1 ∧ Bx.2.1 = Ay.2.1 ∧ s = Bx.2.2-Ay.2.2 := by
    have h0 := (eval _).mp (h 0 (by decide))
    have h1 := (eval _).mp (h 1 (by decide))
    have h2 := (eval _).mp (h 2 (by decide))
    norm_num [symbol] at h0 h1 h2
    have l : Bx.1 = Ay.1 := by linarith
    rw [l] at h0 h1
    have m : Bx.2.1 = Ay.2.1 := by linarith
    rw [m] at h0
    exact ⟨l,m,by linarith⟩
  have suff (h : Bx.1 = Ay.1 ∧ Bx.2.1 = Ay.2.1 ∧ s = Bx.2.2-Ay.2.2)
      (j : Nat) : scalarAt A B Ay Bx s (n+j : ℝ) := by
    apply (eval _).mpr
    unfold symbol
    rw [h.1,h.2.1,h.2.2]
    ring
  refine ⟨?_,⟨fun h => three (fun j _ => h j),suff⟩,fun h => suff (three h)⟩
  intro d u v
  unfold dot J
  ring
