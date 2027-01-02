import OMAStatements.S_mo_374132_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_374132_c2

private theorem facts (n : Nat) :
    nilShift n ∧ left n = 1/((n:ℝ)+1) ∧ right n = 1/((n:ℝ)+1) := by
  refine ⟨fun i _ => if_neg (by omega), ?_, ?_⟩
  · unfold left defect
    congr 1
    calc
      _ = ∑ i ∈ Finset.range (n+1), if i = n then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i h
        rw [Finset.mem_range] at h
        by_cases v : i = n
        · subst i
          simp [run]
        · have b : i + 1 ≤ n := by omega
          simp [run,back,b,v]
      _ = _ := by simp
  · unfold right defect
    congr 1
    calc
      _ = ∑ i ∈ Finset.range (n+1), if i = 0 then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i h
        rw [Finset.mem_range] at h
        cases i with
        | zero => simp [back]
        | succ k =>
          have b : k + 1 ≤ n := by omega
          simp [run,back,b]
      _ = _ := by simp

theorem OMA.solution : type_of% @OMA.S_mo_374132_c2.main := by
  intro U nonempty eventual
  have small (f : Nat → ℝ) (h : ∀ n, f n = 1/((n:ℝ)+1)) : vanishes U f := by
    intro ε pos
    obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
    apply eventual
    refine ⟨N, ?_⟩
    intro n hn
    have e : (N:ℝ) ≤ n := Nat.cast_le.mpr hn
    rw [h, div_lt_iff₀ (by positivity)]
    have p := (div_lt_iff₀ pos).mp (show 1/ε < (n:ℝ)+1 by linarith)
    rwa [mul_comm]
  have l := small left (fun n => (facts n).2.1)
  have r := small right (fun n => (facts n).2.2)
  refine ⟨facts, ⟨l,r⟩, ?_, ?_⟩
  · intro R Q d e φ hd he q x y eq
    by_contra ne
    have p := hd x y ne
    obtain ⟨n,h⟩ := nonempty _ ((q x y).mp eq (d x y / 2) (by positivity))
    linarith [he n x y]
  · intro a b c ha hb
    have gap (n : Nat) : (c+b)/2 - (c+a n)/2 = 1/2 := by
      rw [hb l r, ha n (facts n).1]
      ring
    refine ⟨gap, ?_⟩
    intro z
    obtain ⟨n,h⟩ := nonempty _ (z (1/2) (by positivity))
    exact (gap n).not_lt h
