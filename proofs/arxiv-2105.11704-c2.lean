import OMAStatements.S_arxiv_2105_11704_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2105_11704_c2 Finset

namespace NormalSeries

variable {F : Type} [Field F]

private def solutionAt (T κ : F) (D : F → F) (a : F) : ℕ → F
  | 0 => a
  | n+1 =>
    let g (i : ℕ) := if _hi : i ≤ n then solutionAt T κ D a i else 0
    (-equation T κ D g n / (pivot T D a * ((n+1 : ℕ) : F)^2))
termination_by n => n
decreasing_by omega

set_option maxHeartbeats 1000000 in
private theorem triangular (T κ : F) (D : F → F) (a : F) (n : ℕ) (g h : ℕ → F)
    (init : g 0 = a) (hist : ∀ i ≤ n, h i = g i) :
    equation T κ D h n - equation T κ D g n =
    pivot T D a * ((n+1 : ℕ) : F)^2 * (h (n+1)-g (n+1)) := by
  have hc : cross D h n = cross D g n := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [hist i (by omega)]
    apply congrArg (D (g i) * ·)
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [hist (j+1) (by omega), hist (n-i-j) (by omega)]
  have hh (i : ℕ) (hi : i ≤ n) : H T D h i = H T D g i := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [hist j (by omega), hist (i-j) (by omega)]
  have rest : (∑ i ∈ range n, H T D h (i+1) * ((n+1-(i+1) : ℕ) : F)^2 * h (n+1-(i+1))) =
      ∑ i ∈ range n, H T D g (i+1) * ((n+1-(i+1) : ℕ) : F)^2 * g (n+1-(i+1)) := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [hh (i+1) (by omega), hist (n+1-(i+1)) (by omega)]
  unfold equation
  rw [sum_range_succ', sum_range_succ', rest, hc, hh 0 (by omega)]
  simp only [Nat.sub_zero]
  have h0 : H T D g 0 = D a * ((T^2+8*T-16)*D a + T*(T^2-16)*D (D a)) := by
    simp [H, init]
  rw [h0]
  unfold pivot
  ring

end NormalSeries

open NormalSeries

set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_11704_c2.main := by
  intro F _ _ T κ D a reg
  let g := solutionAt T κ D a
  have init : g 0 = a := by unfold g; rw [solutionAt]
  have nz (n : ℕ) : pivot T D a * ((n+1 : ℕ) : F)^2 ≠ 0 :=
    mul_ne_zero reg (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
  have solved (n : ℕ) : equation T κ D g n = 0 := by
    let h := fun i => if i ≤ n then g i else 0
    have hist : ∀ i ≤ n, h i = g i := fun i hi => if_pos hi
    have row := triangular T κ D a n g h init hist
    have recu : g (n+1) = -equation T κ D h n / (pivot T D a * ((n+1 : ℕ) : F)^2) := by
      unfold g
      rw [solutionAt]
      rfl
    have slope := (eq_div_iff (nz n)).mp recu
    rw [show h (n+1) = 0 by simp [h]] at row
    linear_combination -row + slope
  refine ⟨g, ⟨init, solved⟩, ?_⟩
  rintro h ⟨hi, heq⟩
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hi.trans init.symm
    | succ n =>
      have row := triangular T κ D a n g h init (fun i hi => ih i (by omega))
      rw [heq n, solved n, sub_self] at row
      exact sub_eq_zero.mp ((mul_eq_zero.mp row.symm).resolve_left (nz n))
