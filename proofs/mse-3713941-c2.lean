import OMAStatements.S_mse_3713941_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mse_3713941_c2

private theorem step (x : ℝ) (h : 1 ≤ x) :
    lo x < 1/(x+1)^3 + lo (x+1) ∧ 1/(x+1)^3 + hi (x+1) < hi x := by
  have hx : 0 < x := by linarith
  have e : 1/(x+1)^3 + lo (x+1) - lo x =
      1/(x^2*(x+1)^3*(x+2)^2) := by
    unfold lo
    rw [show x+1+1=x+2 by ring]
    field_simp
    ring
  have f : hi x - (1/(x+1)^3 + hi (x+1)) =
      4/(3*x^3*(x+1)^3*(x+2)^3) := by
    unfold hi lo
    rw [show x+1+1=x+2 by ring]
    field_simp
    ring
  constructor <;> apply sub_pos.mp
  · rw [e]
    positivity
  · rw [f]
    positivity

private theorem est (x : ℝ) (h : 1 ≤ x) : 0 ≤ hi x ∧ lo x ≤ 1/x := by
  have hx : 0 < x := by linarith
  constructor
  · unfold hi lo
    apply add_nonneg _ (by positivity)
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg (x*(x+1)-1),show 1 ≤ x*(x+1) by nlinarith]
  · unfold lo
    apply le_trans (sub_le_self _ (by positivity))
    apply one_div_le_one_div_of_le hx
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mse_3713941_c2.main := by
  have hx (n : ℕ) : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have steps : ∀ n : ℕ, low n < low (n+1) ∧ high (n+1) < high n := by
    intro n
    obtain ⟨a,b⟩ := step _ (hx n)
    unfold low high
    rw [cubes,Nat.cast_add,Nat.cast_one]
    rw [show (n:ℝ)+1+1=n+2 by ring] at a b ⊢
    constructor <;> linarith only [a,b]
  have ml : Monotone low := monotone_nat_of_le_succ (fun n => (steps n).1.le)
  have mh : Antitone high := antitone_nat_of_succ_le (fun n => (steps n).2.le)
  have mc : Monotone cubes := monotone_nat_of_le_succ (by
    intro n
    rw [cubes]
    exact le_add_of_nonneg_right (by positivity))
  have bound (n : ℕ) : high n ∈ upperBounds (Set.range cubes) := by
    rintro x ⟨m,rfl⟩
    let k := max n m
    have hk : cubes k ≤ high k := le_add_of_nonneg_right (est _ (hx k)).1
    exact (mc (le_max_right n m)).trans (hk.trans (mh (le_max_left n m)))
  let z := sSup (Set.range cubes)
  have lub : IsLUB (Set.range cubes) z :=
    isLUB_csSup (Set.range_nonempty cubes) ⟨_,bound 0⟩
  have lower (n : ℕ) : low n ≤ z := by
    by_contra h
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge h))
    let k := max n m
    have hk : 1/((k:ℝ)+1) ≤ 1/((m:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity)
        (by linarith [show (m:ℝ) ≤ k by exact Nat.cast_le.mpr (le_max_right n m)])
    have a := ml (le_max_left n m)
    change low n ≤ low k at a
    have b : cubes k ≤ z := lub.1 (Set.mem_range_self k)
    have c := (est _ (hx k)).2
    change low n ≤ cubes k + lo ((k:ℝ)+1) at a
    linarith only [hm,hk,a,b,c]
  refine ⟨z,lub,fun n => ⟨(steps n).1,?_,?_,(steps n).2,?_⟩⟩
  · exact lt_of_lt_of_le (steps (n+1)).1 (lower _)
  · exact lt_of_le_of_lt (lub.2 (bound (n+1+1))) (steps (n+1)).2
  · unfold low high hi
    rw [show (n:ℝ)+1+1=n+2 by ring]
    ring
