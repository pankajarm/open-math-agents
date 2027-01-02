import OMAStatements.S_mo_405118_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_405118_c2

theorem OMA.solution : type_of% @OMA.S_mo_405118_c2.main := by
  intro P _ M E mass flux law period
  have bound (n : Nat) (t : ℝ) : (n:ℝ) * E t ≤ M t := by
    induction n generalizing t with
    | zero => simpa using mass t
    | succ n ih =>
      have e := ih (t+P)
      rw [period] at e
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add_left e _).trans_eq (law t)
  have vanish (t : ℝ) : E t = 0 := by
    apply le_antisymm _ (flux t)
    apply le_of_not_gt
    intro pos
    obtain ⟨n, hn⟩ := exists_nat_gt (M t / E t)
    exact (not_lt_of_ge (bound n t)) ((div_lt_iff₀ pos).mp hn)
  refine ⟨vanish, ?_⟩
  intro m R ω k hm hr hw hk
  have circle (c s : ℝ) (u : c^2 + s^2 = 1) :
      power m R ω c s = 128*m^2*R^4*ω^6 := by
    calc
      _ = 128*m^2*R^4*ω^6 * (c^2+s^2)^2 := by unfold power third; ring
      _ = _ := by rw [u, one_pow, mul_one]
  refine ⟨circle, ?_⟩
  rintro ⟨t,c,s,u,e⟩
  rw [circle c s u, vanish] at e
  have h : 0 < k * (128*m^2*R^4*ω^6) := by positivity
  exact h.ne e
