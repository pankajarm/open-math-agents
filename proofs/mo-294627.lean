import OMAStatements.S_mo_294627
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_294627.main := by
  intro x hx
  set c : ℝ := x / 2 with hc
  have hc0 : 0 < c := by positivity
  have hnat : Summable (fun n : ℕ => Real.exp (-c * |((n : ℤ) : ℝ)|)) := by
    have h1 : Real.exp (-c) < 1 := by rw [← Real.exp_zero, Real.exp_lt_exp]; linarith
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le h1).congr (fun n => ?_)
    rw [← Real.exp_nat_mul]; congr 1; push_cast; rw [abs_of_nonneg (by positivity)]; ring
  have hneg : Summable (fun n : ℕ => Real.exp (-c * |((-(n : ℤ) : ℤ) : ℝ)|)) := by
    refine hnat.congr (fun n => ?_)
    push_cast; rw [abs_neg]
  have hZ : Summable (fun n : ℤ => Real.exp (-c * |(n : ℝ)|)) := Summable.of_nat_of_neg hnat hneg
  have hprod := Summable.mul_of_nonneg hZ hZ (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun q => ?_) hprod
  rw [← Real.exp_add, Real.exp_le_exp]
  have hs : (|(q.1 : ℝ)| + |(q.2 : ℝ)|) / 2 ≤ Real.sqrt ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have h1 := sq_abs (q.1 : ℝ)
    have h2 := sq_abs (q.2 : ℝ)
    nlinarith [sq_nonneg (|(q.1 : ℝ)| - |(q.2 : ℝ)|), abs_nonneg (q.1 : ℝ), abs_nonneg (q.2 : ℝ)]
  rw [hc]
  nlinarith
