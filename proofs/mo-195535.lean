import OMAStatements.S_mo_195535
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_195535 in
theorem OMA.x217_edge (n : ℕ) :
    blockEdge n = -(1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) := by
  induction n with
  | zero => simp [blockEdge]
  | succ n ih =>
    rw [blockEdge, ih, Finset.sum_range_succ]
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp
    ring

theorem OMA.x217_hsum (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range j, (1 : ℝ) / ((i : ℝ) + 1) =
      ((k : ℝ) + 1) * ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / ((i : ℝ) + 1) - ((k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1)) (k + 1)]
    have : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
    push_cast
    field_simp
    ring

open OMA.S_mo_195535 in
theorem OMA.solution : type_of% @OMA.S_mo_195535.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    simp_rw [OMA.x217_edge]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, OMA.x217_hsum, Finset.sum_range_succ (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 1)) k]
    have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  · intro n
    rw [OMA.x217_edge]; ring
  · intro M
    have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
    obtain ⟨n, hn⟩ := (ht.eventually (Filter.eventually_gt_atTop (2 * M))).exists
    refine ⟨n, ?_⟩
    rw [OMA.x217_edge]
    have : ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) = ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := rfl
    linarith
