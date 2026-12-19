import OMAStatements.S_mo_115003

theorem OMA.solution : type_of% @OMA.S_mo_115003.main := by
  intro a r hr0 hr1 h
  have key : ∀ n, |a n| ≤ r ^ n * |a 0| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        refine (h n).trans ?_
        have : r * |a n| ≤ r * (r ^ n * |a 0|) := by
          exact mul_le_mul_of_nonneg_left ih hr0
        calc r * |a n| ≤ r * (r ^ n * |a 0|) := this
          _ = r ^ (n + 1) * |a 0| := by ring
  refine ⟨key, ?_⟩
  have hp : Filter.Tendsto (fun n : ℕ => r ^ n * |a 0|) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const |a 0|
    simpa using this
  exact squeeze_zero_norm (fun n => by simpa using key n) hp
