import OMAStatements.S_mo_248923

theorem OMA.solution : type_of% @OMA.S_mo_248923.main := by
  intro f N
  induction N with
  | zero => simp
  | succ n ih =>
    have h : ∑ i ∈ Finset.range n, f i * f (i + (n - i)) = (∑ i ∈ Finset.range n, f i) * f n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i + (n - i) = n := by
        have := Finset.mem_range.mp hi; omega
      rw [this]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (fun j => ∑ i ∈ Finset.range j, f i * f (i + (j - i))), h]
    rw [add_sq, ih]
    ring
