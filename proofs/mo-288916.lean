import OMAStatements.S_mo_288916

theorem OMA.solution : type_of% @OMA.S_mo_288916.main := by
  intro R B h1 h2
  classical
  choose N hN using h1
  let M : ℕ → ℕ := fun n => Nat.findGreatest (fun m => ∀ j ≤ m, N j ≤ n) n
  have key : ∀ n, ∃ k d, R n k d ∧ d ≤ B ∧
      ((∀ j ≤ M n, N j ≤ n) → ∀ i ≤ M n, M n ≤ k i) := by
    intro n
    by_cases hq : ∀ j ≤ M n, N j ≤ n
    · obtain ⟨k, d, hR, hd, hk⟩ := hN (M n) n (hq _ le_rfl)
      exact ⟨k, d, hR, hd, fun _ => hk⟩
    · obtain ⟨k, d, hR, hd⟩ := h2 n
      exact ⟨k, d, hR, hd, fun h => absurd h hq⟩
  choose k d hR hd hk using key
  refine ⟨k, d, fun n => ⟨hR n, hd n⟩, ?_⟩
  intro i m
  set m' := max i m with hm'
  refine ⟨max m' (∑ j ∈ Finset.range (m' + 1), N j), ?_⟩
  intro n hn
  have hmn : m' ≤ n := le_trans (le_max_left _ _) hn
  have hP : ∀ j ≤ m', N j ≤ n := by
    intro j hj
    have : N j ≤ ∑ j ∈ Finset.range (m' + 1), N j :=
      Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact le_trans this (le_trans (le_max_right _ _) hn)
  have hM : m' ≤ M n := Nat.le_findGreatest hmn hP
  have hQ : ∀ j ≤ M n, N j ≤ n := by
    have := Nat.findGreatest_spec (P := fun m => ∀ j ≤ m, N j ≤ n) hmn hP
    exact this
  have := hk n hQ i (le_trans (le_max_left _ _) hM)
  exact le_trans (le_max_right i m) (le_trans hM this)
