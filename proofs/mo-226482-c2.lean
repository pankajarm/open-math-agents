import OMAStatements.S_mo_226482_c2
open OMA.S_mo_226482_c2

theorem OMA.solution : type_of% @OMA.S_mo_226482_c2.main := by
  intro U hfree
  constructor
  · intro h X hx
    let Y := Σ k : ℕ, ∀ i : ℕ, i < k → X i
    have hfinite (n : ℕ) : Nonempty (∀ i : ℕ, i < n → X i) := by
      induction n with
      | zero => exact ⟨fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
      | succ n ih =>
        obtain ⟨f⟩ := ih
        obtain ⟨x⟩ := hx n
        exact ⟨fun i hi => if he : i = n then he.symm ▸ x else
          f i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) he)⟩
    have row (n : ℕ) : ∃ y : Y, y.1 = n := by
      obtain ⟨s⟩ := hfinite n
      exact ⟨⟨n,s⟩, rfl⟩
    obtain ⟨s,hs⟩ := h Y (fun n y => y.1 = n) row
    have reach (i : ℕ) : ∃ n, i < (s n).1 := by
      obtain ⟨n,hn,hi⟩ := hfree _ hs i
      change (s n).1 = n at hn
      refine ⟨n, ?_⟩
      rw [hn]
      exact hi
    exact ⟨fun i => (s (Nat.find (reach i))).2 i (Nat.find_spec (reach i))⟩
  · intro h Y R hR
    have hr (n : ℕ) : Nonempty {y : Y // R n y} := by
      obtain ⟨y,hy⟩ := hR n
      exact ⟨⟨y,hy⟩⟩
    obtain ⟨f⟩ := h _ hr
    exact ⟨fun n => (f n).1, U.toFilter.sets_of_superset U.toFilter.univ_sets
      (fun n _ => (f n).2)⟩
