import OMAStatements.S_mo_436232
import Mathlib

theorem OMA.mo436232_search_iff {k : ℕ} (rows : List (OMA.S_mo_436232.Row k)) :
    (∀ r ∈ rows, 0 < r.1) → ∀ (b : ℕ) (v : Fin k → ℤ),
      (OMA.S_mo_436232.search rows b v = true ↔ OMA.S_mo_436232.feasible rows b v) := by
  induction rows with
  | nil =>
    intro _ b v
    simp [OMA.S_mo_436232.search, OMA.S_mo_436232.feasible]
  | cons r rs ih =>
    intro hpos b v
    obtain ⟨d, w⟩ := r
    have hd : 0 < d := hpos _ List.mem_cons_self
    have ih' := ih (fun r hr => hpos r (List.mem_cons_of_mem _ hr))
    simp only [OMA.S_mo_436232.search, OMA.S_mo_436232.feasible, List.any_eq_true,
      List.mem_range]
    constructor
    · rintro ⟨m, hm, hs⟩
      refine ⟨m, ?_, (ih' _ _).1 hs⟩
      exact (Nat.le_div_iff_mul_le hd).1 (Nat.lt_succ_iff.1 hm)
    · rintro ⟨m, hm, hs⟩
      refine ⟨m, Nat.lt_succ_iff.2 ((Nat.le_div_iff_mul_le hd).2 hm), (ih' _ _).2 hs⟩

theorem OMA.solution : type_of% @OMA.S_mo_436232.main := by
  have H := fun k rows h b v => OMA.mo436232_search_iff (k := k) rows h b v
  have hp : ∀ r ∈ OMA.S_mo_436232.seven, 0 < r.1 := by decide
  refine ⟨fun k rows b v h => H k rows h b v, ?_, ?_⟩
  · rw [← H _ _ hp]
    decide
  · rw [← H _ _ hp]
    decide
