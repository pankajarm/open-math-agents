import OMAStatements.S_mo_109636_c2
import Mathlib.Order.WellFounded

open OMA.S_mo_109636_c2

theorem OMA.solution : type_of% @OMA.S_mo_109636_c2.main := by
  intro j κ mono move
  have compare (x y : Stage) :
      below j (atStage j x) (atStage j y) ↔
        ∃ N : ℕ, ∀ n ≥ N, run j x n < run j y n := by
    constructor
    · rintro ⟨u,v,hu,hv,N,h⟩
      obtain ⟨U,hU⟩ : ∃ U : ℕ, ∀ n ≥ U, run j u n = run j x n := Quotient.exact hu
      obtain ⟨V,hV⟩ : ∃ V : ℕ, ∀ n ≥ V, run j v n = run j y n := Quotient.exact hv
      refine ⟨U+V+N, ?_⟩
      intro n hn
      rw [← hU n (by omega), ← hV n (by omega)]
      exact h n (by omega)
    · exact fun h => ⟨x,y,rfl,rfl,h⟩
  have start (n : ℕ) : run j (n, κ) n = κ := by
    cases n <;> simp [run]
  have desc (m : ℕ) : below j (atStage j (m+1, κ)) (atStage j (m, κ)) := by
    apply (compare _ _).2
    refine ⟨m+1, ?_⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [start, run, if_pos (le_refl m), start]
      exact move m
    | succ n hn ih =>
      simp only [run, if_pos hn,
        if_pos (show m ≤ n by omega)]
      exact mono n ih
  refine ⟨compare, desc, ?_⟩
  intro hw
  exact (wellFounded_iff_isEmpty_descending_chain.mp hw).false
    ⟨fun n => atStage j (n, κ), desc⟩
