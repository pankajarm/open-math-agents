import OMAStatements.S_arxiv_1902_06560_c2
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Module

open OMA.S_arxiv_1902_06560_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_06560_c2.main := by
  intro p G U K _ _ _ x label D cyc ord sq off
  constructor
  · intro ρ
    refine ⟨ρ x, by rw [← map_pow, ord, map_one], ?_⟩
    intro g
    obtain ⟨i, rfl⟩ := cyc g
    exact ⟨i, map_pow ρ _ _⟩
  have zeroBasis (i : Fin p) : D (unit i) = 0 := by
    let c := D (unit i) i
    have diag : D (unit i) = c • unit i := by
      funext j
      by_cases eq : i = j
      · subst j
        simp [unit, c]
      · rw [off i j (fun h => eq (label.injective h))]
        simp [unit, eq]
    have nil := sq (unit i)
    rw [diag, map_smul] at nil
    have cc : c * c = 0 := congrFun nil i
    have hc := (mul_eq_zero.mp cc).elim id id
    rw [diag, hc, zero_smul]
  intro v
  have expand : v = ∑ i, v i • (unit i : Fin p → K) := by
    funext j
    rw [Finset.sum_apply]
    simp [unit]
  rw [expand, map_sum]
  exact Finset.sum_eq_zero (fun i _ => by rw [map_smul, zeroBasis, smul_zero])
