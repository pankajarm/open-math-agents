import OMAStatements.S_mo_255272_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Tactic.Abel

open OMA.S_mo_255272_c2

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_255272_c2.main := by
  intro H _ _ d
  have half (x y : H) : (2:ℝ)⁻¹ • (x+y) = x + (2:ℝ)⁻¹ • (y-x) := by
    calc
      _ = (2:ℝ)⁻¹ • ((2:ℝ) • x + (y-x)) := by rw [two_smul]; congr 1; abel
      _ = _ := by rw [smul_add,smul_smul,inv_mul_cancel₀ two_ne_zero,one_smul]
  have eq (n : ℕ) (W : Path d ℝ) (P : Path d H) :
      symmSum n W P = left n W P + (2:ℝ)⁻¹ • trace (bracket n W P) := by
    unfold symmSum left trace bracket
    simp only [half, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    exact smul_comm _ _ _
  refine ⟨eq,?_,?_⟩
  · intro A C ortho
    unfold trace rotate
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul,ortho]
    simp [ite_smul]
  intro _ _ sc n W P I C hi hc
  let B := fun (m : ℕ) => bracket (n m) (W m) (P m)
  have tsum (s : Finset (Fin d)) :
      Tendsto (fun m => ∑ i ∈ s, B m i i) atTop (𝓝 (∑ i ∈ s, C i i)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
    | @insert i s h ih =>
      simp only [Finset.sum_insert h]
      exact (hc i i).add ih
  simp_rw [eq]
  exact hi.add ((sc.tendsto _).comp (tsum Finset.univ))
