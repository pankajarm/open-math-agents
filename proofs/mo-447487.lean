import OMAStatements.S_mo_447487
import Mathlib
-- Credit: @pankajarm

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_447487.main := by
  intro V _ _ G _ d hreg
  refine ⟨?_, ?_⟩
  · funext v
    have := SimpleGraph.adjMatrix_mulVec_const_apply (α := ℝ) (G := G) (a := 1) (v := v)
    have e : (fun _ : V => (1:ℝ)) = Function.const V 1 := rfl
    rw [e, this, hreg v]
    simp
  · intro μ x hx hμ
    have hne : Nonempty V := by
      by_contra h
      apply hx
      funext v
      exact absurd ⟨v⟩ h
    obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ (fun w => |x w|) Finset.univ_nonempty
    have hpos : 0 < |x v| := by
      by_contra h
      apply hx
      funext w
      have := hv w (Finset.mem_univ _)
      have : |x w| = 0 := le_antisymm (by push Not at h; linarith) (abs_nonneg _)
      simpa using this
    have key := congrFun hμ v
    rw [SimpleGraph.adjMatrix_mulVec_apply] at key
    simp only [Pi.smul_apply, smul_eq_mul] at key
    have hb : |∑ u ∈ G.neighborFinset v, x u| ≤ d * |x v| := by
      calc |∑ u ∈ G.neighborFinset v, x u| ≤ ∑ u ∈ G.neighborFinset v, |x u| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ G.neighborFinset v, |x v| :=
            Finset.sum_le_sum (fun u _ => hv u (Finset.mem_univ _))
        _ = d * |x v| := by
            rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, hreg v]
    rw [key, abs_mul] at hb
    exact le_of_mul_le_mul_right hb hpos
