import OMAStatements.S_mo_227870_c2
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Sequences

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_227870_c2.main := by
  intro E _ _
  constructor
  · intro L hL
    constructor
    · rw [Set.range_const, isClosed_singleton.closure_eq]
      exact isCompact_singleton
    · intro h
      exact hL (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h))
  intro D L S hS hK
  have ev (ψ : E) : Continuous (fun T : E →L[ℝ] ℝ => T ψ) :=
    continuous_id.clm_apply continuous_const
  constructor
  · intro h
    have hD : Tendsto D atTop (𝓝 L) := by
      refine tendsto_of_subseq_tendsto fun r hr => ?_
      obtain ⟨T, _, s, hs, ht⟩ := hK.tendsto_subseq (x := D ∘ r)
        (fun n => subset_closure (Set.mem_range_self (r n)))
      have hEq : Set.EqOn T L S := by
        intro ψ hψ
        exact tendsto_nhds_unique (((ev ψ).tendsto T).comp ht)
          ((h ψ hψ).comp (hr.comp hs.tendsto_atTop))
      have hTL : T = L := ContinuousLinearMap.ext fun ψ =>
        hEq.closure T.continuous L.continuous (hS ψ)
      subst T
      exact ⟨s, ht⟩
    refine ⟨hD, ?_, fun n ψ => (D n - L).le_opNorm ψ⟩
    simpa using (hD.sub (tendsto_const_nhds (x := L))).norm
  · rintro ⟨hD, _, _⟩ ψ _
    exact ((ev ψ).tendsto L).comp hD
