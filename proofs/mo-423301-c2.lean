import OMAStatements.S_mo_423301_c2
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

open OMA.S_mo_423301_c2 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_423301_c2.main := by
  intro _ _ _ I J Test ρ b σ p hI hp hp0 hw t a ht ha
  let q : Density := fun z => if z = (t,a) then p (t,a) + 1 else p z
  have he (s x : ℝ) (hx : x ≠ a) : p (s,x) = q (s,x) := by
    simp [q,hx]
  have hlt : p (t,a) < q (t,a) := by simp [q]
  refine ⟨q, ?_, ?_, ?_, ?_, ?_, ?_, hlt, ?_⟩
  · exact Measurable.ite (MeasurableSet.singleton (t,a)) measurable_const hp
  · intro z
    by_cases hz : z = (t,a)
    · subst z
      exact (hp0 _).trans hlt.le
    · simpa [q,hz] using hp0 z
  · intro r hr f hf
    obtain ⟨v, h, hleft, hright, hj⟩ := hw r hr f hf
    refine ⟨v, h, hI a _ _ _ ?_ hleft, ?_, hj⟩
    · intro x hx
      rw [he _ x hx]
    · intro s hs
      apply hI a _ _ _ _ (hright s hs)
      intro x hx
      rw [he _ x hx]
  · intro s v
    exact ⟨hI a _ _ v (he s), hI a _ _ v (fun x hx => (he s x hx).symm)⟩
  · intro x
    simp [q, ht.ne]
  · intro s
    exact (he s 0 ha.ne).symm
  · intro hc hd
    have hp' : Tendsto (fun x => p (t,x)) (𝓝[≠] a) (𝓝 (p (t,a))) :=
      hc.continuousWithinAt
    have hq' : Tendsto (fun x => q (t,x)) (𝓝[≠] a) (𝓝 (q (t,a))) :=
      hd.continuousWithinAt
    have same : (fun x => p (t,x)) =ᶠ[𝓝[≠] a] (fun x => q (t,x)) :=
      eventually_mem_nhdsWithin.mono fun x hx => he t x hx
    exact hlt.ne (tendsto_nhds_unique (hp'.congr' same) hq')
