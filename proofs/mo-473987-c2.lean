import OMAStatements.S_mo_473987_c2
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Order.Real

open OMA.S_mo_473987_c2

namespace ZeroCriterion473987

private def line : Set Sphere :=
  {w | ∀ p : ℝ × ℝ, w = ↑p → p.1 = 1 / 2}

private theorem line_closed : IsClosed line := by
  have hi : OnePoint.infty ∈ line := fun p h => (OnePoint.infty_ne_coe p h).elim
  apply (OnePoint.isClosed_iff_of_mem hi).2
  have he : ((↑) : ℝ × ℝ → Sphere) ⁻¹' line = {p : ℝ × ℝ | p.1 = 1 / 2} := by
    ext p
    constructor
    · intro h
      exact h p rfl
    · intro hp q hq
      rw [← OnePoint.coe_injective hq]
      exact hp
  rw [he]
  exact isClosed_eq continuous_fst continuous_const

end ZeroCriterion473987

open ZeroCriterion473987

theorem OMA.solution : type_of% @OMA.S_mo_473987_c2.main := by
  intro Z X _ _
  constructor
  · intro h f hc _ x hx z hz
    have hsub : zeroLocus Z f ⊆ f ⁻¹' line := by
      rintro y ⟨s, hs, hr⟩ p hp
      have ep : (s.re, s.im) = p := OnePoint.coe_injective (hs.symm.trans hp)
      rw [← ep]
      exact h s hr
    have hlim : x ∈ f ⁻¹' line := closure_minimal hsub (line_closed.preimage hc) hx
    exact hlim (z.re, z.im) hz
  · intro h z hz
    let f : X → Sphere := fun _ => ↑(z.re, z.im)
    have hp : f ⁻¹' ({OnePoint.infty} : Set Sphere) = ∅ := by
      ext x
      simp [f]
    obtain ⟨x⟩ := ‹Nonempty X›
    have hx : x ∈ zeroLocus Z f := ⟨z, rfl, hz⟩
    exact h f continuous_const (by simp [hp]) x (subset_closure hx) z rfl
