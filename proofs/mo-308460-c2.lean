import OMAStatements.S_mo_308460_c2
import Mathlib

namespace W6_308460

open Filter Topology

lemma second_deriv_zero (a : ℝ → ℝ) (ha : AnalyticOnNhd ℝ a Set.univ) (x₀ : ℝ)
    (h : ∀ᶠ x in 𝓝 x₀, deriv (deriv a) x = 0) : ∀ x, deriv (deriv a) x = 0 := by
  have h2 : AnalyticOnNhd ℝ (deriv (deriv a)) Set.univ := ha.deriv.deriv
  have := h2.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ x₀) h
  intro x
  simpa using this (Set.mem_univ x)

end W6_308460

theorem OMA.solution : type_of% @OMA.S_mo_308460_c2.main := by
  intro a ha hpos U hU ⟨p, hp⟩ hzero q
  have hcont : Continuous fun x : ℝ => (x, p.2) := by continuity
  have hV : IsOpen ((fun x : ℝ => (x, p.2)) ⁻¹' U) := hU.preimage hcont
  have hmem : p.1 ∈ (fun x : ℝ => (x, p.2)) ⁻¹' U := by simpa using hp
  have hev : ∀ᶠ x in nhds p.1, deriv (deriv a) x = 0 := by
    filter_upwards [hV.mem_nhds hmem] with x hx
    have hg := hzero _ hx
    simp only [OMA.S_mo_308460_c2.gauss] at hg
    have hne : a x ≠ 0 := (hpos x).ne'
    rw [div_eq_zero_iff] at hg
    rcases hg with hg | hg
    · simpa using hg
    · exact absurd hg hne
  have hall := W6_308460.second_deriv_zero a ha p.1 hev
  simp [OMA.S_mo_308460_c2.gauss, hall q.1]
