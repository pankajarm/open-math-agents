import OMAStatements.S_arxiv_2302_13040
import Mathlib

namespace OMA.W219d

open OMA.S_arxiv_2302_13040

theorem zero_of (u : Component) (h1 : ContDiff ℝ ⊤ u) (h2 : HasCompactSupport u) : u = 0 := by
  have ha : AnalyticOnNhd ℝ u Set.univ := h1.analyticOnNhd
  obtain ⟨z, hz⟩ : ∃ z, z ∉ tsupport u := by
    by_contra h
    push Not at h
    exact h2.isCompact.ne_univ (Set.eq_univ_of_forall h)
  rw [notMem_tsupport_iff_eventuallyEq] at hz
  have := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) hz
  funext x
  exact this (Set.mem_univ x)

theorem eig_zero (m a b : ℝ) : eigenvalueSq m a b = 0 := by
  unfold eigenvalueSq
  convert Real.sInf_empty
  ext r
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨u, v, hc, hpos, _⟩
  rw [zero_of u hc.1 hc.2.2.1, zero_of v hc.2.1 hc.2.2.2.1] at hpos
  simp [massNormSq] at hpos

theorem aux : ∀ m a b k : ℝ, 0 ≤ m → 0 < a → 0 < b → 0 < k →
      (a * b = k ^ 2 → eigenvalueSq m k k ≤ eigenvalueSq m a b) ∧
      (a + b + Real.sqrt (a ^ 2 + b ^ 2) = (2 + Real.sqrt 2) * k →
        eigenvalueSq m k k ≤ eigenvalueSq m a b) := by
  intro m a b k _ _ _ _
  simp [eig_zero]

end OMA.W219d

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13040.main := OMA.W219d.aux
