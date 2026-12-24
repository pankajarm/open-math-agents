import OMAStatements.S_mo_294550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_294550.main := by
  intro A G _ act p K hK htr n z hz h1 h2 y hy
  by_cases hy0 : y = 0
  · subst hy0; exact K.zero_mem
  have hx : p^n • z ∈ K := K.nsmul_mem hz _
  have hpx : p • (p^n • z) = 0 := by
    rw [← mul_nsmul', ← pow_succ']; exact h2
  obtain ⟨g, hg⟩ := htr _ y h1 hpx hy0 hy
  exact hg ▸ hK g _ hx
