import OMAStatements.S_mo_374299
import Mathlib

open Filter Topology OMA.S_mo_374299 in
theorem OMA.solution : type_of% @OMA.S_mo_374299.main := by
  intro G _ _ d hd hmul ⟨u, hu⟩
  refine ⟨?_, ?_⟩
  · intro z g h
    simp only [coeff, hmul]
    exact zpow_add₀ (Circle.coe_ne_zero z) _ _
  · intro I l a z
    constructor
    · intro ht K hK ε hε
      have hfin : (d '' K).Finite := (hK.image hd).finite_of_discrete
      have : ∀ᶠ i in l, ∀ n ∈ d '' K, dist ((a i : ℂ) ^ n) ((z : ℂ) ^ n) < ε := by
        rw [hfin.eventually_all]
        intro n _
        have hc : Tendsto (fun i => (a i : ℂ) ^ n) l (𝓝 ((z : ℂ) ^ n)) :=
          ht.zpow₀ n (Or.inl (Circle.coe_ne_zero z))
        exact Metric.tendsto_nhds.mp hc ε hε
      filter_upwards [this] with i hi g hg c hc
      have h1 := hi (d g) (Set.mem_image_of_mem d hg)
      rw [dist_eq_norm] at h1 ⊢
      rw [← sub_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hc) h1
    · intro h
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [h {u} isCompact_singleton ε hε] with i hi
      have := hi u rfl 1 (by simp)
      simpa [coeff, hu] using this
