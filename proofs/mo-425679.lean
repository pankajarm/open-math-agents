import OMAStatements.S_mo_425679
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_425679.main := by
  intro h
  let g : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun ε => (OMA.S_mo_425679.p ε, OMA.S_mo_425679.q)
  have gc : Continuous g := by
    refine Continuous.prodMk ?_ continuous_const
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [OMA.S_mo_425679.p] <;> fun_prop
  have hmem : ∀ ε : ℝ, 0 < ε → ε < 1 / 8 → g ε ∈ OMA.S_mo_425679.deletedTriangle := by
    intro ε h0 h1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> simp [g, OMA.S_mo_425679.p] <;> linarith
    · simp [g, OMA.S_mo_425679.p, Fin.sum_univ_three]; ring
    · intro i; fin_cases i <;> simp [g, OMA.S_mo_425679.q] <;> norm_num
    · simp [g, OMA.S_mo_425679.q, Fin.sum_univ_three]; norm_num
    · intro he
      have := congrFun he 0
      simp [g, OMA.S_mo_425679.p, OMA.S_mo_425679.q] at this
      try norm_num at this
  have hval : ∀ ε : ℝ, 0 < ε → ε < 1 / 8 → 1 / 3 ≤ OMA.S_mo_425679.beta (g ε) 1 := by
    intro ε h0 h1
    simp only [g, OMA.S_mo_425679.beta, OMA.S_mo_425679.p, OMA.S_mo_425679.q, Fin.sum_univ_three]
    simp
    have a1 : (1:ℝ) / 4 < 5 / 12 := by norm_num
    have a2 : ¬ ((5:ℝ) / 12 < 4⁻¹ - ε) := by intro hh; norm_num at hh; linarith
    have a4 : (4:ℝ)⁻¹ < 5 / 12 := by norm_num
    rw [if_pos h0, if_pos a4, if_neg a2]
    rw [le_div_iff₀ (by norm_num; linarith)]
    norm_num
    linarith
  have hzero : OMA.S_mo_425679.beta (g 0) 1 = 0 := by
    simp [g, OMA.S_mo_425679.beta, OMA.S_mo_425679.p, OMA.S_mo_425679.q]
  have tg : Tendsto g (𝓝[>] 0) (𝓝[OMA.S_mo_425679.deletedTriangle] (g 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(gc.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
    have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioo (0:ℝ) (1 / 8) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [this] with ε hε using hmem ε hε.1 hε.2
  have t2 := ((continuous_apply 1).tendsto _).comp (h.tendsto.comp tg)
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), (1:ℝ) / 3 ≤ ((fun f : Fin 3 → ℝ => f 1) ∘ OMA.S_mo_425679.beta ∘ g) ε := by
    have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioo (0:ℝ) (1 / 8) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [this] with ε hε using hval ε hε.1 hε.2
  have := ge_of_tendsto t2 hev
  simp only [g] at this hzero
  rw [hzero] at this
  norm_num at this
