import OMAStatements.S_arxiv_1911_03687
import Mathlib

namespace OMA.W211

open Filter Topology OMA.S_arxiv_1911_03687

noncomputable def net : Network 1 2 where
  input := ![![1], ![1]]
  output := ![![2], ![0]]
  rate := fun _ => 1
  rate_pos := fun _ => one_pos
  changes := by
    intro i
    fin_cases i
    · intro h
      have := congrFun h 0
      simp at this
    · intro h
      have := congrFun h 0
      simp at this

lemma field_zero (x : State 1) : field net x = 0 := by
  funext j
  simp [field, flux, change, Fin.sum_univ_two, net]
  ring

lemma stable (a : State 1) : IsStable net a := by
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro T hT u hu h0 hδ t ht
  have hc : ∀ s ∈ Set.Icc (0:ℝ) T, u s = u 0 := by
    apply constant_of_has_deriv_right_zero
    · intro s hs
      exact (hu s hs).2.continuousWithinAt
    · intro s hs
      have h1 := (hu s (Set.Ico_subset_Icc_self hs)).2
      rw [field_zero] at h1
      apply h1.mono_of_mem_nhdsWithin
      exact mem_of_superset (Icc_mem_nhdsGE hs.2) (Set.Icc_subset_Icc_left hs.1)
  rw [hc t ht]
  exact hδ

end OMA.W211

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_03687.main) := by
  intro h
  let a : OMA.S_arxiv_1911_03687.State 1 := fun _ => 1
  have ha : a ∈ OMA.S_arxiv_1911_03687.positive 1 := fun _ => one_pos
  obtain ⟨f, B, -, -, -, δ, hδ, hatt⟩ :=
    h 1 2 one_pos two_pos OMA.W211.net a ha (OMA.W211.field_zero a) (OMA.W211.stable a)
  let x : OMA.S_arxiv_1911_03687.State 1 := fun _ => 1 + δ / 2
  have hx : x ∈ OMA.S_arxiv_1911_03687.positiveClass OMA.W211.net a := by
    refine ⟨fun _ => by positivity, ?_⟩
    have : x - a = (δ / 2) • OMA.S_arxiv_1911_03687.change OMA.W211.net 0 := by
      funext j
      simp [x, a, OMA.S_arxiv_1911_03687.change, OMA.W211.net]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hn : ‖x - a‖ < δ := by
    have : x - a = fun _ => δ / 2 := by
      funext j
      simp [x, a]
    have hc : ‖(fun _ : Fin 1 => δ / 2)‖ = ‖δ / 2‖ := pi_norm_const (δ / 2)
    rw [this, hc, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hsol : OMA.S_arxiv_1911_03687.IsForwardSolution OMA.W211.net x (fun _ => x) := by
    refine ⟨rfl, fun t _ => ⟨fun _ => by positivity, ?_⟩⟩
    rw [OMA.W211.field_zero]
    exact hasDerivWithinAt_const _ _ _
  have ht := (hatt x hx hn).2 _ hsol
  rw [tendsto_const_nhds_iff] at ht
  have := congrFun ht 0
  simp [x, a] at this
  linarith
