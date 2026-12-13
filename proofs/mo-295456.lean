import OMAStatements.S_mo_295456
import Mathlib
-- Credit: @pankajarm

theorem OMA.sol_aux_295456 {X : Type*} [MetricSpace X] (I F : Set X)
    (hI : IsPreconnected I) (hF : IsClosed F)
    (hloc : ∀ t₀ ∈ I, ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ I, dist s t₀ < δ → s ∉ F → t₀ ∉ F) :
      (∃ U : Set X, IsOpen U ∧ F ∩ I = U ∩ I) ∧
      (F ∩ I = ∅ ∨ I ⊆ F) ∧
      ((∃ s ∈ I, s ∉ F) → Disjoint F I) ∧
      ((∃ t₀ ∈ I, t₀ ∈ F) → I ⊆ F) := by
  choose! δ hδ hprop using hloc
  set U : Set X := ⋃ t ∈ F ∩ I, Metric.ball t (δ t) with hU
  have hUo : IsOpen U := isOpen_biUnion fun t _ => Metric.isOpen_ball
  have hEq : F ∩ I = U ∩ I := by
    ext s
    constructor
    · rintro ⟨hsF, hsI⟩
      refine ⟨?_, hsI⟩
      exact Set.mem_biUnion ⟨hsF, hsI⟩ (Metric.mem_ball_self (hδ s hsI))
    · rintro ⟨hsU, hsI⟩
      refine ⟨?_, hsI⟩
      obtain ⟨t, ⟨htF, htI⟩, hst⟩ := Set.mem_iUnion₂.mp hsU
      by_contra hsF
      exact hprop t htI s hsI (Metric.mem_ball.mp hst) hsF htF
  have h2 : F ∩ I = ∅ ∨ I ⊆ F := by
    rcases isPreconnected_iff_subset_of_disjoint.mp hI U Fᶜ hUo hF.isOpen_compl
      (by
        intro s hs
        by_cases hsF : s ∈ F
        · left
          have : s ∈ U ∩ I := hEq ▸ ⟨hsF, hs⟩
          exact this.1
        · right; exact hsF)
      (by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hsI hsU hsF
        have : s ∈ F ∩ I := hEq ▸ ⟨hsU, hsI⟩
        exact hsF this.1) with h | h
    · right
      intro s hs
      have : s ∈ F ∩ I := hEq ▸ ⟨h hs, hs⟩
      exact this.1
    · left
      ext s
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hsF hsI
      exact h hsI hsF
  refine ⟨⟨U, hUo, hEq⟩, h2, ?_, ?_⟩
  · rintro ⟨s, hsI, hsF⟩
    rcases h2 with h | h
    · exact Set.disjoint_iff_inter_eq_empty.mpr h
    · exact absurd (h hsI) hsF
  · rintro ⟨t, htI, htF⟩
    rcases h2 with h | h
    · exact absurd (show t ∈ F ∩ I from ⟨htF, htI⟩) (by rw [h]; exact id)
    · exact h

theorem OMA.solution : type_of% @OMA.S_mo_295456.main := by
  intro X _ I F hI hF hloc
  exact OMA.sol_aux_295456 I F hI hF hloc
