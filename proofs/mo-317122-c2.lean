import OMAStatements.S_mo_317122_c2
open Polynomial InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_317122_c2.main := by
  classical
  intro E _ _ _ P L hp u
  have hs := IsAlgClosed.eval_surjective hp
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have ha : AnalyticAt ℂ (fun t => P.eval t) z :=
      AnalyticOnNhd.eval_polynomial P z hz
    exact ha.harmonicAt.comp_CLM L
  · ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨P.eval z, rfl⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨z, hz⟩ := hs w
      exact ⟨z, congrArg L hz⟩
  · intro w
    have hne : P - C w ≠ 0 := by
      intro he
      apply hp
      rw [sub_eq_zero.mp he, natDegree_C]
    have hroots (hi : Function.Injective L) (z : ℂ) :
        u z = L w ↔ z ∈ (P - C w).roots := by
      rw [mem_roots hne, IsRoot.def, eval_sub, eval_C, sub_eq_zero]
      exact hi.eq_iff
    have hline (hn : ¬ Function.Injective L) :
        ∃ s : ℝ → ℂ, Function.Injective s ∧ ∀ r, u (s r) = L w := by
      unfold Function.Injective at hn
      push Not at hn
      obtain ⟨a, b, hab, hne'⟩ := hn
      have hzero : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
      choose s es using fun r : ℝ => hs (w + r • (a - b))
      refine ⟨s, ?_, ?_⟩
      · intro r t h
        have h' := congrArg (fun z => P.eval z) h
        simp only [es] at h'
        exact smul_left_injective ℝ (sub_ne_zero.mpr hne') (add_left_cancel h')
      · intro r
        dsimp [u]
        rw [show P.eval (s r) = w + r • (a - b) from es r, map_add, map_smul, hzero, smul_zero, add_zero]
    refine ⟨⟨?_, ?_⟩, fun hi => ⟨?_, hroots hi⟩, hline⟩
    · intro hfin
      by_contra hn
      obtain ⟨s, hs', he⟩ := hline hn
      exact Set.infinite_of_injective_forall_mem hs' he hfin
    · intro hi
      apply (P - C w).roots.toFinset.finite_toSet.subset
      intro z hz
      exact Multiset.mem_toFinset.mpr ((hroots hi z).mp hz)
    · rw [← (IsAlgClosed.splits (P - C w)).natDegree_eq_card_roots, natDegree_sub_C]
