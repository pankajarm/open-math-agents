import OMAStatements.S_mo_309111

theorem OMA.solution : type_of% @OMA.S_mo_309111.main := by
  classical
  intro R X1 X2 Y1 Y2 _ _ _ _ f1 f2 A1 A2 φ
  have back : (∀ p x, f1 x ∈ A1 p → f2 (φ x) ∈ A2 p) →
      ∀ p n, ∀ c ∈ OMA.S_mo_309111.Filt (R := R) f2 (A2 p) n,
        OMA.S_mo_309111.pull φ n c ∈ OMA.S_mo_309111.Filt f1 (A1 p) n := by
    intro h p n c hc s hs
    exact hc (φ.comp s) (fun t => h p _ (hs t))
  have comm : ∀ n (c : OMA.S_mo_309111.Simp n X2 → R),
      OMA.S_mo_309111.coboundary n (OMA.S_mo_309111.pull φ n c) =
        OMA.S_mo_309111.pull φ (n + 1) (OMA.S_mo_309111.coboundary n c) := by
    intro n c
    rfl
  refine ⟨⟨fun h => ?_, back⟩, comm, ?_, ?_, ?_⟩
  · intro p x hx
    by_contra hne
    let c : OMA.S_mo_309111.Simp 0 X2 → R :=
      fun s => if ∀ t, f2 (s t) ∈ A2 p then 0 else 1
    have hc : c ∈ OMA.S_mo_309111.Filt (R := R) f2 (A2 p) 0 := by
      intro s hs
      simp only [c, if_pos hs]
    have := h p 0 c hc (ContinuousMap.const _ x) (fun t => hx)
    simp only [OMA.S_mo_309111.pull, c] at this
    rw [if_neg] at this
    · exact one_ne_zero this
    · intro hall
      exact hne (hall (Classical.arbitrary _))
  · intro p n c hc s hs
    simp only [OMA.S_mo_309111.coboundary]
    apply Finset.sum_eq_zero
    intro i _
    rw [hc _ (fun t => hs _), mul_zero]
  · intro h p q n b hb hcb
    refine ⟨back h q n b hb, ?_⟩
    rw [comm]
    exact back h p (n + 1) _ hcb
  · intro ψ hψ hA p x hx
    rw [hψ]
    exact hA p hx
