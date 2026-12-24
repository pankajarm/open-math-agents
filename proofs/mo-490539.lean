import OMAStatements.S_mo_490539

theorem OMA.solution : type_of% @OMA.S_mo_490539.main := by
  intro g d hdg M B hB
  classical
  have hz : ∀ a : M, ∃ i : Fin g, a.val i = 0 := by
    intro a
    by_contra hc
    push Not at hc
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin g)), 1 ≤ a.val i := fun i _ => Nat.one_le_iff_ne_zero.mpr (hc i)
    have := Finset.card_nsmul_le_sum _ _ 1 h1
    simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    have h2 : (∑ i, a.val i) = d := a.property
    have h3 : g ≤ ∑ i, a.val i := this
    omega
  choose f hf using hz
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i : Fin g, (fun a => if f a = i then v a else 0) := by
    funext a
    simp [Finset.sum_apply]
  rw [hv]
  refine Submodule.sum_mem _ (fun i _ => hB i _ ?_)
  intro a ha
  by_cases h : f a = i
  · subst h; exact absurd (hf a) ha
  · simp [h]
