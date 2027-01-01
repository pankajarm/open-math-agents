import OMAStatements.S_mo_301761_c2
open OMA.S_mo_301761_c2

private lemma sameArc (H : Arcs ≃ₜ Arcs) (a b : Ends) (e : a.1 = b.1) :
    (H (pt a)).1 = (H (pt b)).1 := by
  let f : unitInterval → Fin 2 := fun t => (H (b.1,t)).1
  have hc : Continuous f := continuous_fst.comp
    (H.continuous.comp (continuous_const.prodMk continuous_id))
  unfold pt
  rw [e]
  exact PreconnectedSpace.constant (α := unitInterval) inferInstance hc

private lemma noCycle (l : Ends ≃ Ends) (H : Arcs ≃ₜ Arcs)
    (h : ∀ i, H (pt (l i)) = pt (l (step i))) : False := by
  let o : Ends := (0,0)
  obtain ⟨y,hy,hne⟩ := (show ∀ a : Ends, ∃ b : Ends, a.1 = b.1 ∧ b ≠ a by decide) (l o)
  let x := l.symm y
  have hx : l x = y := l.apply_symm_apply y
  have hxo : x ≠ o := fun e => hne (hx.symm.trans (congrArg l e))
  have H1 := sameArc H (l o) (l x) (hy.trans (congrArg Prod.fst hx.symm))
  rw [h, h] at H1
  change (l o).1 = (l (step x)).1 at H1
  have two : ∀ a b c : Ends, a ≠ b → a.1 = b.1 → a.1 = c.1 → c = a ∨ c = b := by
    decide
  have hstep : ∀ x : Ends, x ≠ o → step x ≠ o ∧ step x ≠ x := by decide
  rcases two (l o) (l x) (l (step x)) (l.injective.ne hxo.symm)
      (hy.trans (congrArg Prod.fst hx.symm)) H1 with e | e
  · exact (hstep x hxo).1 (l.injective e)
  · exact (hstep x hxo).2 (l.injective e)

theorem OMA.solution : type_of% @OMA.S_mo_301761_c2.main := by
  rintro X _ m ⟨F,h⟩
  let x : {x : ℝ // Irrational x} := ⟨Real.goldenRatio, Real.goldenRatio_irrational⟩
  have he : x.val = 1 + x.val⁻¹ := by
    change Real.goldenRatio = 1 + Real.goldenRatio⁻¹
    rw [Real.inv_goldenRatio, ← Real.one_sub_goldenRatio]
    ring
  obtain ⟨H,hH⟩ := h x x he
  let c := (F x).chart
  apply noCycle (F x).labels ((c.trans H).trans c.symm)
  intro i
  change c.symm (H ((F x).chart (pt ((F x).labels i)))) = _
  rw [hH]
  exact c.symm_apply_apply _
