import OMAStatements.S_mo_365429_c2
open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_365429_c2.main := by
  have rank (V : Type) [AddCommGroup V] [Module ℚ V] (h : ℵ₀ < #V) :
      Module.rank ℚ V = #V := by
    apply Module.Free.rank_eq_mk_of_infinite_lt
    simpa using h
  let I := (ℵ₁ : Cardinal.{0}).out
  have hi : #I = ℵ₁ := Cardinal.mk_out _
  have : Infinite I := infinite_iff.mpr (hi ▸ aleph0_lt_aleph_one.le)
  let W := I →₀ ℚ
  have hw : #W = ℵ₁ := by
    rw [show W = (I →₀ ℚ) from rfl, mk_finsupp_of_infinite, hi]
    simp
  have hr : Module.rank ℚ W ≤ Module.rank ℚ ℝ := by
    rw [rank W (by rw [hw]; exact aleph0_lt_aleph_one), hw, Real.rank_rat_real]
    exact aleph_one_le_continuum
  obtain ⟨f,hf⟩ := rank_le_iff_exists_linearMap.mp hr
  have hU : #(LinearMap.range f) = ℵ₁ :=
    (LinearEquiv.ofInjective f hf).toEquiv.cardinal_eq.symm.trans hw
  refine ⟨⟨_,hU⟩, ?_, ?_⟩
  · intro ch U hu
    have h : ℵ₀ < #U := aleph0_lt_mk_iff.mpr hu
    have big : #U = 𝔠 := by
      refine le_antisymm ?_ (by rw [ch]; exact aleph_one_le_iff.mpr h)
      rw [← mk_real]
      exact mk_subtype_le _
    obtain ⟨e⟩ := Module.nonempty_linearEquiv_iff_rank_eq.mpr
      (show Module.rank ℚ U = Module.rank ℚ ℝ by rw [rank U h, big, Real.rank_rat_real])
    exact ⟨e.toAddEquiv⟩
  · intro h
    obtain ⟨e⟩ := h (LinearMap.range f)
      (aleph0_lt_mk_iff.mp (by rw [hU]; exact aleph0_lt_aleph_one))
    exact mk_real.symm.trans (e.toEquiv.cardinal_eq.symm.trans hU)
