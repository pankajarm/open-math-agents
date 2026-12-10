import OMAStatements.S_mo_311640
import Mathlib

open LinearMap in
theorem OMA.solution : type_of% @OMA.S_mo_311640.main := by
  intro E F G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g hf hg hrf hrg hgf
  intro H₀ H₁ H₂ i0 i1 i2
  set N : Submodule ℝ (ker g) := (range f).comap (ker g).subtype with hN
  have hNc : IsClosed (N : Set (ker g)) := hrf.preimage continuous_subtype_val
  have hRc : IsClosed ((range g : Submodule ℝ G) : Set G) := hrg
  have : T2Space ((ker g) ⧸ N) := by
    have : IsClosed (N : Set (ker g)) := hNc
    infer_instance
  have : T2Space (G ⧸ range g) := by
    have : IsClosed ((range g : Submodule ℝ G) : Set G) := hRc
    infer_instance
  have : FiniteDimensional ℝ (ker f) := i0
  have : FiniteDimensional ℝ ((ker g) ⧸ N) := i1
  have : FiniteDimensional ℝ (G ⧸ range g) := i2
  obtain ⟨π₀, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) (ker f)
  obtain ⟨σ, hσ⟩ := N.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ N)
  obtain ⟨τ, hτ⟩ := (range g).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  have hσ' : ∀ h, N.mkQ (σ h) = h := fun h => LinearMap.congr_fun hσ h
  have hτ' : ∀ h, (range g).mkQ (τ h) = h := fun h => LinearMap.congr_fun hτ h
  have hσc : Continuous σ := σ.continuous_of_finiteDimensional
  have hτc : Continuous τ := τ.continuous_of_finiteDimensional
  let d₁ : E × ((ker g) ⧸ N) →ₗ[ℝ] F × ((ker f) × (G ⧸ range g)) :=
    (f.comp (LinearMap.fst ℝ E _) + (ker g).subtype.comp (σ.comp (LinearMap.snd ℝ E _))).prod
      (((π₀ : E →ₗ[ℝ] ker f).comp (LinearMap.fst ℝ E _)).prod 0)
  let d₂ : F × ((ker f) × (G ⧸ range g)) →ₗ[ℝ] G :=
    g.comp (LinearMap.fst ℝ F _) + τ.comp ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ F _))
  have hd₁ : ∀ p : E × ((ker g) ⧸ N), d₁ p = (f p.1 + ((σ p.2 : ker g) : F), (π₀ p.1, 0)) :=
    fun p => rfl
  have hd₂ : ∀ q : F × ((ker f) × (G ⧸ range g)), d₂ q = g q.1 + τ q.2.2 := fun q => rfl
  refine ⟨d₁, d₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [hd₁]; simp
  · intro y; rw [hd₂]; simp
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, h⟩ hx
    rw [hd₁, Prod.ext_iff, Prod.ext_iff] at hx
    obtain ⟨h1, h2, -⟩ := hx
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hsN : σ h ∈ N := by
      show ((σ h : ker g) : F) ∈ range f
      exact ⟨-x, by rw [map_neg, eq_comm, ← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h1⟩
    have hh : h = 0 := by
      rw [← hσ' h]; exact (Submodule.Quotient.mk_eq_zero N).mpr hsN
    subst hh
    simp only [map_zero, Submodule.coe_zero, add_zero] at h1
    have hxk : x ∈ ker f := h1
    have := hπ ⟨x, hxk⟩
    rw [h2] at this
    have hx0 : x = 0 := by
      have := congrArg Subtype.val this
      simpa using this.symm
    rw [hx0]; rfl
  · intro q
    obtain ⟨y, h0, h2⟩ := q
    rw [hd₂]
    constructor
    · intro hq
      simp only at hq
      have hm : (range g).mkQ (g y + τ h2) = 0 := by rw [hq, map_zero]
      have hgy : (range g).mkQ (g y) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact LinearMap.mem_range_self g y
      rw [map_add, hτ', hgy, zero_add] at hm
      subst hm
      rw [map_zero, add_zero] at hq
      have hy : y ∈ ker g := hq
      set y' : ker g := ⟨y, hy⟩
      have hdiff : y' - σ (N.mkQ y') ∈ N := by
        rw [← Submodule.Quotient.eq]
        exact (hσ' (N.mkQ y')).symm
      obtain ⟨x', hx'⟩ := hdiff
      refine ⟨(x' - (π₀ x' : E) + (h0 : E), N.mkQ y'), ?_⟩
      rw [hd₁]
      have hk : f (π₀ x' : E) = 0 := (π₀ x').2
      have hk0 : f (h0 : E) = 0 := h0.2
      have hpi : π₀ (π₀ x' : E) = π₀ x' := hπ (π₀ x')
      have hpi0 : π₀ (h0 : E) = h0 := hπ h0
      simp only [map_add, map_sub, hk, hk0, hpi, hpi0]
      simp only [Prod.mk.injEq]
      refine ⟨?_, by abel, trivial⟩
      have : f x' = y - ((σ (N.mkQ y') : ker g) : F) := hx'
      rw [this]; simp [y']
    · rintro ⟨⟨x, h⟩, hxh⟩
      rw [hd₁] at hxh
      rw [← hxh]
      simp only [map_zero, add_zero, map_add, hgf]
      rw [zero_add]; exact (σ h).2
  · intro z
    have hz : z - τ ((range g).mkQ z) ∈ range g := by
      rw [← Submodule.Quotient.eq]
      exact (hτ' _).symm
    obtain ⟨y, hy⟩ := hz
    refine ⟨(y, (0, (range g).mkQ z)), ?_⟩
    rw [hd₂]; simp only; rw [hy]; abel
  · have : (d₁ : E × ((ker g) ⧸ N) → F × ((ker f) × (G ⧸ range g))) =
        fun p => (f p.1 + ((σ p.2 : ker g) : F), (π₀ p.1, 0)) := funext hd₁
    rw [this]
    refine Continuous.prodMk (hf.comp continuous_fst |>.add
      (continuous_subtype_val.comp (hσc.comp continuous_snd))) ?_
    exact Continuous.prodMk (π₀.continuous.comp continuous_fst) continuous_const
  · have : (d₂ : F × ((ker f) × (G ⧸ range g)) → G) = fun q => g q.1 + τ q.2.2 := funext hd₂
    rw [this]
    exact (hg.comp continuous_fst).add (hτc.comp (continuous_snd.comp continuous_snd))
