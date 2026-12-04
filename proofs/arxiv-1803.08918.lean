import OMAStatements.S_arxiv_1803_08918
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08918.main := by
  intro n l forms
  set I := OMA.S_arxiv_1803_08918.smallIdeal forms with hI
  set J := OMA.S_arxiv_1803_08918.largeIdeal forms with hJ
  let f0 : MvPolynomial (Fin n ⊕ Bool) ℂ →ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ I) :=
    (Ideal.Quotient.mkₐ ℂ I).comp (aeval (Sum.elim X forms))
  let g0 : MvPolynomial (Fin n) ℂ →ₐ[ℂ] (MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ J) :=
    (Ideal.Quotient.mkₐ ℂ J).comp (rename Sum.inl)
  have hren : ∀ p : MvPolynomial (Fin n) ℂ,
      aeval (Sum.elim X forms) (rename Sum.inl p) = p := by
    intro p
    rw [aeval_rename, Sum.elim_comp_inl, aeval_X_left_apply]
  have hJ1 : ∀ b, rename Sum.inl (forms b) - X (Sum.inr b) ∈ J := fun b =>
    Ideal.subset_span (Set.mem_union_right _ ⟨b, rfl⟩)
  have hJ2 : ∀ v, (X v : MvPolynomial (Fin n ⊕ Bool) ℂ) ^ 2 ∈ J := fun v =>
    Ideal.subset_span (Set.mem_union_left _ ⟨v, rfl⟩)
  have hf : J ≤ RingHom.ker f0 := by
    rw [hJ, OMA.S_arxiv_1803_08918.largeIdeal, Ideal.span_le]
    rintro a (⟨i, rfl⟩ | ⟨b, rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker]
      simp only [f0, AlgHom.comp_apply, map_pow, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      rcases i with i | b
      · simp only [Sum.elim_inl]
        exact Ideal.subset_span (Set.mem_union_left _ ⟨i, rfl⟩)
      · simp only [Sum.elim_inr]
        exact Ideal.subset_span (Set.mem_union_right _ ⟨b, rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker]
      simp only [f0, AlgHom.comp_apply, map_sub, hren, aeval_X, Sum.elim_inr, sub_self]
  have hg : I ≤ RingHom.ker g0 := by
    rw [hI, OMA.S_arxiv_1803_08918.smallIdeal, Ideal.span_le]
    rintro a (⟨i, rfl⟩ | ⟨b, rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker]
      simp only [g0, AlgHom.comp_apply, map_pow, rename_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact hJ2 _
    · simp only [SetLike.mem_coe, RingHom.mem_ker]
      simp only [g0, AlgHom.comp_apply, map_pow, Ideal.Quotient.mkₐ_eq_mk]
      have : (rename Sum.inl (forms b)) ^ 2 =
          (rename Sum.inl (forms b) - X (Sum.inr b)) * (rename Sum.inl (forms b) + X (Sum.inr b))
            + (X (Sum.inr b) : MvPolynomial (Fin n ⊕ Bool) ℂ) ^ 2 := by ring
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, this]
      exact J.add_mem (J.mul_mem_right _ (hJ1 b)) (hJ2 _)
  let φ := Ideal.Quotient.liftₐ J f0 (fun a ha => hf ha)
  let ψ := Ideal.Quotient.liftₐ I g0 (fun a ha => hg ha)
  have hφ : ∀ p, φ (Ideal.Quotient.mk J p) = f0 p := fun p => rfl
  have hψ : ∀ p, ψ (Ideal.Quotient.mk I p) = g0 p := fun p => rfl
  refine ⟨AlgEquiv.ofAlgHom ψ φ ?_ ?_⟩
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hφ, AlgHom.id_apply]
    simp only [f0, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hψ, aeval_X]
    rcases v with i | b
    · simp [g0]
    · simp only [g0, Sum.elim_inr, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq]
      exact hJ1 b
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hψ, AlgHom.id_apply]
    simp only [g0, f0, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hφ, hren]
