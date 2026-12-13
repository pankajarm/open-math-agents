import OMAStatements.S_mo_336174
import Mathlib
-- Credit: @pankajarm

open scoped Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_336174.main := by
  intro R _
  set I : Ideal (MvPolynomial (Fin 2) R) := Ideal.span ({MvPolynomial.X 0 + MvPolynomial.X 1,
      MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) R)) with hI
  set J : Ideal R[X] := Ideal.span ({Polynomial.X ^ 2} : Set R[X]) with hJ
  let φ : MvPolynomial (Fin 2) R →ₐ[R] R[X] ⧸ J :=
    (Ideal.Quotient.mkₐ R J).comp
      (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.X else -Polynomial.X))
  have hφ : ∀ a ∈ I, φ a = 0 := by
    intro a ha
    have : I ≤ RingHom.ker φ := by
      rw [hI, Ideal.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · simp [φ]
      · simp only [SetLike.mem_coe, RingHom.mem_ker]
        simp only [φ, AlgHom.comp_apply, map_mul, MvPolynomial.aeval_X]
        simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
        rw [Ideal.Quotient.mkₐ_eq_mk, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        have : (Polynomial.X : R[X]) * -Polynomial.X = -(Polynomial.X ^ 2) := by ring
        rw [this]
        exact J.neg_mem (Ideal.subset_span rfl)
    exact this ha
  let f := Ideal.Quotient.liftₐ I φ hφ
  let ψ : R[X] →ₐ[R] MvPolynomial (Fin 2) R ⧸ I :=
    Polynomial.aeval (Ideal.Quotient.mk I (MvPolynomial.X 0))
  have hψ : ∀ a ∈ J, ψ a = 0 := by
    intro a ha
    have : J ≤ RingHom.ker ψ := by
      rw [hJ, Ideal.span_le]
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      simp only [SetLike.mem_coe, RingHom.mem_ker]
      simp only [ψ, map_pow, Polynomial.aeval_X]
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      have : (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ 2 =
          MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.X 1) -
            MvPolynomial.X 0 * MvPolynomial.X 1 := by ring
      rw [this]
      exact I.sub_mem (I.mul_mem_left _ (Ideal.subset_span (by simp)))
        (Ideal.subset_span (by simp))
    exact this ha
  let g := Ideal.Quotient.liftₐ J ψ hψ
  have hf : ∀ x, f (Ideal.Quotient.mk I x) = φ x := fun x => rfl
  have hg : ∀ x, g (Ideal.Quotient.mk J x) = ψ x := fun x => rfl
  have hφ0 : φ (MvPolynomial.X 0) = Ideal.Quotient.mk J Polynomial.X := by simp [φ]
  have hφ1 : φ (MvPolynomial.X 1) = -Ideal.Quotient.mk J Polynomial.X := by simp [φ]
  have hψX : ψ Polynomial.X = Ideal.Quotient.mk I (MvPolynomial.X 0) := by simp [ψ]
  clear_value f g φ ψ
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
  · apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply]
    rw [hg, hψX, hf, hφ0]
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply]
      change g (f (Ideal.Quotient.mk I (MvPolynomial.X 0))) = Ideal.Quotient.mk I (MvPolynomial.X 0)
      rw [hf, hφ0, hg, hψX]
    · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply]
      change g (f (Ideal.Quotient.mk I (MvPolynomial.X 1))) = Ideal.Quotient.mk I (MvPolynomial.X 1)
      rw [hf, hφ1, map_neg, hg, hψX, neg_eq_iff_add_eq_zero, ← map_add,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
