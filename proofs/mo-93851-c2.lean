import OMAStatements.S_mo_93851_c2
import Mathlib

namespace W0_93851

open OMA.S_mo_93851_c2 MvPolynomial

lemma df0 : pderiv 0 f = X 1 := by simp [f, pderiv_X]
lemma df1 : pderiv 1 f = X 0 + 3 * X 1 ^ 2 := by simp [f, pderiv_X]
lemma df2 : pderiv 2 f = 2 * X 2 := by simp [f, pderiv_X]
lemma df3 : pderiv 3 f = 2 * X 3 := by simp [f, pderiv_X]
lemma dg0 : pderiv 0 g = 3 * X 0 ^ 2 := by simp [g, pderiv_X]
lemma dg1 : pderiv 1 g = 2 * X 1 := by simp [g, pderiv_X]
lemma dg2 : pderiv 2 g = 2 * X 2 := by simp [g, pderiv_X]

lemma iso_f (p : Fin 4 → ℂ) (h : ∀ i, eval p (pderiv i f) = 0) : p = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  rw [df0] at h0
  rw [df1] at h1
  rw [df2] at h2
  rw [df3] at h3
  simp only [eval_X, map_add, map_mul, map_pow, eval_ofNat] at h0 h1 h2 h3
  rw [h0] at h1
  funext j
  fin_cases j
  · simpa using h1
  · simpa using h0
  · simpa using h2
  · simpa using h3

lemma iso_g (q : Fin 3 → ℂ) (h : ∀ i, eval q (pderiv i g) = 0) : q = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [dg0] at h0
  rw [dg1] at h1
  rw [dg2] at h2
  simp only [eval_X, map_mul, map_pow, eval_ofNat] at h0 h1 h2
  funext j
  fin_cases j
  · simpa using h0
  · simpa using h1
  · simpa using h2

lemma restrict_f : restrict f = g := by
  simp [restrict, f, g]
  rfl

lemma restrict_X1 : restrict (X 1) = X 0 := by
  simp [restrict]
  rfl

/-- Evaluation at the dual-number point `(ε, 0, 0)`. -/
noncomputable def φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] DualNumber ℂ :=
  aeval (fun i => if i = 0 then DualNumber.eps else 0)

lemma eps_sq : (DualNumber.eps : DualNumber ℂ) ^ 2 = 0 := by
  rw [pow_two, DualNumber.eps_mul_eps]

lemma tjurina_le : tjurina g ≤ RingHom.ker (φ : MvPolynomial (Fin 3) ℂ →+* DualNumber ℂ) := by
  unfold tjurina
  rw [Ideal.span_le]
  intro a ha
  rcases ha with rfl | ⟨i, rfl⟩
  · simp only [SetLike.mem_coe, RingHom.mem_ker]
    simp [φ, g, pow_succ, DualNumber.eps_mul_eps]
  · simp only [SetLike.mem_coe, RingHom.mem_ker]
    fin_cases i
    · simp [dg0, φ]
    · simp [dg1, φ]
    · simp [dg2, φ]

lemma not_mem : restrict (X 1) ∉ tjurina g := by
  intro h
  have := tjurina_le h
  rw [RingHom.mem_ker, restrict_X1] at this
  simp only [φ, AlgHom.coe_toRingHom, aeval_X, if_true] at this
  have h2 := congrArg TrivSqZeroExt.snd this
  simp at h2

end W0_93851

open W0_93851 OMA.S_mo_93851_c2 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_93851_c2.main := by
  have hmem : (X 1 : MvPolynomial (Fin 4) ℂ) ∈ tjurina f :=
    Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, df0⟩)
  refine ⟨fun p _ h => iso_f p h, fun q _ h => iso_g q h, restrict_f, hmem, not_mem, ?_⟩
  rintro ⟨F, hF⟩
  have h1 := hF (X 1)
  have h0 := hF 0
  rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem] at h1
  rw [map_zero, map_zero, h1] at h0
  exact not_mem ((Ideal.Quotient.eq_zero_iff_mem).mp (by rw [h0, map_zero]))
