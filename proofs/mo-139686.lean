import OMAStatements.S_mo_139686
import Mathlib
-- Credit: @pankajarm

namespace OMA.P139686

theorem annih (R : Type*) [CommRing R] (F : R) :
    ∀ a ∈ Ideal.span {F}, ∀ x : (Ideal.span {F}) ⧸ Submodule.comap (Ideal.span {F}).subtype ((Ideal.span {F}) ^ 2),
      a • x = 0 := by
  intro a ha x
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    simp only [Submodule.coe_subtype, SetLike.val_smul, smul_eq_mul]
    rw [pow_two]
    exact Ideal.mul_mem_mul ha y.2

noncomputable def phiMap (R : Type*) [CommRing R] (F : R) :
    R →ₗ[R] (Ideal.span {F}) ⧸ Submodule.comap (Ideal.span {F}).subtype ((Ideal.span {F}) ^ 2) :=
  (Submodule.mkQ _).comp (LinearMap.toSpanSingleton R (Ideal.span {F})
    ⟨F, Ideal.subset_span (Set.mem_singleton F)⟩)

theorem phi_surj (R : Type*) [CommRing R] (F : R) : Function.Surjective (phiMap R F) := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp y.2
    refine ⟨r, ?_⟩
    simp only [phiMap, LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
      Submodule.mkQ_apply]
    congr 1
    apply Subtype.ext
    simp [hr]

theorem phi_ker (R : Type*) [CommRing R] [IsDomain R] (F : R) (hF : F ≠ 0) :
    LinearMap.ker (phiMap R F) = Ideal.span {F} := by
  ext r
  simp only [LinearMap.mem_ker, phiMap, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.toSpanSingleton_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.coe_subtype, SetLike.val_smul, smul_eq_mul]
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton', Ideal.mem_span_singleton']
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have : (s * F) * F = r * F := by rw [← hs]; ring
    exact mul_right_cancel₀ hF this
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [← hs]; ring⟩

end OMA.P139686

theorem OMA.solution : type_of% @OMA.S_mo_139686.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ F hF
    refine ⟨OMA.P139686.annih R F, ?_⟩
    exact ⟨(Submodule.quotEquivOfEq _ _ (OMA.P139686.phi_ker R F hF).symm).trans
      ((OMA.P139686.phiMap R F).quotKerEquivOfSurjective (OMA.P139686.phi_surj R F))⟩
  · intro R _ _ f F_i F_j u g_i g_j k hF h1 h2 h3
    have hk : F_j ^ k ≠ 0 := pow_ne_zero k hF
    apply mul_left_cancel₀ hk
    rw [← h3, h2, h1, mul_pow]
    ring
  · intro k c hk h
    by_contra hc
    push Not at hc
    have : (0 : ℤ) ≤ (k : ℤ) * c := mul_nonneg (by positivity) hc
    linarith
