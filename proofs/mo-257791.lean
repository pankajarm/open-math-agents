import OMAStatements.S_mo_257791
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

namespace OMA.S_mo_257791

theorem x207_bij : Function.Bijective (Algebra.TensorProduct.lmul' ℤ (S := ℚ)) := by
  constructor
  · intro x y hxy
    apply Algebra.IsEpi.injective_lift_mul (R := ℤ) (A := ℚ)
    exact hxy
  · intro s
    exact ⟨s ⊗ₜ 1, by simp⟩

theorem x207_loc (P : Ideal ℚ) [P.IsPrime] :
    Nonempty (Localization.AtPrime (P.comap (algebraMap ℤ ℚ)) ≃ₐ[ℤ] Localization.AtPrime P) := by
  have hP : P = ⊥ := Ideal.eq_bot_of_prime P
  have hQ : P.comap (algebraMap ℤ ℚ) = ⊥ := by
    rw [hP]; exact Ideal.comap_bot_of_injective _ (algebraMap ℤ ℚ).injective_int
  have hQc : (P.comap (algebraMap ℤ ℚ)).primeCompl = nonZeroDivisors ℤ := by
    ext x
    rw [Ideal.mem_primeCompl_iff, mem_nonZeroDivisors_iff_ne_zero, hQ, Ideal.mem_bot]
  have inst1 : IsLocalization (P.comap (algebraMap ℤ ℚ)).primeCompl ℚ := by
    rw [hQc]; infer_instance
  have e1 : Localization.AtPrime (P.comap (algebraMap ℤ ℚ)) ≃ₐ[ℤ] ℚ :=
    IsLocalization.algEquiv (P.comap (algebraMap ℤ ℚ)).primeCompl _ ℚ
  have hU : P.primeCompl ≤ IsUnit.submonoid ℚ := by
    intro x hx
    have : x ≠ 0 := by
      intro h; apply hx; rw [h]; exact P.zero_mem
    exact (IsUnit.mem_submonoid_iff x).mpr (Ne.isUnit this)
  have e2 : ℚ ≃ₐ[ℚ] Localization.AtPrime P := IsLocalization.atUnits ℚ P.primeCompl hU
  exact ⟨e1.trans (e2.restrictScalars ℤ)⟩

theorem x207_dis : ¬ (type_of% @OMA.S_mo_257791.main) := by
  intro h
  have hf : Module.Finite ℤ ℚ := h ℤ ℚ x207_bij (fun P _ => x207_loc P)
  have hs := (Algebra.isEpi_iff_surjective_algebraMap_of_finite (R := ℤ) (A := ℚ)).mp inferInstance
  obtain ⟨n, hn⟩ := hs (1 / 2)
  have h2 : (2 : ℚ) * (n : ℚ) = 1 := by
    rw [show ((n : ℚ)) = algebraMap ℤ ℚ n by simp, hn]; norm_num
  have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

end OMA.S_mo_257791

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257791.main) := OMA.S_mo_257791.x207_dis
