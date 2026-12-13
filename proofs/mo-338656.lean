import OMAStatements.S_mo_338656
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_338656 in
theorem OMA.solution : type_of% @OMA.S_mo_338656.main := by
  intro G R _ _ _
  have h1 : ∀ (g : G) (r : R),
      Ideal.Quotient.mk (coinvariantIdeal G R) (g • r) =
        Ideal.Quotient.mk (coinvariantIdeal G R) r := by
    intro g r
    rw [Ideal.Quotient.eq]
    have : r - g • r ∈ coinvariantIdeal G R := Ideal.subset_span ⟨g, r, rfl⟩
    have h2 := (coinvariantIdeal G R).neg_mem this
    simpa using h2
  refine ⟨h1, fun S _ φ => ⟨fun hφ => ?_, fun ⟨ψ, hψ, _⟩ => ?_⟩⟩
  · have hle : coinvariantIdeal G R ≤ RingHom.ker φ := by
      rw [coinvariantIdeal, Ideal.span_le]
      rintro x ⟨g, r, rfl⟩
      simp [RingHom.mem_ker, hφ]
    refine ⟨Ideal.Quotient.lift _ φ hle, ?_, ?_⟩
    · ext r; exact Ideal.Quotient.lift_mk (coinvariantIdeal G R) φ hle
    · intro ψ hψ
      apply Ideal.Quotient.ringHom_ext
      rw [hψ]; ext r; exact (Ideal.Quotient.lift_mk (coinvariantIdeal G R) φ hle).symm
  · intro g r
    rw [← hψ, RingHom.comp_apply, RingHom.comp_apply, h1]
