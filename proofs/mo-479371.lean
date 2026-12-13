import OMAStatements.S_mo_479371
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

theorem x204w3_kd_lemma (R P : Type) [CommRing R] [CommRing P] [Algebra R P] (I : Ideal P)
    (a : P) (ha : a ∈ I) (ω : KaehlerDifferential R P) :
    (a • ω) ⊗ₜ[P] (1 : P ⧸ I) = 0 := by
  rw [TensorProduct.smul_tmul]
  have : a • (1 : P ⧸ I) = 0 := by
    rw [Algebra.smul_def, mul_one]
    exact (Ideal.Quotient.eq_zero_iff_mem).2 ha
  rw [this, TensorProduct.tmul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_479371.main := by
  intro R P _ _ _ I
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz, TensorProduct.add_tmul,
        x204w3_kd_lemma R P I a ha, x204w3_kd_lemma R P I b hb, add_zero]
    · intro u v hu hv
      rw [map_add, TensorProduct.add_tmul, hu, hv, add_zero]
  · intro p a ha
    rw [Derivation.leibniz, TensorProduct.add_tmul, x204w3_kd_lemma R P I a ha, add_zero,
      TensorProduct.smul_tmul']
