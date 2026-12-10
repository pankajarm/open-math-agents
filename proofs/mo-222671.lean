import OMAStatements.S_mo_222671
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222671.main) := by
  intro h
  letI : LieRing ℂ := LieRing.ofAssociativeRing
  have hv : OMA.S_mo_222671.secondCohomologyVanishes ℂ ℂ := by
    intro b hb _
    refine ⟨0, fun x y => ?_⟩
    have e : b x y = x * y * b 1 1 := by
      have : b x y = b (x • 1) (y • 1) := by simp
      rw [this, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [e, hb 1]
    simp
  have hs := h ℂ ℂ hv
  have : IsLieAbelian ℂ := ⟨fun x y => by rw [Ring.lie_def, mul_comm, sub_self]⟩
  have := LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian (R := ℂ) (L := ℂ)
  exact absurd (Subsingleton.elim (0 : ℂ) 1) zero_ne_one
