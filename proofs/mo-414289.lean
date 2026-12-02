import OMAStatements.S_mo_414289
import Mathlib

namespace OMA.W239
abbrev G3 : Type := Multiplicative (ZMod 3)
abbrev B3 : Type := MonoidAlgebra ℚ G3

lemma cube_one (y : ℚ) (h : y ^ 3 = 1) : y = 1 := by
  nlinarith [sq_nonneg (y - 1), sq_nonneg (y + 1), sq_nonneg y]

lemma hom_ext3 (f g : B3 →ₐ[ℚ] ℚ) : f = g := by
  apply MonoidAlgebra.algHom_ext
  intro x
  have key : ∀ φ : B3 →ₐ[ℚ] ℚ, φ (MonoidAlgebra.single x 1) = 1 := by
    intro φ
    apply cube_one
    rw [← map_pow, MonoidAlgebra.single_pow, one_pow]
    have hx : x ^ 3 = 1 := by
      revert x; decide
    rw [hx, ← MonoidAlgebra.one_def, map_one]
  · rw [key f, key g]
  · exact Subsingleton.elim _ _
end OMA.W239

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414289.main) := by
  intro h
  have : Subsingleton (OMA.S_mo_414289.Pts OMA.W239.B3) := ⟨OMA.W239.hom_ext3⟩
  have : Subsingleton (OMA.S_mo_414289.Pts ℚ) :=
    inferInstanceAs (Subsingleton (ℚ →ₐ[ℚ] ℚ))
  have : Inhabited (OMA.S_mo_414289.Pts OMA.W239.B3) := ⟨Bialgebra.counitAlgHom ℚ OMA.W239.B3⟩
  have : Inhabited (OMA.S_mo_414289.Pts ℚ) := ⟨AlgHom.id ℚ ℚ⟩
  have : Unique (OMA.S_mo_414289.Pts OMA.W239.B3) := Unique.mk' _
  have : Unique (OMA.S_mo_414289.Pts ℚ) := Unique.mk' _
  obtain ⟨e⟩ := h ℚ OMA.W239.B3 ⟨MulEquiv.ofUnique⟩
  have h1 := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_self] at h1
  have h2 : Module.finrank ℚ OMA.W239.B3 = 3 := by
    rw [(MonoidAlgebra.coeffLinearEquiv ℚ).finrank_eq, Module.finrank_finsupp_self]
    rfl
  omega
