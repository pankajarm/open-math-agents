import OMAStatements.S_mo_187680_c2
import Mathlib

namespace W3eKeevash

open Matrix

theorem sub_eq_vandermonde {K : Type} [Field K] {q r : ℕ} (t : Fin q → K) (s : Fin r → Fin q) :
    (OMA.S_mo_187680_c2.template r t).submatrix s id = Matrix.vandermonde (t ∘ s) := by
  ext i j
  simp [OMA.S_mo_187680_c2.template, Matrix.vandermonde]

theorem det_ne {K : Type} [Field K] {q r : ℕ} (t : Fin q → K) (ht : Function.Injective t)
    (s : Fin r → Fin q) (hs : Function.Injective s) :
    ((OMA.S_mo_187680_c2.template r t).submatrix s id).det ≠ 0 := by
  rw [sub_eq_vandermonde, Ne, Matrix.det_vandermonde_eq_zero_iff]
  rintro ⟨i, j, hij, hne⟩
  exact hne (hs (ht hij))

theorem mulVec_sub {K : Type} [Field K] {q r : ℕ} (M : Matrix (Fin q) (Fin r) K)
    (s : Fin r → Fin q) (y : Fin r → K) (i : Fin r) :
    (M *ᵥ y) (s i) = (M.submatrix s id *ᵥ y) i := by
  simp [Matrix.mulVec, Matrix.submatrix]

end W3eKeevash

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_187680_c2.main := by
  intro K _ q r t ht s hs
  have hd := W3eKeevash.det_ne t ht s hs
  refine ⟨hd, ?_⟩
  intro y y' h
  set N := (OMA.S_mo_187680_c2.template r t).submatrix s id
  have hN : IsUnit N := (Matrix.isUnit_iff_isUnit_det N).mpr (isUnit_iff_ne_zero.mpr hd)
  have heq : N *ᵥ y = N *ᵥ y' := by
    funext i
    rw [← W3eKeevash.mulVec_sub, ← W3eKeevash.mulVec_sub]
    exact h i
  exact Matrix.mulVec_injective_iff_isUnit.mpr hN heq
