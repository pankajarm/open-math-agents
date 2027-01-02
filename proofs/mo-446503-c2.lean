import OMAStatements.S_mo_446503_c2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Module

theorem OMA.solution : type_of% @OMA.S_mo_446503_c2.main := by
  intro K _ _ g n r J ℓ x E D _ _ _ _ _ _ tr sc hg hn hr hJ hx hℓ hD hE hsc T
  have hJ' := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hJ, finrank_top, finrank_pi, finrank_pi,
    Fintype.card_fin, Fintype.card_fin] at hJ'
  have hs : Function.Surjective (ℓ.domRestrict J.ker) := by
    intro c
    refine ⟨c • (⟨x,hx⟩ : J.ker), ?_⟩
    rw [map_smul]
    change c * ℓ x = c
    rw [hℓ,mul_one]
  have ht := (ℓ.domRestrict J.ker).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self] at ht
  have hT : finrank K T = 2 * g - 1 := by unfold T; omega
  have surj : Function.Surjective tr := by
    intro d
    have ne : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact ⟨sc ((r : K)⁻¹ • d), by rw [hsc, smul_inv_smul₀ ne]⟩
  have hk := tr.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, hD] at hk
  have hK : finrank K tr.ker = (r^2 - 1) * (g - 1) := by
    rw [Nat.sub_mul, one_mul]
    omega
  have bound (h : 2 ≤ r) : 4 * (g - 1) ≤ r^2 * (g - 1) := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h h)
  have no : finrank K T ≠ finrank K E ∧ finrank K T ≠ finrank K tr.ker := by
    by_cases h : 2 ≤ r
    · have := bound h
      omega
    · have hr1 : r = 1 := by omega
      rw [hr1, one_pow, one_mul] at hE
      omega
  refine ⟨hT, hK, fun ⟨e⟩ => no.1 e.finrank_eq, fun ⟨e⟩ => no.2 e.finrank_eq, ?_⟩
  intro h
  have := bound h
  constructor <;> intro f <;>
    have hq := f.range.finrank_quotient_add_finrank <;>
    have hf := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥T) f <;> omega
