import OMAStatements.S_mo_472679
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472679.main := by
  intro G _ _ n ρ H
  constructor
  · intro hH
    obtain ⟨r, bH⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) H
    have hr : r ≤ n := by
      have h1 := Submodule.finrank_le H
      rw [Module.finrank_eq_card_basis bH, Module.finrank_fin_fun] at h1
      simpa using h1
    let e : (Fin r → ℤ) ≃ₗ[ℤ] H := bH.equivFun.symm
    let A : (Fin r → ℤ) →ₗ[ℤ] (Fin n → ℤ) := H.subtype ∘ₗ e.toLinearMap
    have hA : Function.Injective A := by
      intro x y hxy
      apply e.injective
      exact Subtype.ext hxy
    refine ⟨r, hr, A, hA, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (e y).2
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, by simp [A]⟩
    · intro g
      let R : H →ₗ[ℤ] H := (ρ g).toLinearMap.restrict (fun x hx => hH g x hx)
      refine ⟨e.symm.toLinearMap ∘ₗ R ∘ₗ e.toLinearMap, ?_, ?_⟩
      · ext y
        simp [A, R]
      · intro B' hB'
        apply LinearMap.ext
        intro y
        apply hA
        have h1 := LinearMap.congr_fun hB' y
        simp only [LinearMap.comp_apply] at h1
        rw [← h1]
        simp [A, R]
  · rintro ⟨r, _, A, _, hrange, hB⟩ g x hx
    rw [← hrange] at hx
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨B, hB1, _⟩ := hB g
    have h1 := LinearMap.congr_fun hB1 y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    rw [h1, ← hrange]
    exact LinearMap.mem_range_self A (B y)
