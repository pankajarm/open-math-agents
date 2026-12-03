import OMAStatements.S_mo_32648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_32648.main := by
  intro G _ p hp χ _ f F hfF hS g
  have hχa : (OMA.S_mo_32648.Powers G p) ≤ (Abelianization.lift χ).ker := by
    rintro x ⟨y, rfl⟩
    rw [MonoidHom.mem_ker]
    simp only [powMonoidHom_apply, map_pow]
    have := Fact.mk hp
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow]
  let χ' : OMA.S_mo_32648.H₁ G p →* Multiplicative (ZMod p) :=
    QuotientGroup.lift _ (Abelianization.lift χ) hχa
  have hcomp : ∀ g, χ' (OMA.S_mo_32648.q G p g) = χ g := by
    intro g
    simp [χ', OMA.S_mo_32648.q]
  have key : ∀ g, OMA.S_mo_32648.q G p g ∈ χ.ker.map (OMA.S_mo_32648.q G p) ↔ g ∈ χ.ker := by
    intro g
    constructor
    · rintro ⟨h, hh, he⟩
      have hh' : χ h = 1 := hh
      show χ g = 1
      rw [← hcomp, ← he, hcomp, hh']
    · intro hg
      exact ⟨g, hg, rfl⟩
  rw [← key, ← key, hfF]
  constructor
  · intro h
    rw [← hS, Subgroup.mem_map_equiv] at h
    simpa using h
  · intro h
    rw [← hS, Subgroup.mem_map_equiv]
    simpa using h
