import OMAStatements.S_mo_294113
import Mathlib
-- Credit: @pankajarm

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_294113.main := by
  intro A σ _ _ _ 𝒜 _ x B
  let e : (Proj.structureSheaf 𝒜).presheaf.stalk x ≃+* B := Proj.stalkIso' 𝒜 x
  constructor
  · intro h
    have hB : IsRegularLocalRing B := IsRegularLocalRing.of_ringEquiv e
    exact ⟨inferInstance, (IsRegularLocalRing.iff_finrank_cotangentSpace B).1 hB⟩
  · rintro ⟨hN, hd⟩
    have hB : IsRegularLocalRing B := (IsRegularLocalRing.iff_finrank_cotangentSpace B).2 hd
    exact IsRegularLocalRing.of_ringEquiv e.symm
