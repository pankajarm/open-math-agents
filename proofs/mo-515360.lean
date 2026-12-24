import OMAStatements.S_mo_515360
import Mathlib

open CategoryTheory Opposite

universe u v w

namespace OMA_H_S

theorem key {C : Type u} [Category.{v} C] (J : ∀ c : C, Set (Sieve c))
    (hJ : OMA.S_mo_515360.HasCoverageRefinement J) (A : Cᵒᵖ ⥤ Type w)
    (hA : OMA.S_mo_515360.IsCoverageSheaf J A) {c : C} {U S : Sieve c} (hU : U ∈ J c) (hle : U ≤ S) :
    Presieve.IsSheafFor A (S : Presieve c) := by
  intro x hx
  have hs := (Presieve.compatible_iff_sieveCompatible x).1 hx
  have hle' : (U : Presieve c) ≤ (S : Presieve c) := fun _ g hg => hle _ hg
  obtain ⟨t, ht, -⟩ := hA hU (x.restrict hle') (hx.restrict hle')
  refine ⟨t, ?_, ?_⟩
  · intro d g hg
    obtain ⟨V, hV, hVU⟩ := hJ g hU
    refine (hA hV).isSeparatedFor.ext ?_
    intro e h hh
    have hhg : U (h ≫ g) := hVU _ hh
    have h1 := ht (h ≫ g) hhg
    have h2 := hs g h hg
    rw [op_comp, Functor.map_comp] at h1
    exact h1.trans h2
  · intro y hy
    refine (hA hU).isSeparatedFor.ext ?_
    intro d g hg
    exact (hy g (hle _ hg)).trans (ht g hg).symm

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_515360.main := by
  intro C _ J hJ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c c' f U ⟨V, hV, hVU⟩
    obtain ⟨W, hW, hWV⟩ := hJ f hV
    exact ⟨W, hW, hWV.trans (Sieve.pullback_monotone f hVU)⟩
  · intro A hA c U U' hU hle
    exact OMA_H_S.key J hJ A hA hU hle
  · intro A
    constructor
    · intro h c U hU
      exact h ⟨U, hU, le_rfl⟩
    · intro h c U ⟨V, hV, hle⟩
      exact OMA_H_S.key J hJ A h hV hle
  · intro A
    constructor
    · intro h c U hU
      exact h ⟨c, 𝟙 c, U, hU, (Sieve.pullback_id).symm⟩
    · rintro h c V ⟨d, f, U, hU, rfl⟩
      obtain ⟨W, hW, hWU⟩ := hJ f hU
      exact OMA_H_S.key J hJ A h hW hWU
