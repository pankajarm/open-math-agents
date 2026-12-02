import OMAStatements.S_mo_394504
import Mathlib

theorem OMA.S394504.aux {X : Type*} [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] (D : Submodule ℝ X) (hD : Dense (D : Set X)) :
    Function.Bijective (fun f : X →L[ℝ] ℝ => f.comp D.subtypeL) := by
  have hden : DenseRange D.subtypeL := by
    simpa [DenseRange] using hD
  have : IsUniformAddGroup D := D.toAddSubgroup.isUniformAddGroup
  have hui : IsUniformInducing D.subtypeL := isUniformInducing_val _
  constructor
  · intro f g hfg
    have hfg' : ∀ x : D, f x = g x := fun x => by
      simpa using congrArg (fun h : D →L[ℝ] ℝ => h x) hfg
    apply ContinuousLinearMap.coeFn_injective
    exact hden.equalizer f.continuous g.continuous (funext hfg')
  · intro g
    refine ⟨g.extend D.subtypeL, ?_⟩
    ext x
    simpa using ContinuousLinearMap.extend_eq g hden hui x

theorem OMA.solution : type_of% @OMA.S_mo_394504.main := by
  intro X _ _ _ _ _ _ _ _
  refine ⟨fun D hD => OMA.S394504.aux D hD, ?_⟩
  intro D hD
  simp only
  have hSd : Dense ((Submodule.span ℝ D : Submodule ℝ X) : Set X) :=
    hD.mono Submodule.subset_span
  refine ⟨?_, ?_⟩
  · intro f g hfg
    apply ContinuousLinearMap.ext
    have key : ∀ y : Submodule.span ℝ D, f y = g y := by
      intro y
      obtain ⟨y, hy⟩ := y
      induction hy using Submodule.span_induction with
      | mem x hx => exact congrFun hfg ⟨x, hx⟩
      | zero =>
        have h1 : f ⟨0, Submodule.zero_mem _⟩ = 0 := map_zero f
        have h2 : g ⟨0, Submodule.zero_mem _⟩ = 0 := map_zero g
        exact h1.trans h2.symm
      | add x y hx hy ihx ihy =>
        have := congrArg₂ (· + ·) ihx ihy
        simpa [← map_add] using this
      | smul a x hx ih =>
        have h1 : f ⟨a • x, Submodule.smul_mem _ a hx⟩ = a • f ⟨x, hx⟩ :=
          map_smul f a (⟨x, hx⟩ : Submodule.span ℝ D)
        have h2 : g ⟨a • x, Submodule.smul_mem _ a hx⟩ = a • g ⟨x, hx⟩ :=
          map_smul g a (⟨x, hx⟩ : Submodule.span ℝ D)
        rw [h1, h2, ih]
    exact key
  · ext v
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨F, hF⟩ := (OMA.S394504.aux _ hSd).2 f
      refine ⟨F, ?_⟩
      funext x
      rw [← hF]
      rfl
    · rintro ⟨F, rfl⟩
      exact ⟨F.comp (Submodule.span ℝ D).subtypeL, rfl⟩
