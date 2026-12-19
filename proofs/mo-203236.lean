import OMAStatements.S_mo_203236
import Mathlib
-- Credit: @pankajarm

open scoped ContDiff Manifold

theorem OMA.part2_203236 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (f : ℝ → Y) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ f)
    (hU : ∀ u : OMA.S_mo_203236.U, f u = f 1) :
    ∃! g : OMA.S_mo_203236.Pt → Y, ContMDiff 𝓘(ℝ, OMA.S_mo_203236.Pt) 𝓘(ℝ, E) ∞ g ∧ ∀ x, f x = g 0 := by
  have hc : Continuous f := hf.continuous
  have hall : ∀ x, f x = f 1 := by
    have hcl : IsClosed {x | f x = f 1} := isClosed_eq hc continuous_const
    have hsub : ({0}ᶜ : Set ℝ) ⊆ {x | f x = f 1} := fun x hx => hU ⟨x, hx⟩
    have hd : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
    have := hcl.closure_subset_iff.mpr hsub
    rw [hd.closure_eq] at this
    exact fun x => this (Set.mem_univ x)
  refine ⟨fun _ => f 1, ⟨contMDiff_const, fun x => hall x⟩, ?_⟩
  rintro g ⟨-, hg⟩
  funext y
  rw [Subsingleton.elim y 0, ← hg 1]

theorem OMA.part3_203236 : ∃ f : ℝ → Bool, @Diffeology.DSmooth ℝ Bool inferInstance OMA.S_mo_203236.allPlots f ∧
   (∀ u : OMA.S_mo_203236.U, f u = f 1) ∧ ¬ ∃ g : OMA.S_mo_203236.Pt → Bool, ∀ x, f x = g 0 := by
  refine ⟨fun x => decide (x = 0), fun _ _ _ => Set.mem_univ _, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have : u ≠ 0 := hu
    simp [this]
  · rintro ⟨g, hg⟩
    have h0 := hg 0
    have h1 := hg 1
    simp at h0 h1
    rw [h0] at h1
    exact Bool.noConfusion h1

theorem OMA.solution : type_of% @OMA.S_mo_203236.main :=
  ⟨⟨contMDiff_subtype_val, contMDiff_const, contMDiff_const⟩,
    fun E _ _ _ Y _ _ _ _ f hf hU => OMA.part2_203236 E Y f hf hU, OMA.part3_203236⟩
