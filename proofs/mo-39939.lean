import OMAStatements.S_mo_39939
import Mathlib

open AlgebraicGeometry CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_39939.main := by
  intro X _ I U res
  have hbo : ∀ f : I, X.basicOpen (f : Γ(X, ⊤)) ≤ U := fun f => le_iSup (fun f : I => X.basicOpen (f : Γ(X, ⊤))) f
  have hres : ∀ f : I, X.basicOpen (res (f : Γ(X, ⊤))) = X.basicOpen (f : Γ(X, ⊤)) := by
    intro f
    rw [X.basicOpen_res]
    exact inf_eq_right.mpr (hbo f)
  rw [Ideal.map]
  constructor
  · intro hU
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro x hx
    have hx' : x ∈ (⨆ f : I, X.basicOpen (f : Γ(X, ⊤))) := hx
    rw [TopologicalSpace.Opens.mem_iSup] at hx'
    obtain ⟨f, hf⟩ := hx'
    rw [TopologicalSpace.Opens.mem_iSup]
    refine ⟨⟨res.hom f, f, f.2, rfl⟩, ?_⟩
    show x ∈ X.basicOpen (res (f : Γ(X, ⊤)))
    rw [hres f]
    exact hf
  · intro h
    refine isAffineOpen_of_isAffineOpen_basicOpen U _ h ?_
    rintro _ ⟨f, hf, rfl⟩
    show IsAffineOpen (X.basicOpen (res f))
    rw [hres ⟨f, hf⟩]
    exact (isAffineOpen_top X).basicOpen f
