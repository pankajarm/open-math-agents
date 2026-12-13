import OMAStatements.S_mo_365605
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_365605.main := by
  intro X Y _ f hf
  have h1 : ∀ (s : Set X), IsPreconnected s → ∀ x ∈ s, ∀ y ∈ s, f x = f y :=
    fun s hs x hx y hy => hf.apply_eq_of_isPreconnected hs hx hy
  refine ⟨h1, fun x y hy => h1 _ isPreconnected_connectedComponent y hy x
    mem_connectedComponent, fun ⟨x0⟩ => ?_⟩
  refine ⟨f ⁻¹' {f x0}, hf.isOpen_fiber _, ⟨x0, rfl⟩, fun x hx y hy => ?_⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
  rw [hx, hy]
