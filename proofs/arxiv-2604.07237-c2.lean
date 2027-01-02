import OMAStatements.S_arxiv_2604_07237_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Order.Ring.Abs

open OMA.S_arxiv_2604_07237_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_07237_c2.main := by
  intro X d R D sym approx small exactBlocks
  have h₁ : approx → small := by
    rintro ⟨I, p, A, bd, blk, err⟩ x y h
    apply bd
    apply h {z | p x = p z} rfl
    intro a b ha hab
    change p x = p b
    refine Eq.trans (show p x = p a from ha) ?_
    by_contra ne
    have t := err a b
    simp [hab, blk a b ne] at t
  have h₂ : small → exactBlocks := by
    intro sm
    let p := fun x => {y | reach d R x y}
    refine ⟨Set X, p, ?_, ?_⟩
    · intro x y eq
      apply sm
      change y ∈ p x
      rw [eq]
      exact fun _ hy _ => hy
    · intro K hk x y ne
      apply hk
      apply lt_of_not_ge
      intro h
      apply ne
      apply Set.ext
      intro z
      constructor
      · intro hx S hy hs
        exact hx S (hs _ _ hy (by rwa [sym y x])) hs
      · intro hy S hx hs
        exact hy S (hs _ _ hx h) hs
  have h₃ : exactBlocks → approx := by
    rintro ⟨I, p, bd, blk⟩
    refine ⟨I, p, fun x y => if d x y ≤ R then 1 else 0, bd, blk _ ?_, ?_⟩
    · intro x y h
      exact if_neg (not_le.mpr h)
    · intro x y
      simp
  exact ⟨⟨h₁, h₃ ∘ h₂⟩, ⟨h₂, h₁ ∘ h₃⟩⟩
