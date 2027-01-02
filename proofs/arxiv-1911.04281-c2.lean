import OMAStatements.S_arxiv_1911_04281_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Nat.Basic

open OMA.S_arxiv_1911_04281_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_04281_c2.main := by
  intro F inst c
  have same : ∀ x : ℕ → F, orbit c x ↔ diagonal c x := by
    intro x
    constructor
    · rintro ⟨y,g,⟨s,t⟩,nz,eq⟩
      have pull : ∀ i, y i = 0 → x i = 0 := by
        intro i h
        have e := eq i
        rw [h, mul_zero] at e
        exact (mul_eq_zero.mp e).resolve_right (nz _)
      exact ⟨fun i h => pull i (s i h), fun i h => pull i (t i h)⟩
    · intro h
      exact ⟨x, fun _ => 1, h, fun _ => one_ne_zero, fun _ => by simp⟩
  refine ⟨same, ?_⟩
  constructor
  · intro dense i a b
    by_contra ne
    let v : ℕ → F := fun j => if j = i then 1 else 0
    have hv : space c v := by
      intro j hj
      have n : j ≠ i := by
        rintro rfl
        exact hj.elim a b
      exact if_neg n
    have h := dense _ (Poly.coord i) (fun x hx => ((same x).mp hx).2 i ne) v hv
    exact one_ne_zero (by simpa [v] using h : (1:F) = 0)
  · intro h P _ van x hx
    apply van
    apply (same x).mpr
    refine ⟨hx, ?_⟩
    intro i ne
    apply hx i
    by_cases a : c i = none
    · exact Or.inl a
    · exact Or.inr (by by_contra b; exact ne (h i a b))
