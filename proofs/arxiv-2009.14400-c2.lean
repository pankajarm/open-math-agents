import OMAStatements.S_arxiv_2009_14400_c2
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2009_14400_c2

private theorem solve {R : Type} [CommRing R] (x y z w t m a b c d : R)
    (h : m * (x*w-y*z) = 1) :
    rows x y z w t a b c d ↔
      a = -m*t*y ∧ b = m*t*x ∧ c = -m*t*w ∧ d = m*t*z := by
  constructor
  · rintro ⟨hx, hz, hw, hy⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination m*w*hx - m*y*hw - a*h
    · linear_combination m*x*hw - m*z*hx - b*h
    · linear_combination m*w*hy - m*y*hz - c*h
    · linear_combination m*x*hz - m*z*hy - d*h
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · ring
    · ring
    · linear_combination t*h
    · linear_combination -t*h

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_14400_c2.main := by
  intro R r x y z w t m h
  refine ⟨-m*t*y, m*t*x, -m*t*w, m*t*z, ?_, ?_⟩
  · exact (solve _ _ _ _ _ m _ _ _ _ h).mpr ⟨rfl,rfl,rfl,rfl⟩
  intro K k φ A B C D
  have h' : φ m * (φ x * φ w - φ y * φ z) = 1 := by
    simpa only [map_mul, map_sub, map_one] using congrArg φ h
  rw [solve _ _ _ _ _ (φ m) _ _ _ _ h']
  simp only [map_mul, map_neg]
