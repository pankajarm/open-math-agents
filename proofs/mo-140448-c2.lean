import OMAStatements.S_mo_140448_c2
import Mathlib.Init

open OMA.S_mo_140448_c2

set_option synthInstance.maxSize 1024 in
theorem OMA.solution : type_of% @OMA.S_mo_140448_c2.main := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold passport
    decide +kernel
  · unfold passport
    decide +kernel
  · unfold passport
    decide +kernel
  · refine ⟨table [0,2,1,3,5,4,7,6],?_⟩
    decide +kernel
  · refine ⟨table [3,5,4,0,2,1,7,6],?_⟩
    decide +kernel
  · rintro ⟨f,hinj,flip⟩
    have b0 : black (black (f 0)) ≠ f 0 := by
      rw [← (flip 0).1]
      intro h
      exact (show black 0 ≠ 0 by decide) (hinj _ _ h)
    have w0 : whiteB (f 0) ≠ f 0 := by
      rw [← (flip 0).2]
      intro h
      exact (show whiteB 0 ≠ 0 by decide) (hinj _ _ h)
    have b3 : black (black (whiteB (f 0))) ≠ whiteB (f 0) := by
      rw [← (flip 0).2, ← (flip (whiteB 0)).1]
      intro h
      exact (show black (whiteB 0) ≠ whiteB 0 by decide) (hinj _ _ h)
    have localTest : ∀ i, black (black i) ≠ i → whiteB i ≠ i →
        black (black (whiteB i)) ≠ whiteB i →
        whiteB (black (black i)) = black (black i) := by decide +kernel
    have fixedEdge := localTest (f 0) b0 w0 b3
    rw [← (flip 0).1, ← (flip (black 0)).2] at fixedEdge
    exact (show whiteB (black 0) ≠ black 0 by decide) (hinj _ _ fixedEdge)
