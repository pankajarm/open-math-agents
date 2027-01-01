import OMAStatements.S_mo_453148_c2
import Mathlib.Init

open OMA.S_mo_453148_c2

theorem OMA.solution : type_of% @OMA.S_mo_453148_c2.main := by
  intro R H G K A B C mid half third quarter i f j g hi hj hm hh ht hjm hbar
  rintro ⟨u, hu, hf⟩ ⟨v, hv, hg⟩
  have hne : NE A B f := by
    intro r x y h
    rw [hf x, hf y]
    exact hm _ _ _ _ _ ((hi r x y).mp h) (hu r x y h)
  have hne' : NE B C g := by
    intro r x y h
    rw [hg x, hg y]
    exact hh _ _ _ _ _ ((hj r x y).mp h) (hv r x y h)
  refine ⟨?_, ?_, ?_⟩
  · intro r x y
    exact (hi r x y).trans (hj r (i x) (i y))
  · intro r x y h
    exact hne' r _ _ (hne r x y h)
  · refine ⟨fun x => third (j (u x)) (v (f x)), ?_, ?_⟩
    · intro r x y h
      apply ht
      · exact (hj r _ _).mp (hu r x y h)
      · exact hv r _ _ (hne r x y h)
    · intro x
      change g (f x) = quarter (j (i x)) (third (j (u x)) (v (f x)))
      rw [hg, ← hbar, ← hjm, ← hf]
