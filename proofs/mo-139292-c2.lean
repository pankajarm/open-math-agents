import OMAStatements.S_mo_139292_c2
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

theorem OMA.solution : type_of% @OMA.S_mo_139292_c2.main := by
  intro C _ _ _ _ _ _ F G i p δ hzero ht hweight n
  have van : ∀ m, m ≤ n → ∀ f : G n ⟶ (F m)⟦(1 : ℤ)⟧, f = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ f
      exact ((CategoryTheory.shiftFunctor C (1 : ℤ)).map_isZero hzero).eq_of_tgt f 0
    | succ m ih =>
      intro hm f
      let T := (CategoryTheory.shiftFunctor (Triangle C) (1 : ℤ)).obj
        (Triangle.mk (i m) (p m) (δ m))
      have hd : T ∈ distTriang C :=
        Pretriangulated.Triangle.shift_distinguished _ (ht m) 1
      have h : f ≫ T.mor₂ = 0 := hweight m n hm _
      obtain ⟨g, hg⟩ := Pretriangulated.Triangle.coyoneda_exact₂ T hd f h
      have hg0 : g = 0 := ih (Nat.le_of_succ_le hm) g
      exact hg.trans (by rw [hg0, zero_comp]; rfl)
  have hz := van n le_rfl (δ n)
  exact ⟨hz, exists_iso_binaryBiproduct_of_distTriang _ (ht n) hz⟩
