import OMAStatements.S_arxiv_2004_12605_c2
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fintype.Card

open OMA.S_arxiv_2004_12605_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12605_c2.main := by
  intro F G I gf gg Q gq fin π f sur sep fs test x y eq
  apply sep
  intro i
  obtain ⟨g, gs, ker⟩ := test i
  have factors : ∀ u v, π i u = π i v → g (f u) = g (f v) := by
    intro u v uv
    have e := ker (u*v⁻¹) (by rw [map_mul, map_inv, uv, mul_inv_cancel])
    rw [map_mul, map_inv, map_mul, map_inv] at e
    exact mul_inv_eq_one.mp e
  choose s hs using sur i
  let h := fun z => g (f (s z))
  have hπ : ∀ u, h (π i u) = g (f u) := fun u => factors _ _ (hs _)
  have onto : Function.Surjective h := by
    intro z
    obtain ⟨a, ha⟩ := gs z
    obtain ⟨b, hb⟩ := fs a
    exact ⟨π i b, by rw [hπ, hb, ha]⟩
  have inj : Function.Injective h := (Finite.injective_iff_surjective).mpr onto
  apply inj
  rw [hπ, hπ, eq]
