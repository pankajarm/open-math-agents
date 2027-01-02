import OMAStatements.S_mo_57701_c2
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Rat.Lemmas

open OMA.S_mo_57701_c2

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_57701_c2.main := by
  intro U X _ _ L R adj E F _ p pt hn
  have uniq (q : E ⟶ F) (hq : R.map q = R.map p) : q = p := by
    apply (cancel_epi (adj.counit.app E)).mp
    change adj.counit.app E ≫ (𝟭 X).map q = adj.counit.app E ≫ (𝟭 X).map p
    rw [← adj.counit.naturality q,← adj.counit.naturality p]
    simp only [Functor.comp_map,hq]
  refine ⟨uniq,?_⟩
  intro d C _ _ δ B H _ closed ht
  constructor
  · intro i j e x y
    constructor
    · intro hy
      simpa [hy] using closed i j e x y
    intro hx
    simpa [hx] using closed i j e x y
  intro i j e x y hx hy
  have emod : (i*j)%2 = i%2 := by
    rw [Nat.mul_mod]
    rcases show i%2 = 0 ∨ i%2 = 1 by omega with a|a
    · simp [a]
    have b : j%2 = 1 := by omega
    simp [a,b]
  have hs : (-1:ℚ)^(i*j) = (-1:ℚ)^i := by
    rw [neg_one_pow_eq_pow_mod_two (i*j),emod,← neg_one_pow_eq_pow_mod_two]
  have k := ht i j e x y
  rw [uniq pt hn,hs,hx,hy] at k
  exact sub_eq_zero.mp (by simpa using k)
