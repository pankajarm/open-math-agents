import OMAStatements.S_mo_452677_c2
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.AddGroupWithTop

open OMA.S_mo_452677_c2
open scoped Classical

variable {E : Type} [Field E] (v : AddValuation E (WithTop ℚ))

private lemma val_prod {ι : Type} (s : Finset ι) (f : ι → E) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, v.map_mul, ih]

private lemma move (x y b : E) (hx : 0 ≤ v x) (hb : v b < 0) :
    symbol v (fun t => t-x) y b + v b = v (y-x) := by
  have lt : v b < v x := hb.trans_le hx
  have hbx : b ≠ x := fun eq => lt.ne (congrArg v eq)
  have hval : v (b-x) = v b := v.map_sub_eq_of_lt_left lt
  unfold symbol
  dsimp only
  calc
    _ = v ((y-x)/(b-x)) + v (b-x) := by rw [hval]
    _ = _ := by rw [← v.map_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hbx)]

theorem OMA.solution : type_of% @OMA.S_mo_452677_c2.main := by
  intro E _ v
  refine ⟨?_, fun x y b _ => move v x y b, ?_⟩
  · intro x a y b _ hya hbx _
    have h : (y-a)*(b-x) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hya) (sub_ne_zero.mpr hbx)
    unfold symbol
    dsimp only
    rw [div_div_div_eq, ← v.map_mul (y-a) (b-x), ← v.map_mul, div_mul_cancel₀ _ h, v.map_mul]
  intro K L _ _ _ _ _ _ _ x y b _ hx hb
  rw [Algebra.norm_eq_prod_embeddings K E, val_prod]
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_sub]
  exact (move v (σ x) (σ y) b (hx σ) hb).symm
