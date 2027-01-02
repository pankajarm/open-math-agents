import OMAStatements.S_mo_227968_c2
import Mathlib.Algebra.Field.Equiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Ring.Equiv

open OMA.S_mo_227968_c2

private theorem matchPair {K : Type} [Field K] (a b u v : K)
    (ha : a+b=u+v) (hb : a*b=u*v) : pair a b u v := by
  have h : (a-u)*(a-v) = 0 := by linear_combination a * ha - hb
  rcases mul_eq_zero.mp h with e|e
  · have f := sub_eq_zero.mp e
    exact Or.inl ⟨f, by rw [f] at ha; exact add_left_cancel ha⟩
  · have f := sub_eq_zero.mp e
    exact Or.inr ⟨f, by rw [f, add_comm u] at ha; exact add_left_cancel ha⟩

theorem OMA.solution : type_of% @OMA.S_mo_227968_c2.main := by
  intro K _ σ q s a b u v hsq hq hs ha hb ht hn
  have eq : ∀ x y : K, x ≠ 0 → y ≠ 0 → s/x+s/y = s*(x+y)/(x*y) := by
    intro x y hx hy
    field_simp
    <;> ring
  have pr : ∀ x y : K, s/x * (s/y) = q/(x*y) := by
    intro x y
    rw [div_mul_div_comm,←pow_two,hsq]
  have huv : u*v ≠ 0 := by rw [hn]; exact fun e => mul_ne_zero ha hb (σ.injective (e.trans (map_zero σ).symm))
  have hu := left_ne_zero_of_mul huv
  have hv := right_ne_zero_of_mul huv
  refine ⟨eq a b ha hb,pr a b,?_,?_⟩
  · apply matchPair
    · rw [eq u v hu hv, ← map_add, eq a b ha hb, ht,hn,map_div₀]
    · rw [pr u v, ←map_mul,pr a b,hn,map_div₀,hq]
  · intro hm hsum he
    have h : u + v = σ (a+b) := by
      rw [map_add]
      rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [h₁,h₂]
      · rw [h₁,h₂,add_comm]
    rw [h,map_mul] at ht
    have hz : σ (a+b) ≠ 0 := fun e => hsum (σ.injective (e.trans (map_zero σ).symm))
    exact hm (mul_right_cancel₀ hz ht.symm)
