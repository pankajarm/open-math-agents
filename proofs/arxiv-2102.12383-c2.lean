import OMAStatements.S_arxiv_2102_12383_c2
import Mathlib

namespace WE04E

open Finset OMA.S_arxiv_2102_12383_c2
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem leg_eq (a : F) : legendre F a = (∑ y : F, if y ^ 2 = a then (1 : ℤ) else 0) - 1 := by
  simp [legendre, Finset.sum_boole]

theorem inner (d u : F) :
    (∑ v : F, if u * v = d then (1 : ℤ) else 0) = if u = 0 then (if d = 0 then (Fintype.card F : ℤ) else 0) else 1 := by
  by_cases hu : u = 0
  · subst hu; by_cases hd : d = 0 <;> simp [hd, eq_comm]
  · rw [if_neg hu]
    have : ∀ v, (u * v = d ↔ v = d / u) := fun v => by
      constructor
      · intro h; rw [← h]; field_simp
      · rintro rfl; field_simp
    simp only [this]; simp

theorem pairs (d : F) :
    (∑ u : F, ∑ v : F, if u * v = d then (1 : ℤ) else 0) = Fintype.card F - 1 + (if d = 0 then (Fintype.card F : ℤ) else 0) := by
  simp only [inner]
  rw [Fintype.sum_eq_add_sum_compl 0]
  simp only [if_true]
  have : ∀ x ∈ ({0}ᶜ : Finset F), (if x = 0 then (if d = 0 then (Fintype.card F : ℤ) else 0) else 1) = 1 := by
    intro x hx; simp at hx; simp [hx]
  rw [Finset.sum_congr rfl this]
  simp [Finset.card_compl]
  rw [Nat.cast_sub Fintype.card_pos]
  push_cast
  ring

def rot (h2 : (2 : F) ≠ 0) : F × F ≃ F × F where
  toFun p := ((p.1 + p.2) / 2, (p.2 - p.1) / 2)
  invFun p := (p.1 - p.2, p.1 + p.2)
  left_inv p := by ext <;> simp <;> field_simp <;> ring
  right_inv p := by ext <;> simp <;> field_simp <;> ring

theorem sq_sum (h2 : (2 : F) ≠ 0) (d : F) :
    (∑ x : F, ∑ y : F, if y ^ 2 = x ^ 2 - d then (1 : ℤ) else 0) = Fintype.card F - 1 + (if d = 0 then (Fintype.card F : ℤ) else 0) := by
  rw [← pairs d, ← Fintype.sum_prod_type' (f := fun x y => if y ^ 2 = x ^ 2 - d then (1 : ℤ) else 0),
    ← Fintype.sum_prod_type' (f := fun u v => if u * v = d then (1 : ℤ) else 0)]
  rw [← (rot h2).sum_comp]
  refine Fintype.sum_congr _ _ fun p => ?_
  simp only [rot, Equiv.coe_fn_mk]
  have key : ((p.2 - p.1) / 2) ^ 2 - ((p.1 + p.2) / 2) ^ 2 = -(p.1 * p.2) := by
    field_simp; ring
  congr 1
  apply propext
  constructor
  · intro h; linear_combination (-1 : F) * h + key
  · intro h; linear_combination key - h

theorem shifted (h2 : (2 : F) ≠ 0) (b c : F) :
    (∑ x : F, legendre F (x ^ 2 + b * x + c)) =
      ∑ x : F, legendre F (x ^ 2 - (b ^ 2 - 4 * c) / 4) := by
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  refine Fintype.sum_equiv (Equiv.addRight (b / 2)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight]
  congr 1
  field_simp
  ring

theorem total (h2 : (2 : F) ≠ 0) (d : F) :
    (∑ x : F, legendre F (x ^ 2 - d)) = -1 + (if d = 0 then (Fintype.card F : ℤ) else 0) := by
  simp only [leg_eq, Finset.sum_sub_distrib, sq_sum h2]
  simp
  ring

end WE04E

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_12383_c2.main := by
  intro F _ _ _ hF b c
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  rw [WE04E.shifted h2, WE04E.total h2]
  by_cases hd : b ^ 2 - 4 * c = 0
  · rw [if_pos (by rw [hd, zero_div]), if_pos hd]; ring
  · rw [if_neg (div_ne_zero hd h4), if_neg hd]; ring
