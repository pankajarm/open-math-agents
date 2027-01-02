import OMAStatements.S_arxiv_2303_14266_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2303_14266_c2

open Finset
variable {K : Type} [Field K] [DecidableEq K]

private theorem drop (s : Finset K) (a : K) (ha : a ∈ s) :
    (∑ x ∈ s, (x-a)*residue s x) = ∑ x ∈ s.erase a, residue (s.erase a) x := by
  rw [← sum_erase_add _ _ ha]
  simp only [sub_self, zero_mul, add_zero]
  apply sum_congr rfl
  intro x hx
  have ax := (mem_erase.mp hx).1
  have am : a ∈ s.erase x := mem_erase.mpr ⟨ax.symm,ha⟩
  unfold residue
  rw [← mul_prod_erase (s.erase x) (fun y => (x-y)⁻¹) am,← mul_assoc,
    mul_inv_cancel₀ (sub_ne_zero.mpr ax),one_mul,erase_right_comm]

private theorem vanish (s : Finset K) (hs : 1 < s.card) :
    (∑ x ∈ s, residue s x) = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hs
    have prior (x : K) (hx : x ∈ s) : (∑ i ∈ s.erase x, residue (s.erase x) i) =
        (if s.card = 2 then 1 else 0) := by
      have card := card_erase_of_mem hx
      split
      · obtain ⟨z,hz⟩ := card_eq_one.mp (show (s.erase x).card = 1 by omega)
        simp [hz,residue]
      · exact ih _ (erase_ssubset hx) (by omega)
    have z : (a-b) * ∑ x ∈ s, residue s x = 0 := by
      calc
        _ = (∑ x ∈ s, (x-b)*residue s x) - (∑ x ∈ s, (x-a)*residue s x) := by
          rw [mul_sum, ← sum_sub_distrib]
          apply sum_congr rfl
          intro x _
          ring
        _ = 0 := by rw [drop s b hb,drop s a ha,prior b hb,prior a ha,sub_self]
    exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ne)

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_14266_c2.main := by
  intro K _ _ X Y hx hy hd
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have ne : a ≠ b := by
    intro h
    subst b
    exact disjoint_left.mp hd ha hb
  have z := vanish (X ∪ Y) (one_lt_card.mpr ⟨a,mem_union_left _ ha,b,mem_union_right _ hb,ne⟩)
  rw [sum_union hd] at z
  rw [eq_neg_of_add_eq_zero_left z,neg_mul,mul_neg]
