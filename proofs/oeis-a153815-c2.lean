import OMAStatements.S_oeis_a153815_c2
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Ring

open OMA.S_oeis_a153815_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a153815_c2.main := by
  intro R inst₁ inst₂ inst₃ n m c s a b v hu hv hi hs hd hl hr
  have he : a = -(s*v) := by
    calc
      a = a * (c*c + s*s) - c * (c*a-s*b) := by rw [hu,hi]; simp
      _ = -(s*v) := by rw [hv]; ring
  refine ⟨he,?_⟩
  rw [he,neg_neg_iff_pos]
  rcases hs with ⟨hm,hsp⟩ | ⟨hm,hsn⟩ <;>
    rcases hd with ⟨hn,hvp⟩ | ⟨hn,hvn⟩
  · have h := mul_pos hsp hvp
    exact ⟨fun _ => by omega,fun _ => h⟩
  · have h := mul_neg_of_pos_of_neg hsp hvn
    constructor
    · intro hp
      exact False.elim ((not_lt_of_ge (le_of_lt h)) hp)
    · intro hc
      omega
  · have h := mul_neg_of_neg_of_pos hsn hvp
    constructor
    · intro hp
      exact False.elim ((not_lt_of_ge (le_of_lt h)) hp)
    · intro hc
      omega
  · have h := mul_pos_of_neg_of_neg hsn hvn
    exact ⟨fun _ => by omega,fun _ => h⟩
