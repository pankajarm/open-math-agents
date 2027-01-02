import OMAStatements.S_mo_405530_c2
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_mo_405530_c2

theorem OMA.solution : type_of% @OMA.S_mo_405530_c2.main := by
  intro V T E bd cycle w t coc trivial
  constructor
  · intro he; simp [he,relative]
  intro h s hs
  let w' := fun e => w e + diff h e
  let z := fun e : Edge V => h e.1 * w e - w e * h e.2 + h e.1 * diff h e
  let u := fun i => h i - s i + t i
  let f := fun i => u i * s i - t i * h i
  have triangle :
      (∑ a ∈ T, cup w' a) - (∑ a ∈ T, cup w a) = ∑ a ∈ T, cob z a := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨i,j,k⟩ ha
    have hw : w (i,k) = w (j,k) + w (i,j) := by
      have c := coc _ ha
      simp only [cob] at c
      apply Eq.symm
      apply sub_eq_zero.mp
      calc
        _ = w (j,k) - w (i,k) + w (i,j) := by ring
        _ = 0 := c
    simp only [cup,w',cob,z,diff,hw]
    ring
  have edge : (∑ e ∈ E, z e) -
      ((∑ e ∈ E, s e.1*w' e) - ∑ e ∈ E, t e.1*w e) = ∑ e ∈ E, diff f e := by
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ he
    have tw : t j - t i = w (i,j) := trivial _ he
    have sw : s j - s i = w (i,j) + (h j - h i) := hs _ he
    have es := sub_eq_iff_eq_add.mp sw
    have et := sub_eq_iff_eq_add.mp tw
    simp only [z,w',diff,f,u,es,et]
    ring
  rw [cycle] at edge
  rw [bd] at triangle
  unfold relative
  apply sub_eq_zero.mp
  calc
    _ = ((∑ a ∈ T, cup w' a) - (∑ a ∈ T, cup w a)) -
        ((∑ e ∈ E, s e.1*w' e) - ∑ e ∈ E, t e.1*w e) := by unfold w'; ring
    _ = 0 := by rw [triangle,edge]
