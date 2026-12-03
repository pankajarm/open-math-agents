import OMAStatements.S_mo_445478
import Mathlib

namespace OMA.P445478

variable {L : Type*} [Order.Frame L]

def closedN (a : L) : Nucleus L where
  toFun x := a ⊔ x
  map_inf' x y := sup_inf_left a x y
  idempotent' x := by simp
  le_apply' x := le_sup_right

def openN (a : L) : Nucleus L where
  toFun x := a ⇨ x
  map_inf' x y := himp_inf_distrib a x y
  idempotent' x := by simp
  le_apply' x := le_himp

lemma closedN_apply (a x : L) : closedN a x = a ⊔ x := rfl
lemma openN_apply (a x : L) : openN a x = a ⇨ x := rfl

lemma isCompl_closed_open (a : L) : IsCompl (closedN a) (openN a) := by
  constructor
  · rw [disjoint_iff_inf_le]
    intro x
    change (a ⊔ x) ⊓ (a ⇨ x) ≤ x
    rw [inf_sup_right]
    exact sup_le (by rw [inf_himp]; exact inf_le_right) inf_le_left
  · rw [codisjoint_iff_le_sup]
    set n := closedN a ⊔ openN a
    have h1 : closedN a ≤ n := le_sup_left
    have h2 : openN a ≤ n := le_sup_right
    intro x
    change ⊤ ≤ n x
    have ha : a ≤ n x := le_trans le_sup_left (h1 x)
    have := h2 (n x)
    rw [Nucleus.idempotent] at this
    change a ⇨ n x ≤ n x at this
    rw [himp_eq_top_iff.mpr ha] at this
    exact this

lemma compl_regular {H : Type*} [HeytingAlgebra H] {k l : H} (h : IsCompl k l) :
    kᶜᶜ = k := by
  rw [h.compl_eq, h.symm.compl_eq]

end OMA.P445478

open OMA.P445478 in
theorem OMA.solution : type_of% @OMA.S_mo_445478.main := by
  intro L _ j
  set S := {k : Nucleus L | j ≤ k ∧ ∃ l, IsCompl k l} with hS
  constructor
  · intro hj
    apply le_antisymm (le_sInf fun k hk => hk.1)
    set m := jᶜ with hm
    have hjm : j = mᶜ := hj.symm
    rw [hjm, le_compl_iff_disjoint_right, disjoint_iff_inf_le]
    intro x
    change (sInf S) x ⊓ m x ≤ x
    let e := closedN (m x) ⊓ openN x
    let e' := openN (m x) ⊔ closedN x
    have hc : IsCompl e e' := (isCompl_closed_open (m x)).inf_sup (isCompl_closed_open x).symm
    have hem : e ≤ m := by
      intro y
      change (m x ⊔ y) ⊓ (x ⇨ y) ≤ m y
      rw [inf_sup_right]
      refine sup_le ?_ (le_trans inf_le_left Nucleus.le_apply)
      calc m x ⊓ (x ⇨ y) ≤ m x ⊓ m (x ⇨ y) := inf_le_inf_left _ Nucleus.le_apply
        _ = m (x ⊓ (x ⇨ y)) := Nucleus.map_inf.symm
        _ ≤ m y := Nucleus.monotone (by rw [inf_himp]; exact inf_le_right)
    have hjm' : Disjoint j m := by rw [hm]; exact disjoint_compl_right
    have he'S : e' ∈ S := by
      refine ⟨?_, e, hc.symm⟩
      rw [hc.le_right_iff]
      exact hjm'.mono_right hem
    have hex : e x = m x := by
      change (m x ⊔ x) ⊓ (x ⇨ x) = m x
      rw [himp_self, inf_top_eq, sup_eq_left.mpr Nucleus.le_apply]
    calc (sInf S) x ⊓ m x ≤ e' x ⊓ e x := by
          rw [hex]; exact inf_le_inf_right _ (sInf_le he'S x)
      _ = (e' ⊓ e) x := rfl
      _ ≤ (⊥ : Nucleus L) x := (disjoint_iff_inf_le.mp hc.symm.1) x
      _ = x := rfl
  · intro hj
    unfold Heyting.IsRegular
    apply le_antisymm _ le_compl_compl
    conv_rhs => rw [hj]
    refine le_sInf fun k hk => ?_
    obtain ⟨l, hl⟩ := hk.2
    calc jᶜᶜ ≤ kᶜᶜ := compl_le_compl (compl_le_compl hk.1)
      _ = k := compl_regular hl
