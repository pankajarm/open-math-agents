import OMAStatements.S_mo_123280_c2
import Mathlib.Order.Basic

open OMA.S_mo_123280_c2

theorem OMA.solution : type_of% @OMA.S_mo_123280_c2.main := by
  intro P Q _ _ c d L R hc hd adj
  obtain ⟨ce,ci,cm⟩ := hc
  obtain ⟨de,di,dm⟩ := hd
  have close (a b : Q) (h : d b = b) : d a ≤ b ↔ a ≤ b := by
    constructor
    · exact fun t => le_trans (de a) t
    · intro t
      exact (dm _ _ t).trans_eq h
  refine ⟨⟨?_,?_⟩,fun x y h => (close _ _ h).trans (adj _ _)⟩
  · intro stable y hy
    apply le_antisymm _ (ce _)
    apply (adj _ _).mp
    apply (close _ _ hy).mp
    rw [stable]
    exact (close _ _ hy).mpr ((adj _ _).mpr le_rfl)
  · intro loc x
    have mono (a b : P) (h : a ≤ b) : L a ≤ L b :=
      (adj _ _).mpr (le_trans h ((adj _ _).mp le_rfl))
    apply le_antisymm _ (dm _ _ (mono _ _ (ce _)))
    apply (close _ _ (di _)).mpr
    apply (adj _ _).mpr
    have step := cm _ _ ((adj x _).mp (de (L x)))
    rw [loc _ (di _)] at step
    exact step
