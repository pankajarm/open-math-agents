import OMAStatements.S_mo_375826_c2
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sets
import Mathlib.Order.Monotone.Basic

open OMA.S_mo_375826_c2

theorem OMA.solution : type_of% @OMA.S_mo_375826_c2.main := by
  intro d
  have bound (v : Fin d → ℤ) (hv : Admissible v) (z : ℤ) :
      Fintype.card {i : Fin d // v i = z ∨ v i = -z} ≤ 2 := by
    obtain ⟨k,hk,σ,orbit⟩ := hv
    have reg : StrictAnti (shifted k) := by
      intro i j lt
      have h := hk lt.le
      have ij : i.val < j.val := lt
      unfold shifted
      omega
    let S := {i : Fin d // v i = z ∨ v i = -z}
    let mark (i : S) : Bool := decide (shifted k (σ i.val) = z)
    have options (i : S) :
        shifted k (σ i.val) = z ∨ shifted k (σ i.val) = -z := by
      have a := i.property
      have b := orbit i.val
      omega
    have inj : Function.Injective mark := by
      intro i j e
      have h : shifted k (σ i.val) = z ↔ shifted k (σ j.val) = z := by
        simpa only [mark, decide_eq_decide] using e
      apply Subtype.ext
      apply σ.injective
      apply reg.injective
      have p := options i
      have q := options j
      omega
    simpa only [Fintype.card_bool] using Fintype.card_le_of_injective mark inj
  refine ⟨bound, ?_⟩
  constructor
  · intro h
    have b := bound _ h 1
    let mapOne (i : Fin d) : {j : Fin d // (1 : ℤ) = 1 ∨ (1 : ℤ) = -1} :=
      ⟨i, Or.inl rfl⟩
    have inj : Function.Injective mapOne := fun _ _ eq => congrArg Subtype.val eq
    simpa only [Fintype.card_fin] using (Fintype.card_le_of_injective mapOne inj).trans b
  · intro small
    refine ⟨fun _ => -1, fun _ _ _ => le_rfl, Equiv.refl _, ?_⟩
    intro i
    simp only [Equiv.refl_apply, shifted]
    omega
