import OMAStatements.S_mo_116469_c2
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Hom.Defs

open OMA.S_mo_116469_c2

theorem OMA.solution : type_of% @OMA.S_mo_116469_c2.main := by
  intro M H _ F S n p δ u van ex1 ex2
  have bij (m : M) (i : ℕ) (hi : n < i) : Function.Bijective (δ m i) := by
    constructor
    · intro x y e
      have h : δ m i (x - y) = 0 := by rw [map_sub, e, sub_self]
      obtain ⟨a, ha⟩ := (ex1 m i _).mp h
      rw [van m i hi a, map_zero] at ha
      exact sub_eq_zero.mp ha.symm
    · intro y
      exact (ex2 m i y).mp (van m (i+1) (by omega) _)
  have shift (m : M) (i : ℕ) (hi : n < i) (k : ℕ) :
      Nonempty (H m i ≃+ H (S^[k] m) (i+k)) := by
    induction k with
    | zero => exact ⟨AddEquiv.refl _⟩
    | succ k ih =>
      obtain ⟨e⟩ := ih
      rw [Function.iterate_succ_apply', ← Nat.add_assoc]
      exact ⟨e.trans (AddEquiv.ofBijective _ (bij _ _ (by omega)))⟩
  refine ⟨bij, shift, ?_, ?_⟩
  · rintro m ⟨k, a, ha⟩ i hi x
    have h := shift m i hi k
    rw [ha] at h
    obtain ⟨e⟩ := h
    apply e.injective
    rw [map_zero]
    exact van _ _ (by omega) _
  · constructor
    · rintro ⟨b, hb⟩ m i hi x
      obtain ⟨e⟩ := shift m i hi (b+1)
      apply e.injective
      rw [map_zero]
      exact hb _ _ (by omega) _
    · exact fun h => ⟨n, h⟩
