import OMAStatements.S_mo_455962
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_455962 in
theorem OMA.solution : type_of% @OMA.S_mo_455962.main := by
  intro K V _ _ _
  have hsym : ∀ (X : V →ₗ[K] Ambient K V) x, symbol X x = (X x).2 := fun X x => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X
    unfold isotropicLift
    simp only [pairing, hsym, Prod.snd_zero, Prod.fst_zero, map_zero, LinearMap.zero_apply,
      sub_zero, zero_sub]
    constructor
    · intro h x y; have := h x y; linear_combination this
    · intro h x y; rw [h x y]; ring
  · intro B hB
    refine ⟨LinearMap.prod 0 B, ?_, ?_⟩
    · intro x y
      simp [pairing, hB x y]
    · ext x y; rfl
  · intro X Y
    constructor
    · intro h
      refine ⟨(LinearMap.fst K V (Module.Dual K V)).comp (X - Y), fun x => ?_⟩
      have h2 : (X x).2 = (Y x).2 := by rw [← hsym, ← hsym, h]
      ext
      · simp
      · simp [h2]
    · rintro ⟨A, hA⟩
      ext x y
      simp [hsym, hA]
  · intro X Y a
    ext x y; simp [hsym]
  · intro T e hT hTe X Y hXY x y
    rw [hsym, hsym, hXY]
    have := hT (X x) (y, 0)
    rw [hTe] at this
    simpa [pairing] using this
