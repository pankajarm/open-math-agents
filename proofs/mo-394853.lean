import OMAStatements.S_mo_394853
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_394853 in
theorem OMA.solution : type_of% @OMA.S_mo_394853.main := by
  refine ⟨fun p x => ?_, fun p hp => ?_, ⟨![1, 0, 0, 0], ![0, 1, 0, 0], ?_, ?_⟩, ?_⟩
  · unfold lorentz; ring
  · funext i
    have h := hp (Pi.single i 1)
    fin_cases i <;> simpa [lorentz] using h
  · simp [lorentz]
  · simp [lorentz]
  · intro m hm p
    simp only [massHyperboloidPos, Set.mem_setOf_eq, lorentz]
    constructor
    · rintro ⟨h1, h2⟩
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos h2]
      nlinarith
    · intro h
      have hpos : 0 < m ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by positivity
      have h0 : 0 < p 0 := by rw [h]; exact Real.sqrt_pos.mpr hpos
      refine ⟨?_, h0⟩
      have : p 0 ^ 2 = m ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
        rw [h]; exact Real.sq_sqrt hpos.le
      nlinarith
