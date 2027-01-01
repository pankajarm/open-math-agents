import OMAStatements.S_mo_490904_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_490904_c2

theorem OMA.solution : type_of% @OMA.S_mo_490904_c2.main := by
  intro K _
  have image (x y z : K) : (∃ p, incidence x y z p) ↔ x*y = z^2 := by
    constructor
    · rintro ⟨(_ | t), hp⟩
      · obtain ⟨rfl, rfl⟩ : x = 0 ∧ z = 0 := hp
        simp
      · obtain ⟨hz, hy⟩ : z = x*t ∧ y = z*t := hp
        rw [hy, hz]
        ring
    · intro h
      by_cases hx : x = 0
      · rw [hx, zero_mul] at h
        exact ⟨none, hx, eq_zero_of_pow_eq_zero h.symm⟩
      · refine ⟨some (z/x), ?_⟩
        change z = x*(z/x) ∧ y = z*(z/x)
        constructor
        · field_simp
        · rw [← mul_div_assoc, ← sq, ← h]
          field_simp
  refine ⟨?_, ?_, image, ?_, ?_⟩
  · intro x y z t
    change z = x*t ∧ y = z*t ↔ _
    exact and_congr_right fun e => by rw [e, mul_assoc, sq]
  · intro x y z s
    by_cases hs : s = 0
    · simp [opposite, hs, incidence, and_comm]
    rw [opposite, if_neg hs]
    change z = x*s⁻¹ ∧ y = z*s⁻¹ ↔ _
    constructor
    · rintro ⟨hz,hy⟩
      rw [hy, hz]
      constructor <;> field_simp
    · rintro ⟨hz,hx⟩
      rw [hx, hz]
      constructor <;> field_simp
  · intro x y z h hv
    by_cases hx : x = 0
    · have hz := eq_zero_of_pow_eq_zero (show z^2 = 0 by rw [← h, hx, zero_mul])
      refine ⟨none, ⟨hx,hz⟩, ?_⟩
      rintro (_ | t) hp
      · rfl
      · have hy : y = 0 := by
          have he : y = z*t := hp.2
          simpa [hz] using he
        exact (hv (by rw [hx, hy, hz])).elim
    · obtain ⟨p,hp⟩ := (image x y z).mpr h
      refine ⟨p,hp,?_⟩
      intro q hq
      cases p with
      | none => exact (hx hp.1).elim
      | some t =>
        cases q with
        | none => exact (hx hq.1).elim
        | some s => exact congrArg some (mul_left_cancel₀ hx (hq.1.symm.trans hp.1))
  · intro p
    cases p <;> simp [incidence]
