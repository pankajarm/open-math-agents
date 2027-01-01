import OMAStatements.S_mo_403698_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_403698_c2

theorem OMA.solution : type_of% @OMA.S_mo_403698_c2.main := by
  intro K inst
  refine ⟨?_, ?_, ?_⟩
  · intro t u ht
    refine ⟨⟨Or.inl ht, mul_comm _ _⟩, ?_⟩
    intro a b
    constructor
    · rintro ⟨hn, h⟩
      have ha : a ≠ 0 := by
        intro ha
        rw [ha, mul_zero] at h
        have hb := (mul_eq_zero.mp h.symm).resolve_left ht
        exact hn.elim (fun na => na ha) (fun nb => nb hb)
      refine ⟨a/t, div_ne_zero ha ht, (div_mul_cancel₀ a ht).symm, ?_⟩
      apply mul_left_cancel₀ ht
      rw [← h]
      calc
        u*a = u*((a/t)*t) := by rw [div_mul_cancel₀ a ht]
        _ = _ := by ring
    · rintro ⟨k, hk, rfl, rfl⟩
      exact ⟨Or.inl (mul_ne_zero hk ht), by ring⟩
  · intro u a b
    simp [Inc, mul_eq_zero]
  · rintro u a b ⟨hn, hab⟩
    rw [zero_mul] at hab
    by_cases hu : u = 0
    · subst u
      by_cases ha : a = 0
      · subst a
        refine ⟨b, 0, 1, 0, ?_⟩
        intro s
        exact ⟨Or.inr (hn.resolve_left (by simp)), by ring⟩
      · refine ⟨0, b/a, 0, 0, ?_⟩
        intro s
        refine ⟨Or.inl (by simpa using ha), ?_⟩
        calc
          _ = s^2 * (b/a*a) := by ring
          _ = _ := by rw [div_mul_cancel₀ b ha]
    · have ha := (mul_eq_zero.mp hab).resolve_left hu
      subst a
      refine ⟨0, 0, 0, b/u, ?_⟩
      intro s
      refine ⟨Or.inr (hn.resolve_left (by simp)), ?_⟩
      calc
        _ = s^2 * (b/u*u) := by ring
        _ = _ := by rw [div_mul_cancel₀ b hu]
