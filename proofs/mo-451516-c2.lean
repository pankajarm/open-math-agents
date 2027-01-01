import OMAStatements.S_mo_451516_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_451516_c2

theorem OMA.solution : type_of% @OMA.S_mo_451516_c2.main := by
  intro I φ c ν B hb h i j ω d
  have estimate (t : ℝ) (ht : 0 ≤ t) : |slip φ i j ω t - t*d| ≤ 2*B := by
    obtain ⟨li, ui⟩ := abs_le.mp (h t ht i)
    obtain ⟨lj, uj⟩ := abs_le.mp (h t ht j)
    unfold slip
    dsimp [d]
    apply abs_le.mpr
    constructor <;> linarith
  have rate (t : ℝ) (ht : 0 < t) : |slip φ i j ω t / t - d| ≤ 2*B/t := by
    have eq : slip φ i j ω t / t - d = (slip φ i j ω t - t*d)/t := by
      rw [sub_div, mul_comm t d, mul_div_cancel_right₀ _ ht.ne']
    rw [eq, abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_right (estimate t ht.le) ht.le
  refine ⟨?_, rate, ?_, ?_⟩
  · intro u t
    unfold slip
    ring
  · intro ε he
    refine ⟨2*B/ε, ?_⟩
    intro t ht
    have tp := lt_of_le_of_lt (div_nonneg (by linarith : 0 ≤ 2*B) he.le) ht
    apply lt_of_le_of_lt (rate t tp)
    apply (div_lt_iff₀ tp).mpr
    rw [mul_comm ε t]
    exact (div_lt_iff₀ he).mp ht
  · constructor
    · rintro ⟨C, hc⟩
      have cp := le_trans (abs_nonneg _) (hc 0 le_rfl)
      by_contra bad
      have dn : d ≠ 0 := sub_ne_zero.mpr bad
      let t := (C+2*B+1) / |d|
      have tp : 0 ≤ t := div_nonneg (by linarith) (abs_nonneg _)
      have td : |t*d| = C+2*B+1 := by
        rw [abs_mul, abs_of_nonneg tp]
        exact div_mul_cancel₀ _ (abs_ne_zero.mpr dn)
      have bound := abs_sub_le (t*d) (slip φ i j ω t) 0
      rw [sub_zero, sub_zero, abs_sub_comm (t*d), td] at bound
      linarith [hc t tp, estimate t tp]
    · intro eq
      have zero : d = 0 := sub_eq_zero.mpr eq
      exact ⟨2*B, fun t ht => by simpa [zero] using estimate t ht⟩
