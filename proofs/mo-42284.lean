import OMAStatements.S_mo_42284
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_42284.main := by
  intro R k _ _ _ _ _ r σ hσ hr ⟨x, hx⟩
  set u := x - σ x with hu_def
  have hsu : σ u = -u := by
    rw [hu_def, map_sub, hσ]; ring
  have hu0 : u ≠ 0 := by
    rw [hu_def]; intro h; exact hx (sub_eq_zero.mp h).symm
  have hru : r u = 0 := by
    rw [hu_def, map_sub, hr, sub_self]
  have h2 : σ 2 = 2 := map_ofNat σ 2
  refine ⟨u, hu0, hru, ?_, ?_, ?_, ?_⟩
  · exact pow_ne_zero 2 (mul_ne_zero two_ne_zero hu0)
  · intro p
    simp only [OMA.S_mo_42284.F, map_add, map_mul, hσ, hsu, Prod.mk.injEq]
    constructor <;> ring
  · intro p
    simp only [OMA.S_mo_42284.F, OMA.S_mo_42284.T, map_add, map_mul, hsu, h2,
      Prod.mk.injEq]
    constructor <;> ring
  · refine ⟨(1, 0), (1, u), (1, 0), (0, 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [OMA.S_mo_42284.red]
    · simp [OMA.S_mo_42284.red, hru]
    · simp [OMA.S_mo_42284.F, hu0]
    · simp only [OMA.S_mo_42284.F, map_one, hsu, mul_one, add_neg_cancel, ne_eq,
        Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, true_and]
      intro h
      apply hu0
      have : u * u = 0 := by linear_combination -h
      exact mul_self_eq_zero.mp this
    · simp [OMA.S_mo_42284.proportional, OMA.S_mo_42284.F]
    · simp [OMA.S_mo_42284.proportional, OMA.S_mo_42284.F, hsu]
    · simp [OMA.S_mo_42284.red]
    · simp [OMA.S_mo_42284.red]
    · simp [OMA.S_mo_42284.proportional, OMA.S_mo_42284.red]
