import OMAStatements.S_mo_371070
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371070.main := by
  intro k _ _ j h0 h1
  have hd : j - 1728 ≠ 0 := sub_ne_zero.mpr h1
  have hΔ : (OMA.S_mo_371070.fam j).Δ = j ^ 2 * (j - 1728) ^ 9 := by
    simp only [OMA.S_mo_371070.fam, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hc4 : (OMA.S_mo_371070.fam j).c₄ = j * (j - 1728) ^ 3 := by
    simp only [OMA.S_mo_371070.fam, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hne : (OMA.S_mo_371070.fam j).Δ ≠ 0 := by
    rw [hΔ]; exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ hd)
  refine ⟨hne, ?_⟩
  intro E _ hE
  haveI : (OMA.S_mo_371070.fam j).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hne⟩
  have hj : (OMA.S_mo_371070.fam j).j = E.j := by
    rw [hE, WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', hΔ, hc4]
    field_simp
  exact WeierstrassCurve.exists_variableChange_of_j_eq _ _ hj
