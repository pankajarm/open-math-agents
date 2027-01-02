import OMAStatements.S_wp_values_of_the_van_der_waerden_numbers_c2
import Mathlib

namespace V3vdw
open OMA.S_wp_values_of_the_van_der_waerden_numbers_c2

theorem lower (r k N : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) (h : vdWForall r k N) : r * (k - 1) < N := by
  by_contra hN
  push Not at hN
  have hk1 : 0 < k - 1 := by omega
  let color : Fin N → Fin r := fun x => ⟨x.val / (k - 1), by
    have := x.isLt
    rw [Nat.div_lt_iff_lt_mul hk1]
    calc x.val < N := this
      _ ≤ r * (k - 1) := hN⟩
  obtain ⟨c, a, d, hlen, hall⟩ := h color
  have h0 := hall ⟨0, by omega⟩
  have h1 := hall ⟨k - 1, by omega⟩
  have e0 := congrArg Fin.val h0
  have e1 := congrArg Fin.val h1
  simp only [color] at e0 e1
  have key : (a.val + (k - 1) * (d.val + 1)) / (k - 1) = a.val / (k - 1) + (d.val + 1) := by
    rw [mul_comm]; exact Nat.add_mul_div_right _ _ hk1
  simp only [zero_mul, add_zero] at e0
  omega

theorem upper (r : ℕ) : vdWForall r 2 (r + 1) := by
  intro color
  obtain ⟨x, y, hxy, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt color (by simp)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hlt
  · refine ⟨color x, x, ⟨y.val - x.val - 1, by omega⟩, by simp; omega, ?_⟩
    intro i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Fin.isValue, Fin.val_one, one_mul]
      rw [hc]; congr 1; ext; simp; omega
  · refine ⟨color y, y, ⟨x.val - y.val - 1, by omega⟩, by simp; omega, ?_⟩
    intro i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Fin.isValue, Fin.val_one, one_mul]
      rw [← hc]; congr 1; ext; simp; omega

theorem W2 (r : ℕ) (hr : 1 ≤ r) : W r 2 = r + 1 := by
  apply le_antisymm
  · exact Nat.sInf_le (upper r)
  · apply le_csInf ⟨r + 1, upper r⟩
    intro N hN
    have := lower r 2 N hr le_rfl hN
    simp at this
    omega

end V3vdw

theorem OMA.solution : type_of% @OMA.S_wp_values_of_the_van_der_waerden_numbers_c2.main := ⟨V3vdw.lower, V3vdw.W2⟩
