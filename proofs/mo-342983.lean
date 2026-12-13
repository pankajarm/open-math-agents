import OMAStatements.S_mo_342983
import Mathlib
-- Credit: @pankajarm

namespace OMA.X198W5C

theorem factor_eq (q : ℚ) (hq : q ≠ 0) (m i : ℕ) (hi : i < m) :
    q ^ m - q ^ i = q ^ m * (1 - q ^ (-((m - i : ℕ) : ℤ))) := by
  rw [mul_sub, mul_one, ← zpow_natCast q m, ← zpow_add₀ hq, ← zpow_natCast q i]
  congr 2
  push_cast [Nat.cast_sub hi.le]
  ring

theorem prod_ident (q : ℚ) (hq : q ≠ 0) (m : ℕ) :
    ∏ i ∈ Finset.range m, (q ^ m - q ^ i) =
      q ^ (m ^ 2) * ∏ j ∈ Finset.Icc 1 m, (1 - q ^ (-(j : ℤ))) := by
  rw [Finset.prod_congr rfl (fun i hi => factor_eq q hq m i (Finset.mem_range.mp hi)),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul, sq]
  congr 1
  rw [← Finset.prod_range_reflect, ← Finset.Ico_add_one_right_eq_Icc 1 m, Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  congr 3
  omega

theorem card_rat {F : Type} [Field F] [Fintype F] (m : ℕ) :
    (Nat.card (Matrix.GeneralLinearGroup (Fin m) F) : ℚ) =
      ∏ i ∈ Finset.range m, ((Fintype.card F : ℚ) ^ m - (Fintype.card F : ℚ) ^ i) := by
  rw [Matrix.card_GL_field, Nat.cast_prod, Fin.prod_univ_eq_prod_range
    (fun i => ((Fintype.card F ^ m - Fintype.card F ^ i : ℕ) : ℚ)) m]
  apply Finset.prod_congr rfl
  intro i hi
  have h1 : 0 < Fintype.card F := Fintype.card_pos
  rw [Nat.cast_sub (Nat.pow_le_pow_right h1 (Finset.mem_range.mp hi).le)]
  push_cast
  rfl

theorem factor_ne (q : ℚ) (hq : 1 < q) (j : ℕ) (hj : 1 ≤ j) : 1 - q ^ (-(j : ℤ)) ≠ 0 := by
  have : q ^ (-(j : ℤ)) < 1 := zpow_lt_one_of_neg₀ hq (by omega)
  linarith

end OMA.X198W5C

open OMA.X198W5C in
theorem OMA.solution : type_of% @OMA.S_mo_342983.main := by
  intro F _ _
  have hq1 : (1 : ℚ) < (Fintype.card F : ℚ) := by exact_mod_cast Fintype.one_lt_card
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := by positivity
  have p2 : ∀ m : ℕ, (Nat.card (Matrix.GeneralLinearGroup (Fin m) F) : ℚ) =
      (Fintype.card F : ℚ) ^ (m ^ 2) *
        ∏ j ∈ Finset.Icc 1 m, (1 - (Fintype.card F : ℚ) ^ (-(j : ℤ))) := fun m => by
    rw [card_rat, prod_ident _ hq0]
  refine ⟨fun m => Matrix.card_GL_field m, fun m => ?_, fun n hn => ?_⟩
  · rw [p2, mul_div_cancel_left₀ _ (pow_ne_zero _ hq0)]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [show k + 1 - 1 = k from rfl]
    set q : ℚ := (Fintype.card F : ℚ) with hqdef
    rw [p2, p2, Finset.prod_inv_distrib, Finset.prod_mul_distrib]
    have hB : ∏ i ∈ Finset.Icc 2 (k + 1), (1 - q ^ (1 - (i : ℤ))) =
        ∏ j ∈ Finset.Icc 1 k, (1 - q ^ (-(j : ℤ))) := by
      rw [← Finset.Ico_add_one_right_eq_Icc 2, ← Finset.Ico_add_one_right_eq_Icc 1, Finset.prod_Ico_eq_prod_range,
        Finset.prod_Ico_eq_prod_range]
      have : k + 1 + 1 - 2 = k + 1 - 1 := by omega
      rw [this]
      apply Finset.prod_congr rfl
      intro j _
      congr 2
      push_cast
      ring
    have hA : ∏ j ∈ Finset.Icc 1 (k + 1), (1 - q ^ (-(j : ℤ))) =
        (1 - q ^ (-((1 : ℕ) : ℤ))) * ∏ i ∈ Finset.Icc 2 (k + 1), (1 - q ^ (-(i : ℤ))) := by
      rw [← Finset.Ico_add_one_right_eq_Icc 1, ← Finset.Ico_add_one_right_eq_Icc 2,
        Finset.prod_eq_prod_Ico_succ_bot (by omega)]
    rw [hB, hA]
    have hX : ∏ i ∈ Finset.Icc 2 (k + 1), (1 - q ^ (-(i : ℤ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi =>
        factor_ne q hq1 i (by have := (Finset.mem_Icc.mp hi).1; omega)
    have hP : ∏ j ∈ Finset.Icc 1 k, (1 - q ^ (-(j : ℤ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi =>
        factor_ne q hq1 i (Finset.mem_Icc.mp hi).1
    generalize ∏ i ∈ Finset.Icc 2 (k + 1), (1 - q ^ (-(i : ℤ))) = X at hX ⊢
    generalize ∏ j ∈ Finset.Icc 1 k, (1 - q ^ (-(j : ℤ))) = P at hP ⊢
    have hq0' : q ≠ 0 := hq0
    have hq1' : q - 1 ≠ 0 := by linarith
    have e1 : q ^ (1 - ((k + 1 : ℕ) : ℤ) ^ 2) = q / q ^ ((k + 1) ^ 2) := by
      rw [zpow_sub₀ hq0', zpow_one, ← zpow_natCast]
      push_cast
      rfl
    have e2 : q ^ (-((1 : ℕ) : ℤ)) = q⁻¹ := by simp
    rw [e1, e2]
    field_simp
