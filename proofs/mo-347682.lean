import OMAStatements.S_mo_347682

namespace OMA.S_mo_347682.Sol3

theorem cardSL (F : Type) [Field F] [Fintype F] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) * Nat.card Fˣ =
      Nat.card (GL (Fin 2) F) := by
  classical
  let D : GL (Fin 2) F →* Fˣ := Matrix.GeneralLinearGroup.det
  have hs : Function.Surjective D := Matrix.GeneralLinearGroup.det_surjective
  have e : Matrix.SpecialLinearGroup (Fin 2) F ≃ D.ker :=
    { toFun := fun g => ⟨Matrix.SpecialLinearGroup.toGL g, by
        rw [MonoidHom.mem_ker]; ext; simp [D]⟩
      invFun := fun x => ⟨x.1.1, by
        have := x.2
        rw [MonoidHom.mem_ker] at this
        have h2 := congrArg Units.val this
        simpa [D] using h2⟩
      left_inv := fun g => by ext; rfl
      right_inv := fun x => by ext; rfl }
  rw [Nat.card_congr e, ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective D hs).toEquiv,
    mul_comm, ← Subgroup.card_eq_card_quotient_mul_card_subgroup]

end OMA.S_mo_347682.Sol3

open OMA.S_mo_347682.Sol3 in
theorem OMA.solution : type_of% @OMA.S_mo_347682.main := by
  intro F _ _
  classical
  set q : ℕ := Fintype.card F with hq
  have hq2 : 2 ≤ q := by
    have := Fintype.one_lt_card (α := F); omega
  have hU : Nat.card Fˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hGL := Matrix.card_GL_field (𝔽 := F) 2
  have hS := cardSL F
  rw [hGL, hU] at hS
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one] at hS
  have hP : ∀ m : ℕ, Nat.card (Polynomial.degreeLT F m) = q ^ m := by
    intro m
    rw [Nat.card_congr (Polynomial.degreeLTEquiv F m).toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hSR : (Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) : ℝ) * ((q : ℝ) - 1) =
      ((q : ℝ) ^ 2 - 1) * ((q : ℝ) ^ 2 - q) := by
    rw [← hq1]
    have h1 : q ^ 0 ≤ q ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : q ^ 1 ≤ q ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have := congrArg (fun n : ℕ => (n : ℝ)) hS
    simp only [Nat.cast_mul] at this
    rw [this, Nat.cast_sub h1, Nat.cast_sub h2]
    push_cast; ring
  have hqpos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hcard : (Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) : ℝ) = (q : ℝ) * ((q : ℝ) ^ 2 - 1) := by
    have hne : (q : ℝ) - 1 ≠ 0 := hqpos.ne'
    have : ((q : ℝ) ^ 2 - 1) * ((q : ℝ) ^ 2 - q) = ((q : ℝ) * ((q : ℝ) ^ 2 - 1)) * ((q : ℝ) - 1) := by ring
    rw [this] at hSR
    exact mul_right_cancel₀ hne hSR
  rw [hcard, hU, hq1]
  simp_rw [hP]
  have hr : (q : ℝ)⁻¹ ^ 2 < 1 := by
    have : (q : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hqR
    have h0 : 0 ≤ (q : ℝ)⁻¹ := by positivity
    nlinarith
  have hsum : ∑' n : ℕ, 1 / (((q : ℝ) - 1) * ((q ^ (2 * (n + 1) + 1) : ℕ) : ℝ)) =
      (1 / (((q : ℝ) - 1) * (q : ℝ) ^ 3)) * (1 - (q : ℝ)⁻¹ ^ 2)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (by positivity) hr, ← tsum_mul_left]
    congr 1; ext n
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    push_cast
    rw [← pow_mul, inv_pow]
    field_simp
    ring
  rw [hsum]
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1' : (q : ℝ) - 1 ≠ 0 := hqpos.ne'
  have hq2' : (q : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hq3 : 1 - (q : ℝ)⁻¹ ^ 2 ≠ 0 := by linarith
  have hq4 : 1 - (q : ℝ)⁻¹ ≠ 0 := by
    have : (q : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hqR
    linarith
  field_simp
  ring
