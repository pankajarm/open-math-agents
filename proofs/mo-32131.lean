import OMAStatements.S_mo_32131
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_32131.main := by
  classical
  set Z : MvPowerSeries {p : ℕ // p.Prime} ℚ := OMA.S_mo_32131.zeta with hZ
  have hZ0 : MvPowerSeries.constantCoeff Z = 1 := rfl
  -- square root
  have ha : PowerSeries.HasSubst (Z - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [hZ0])
  set s : PowerSeries ℚ := PowerSeries.binomialSeries ℚ (1/2 : ℚ) with hs
  have hss : s ^ 2 = 1 + PowerSeries.X := by
    rw [hs, sq, ← PowerSeries.binomialSeries_add]
    have : (1/2 : ℚ) + 1/2 = ((1 : ℕ) : ℚ) := by norm_num
    rw [this, PowerSeries.binomialSeries_nat, pow_one]
  set φ := PowerSeries.substAlgHom (R := ℚ) ha with hφ
  set g : MvPowerSeries {p : ℕ // p.Prime} ℚ := φ s with hg
  have hg2 : g ^ 2 = Z := by
    rw [hg, ← map_pow, hss, map_add, map_one, hφ, PowerSeries.substAlgHom_X]
    ring
  have hc : MvPowerSeries.constantCoeff g ^ 2 = 1 := by
    rw [← map_pow, hg2, hZ0]
  obtain ⟨f, hf2, hf0⟩ : ∃ f : MvPowerSeries {p : ℕ // p.Prime} ℚ,
      f ^ 2 = Z ∧ MvPowerSeries.constantCoeff f = 1 := by
    rcases mul_self_eq_one_iff.mp ((sq _).symm.trans hc) with h | h
    · exact ⟨g, hg2, h⟩
    · exact ⟨-g, by rw [neg_sq, hg2], by simp [h]⟩
  -- derivation
  let i : {p : ℕ // p.Prime} := ⟨2, Nat.prime_two⟩
  set P := MvPowerSeries.pderiv ℚ i Z with hP
  have hP0 : MvPowerSeries.constantCoeff P ≠ 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hP, MvPowerSeries.coeff_pderiv]
    simp [hZ, OMA.S_mo_32131.zeta, MvPowerSeries.coeff_apply]
  let D : Derivation ℚ (MvPowerSeries {p : ℕ // p.Prime} ℚ) (MvPowerSeries {p : ℕ // p.Prime} ℚ) :=
    P⁻¹ • MvPowerSeries.pderiv ℚ i
  have hDZ : D Z = 1 := by
    show P⁻¹ • MvPowerSeries.pderiv ℚ i Z = 1
    rw [smul_eq_mul, ← hP]
    exact MvPowerSeries.inv_mul_cancel P hP0
  refine ⟨D, f, fun k => ?_, hf0, hf2, ?_⟩
  · rw [Derivation.leibniz_pow, hDZ, smul_eq_mul, mul_one, nsmul_eq_mul]
  · have := congrArg D hf2
    rw [hDZ, sq, Derivation.leibniz, smul_eq_mul] at this
    rw [← this]
    ring
