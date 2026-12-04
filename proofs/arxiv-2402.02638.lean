import OMAStatements.S_arxiv_2402_02638
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_02638.main := by
  intro m β ν _ _ _ M J Z hZ
  subst hZ
  let Ml : Matrix (Fin m) (Fin m) ℂ := (M : Matrix (Fin m) (Fin m) ℂ)
  let Mi : Matrix (Fin m) (Fin m) ℂ := (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ)
  have h1 : Mi * Ml = 1 := by simp [Ml, Mi]
  have h2 : Ml * Mi = 1 := by simp [Ml, Mi]
  let e : Matrix (Fin m) (Fin m) ℂ ≃ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    { toFun := fun X => Ml * X * Mi
      invFun := fun X => Mi * X * Ml
      map_add' := fun X Y => by simp [mul_add, add_mul]
      map_smul' := fun c X => by simp
      left_inv := fun X => by
        simp only
        rw [show Mi * (Ml * X * Mi) * Ml = (Mi * Ml) * X * (Mi * Ml) by simp [mul_assoc]]
        simp [h1]
      right_inv := fun X => by
        simp only
        rw [show Ml * (Mi * X * Ml) * Mi = (Ml * Mi) * X * (Ml * Mi) by simp [mul_assoc]]
        simp [h2] }
  let ec := e.toContinuousLinearEquiv
  have hpow : ∀ n : ℕ, (Ml * J * Mi) ^ n = Ml * J ^ n * Mi := by
    intro n
    induction n with
    | zero => simp [h2]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      rw [show Ml * J ^ k * Mi * (Ml * J * Mi) = Ml * J ^ k * (Mi * Ml) * J * Mi by
        simp [mul_assoc]]
      simp [h1, mul_assoc]
  unfold OMA.S_arxiv_2402_02638.mittagLeffler
  have : ec (∑' n : ℕ, (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ • J ^ n) =
      ∑' n : ℕ, ec ((Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ • J ^ n) := ec.map_tsum
  change ∑' n : ℕ, _ = Ml * (∑' n : ℕ, _) * Mi
  have hec : ∀ X, ec X = Ml * X * Mi := fun X => rfl
  rw [hec] at this
  rw [this]
  congr 1
  ext1 n
  rw [hec, hpow]
  simp
