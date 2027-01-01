import OMAStatements.S_mo_303182_c2
import Mathlib

namespace W4a303182

open Matrix Kronecker OMA.S_mo_303182_c2

section one
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem comm_heat (A : Matrix ι ι ℂ) (u : ℝ) : A * heat A u = heat A u * A := by
  have h : Commute A (u • (-(A * A))) := by
    have h1 : Commute A (A * A) := (Commute.refl A).mul_right (Commute.refl A)
    exact (h1.neg_right).smul_right u
  open scoped Matrix.Norms.Operator in
  exact h.exp_right

theorem heat_zero (A : Matrix ι ι ℂ) : heat A 0 = 1 := by
  unfold heat
  rw [zero_smul, NormedSpace.exp_zero]

theorem hasDeriv_heat (A : Matrix ι ι ℂ) (u : ℝ) (i j : ι) :
    HasDerivAt (fun t => heat A t i j) (-((A * heat A u * A) i j)) u := by
  open scoped Matrix.Norms.Operator in
  have h : HasDerivAt (fun t : ℝ => heat A t) (heat A u * (-(A * A))) u :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(A * A)) u
  have h2 := ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u h)
  have e : heat A u * (-(A * A)) = -(A * heat A u * A) := by
    rw [comm_heat, mul_neg, Matrix.mul_assoc]
  rw [e] at h2
  exact h2

theorem cont_heat (A : Matrix ι ι ℂ) (i j : ι) : Continuous fun u => heat A u i j :=
  continuous_iff_continuousAt.mpr fun u => (hasDeriv_heat A u i j).continuousAt

theorem cont_mul (B A : Matrix ι ι ℂ) (i j : ι) : Continuous fun u => (B * heat A u) i j := by
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (cont_heat A k j)

theorem cont_mul' (A : Matrix ι ι ℂ) (i j : ι) : Continuous fun u => (A * heat A u * A) i j := by
  simp only [Matrix.mul_apply (M := A * heat A _)]
  exact continuous_finsetSum _ fun k _ => (cont_mul A A i k).mul continuous_const

theorem integral_core (A : Matrix ι ι ℂ) (i j : ι) :
    ∫ u in (0 : ℝ)..1, (A * heat A u * A) i j = (1 - heat A 1) i j := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun u _ => hasDeriv_heat A u i j) ((cont_mul' A i j).neg.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_neg, heat_zero] at h
  rw [Matrix.sub_apply]
  linear_combination -h

theorem left_rem (A : Matrix ι ι ℂ) : 1 - Q A * A = heat A 1 := by
  have : Q A * A = 1 - heat A 1 := by
    ext i j
    rw [← integral_core, Matrix.mul_apply]
    simp only [Q, Matrix.mul_apply (M := A * heat A _)]
    rw [intervalIntegral.integral_finsetSum (f := fun k u => (A * heat A u) i k * A k j) fun k _ =>
      (Continuous.mul (cont_mul A A i k) continuous_const).intervalIntegrable 0 1]
    exact Finset.sum_congr rfl fun k _ => (intervalIntegral.integral_mul_const _ _).symm
  rw [this, sub_sub_cancel]

theorem right_rem (A : Matrix ι ι ℂ) : 1 - A * Q A = heat A 1 := by
  have : A * Q A = 1 - heat A 1 := by
    ext i j
    rw [← integral_core, Matrix.mul_apply]
    have e : ∀ u, A * heat A u * A = A * (A * heat A u) := fun u => by
      rw [Matrix.mul_assoc, ← comm_heat]
    simp only [Q, e, Matrix.mul_apply (M := A) (N := A * heat A _)]
    rw [intervalIntegral.integral_finsetSum (f := fun k u => A i k * (A * heat A u) k j) fun k _ =>
      (Continuous.mul continuous_const (cont_mul A A k j)).intervalIntegrable 0 1]
    exact Finset.sum_congr rfl fun k _ => (intervalIntegral.integral_const_mul _ _).symm
  rw [this, sub_sub_cancel]

end one

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- `A ↦ A ⊗ 1` as a ring homomorphism. -/
def kl : Matrix m m ℂ →+* Matrix (m × n) (m × n) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix n n ℂ)
  map_one' := one_kronecker_one
  map_mul' A B := by rw [← mul_kronecker_mul, Matrix.one_mul]
  map_zero' := zero_kronecker _
  map_add' A B := add_kronecker _ _ _

def kr : Matrix n n ℂ →+* Matrix (m × n) (m × n) ℂ where
  toFun A := (1 : Matrix m m ℂ) ⊗ₖ A
  map_one' := one_kronecker_one
  map_mul' A B := by rw [← mul_kronecker_mul, Matrix.one_mul]
  map_zero' := kronecker_zero _
  map_add' A B := kronecker_add _ _ _

theorem exp_kl (A : Matrix m m ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix n n ℂ)) = NormedSpace.exp A ⊗ₖ (1 : Matrix n n ℂ) := by
  have hc : Continuous (kl : Matrix m m ℂ →+* Matrix (m × n) (m × n) ℂ) := by
    refine continuous_matrix fun i j => ?_
    change Continuous fun A : Matrix m m ℂ => A i.1 j.1 * (1 : Matrix n n ℂ) i.2 j.2
    exact (continuous_apply_apply i.1 j.1).mul continuous_const
  open scoped Matrix.Norms.Operator in
  exact (NormedSpace.map_exp (kl : Matrix m m ℂ →+* Matrix (m × n) (m × n) ℂ) hc A).symm

theorem exp_kr (A : Matrix n n ℂ) :
    NormedSpace.exp ((1 : Matrix m m ℂ) ⊗ₖ A) = (1 : Matrix m m ℂ) ⊗ₖ NormedSpace.exp A := by
  have hc : Continuous (kr : Matrix n n ℂ →+* Matrix (m × n) (m × n) ℂ) := by
    refine continuous_matrix fun i j => ?_
    change Continuous fun A : Matrix n n ℂ => (1 : Matrix m m ℂ) i.1 j.1 * A i.2 j.2
    exact continuous_const.mul (continuous_apply_apply i.2 j.2)
  open scoped Matrix.Norms.Operator in
  exact (NormedSpace.map_exp (kr : Matrix n n ℂ →+* Matrix (m × n) (m × n) ℂ) hc A).symm

theorem sharp_sq {ε S : Matrix m m ℂ} (T : Matrix n n ℂ) (h1 : ε * ε = 1) (h2 : ε * S = -(S * ε)) :
    sharp ε S T * sharp ε S T = (S * S) ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ (T * T) := by
  unfold sharp
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, h1, h2, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.add_apply, kroneckerMap_apply, Matrix.neg_apply]
  ring

theorem heat_sharp {ε S : Matrix m m ℂ} (T : Matrix n n ℂ) (h1 : ε * ε = 1) (h2 : ε * S = -(S * ε)) (u : ℝ) :
    heat (sharp ε S T) u = heat S u ⊗ₖ heat T u := by
  unfold heat
  rw [sharp_sq T h1 h2]
  have e : u • (-((S * S) ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ (T * T))) =
      (u • (-(S * S))) ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ (u • (-(T * T))) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.add_apply, kroneckerMap_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul]
    ring
  rw [e, Matrix.exp_add_of_commute, exp_kl, exp_kr, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  change _ * _ = _ * _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

end W4a303182

open W4a303182 Matrix Kronecker OMA.S_mo_303182_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_303182_c2.main := by
  intro m n _ _ _ _ ε S T h1 h2
  refine ⟨sharp_sq T h1 h2, ⟨left_rem S, right_rem S⟩, ?_, ?_, ?_, ?_⟩
  · intro i j k l
    have e : ∀ u, sharp ε S T * heat (sharp ε S T) u = (S * heat S u) ⊗ₖ heat T u + (ε * heat S u) ⊗ₖ (T * heat T u) := by
      intro u
      rw [heat_sharp T h1 h2]
      unfold sharp
      rw [Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
    change ∫ u in (0 : ℝ)..1, (sharp ε S T * heat (sharp ε S T) u) (i, k) (j, l) = _
    simp only [e]
    rfl
  · intro i j k l
    rw [left_rem, left_rem, left_rem, heat_sharp T h1 h2]
    rfl
  · intro i j k l
    rw [right_rem, right_rem, right_rem, heat_sharp T h1 h2]
    rfl
  · rw [left_rem, left_rem, left_rem, heat_sharp T h1 h2, trace_kronecker]
