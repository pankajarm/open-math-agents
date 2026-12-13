import OMAStatements.S_mo_447599
import Mathlib
-- Credit: @pankajarm

theorem OMA.x213w5_part1 (n m : ℕ) (s : ℝ) (ξ : Fin n → ℝ) (uhat : ℝ) (hs : 0 ≤ s) :
    Real.sqrt (∑ j : Fin n, (ξ j) ^ 2) ^ (2 * ((m : ℝ) + s)) * uhat ^ 2 =
      Real.sqrt (∑ j : Fin n, (ξ j) ^ 2) ^ (2 * s) *
        (Real.sqrt (∑ j : Fin n, (ξ j) ^ 2) ^ m * uhat) ^ 2 ∧
    Real.sqrt (∑ j : Fin n, (ξ j) ^ 2) ^ (2 * m) = (∑ j : Fin n, (ξ j) ^ 2) ^ m := by
  set S := ∑ j : Fin n, (ξ j) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  set r := Real.sqrt S with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hpow : r ^ (2 * m) = S ^ m := by
    rw [pow_mul, hr, Real.sq_sqrt hS0]
  refine ⟨?_, hpow⟩
  by_cases h0 : (2 * (m : ℝ)) + 2 * s = 0
  · have hm : (m : ℝ) = 0 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hs0 : s = 0 := by linarith
    have hm' : m = 0 := by exact_mod_cast hm
    subst hm'
    rw [hs0]
    simp
  · rw [show 2 * ((m : ℝ) + s) = 2 * (m : ℝ) + 2 * s by ring, Real.rpow_add' hr0 h0]
    have : r ^ (2 * (m : ℝ)) = (r ^ m) ^ 2 := by
      rw [show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        ← pow_mul, mul_comm]
    rw [this]
    ring

theorem OMA.x213w5_hasDeriv (m : ℕ) (u : ℝ → ℝ) (hu : ContDiff ℝ ((2 * m : ℕ) : ℕ∞) u)
    (k : ℕ) (hk : k < 2 * m) (x : ℝ) :
    HasDerivAt (iteratedDeriv k u) (iteratedDeriv (k + 1) u x) x := by
  rw [iteratedDeriv_succ]
  apply DifferentiableAt.hasDerivAt
  apply (hu.differentiable_iteratedDeriv k _).differentiableAt
  exact_mod_cast hk

theorem OMA.x213w5_cont (m : ℕ) (u : ℝ → ℝ) (hu : ContDiff ℝ ((2 * m : ℕ) : ℕ∞) u)
    (k : ℕ) (hk : k ≤ 2 * m) : Continuous (iteratedDeriv k u) := by
  apply hu.continuous_iteratedDeriv k
  exact_mod_cast hk

theorem OMA.x213w5_step (m : ℕ) (a b : ℝ) (u : ℝ → ℝ) (hu : ContDiff ℝ ((2 * m : ℕ) : ℕ∞) u)
    (h0 : ∀ k < 2 * m, iteratedDeriv k u a = 0 ∧ iteratedDeriv k u b = 0)
    (j : ℕ) (hj : j < m) :
    (∫ x in a..b, iteratedDeriv j u x * iteratedDeriv (2 * m - j) u x) =
      -∫ x in a..b, iteratedDeriv (j + 1) u x * iteratedDeriv (2 * m - (j + 1)) u x := by
  have e : 2 * m - j = (2 * m - (j + 1)) + 1 := by omega
  rw [e]
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => OMA.x213w5_hasDeriv m u hu j (by omega) x)
    (fun x _ => OMA.x213w5_hasDeriv m u hu (2 * m - (j + 1)) (by omega) x)
    ((OMA.x213w5_cont m u hu (j + 1) (by omega)).intervalIntegrable _ _)
    ((OMA.x213w5_cont m u hu _ (by omega)).intervalIntegrable _ _)]
  rw [(h0 j (by omega)).1, (h0 j (by omega)).2]
  simp

theorem OMA.x213w5_iter (m : ℕ) (a b : ℝ) (u : ℝ → ℝ) (hu : ContDiff ℝ ((2 * m : ℕ) : ℕ∞) u)
    (h0 : ∀ k < 2 * m, iteratedDeriv k u a = 0 ∧ iteratedDeriv k u b = 0) :
    ∀ j ≤ m, (∫ x in a..b, iteratedDeriv 0 u x * iteratedDeriv (2 * m - 0) u x) =
      (-1 : ℝ) ^ j * ∫ x in a..b, iteratedDeriv j u x * iteratedDeriv (2 * m - j) u x := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [ih (by omega), OMA.x213w5_step m a b u hu h0 j (by omega), pow_succ]
    ring

theorem OMA.x213w5_part2 (m : ℕ) (a b : ℝ) (u : ℝ → ℝ) (hu : ContDiff ℝ ((2 * m : ℕ) : ℕ∞) u)
    (h0 : ∀ k < 2 * m, iteratedDeriv k u a = 0 ∧ iteratedDeriv k u b = 0) :
    (∫ x in a..b, u x * ((-1 : ℝ) ^ m * iteratedDeriv (2 * m) u x)) =
      ∫ x in a..b, (iteratedDeriv m u x) ^ 2 := by
  have h := OMA.x213w5_iter m a b u hu h0 m le_rfl
  simp only [iteratedDeriv_zero, Nat.sub_zero] at h
  have e : 2 * m - m = m := by omega
  rw [e] at h
  have e2 : (∫ x in a..b, u x * ((-1 : ℝ) ^ m * iteratedDeriv (2 * m) u x)) =
      (-1 : ℝ) ^ m * ∫ x in a..b, u x * iteratedDeriv (2 * m) u x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext x; ring
  rw [e2, h, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp only [neg_one_sq, one_pow, one_mul]
  congr 1; ext x; ring

theorem OMA.solution : type_of% @OMA.S_mo_447599.main := by
  refine ⟨?_, ?_⟩
  · intro n m s ξ uhat hs
    exact OMA.x213w5_part1 n m s ξ uhat hs
  · intro m a b u _ hu h0
    exact OMA.x213w5_part2 m a b u hu h0
