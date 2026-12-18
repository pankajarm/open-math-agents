import OMAStatements.S_mo_507425
import Mathlib.RingTheory.PowerSeries.Inverse

namespace OMA.S_mo_507425

-- =========================================================================
-- Helper: strong-recursion construction of U satisfying
-- U = 1 + a₁ (qZ) U + a₂ (qZ)² U + a₃ (qZ)³ U² + a₄ (qZ)⁴ U² + a₆ (qZ)⁶ U³
-- =========================================================================

private lemma coeff_X_mul_eq {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_succ_X_mul]

private lemma coeff_X_pow_mul_eq {R : Type*} [CommRing R] (f : PowerSeries R) (k n : ℕ) :
    PowerSeries.coeff (n + k) (PowerSeries.X ^ k * f) = PowerSeries.coeff n f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, PowerSeries.coeff_succ_X_mul, ih]

private lemma coeff_X_pow_mul_of_lt {R : Type*} [CommRing R] (f : PowerSeries R) {k n : ℕ}
    (h : n < k) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases n with
    | zero =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]
    | succ n =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul]
      exact ih (by omega)

-- Truncation agreement: if coeff k f = coeff k g for all k ≤ N, then coeff N (f * g') etc.
private lemma coeff_mul_congr {R : Type*} [CommRing R] {f₁ f₂ g₁ g₂ : PowerSeries R} {N : ℕ}
    (hf : ∀ k ≤ N, PowerSeries.coeff k f₁ = PowerSeries.coeff k f₂)
    (hg : ∀ k ≤ N, PowerSeries.coeff k g₁ = PowerSeries.coeff k g₂) :
    PowerSeries.coeff N (f₁ * g₁) = PowerSeries.coeff N (f₂ * g₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx1 : x.1 ≤ N := by
    have := Finset.mem_antidiagonal.mp hx
    omega
  have hx2 : x.2 ≤ N := by
    have := Finset.mem_antidiagonal.mp hx
    omega
  rw [hf x.1 hx1, hg x.2 hx2]

private lemma coeff_pow_congr {R : Type*} [CommRing R] {f₁ f₂ : PowerSeries R} (m : ℕ) {N : ℕ}
    (hf : ∀ k ≤ N, PowerSeries.coeff k f₁ = PowerSeries.coeff k f₂) :
    PowerSeries.coeff N (f₁ ^ m) = PowerSeries.coeff N (f₂ ^ m) := by
  induction m generalizing N with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_congr (fun k hk => ih (fun j hj => hf j (le_trans hj hk))) hf

-- Right-hand side operator for the universal U equation with parameter W = X * Z
private noncomputable def rhsOp (a₁ a₂ a₃ a₄ a₆ : ℤ) (W : PowerSeries ℤ) (U : PowerSeries ℤ) : PowerSeries ℤ :=
  1 + PowerSeries.C a₁ * W * U +
    PowerSeries.C a₂ * W ^ 2 * U +
    PowerSeries.C a₃ * W ^ 3 * U ^ 2 +
    PowerSeries.C a₄ * W ^ 4 * U ^ 2 +
    PowerSeries.C a₆ * W ^ 6 * U ^ 3

private lemma coeff_rhsOp_zero (a₁ a₂ a₃ a₄ a₆ : ℤ) (Z U : PowerSeries ℤ) :
    PowerSeries.coeff 0 (rhsOp a₁ a₂ a₃ a₄ a₆ (PowerSeries.X * Z) U) = 1 := by
  simp [rhsOp]

private lemma coeff_rhsOp_congr (a₁ a₂ a₃ a₄ a₆ : ℤ) (Z U₁ U₂ : PowerSeries ℤ) (n : ℕ)
    (hU : ∀ k ≤ n, PowerSeries.coeff k U₁ = PowerSeries.coeff k U₂) :
    PowerSeries.coeff (n + 1) (rhsOp a₁ a₂ a₃ a₄ a₆ (PowerSeries.X * Z) U₁) =
    PowerSeries.coeff (n + 1) (rhsOp a₁ a₂ a₃ a₄ a₆ (PowerSeries.X * Z) U₂) := by
  have hWmul : ∀ (A B₁ B₂ : PowerSeries ℤ),
      (∀ k ≤ n, PowerSeries.coeff k B₁ = PowerSeries.coeff k B₂) →
      PowerSeries.coeff (n + 1) (A * (PowerSeries.X * Z) * B₁) =
      PowerSeries.coeff (n + 1) (A * (PowerSeries.X * Z) * B₂) := by
    intro A B₁ B₂ hB
    have hrew : ∀ B, A * (PowerSeries.X * Z) * B = PowerSeries.X * (A * Z * B) := fun B => by ring
    rw [hrew, hrew, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    exact coeff_mul_congr (fun _ _ => rfl) hB
  have hU2 : ∀ k ≤ n, PowerSeries.coeff k (U₁ ^ 2) = PowerSeries.coeff k (U₂ ^ 2) :=
    fun k hk => coeff_pow_congr 2 (fun j hj => hU j (le_trans hj hk))
  have hU3 : ∀ k ≤ n, PowerSeries.coeff k (U₁ ^ 3) = PowerSeries.coeff k (U₂ ^ 3) :=
    fun k hk => coeff_pow_congr 3 (fun j hj => hU j (le_trans hj hk))
  have h1 : PowerSeries.coeff (n + 1) (PowerSeries.C a₁ * (PowerSeries.X * Z) * U₁) =
      PowerSeries.coeff (n + 1) (PowerSeries.C a₁ * (PowerSeries.X * Z) * U₂) :=
    hWmul _ _ _ hU
  have h2 : PowerSeries.coeff (n + 1) (PowerSeries.C a₂ * (PowerSeries.X * Z) ^ 2 * U₁) =
      PowerSeries.coeff (n + 1) (PowerSeries.C a₂ * (PowerSeries.X * Z) ^ 2 * U₂) := by
    have hr : ∀ U, PowerSeries.C a₂ * (PowerSeries.X * Z) ^ 2 * U =
        (PowerSeries.C a₂ * (PowerSeries.X * Z)) * (PowerSeries.X * Z) * U := fun U => by ring
    rw [hr, hr]; exact hWmul _ _ _ hU
  have h3 : PowerSeries.coeff (n + 1) (PowerSeries.C a₃ * (PowerSeries.X * Z) ^ 3 * U₁ ^ 2) =
      PowerSeries.coeff (n + 1) (PowerSeries.C a₃ * (PowerSeries.X * Z) ^ 3 * U₂ ^ 2) := by
    have hr : ∀ U, PowerSeries.C a₃ * (PowerSeries.X * Z) ^ 3 * U =
        (PowerSeries.C a₃ * (PowerSeries.X * Z) ^ 2) * (PowerSeries.X * Z) * U := fun U => by ring
    rw [hr, hr]; exact hWmul _ _ _ hU2
  have h4 : PowerSeries.coeff (n + 1) (PowerSeries.C a₄ * (PowerSeries.X * Z) ^ 4 * U₁ ^ 2) =
      PowerSeries.coeff (n + 1) (PowerSeries.C a₄ * (PowerSeries.X * Z) ^ 4 * U₂ ^ 2) := by
    have hr : ∀ U, PowerSeries.C a₄ * (PowerSeries.X * Z) ^ 4 * U =
        (PowerSeries.C a₄ * (PowerSeries.X * Z) ^ 3) * (PowerSeries.X * Z) * U := fun U => by ring
    rw [hr, hr]; exact hWmul _ _ _ hU2
  have h6 : PowerSeries.coeff (n + 1) (PowerSeries.C a₆ * (PowerSeries.X * Z) ^ 6 * U₁ ^ 3) =
      PowerSeries.coeff (n + 1) (PowerSeries.C a₆ * (PowerSeries.X * Z) ^ 6 * U₂ ^ 3) := by
    have hr : ∀ U, PowerSeries.C a₆ * (PowerSeries.X * Z) ^ 6 * U =
        (PowerSeries.C a₆ * (PowerSeries.X * Z) ^ 5) * (PowerSeries.X * Z) * U := fun U => by ring
    rw [hr, hr]; exact hWmul _ _ _ hU3
  simp only [rhsOp, map_add]
  rw [h1, h2, h3, h4, h6]

-- Build U by strong recursion on the coefficient index using rhsOp
private noncomputable def uSeq (a₁ a₂ a₃ a₄ a₆ : ℤ) (Z : PowerSeries ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    PowerSeries.coeff (n + 1)
      (rhsOp a₁ a₂ a₃ a₄ a₆ (PowerSeries.X * Z)
        (PowerSeries.mk fun k => if k ≤ n then uSeq a₁ a₂ a₃ a₄ a₆ Z k else 0))

private lemma exists_unique_U (a₁ a₂ a₃ a₄ a₆ : ℤ) (Z : PowerSeries ℤ) :
    ∃ U : PowerSeries ℤ,
      PowerSeries.constantCoeff U = 1 ∧
      U = rhsOp a₁ a₂ a₃ a₄ a₆ (PowerSeries.X * Z) U ∧
      ∀ U' : PowerSeries ℤ,
        PowerSeries.constantCoeff U' = 1 →
        U' = rhsOp a₁ a₂ a₃ a₄ a₆ (PowerSeries.X * Z) U' →
        U' = U := by
  let U : PowerSeries ℤ := PowerSeries.mk (uSeq a₁ a₂ a₃ a₄ a₆ Z)
  have hU0 : PowerSeries.constantCoeff U = 1 := by
    simp [U, uSeq]
  have hUeq : U = rhsOp a₁ a₂ a₃ a₄ a₆ (PowerSeries.X * Z) U := by
    ext n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hU0,
        ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_rhsOp_zero]
    | succ n =>
      rw [show PowerSeries.coeff (n + 1) U = uSeq a₁ a₂ a₃ a₄ a₆ Z (n + 1) by simp [U]]
      rw [uSeq]
      refine coeff_rhsOp_congr a₁ a₂ a₃ a₄ a₆ Z _ U n ?_
      intro k hk
      simp [U, hk]
  refine ⟨U, hU0, hUeq, ?_⟩
  intro U' hU'0 hU'eq
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hU'0, hU0]
    | succ n =>
      rw [hU'eq, hUeq]
      exact coeff_rhsOp_congr a₁ a₂ a₃ a₄ a₆ Z U' U n (fun k hk => ih k (Nat.lt_succ_of_le hk))

-- Key derivative identity: from U = rhsOp (X * Z) U, we get the invariant differential identity!
private lemma pullback_from_U (a₁ a₂ a₃ a₄ a₆ : ℤ) (Z U X Y : PowerSeries ℤ)
    (hU : U = rhsOp a₁ a₂ a₃ a₄ a₆ (PowerSeries.X * Z) U)
    (hXZ : Z ^ 2 * U * X = 1) (hZY : Z * Y = -X) :
    ∃ Ω : PowerSeries ℤ,
      PowerSeries.constantCoeff Ω = 1 ∧
      PullbackDiffRel a₁ a₃ X Y (Ω * (Z + PowerSeries.X * PowerSeries.derivative ℤ Z)) := by
  let W : PowerSeries ℤ := PowerSeries.X * Z
  let P : PowerSeries ℤ :=
    1 - PowerSeries.C a₁ * W - PowerSeries.C a₂ * W ^ 2 -
      2 * PowerSeries.C a₃ * W ^ 3 * U -
      2 * PowerSeries.C a₄ * W ^ 4 * U -
      3 * PowerSeries.C a₆ * W ^ 6 * U ^ 2
  have hP0 : PowerSeries.constantCoeff P = 1 := by
    simp [P, W]
  have hPunit : IsUnit P := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hP0]; exact isUnit_one)
  let Ω : PowerSeries ℤ := ↑(hPunit.unit⁻¹)
  have hΩP : Ω * P = 1 := by
    change ((hPunit.unit⁻¹ * hPunit.unit : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1
    simp
  have hΩ0 : PowerSeries.constantCoeff Ω = 1 := by
    have h := congrArg (PowerSeries.constantCoeff (R := ℤ)) hΩP
    rw [map_mul, hP0, mul_one, map_one] at h
    exact h
  refine ⟨Ω, hΩ0, ?_⟩
  -- Differentiate U = rhsOp W U
  let dW : PowerSeries ℤ := Z + PowerSeries.X * PowerSeries.derivative ℤ Z
  have hdW : PowerSeries.derivative ℤ W = dW := by
    simp [W, dW, Derivation.leibniz, PowerSeries.derivative_X, add_comm]
  have hdU : PowerSeries.derivative ℤ U =
      (PowerSeries.C a₁ * U + 2 * PowerSeries.C a₂ * W * U +
        3 * PowerSeries.C a₃ * W ^ 2 * U ^ 2 +
        4 * PowerSeries.C a₄ * W ^ 3 * U ^ 2 +
        6 * PowerSeries.C a₆ * W ^ 5 * U ^ 3) * dW +
      (PowerSeries.C a₁ * W + PowerSeries.C a₂ * W ^ 2 +
        2 * PowerSeries.C a₃ * W ^ 3 * U +
        2 * PowerSeries.C a₄ * W ^ 4 * U +
        3 * PowerSeries.C a₆ * W ^ 6 * U ^ 2) * PowerSeries.derivative ℤ U := by
    have h := congrArg (PowerSeries.derivative ℤ) hU
    change PowerSeries.derivative ℤ U =
      PowerSeries.derivative ℤ (1 + PowerSeries.C a₁ * W * U +
        PowerSeries.C a₂ * W ^ 2 * U +
        PowerSeries.C a₃ * W ^ 3 * U ^ 2 +
        PowerSeries.C a₄ * W ^ 4 * U ^ 2 +
        PowerSeries.C a₆ * W ^ 6 * U ^ 3) at h
    simp only [map_add, PowerSeries.derivative_one, Derivation.leibniz, Derivation.leibniz_pow,
      PowerSeries.derivative_C, hdW] at h
    linear_combination h
  have hP_WdU : P * (W * PowerSeries.derivative ℤ U) =
      (PowerSeries.C a₁ * W * U + 2 * PowerSeries.C a₂ * W ^ 2 * U +
        3 * PowerSeries.C a₃ * W ^ 3 * U ^ 2 +
        4 * PowerSeries.C a₄ * W ^ 4 * U ^ 2 +
        6 * PowerSeries.C a₆ * W ^ 6 * U ^ 3) * dW := by
    dsimp only [P]
    linear_combination W * hdU
  have hkey : P * (2 * U * dW + W * PowerSeries.derivative ℤ U) =
      (2 * U - PowerSeries.C a₁ * W * U - PowerSeries.C a₃ * W ^ 3 * U ^ 2) * dW := by
    dsimp only [P] at hP_WdU ⊢
    linear_combination hP_WdU
  have hdXZ : PowerSeries.derivative ℤ (Z ^ 2 * U * X) = 0 := by
    rw [hXZ, PowerSeries.derivative_one]
  have hdX_rel : Z ^ 2 * U * PowerSeries.derivative ℤ X +
      Z ^ 2 * PowerSeries.derivative ℤ U * X +
      2 * Z * PowerSeries.derivative ℤ Z * U * X = 0 := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow] at hdXZ
    linear_combination hdXZ
  -- Multiply by X_var:
  -- Z² U (X_var dX - 2 X) = - X (2 Z U dW + Z W dU) = - Z X (2 U dW + W dU)!
  have hLHS : Z ^ 2 * U * (PowerSeries.X * PowerSeries.derivative ℤ X - 2 * X) =
      - (Z * X) * (2 * U * dW + W * PowerSeries.derivative ℤ U) := by
    dsimp only [W, dW]
    linear_combination PowerSeries.X * hdX_rel
  -- Meanwhile, multiply (2 Y + a₁ X_var X + a₃ X_var³) by Z³ U:
  -- Z³ U (2 Y + a₁ X_var X + a₃ X_var³) = Z² U (-2 X) + a₁ Z² W U X + a₃ W³ U
  --   = - (2 - a₁ W - a₃ W³ U)  [using Z² U X = 1]!
  -- Multiply by Z * X:
  -- Z² U * (2 Y + a₁ X_var X + a₃ X_var³) = - (Z * X) * (2 U - a₁ W U - a₃ W³ U²)?
  -- Wait: let's check!
  -- Z² U * (2 Y) = Z U * (2 Z Y) = Z U * (-2 X) = - (Z X) * (2 U)
  -- Z² U * (a₁ X_var X) = a₁ (Z X) * (X_var Z U) = (Z X) * (a₁ W U)
  -- Z² U * (a₃ X_var³) = a₃ (X_var³ Z³ U) * (Z⁻¹)? Better: multiply by Z³ U * X!
  -- Since Z² U X = 1, Z² U is a unit!
  -- Check: Z³ U * (2 Y + a₁ X_var X + a₃ X_var³)
  --   = 2 Z² U (Z Y) + a₁ X_var Z (Z² U X) + a₃ X_var³ Z³ U
  --   = -2 Z² U X + a₁ W (Z² U X) + a₃ W³ U
  --   = -2 + a₁ W + a₃ W³ U!
  -- Multiply by U:
  -- Z³ U² * (2 Y + a₁ X_var X + a₃ X_var³) = - (2 U - a₁ W U - a₃ W³ U²)!
  have hRHS : Z ^ 3 * U ^ 2 *
      (2 * Y + PowerSeries.C a₁ * PowerSeries.X * X + PowerSeries.C a₃ * PowerSeries.X ^ 3) =
      - (2 * U - PowerSeries.C a₁ * W * U - PowerSeries.C a₃ * W ^ 3 * U ^ 2) := by
    dsimp only [W]
    linear_combination 2 * Z ^ 2 * U ^ 2 * hZY +
      (-2 * U + PowerSeries.C a₁ * PowerSeries.X * Z * U) * hXZ
  -- Now multiply hLHS by Z * U * P and use hkey and hRHS and hXZ!
  -- Wait: Z * X * (Z² * U) = Z³ U X = Z * (Z² U X) = Z!
  -- Actually: (Z³ U²) * P * (X_var dX - 2 X)
  --   = Z * U * P * (Z² U * (X_var dX - 2 X))
  --   = - Z * U * (Z * X) * P * (2 U dW + W dU)
  --   = - (Z² U X) * (2 U - a₁ W U - a₃ W³ U²) * dW
  --   = - (2 U - a₁ W U - a₃ W³ U²) * dW
  --   = Z³ U² * (2 Y + a₁ X_var X + a₃ X_var³) * dW!
  have hP_eq : Z ^ 3 * U ^ 2 * P * (PowerSeries.X * PowerSeries.derivative ℤ X - 2 * X) =
      Z ^ 3 * U ^ 2 *
        ((2 * Y + PowerSeries.C a₁ * PowerSeries.X * X + PowerSeries.C a₃ * PowerSeries.X ^ 3) *
          dW) := by
    linear_combination Z * U * P * hLHS - Z ^ 2 * U * X * hkey -
      (2 * U - PowerSeries.C a₁ * W * U - PowerSeries.C a₃ * W ^ 3 * U ^ 2) * dW * hXZ -
      dW * hRHS
  -- Cancel Z³ U² (since Z² U X = 1 ⇒ Z * U is a unit? Wait: we only need Z² U * X = 1,
  -- so multiply by X * (-Y) = Z * X²? No! Z³ U² * (-Y * X) = Z² U * (Z U X) * (-Y) = ...
  -- Wait: Z * (-Y) = X, and Z² U X = 1 ⇒ Z * (Z U X) = 1, so Z is a unit AND U is a unit!
  -- Specifically: (Z * U * X) * Z = 1 and (Z² * X) * U = 1, so (Z * U * X)³ * (Z² * X)² * (Z³ U²) = ...
  -- Even simpler: (Z² U) * X = 1, so (Z² U)² * X² = 1, and Z * (Z U X) = 1!
  -- Hence (Z³ U²) * (Z * U * X * X * X)? No: (Z³ U²) * (X² * Z * U * X)?
  -- Check: (Z³ U²) * (Z * X²) = (Z² U X)² = 1!!
  have hinv : (Z ^ 3 * U ^ 2) * (Z * X ^ 2) = 1 := by
    linear_combination (Z ^ 2 * U * X + 1) * hXZ
  -- Multiply hP_eq by Ω * (Z * X²) and use hΩP and hinv!
  unfold PullbackDiffRel
  have hstep := congrArg (fun t => Ω * (Z * X ^ 2) * t) hP_eq
  have hL : Ω * (Z * X ^ 2) *
      (Z ^ 3 * U ^ 2 * P * (PowerSeries.X * PowerSeries.derivative ℤ X - 2 * X)) =
      PowerSeries.X * PowerSeries.derivative ℤ X - 2 * X := by
    calc
      _ = (Ω * P) * ((Z ^ 3 * U ^ 2) * (Z * X ^ 2)) *
            (PowerSeries.X * PowerSeries.derivative ℤ X - 2 * X) := by ring
      _ = PowerSeries.X * PowerSeries.derivative ℤ X - 2 * X := by
            rw [hΩP, hinv, one_mul, one_mul]
  have hR : Ω * (Z * X ^ 2) *
      (Z ^ 3 * U ^ 2 *
        ((2 * Y + PowerSeries.C a₁ * PowerSeries.X * X + PowerSeries.C a₃ * PowerSeries.X ^ 3) *
          dW)) =
      Ω * dW *
        (2 * Y + PowerSeries.C a₁ * PowerSeries.X * X + PowerSeries.C a₃ * PowerSeries.X ^ 3) := by
    calc
      _ = ((Z ^ 3 * U ^ 2) * (Z * X ^ 2)) *
            (Ω * dW *
              (2 * Y + PowerSeries.C a₁ * PowerSeries.X * X + PowerSeries.C a₃ * PowerSeries.X ^ 3)) := by
            ring
      _ = Ω * dW *
            (2 * Y + PowerSeries.C a₁ * PowerSeries.X * X + PowerSeries.C a₃ * PowerSeries.X ^ 3) := by
            rw [hinv, one_mul]
  rw [hL, hR] at hstep
  exact hstep

-- From U = rhsOp (X * Z) U and Z² U X = 1 and Z Y = -X, WeierstrassRel holds!
private lemma weierstrass_from_U (a₁ a₂ a₃ a₄ a₆ : ℤ) (Z U X Y : PowerSeries ℤ)
    (hU : U = rhsOp a₁ a₂ a₃ a₄ a₆ (PowerSeries.X * Z) U)
    (hXZ : Z ^ 2 * U * X = 1) (hZY : Z * Y = -X) :
    WeierstrassRel a₁ a₂ a₃ a₄ a₆ X Y := by
  -- Multiply by Z⁶ U³? Even better: Z⁶ U³ * (LHS - RHS) = 0, and (Z² U X)³ = 1!
  -- Wait: Z² Y² = X², Z³ Y = -Z² X, etc.
  -- Check: Z⁶ * (Y² + a₁ q X Y + a₃ q³ Y - X³ - a₂ q² X² - a₄ q⁴ X - a₆ q⁶)
  --   = Z⁴ (Z Y)² + a₁ q Z⁵ X (Z Y) + a₃ q³ Z⁵ (Z Y) - Z⁶ X³ - a₂ q² Z⁶ X² - a₄ q⁴ Z⁶ X - a₆ q⁶ Z⁶
  --   = Z⁴ X² - a₁ q Z⁵ X² - a₃ q³ Z⁵ X - Z⁶ X³ - a₂ q² Z⁶ X² - a₄ q⁴ Z⁶ X - a₆ q⁶ Z⁶
  -- Multiply by U³ and use Z² U X = 1!
  --   Z⁴ U³ X² = U * (Z² U X)² = U
  --   - a₁ q Z⁵ U³ X² = - a₁ (q Z) U * (Z² U X)² = - a₁ W U
  --   - a₃ q³ Z⁵ U³ X = - a₃ (q Z)³ U² * (Z² U X) = - a₃ W³ U²
  --   - Z⁶ U³ X³ = - (Z² U X)³ = -1
  --   - a₂ q² Z⁶ U³ X² = - a₂ (q Z)² U * (Z² U X)² = - a₂ W² U
  --   - a₄ q⁴ Z⁶ U³ X = - a₄ (q Z)⁴ U² * (Z² U X) = - a₄ W⁴ U²
  --   - a₆ q⁶ Z⁶ U³ = - a₆ (q Z)⁶ U³
  -- Total = U - rhsOp (q Z) U = 0!!
  -- And since Z² U X = 1, Z is a unit (inverse Z U X) and U is a unit (inverse Z² X),
  -- so (Z⁶ U³) * (X³) = (Z² U X)³ = 1!
  have hU' : U = 1 + PowerSeries.C a₁ * (PowerSeries.X * Z) * U +
      PowerSeries.C a₂ * (PowerSeries.X * Z) ^ 2 * U +
      PowerSeries.C a₃ * (PowerSeries.X * Z) ^ 3 * U ^ 2 +
      PowerSeries.C a₄ * (PowerSeries.X * Z) ^ 4 * U ^ 2 +
      PowerSeries.C a₆ * (PowerSeries.X * Z) ^ 6 * U ^ 3 := hU
  have hZ6 : Z ^ 6 * U ^ 3 *
      (Y ^ 2 + PowerSeries.C a₁ * PowerSeries.X * X * Y +
        PowerSeries.C a₃ * PowerSeries.X ^ 3 * Y -
        (X ^ 3 + PowerSeries.C a₂ * PowerSeries.X ^ 2 * X ^ 2 +
          PowerSeries.C a₄ * PowerSeries.X ^ 4 * X +
          PowerSeries.C a₆ * PowerSeries.X ^ 6)) = 0 := by
    linear_combination
      Z ^ 4 * U ^ 3 * (Z * Y - X) * hZY +
      PowerSeries.C a₁ * PowerSeries.X * Z ^ 5 * U ^ 3 * X * hZY +
      PowerSeries.C a₃ * PowerSeries.X ^ 3 * Z ^ 5 * U ^ 3 * hZY +
      hU' +
      (U * (Z ^ 2 * U * X + 1) -
        PowerSeries.C a₁ * PowerSeries.X * Z * U * (Z ^ 2 * U * X + 1) -
        PowerSeries.C a₃ * PowerSeries.X ^ 3 * Z ^ 3 * U ^ 2 -
        (Z ^ 4 * U ^ 2 * X ^ 2 + Z ^ 2 * U * X + 1) -
        PowerSeries.C a₂ * PowerSeries.X ^ 2 * Z ^ 2 * U * (Z ^ 2 * U * X + 1) -
        PowerSeries.C a₄ * PowerSeries.X ^ 4 * Z ^ 4 * U ^ 2) * hXZ
  have hinv : (Z ^ 6 * U ^ 3) * X ^ 3 = 1 := by
    linear_combination (Z ^ 4 * U ^ 2 * X ^ 2 + Z ^ 2 * U * X + 1) * hXZ
  unfold WeierstrassRel
  linear_combination X ^ 3 * hZ6 -
    (Y ^ 2 + PowerSeries.C a₁ * PowerSeries.X * X * Y +
      PowerSeries.C a₃ * PowerSeries.X ^ 3 * Y -
      (X ^ 3 + PowerSeries.C a₂ * PowerSeries.X ^ 2 * X ^ 2 +
        PowerSeries.C a₄ * PowerSeries.X ^ 4 * X +
        PowerSeries.C a₆ * PowerSeries.X ^ 6)) * hinv

-- =========================================================================
-- Part 3 & Part 4 helpers
-- =========================================================================

private lemma part3a (a₁ a₂ a₃ a₄ a₆ : ℤ) (X Y F : PowerSeries ℚ)
    (hW : WeierstrassRel (a₁ : ℚ) (a₂ : ℚ) (a₃ : ℚ) (a₄ : ℚ) (a₆ : ℚ) X Y)
    (hD : PullbackDiffRel (a₁ : ℚ) (a₃ : ℚ) X Y F)
    (hX0 : PowerSeries.constantCoeff X ≠ 0)
    (hY0 : PowerSeries.constantCoeff Y ≠ 0) :
    let c : ℚ := PowerSeries.constantCoeff F
    c ≠ 0 ∧ c ^ 2 * PowerSeries.constantCoeff X = 1 ∧
    c ^ 3 * PowerSeries.constantCoeff Y = -1 ∧
    ((∃ Xz : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) Xz = X) →
     (∃ m : ℤ, (m : ℚ) = c) → c = 1 ∨ c = -1) := by
  have hW0 : (PowerSeries.constantCoeff Y) ^ 2 = (PowerSeries.constantCoeff X) ^ 3 := by
    have h := congrArg (PowerSeries.constantCoeff (R := ℚ)) hW
    simpa [WeierstrassRel] using h
  have hD0 : -2 * PowerSeries.constantCoeff X =
      PowerSeries.constantCoeff F * (2 * PowerSeries.constantCoeff Y) := by
    have h := congrArg (PowerSeries.constantCoeff (R := ℚ)) hD
    simp only [PullbackDiffRel, map_sub, map_mul, map_add, map_ofNat,
      PowerSeries.constantCoeff_X, zero_mul, zero_sub, PowerSeries.constantCoeff_C,
      map_pow, zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero] at h
    linear_combination h
  have hXY : PowerSeries.constantCoeff X =
      -PowerSeries.constantCoeff F * PowerSeries.constantCoeff Y := by
    linarith
  have hc0 : PowerSeries.constantCoeff F ≠ 0 := by
    intro hc
    rw [hc, neg_zero, zero_mul] at hXY
    exact hX0 hXY
  have hc3Y : (PowerSeries.constantCoeff F) ^ 3 * PowerSeries.constantCoeff Y = -1 := by
    have h1 : (PowerSeries.constantCoeff Y) ^ 2 *
        ((PowerSeries.constantCoeff F) ^ 3 * PowerSeries.constantCoeff Y + 1) = 0 := by
      linear_combination hW0 +
        ((PowerSeries.constantCoeff X) ^ 2 +
          PowerSeries.constantCoeff X * (-PowerSeries.constantCoeff F * PowerSeries.constantCoeff Y) +
          (-PowerSeries.constantCoeff F * PowerSeries.constantCoeff Y) ^ 2) * hXY
    have hY2 : (PowerSeries.constantCoeff Y) ^ 2 ≠ 0 := pow_ne_zero 2 hY0
    have h2 : (PowerSeries.constantCoeff F) ^ 3 * PowerSeries.constantCoeff Y + 1 = 0 :=
      (mul_eq_zero.mp h1).resolve_left hY2
    linarith
  have hc2X : (PowerSeries.constantCoeff F) ^ 2 * PowerSeries.constantCoeff X = 1 := by
    linear_combination (PowerSeries.constantCoeff F) ^ 2 * hXY - hc3Y
  refine ⟨hc0, hc2X, hc3Y, ?_⟩
  rintro ⟨Xz, hXz⟩ ⟨m, hm⟩
  have hXz0 : ((PowerSeries.constantCoeff Xz : ℤ) : ℚ) = PowerSeries.constantCoeff X := by
    rw [← hXz, ← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_map]
    rfl
  have hm2 : ((m ^ 2 * PowerSeries.constantCoeff Xz : ℤ) : ℚ) = 1 := by
    push_cast
    rw [hm, hXz0]
    exact hc2X
  have hm2z : m ^ 2 * PowerSeries.constantCoeff Xz = 1 := by
    exact_mod_cast hm2
  have hm_dvd : m ∣ 1 := ⟨m * PowerSeries.constantCoeff Xz, by linear_combination -hm2z⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hm_dvd) with rfl | rfl
  · left; rw [← hm]; norm_num
  · right; rw [← hm]; norm_num

private lemma part3b (a₁ a₂ a₃ a₄ a₆ : ℤ) (X Y : PowerSeries ℤ)
    (hW : WeierstrassRel a₁ a₂ a₃ a₄ a₆ X Y)
    (hX0 : PowerSeries.constantCoeff X = 1)
    (hY0 : PowerSeries.constantCoeff Y = -1) :
    ∃ Z F : PowerSeries ℤ,
      PowerSeries.constantCoeff Z = 1 ∧
      PowerSeries.constantCoeff F = 1 ∧
      Z * Y = -X ∧
      PullbackDiffRel a₁ a₃ X Y F := by
  have hYunit : IsUnit Y :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hY0]; exact isUnit_one.neg)
  have hXunit : IsUnit X :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hX0]; exact isUnit_one)
  let Z : PowerSeries ℤ := -X * ↑(hYunit.unit⁻¹)
  have hZY : Z * Y = -X := by
    dsimp only [Z]
    rw [mul_assoc]
    have h : (↑(hYunit.unit⁻¹) : PowerSeries ℤ) * Y = 1 := by
      change ((hYunit.unit⁻¹ * hYunit.unit : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1
      simp
    rw [h, mul_one]
  have hZ0 : PowerSeries.constantCoeff Z = 1 := by
    have h := congrArg (PowerSeries.constantCoeff (R := ℤ)) hZY
    rw [map_mul, map_neg, hY0, hX0] at h
    omega
  have hZunit : IsUnit Z :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hZ0]; exact isUnit_one)
  let U : PowerSeries ℤ :=
    (↑(hZunit.unit⁻¹) : PowerSeries ℤ) ^ 2 * (↑(hXunit.unit⁻¹) : PowerSeries ℤ)
  have hXZ : Z ^ 2 * U * X = 1 := by
    have hZinv : Z * (↑(hZunit.unit⁻¹) : PowerSeries ℤ) = 1 := by
      change ((hZunit.unit * hZunit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1
      simp
    have hXinv : (↑(hXunit.unit⁻¹) : PowerSeries ℤ) * X = 1 := by
      change ((hXunit.unit⁻¹ * hXunit.unit : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1
      simp
    dsimp only [U]
    calc
      Z ^ 2 * ((↑(hZunit.unit⁻¹) : PowerSeries ℤ) ^ 2 * (↑(hXunit.unit⁻¹) : PowerSeries ℤ)) * X
          = (Z * (↑(hZunit.unit⁻¹) : PowerSeries ℤ)) ^ 2 * ((↑(hXunit.unit⁻¹) : PowerSeries ℤ) * X) := by
              ring
      _ = 1 := by rw [hZinv, hXinv]; ring
  -- Show U = rhsOp (X_var * Z) U from hW, hXZ, hZY!
  have hUeq : U = rhsOp a₁ a₂ a₃ a₄ a₆ (PowerSeries.X * Z) U := by
    unfold rhsOp
    have hW' : Y ^ 2 + PowerSeries.C a₁ * PowerSeries.X * X * Y +
        PowerSeries.C a₃ * PowerSeries.X ^ 3 * Y =
        X ^ 3 + PowerSeries.C a₂ * PowerSeries.X ^ 2 * X ^ 2 +
        PowerSeries.C a₄ * PowerSeries.X ^ 4 * X +
        PowerSeries.C a₆ * PowerSeries.X ^ 6 := hW
    linear_combination
      Z ^ 6 * U ^ 3 * hW' -
      Z ^ 4 * U ^ 3 * (Z * Y - X) * hZY -
      PowerSeries.C a₁ * PowerSeries.X * Z ^ 5 * U ^ 3 * X * hZY -
      PowerSeries.C a₃ * PowerSeries.X ^ 3 * Z ^ 5 * U ^ 3 * hZY -
      (U * (Z ^ 2 * U * X + 1) -
        PowerSeries.C a₁ * PowerSeries.X * Z * U * (Z ^ 2 * U * X + 1) -
        PowerSeries.C a₃ * PowerSeries.X ^ 3 * Z ^ 3 * U ^ 2 -
        (Z ^ 4 * U ^ 2 * X ^ 2 + Z ^ 2 * U * X + 1) -
        PowerSeries.C a₂ * PowerSeries.X ^ 2 * Z ^ 2 * U * (Z ^ 2 * U * X + 1) -
        PowerSeries.C a₄ * PowerSeries.X ^ 4 * Z ^ 4 * U ^ 2) * hXZ
  obtain ⟨Ω, hΩ0, hDiff⟩ := pullback_from_U a₁ a₂ a₃ a₄ a₆ Z U X Y hUeq hXZ hZY
  refine ⟨Z, Ω * (Z + PowerSeries.X * PowerSeries.derivative ℤ Z), hZ0, ?_, hZY, hDiff⟩
  simp [hΩ0, hZ0]

private lemma part4 (X Y : PowerSeries ℚ)
    (hW : WeierstrassRel (0 : ℚ) 0 0 (-1) 0 X Y)
    (hD : PullbackDiffRel (0 : ℚ) 0 X Y (1 + PowerSeries.X))
    (hX0 : PowerSeries.constantCoeff X = 1)
    (hY0 : PowerSeries.constantCoeff Y = -1) :
    PowerSeries.coeff 1 X = -1 ∧
    PowerSeries.coeff 1 Y = 3 / 2 ∧
    ¬ ∃ Yz : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) Yz = Y := by
  have hW1 : PowerSeries.coeff 1 (Y ^ 2) = PowerSeries.coeff 1 (X ^ 3) := by
    have h := congrArg (PowerSeries.coeff 1) hW
    have h4 : PowerSeries.coeff 1 (PowerSeries.X ^ 4 * X) = 0 :=
      coeff_X_pow_mul_of_lt _ (by omega)
    simpa [WeierstrassRel, h4] using h
  have hmul1 : ∀ f g : PowerSeries ℚ,
      PowerSeries.coeff 1 (f * g) =
        PowerSeries.constantCoeff f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 1 f * PowerSeries.constantCoeff g := by
    intro f g
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [Finset.Nat.antidiagonal_zero, PowerSeries.coeff_zero_eq_constantCoeff]
  have hYsq : PowerSeries.coeff 1 (Y ^ 2) = 2 * PowerSeries.constantCoeff Y * PowerSeries.coeff 1 Y := by
    rw [sq, hmul1]
    ring
  have hXcube : PowerSeries.coeff 1 (X ^ 3) =
      3 * (PowerSeries.constantCoeff X) ^ 2 * PowerSeries.coeff 1 X := by
    rw [show X ^ 3 = X * (X * X) by ring, hmul1, hmul1, map_mul]
    ring
  rw [hYsq, hXcube, hX0, hY0] at hW1
  have hD1 : PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.derivative ℚ X - 2 * X) =
      PowerSeries.coeff 1 ((1 + PowerSeries.X) * (2 * Y)) := by
    have h := congrArg (PowerSeries.coeff 1) hD
    simpa [PullbackDiffRel] using h
  have hLHS1 : PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.derivative ℚ X - 2 * X) =
      -PowerSeries.coeff 1 X := by
    rw [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      show PowerSeries.coeff 1 (2 * X) = 2 * PowerSeries.coeff 1 X by
        rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]]
    ring
  have hRHS1 : PowerSeries.coeff 1 ((1 + PowerSeries.X) * (2 * Y)) =
      2 * PowerSeries.coeff 1 Y + 2 * PowerSeries.constantCoeff Y := by
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff,
      show PowerSeries.coeff 1 (2 * Y) = 2 * PowerSeries.coeff 1 Y by
        rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul],
      map_mul, map_ofNat]
  rw [hLHS1, hRHS1, hY0] at hD1
  have hX1 : PowerSeries.coeff 1 X = -1 := by linarith
  have hY1 : PowerSeries.coeff 1 Y = 3 / 2 := by linarith
  refine ⟨hX1, hY1, ?_⟩
  rintro ⟨Yz, hYz⟩
  have h1 : ((PowerSeries.coeff 1 Yz : ℤ) : ℚ) = 3 / 2 := by
    rw [← hY1, ← hYz, PowerSeries.coeff_map]
    rfl
  have h2 : ((2 * PowerSeries.coeff 1 Yz : ℤ) : ℚ) = 3 := by
    push_cast
    linarith
  have h3 : 2 * PowerSeries.coeff 1 Yz = 3 := by
    exact_mod_cast h2
  omega

end OMA.S_mo_507425

theorem OMA.solution : type_of% @OMA.S_mo_507425.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro a₁ a₂ a₃ a₄ a₆
    obtain ⟨U, hU0, hUeq, hUuniq⟩ := OMA.S_mo_507425.exists_unique_U a₁ a₂ a₃ a₄ a₆ 1
    have hUeq' : U = 1 + PowerSeries.C a₁ * PowerSeries.X * U +
        PowerSeries.C a₂ * PowerSeries.X ^ 2 * U +
        PowerSeries.C a₃ * PowerSeries.X ^ 3 * U ^ 2 +
        PowerSeries.C a₄ * PowerSeries.X ^ 4 * U ^ 2 +
        PowerSeries.C a₆ * PowerSeries.X ^ 6 * U ^ 3 := by
      simpa [OMA.S_mo_507425.rhsOp] using hUeq
    have hUunit : IsUnit U :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hU0]; exact isUnit_one)
    let X : PowerSeries ℤ := ↑(hUunit.unit⁻¹)
    have hXU : X * U = 1 := by
      change ((hUunit.unit⁻¹ * hUunit.unit : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1
      simp
    have hXZ : (1 : PowerSeries ℤ) ^ 2 * U * X = 1 := by
      rw [one_pow, one_mul, mul_comm, hXU]
    have hW := OMA.S_mo_507425.weierstrass_from_U a₁ a₂ a₃ a₄ a₆ 1 U X (-X) hUeq hXZ (by ring)
    obtain ⟨Ω, hΩ0, hDiff⟩ :=
      OMA.S_mo_507425.pullback_from_U a₁ a₂ a₃ a₄ a₆ 1 U X (-X) hUeq hXZ (by ring)
    have hDiff' : OMA.S_mo_507425.PullbackDiffRel a₁ a₃ X (-X) Ω := by
      simpa [PowerSeries.derivative_one] using hDiff
    refine ⟨U, hU0, hUeq', ?_, X, -X, Ω, hXU, rfl, hΩ0, hW, hDiff'⟩
    intro U' hU'0 hU'eq
    apply hUuniq U' hU'0
    simpa [OMA.S_mo_507425.rhsOp] using hU'eq
  · intro a₁ a₂ a₃ a₄ a₆ Z hZ0
    obtain ⟨U, hU0, hUeq, _⟩ := OMA.S_mo_507425.exists_unique_U a₁ a₂ a₃ a₄ a₆ Z
    have hUunit : IsUnit U :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hU0]; exact isUnit_one)
    have hZunit : IsUnit Z :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by
        rcases hZ0 with h | h <;> rw [h]
        · exact isUnit_one
        · exact isUnit_one.neg)
    let X : PowerSeries ℤ :=
      (↑(hZunit.unit⁻¹) : PowerSeries ℤ) ^ 2 * (↑(hUunit.unit⁻¹) : PowerSeries ℤ)
    let Y : PowerSeries ℤ := -(↑(hZunit.unit⁻¹) : PowerSeries ℤ) * X
    have hZinv : Z * (↑(hZunit.unit⁻¹) : PowerSeries ℤ) = 1 := by
      change ((hZunit.unit * hZunit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1
      simp
    have hUinv : U * (↑(hUunit.unit⁻¹) : PowerSeries ℤ) = 1 := by
      change ((hUunit.unit * hUunit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1
      simp
    have hXZ : Z ^ 2 * U * X = 1 := by
      dsimp only [X]
      calc
        Z ^ 2 * U * ((↑(hZunit.unit⁻¹) : PowerSeries ℤ) ^ 2 * (↑(hUunit.unit⁻¹) : PowerSeries ℤ))
            = (Z * (↑(hZunit.unit⁻¹) : PowerSeries ℤ)) ^ 2 *
                (U * (↑(hUunit.unit⁻¹) : PowerSeries ℤ)) := by ring
        _ = 1 := by rw [hZinv, hUinv]; ring
    have hZY : Z * Y = -X := by
      dsimp only [Y]
      calc
        Z * (-(↑(hZunit.unit⁻¹) : PowerSeries ℤ) * X)
            = -(Z * (↑(hZunit.unit⁻¹) : PowerSeries ℤ)) * X := by ring
        _ = -X := by rw [hZinv, neg_one_mul]
    have hX0 : PowerSeries.constantCoeff X = 1 := by
      have h := congrArg (PowerSeries.constantCoeff (R := ℤ)) hXZ
      rw [map_mul, map_mul, map_pow, hU0, mul_one] at h
      rcases hZ0 with hZ1 | hZ1 <;> rw [hZ1] at h <;> simpa using h
    have hY0 : PowerSeries.constantCoeff Y = -(PowerSeries.constantCoeff Z) := by
      have h := congrArg (PowerSeries.constantCoeff (R := ℤ)) hZY
      rw [map_mul, map_neg, hX0] at h
      rcases hZ0 with hZ1 | hZ1 <;> rw [hZ1] at h ⊢ <;> omega
    have hW := OMA.S_mo_507425.weierstrass_from_U a₁ a₂ a₃ a₄ a₆ Z U X Y hUeq hXZ hZY
    obtain ⟨Ω, hΩ0, hDiff⟩ := OMA.S_mo_507425.pullback_from_U a₁ a₂ a₃ a₄ a₆ Z U X Y hUeq hXZ hZY
    refine ⟨X, Y, Ω * (Z + PowerSeries.X * PowerSeries.derivative ℤ Z), hX0, hY0, ?_, hW, hDiff, hZY⟩
    simp [hΩ0]
  · exact OMA.S_mo_507425.part3a
  · exact OMA.S_mo_507425.part3b
  · exact OMA.S_mo_507425.part4
