import OMAStatements.S_oeis_a005313_c2
import Mathlib

-- Problem A005313, completing edition
-- Part (i) reuses the proof on upstream main of the former edition, credited there to @nigelcarreiro-blip.

/-! Part (i): the denominator expands to 1 - 4x + 3x^2 + 3x^3 - 4x^4 + x^5, and `a` satisfies the
matching order 5 recursion. Part (ii): the sum of inverse squares of the singular values is the
sum of squares of the entries of the inverse; a row of the inverse of an upper triangular (0,1)
matrix has its m-th entry past the diagonal bounded by F(m) in absolute value; the matrix with ones
on the diagonal and at odd distances above it attains the bound. -/

namespace OMAA005313c2Helpers

open PowerSeries Matrix OMA.S_oeis_a005313_c2

theorem rec5 (m : ℕ) :
    a (m + 5) = 4 * a (m + 4) - 3 * a (m + 3) - 3 * a (m + 2) + 4 * a (m + 1) - a m := by
  simp only [a, Finset.sum_range_succ, Nat.fib_add_two]
  push_cast
  ring

theorem gf :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - 3 * X + X ^ 2) * (1 + X) * (1 - X) ^ 2) =
      X * (1 - X - 3 * X ^ 2 + X ^ 3) := by
  have e : ∀ (c : ℕ) [c.AtLeastTwo] k (p : PowerSeries ℚ), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext n
  rw [show ∀ g : PowerSeries ℚ, g * ((1 - 3 * X + X ^ 2) * (1 + X) * (1 - X) ^ 2 : PowerSeries ℚ) = g - 4 * (g * X) + 3 * (g * X ^ 2) + 3 * (g * X ^ 3) - 4 * (g * X ^ 4) + g * X ^ 5 by intro; ring, show (X * (1 - X - 3 * X ^ 2 + X ^ 3) : PowerSeries ℚ) = X - X ^ 2 - 3 * X ^ 3 + X ^ 4 by ring]
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, a, Finset.sum_range_succ, Nat.fib_add_two] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hq : ((a (m + 5) : ℤ) : ℚ) = ((4 * a (m + 4) - 3 * a (m + 3) - 3 * a (m + 2)
        + 4 * a (m + 1) - a m : ℤ) : ℚ) := by rw [rec5]
    push_cast at hq
    simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X]
    linarith

theorem invSqSum_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    invSqSum A = ∑ i, ∑ j, (A⁻¹ i j) ^ 2 := by
  set h := Matrix.isHermitian_conjTranspose_mul_self A
  have hs : ∀ i, singularValues A i ^ 2 = h.eigenvalues i := fun i => by
    unfold singularValues
    rw [Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A i)]
  unfold invSqSum
  simp_rw [hs]
  set U : Matrix (Fin n) (Fin n) ℝ := (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hsp := h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hsp
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUi : U⁻¹ = star U := Matrix.inv_eq_left_inv hUU
  have hUi' : (star U)⁻¹ = U := Matrix.inv_eq_left_inv hUU'
  have key : (Aᴴ * A)⁻¹ = U * diagonal (fun i => (h.eigenvalues i)⁻¹) * star U := by
    conv_lhs => rw [hsp]
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hUi, hUi', Matrix.inv_diagonal, mul_assoc]
    congr 2
    ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · have hdet : (Aᴴ * A).det ≠ 0 := by
        rw [Matrix.det_mul, Matrix.det_conjTranspose]
        simpa using hA
      have hne : ∀ k, h.eigenvalues k ≠ 0 := by
        intro k hk
        apply hdet
        rw [h.det_eq_prod_eigenvalues]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp only [RCLike.ofReal_real_eq_id, id]; exact hk)
      have hu : IsUnit h.eigenvalues := Pi.isUnit_iff.mpr fun k => (hne k).isUnit
      have e := congrFun (Ring.inverse_mul_cancel _ hu) i
      simp only [Pi.mul_apply, Pi.one_apply] at e
      exact eq_inv_of_mul_eq_one_left e
    · rfl
  have t1 : trace ((Aᴴ * A)⁻¹) = ∑ i, (h.eigenvalues i)⁻¹ := by
    rw [key, Matrix.trace_mul_comm, ← mul_assoc, hUU, one_mul, trace_diagonal]
  have t2 : trace ((Aᴴ * A)⁻¹) = ∑ i, ∑ j, (A⁻¹ i j) ^ 2 := by
    rw [Matrix.mul_inv_rev, Matrix.trace_mul_comm, ← Matrix.conjTranspose_nonsing_inv]
    simp [Matrix.trace, Matrix.mul_apply, sq]
    exact Finset.sum_comm
  rw [← t1, t2]

theorem seq_bound (L : ℕ) (x : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (hc : ∀ k m, c k m = 0 ∨ c k m = 1)
    (h0 : x 0 = 1) (hx : ∀ m, 1 ≤ m → m < L → x m = -∑ k ∈ Finset.range m, x k * c k m) :
    ∀ m, 1 ≤ m → m < L → |x m| ≤ Nat.fib m := by
  set P : ℕ → ℝ := fun m => ∑ k ∈ Finset.range m, max (x k) 0 with hP
  set N : ℕ → ℝ := fun m => ∑ k ∈ Finset.range m, max (-x k) 0 with hN
  have hb : ∀ m, 1 ≤ m → m < L → -P m ≤ x m ∧ x m ≤ N m := by
    intro m h1 h2
    rw [hx m h1 h2]
    constructor
    · rw [neg_le_neg_iff]
      apply Finset.sum_le_sum
      intro k _
      rcases hc k m with h | h <;> rw [h] <;> simp
    · rw [neg_le, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro k _
      rcases hc k m with h | h <;> rw [h]
      · simp
      · simp only [mul_one]
        exact neg_le.mpr (le_max_left _ _)
  have inv : ∀ m, 1 ≤ m → m ≤ L → P m ≤ Nat.fib m ∧ N m ≤ Nat.fib m ∧
      P m + N m ≤ Nat.fib (m + 1) := by
    intro m h1 h2
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [hP, hN, h0]
      obtain ⟨ih1, ih2, ih3⟩ := ih hm (by omega)
      obtain ⟨b1, b2⟩ := hb m hm (by omega)
      have f2 : (Nat.fib (m + 2) : ℝ) = Nat.fib m + Nat.fib (m + 1) := by
        rw [Nat.fib_add_two]; push_cast; ring
      have fm : (Nat.fib m : ℝ) ≤ Nat.fib (m + 1) := by exact_mod_cast Nat.fib_le_fib_succ
      simp only [hP, hN, Finset.sum_range_succ] at ih1 ih2 ih3 b1 b2 ⊢
      rw [f2]
      rcases le_total 0 (x m) with hx0 | hx0
      · rw [max_eq_left hx0, max_eq_right (by linarith)]
        refine ⟨by linarith, by linarith, by linarith⟩
      · rw [max_eq_right hx0, max_eq_left (by linarith)]
        refine ⟨by linarith, by linarith, by linarith⟩
  intro m h1 h2
  obtain ⟨i1, i2, _⟩ := inv m h1 h2.le
  obtain ⟨b1, b2⟩ := hb m h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem fib_sq_sum (L : ℕ) :
    ∑ m ∈ Finset.range (L + 1), (Nat.fib m : ℝ) ^ 2 = Nat.fib L * Nat.fib (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Nat.fib_add_two]
    push_cast; ring


theorem row_rec (n : ℕ) (A B : ℕ → ℕ → ℝ)
    (hAup : ∀ k j, k < n → j < n → j < k → A k j = 0)
    (hAd : ∀ j, j < n → A j j = 1)
    (hBA : ∀ i j, i < n → j < n → ∑ k ∈ Finset.range n, B i k * A k j = if i = j then 1 else 0) :
    ∀ i j, i < n → j < n →
      B i j = (if i = j then 1 else 0) - ∑ k ∈ Finset.range j, B i k * A k j := by
  intro i j hi hj
  have := hBA i j hi hj
  rw [← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ n by omega), Finset.sum_range_succ,
    Finset.sum_eq_zero (s := Finset.Ico (j + 1) n) (fun k hk => by
      rw [Finset.mem_Ico] at hk; rw [hAup k j (by omega) hj (by omega), mul_zero]),
    hAd j hj] at this
  linarith

theorem lower_zero (n : ℕ) (A B : ℕ → ℕ → ℝ)
    (hAup : ∀ k j, k < n → j < n → j < k → A k j = 0)
    (hAd : ∀ j, j < n → A j j = 1)
    (hBA : ∀ i j, i < n → j < n → ∑ k ∈ Finset.range n, B i k * A k j = if i = j then 1 else 0) :
    ∀ i j, i < n → j < i → B i j = 0 := by
  intro i j hi
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rw [row_rec n A B hAup hAd hBA i j hi (by omega), if_neg (by omega),
      Finset.sum_eq_zero (fun k hk => by
        rw [Finset.mem_range] at hk; rw [ih k hk (by omega), zero_mul])]
    simp

theorem row_shift (n : ℕ) (A B : ℕ → ℕ → ℝ)
    (hAup : ∀ k j, k < n → j < n → j < k → A k j = 0)
    (hAd : ∀ j, j < n → A j j = 1)
    (hBA : ∀ i j, i < n → j < n → ∑ k ∈ Finset.range n, B i k * A k j = if i = j then 1 else 0)
    (i : ℕ) (hi : i < n) :
    B i i = 1 ∧ ∀ m, 1 ≤ m → i + m < n →
      B i (i + m) = -∑ t ∈ Finset.range m, B i (i + t) * A (i + t) (i + m) := by
  constructor
  · have := row_rec n A B hAup hAd hBA i i hi hi
    rw [if_pos rfl, Finset.sum_eq_zero (fun k hk => by
        rw [Finset.mem_range] at hk; rw [lower_zero n A B hAup hAd hBA i k hi hk, zero_mul])] at this
    simpa using this
  · intro m hm hn
    rw [row_rec n A B hAup hAd hBA i (i + m) hi hn, if_neg (by omega), Finset.sum_range_add,
      Finset.sum_eq_zero (s := Finset.range i) (fun k hk => by
        rw [Finset.mem_range] at hk; rw [lower_zero n A B hAup hAd hBA i k hi hk, zero_mul])]
    simp

theorem upper (n : ℕ) (A B : ℕ → ℕ → ℝ)
    (hA01 : ∀ k j, k < n → j < n → A k j = 0 ∨ A k j = 1)
    (hAup : ∀ k j, k < n → j < n → j < k → A k j = 0)
    (hAd : ∀ j, j < n → A j j = 1)
    (hBA : ∀ i j, i < n → j < n → ∑ k ∈ Finset.range n, B i k * A k j = if i = j then 1 else 0) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, B i j ^ 2 ≤
      (n : ℝ) + ∑ k ∈ Finset.range n, (Nat.fib k : ℝ) * Nat.fib (k + 1) := by
  have row : ∀ i, i < n → ∑ j ∈ Finset.range n, B i j ^ 2 ≤
      1 + (Nat.fib (n - 1 - i) : ℝ) * Nat.fib (n - 1 - i + 1) := by
    intro i hi
    obtain ⟨hd, hr⟩ := row_shift n A B hAup hAd hBA i hi
    set L := n - 1 - i
    have hn : n = i + (L + 1) := by omega
    set x : ℕ → ℝ := fun m => B i (i + m)
    set c : ℕ → ℕ → ℝ := fun t m => if i + t < n ∧ i + m < n then A (i + t) (i + m) else 0
    have hc : ∀ t m, c t m = 0 ∨ c t m = 1 := by
      intro t m
      simp only [c]
      split_ifs with h
      · exact hA01 _ _ h.1 h.2
      · exact Or.inl rfl
    have hx : ∀ m, 1 ≤ m → m < L + 1 → x m = -∑ k ∈ Finset.range m, x k * c k m := by
      intro m h1 h2
      simp only [x, c]
      rw [hr m h1 (by omega)]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      rw [if_pos ⟨by omega, by omega⟩]
    have hbd := seq_bound (L + 1) x c hc (by simpa [x] using hd) hx
    rw [hn, Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range i) (fun k hk => by
        rw [Finset.mem_range] at hk; rw [lower_zero n A B hAup hAd hBA i k hi hk]; ring),
      zero_add, Finset.sum_range_succ', ← fib_sq_sum L, Finset.sum_range_succ' _ L]
    have : ∑ t ∈ Finset.range L, B i (i + (t + 1)) ^ 2 ≤
        ∑ t ∈ Finset.range L, (Nat.fib (t + 1) : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro t ht
      rw [Finset.mem_range] at ht
      have := hbd (t + 1) (by omega) (by omega)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    simp only [add_zero, Nat.fib_zero, Nat.cast_zero]
    rw [hd]
    nlinarith
  calc ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, B i j ^ 2
      ≤ ∑ i ∈ Finset.range n, (1 + (Nat.fib (n - 1 - i) : ℝ) * Nat.fib (n - 1 - i + 1)) :=
        Finset.sum_le_sum fun i hi => row i (Finset.mem_range.mp hi)
    _ = (n : ℝ) + ∑ k ∈ Finset.range n, (Nat.fib k : ℝ) * Nat.fib (k + 1) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        congr 1
        exact Finset.sum_range_reflect (fun k => (Nat.fib k : ℝ) * Nat.fib (k + 1)) n


noncomputable def bb (d : ℕ) : ℝ := if d = 0 then 1 else (-1) ^ d * Nat.fib d

noncomputable def Ssum (d : ℕ) : ℝ := ∑ t ∈ Finset.range d, if Odd (d - t) then bb t else 0

theorem S_step (d : ℕ) : Ssum (d + 2) = Ssum d + bb (d + 1) := by
  unfold Ssum
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h1 : ¬ Odd (d + 2 - d) := by rw [show d + 2 - d = 2 by omega]; decide
  have h2 : Odd (d + 2 - (d + 1)) := by rw [show d + 2 - (d + 1) = 1 by omega]; decide
  rw [if_neg h1, if_pos h2, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_range] at ht
  rw [show d + 2 - t = (d - t) + 2 by omega]
  simp [Nat.odd_add]

theorem bb_sum : ∀ d, 1 ≤ d → bb d + Ssum d = 0 := by
  intro d hd
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | h3
    · simp [bb, Ssum]
    · simp [bb, Ssum, Finset.sum_range_succ]
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
      have := ih e (by omega) (by omega)
      rw [S_step]
      have f := Nat.fib_add_two (n := e)
      simp only [bb, show e + 2 ≠ 0 by omega, show e + 1 ≠ 0 by omega, show e ≠ 0 by omega,
        if_false] at this ⊢
      rw [f]; push_cast
      linear_combination this


noncomputable def Emat (k j : ℕ) : ℝ := if k = j ∨ (k < j ∧ Odd (j - k)) then 1 else 0

noncomputable def Bmat (i j : ℕ) : ℝ := if i ≤ j then bb (j - i) else 0

theorem BmatEmat (n : ℕ) : ∀ i j, i < n → j < n →
    ∑ k ∈ Finset.range n, Bmat i k * Emat k j = if i = j then 1 else 0 := by
  intro i j hi hj
  rcases lt_or_ge j i with hji | hij
  · rw [if_neg (by omega)]
    apply Finset.sum_eq_zero
    intro k _
    unfold Bmat Emat
    split_ifs with h1 h2
    · exfalso; rcases h2 with h2 | h2 <;> omega
    all_goals simp
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    have hn : n = i + ((d + 1) + (n - i - d - 1)) := by omega
    rw [hn, Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range i) (fun k hk => by
        rw [Finset.mem_range] at hk; simp [Bmat, show ¬ i ≤ k by omega]), zero_add,
      Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range (n - i - d - 1)) (fun k hk => by
        simp only [Emat]; rw [if_neg (by omega), mul_zero]),
      add_zero, Finset.sum_range_succ]
    have e1 : Bmat i (i + d) * Emat (i + d) (i + d) = bb d := by simp [Bmat, Emat]
    have e2 : ∑ t ∈ Finset.range d, Bmat i (i + t) * Emat (i + t) (i + d) = Ssum d := by
      unfold Ssum
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      simp only [Bmat, Emat, show i ≤ i + t by omega, if_true, show i + t - i = t by omega,
        show i + d - (i + t) = d - t by omega, show ¬ (i + t = i + d) by omega, false_or,
        show i + t < i + d by omega, true_and]
      split_ifs <;> simp
    rw [e1, e2]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [bb, Ssum]
    · rw [if_neg (by omega), add_comm]
      have := bb_sum d hd
      linarith

theorem Bmat_sq (n : ℕ) : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Bmat i j ^ 2 =
      (n : ℝ) + ∑ k ∈ Finset.range n, (Nat.fib k : ℝ) * Nat.fib (k + 1) := by
  have row : ∀ i, i < n → ∑ j ∈ Finset.range n, Bmat i j ^ 2 =
      1 + (Nat.fib (n - 1 - i) : ℝ) * Nat.fib (n - 1 - i + 1) := by
    intro i hi
    set L := n - 1 - i
    have hn : n = i + (L + 1) := by omega
    rw [hn, Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range i) (fun k hk => by
        rw [Finset.mem_range] at hk; simp [Bmat, show ¬ i ≤ k by omega]),
      zero_add, Finset.sum_range_succ', ← fib_sq_sum L, Finset.sum_range_succ' _ L]
    simp only [Bmat, bb, show ∀ t, i ≤ i + t from fun t => by omega, if_true,
      show ∀ t, i + t - i = t from fun t => by omega, add_zero, Nat.add_one_ne_zero, if_false,
      mul_pow, Nat.fib_zero, Nat.cast_zero]
    simp [← pow_mul, pow_mul']
    ring
  rw [Finset.sum_congr rfl fun i hi => row i (Finset.mem_range.mp hi), Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  congr 1
  exact Finset.sum_range_reflect (fun k => (Nat.fib k : ℝ) * Nat.fib (k + 1)) n


/-- The extension of a matrix on `Fin n` to `ℕ × ℕ`, zero outside. -/
noncomputable def ext {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : ℕ) : ℝ :=
  if h : i < n ∧ j < n then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem ext_fin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ext M i j = M i j := by
  simp [ext]

theorem sumsq_ext {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, (M i j) ^ 2 = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ext M i j ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range (fun j => ext M i j ^ 2)]
  simp [ext_fin]

theorem bound_upper {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hup : ∀ i j, j < i → A i j = 0) (hdet : A.det ≠ 0) : invSqSum A ≤ (a n : ℝ) := by
  have hdiag : ∀ i, A i i = 1 := by
    have hd : A.det = ∏ i, A i i := Matrix.det_of_isUpperTriangular (fun i j h => hup i j h)
    intro i
    rcases h01 i i with h | h
    · exfalso; apply hdet; rw [hd]; exact Finset.prod_eq_zero (Finset.mem_univ i) h
    · exact h
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
  rw [invSqSum_eq A hdet, sumsq_ext]
  have hfin : ∀ i j, i < n → j < n → ∑ k ∈ Finset.range n, ext A⁻¹ i k * ext A k j =
      if i = j then 1 else 0 := by
    intro i j hi hj
    have := congrFun (congrFun hBA ⟨i, hi⟩) ⟨j, hj⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← Fin.sum_univ_eq_sum_range (fun k => ext A⁻¹ i k * ext A k j)]
    have e : ∀ k : Fin n, ext A⁻¹ i k * ext A k j = A⁻¹ ⟨i, hi⟩ k * A k ⟨j, hj⟩ := by
      intro k
      simp [ext, hi, hj]
    simp only [e, this, Fin.mk.injEq]
  have := upper n (ext A) (ext A⁻¹)
    (fun k j hk hj => by simpa [ext, hk, hj] using h01 ⟨k, hk⟩ ⟨j, hj⟩)
    (fun k j hk hj hjk => by simpa [ext, hk, hj] using hup ⟨k, hk⟩ ⟨j, hj⟩ hjk)
    (fun j hj => by simpa [ext, hj] using hdiag ⟨j, hj⟩) hfin
  simpa [a] using this

theorem bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsNonsingTriangular01 A) :
    invSqSum A ≤ (a n : ℝ) := by
  obtain ⟨h01, hup | hlo, hdet⟩ := hA
  · exact bound_upper A h01 hup hdet
  · have hdet' : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have e : invSqSum A = invSqSum Aᵀ := by
      rw [invSqSum_eq A hdet, invSqSum_eq Aᵀ hdet', ← Matrix.transpose_nonsing_inv]
      simp only [Matrix.transpose_apply]
      exact Finset.sum_comm
    rw [e]
    exact bound_upper Aᵀ (fun i j => h01 j i) (fun i j h => hlo j i h) hdet'

theorem attain (n : ℕ) : ∃ A : Matrix (Fin n) (Fin n) ℝ, IsNonsingTriangular01 A ∧
    (a n : ℝ) = invSqSum A := by
  let A : Matrix (Fin n) (Fin n) ℝ := fun k j => Emat k j
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => Bmat i j
  have hBA : B * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := BmatEmat n i j i.2 j.2
    rw [← Fin.sum_univ_eq_sum_range (fun k => Bmat i k * Emat k j)] at this
    simp only [A, B, this, Fin.val_inj]
  have hdet : A.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hBA
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  refine ⟨A, ⟨fun i j => ?_, Or.inl fun i j h => ?_, hdet⟩, ?_⟩
  · simp only [A, Emat]; split_ifs <;> simp
  · simp only [A, Emat]
    rw [if_neg]
    have : (j : ℕ) < i := h
    omega
  · rw [invSqSum_eq A hdet, Matrix.inv_eq_left_inv hBA, sumsq_ext]
    have e : ∀ i j, i ∈ Finset.range n → j ∈ Finset.range n → ext B i j = Bmat i j := by
      intro i j hi hj
      simp [ext, Finset.mem_range.mp hi, Finset.mem_range.mp hj, B]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [e i j hi hj],
      Bmat_sq]
    simp [a]

end OMAA005313c2Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a005313_c2.main := by
  refine ⟨OMAA005313c2Helpers.gf, fun n => ⟨?_, ?_⟩⟩
  · obtain ⟨A, hA, e⟩ := OMAA005313c2Helpers.attain n
    exact ⟨A, hA, e⟩
  · rintro s ⟨A, hA, rfl⟩
    exact OMAA005313c2Helpers.bound A hA
