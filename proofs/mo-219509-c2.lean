import OMAStatements.S_mo_219509_c2
import Mathlib

namespace W219509
open Filter Topology OMA.S_mo_219509_c2

/-! ### forward recurrence -/

def fw (q : ℂ) (p0 r0 : ℂ) : ℕ → ℂ × ℂ
  | 0 => (p0, r0)
  | n + 1 => (den q n * (fw q p0 r0 n).1 + (fw q p0 r0 n).2, num q n * (fw q p0 r0 n).1)

lemma fw_tail (q p0 r0 : ℂ) (n m : ℕ) :
    (fw q p0 r0 n).1 * (tail q m n).1 + (fw q p0 r0 n).2 * (tail q m n).2 =
      p0 * (tail q (m + n) 0).1 + r0 * (tail q (m + n) 0).2 := by
  induction n generalizing m with
  | zero => simp [fw]
  | succ n ih =>
    rw [show m + (n + 1) = (m + 1) + n by ring, ← ih (m + 1)]
    simp only [fw, tail]; ring

lemma fw_tail0 (q p0 r0 : ℂ) (n : ℕ) :
    (fw q p0 r0 (n + 1)).1 = p0 * (tail q n 0).1 + r0 * (tail q n 0).2 := by
  have := fw_tail q p0 r0 n 0
  rw [zero_add] at this
  rw [← this]; simp only [fw, tail]; ring

lemma fw_inv (q p0 r0 : ℂ) (Y : ℕ → ℂ)
    (hY : ∀ n, Y n = den q n * Y (n + 1) + num q n * Y (n + 2)) (n : ℕ) :
    (fw q p0 r0 n).1 * Y n + (fw q p0 r0 n).2 * Y (n + 1) = p0 * Y 0 + r0 * Y 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih, hY n]; simp only [fw]; ring

lemma geo_sum (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i ≤ 1 / (1 - x) := by
  have h := (summable_geometric_of_lt_one h0 h1).sum_le_tsum (Finset.range n)
    (fun i _ => pow_nonneg h0 i)
  rwa [tsum_geometric_of_lt_one h0 h1, ← one_div] at h

lemma pmul (q : ℂ) (h1 : ‖q‖ < 1) (k l : ℕ) (h : l ≤ k) : ‖q‖ ^ k ≤ ‖q‖ ^ l :=
  pow_le_pow_of_le_one (norm_nonneg _) h1.le h

lemma sgn (j : ℕ) (y : ℂ) : ‖(-1) ^ j * y‖ = ‖y‖ := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

lemma num_le (q : ℂ) (h1 : ‖q‖ < 1) (n : ℕ) : ‖num q n‖ ≤ 4 * ‖q‖ ^ n := by
  have hf : ∀ k : ℕ, ‖1 - (-1) ^ (n + 1) * q ^ k‖ ≤ 2 := by
    intro k
    refine (norm_sub_le _ _).trans ?_
    rw [sgn, norm_one, norm_pow]
    linarith [pow_le_one₀ (n := k) (norm_nonneg q) h1.le]
  unfold num
  rw [norm_mul, norm_mul, sgn, norm_pow]
  have h2 := pmul q h1 (2 * n + 2) n (by omega)
  have h3 : 0 ≤ ‖q‖ ^ n := pow_nonneg (norm_nonneg _) _
  calc _ ≤ ‖q‖ ^ n * 2 * 2 := by
        gcongr
        · exact hf _
        · exact hf _
    _ = _ := by ring

lemma fw_bd (q p0 r0 : ℂ) (h1 : ‖q‖ < 1) : ∃ M, 0 ≤ M ∧ ∀ n, ‖(fw q p0 r0 n).1‖ ≤ M := by
  have hx := norm_nonneg q
  have key : ∀ n, ‖(fw q p0 r0 n).1‖ + ‖(fw q p0 r0 n).2‖ ≤
      (‖p0‖ + ‖r0‖) * Real.exp (5 * ∑ i ∈ Finset.range n, ‖q‖ ^ i) := by
    intro n
    induction n with
    | zero => simp [fw]
    | succ n ih =>
      have hs : ‖(fw q p0 r0 (n + 1)).1‖ + ‖(fw q p0 r0 (n + 1)).2‖ ≤
          (1 + 5 * ‖q‖ ^ n) * (‖(fw q p0 r0 n).1‖ + ‖(fw q p0 r0 n).2‖) := by
        simp only [fw]
        have hd : ‖den q n‖ ≤ 1 + ‖q‖ ^ n := by
          unfold den
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_pow]
          linarith [pmul q h1 (4 * n + 2) n (by omega)]
        have a1 := norm_add_le (den q n * (fw q p0 r0 n).1) (fw q p0 r0 n).2
        rw [norm_mul] at a1
        rw [norm_mul]
        have a2 := mul_le_mul_of_nonneg_right hd (norm_nonneg (fw q p0 r0 n).1)
        have a3 := mul_le_mul_of_nonneg_right (num_le q h1 n) (norm_nonneg (fw q p0 r0 n).1)
        have a4 : 0 ≤ ‖q‖ ^ n * ‖(fw q p0 r0 n).2‖ := by positivity
        nlinarith
      refine hs.trans ?_
      rw [Finset.sum_range_succ, mul_add (5 : ℝ), Real.exp_add, ← mul_assoc, mul_comm]
      refine mul_le_mul ih ?_ (by positivity) (by positivity)
      linarith [Real.add_one_le_exp (5 * ‖q‖ ^ n)]
  refine ⟨(‖p0‖ + ‖r0‖) * Real.exp (5 * (1 / (1 - ‖q‖))), by positivity, fun n => ?_⟩
  have h2 := key n
  have h3 := geo_sum ‖q‖ hx h1 n
  have h4 : Real.exp (5 * ∑ i ∈ Finset.range n, ‖q‖ ^ i) ≤ Real.exp (5 * (1 / (1 - ‖q‖))) :=
    Real.exp_le_exp.2 (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ ‖p0‖ + ‖r0‖ by positivity)
  linarith [norm_nonneg (fw q p0 r0 n).2]

lemma fw_lim (q p0 r0 : ℂ) (h1 : ‖q‖ < 1) (Y : ℕ → ℂ)
    (hY : ∀ n, Y n = den q n * Y (n + 1) + num q n * Y (n + 2)) (B : ℝ) (hB : ∀ n, ‖Y n‖ ≤ B) :
    Tendsto (fun n => (fw q p0 r0 (n + 1)).1 * Y (n + 1)) atTop (𝓝 (p0 * Y 0 + r0 * Y 1)) := by
  obtain ⟨M, hM0, hM⟩ := fw_bd q p0 r0 h1
  have hz : Tendsto (fun n => (fw q p0 r0 (n + 1)).2 * Y (n + 2)) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => ‖q‖ ^ n * (4 * M * B)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) h1).mul_const (4 * M * B)
    refine squeeze_zero_norm (fun n => ?_) hg
    simp only [fw]
    rw [norm_mul, norm_mul]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    calc _ ≤ 4 * ‖q‖ ^ n * M * B := by
          gcongr
          · exact num_le q h1 n
          · exact hM n
          · exact hB _
      _ = _ := by ring
  have h2 := (tendsto_const_nhds (x := p0 * Y 0 + r0 * Y 1)).sub hz
  rw [sub_zero] at h2
  refine h2.congr (fun n => ?_)
  rw [← fw_inv q p0 r0 Y hY (n + 1)]; ring

/-! ### the series solution -/

lemma prod_bd (x K : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (hK : 0 ≤ K) (f : ℕ → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1 + K * x ^ i) (n : ℕ) :
    ‖∏ i ∈ Finset.range n, f i‖ ≤ Real.exp (K * (1 / (1 - x))) := by
  rw [norm_prod]
  calc _ ≤ ∏ i ∈ Finset.range n, Real.exp (K * x ^ i) :=
        Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => (hf i).trans (by
          linarith [Real.add_one_le_exp (K * x ^ i)]))
    _ = Real.exp (K * ∑ i ∈ Finset.range n, x ^ i) := by rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (geo_sum x h0 h1 n) hK)

noncomputable def u (q : ℂ) (n k : ℕ) : ℂ := ∏ i ∈ Finset.range k, (1 - q * (-q ^ 2) ^ (n + i))
noncomputable def v (q : ℂ) (n k : ℕ) : ℂ :=
  ∏ i ∈ Finset.range k, (1 - (-q ^ 2) ^ (2 * n + 1 + 2 * i))⁻¹
noncomputable def e (q : ℂ) (k : ℕ) : ℂ := ∏ i ∈ Finset.range k, (1 - (-q ^ 2) ^ (2 * i + 2))⁻¹
noncomputable def T (q : ℂ) (n m : ℕ) : ℂ := u q n (2 * m) * (v q n m * e q m)
noncomputable def Φ (q : ℂ) (n : ℕ) : ℂ := ∑' m, T q n m * q ^ m
noncomputable def κ (q : ℂ) (n : ℕ) : ℂ := ∏ i ∈ Finset.range n, (den q i)⁻¹

lemma Qn (q : ℂ) (k : ℕ) : ‖(-q ^ 2) ^ k‖ = ‖q‖ ^ (2 * k) := by
  rw [norm_pow, norm_neg, norm_pow, ← pow_mul]

lemma Qne (q : ℂ) (h1 : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) : 1 - (-q ^ 2) ^ k ≠ 0 := by
  intro h
  have h2 : ‖(-q ^ 2) ^ k‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [Qn] at h2
  have := pow_lt_one₀ (norm_nonneg q) h1 (n := 2 * k) (by omega)
  linarith

lemma Qinv (q : ℂ) (h1 : ‖q‖ < 1) (k i : ℕ) (hk : i + 1 ≤ k) :
    ‖(1 - (-q ^ 2) ^ k)⁻¹‖ ≤ 1 + 1 / (1 - ‖q‖) * ‖q‖ ^ i := by
  have hx := norm_nonneg q
  have hp : 0 < 1 - ‖q‖ := by linarith
  have a1 : ‖(-q ^ 2) ^ k‖ ≤ ‖q‖ := by
    rw [Qn]; simpa using pmul q h1 (2 * k) 1 (by omega)
  have a2 : ‖(-q ^ 2) ^ k‖ ≤ ‖q‖ ^ i := by rw [Qn]; exact pmul q h1 _ _ (by omega)
  have a3 : 1 - ‖(-q ^ 2) ^ k‖ ≤ ‖1 - (-q ^ 2) ^ k‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((-q ^ 2) ^ k); rwa [norm_one] at this
  generalize ‖(-q ^ 2) ^ k‖ = y at *
  rw [norm_inv]
  have hy : 0 < 1 - y := by linarith
  have hy0 : 0 ≤ ‖q‖ ^ i := pow_nonneg hx i
  calc _ ≤ (1 - y)⁻¹ := inv_anti₀ hy a3
    _ ≤ 1 + 1 / (1 - ‖q‖) * ‖q‖ ^ i := by
      rw [inv_le_iff_one_le_mul₀ hy]
      have b1 : 1 ≤ 1 / (1 - ‖q‖) * (1 - y) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hp]; linarith
      have b2 := mul_le_mul_of_nonneg_left b1 hy0
      nlinarith

lemma T_bd (q : ℂ) (h1 : ‖q‖ < 1) : ∃ C, 0 ≤ C ∧ ∀ n m, ‖T q n m‖ ≤ C := by
  have hx := norm_nonneg q
  have hp : 0 ≤ 1 / (1 - ‖q‖) := one_div_nonneg.2 (by linarith)
  refine ⟨Real.exp (1 * (1 / (1 - ‖q‖))) * (Real.exp (1 / (1 - ‖q‖) * (1 / (1 - ‖q‖))) *
    Real.exp (1 / (1 - ‖q‖) * (1 / (1 - ‖q‖)))), by positivity, fun n m => ?_⟩
  unfold T
  rw [norm_mul, norm_mul]
  have a1 := prod_bd ‖q‖ 1 hx h1 zero_le_one (fun i => 1 - q * (-q ^ 2) ^ (n + i)) (fun i => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Qn, norm_one, ← pow_succ']
    linarith [pmul q h1 (2 * (n + i) + 1) i (by omega)]) (2 * m)
  have a2 := prod_bd ‖q‖ _ hx h1 hp (fun i => (1 - (-q ^ 2) ^ (2 * n + 1 + 2 * i))⁻¹)
    (fun i => Qinv q h1 _ i (by omega)) m
  have a3 := prod_bd ‖q‖ _ hx h1 hp (fun i => (1 - (-q ^ 2) ^ (2 * i + 2))⁻¹)
    (fun i => Qinv q h1 _ i (by omega)) m
  exact mul_le_mul a1 (mul_le_mul a2 a3 (norm_nonneg _) (by positivity)) (by positivity)
    (by positivity)

lemma T_sum (q : ℂ) (h1 : ‖q‖ < 1) (n : ℕ) : Summable (fun m => T q n m * q ^ m) := by
  obtain ⟨C, _, hC⟩ := T_bd q h1
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) h1).mul_left C) (fun m => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC n m) (by positivity)

lemma alg (q z M Q a b c : ℂ) (hQ : Q = -q ^ 2) (ha : 1 - z ^ 2 * Q ≠ 0)
    (hb : 1 - z ^ 2 * Q ^ 3 ≠ 0) (hM : 1 - M ≠ 0) :
    (1 - q * z) * ((1 - q * (z * Q)) * a) *
        ((1 - z ^ 2 * Q)⁻¹ * ((1 - z ^ 2 * Q ^ 3)⁻¹ * b * (1 - z ^ 2 * Q * M)) * (c * (1 - M)⁻¹)) -
      (1 - q * (z * Q)) * a * (1 - q * (z * M)) *
        ((1 - z ^ 2 * Q ^ 3)⁻¹ * b * (c * (1 - M)⁻¹)) =
    (-(q * z)) * (1 + q * z) * (1 - q * (z * Q)) *
      ((1 - z ^ 2 * Q)⁻¹ * (1 - z ^ 2 * Q ^ 3)⁻¹) * (a * (b * c)) := by
  field_simp
  subst hQ
  ring

lemma u_split (q : ℂ) (n m : ℕ) :
    u q n (2 * (m + 1)) = (1 - q * (-q ^ 2) ^ n) *
      ((1 - q * ((-q ^ 2) ^ n * (-q ^ 2))) * u q (n + 2) (2 * m)) := by
  unfold u
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.prod_range_succ', Finset.prod_range_succ',
    ← pow_succ]
  simp only [add_zero, zero_add]
  rw [Finset.prod_congr rfl (fun i _ => by rw [show n + (i + 1 + 1) = n + 2 + i by ring])]
  ring

lemma u_split' (q : ℂ) (n m : ℕ) :
    u q (n + 1) (2 * (m + 1)) = (1 - q * ((-q ^ 2) ^ n * (-q ^ 2))) * u q (n + 2) (2 * m) *
      (1 - q * ((-q ^ 2) ^ n * (-q ^ 2) ^ (2 * m + 2))) := by
  unfold u
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ',
    ← pow_succ, ← pow_add]
  rw [Finset.prod_congr rfl (fun i _ => by rw [show n + 1 + (i + 1) = n + 2 + i by ring])]
  rw [show n + 1 + (2 * m + 1) = n + (2 * m + 2) by ring, add_zero]
  ring

lemma v_split' (q : ℂ) (n m : ℕ) :
    v q (n + 1) (m + 1) = (1 - ((-q ^ 2) ^ n) ^ 2 * (-q ^ 2) ^ 3)⁻¹ * v q (n + 2) m := by
  unfold v
  rw [Finset.prod_range_succ', ← pow_mul, ← pow_add,
    Finset.prod_congr rfl (fun i _ => by
      rw [show 2 * (n + 1) + 1 + 2 * (i + 1) = 2 * (n + 2) + 1 + 2 * i by ring])]
  rw [show 2 * (n + 1) + 1 + 2 * 0 = n * 2 + 3 by ring]
  ring

lemma v_split (q : ℂ) (h1 : ‖q‖ < 1) (n m : ℕ) :
    v q n (m + 1) = (1 - ((-q ^ 2) ^ n) ^ 2 * (-q ^ 2))⁻¹ *
      ((1 - ((-q ^ 2) ^ n) ^ 2 * (-q ^ 2) ^ 3)⁻¹ * v q (n + 2) m *
        (1 - ((-q ^ 2) ^ n) ^ 2 * (-q ^ 2) * (-q ^ 2) ^ (2 * m + 2))) := by
  rw [← v_split']
  have h2 : v q (n + 1) (m + 1) = v q (n + 1) m *
      (1 - ((-q ^ 2) ^ n) ^ 2 * (-q ^ 2) * (-q ^ 2) ^ (2 * m + 2))⁻¹ := by
    unfold v
    rw [Finset.prod_range_succ]
    congr 3
    rw [← pow_mul, ← pow_succ, ← pow_add]; congr 1; ring
  have h3 : (1 - ((-q ^ 2) ^ n) ^ 2 * (-q ^ 2) * (-q ^ 2) ^ (2 * m + 2)) ≠ 0 := by
    rw [← pow_mul, ← pow_succ, ← pow_add]; exact Qne q h1 _ (by omega)
  rw [h2, mul_assoc, inv_mul_cancel₀ h3, mul_one]
  unfold v
  rw [Finset.prod_range_succ', ← pow_mul, ← pow_succ,
    Finset.prod_congr rfl (fun i _ => by
      rw [show 2 * n + 1 + 2 * (i + 1) = 2 * (n + 1) + 1 + 2 * i by ring])]
  rw [show 2 * n + 1 + 2 * 0 = n * 2 + 1 by ring]
  ring

lemma den_eq (q : ℂ) (n : ℕ) : den q n = 1 - ((-q ^ 2) ^ n) ^ 2 * (-q ^ 2) := by
  unfold den
  have : ((-q ^ 2) ^ n) ^ 2 = q ^ (4 * n) := by
    rw [← pow_mul, mul_comm, pow_mul, neg_sq, ← pow_mul, ← pow_mul]; congr 1; ring
  rw [this]; ring

lemma den_eq' (q : ℂ) (n : ℕ) : den q (n + 1) = 1 - ((-q ^ 2) ^ n) ^ 2 * (-q ^ 2) ^ 3 := by
  rw [den_eq]; ring

lemma num_eq (q : ℂ) (n : ℕ) : num q n = q * (-(q * (-q ^ 2) ^ n)) * (1 + q * (-q ^ 2) ^ n) *
    (1 - q * ((-q ^ 2) ^ n * (-q ^ 2))) := by
  unfold num
  have : (-q ^ 2) ^ n = (-1) ^ n * q ^ (2 * n) := by rw [neg_pow, ← pow_mul]
  rw [this]; ring

lemma term (q : ℂ) (h1 : ‖q‖ < 1) (n m : ℕ) :
    T q n (m + 1) * q ^ (m + 1) - T q (n + 1) (m + 1) * q ^ (m + 1) =
      num q n * ((den q n)⁻¹ * (den q (n + 1))⁻¹) * (T q (n + 2) m * q ^ m) := by
  have he : e q (m + 1) = e q m * (1 - (-q ^ 2) ^ (2 * m + 2))⁻¹ := by
    unfold e; rw [Finset.prod_range_succ]
  have hM := Qne q h1 (2 * m + 2) (by omega)
  have ha : 1 - ((-q ^ 2) ^ n) ^ 2 * (-q ^ 2) ≠ 0 := by
    rw [← pow_mul, ← pow_succ]; exact Qne q h1 _ (by omega)
  have hb : 1 - ((-q ^ 2) ^ n) ^ 2 * (-q ^ 2) ^ 3 ≠ 0 := by
    rw [← pow_mul, ← pow_add]; exact Qne q h1 _ (by omega)
  unfold T
  rw [u_split, u_split', v_split q h1, v_split', he, num_eq, den_eq, den_eq']
  have := alg q _ _ _ (u q (n + 2) (2 * m)) (v q (n + 2) m) (e q m) rfl ha hb hM
  linear_combination q ^ (m + 1) * this

lemma T0 (q : ℂ) (n : ℕ) : T q n 0 = 1 := by simp [T, u, v, e]

lemma Φ_rec (q : ℂ) (h1 : ‖q‖ < 1) (n : ℕ) :
    Φ q n - Φ q (n + 1) = num q n * ((den q n)⁻¹ * (den q (n + 1))⁻¹) * Φ q (n + 2) := by
  have s0 := T_sum q h1 n
  have s1 := T_sum q h1 (n + 1)
  unfold Φ
  rw [s0.tsum_eq_zero_add, s1.tsum_eq_zero_add, T0, T0, ← tsum_mul_left, add_sub_add_left_eq_sub,
    ← Summable.tsum_sub ((summable_nat_add_iff 1).2 s0) ((summable_nat_add_iff 1).2 s1)]
  exact tsum_congr (fun m => term q h1 n m)

lemma den_ne (q : ℂ) (h1 : ‖q‖ < 1) (n : ℕ) : den q n ≠ 0 := by
  rw [den_eq, ← pow_mul, ← pow_succ]; exact Qne q h1 _ (by omega)

lemma Y_rec (q : ℂ) (h1 : ‖q‖ < 1) (n : ℕ) :
    κ q n * Φ q n = den q n * (κ q (n + 1) * Φ q (n + 1)) +
      num q n * (κ q (n + 2) * Φ q (n + 2)) := by
  have hk : ∀ n, κ q (n + 1) = κ q n * (den q n)⁻¹ := fun n => by
    unfold κ; rw [Finset.prod_range_succ]
  rw [hk (n + 1), hk n]
  have h2 := Φ_rec q h1 n
  have h3 := mul_inv_cancel₀ (den_ne q h1 n)
  linear_combination κ q n * h2 - κ q n * Φ q (n + 1) * h3

lemma Y_bd (q : ℂ) (h1 : ‖q‖ < 1) : ∃ B, ∀ n, ‖κ q n * Φ q n‖ ≤ B := by
  have hx := norm_nonneg q
  have hp : 0 ≤ 1 / (1 - ‖q‖) := one_div_nonneg.2 (by linarith)
  obtain ⟨C, hC0, hC⟩ := T_bd q h1
  refine ⟨Real.exp (1 / (1 - ‖q‖) * (1 / (1 - ‖q‖))) * (C * (1 - ‖q‖)⁻¹), fun n => ?_⟩
  rw [norm_mul]
  have a1 := prod_bd ‖q‖ _ hx h1 hp (fun i => (den q i)⁻¹) (fun i => by
    rw [den_eq, ← pow_mul, ← pow_succ]; exact Qinv q h1 _ i (by omega)) n
  have a2 : ‖Φ q n‖ ≤ C * (1 - ‖q‖)⁻¹ := by
    refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hx h1).mul_left C) (fun m => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hC n m) (by positivity)
  exact mul_le_mul a1 a2 (norm_nonneg _) (by positivity)

/-! ### the coefficients -/

lemma c_even (q : ℂ) (m : ℕ) : c q (2 * m) = T q 0 m := by
  induction m with
  | zero => simp [c, T0]
  | succ m ih =>
    have h2 : c q (2 * (m + 1)) = c q (2 * m) *
        ((1 - q * (-q ^ 2) ^ (2 * m)) / (1 - (-q ^ 2) ^ (2 * m + 1))) *
        ((1 - q * (-q ^ 2) ^ (2 * m + 1)) / (1 - (-q ^ 2) ^ (2 * m + 1 + 1))) := by
      unfold c
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ]
    rw [h2, ih]
    unfold T u v e
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ]
    simp only [zero_add, mul_zero, div_eq_mul_inv]
    rw [show 1 + 2 * m = 2 * m + 1 by ring]
    ring

lemma c_odd (q : ℂ) (m : ℕ) :
    c q (2 * m + 1) = (1 - q) * (den q 0)⁻¹ * T q 1 m := by
  induction m with
  | zero => simp [c, T0, den, div_eq_mul_inv]
  | succ m ih =>
    have h2 : c q (2 * (m + 1) + 1) = c q (2 * m + 1) *
        ((1 - q * (-q ^ 2) ^ (2 * m + 1)) / (1 - (-q ^ 2) ^ (2 * m + 1 + 1))) *
        ((1 - q * (-q ^ 2) ^ (2 * m + 1 + 1)) / (1 - (-q ^ 2) ^ (2 * m + 1 + 1 + 1))) := by
      unfold c
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.prod_range_succ,
        Finset.prod_range_succ]
    rw [h2, ih]
    unfold T u v e
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ]
    simp only [div_eq_mul_inv]
    rw [show 2 * 1 + 1 + 2 * m = 2 * m + 1 + 1 + 1 by ring, show 1 + 2 * m = 2 * m + 1 by ring,
      show 1 + (2 * m + 1) = 2 * m + 1 + 1 by ring]
    ring

noncomputable def cr (r : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - r * (-r ^ 2) ^ i) / (1 - (-r ^ 2) ^ (i + 1))

lemma cr_pos (r : ℝ) (h0 : 0 < r) (h1 : r < 1) (n : ℕ) : 0 < cr r n := by
  have hb : ∀ k : ℕ, |(-r ^ 2) ^ k| ≤ 1 := fun k => by
    rw [abs_pow, abs_neg, abs_of_pos (by positivity)]
    exact pow_le_one₀ (by positivity) (pow_le_one₀ h0.le h1.le)
  refine Finset.prod_pos (fun i _ => div_pos ?_ ?_)
  · nlinarith [(abs_le.1 (hb i)).2]
  · have h2 : |(-r ^ 2) ^ (i + 1)| < 1 := by
      rw [abs_pow, abs_neg, abs_of_pos (by positivity)]
      exact pow_lt_one₀ (by positivity) (pow_lt_one₀ h0.le h1 (by norm_num)) (by omega)
    linarith [(abs_lt.1 h2).2]

end W219509

open W219509 Filter Topology OMA.S_mo_219509_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_219509_c2.main := by
  refine ⟨fun q w hq h1 _ hE => ?_, fun r h0 h1 => ?_⟩
  · obtain ⟨B, hB⟩ := Y_bd q h1
    have l1 := fw_lim q 1 0 h1 (fun n => κ q n * Φ q n) (Y_rec q h1) B hB
    have l2 := fw_lim q 0 1 h1 (fun n => κ q n * Φ q n) (Y_rec q h1) B hB
    have e0 : κ q 0 * Φ q 0 = E q := by
      unfold E Φ; simp [κ, c_even]
    have e1 : (1 - q) * (κ q 1 * Φ q 1) = O q := by
      unfold O Φ
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr (fun m => ?_)
      rw [c_odd]; simp [κ]; ring
    simp only [fw_tail0, one_mul, zero_mul, add_zero, zero_add] at l1 l2
    rw [e0] at l1
    have hev := l1.eventually_ne hE
    refine ⟨hev.mono (fun n hn => left_ne_zero_of_mul hn), ?_⟩
    have l3 := ((l2.div l1 hE).const_mul (w * (1 - q)))
    have e2 : w * (1 - q) * (κ q 1 * Φ q 1 / E q) = w * O q / E q := by
      rw [← e1]; ring
    rw [e2] at l3
    refine l3.congr' ?_
    filter_upwards [hev] with n hn
    rw [Pi.div_apply, mul_div_mul_right _ _ (right_ne_zero_of_mul hn), div_div_eq_mul_div,
      mul_div_assoc]
  · have hq : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    have hc : ∀ m : ℕ, c (r : ℂ) (2 * m) * (r : ℂ) ^ m = ((cr r (2 * m) * r ^ m : ℝ) : ℂ) := by
      intro m; unfold c cr; push_cast; rfl
    have hs : Summable (fun m : ℕ => cr r (2 * m) * r ^ m) := by
      have h2 := T_sum (r : ℂ) hq 0
      simp only [← c_even, hc] at h2
      exact Complex.summable_ofReal.1 h2
    have hpos : 0 < ∑' m : ℕ, cr r (2 * m) * r ^ m :=
      hs.tsum_pos (fun m => (mul_pos (cr_pos r h0 h1 _) (pow_pos h0 _)).le) 0
        (mul_pos (cr_pos r h0 h1 _) (pow_pos h0 _))
    unfold E
    simp only [hc]
    rw [← Complex.ofReal_tsum]
    exact_mod_cast hpos.ne'
