import OMAStatements.S_arxiv_2507_22011_c2
import Mathlib

namespace Barcode

open Filter Topology OMA.S_arxiv_2507_22011_c2

/-! ### theta quasi-periodicity -/

lemma mult_qInf {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (z : ℝ) :
    Multipliable fun j : ℕ => 1 - z * p ^ j := by
  have h : Summable fun j : ℕ => ‖-(z * p ^ j)‖ := by
    simp_rw [norm_neg, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hp]
    exact (summable_geometric_of_lt_one hp.le hp1).mul_left _
  simpa [sub_eq_add_neg] using multipliable_one_add_of_summable h

lemma qInf_step {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (z : ℝ) :
    qInf z p = (1 - z) * qInf (z * p) p := by
  have h := tprod_eq_zero_mul' (f := fun j : ℕ => 1 - z * p ^ j)
    ((mult_qInf hp hp1 (z * p)).congr fun j => by ring)
  rw [qInf, qInf, h]
  simp only [pow_zero, mul_one]
  congr 1; congr 1; ext j; ring

lemma theta_step {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    theta p (z * p) = -z⁻¹ * theta p z := by
  have h1 := qInf_step hp hp1 z
  have h2 := qInf_step hp hp1 z⁻¹
  have e1 : p / (z * p) = z⁻¹ := by field_simp
  have e2 : z⁻¹ * p = p / z := by field_simp
  have h3 : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  rw [theta, theta, e1, h1, h2, e2]
  have : 1 - z⁻¹ = -z⁻¹ * (1 - z) := by field_simp; ring
  rw [this]; ring

/-- the inverse theta value along the geometric grid, p = r ^ 2 -/
lemma theta_grid {r k : ℝ} (hr : 0 < r) (hr1 : r < 1) (hk : 0 < k) (hne : ∀ m : ℤ, k ≠ (r ^ 2) ^ m)
    (m : ℤ) : 1 / theta (r ^ 2) (k * (r ^ 2) ^ m) =
      (-1) ^ m * r ^ (m * (m - 1)) * k ^ m * (1 / theta (r ^ 2) k) := by
  have hp : 0 < r ^ 2 := by positivity
  have hp1 : r ^ 2 < 1 := by nlinarith
  have step : ∀ m : ℤ, 1 / theta (r ^ 2) (k * (r ^ 2) ^ (m + 1)) =
      -(k * (r ^ 2) ^ m) * (1 / theta (r ^ 2) (k * (r ^ 2) ^ m)) := by
    intro m
    have hz : 0 < k * (r ^ 2) ^ m := by positivity
    have hz1 : k * (r ^ 2) ^ m ≠ 1 := by
      intro h
      apply hne (-m)
      rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h
    have := theta_step hp hp1 hz hz1
    rw [zpow_add_one₀ hp.ne', ← mul_assoc, this]
    by_cases h0 : theta (r ^ 2) (k * (r ^ 2) ^ m) = 0
    · simp [h0]
    · field_simp
  have rel : ∀ m : ℤ, (-1 : ℝ) ^ (m + 1) * r ^ ((m + 1) * (m + 1 - 1)) * k ^ (m + 1) =
      -(k * (r ^ 2) ^ m) * ((-1) ^ m * r ^ (m * (m - 1)) * k ^ m) := by
    intro m
    have e : (m + 1) * (m + 1 - 1) = m * (m - 1) + 2 * m := by ring
    rw [e, zpow_add₀ hr.ne', zpow_add_one₀ hk.ne', zpow_add_one₀ (by norm_num), zpow_mul r 2 m]
    norm_cast; push_cast; ring
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih => rw [step, ih, rel]; ring
  | pred n ih =>
    have h1 := step (-(n : ℤ) - 1)
    have h2 := rel (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    rw [h1] at ih
    have h3 : -(k * (r ^ 2) ^ (-(n : ℤ) - 1)) ≠ 0 := by
      have : 0 < k * (r ^ 2) ^ (-(n : ℤ) - 1) := by positivity
      linarith [this] |> fun h : -(k * (r ^ 2) ^ (-(n : ℤ) - 1)) < 0 => h.ne
    rw [h2] at ih
    refine mul_left_cancel₀ h3 ?_
    rw [ih]; ring

/-! ### the finite Pochhammer symbols -/

lemma qPoch_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : 0 < qPoch q n :=
  Finset.prod_pos fun j _ => sub_pos.mpr (pow_lt_one₀ hq.le hq1 (Nat.succ_ne_zero j))

lemma qPoch_rate {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : ∃ φ C : ℝ, 0 < φ ∧ 0 ≤ C ∧
    (∀ n, (qPoch q n)⁻¹ ≤ φ) ∧ (∀ n, |(qPoch q n)⁻¹ - φ| ≤ C * q ^ n) ∧
    (∀ n, |qPoch q n - φ⁻¹| ≤ C * q ^ n) := by
  have hm : Multipliable fun j : ℕ => 1 - q ^ (j + 1) := by
    refine (mult_qInf hq hq1 q).congr fun j => ?_
    ring
  have ht : Tendsto (qPoch q) atTop (𝓝 (∏' j : ℕ, (1 - q ^ (j + 1)))) := hm.hasProd.tendsto_prod_nat
  set D := ∏' j : ℕ, (1 - q ^ (j + 1)) with hD
  have hne : D ≠ 0 := by
    have h0 : ∀ i : ℕ, 1 + -(q ^ (i + 1)) ≠ 0 := fun i => by
      have h1 : q ^ (i + 1) < 1 := pow_lt_one₀ hq.le hq1 (Nat.succ_ne_zero i)
      have : 0 < 1 + -(q ^ (i + 1)) := by linarith
      exact this.ne'
    have := tprod_one_add_ne_zero_of_summable h0 (by
      simp_rw [norm_neg, norm_pow]
      exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _)
        (by rwa [Real.norm_eq_abs, abs_of_pos hq])))
    simpa [hD, sub_eq_add_neg] using this
  have hanti : Antitone (qPoch q) := antitone_nat_of_succ_le fun n => by
    rw [qPoch, Finset.prod_range_succ, ← qPoch]
    have h1 := qPoch_pos hq hq1 n
    have h2 : 0 < q ^ (n + 1) := by positivity
    nlinarith
  have hge : ∀ n, D ≤ qPoch q n := fun n => hanti.le_of_tendsto ht n
  have hpos : 0 < D := lt_of_le_of_ne (ge_of_tendsto' ht fun n => (qPoch_pos hq hq1 n).le) hne.symm
  -- difference of consecutive terms is at most q^(n+1)
  have hle1 : ∀ n, qPoch q n ≤ 1 := fun n => by
    have := hanti (Nat.zero_le n); simpa [qPoch] using this
  have hd : ∀ n m, qPoch q n - qPoch q (n + m) ≤ q ^ n / (1 - q) * (1 - q ^ m) := by
    intro n m
    have h1q : 0 < 1 - q := by linarith
    induction m with
    | zero => simp
    | succ m ih =>
      have e : qPoch q (n + (m + 1)) = qPoch q (n + m) * (1 - q ^ (n + m + 1)) := by
        rw [← add_assoc, qPoch, Finset.prod_range_succ, ← qPoch]
      have h3 : qPoch q (n + m) * q ^ (n + m + 1) ≤ q ^ (n + m) := by
        have h4 : q ^ (n + m + 1) ≤ q ^ (n + m) := pow_le_pow_of_le_one hq.le hq1.le (Nat.le_succ _)
        have h5 : 0 < q ^ (n + m + 1) := by positivity
        have := hle1 (n + m)
        nlinarith
      have h6 : q ^ n / (1 - q) * (1 - q ^ (m + 1)) = q ^ n / (1 - q) * (1 - q ^ m) + q ^ (n + m) := by
        rw [pow_succ, pow_add]; field_simp; ring
      rw [e, h6]; nlinarith
  have hd' : ∀ n, qPoch q n - D ≤ q ^ n / (1 - q) := by
    intro n
    have h1q : 0 < 1 - q := by linarith
    have ht' : Tendsto (fun m => qPoch q n - qPoch q (n + m)) atTop (𝓝 (qPoch q n - D)) :=
      tendsto_const_nhds.sub (ht.comp (tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id))
    refine le_of_tendsto' ht' fun m => (hd n m).trans ?_
    have h2 : 0 < q ^ m := by positivity
    have h3 : 0 < q ^ n / (1 - q) := by positivity
    nlinarith
  refine ⟨D⁻¹, (D⁻¹ * D⁻¹ + 1) / (1 - q), by positivity, ?_,
    fun n => inv_anti₀ hpos (hge n), fun n => ?_, fun n => ?_⟩
  · have h1q : 0 < 1 - q := by linarith
    positivity
  · have h1q : 0 < 1 - q := by linarith
    have hn := qPoch_pos hq hq1 n
    have e : (qPoch q n)⁻¹ - D⁻¹ = -((qPoch q n)⁻¹ * D⁻¹ * (qPoch q n - D)) := by
      field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (hge n)))]
    calc (qPoch q n)⁻¹ * D⁻¹ * (qPoch q n - D) ≤ D⁻¹ * D⁻¹ * (q ^ n / (1 - q)) := by
          have := inv_anti₀ hpos (hge n)
          have := hd' n
          have := sub_nonneg.mpr (hge n)
          gcongr
      _ = D⁻¹ * D⁻¹ / (1 - q) * q ^ n := by ring
      _ ≤ _ := by gcongr; linarith
  · have h1q : 0 < 1 - q := by linarith
    rw [inv_inv, abs_of_nonneg (sub_nonneg.mpr (hge n))]
    calc qPoch q n - D ≤ q ^ n / (1 - q) := hd' n
      _ = 1 / (1 - q) * q ^ n := by ring
      _ ≤ _ := by
        have : 0 ≤ D⁻¹ * D⁻¹ := by positivity
        gcongr; linarith

/-! ### Gaussian summability -/

lemma gauss {r z : ℝ} (hr : 0 < r) (hr1 : r < 1) (hz : 0 < z) :
    Summable fun j : ℤ => r ^ (j * j) * z ^ j := by
  have hlog : Real.log r < 0 := Real.log_neg hr hr1
  set τ : ℂ := ((-Real.log r / Real.pi : ℝ) : ℂ) * Complex.I with hτ
  set w : ℂ := ((-Real.log z / (2 * Real.pi) : ℝ) : ℂ) * Complex.I with hw
  have hτi : τ.im = -Real.log r / Real.pi := by simp [hτ]
  have hwi : w.im = -Real.log z / (2 * Real.pi) := by
    rw [hw, Complex.mul_I_im, Complex.ofReal_re]
  have h := (summable_jacobiTheta₂_term_iff w τ).mpr (by rw [hτi]; exact div_pos (by linarith) Real.pi_pos)
  refine h.norm.congr fun j => ?_
  rw [norm_jacobiTheta₂_term, hτi, hwi, ← Real.rpow_intCast r, ← Real.rpow_intCast z,
    Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hz, ← Real.exp_add]
  congr 1
  have := Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-! ### the limiting theta sums -/

noncomputable def h (r k : ℝ) (X j : ℤ) : ℝ :=
  r ^ (-j) * r ^ ((X + 1 + j) * (X + 1 + j - 1)) * k ^ (X + 1 + j)

lemma h_pos {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (X j : ℤ) : 0 < h r k X j := by
  unfold h; positivity

lemma h_succ {r k : ℝ} (hr : 0 < r) (X j : ℤ) : h r k (X + 1) j = r * h r k X (j + 1) := by
  unfold h
  rw [show X + 1 + 1 + j = X + 1 + (j + 1) by ring, neg_add, zpow_add₀ hr.ne' (-j) (-1), zpow_neg_one]
  field_simp

lemma h_sum {r k : ℝ} (hr : 0 < r) (hr1 : r < 1) (hk : 0 < k) (X c : ℤ) :
    Summable fun j : ℤ => h r k X j * r ^ (c * j) := by
  have hz : 0 < r ^ (2 * X + c) * k := by positivity
  refine ((gauss hr hr1 hz).mul_left (r ^ (X * (X + 1)) * k ^ (X + 1))).congr fun j => ?_
  have e : r ^ (-j) * r ^ ((X + 1 + j) * (X + 1 + j - 1)) * r ^ (c * j) =
      r ^ (X * (X + 1)) * r ^ (j * j) * r ^ ((2 * X + c) * j) := by
    rw [← zpow_add₀ hr.ne', ← zpow_add₀ hr.ne', ← zpow_add₀ hr.ne', ← zpow_add₀ hr.ne']
    congr 1; ring
  unfold h
  rw [mul_zpow, ← zpow_mul, zpow_add₀ hk.ne' (X + 1) j]
  linear_combination (-(k ^ (X + 1) * k ^ j)) * e

lemma h_sum2 {r k : ℝ} (hr : 0 < r) (hr1 : r < 1) (hk : 0 < k) (X c ε : ℤ) :
    Summable fun b : ℤ => h r k X (2 * b - ε) * r ^ (2 * c * b) := by
  have hi : Function.Injective fun b : ℤ => 2 * b - ε := fun a b hab => by
    simp only at hab; omega
  refine (((h_sum hr hr1 hk X c).comp_injective hi).mul_left (r ^ (c * ε))).congr fun b => ?_
  have e : r ^ (c * ε) * r ^ (c * (2 * b - ε)) = r ^ (2 * c * b) := by
    rw [← zpow_add₀ hr.ne']; congr 1; ring
  simp only [Function.comp]
  rw [← e]; ring

noncomputable def A (r k : ℝ) (ε X : ℤ) : ℝ := ∑' b : ℤ, (-1) ^ b * h r k X (2 * b - ε)

lemma A_zero {r k : ℝ} (hr : 0 < r) (X : ℤ) : A r k 0 (X + 1) = -r * A r k 1 X := by
  unfold A
  rw [← tsum_mul_left, ← (Equiv.addRight (1 : ℤ)).tsum_eq (fun b : ℤ => -r * ((-1) ^ b * h r k X (2 * b - 1)))]
  congr 1; ext b
  rw [h_succ hr, Equiv.coe_addRight, zpow_add_one₀ (by norm_num)]
  rw [show 2 * b - 0 + 1 = 2 * (b + 1) - 1 by ring]; ring

lemma A_one {r k : ℝ} (hr : 0 < r) (X : ℤ) : A r k 1 (X + 1) = r * A r k 0 X := by
  unfold A
  rw [← tsum_mul_left]
  congr 1; ext b
  rw [h_succ hr, show 2 * b - 1 + 1 = 2 * b - 0 by ring]; ring

/-! ### geometric rates -/

def Geo (ρ : ℝ) (u : ℕ → ℝ) (L : ℝ) : Prop := ∃ C, 0 ≤ C ∧ ∀ n, |u n - L| ≤ C * ρ ^ n

lemma Geo.mul {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {u v : ℕ → ℝ} {L M : ℝ} (hu : Geo ρ u L)
    (hv : Geo ρ v M) : Geo ρ (fun n => u n * v n) (L * M) := by
  obtain ⟨C, hC, hu⟩ := hu
  obtain ⟨C', hC', hv⟩ := hv
  refine ⟨(|L| + C) * C' + |M| * C, by positivity, fun n => ?_⟩
  have hp : ρ ^ n ≤ 1 := pow_le_one₀ h0.le h1.le
  have h3 : |u n| ≤ |L| + C := by
    have h4 : |u n| ≤ |u n - L| + |L| := by simpa using abs_add_le (u n - L) L
    nlinarith [hu n]
  calc |u n * v n - L * M| = |u n * (v n - M) + M * (u n - L)| := by congr 1; ring
    _ ≤ |u n| * |v n - M| + |M| * |u n - L| := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ (|L| + C) * (C' * ρ ^ n) + |M| * (C * ρ ^ n) := by
      gcongr
      · exact hv n
      · exact hu n
    _ = _ := by ring

lemma Geo.tendsto {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {u : ℕ → ℝ} {L : ℝ} (hu : Geo ρ u L) :
    Tendsto u atTop (𝓝 L) := by
  obtain ⟨C, _, hu⟩ := hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hu ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).const_mul C

noncomputable def G (r k : ℝ) (N : ℕ) (X : ℤ) : ℝ := ∑ a ∈ Finset.range (N + 1),
  (-1) ^ a * h r k X (2 * a - N) * ((qPoch (r ^ 4) (N - a))⁻¹ * (qPoch (r ^ 4) a)⁻¹)

lemma G_rate {r k : ℝ} (hr : 0 < r) (hr1 : r < 1) (hk : 0 < k) (ε : ℕ) (X : ℤ) {φ C : ℝ}
    (hφ : 0 < φ) (hC : 0 ≤ C) (h1 : ∀ n, (qPoch (r ^ 4) n)⁻¹ ≤ φ)
    (h2 : ∀ n, |(qPoch (r ^ 4) n)⁻¹ - φ| ≤ C * (r ^ 4) ^ n) :
    Geo (r ^ 4) (fun n => (-1) ^ n * G r k (2 * n + ε) X) (φ ^ 2 * A r k ε X) := by
  set q := r ^ 4 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := pow_lt_one₀ hr.le hr1 (by norm_num)
  have hqz : ∀ b : ℤ, q ^ b = r ^ (2 * 2 * b) := fun b => by
    rw [hq, zpow_mul]; norm_cast
  have hqz' : ∀ b : ℤ, q ^ (-b) = r ^ (2 * (-2) * b) := fun b => by
    rw [hqz]; congr 1; ring
  have s1 : Summable fun b : ℤ => h r k X (2 * b - ε) * q ^ b := by
    simp_rw [hqz]; exact h_sum2 hr hr1 hk X 2 ε
  have s2 : Summable fun b : ℤ => h r k X (2 * b - ε) * q ^ (-b) := by
    simp_rw [hqz']; exact h_sum2 hr hr1 hk X (-2) ε
  have s0 : Summable fun b : ℤ => h r k X (2 * b - ε) := by
    simpa using h_sum2 hr hr1 hk X 0 ε
  have hh := fun b : ℤ => h_pos (r := r) (k := k) hr hk X (2 * b - ε)
  set C₁ := φ * C + φ ^ 2 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have sA : Summable fun b : ℤ => (-1 : ℝ) ^ b * h r k X (2 * b - ε) := by
    refine s0.of_norm_bounded fun b => ?_
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Real.norm_eq_abs,
      abs_of_pos (hh b)]
  refine ⟨C₁ * (∑' b : ℤ, (h r k X (2 * b - ε) * q ^ b + h r k X (2 * b - ε) * q ^ (-b))),
    mul_nonneg hC₁0 (tsum_nonneg fun b => by have := hh b; positivity), fun n => ?_⟩
  -- the coefficient extended by zero
  let c : ℤ → ℝ := fun b => if 0 ≤ b + n ∧ b + n ≤ 2 * n + ε then
    (qPoch q (2 * n + ε - (b + n).toNat))⁻¹ * (qPoch q (b + n).toNat)⁻¹ else 0
  let f : ℤ → ℝ := fun b => (-1) ^ b * h r k X (2 * b - ε) * c b
  have hpow1 : ∀ a : ℤ, a ≤ 0 → 1 ≤ q ^ a := fun a ha => one_le_zpow_of_nonpos₀ hq0 hq1.le ha
  have hcb : ∀ b, |c b - φ ^ 2| ≤ C₁ * (q ^ (b + n) + q ^ (n + ε - b)) := by
    intro b
    by_cases hb : 0 ≤ b + n ∧ b + n ≤ 2 * n + ε
    · simp only [c, if_pos hb]
      obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hb.1
      have ha' : a ≤ 2 * n + ε := by omega
      have e1 : q ^ (b + (n : ℤ)) = q ^ a := by rw [ha]; exact zpow_natCast q a
      have e2 : q ^ ((n : ℤ) + ε - b) = q ^ (2 * n + ε - a) := by
        rw [← zpow_natCast]; congr 1; omega
      rw [ha, Int.toNat_natCast] 
      rw [show q ^ ((a : ℕ) : ℤ) = q ^ a from zpow_natCast q a, e2]
      set x := (qPoch q (2 * n + ε - a))⁻¹ with hx
      set y := (qPoch q a)⁻¹ with hy
      have hx0 : 0 ≤ x := (inv_pos.mpr (qPoch_pos hq0 hq1 _)).le
      have k1 : |x - φ| ≤ C * q ^ (2 * n + ε - a) := h2 _
      have k2 : |y - φ| ≤ C * q ^ a := h2 _
      have k3 : x ≤ φ := h1 _
      have p1 : 0 < q ^ a := by positivity
      have p2 : 0 < q ^ (2 * n + ε - a) := by positivity
      calc |x * y - φ ^ 2| = |x * (y - φ) + φ * (x - φ)| := by congr 1; ring
        _ ≤ x * |y - φ| + φ * |x - φ| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_pos hφ]
        _ ≤ φ * (C * q ^ a) + φ * (C * q ^ (2 * n + ε - a)) := by gcongr
        _ ≤ C₁ * (q ^ a + q ^ (2 * n + ε - a)) := by
          rw [hC₁]; nlinarith [mul_pos (pow_pos hφ 2) p1, mul_pos (pow_pos hφ 2) p2]
    · simp only [c, if_neg hb, zero_sub, abs_neg]
      rw [abs_of_pos (by positivity)]
      have p1 : 0 < q ^ (b + (n : ℤ)) := by positivity
      have p2 : 0 < q ^ ((n : ℤ) + ε - b) := by positivity
      have p3 : 1 ≤ q ^ (b + (n : ℤ)) + q ^ ((n : ℤ) + ε - b) := by
        rcases not_and_or.mp hb with h | h
        · linarith [hpow1 (b + n) (by omega)]
        · linarith [hpow1 (n + ε - b) (by omega)]
      have p4 : φ ^ 2 ≤ C₁ := by rw [hC₁]; nlinarith [mul_nonneg hφ.le hC]
      nlinarith [pow_pos hφ 2]
  have hbound : ∀ b, |f b - φ ^ 2 * ((-1) ^ b * h r k X (2 * b - ε))| ≤
      C₁ * q ^ n * (h r k X (2 * b - ε) * q ^ b + h r k X (2 * b - ε) * q ^ (-b)) := by
    intro b
    have e : f b - φ ^ 2 * ((-1) ^ b * h r k X (2 * b - ε)) =
        (-1) ^ b * (h r k X (2 * b - ε) * (c b - φ ^ 2)) := by simp only [f]; ring
    have hs : |(-1 : ℝ) ^ b| = 1 := by rw [abs_zpow]; simp
    rw [e, abs_mul, hs, one_mul, abs_mul, abs_of_pos (hh b)]
    have e1 : q ^ (b + (n : ℤ)) = q ^ n * q ^ b := by
      rw [zpow_add₀ hq0.ne', zpow_natCast]; ring
    have e2 : q ^ ((n : ℤ) + ε - b) ≤ q ^ n * q ^ (-b) := by
      rw [show (n : ℤ) + ε - b = n + (-b) + ε by ring, zpow_add₀ hq0.ne', zpow_add₀ hq0.ne',
        zpow_natCast, zpow_natCast]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0.le hq1.le)
    have h5 := (hcb b).trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_of_eq e1) e2) hC₁0)
    calc _ ≤ h r k X (2 * b - ε) * (C₁ * (q ^ n * q ^ b + q ^ n * q ^ (-b))) :=
          mul_le_mul_of_nonneg_left h5 (hh b).le
      _ = _ := by ring
  have sB := (s1.add s2).mul_left (C₁ * q ^ n)
  have sD : Summable fun b => f b - φ ^ 2 * ((-1) ^ b * h r k X (2 * b - ε)) :=
    sB.of_norm_bounded hbound
  have sf : Summable f := by
    refine (sD.add (sA.mul_left (φ ^ 2))).congr fun b => ?_
    ring
  -- the finite sum is the sum of f
  have hG : (-1) ^ n * G r k (2 * n + ε) X = ∑' b, f b := by
    let emb : ℕ ↪ ℤ := ⟨fun a => (a : ℤ) - n, fun a b hab => by simp only at hab; omega⟩
    have hemb : ∀ a : ℕ, emb a = (a : ℤ) - n := fun _ => rfl
    rw [tsum_eq_sum (s := (Finset.range (2 * n + ε + 1)).map emb), Finset.sum_map, G, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.mem_range.mp ha
      have e0 : emb a + (n : ℤ) = a := by rw [hemb]; ring
      have e1 : c (emb a) = (qPoch q (2 * n + ε - a))⁻¹ * (qPoch q a)⁻¹ := by
        simp only [c, e0, Int.toNat_natCast]
        rw [if_pos (by constructor <;> omega)]
      have e2 : (-1 : ℝ) ^ (emb a) = (-1) ^ n * (-1) ^ a := by
        have : emb a = (n : ℤ) + a + 2 * (-n) := by rw [hemb]; push_cast; ring
        rw [this, zpow_add₀ (by norm_num), zpow_mul, zpow_add₀ (by norm_num)]
        norm_num
      have e3 : 2 * emb a - (ε : ℤ) = 2 * (a : ℤ) - ((2 * n + ε : ℕ) : ℤ) := by
        rw [hemb]; push_cast; ring
      simp only [f]
      rw [e1, e2, e3]; ring
    · intro b hb
      have : ¬ (0 ≤ b + (n : ℤ) ∧ b + (n : ℤ) ≤ 2 * n + ε) := by
        intro hb'
        apply hb
        rw [Finset.mem_map]
        refine ⟨(b + n).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        rw [hemb]; omega
      simp only [f, c, if_neg this, mul_zero]
  have hA : φ ^ 2 * A r k ε X = ∑' b : ℤ, φ ^ 2 * ((-1) ^ b * h r k X (2 * b - ε)) := by
    rw [A, tsum_mul_left]
  simp only []
  rw [hG, hA, ← sf.tsum_sub (sA.mul_left _)]
  refine (norm_tsum_le_tsum_norm (f := fun b => f b - φ ^ 2 * ((-1) ^ b * h r k X (2 * b - ε)))
    sD.norm).trans ?_
  refine (sD.norm.tsum_le_tsum hbound sB).trans (le_of_eq ?_)
  rw [tsum_mul_left]; ring

/-! ### sums with geometric weights -/

noncomputable def S (Q : ℝ) (u : ℕ → ℝ) (L : ℕ) : ℝ := ∑ N ∈ Finset.range L, Q ^ (L - N) * u N

lemma S_succ (Q : ℝ) (u : ℕ → ℝ) (L : ℕ) : S Q u (L + 1) = Q * (S Q u L + u L) := by
  unfold S
  rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun N hN => ?_
    rw [Nat.succ_sub (Finset.mem_range.mp hN).le, pow_succ]; ring
  · simp

lemma S_even (Q : ℝ) (u : ℕ → ℝ) (M : ℕ) : S Q u (2 * M + 2) =
    ∑ n ∈ Finset.range (M + 1), (Q ^ 2) ^ (M - n) * (Q ^ 2 * u (2 * n) + Q * u (2 * n + 1)) := by
  induction M with
  | zero => simp [S, Finset.sum_range_succ]
  | succ M ih =>
    rw [show 2 * (M + 1) + 2 = (2 * M + 2) + 1 + 1 by ring, S_succ, S_succ, ih,
      Finset.sum_range_succ _ (M + 1)]
    have : ∑ n ∈ Finset.range (M + 1), (Q ^ 2) ^ (M + 1 - n) * (Q ^ 2 * u (2 * n) + Q * u (2 * n + 1))
        = Q ^ 2 * ∑ n ∈ Finset.range (M + 1),
          (Q ^ 2) ^ (M - n) * (Q ^ 2 * u (2 * n) + Q * u (2 * n + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), pow_succ]; ring
    rw [this]
    simp only [Nat.sub_self, pow_zero, one_mul, show 2 * (M + 1) = 2 * M + 2 by ring]
    ring

lemma conv {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) {v : ℕ → ℝ} {L : ℝ} (hv : Tendsto v atTop (𝓝 L)) :
    Tendsto (fun M => ∑ n ∈ Finset.range (M + 1), c ^ (M - n) * v n) atTop (𝓝 (L / (1 - c))) := by
  obtain ⟨B, hB⟩ := hv.norm.bddAbove_range
  have hB' : ∀ n, |v n| ≤ B := fun n => hB ⟨n, rfl⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB' 0)
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun M j => if j ∈ Finset.range (M + 1) then c ^ j * v (M - j) else 0)
    (g := fun j => c ^ j * L) (bound := fun j => c ^ j * B)
    ((summable_geometric_of_lt_one hc hc1).mul_right B)
    (fun j => by
      have h1 : Tendsto (fun M => c ^ j * v (M - j)) atTop (𝓝 (c ^ j * L)) :=
        (hv.comp (tendsto_sub_atTop_nat j)).const_mul _
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop j] with M hM
      rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hM))])
    (Eventually.of_forall fun M j => by
      split_ifs
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hc j)]
        exact mul_le_mul_of_nonneg_left (hB' _) (pow_nonneg hc j)
      · rw [norm_zero]; positivity)
  rw [tsum_mul_right, tsum_geometric_of_lt_one hc hc1, inv_mul_eq_div] at h
  refine h.congr fun M => ?_
  rw [tsum_eq_sum (s := Finset.range (M + 1)) (fun j hj => if_neg hj),
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [if_pos (Finset.mem_range.mpr (by omega))]
  congr 2 <;> omega

/-! ### the terms of the kernel -/

noncomputable def uN (r k : ℝ) (X Y : ℤ) (N : ℕ) : ℝ := qPoch (r ^ 4) N * G r k N X * G r k N Y

/-- limits of the terms along N = 2n + ε -/
lemma uN_rate {r k : ℝ} (hr : 0 < r) (hr1 : r < 1) (hk : 0 < k) : ∃ c : ℝ, ∀ (ε : ℕ) (X Y : ℤ),
    Geo (r ^ 4) (fun n => uN r k X Y (2 * n + ε)) (c * (A r k ε X * A r k ε Y)) := by
  have hq0 : 0 < r ^ 4 := by positivity
  have hq1 : r ^ 4 < 1 := pow_lt_one₀ hr.le hr1 (by norm_num)
  obtain ⟨φ, C, hφ, hC, h1, h2, h3⟩ := qPoch_rate hq0 hq1
  refine ⟨φ⁻¹ * φ ^ 2 * φ ^ 2, fun ε X Y => ?_⟩
  have g0 : Geo (r ^ 4) (fun n => qPoch (r ^ 4) (2 * n + ε)) φ⁻¹ := by
    refine ⟨C, hC, fun n => (h3 _).trans ?_⟩
    have : (r ^ 4) ^ (2 * n + ε) ≤ (r ^ 4) ^ n := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    gcongr
  have g := (g0.mul hq0 hq1 (G_rate hr hr1 hk ε X hφ hC h1 h2)).mul hq0 hq1
    (G_rate hr hr1 hk ε Y hφ hC h1 h2)
  obtain ⟨K, hK, g⟩ := g
  refine ⟨K, hK, fun n => ?_⟩
  refine le_trans (le_of_eq ?_) (g n)
  congr 1
  have hs : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  simp only [uN]
  linear_combination (-(qPoch (r ^ 4) (2 * n + ε) * G r k (2 * n + ε) X * G r k (2 * n + ε) Y)) * hs

lemma F_eq {r k : ℝ} (hr : 0 < r) (hr1 : r < 1) (hk : 0 < k) (hne : ∀ m : ℤ, k ≠ (r ^ 2) ^ m)
    (N : ℕ) (X : ℤ) : F (r ^ 4) k N X =
      √(1 + k⁻¹ ^ 2 * (r ^ 4) ^ (-X)) * ((1 / theta (r ^ 2) k) * (-1) ^ (X + 1 - N) * G r k N X) := by
  have hsq : √(r ^ 4) = r ^ 2 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hrp : ∀ x : ℝ, (r ^ 4) ^ x = r ^ (4 * x) := fun x => by
    rw [Real.rpow_mul hr.le]; norm_cast
  unfold F G
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have e1 : (r ^ 4) ^ (((N : ℝ) - 2 * a) / 4) = r ^ (-(2 * (a : ℤ) - N)) := by
    rw [hrp, ← Real.rpow_intCast]; congr 1; push_cast; ring
  have e2 : (r ^ 4) ^ (((X : ℝ) + 2 * a - N + 1) / 2) = (r ^ 2) ^ (X + 1 + (2 * (a : ℤ) - N)) := by
    rw [hrp, ← zpow_natCast r 2, ← zpow_mul, ← Real.rpow_intCast]; congr 1; push_cast; ring
  have e3 : (-1 : ℝ) ^ (X + 1 + (2 * (a : ℤ) - N)) = (-1) ^ (X + 1 - N) := by
    rw [show X + 1 + (2 * (a : ℤ) - N) = X + 1 - N + 2 * a by ring, zpow_add₀ (by norm_num), zpow_mul]
    norm_num
  rw [hsq, e1, e2, theta_grid hr hr1 hk hne, e3, h]
  rw [div_eq_mul_inv ((-1 : ℝ) ^ a * _), mul_inv]
  ring

/-- the constant in front -/
noncomputable def D (r k : ℝ) (s t : ℤ) : ℝ :=
  (-1) ^ (s + t) * (k⁻¹ * (r ^ 2) ^ (t - 2)) /
    (qInf (r ^ 4) (r ^ 4) * k ^ 2 * theta (r ^ 4) (-k⁻¹ ^ 2))

lemma pref {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (s t : ℤ) :
    √(k ^ 2 * (r ^ 4) ^ (1 - s) / ((1 + k ^ 2 * (r ^ 4) ^ (2 - t)) * (1 + k ^ 2 * (r ^ 4) ^ (1 - s)))) *
      √(1 + k⁻¹ ^ 2 * (r ^ 4) ^ (-(1 - s))) * √(1 + k⁻¹ ^ 2 * (r ^ 4) ^ (-(2 - t))) =
      k⁻¹ * (r ^ 2) ^ (t - 2) := by
  have e : (k⁻¹ * (r ^ 2) ^ (t - 2)) ^ 2 = k⁻¹ ^ 2 * ((r ^ 4) ^ (2 - t))⁻¹ := by
    rw [mul_pow, ← zpow_neg, show -(2 - t) = t - 2 by ring]
    congr 1
    rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring, mul_zpow, sq ((r ^ 2) ^ (t - 2))]
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), e, zpow_neg, zpow_neg]
  have h1 : 0 < (r ^ 4) ^ (1 - s) := by positivity
  have h2 : 0 < (r ^ 4) ^ (2 - t) := by positivity
  generalize (r ^ 4) ^ (1 - s) = x at *
  generalize (r ^ 4) ^ (2 - t) = y at *
  field_simp
  ring

lemma partial_eq {r k : ℝ} (hr : 0 < r) (hr1 : r < 1) (hk : 0 < k) (hne : ∀ m : ℤ, k ≠ (r ^ 2) ^ m)
    (hth : theta (r ^ 2) k ≠ 0) (s t : ℤ) (d : ℕ) (hd : s = t + d) (L : ℕ) :
    partialKernel (r ^ 4) k s t L = D r k s t * S (r ^ (2 * d)) (uN r k (1 - s) (2 - t)) L := by
  have hsq : √(r ^ 4) = r ^ 2 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hrp : ∀ x : ℝ, (r ^ 4) ^ x = r ^ (4 * x) := fun x => by
    rw [Real.rpow_mul hr.le]; norm_cast
  have hQ : 0 < r ^ (2 * d) := by positivity
  unfold partialKernel S
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun N hN => ?_
  have hN' := (Finset.mem_range.mp hN).le
  have e1 : (r ^ 4) ^ ((L : ℝ) * ((s : ℝ) - t) / 2) = (r ^ (2 * d)) ^ L := by
    rw [hrp, ← pow_mul, ← Real.rpow_natCast]; congr 1; rw [hd]; push_cast; ring
  have e2 : (r ^ 4) ^ ((N : ℝ) / 2) = r ^ (2 * N) := by
    rw [hrp, ← Real.rpow_natCast]; congr 1; push_cast; ring
  have e3 : (-r ^ (2 * N)) ^ (t - 1 - s) * r ^ (2 * N) =
      (-1) ^ (t - 1 - s) * ((r ^ (2 * d)) ^ N)⁻¹ := by
    rw [neg_eq_neg_one_mul, mul_zpow, mul_assoc]
    congr 1
    rw [← zpow_add_one₀ (by positivity), hd, show t - 1 - (t + (d : ℤ)) + 1 = -(d : ℤ) by ring,
      zpow_neg, zpow_natCast, ← pow_mul, ← pow_mul]
    congr 2; ring
  have e4 : (r ^ (2 * d)) ^ L = (r ^ (2 * d)) ^ (L - N) * (r ^ (2 * d)) ^ N := by
    rw [← pow_add, Nat.sub_add_cancel hN']
  have e5 : (-1 : ℝ) ^ (t - s) * (-1) ^ (t - 1 - s) * ((-1) ^ (1 - s + 1 - (N : ℤ)) *
      (-1) ^ (2 - t + 1 - (N : ℤ))) = (-1) ^ (s + t) := by
    rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num),
      show t - s + (t - 1 - s) + (1 - s + 1 - (N : ℤ) + (2 - t + 1 - N)) =
        s + t + 2 * (2 - 2 * s - N) by ring, zpow_add₀ (by norm_num), zpow_mul]
    norm_num
  rw [F_eq hr hr1 hk hne, F_eq hr hr1 hk hne, normSq, hsq, e1, e2, D, uN, ← pref hr hk s t, ← e5, e4]
  have hP := (qPoch_pos (q := r ^ 4) (by positivity) (pow_lt_one₀ hr.le hr1 (by norm_num)) N).ne'
  have hQN : (r ^ (2 * d)) ^ N ≠ 0 := by positivity
  set Z := qInf (r ^ 4) (r ^ 4) * k ^ 2 * theta (r ^ 4) (-k⁻¹ ^ 2)
  rw [show ∀ a b c x y z w : ℝ, a * b * c * (x * y * z / w) =
    a * b * c * (x * y * z * w⁻¹) from fun _ _ _ _ _ _ _ => by rw [div_eq_mul_inv]]
  have e6 : (Z / (r ^ (2 * N) * qPoch (r ^ 4) N * theta (r ^ 2) k ^ 2))⁻¹ =
      r ^ (2 * N) * (qPoch (r ^ 4) N * theta (r ^ 2) k ^ 2 * Z⁻¹) := by
    rw [inv_div, div_eq_mul_inv]; ring
  rw [e6]
  set a1 := √(k ^ 2 * (r ^ 4) ^ (1 - s) / ((1 + k ^ 2 * (r ^ 4) ^ (2 - t)) * (1 + k ^ 2 * (r ^ 4) ^ (1 - s))))
  set a2 := √(1 + k⁻¹ ^ 2 * (r ^ 4) ^ (-(1 - s)))
  set a3 := √(1 + k⁻¹ ^ 2 * (r ^ 4) ^ (-(2 - t)))
  have e7 : (1 / theta (r ^ 2) k) ^ 2 * theta (r ^ 2) k ^ 2 = 1 := by field_simp
  have e8 : (r ^ (2 * d)) ^ N * ((r ^ (2 * d)) ^ N)⁻¹ = 1 := mul_inv_cancel₀ hQN
  generalize (r ^ (2 * d)) ^ N = qN at *
  generalize ((qN)⁻¹ : ℝ) = qNi at *
  generalize (r ^ (2 * d)) ^ (L - N) = qL at *
  generalize 1 / theta (r ^ 2) k = th at *
  generalize theta (r ^ 2) k = th' at *
  generalize (-1 : ℝ) ^ (1 - s + 1 - (N : ℤ)) = s1 at *
  generalize (-1 : ℝ) ^ (2 - t + 1 - (N : ℤ)) = s2 at *
  generalize (-1 : ℝ) ^ (t - s) = s3 at *
  generalize (-1 : ℝ) ^ (t - 1 - s) = s4 at *
  generalize (-r ^ (2 * N)) ^ (t - 1 - s) = pw at *
  generalize r ^ (2 * N) = rN at *
  generalize qPoch (r ^ 4) N = qP at *
  generalize G r k N (1 - s) = g1
  generalize G r k N (2 - t) = g2
  rw [div_eq_mul_inv]
  generalize Z⁻¹ = Zi
  calc _ = (qL * s3 * a1 * a2 * a3 * s1 * s2 * g1 * g2 * qP * Zi) * (qN * (pw * rN)) *
        (th ^ 2 * th' ^ 2) := by ring
    _ = (qL * s3 * a1 * a2 * a3 * s1 * s2 * g1 * g2 * qP * Zi) * s4 * (qN * qNi) := by
      rw [e7, e3]; ring
    _ = _ := by rw [e8]; ring

/-- the limits -/
noncomputable def Kf (r k c : ℝ) (s t : ℤ) : ℝ :=
  if t < s then
    D r k s t * ((r ^ 2) ^ (s - t) * (r ^ 2) ^ (s - t) * (c * (A r k 0 (1 - s) * A r k 0 (2 - t))) +
      (r ^ 2) ^ (s - t) * (c * (A r k 1 (1 - s) * A r k 1 (2 - t)))) /
      (1 - (r ^ 2) ^ (s - t) * (r ^ 2) ^ (s - t))
  else D r k s t * ∑' n, (uN r k (1 - s) (2 - t) (2 * n) + uN r k (1 - s) (2 - t) (2 * n + 1))

lemma D_succ {r k : ℝ} (hr : 0 < r) (s t : ℤ) : D r k (s + 1) (t + 1) = r ^ 2 * D r k s t := by
  unfold D
  rw [show s + 1 + (t + 1) = s + t + 2 by ring, show t + 1 - 2 = t - 2 + 1 by ring,
    zpow_add₀ (by norm_num), zpow_add_one₀ (by positivity)]
  norm_num
  ring

end Barcode

open Barcode Filter Topology OMA.S_arxiv_2507_22011_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22011_c2.main := by
  intro q k hq hq1 hk hne
  obtain ⟨r, hr, hr1, rfl⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ^ 4 = q := by
    refine ⟨√(√q), by positivity, ?_, ?_⟩
    · rw [Real.sqrt_lt' one_pos, Real.sqrt_lt' (by norm_num)]; simpa using hq1
    · rw [show (√(√q)) ^ 4 = ((√(√q)) ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity),
        Real.sq_sqrt hq.le]
  have hsq : √(r ^ 4) = r ^ 2 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  rw [hsq] at hne
  have hp0 : 0 < r ^ 2 := by positivity
  have hp1 : r ^ 2 < 1 := pow_lt_one₀ hr.le hr1 (by norm_num)
  have hq0 : 0 < r ^ 4 := by positivity
  have hth : theta (r ^ 2) k ≠ 0 := by
    have aux : ∀ z : ℝ, (∀ j : ℕ, 1 - z * (r ^ 2) ^ j ≠ 0) → qInf z (r ^ 2) ≠ 0 := by
      intro z hz
      have := tprod_one_add_ne_zero_of_summable (f := fun j : ℕ => -(z * (r ^ 2) ^ j))
        (fun j => by rw [← sub_eq_add_neg]; exact hz j) (by
          simp_rw [norm_neg, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hr]
          exact (summable_geometric_of_lt_one hp0.le hp1).mul_left _)
      simpa [qInf, sub_eq_add_neg] using this
    refine mul_ne_zero (aux k fun j h => hne (-j) ?_) (aux _ fun j h => hne (j + 1) ?_)
    · rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left (by linarith)
    · have h1 : r ^ 2 / k * (r ^ 2) ^ j = 1 := by linarith
      rw [zpow_add_one₀ hp0.ne', zpow_natCast]
      field_simp at h1
      linarith
  obtain ⟨c, hc⟩ := uN_rate hr hr1 hk
  have lim0 : ∀ X Y, Geo (r ^ 4) (fun n => uN r k X Y (2 * n)) (c * (A r k 0 X * A r k 0 Y)) :=
    fun X Y => by simpa using hc 0 X Y
  have lim1 : ∀ X Y, Geo (r ^ 4) (fun n => uN r k X Y (2 * n + 1)) (c * (A r k 1 X * A r k 1 Y)) :=
    fun X Y => by simpa using hc 1 X Y
  refine ⟨Kf r k c, fun s t => ((r ^ 2) ^ (s - t))⁻¹ * Kf r k c s t -
    D r k s t * (c * (A r k 1 (1 - s) * A r k 1 (2 - t))), fun s t hst => ?_, fun s t hst => ?_⟩
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hst)
    have hd' : s = t + d := by omega
    have hQ : (r ^ 2) ^ (s - t) = r ^ (2 * d) := by rw [hd, zpow_natCast, pow_mul]
    have hQ0 : 0 < r ^ (2 * d) := by positivity
    have l0 := lim0 (1 - s) (2 - t)
    have l1 := lim1 (1 - s) (2 - t)
    have t1 := l1.tendsto hq0 hq1
    have main : Tendsto (fun M : ℕ => partialKernel (r ^ 4) k s t (2 * M + 2)) atTop
        (𝓝 (Kf r k c s t)) := by
      simp_rw [partial_eq hr hr1 hk hne hth s t d hd', S_even]
      by_cases hlt : t < s
      · have hd0 : d ≠ 0 := by omega
        have hQ1 : r ^ (2 * d) < 1 := pow_lt_one₀ hr.le hr1 (by omega)
        have t0 := l0.tendsto hq0 hq1
        have hc2 : (r ^ (2 * d)) ^ 2 < 1 := pow_lt_one₀ hQ0.le hQ1 (by norm_num)
        have h1 := conv (sq_nonneg (r ^ (2 * d))) hc2
          ((t0.const_mul ((r ^ (2 * d)) ^ 2)).add (t1.const_mul (r ^ (2 * d))))
        refine (h1.const_mul (D r k s t)).trans (le_of_eq ?_)
        rw [Kf, if_pos hlt, hQ, mul_div_assoc, sq]
      · have hd0 : d = 0 := by omega
        subst hd0
        have hs : s = t := by omega
        subst hs
        rw [Kf, if_neg hlt]
        refine Tendsto.const_mul _ ?_
        have hz : c * (A r k 0 (1 - s) * A r k 0 (2 - s)) + c * (A r k 1 (1 - s) * A r k 1 (2 - s)) = 0 := by
          rw [show 2 - s = 1 - s + 1 by ring, A_zero hr, A_one hr]; ring
        obtain ⟨C, hC, g0⟩ := l0
        obtain ⟨C', hC', g1⟩ := l1
        have hsum : Summable fun n => uN r k (1 - s) (2 - s) (2 * n) + uN r k (1 - s) (2 - s) (2 * n + 1) := by
          refine ((summable_geometric_of_lt_one hq0.le hq1).mul_left (C + C')).of_norm_bounded fun n => ?_
          have : uN r k (1 - s) (2 - s) (2 * n) + uN r k (1 - s) (2 - s) (2 * n + 1) =
              (uN r k (1 - s) (2 - s) (2 * n) - c * (A r k 0 (1 - s) * A r k 0 (2 - s))) +
              (uN r k (1 - s) (2 - s) (2 * n + 1) - c * (A r k 1 (1 - s) * A r k 1 (2 - s))) := by
            linear_combination hz
          rw [this, Real.norm_eq_abs]
          refine (abs_add_le _ _).trans ?_
          rw [add_mul]; exact add_le_add (g0 n) (g1 n)
        have := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
        refine this.congr fun M => ?_
        simp
    refine ⟨main, ?_⟩
    have h2 := (main.const_mul ((r ^ 2) ^ (s - t))⁻¹).sub (t1.const_mul (D r k s t))
    refine h2.congr fun M => ?_
    rw [partial_eq hr hr1 hk hne hth s t d hd', partial_eq hr hr1 hk hne hth s t d hd',
      show 2 * M + 2 = 2 * M + 1 + 1 by ring, S_succ, hQ]
    field_simp
    ring
  · have shift : ∀ s t : ℤ, t < s → ((r ^ 2) ^ (s - t))⁻¹ * Kf r k c s t -
        D r k s t * (c * (A r k 1 (1 - s) * A r k 1 (2 - t))) = Kf r k c (s + 1) (t + 1) := by
      intro s t hst
      rw [Kf, Kf, if_pos hst, if_pos (by omega), D_succ hr,
        show s + 1 - (t + 1) = s - t by ring]
      have e1 := A_zero (k := k) hr (1 - (s + 1))
      have e2 := A_zero (k := k) hr (2 - (t + 1))
      have e3 := A_one (k := k) hr (1 - (s + 1))
      have e4 := A_one (k := k) hr (2 - (t + 1))
      rw [show 1 - (s + 1) + 1 = 1 - s by ring] at e1 e3
      rw [show 2 - (t + 1) + 1 = 2 - t by ring] at e2 e4
      rw [e1, e2, e3, e4]
      have hQ0 : 0 < (r ^ 2) ^ (s - t) := by positivity
      have hQ1 : (r ^ 2) ^ (s - t) < 1 := by
        obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hst.le)
        rw [hd, zpow_natCast]
        exact pow_lt_one₀ hp0.le hp1 (by omega)
      have hQ2 : 1 - (r ^ 2) ^ (s - t) * (r ^ 2) ^ (s - t) ≠ 0 := by
        have : (r ^ 2) ^ (s - t) * (r ^ 2) ^ (s - t) < 1 := by nlinarith
        linarith [this] |> fun h : 0 < 1 - (r ^ 2) ^ (s - t) * (r ^ 2) ^ (s - t) => h.ne'
      generalize (r ^ 2) ^ (s - t) = Q at *
      have hQ0' := hQ0.ne'
      have hQ3 : 1 - Q ^ 2 ≠ 0 := by rw [sq]; exact hQ2
      field_simp
      ring
    refine ⟨shift s t hst, ?_⟩
    have two : ∀ X, A r k 0 (X + 2) = -r ^ 2 * A r k 0 X ∧ A r k 1 (X + 2) = -r ^ 2 * A r k 1 X := by
      intro X
      constructor
      · rw [show X + 2 = X + 1 + 1 by ring, A_zero hr, A_one hr]; ring
      · rw [show X + 2 = X + 1 + 1 by ring, A_one hr, A_zero hr]; ring
    have e1 := two (1 - (s + 2))
    have e2 := two (2 - (t + 2))
    rw [show 1 - (s + 2) + 2 = 1 - s by ring] at e1
    rw [show 2 - (t + 2) + 2 = 2 - t by ring] at e2
    rw [Kf, Kf, if_pos hst, if_pos (by omega), show s + 2 - (t + 2) = s - t by ring,
      show s + 2 = s + 1 + 1 by ring, show t + 2 = t + 1 + 1 by ring, D_succ hr, D_succ hr,
      show s + 1 + 1 = s + 2 by ring, show t + 1 + 1 = t + 2 by ring, e1.1, e1.2, e2.1, e2.2]
    ring
