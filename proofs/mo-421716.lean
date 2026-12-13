import OMAStatements.S_mo_421716
import Mathlib
-- Credit: @pankajarm

namespace X209w3A

abbrev Mt (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

theorem part1 (m : ℕ) (R₀ R₁ R₂ R₃ A₀ A₁ A₂ A₃ A₄ : Mt m) :
      ((2 : ℝ) • A₀ = 0 ∧
       (3 : ℝ) • A₁ + A₀ * A₀ + R₀ = 0 ∧
       (4 : ℝ) • A₂ + (A₀ * A₁ + A₁ * A₀) + R₁ = 0 ∧
       (5 : ℝ) • A₃ + (A₀ * A₂ + A₁ * A₁ + A₂ * A₀) + (1 / 2 : ℝ) • R₂ = 0 ∧
       (6 : ℝ) • A₄ + (A₀ * A₃ + A₁ * A₂ + A₂ * A₁ + A₃ * A₀) + (1 / 6 : ℝ) • R₃ = 0) ↔
      (A₀ = 0 ∧
       A₁ = -(1 / 3 : ℝ) • R₀ ∧
       A₂ = -(1 / 4 : ℝ) • R₁ ∧
       A₃ = -(1 / 10 : ℝ) • R₂ - (1 / 45 : ℝ) • (R₀ * R₀) ∧
       A₄ = -(1 / 36 : ℝ) • R₃ - (1 / 72 : ℝ) • (R₀ * R₁ + R₁ * R₀)) := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    have e0 : A₀ = 0 := by
      have : A₀ = (1/2 : ℝ) • ((2 : ℝ) • A₀) := by module
      rw [this, h0, smul_zero]
    subst e0
    simp only [zero_mul, mul_zero, add_zero, zero_add] at h1 h2 h3 h4
    have e1 : A₁ = -(1 / 3 : ℝ) • R₀ := by
      linear_combination (norm := module) (1/3 : ℝ) • h1
    have e2 : A₂ = -(1 / 4 : ℝ) • R₁ := by
      linear_combination (norm := module) (1/4 : ℝ) • h2
    subst e1 e2
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul] at h3 h4
    have e3 : A₃ = -(1 / 10 : ℝ) • R₂ - (1 / 45 : ℝ) • (R₀ * R₀) := by
      linear_combination (norm := module) (1/5 : ℝ) • h3
    subst e3
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    linear_combination (norm := module) (1/6 : ℝ) • h4
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_sub,
      zero_mul, mul_zero, smul_zero]
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩ <;> module

/-- recursion helper -/
noncomputable def seqA (m : ℕ) (c : ℕ → Mt m) : ℕ → ℕ → Mt m
  | 0 => fun _ => 0
  | k + 1 => fun i => if i ≤ k then seqA m c k i else
      -(1 / ((k + 3 : ℕ) : ℝ)) • ((∑ j ∈ Finset.range (k + 1), seqA m c k j * seqA m c k (k - j)) + c k)

theorem seqA_stable (m : ℕ) (c : ℕ → Mt m) (i k : ℕ) (h : i ≤ k) :
    ∀ d, seqA m c (k + d) i = seqA m c k i := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← ih, ← add_assoc, seqA]
    dsimp only
    rw [if_pos (by omega)]

theorem seqA_stable' (m : ℕ) (c : ℕ → Mt m) (i k k' : ℕ) (h : i ≤ k) (h' : k ≤ k') :
    seqA m c k' i = seqA m c k i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h'
  exact seqA_stable m c i k h d

theorem key3 (m : ℕ) (c : ℕ → Mt m) (A : ℕ → Mt m) (k : ℕ) :
    ((k + 3 : ℕ) : ℝ) • A (k + 1) +
          (∑ j ∈ Finset.range (k + 1), A j * A (k - j)) + c k = 0 ↔
          A (k + 1) = -(1 / ((k + 3 : ℕ) : ℝ)) • ((∑ j ∈ Finset.range (k + 1), A j * A (k - j)) + c k) := by
  have hk : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have h' : ((k + 3 : ℕ) : ℝ) • A (k + 1) = -((∑ j ∈ Finset.range (k + 1), A j * A (k - j)) + c k) := by
      linear_combination (norm := module) h
    have e : A (k + 1) = (1 / ((k + 3 : ℕ) : ℝ)) • (((k + 3 : ℕ) : ℝ) • A (k + 1)) := by
      rw [smul_smul, one_div, inv_mul_cancel₀ hk, one_smul]
    rw [e, h', smul_neg, neg_smul]
  · intro h
    rw [h, smul_smul]
    field_simp
    module

theorem seqA_spec (m : ℕ) (c : ℕ → Mt m) (k : ℕ) :
    ((k + 3 : ℕ) : ℝ) • seqA m c (k + 1) (k + 1) +
          (∑ j ∈ Finset.range (k + 1), seqA m c j j * seqA m c (k - j) (k - j)) + c k = 0 := by
  refine (key3 m c (fun i => seqA m c i i) k).2 ?_
  show seqA m c (k+1) (k+1) = _
  rw [seqA]
  dsimp only
  rw [if_neg (by omega)]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [seqA_stable' m c j j k (le_refl _) (by omega),
    seqA_stable' m c (k - j) (k - j) k (le_refl _) (by omega)]

theorem part3 (m : ℕ) (c : ℕ → Mt m) :
      ∃! A : ℕ → Mt m,
        A 0 = 0 ∧
        ∀ k : ℕ, ((k + 3 : ℕ) : ℝ) • A (k + 1) +
          (∑ j ∈ Finset.range (k + 1), A j * A (k - j)) + c k = 0 := by
  refine ⟨fun i => seqA m c i i, ⟨rfl, seqA_spec m c⟩, ?_⟩
  rintro B ⟨hB0, hB⟩
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | k
    · rw [hB0]; rfl
    · rw [(key3 m c B k).1 (hB k), (key3 m c (fun i => seqA m c i i) k).1 (seqA_spec m c k)]
      congr 2
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [ih j (by omega), ih (k - j) (by omega)]



theorem scalar_deriv (a b c d r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ => t⁻¹ * a - 1 / 3 * (t * b) - 1 / 4 * (t ^ 2 * c) - t ^ 3 * d)
      (-(r ^ 2)⁻¹ * a - 1 / 3 * b - 1 / 2 * (r * c) - 3 * r ^ 2 * d) r := by
  have h1 := (hasDerivAt_inv hr).mul_const a
  have h2 := ((hasDerivAt_id' r).mul_const b).const_mul (1 / 3 : ℝ)
  have h3 := ((hasDerivAt_pow 2 r).mul_const c).const_mul (1 / 4 : ℝ)
  have h4 := (hasDerivAt_pow 3 r).mul_const d
  have h := ((h1.sub h2).sub h3).sub h4
  have e : -(r ^ 2)⁻¹ * a - 1 / 3 * b - 1 / 2 * (r * c) - 3 * r ^ 2 * d =
      -(r ^ 2)⁻¹ * a - 1 / 3 * (1 * b) - 1 / 4 * ((2 : ℕ) * r ^ (2 - 1) * c) - (3 : ℕ) * r ^ (3 - 1) * d := by
    norm_num; ring
  rw [e]; exact h

theorem part2 (m : ℕ) (R₀ R₁ R₂ : Mt m) :
      let S₃ : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r =>
        r⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) - (1 / 3 : ℝ) • (r • R₀) -
          (1 / 4 : ℝ) • (r ^ 2 • R₁) -
          r ^ 3 • ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀))
      let S₃' : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r =>
        -(r ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) - (1 / 3 : ℝ) • R₀ -
          (1 / 2 : ℝ) • (r • R₁) -
          (3 * r ^ 2) • ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀))
      let Rtrunc : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r =>
        R₀ + r • R₁ + (1 / 2 : ℝ) • (r ^ 2 • R₂)
      ∀ (r : ℝ), r ≠ 0 →
        (∀ i j : Fin m, HasDerivAt (fun t : ℝ => S₃ t i j) (S₃' r i j) r) ∧
        S₃' r + S₃ r * S₃ r + Rtrunc r =
          r ^ 3 •
            ((1 / 12 : ℝ) • (R₀ * R₁ + R₁ * R₀) +
             r • ((1 / 16 : ℝ) • (R₁ * R₁) +
               (1 / 3 : ℝ) • (R₀ * ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)) +
                 ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)) * R₀)) +
             r ^ 2 • ((1 / 4 : ℝ) • (R₁ * ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)) +
               ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)) * R₁)) +
             r ^ 3 • (((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)) *
               ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)))) := by
  intro S₃ S₃' Rtrunc r hr
  constructor
  · intro i j
    have := scalar_deriv ((1 : Mt m) i j) (R₀ i j) (R₁ i j)
      (((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)) i j) r hr
    convert this using 1
    · funext t
      simp only [S₃, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    · simp only [S₃', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, neg_mul]
  · simp only [S₃, S₃', Rtrunc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_add, smul_sub, one_mul, mul_one, mul_assoc]
    match_scalars <;> field_simp <;> ring


open Complex Finset in
theorem ccos_bound6 {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)‖ ≤ ‖x‖ ^ 6 :=
  calc
    ‖cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)‖ =
        ‖(exp (-x * I) - ∑ m ∈ range 6, (-x * I) ^ m / m.factorial) / 2 +
         (exp (x * I) - ∑ m ∈ range 6, (x * I) ^ m / m.factorial) / 2‖ := by
      simp [cos, field, Finset.sum_range_succ, Nat.factorial]
      grind [I_sq, two_ne_zero]
    _ ≤ ‖exp (-x * I) - ∑ m ∈ range 6, (-x * I) ^ m / m.factorial‖ / 2 +
        ‖exp (x * I) - ∑ m ∈ range 6, (x * I) ^ m / m.factorial‖ / 2 := by
      grw [norm_add_le]
      simp
    _ ≤ ‖-x * I‖ ^ 6 * (Nat.succ 6 * (Nat.factorial 6 * (6 : ℕ) : ℝ)⁻¹) / 2 +
        ‖x * I‖ ^ 6 * (Nat.succ 6 * (Nat.factorial 6 * (6 : ℕ) : ℝ)⁻¹) / 2 := by
      grw [exp_bound (by simpa) (by simp), exp_bound (by simpa) (by simp)]
    _ ≤ ‖x‖ ^ 6 := by
      norm_num
      nlinarith [pow_nonneg (norm_nonneg x) 6]

open Complex Finset in
theorem csin_bound6 {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)‖ ≤ ‖x‖ ^ 6 :=
  calc
    ‖sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)‖ =
        ‖(exp (-x * I) - ∑ m ∈ range 6, (-x * I) ^ m / m.factorial) * I / 2 -
         (exp (x * I) - ∑ m ∈ range 6, (x * I) ^ m / m.factorial) * I / 2‖ := by
      simp [sin, field, Finset.sum_range_succ, Nat.factorial]
      grind [I_sq, two_ne_zero]
    _ ≤ ‖exp (-x * I) - ∑ m ∈ range 6, (-x * I) ^ m / m.factorial‖ / 2 +
        ‖exp (x * I) - ∑ m ∈ range 6, (x * I) ^ m / m.factorial‖ / 2 := by
      grw [norm_sub_le]
      simp
    _ ≤ ‖-x * I‖ ^ 6 * (Nat.succ 6 * (Nat.factorial 6 * (6 : ℕ) : ℝ)⁻¹) / 2 +
        ‖x * I‖ ^ 6 * (Nat.succ 6 * (Nat.factorial 6 * (6 : ℕ) : ℝ)⁻¹) / 2 := by
      grw [exp_bound (by simpa) (by simp), exp_bound (by simpa) (by simp)]
    _ ≤ ‖x‖ ^ 6 := by
      norm_num
      nlinarith [pow_nonneg (norm_nonneg x) 6]

open Complex in
theorem rcos_bound6 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ |x| ^ 6 := by
  simpa [← ofReal_cos, ← Real.norm_eq_abs, ← norm_real] using ccos_bound6 (x := x) (by simpa)

open Complex in
theorem rsin_bound6 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 6 := by
  simpa [← ofReal_sin, ← Real.norm_eq_abs, ← norm_real] using csin_bound6 (x := x) (by simpa)

open Finset in
theorem rexp_bound6 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)| ≤ |x| ^ 6 / 2 := by
  have h := Real.exp_bound hx (n := 6) (by norm_num)
  have e : ∑ m ∈ range 6, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [e] at h
  refine h.trans ?_
  norm_num
  nlinarith [pow_nonneg (abs_nonneg x) 6]

theorem rcosh_bound6 {x : ℝ} (hx : |x| ≤ 1) :
    |(Real.exp x + Real.exp (-x)) / 2 - (1 + x ^ 2 / 2 + x ^ 4 / 24)| ≤ |x| ^ 6 := by
  have h1 := rexp_bound6 hx
  have h2 := rexp_bound6 (x := -x) (by rwa [abs_neg])
  rw [abs_neg] at h2
  have e : (Real.exp x + Real.exp (-x)) / 2 - (1 + x ^ 2 / 2 + x ^ 4 / 24) =
      ((Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)) +
       (Real.exp (-x) - (1 + -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 6 + (-x) ^ 4 / 24 + (-x) ^ 5 / 120))) / 2 := by
    ring
  rw [e, abs_div, abs_two]
  have := abs_add_le (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120))
    (Real.exp (-x) - (1 + -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 6 + (-x) ^ 4 / 24 + (-x) ^ 5 / 120))
  have := pow_nonneg (abs_nonneg x) 6
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith

theorem rsinh_bound6 {x : ℝ} (hx : |x| ≤ 1) :
    |(Real.exp x - Real.exp (-x)) / 2 - (x + x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 6 := by
  have h1 := rexp_bound6 hx
  have h2 := rexp_bound6 (x := -x) (by rwa [abs_neg])
  rw [abs_neg] at h2
  have e : (Real.exp x - Real.exp (-x)) / 2 - (x + x ^ 3 / 6 + x ^ 5 / 120) =
      ((Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)) -
       (Real.exp (-x) - (1 + -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 6 + (-x) ^ 4 / 24 + (-x) ^ 5 / 120))) / 2 := by
    ring
  rw [e, abs_div, abs_two]
  have := abs_sub (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120))
    (Real.exp (-x) - (1 + -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 6 + (-x) ^ 4 / 24 + (-x) ^ 5 / 120))
  have := pow_nonneg (abs_nonneg x) 6
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith


open Filter Topology in
theorem gen_limit (σ : ℝ) (hσ : σ ^ 2 = 1) (C S : ℝ → ℝ)
    (hC : ∀ x, |x| ≤ 1 → |C x - (1 + σ * x ^ 2 / 2 + x ^ 4 / 24)| ≤ |x| ^ 6)
    (hS : ∀ x, |x| ≤ 1 → |S x - (x + σ * x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 6) :
    Tendsto (fun x => (x * C x - S x - σ * x ^ 2 * S x / 3) / x ^ 5) (𝓝[≠] 0) (𝓝 (-(1 / 45))) ∧
    Tendsto (fun x => S x / x) (𝓝[≠] 0) (𝓝 1) := by
  have hσa : |σ| = 1 := by
    have h1 := sq_abs σ
    have h2 := abs_nonneg σ
    nlinarith
  have hev : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ≠ 0 ∧ |x| ≤ 1 := by
    have h1 : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ≠ 0 := self_mem_nhdsWithin
    have h2 : ∀ᶠ x in 𝓝[≠] (0 : ℝ), |x| ≤ 1 := by
      apply nhdsWithin_le_nhds
      have : Metric.closedBall (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds 0 one_pos
      filter_upwards [this] with x hx
      simpa [Metric.mem_closedBall, Real.dist_eq] using hx
    exact h1.and h2
  have habs : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ))
    exact this.mono_left nhdsWithin_le_nhds
  constructor
  · rw [← tendsto_sub_nhds_zero_iff]
    apply squeeze_zero_norm' (a := fun x => 5 * |x|)
    · filter_upwards [hev] with x ⟨hx0, hx1⟩
      have hxp : 0 < |x| := abs_pos.mpr hx0
      set eC := C x - (1 + σ * x ^ 2 / 2 + x ^ 4 / 24) with heC
      set eS := S x - (x + σ * x ^ 3 / 6 + x ^ 5 / 120) with heS
      have hC' := hC x hx1
      have hS' := hS x hx1
      have e : (x * C x - S x - σ * x ^ 2 * S x / 3) / x ^ 5 - -(1 / 45) =
          (-(σ * x ^ 7 / 360) + (x * eC - eS - σ * x ^ 2 * eS / 3)) / x ^ 5 := by
        rw [heC, heS]
        field_simp
        linear_combination (-93312000 * x ^ 5) * hσ
      rw [e, Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ (by positivity)]
      have ha : |x| ^ 7 ≤ |x| ^ 6 := pow_le_pow_of_le_one (abs_nonneg x) hx1 (by norm_num)
      have hb : |x| ^ 8 ≤ |x| ^ 6 := pow_le_pow_of_le_one (abs_nonneg x) hx1 (by norm_num)
      have h6 : 0 ≤ |x| ^ 6 := by positivity
      calc |-(σ * x ^ 7 / 360) + (x * eC - eS - σ * x ^ 2 * eS / 3)|
          ≤ |σ * x ^ 7 / 360| + (|x * eC| + |eS| + |σ * x ^ 2 * eS / 3|) := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_neg]
            gcongr
            refine (abs_sub _ _).trans ?_
            gcongr
            exact abs_sub _ _
        _ = |x| ^ 7 / 360 + (|x| * |eC| + |eS| + |x| ^ 2 * |eS| / 3) := by
            simp only [abs_mul, abs_div, abs_pow, hσa, one_mul]
            norm_num
        _ ≤ |x| ^ 6 / 360 + (|x| * |x| ^ 6 + |x| ^ 6 + |x| ^ 2 * |x| ^ 6 / 3) := by
            gcongr
        _ ≤ 5 * |x| * |x| ^ 5 := by
            have : |x| ^ 6 = |x| * |x| ^ 5 := by ring
            nlinarith [pow_nonneg (abs_nonneg x) 5, pow_nonneg (abs_nonneg x) 2,
              pow_le_one₀ (abs_nonneg x) hx1 (n := 2), mul_le_of_le_one_left h6 hx1]
    · simpa using habs.const_mul 5
  · rw [← tendsto_sub_nhds_zero_iff]
    apply squeeze_zero_norm' (a := fun x => 3 * |x|)
    · filter_upwards [hev] with x ⟨hx0, hx1⟩
      have hxp : 0 < |x| := abs_pos.mpr hx0
      set eS := S x - (x + σ * x ^ 3 / 6 + x ^ 5 / 120) with heS
      have hS' := hS x hx1
      have e : S x / x - 1 = (σ * x ^ 3 / 6 + x ^ 5 / 120 + eS) / x := by
        rw [heS]; field_simp; ring
      rw [e, Real.norm_eq_abs, abs_div, div_le_iff₀ hxp]
      calc |σ * x ^ 3 / 6 + x ^ 5 / 120 + eS| ≤ |σ * x ^ 3 / 6| + |x ^ 5 / 120| + |eS| :=
            abs_add_three _ _ _
        _ = |x| ^ 3 / 6 + |x| ^ 5 / 120 + |eS| := by
            simp only [abs_mul, abs_div, abs_pow, hσa, one_mul]
            norm_num
        _ ≤ |x| ^ 2 * |x| + |x| ^ 2 * |x| + |x| ^ 2 * |x| := by
            have h3 : |x| ^ 3 = |x| ^ 2 * |x| := by ring
            have h5 : |x| ^ 5 ≤ |x| ^ 3 := pow_le_pow_of_le_one (abs_nonneg x) hx1 (by norm_num)
            have h6 : |x| ^ 6 ≤ |x| ^ 3 := pow_le_pow_of_le_one (abs_nonneg x) hx1 (by norm_num)
            nlinarith [pow_nonneg (abs_nonneg x) 3]
        _ ≤ 3 * |x| * |x| := by
            have h2 : |x| ^ 2 ≤ |x| := by
              have := pow_le_pow_of_le_one (abs_nonneg x) hx1 (show 1 ≤ 2 by norm_num)
              simpa using this
            nlinarith
    · simpa using habs.const_mul 3


open Filter Topology in
theorem gen_limit2 (σ : ℝ) (lam : ℝ) (hlam : 0 < lam) (C S : ℝ → ℝ)
    (h1 : Tendsto (fun x => (x * C x - S x - σ * x ^ 2 * S x / 3) / x ^ 5) (𝓝[≠] 0) (𝓝 (-(1 / 45))))
    (h2 : Tendsto (fun x => S x / x) (𝓝[≠] 0) (𝓝 1)) :
    Tendsto (fun r : ℝ => (lam * C (lam * r) / S (lam * r) - (r⁻¹ + σ * (lam ^ 2 / 3) * r)) / r ^ 3)
      (𝓝[≠] 0) (𝓝 (-(lam ^ 4 / 45))) := by
  have hmap : Tendsto (fun r : ℝ => lam * r) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun r : ℝ => lam * r) (𝓝 0) (𝓝 (lam * 0)) :=
        ((continuous_const.mul continuous_id).tendsto 0)
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_ne_zero hlam.ne' hr
  have hg : Tendsto (fun x => lam ^ 4 * ((x * C x - S x - σ * x ^ 2 * S x / 3) / x ^ 5) / (S x / x))
      (𝓝[≠] 0) (𝓝 (lam ^ 4 * (-(1 / 45)) / 1)) :=
    (h1.const_mul _).div h2 one_ne_zero
  rw [show lam ^ 4 * (-(1 / 45)) / 1 = -(lam ^ 4 / 45) by ring] at hg
  have hcomp := hg.comp hmap
  apply hcomp.congr'
  have hne : ∀ᶠ r in 𝓝[≠] (0 : ℝ), S (lam * r) / (lam * r) ≠ 0 :=
    hmap.eventually (h2.eventually_ne one_ne_zero)
  filter_upwards [hne, self_mem_nhdsWithin] with r hS hr
  have hr' : r ≠ 0 := hr
  have hSn : S (lam * r) ≠ 0 := by
    intro h; apply hS; rw [h, zero_div]
  have hl : lam ≠ 0 := hlam.ne'
  simp only [Function.comp]
  field_simp
  ring

theorem deriv_pos (lam r : ℝ) (h : Real.sin (lam * r) ≠ 0) :
    HasDerivAt (fun r => lam * Real.cos (lam * r) / Real.sin (lam * r))
      (-((lam * Real.cos (lam * r) / Real.sin (lam * r)) ^ 2) - lam ^ 2) r := by
  have hl : HasDerivAt (fun r : ℝ => lam * r) lam r := by
    simpa using (hasDerivAt_id r).const_mul lam
  have hc := (hl.cos).const_mul lam
  have hs := hl.sin
  have hd := hc.div hs h
  have := Real.sin_sq_add_cos_sq (lam * r)
  have e : -((lam * Real.cos (lam * r) / Real.sin (lam * r)) ^ 2) - lam ^ 2 =
      (lam * (-Real.sin (lam * r) * lam) * Real.sin (lam * r) - lam * Real.cos (lam * r) * (Real.cos (lam * r) * lam)) /
      Real.sin (lam * r) ^ 2 := by
    field_simp
    ring
  rw [e]; exact hd

theorem deriv_neg (lam r : ℝ) (hlam : 0 < lam) (hr : r ≠ 0) :
    HasDerivAt (fun r => lam * (Real.exp (lam * r) + Real.exp (-(lam * r))) /
          (Real.exp (lam * r) - Real.exp (-(lam * r))))
      (-((lam * (Real.exp (lam * r) + Real.exp (-(lam * r))) /
          (Real.exp (lam * r) - Real.exp (-(lam * r)))) ^ 2) + lam ^ 2) r := by
  have hl : HasDerivAt (fun r : ℝ => lam * r) lam r := by
    simpa using (hasDerivAt_id r).const_mul lam
  have hl2 : HasDerivAt (fun r : ℝ => -(lam * r)) (-lam) r := hl.neg
  have he1 := hl.exp
  have he2 := hl2.exp
  have hne : Real.exp (lam * r) - Real.exp (-(lam * r)) ≠ 0 := by
    intro h
    have : lam * r = -(lam * r) := Real.exp_injective (sub_eq_zero.mp h)
    have : lam * r = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact hlam.ne' h
    · exact hr h
  have hd := ((he1.add he2).const_mul lam).div (he1.sub he2) hne
  have hp : Real.exp (lam * r) * Real.exp (-(lam * r)) = 1 := by
    rw [← Real.exp_add]; simp
  simp only [Pi.add_apply, Pi.sub_apply] at hd
  refine hd.congr_deriv ?_
  field_simp
  ring


open Filter Topology in
theorem part4 : ∀ lam : ℝ, 0 < lam →
      let sPos : ℝ → ℝ := fun r => lam * Real.cos (lam * r) / Real.sin (lam * r)
      let sNeg : ℝ → ℝ := fun r =>
        lam * (Real.exp (lam * r) + Real.exp (-(lam * r))) /
          (Real.exp (lam * r) - Real.exp (-(lam * r)))
      (∀ r : ℝ, Real.sin (lam * r) ≠ 0 → HasDerivAt sPos (-(sPos r ^ 2) - lam ^ 2) r) ∧
      Filter.Tendsto
        (fun r : ℝ => (sPos r - (r⁻¹ - lam ^ 2 / 3 * r)) / r ^ 3)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-(lam ^ 4 / 45))) ∧
      (∀ r : ℝ, r ≠ 0 → HasDerivAt sNeg (-(sNeg r ^ 2) + lam ^ 2) r) ∧
      Filter.Tendsto
        (fun r : ℝ => (sNeg r - (r⁻¹ + lam ^ 2 / 3 * r)) / r ^ 3)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-(lam ^ 4 / 45))) := by
  intro lam hlam sPos sNeg
  refine ⟨fun r h => deriv_pos lam r h, ?_, fun r h => deriv_neg lam r hlam h, ?_⟩
  · obtain ⟨h1, h2⟩ := gen_limit (-1) (by norm_num) Real.cos Real.sin
      (fun x hx => by
        have := rcos_bound6 hx
        convert this using 3; ring)
      (fun x hx => by
        have := rsin_bound6 hx
        convert this using 3; ring)
    have := gen_limit2 (-1) lam hlam Real.cos Real.sin h1 h2
    refine this.congr (fun r => ?_)
    simp only [sPos]
    ring
  · obtain ⟨h1, h2⟩ := gen_limit 1 (by norm_num)
      (fun x => (Real.exp x + Real.exp (-x)) / 2) (fun x => (Real.exp x - Real.exp (-x)) / 2)
      (fun x hx => by
        have := rcosh_bound6 hx
        convert this using 3; ring)
      (fun x hx => by
        have := rsinh_bound6 hx
        convert this using 3; ring)
    have := gen_limit2 1 lam hlam _ _ h1 h2
    refine this.congr (fun r => ?_)
    simp only [sNeg]
    rw [← mul_div_assoc, div_div_div_cancel_right₀ (two_ne_zero' ℝ)]
    ring

end X209w3A

theorem OMA.solution : type_of% @OMA.S_mo_421716.main :=
  ⟨X209w3A.part1, X209w3A.part2, X209w3A.part3, X209w3A.part4⟩
