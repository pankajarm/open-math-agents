import OMAStatements.S_mo_424079_c2
import Mathlib

open OMA.S_mo_424079_c2 Filter Topology

namespace CatalanCF

/-- A solution of a recurrence with coefficients near `3, -2` whose quotient with another solution converges is dominant. -/
lemma dominant (α β u v : ℕ → ℝ) (N : ℕ) (x : ℝ)
    (hα : ∀ n ≥ N, 3 ≤ α n) (hβ : ∀ n ≥ N, 2 ≤ β n ∧ β n ≤ 2.1)
    (hu : ∀ n ≥ N, u (n + 2) = α n * u (n + 1) - β n * u n)
    (hv : ∀ n ≥ N, v (n + 2) = α n * v (n + 1) - β n * v n)
    (hW : ∀ n ≥ N, v (n + 1) * u n - v n * u (n + 1) ≠ 0)
    (hx : Tendsto (fun n => v n / u n) atTop (𝓝 x)) :
    ∃ M ≥ N, ∀ n ≥ M, u n ≠ 0 ∧ 1.4 ≤ u (n + 1) / u n := by
  have step : ∀ n ≥ N, u n ≠ 0 → (1.4 ≤ u (n + 1) / u n ∨ u (n + 1) / u n < 0) →
      u (n + 1) ≠ 0 ∧ 1.4 ≤ u (n + 2) / u (n + 1) := by
    intro n hn h0 h1
    have h2 : u (n + 1) ≠ 0 := by
      intro h; rw [h, zero_div] at h1; norm_num at h1
    refine ⟨h2, ?_⟩
    have e : u (n + 2) / u (n + 1) = α n - β n / (u (n + 1) / u n) := by
      rw [hu n hn]; field_simp
    rw [e]
    have h3 := hα n hn
    obtain ⟨h4, h5⟩ := hβ n hn
    rcases h1 with h1 | h1
    · have : β n / (u (n + 1) / u n) ≤ 1.5 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    · have : β n / (u (n + 1) / u n) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) h1.le
      linarith
  by_contra hcon
  push Not at hcon
  have bad : ∀ n ≥ N, u n ≠ 0 → ¬ 1.4 ≤ u (n + 1) / u n := by
    intro n hn h0 h1
    obtain ⟨m, hm, h2⟩ := hcon n hn
    have : ∀ m ≥ n, u m ≠ 0 ∧ 1.4 ≤ u (m + 1) / u m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact ⟨h0, h1⟩
      | succ m hm ih => exact step m (hn.trans hm) ih.1 (Or.inl ih.2)
    exact absurd (this m hm).2 (not_le.2 (h2 (this m hm).1))
  have nz : ∀ n ≥ N + 1, u n ≠ 0 := by
    intro n hn h0
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : m ≥ N := by omega
    have h1 := hW m hm
    have h2 := hu m hm
    have h3 := hu (m + 1) (by omega)
    rw [h0] at h1 h2 h3
    have h4 : u m ≠ 0 := by rintro h; simp [h] at h1
    have h5 : u (m + 2) ≠ 0 := by
      rw [h2]; have := (hβ m hm).1
      simp only [mul_zero, zero_sub]
      exact neg_ne_zero.2 (mul_ne_zero (by linarith) h4)
    refine bad (m + 2) (by omega) h5 ?_
    have h6 := hα (m + 1) (by omega)
    have h7 : u (m + 2 + 1) / u (m + 2) = α (m + 1) := by
      rw [show m + 2 + 1 = m + 1 + 2 by ring, h3]
      show (α (m + 1) * u (m + 2) - _) / _ = _
      field_simp; ring
    rw [h7]; linarith
  have pos : ∀ n ≥ N + 1, 0 < u (n + 1) / u n ∧ u (n + 1) / u n < 1.4 := by
    intro n hn
    refine ⟨?_, not_le.1 (bad n (by omega) (nz n hn))⟩
    by_contra h
    have h1 : u (n + 1) / u n < 0 := lt_of_le_of_ne (not_lt.1 h) (div_ne_zero (nz _ (by omega)) (nz _ hn))
    have h2 := step n (by omega) (nz n hn) (Or.inr h1)
    exact bad (n + 1) (by omega) h2.1 h2.2
  set d : ℕ → ℝ := fun n => v (n + 1) / u (n + 1) - v n / u n with hd
  have d0 : Tendsto d atTop (𝓝 0) := by
    have := (hx.comp (tendsto_add_atTop_nat 1)).sub hx
    simpa using this
  have mono : ∀ n ≥ N + 1, |d n| ≤ |d (n + 1)| := by
    intro n hn
    have a0 := nz n hn
    have a1 := nz (n + 1) (by omega)
    have a2 := nz (n + 2) (by omega)
    obtain ⟨p1, p2⟩ := pos n hn
    obtain ⟨p3, p4⟩ := pos (n + 1) (by omega)
    obtain ⟨b1, -⟩ := hβ n (by omega)
    have p3' : 0 < u (n + 2) / u (n + 1) := p3
    have p4' : u (n + 2) / u (n + 1) < 1.4 := p4
    have e : d (n + 1) = β n / ((u (n + 1) / u n) * (u (n + 2) / u (n + 1))) * d n := by
      show v (n + 2) / u (n + 2) - v (n + 1) / u (n + 1) = _ * (v (n + 1) / u (n + 1) - v n / u n)
      have hA : v (n + 2) * u (n + 1) - v (n + 1) * u (n + 2) = β n * (v (n + 1) * u n - v n * u (n + 1)) := by
        rw [hu n (by omega), hv n (by omega)]; ring
      rw [div_sub_div _ _ a2 a1, div_sub_div _ _ a1 a0, mul_comm (u (n + 2)) (v (n + 1)), hA]
      field_simp
    rw [e, abs_mul]
    have hq : 1 ≤ β n / ((u (n + 1) / u n) * (u (n + 2) / u (n + 1))) := by
      rw [le_div_iff₀ (mul_pos p1 p3')]
      nlinarith
    rw [abs_of_nonneg (zero_le_one.trans hq)]
    exact le_mul_of_one_le_left (abs_nonneg _) hq
  have low : ∀ n ≥ N + 1, |d (N + 1)| ≤ |d n| := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact ih.trans (mono m hm)
  have dn : d (N + 1) ≠ 0 := by
    show v (N + 1 + 1) / u (N + 1 + 1) - v (N + 1) / u (N + 1) ≠ 0
    rw [div_sub_div _ _ (nz _ (by omega)) (nz _ (by omega))]
    refine div_ne_zero ?_ (mul_ne_zero (nz _ (by omega)) (nz _ (by omega)))
    have := hW (N + 1) (by omega)
    rwa [mul_comm (u (N + 1 + 1)) (v (N + 1))]
  have h1 : |d (N + 1)| ≤ |(0 : ℝ)| := ge_of_tendsto d0.abs (by
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn using low n hn)
  rw [abs_zero] at h1
  exact dn (abs_nonpos_iff.1 h1)

/-- The shift `r_n` in the contiguity relation between `(i,j,K)` and `(i,j,K+2)`. -/
def r (K n : ℕ) : ℝ := (n + K + 2) * (n + 1 - K)

lemma two_step {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h : ∀ n, P n → P (n + 1) → P (n + 2)) : ∀ n, P n := by
  have : ∀ n, P n ∧ P (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, h n ih.1 ih.2⟩
  exact fun n => (this n).1

lemma contig_rec (i j K n : ℕ) (y : ℕ → ℝ)
    (h1 : y (n + 2) = a i j K (n + 2) * y (n + 1) + b i j K (n + 2) * y n)
    (h2 : y (n + 3) = a i j K (n + 3) * y (n + 2) + b i j K (n + 3) * y (n + 1)) :
    y (n + 3) - r K (n + 2) * y (n + 2) =
      a i j (K + 2) (n + 2) * (y (n + 2) - r K (n + 1) * y (n + 1)) +
      b i j (K + 2) (n + 2) * (y (n + 1) - r K n * y n) := by
  rw [h2, h1]
  simp only [a, b, r]
  push_cast
  ring

lemma num_contig (i j K : ℕ) : ∀ n, ((K : ℝ) + 1 + i) * (K + 1 + j) * num i j (K + 2) n =
    num i j K (n + 1) - r K n * num i j K n := by
  refine two_step ?_ ?_ ?_
  · simp only [num, a, b, r]; push_cast; ring
  · simp only [num, a, b, r]; push_cast; ring
  · intro n h0 h1
    have := contig_rec i j K n (num i j K) rfl rfl
    rw [show n + 2 + 1 = n + 3 by ring, this, ← h0]
    rw [show n + 1 + 1 = n + 2 by ring] at h1
    rw [← h1]
    simp only [num]; ring

lemma den_contig (i j K : ℕ) : ∀ n, ((K : ℝ) + 2) * (K + 1) * (((K : ℝ) + 1 + i) * (K + 1 + j)) * den i j (K + 2) n =
    ((K : ℝ) + 1 + i) * (K + 1 + j) * (den i j K (n + 1) - r K n * den i j K n)
      - (num i j K (n + 1) - r K n * num i j K n) := by
  refine two_step ?_ ?_ ?_
  · simp only [num, den, a, b, r]; push_cast; ring
  · simp only [num, den, a, b, r]; push_cast; ring
  · intro n h0 h1
    have t1 := contig_rec i j K n (num i j K) rfl rfl
    have t2 := contig_rec i j K n (den i j K) rfl rfl
    rw [show n + 2 + 1 = n + 3 by ring, t1, t2]
    rw [show n + 1 + 1 = n + 2 by ring] at h1
    have e : den i j (K + 2) (n + 2) = a i j (K + 2) (n + 2) * den i j (K + 2) (n + 1) + b i j (K + 2) (n + 2) * den i j (K + 2) n := rfl
    rw [e]
    linear_combination a i j (K + 2) (n + 2) * h1 + b i j (K + 2) (n + 2) * h0

lemma cas (i j K : ℕ) : ∀ n, den i j K (n + 1) * num i j K n - den i j K n * num i j K (n + 1) ≠ 0 := by
  intro n
  induction n with
  | zero =>
    have : den i j K 1 * num i j K 0 - den i j K 0 * num i j K 1 = 2 * (1 + i) * (1 + j) * (1 + K) := by
      simp only [num, den, b]; push_cast; ring
    rw [this]; positivity
  | succ n ih =>
    have : den i j K (n + 2) * num i j K (n + 1) - den i j K (n + 1) * num i j K (n + 2) =
        -b i j K (n + 2) * (den i j K (n + 1) * num i j K n - den i j K n * num i j K (n + 1)) := by
      simp only [num, den]; ring
    rw [show n + 1 + 1 = n + 2 by ring, this]
    refine mul_ne_zero ?_ ih
    have : -b i j K (n + 2) = 2 * ((n : ℝ) + 2) * (n + 2 + i) * (n + 2 + j) * (n + 2 + K) := by
      simp only [b]; push_cast; ring
    rw [this]; positivity

/-- Normalising factor. -/
noncomputable def w (n : ℕ) : ℝ := (n.factorial : ℝ) ^ 2

lemma w_pos (n : ℕ) : 0 < w n := by unfold w; positivity

lemma w_succ (n : ℕ) : w (n + 1) = ((n : ℝ) + 1) ^ 2 * w n := by
  simp only [w, Nat.factorial_succ]; push_cast; ring

lemma beta_lim (i j K : ℕ) : ∀ᶠ n : ℕ in atTop,
    2 * ((n : ℝ) + 2) * (n + 2 + i) * (n + 2 + j) * (n + 2 + K) ≤ 2.1 * (((n : ℝ) + 2) ^ 2 * (n + 1) ^ 2) := by
  have key : ∀ c : ℕ, Tendsto (fun n : ℕ => ((n : ℝ) + 2 + c) / (n + 1)) atTop (𝓝 1) := by
    intro c
    have h : Tendsto (fun n : ℕ => 1 + (1 + c : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 (1 + (1 + c : ℝ) * 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).const_add _
    rw [mul_zero, add_zero] at h
    refine h.congr fun n => ?_
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have k2 : Tendsto (fun n : ℕ => ((n : ℝ) + 2 + K) / (n + 2)) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1 + (K : ℝ) * (1 / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 (1 + (K : ℝ) * 0)) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul _).const_add _
    rw [mul_zero, add_zero] at h
    refine h.congr fun n => ?_
    have : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
    field_simp
  have h := (((key i).mul (key j)).mul k2)
  rw [one_mul, one_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (1 : ℝ) < 1.05 by norm_num))] with n hn
  have p1 : (0 : ℝ) < n + 1 := by positivity
  have p2 : (0 : ℝ) < n + 2 := by positivity
  rw [div_mul_div_comm, div_mul_div_comm, div_lt_iff₀ (by positivity)] at hn
  nlinarith

lemma growth (i j K : ℕ) (x : ℝ) (hx : RecipValue i j K x) :
    ∃ M, ∀ n ≥ M, num i j K n ≠ 0 ∧ 1.4 * ((n : ℝ) + 1) ^ 2 ≤ num i j K (n + 1) / num i j K n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (beta_lim i j K)
  have hrec : ∀ (y : ℕ → ℝ) (n : ℕ), y (n + 2) = a i j K (n + 2) * y (n + 1) + b i j K (n + 2) * y n →
      y (n + 2) / w (n + 2) = a i j K (n + 2) / ((n : ℝ) + 2) ^ 2 * (y (n + 1) / w (n + 1))
        - -b i j K (n + 2) / (((n : ℝ) + 2) ^ 2 * (n + 1) ^ 2) * (y n / w n) := by
    intro y n h
    have h1 : w (n + 2) = ((n : ℝ) + 2) ^ 2 * (((n : ℝ) + 1) ^ 2 * w n) := by
      rw [show n + 2 = n + 1 + 1 by ring, w_succ, w_succ]; push_cast; ring
    have h0 := (w_pos n).ne'
    have p1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have p2 : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [h, h1, w_succ]
    field_simp
    ring
  have nb : ∀ n : ℕ, -b i j K (n + 2) = 2 * ((n : ℝ) + 2) * (n + 2 + i) * (n + 2 + j) * (n + 2 + K) := by
    intro n; simp only [b]; push_cast; ring
  have ci : (0 : ℝ) ≤ i := by positivity
  have cj : (0 : ℝ) ≤ j := by positivity
  have cK : (0 : ℝ) ≤ K := by positivity
  have hdom := dominant (fun n => a i j K (n + 2) / ((n : ℝ) + 2) ^ 2)
    (fun n => -b i j K (n + 2) / (((n : ℝ) + 2) ^ 2 * (n + 1) ^ 2))
    (fun n => num i j K n / w n) (fun n => den i j K n / w n) N x
  have s1 : ∀ n ≥ N, 3 ≤ a i j K (n + 2) / ((n : ℝ) + 2) ^ 2 := by
    intro n _
    have p2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    show 3 ≤ a i j K (n + 2) / ((n : ℝ) + 2) ^ 2
    rw [le_div_iff₀ (by positivity)]
    have e : a i j K (n + 2) = 3 * ((n : ℝ) + 2) ^ 2 + ((2 * (i + j + K) + 3) * (n + 2)
        + (i * j + i * K + j * K + i + j + K + 1)) := by
      simp only [a]; push_cast; ring
    rw [e]
    have : 0 ≤ (2 * ((i : ℝ) + j + K) + 3) * (n + 2) + (i * j + i * K + j * K + i + j + K + 1) := by positivity
    linarith
  have s2 : ∀ n ≥ N, 2 ≤ -b i j K (n + 2) / (((n : ℝ) + 2) ^ 2 * (n + 1) ^ 2) ∧ -b i j K (n + 2) / (((n : ℝ) + 2) ^ 2 * (n + 1) ^ 2) ≤ 2.1 := by
    intro n hn
    have pp : (0 : ℝ) < ((n : ℝ) + 2) ^ 2 * (n + 1) ^ 2 := by positivity
    show 2 ≤ -b i j K (n + 2) / (((n : ℝ) + 2) ^ 2 * (n + 1) ^ 2) ∧ -b i j K (n + 2) / (((n : ℝ) + 2) ^ 2 * (n + 1) ^ 2) ≤ 2.1
    rw [nb, le_div_iff₀ pp, div_le_iff₀ pp]
    refine ⟨?_, hN n hn⟩
    have h1 : ((n : ℝ) + 1) * (n + 1) * (n + 2) ≤ (n + 2 + i) * (n + 2 + j) * (n + 2 + K) := by
      have q1 : (n : ℝ) + 1 ≤ n + 2 + i := by linarith
      have q2 : (n : ℝ) + 1 ≤ n + 2 + j := by linarith
      have q3 : (n : ℝ) + 2 ≤ n + 2 + K := by linarith
      exact mul_le_mul (mul_le_mul q1 q2 (by positivity) (by positivity)) q3 (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (n + 2) by positivity)]
  have s3 : ∀ n ≥ N, den i j K (n + 1) / w (n + 1) * (num i j K n / w n) - den i j K n / w n * (num i j K (n + 1) / w (n + 1)) ≠ 0 := by
    intro n _ h
    refine cas i j K n ?_
    have h0 := (w_pos n).ne'
    have h1 := (w_pos (n + 1)).ne'
    field_simp at h
    linarith
  have s4 : Tendsto (fun n => den i j K n / w n / (num i j K n / w n)) atTop (𝓝 x) := by
    refine hx.congr fun n => ?_
    have h0 := (w_pos n).ne'
    rw [div_div_div_cancel_right₀ h0]
  obtain ⟨M, -, hM⟩ := hdom s1 s2 (fun n _ => hrec _ n rfl) (fun n _ => hrec _ n rfl) s3 s4
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hM n hn
  have h3 : num i j K n ≠ 0 := fun h => h1 (by rw [h, zero_div])
  refine ⟨h3, ?_⟩
  have h0 := (w_pos n).ne'
  have p1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : num i j K (n + 1) / w (n + 1) / (num i j K n / w n) = num i j K (n + 1) / num i j K n / ((n : ℝ) + 1) ^ 2 := by
    rw [w_succ]; field_simp
  rw [e, le_div_iff₀ (by positivity)] at h2
  exact h2

lemma r_bound (K : ℕ) : ∀ᶠ n : ℕ in atTop, 0 ≤ r K n ∧ r K n ≤ 1.2 * ((n : ℝ) + 1) ^ 2 := by
  filter_upwards [eventually_ge_atTop (K + 20)] with n hn
  have h : (K : ℝ) + 20 ≤ n := by exact_mod_cast hn
  have hK : (0 : ℝ) ≤ K := by positivity
  unfold r
  constructor
  · exact mul_nonneg (by linarith) (by linarith)
  · nlinarith

lemma recursion (i j K : ℕ) (x : ℝ) (hx : RecipValue i j K x) :
    RecipValue i j (K + 2) ((((K : ℝ) + 1 + i) * (K + 1 + j) * x - 1) / ((K + 2) * (K + 1))) := by
  obtain ⟨M, hM⟩ := growth i j K x hx
  have hD : ((K : ℝ) + 1 + i) * (K + 1 + j) ≠ 0 := by positivity
  have hC : ((K : ℝ) + 2) * (K + 1) ≠ 0 := by positivity
  set X : ℕ → ℝ := fun n => den i j K n / num i j K n with hX
  have hx' : Tendsto X atTop (𝓝 x) := hx
  have hs : Tendsto (fun n => X (n + 1)) atTop (𝓝 x) := hx'.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun n => X (n + 1) - X n) atTop (𝓝 0) := by simpa using hs.sub hx'
  have herr : Tendsto (fun n => (X (n + 1) - X n) * (r K n / (num i j K (n + 1) / num i j K n - r K n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero] at hdiff ⊢
    refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ (by simpa using hdiff.mul_const 6)
    filter_upwards [eventually_ge_atTop M, r_bound K] with n hn hr
    obtain ⟨-, h2⟩ := hM n hn
    have p1 : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    have h3 : 0 < num i j K (n + 1) / num i j K n - r K n := by linarith [hr.2]
    show |_ * _| ≤ |X (n + 1) - X n| * 6
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (div_nonneg hr.1 h3.le), div_le_iff₀ h3]
    linarith [hr.2]
  have hlim := (((hs.add herr).const_mul (((K : ℝ) + 1 + i) * (K + 1 + j))).sub_const 1).div_const (((K : ℝ) + 2) * (K + 1))
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop M, r_bound K] with n hn hr
  obtain ⟨h1, h2⟩ := hM n hn
  have h1' := (hM (n + 1) (by omega)).1
  have p1 : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  have h3 : num i j K (n + 1) / num i j K n - r K n ≠ 0 := by
    have : 0 < num i j K (n + 1) / num i j K n - r K n := by linarith [hr.2]
    exact this.ne'
  have h4 : num i j K (n + 1) - r K n * num i j K n ≠ 0 := by
    intro h; apply h3
    rw [sub_eq_zero, div_eq_iff h1]; linarith
  have e1 := num_contig i j K n
  have e2 := den_contig i j K n
  have h5 : num i j (K + 2) n ≠ 0 := by
    intro h; rw [h, mul_zero] at e1; exact h4 e1.symm
  have e3 : r K n / (num i j K (n + 1) / num i j K n - r K n) = r K n * num i j K n / (num i j K (n + 1) - r K n * num i j K n) := by
    rw [div_sub' h1, div_div_eq_mul_div, mul_comm (num i j K n) (r K n)]
  have e4 : X (n + 1) + (X (n + 1) - X n) * (r K n / (num i j K (n + 1) / num i j K n - r K n)) =
      (den i j K (n + 1) - r K n * den i j K n) / (num i j K (n + 1) - r K n * num i j K n) := by
    rw [e3]
    simp only [hX]
    rw [eq_div_iff h4, add_mul, mul_assoc, div_mul_cancel₀ _ h4]
    field_simp
    ring
  rw [e4]
  show _ = den i j (K + 2) n / num i j (K + 2) n
  rw [div_eq_div_iff hC h5, ← mul_right_inj' hD]
  have e5 : ((K : ℝ) + 1 + i) * (K + 1 + j) * ((den i j K (n + 1) - r K n * den i j K n) / (num i j K (n + 1) - r K n * num i j K n))
      = ((K : ℝ) + 1 + i) * (K + 1 + j) * (den i j K (n + 1) - r K n * den i j K n) / (num i j K (n + 1) - r K n * num i j K n) := by
    ring
  rw [e5]
  calc _ = (((K : ℝ) + 1 + i) * (K + 1 + j) * (den i j K (n + 1) - r K n * den i j K n) / (num i j K (n + 1) - r K n * num i j K n) - 1)
        * (((K : ℝ) + 1 + i) * (K + 1 + j) * num i j (K + 2) n) := by ring
    _ = ((K : ℝ) + 1 + i) * (K + 1 + j) * (den i j K (n + 1) - r K n * den i j K n) - (num i j K (n + 1) - r K n * num i j K n) := by
        rw [e1]; field_simp
    _ = _ := by rw [← e2]; ring

lemma a_symm1 (i j k : ℕ) : a i j k = a j i k := by funext n; simp only [a]; ring
lemma b_symm1 (i j k : ℕ) : b i j k = b j i k := by funext n; simp only [b]; ring
lemma a_symm2 (i j k : ℕ) : a i j k = a i k j := by funext n; simp only [a]; ring
lemma b_symm2 (i j k : ℕ) : b i j k = b i k j := by funext n; simp only [b]; ring

lemma recip_congr {i j k i' j' k' : ℕ} (ha : a i j k = a i' j' k') (hb : b i j k = b i' j' k') {x : ℝ}
    (h : RecipValue i j k x) : RecipValue i' j' k' x := by
  have h1 : ∀ n, num i j k n = num i' j' k' n := by
    refine two_step ?_ ?_ fun n h0 h1 => ?_ <;> simp only [num, *]
  have h2 : ∀ n, den i j k n = den i' j' k' n := by
    refine two_step ?_ ?_ fun n h0 h1 => ?_ <;> simp only [den, *]
  exact h.congr fun n => by rw [h1, h2]

lemma rational_step (G : ℝ) (i j K : ℕ) (h : ∃ p q : ℚ, RecipValue i j K (p * G + q)) :
    ∃ p q : ℚ, RecipValue i j (K + 2) (p * G + q) := by
  obtain ⟨p, q, h⟩ := h
  refine ⟨((K : ℚ) + 1 + i) * (K + 1 + j) * p / ((K + 2) * (K + 1)),
    (((K : ℚ) + 1 + i) * (K + 1 + j) * q - 1) / ((K + 2) * (K + 1)), ?_⟩
  have := recursion i j K _ h
  convert this using 1
  push_cast
  ring

lemma all_rational (G : ℝ) (h0 : RecipValue 0 0 0 (2 * G)) (h1 : RecipValue 1 1 1 (2 - 2 * G)) :
    ∀ s i j k : ℕ, i + j + k = s → i % 2 = j % 2 → j % 2 = k % 2 → ∃ p q : ℚ, RecipValue i j k (p * G + q) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro i j k hs hij hjk
    by_cases hk : 2 ≤ k
    · obtain ⟨K, rfl⟩ : ∃ K, k = K + 2 := ⟨k - 2, by omega⟩
      exact rational_step G i j K (ih (i + j + K) (by omega) i j K rfl hij (by omega))
    by_cases hj : 2 ≤ j
    · obtain ⟨K, rfl⟩ : ∃ K, j = K + 2 := ⟨j - 2, by omega⟩
      obtain ⟨p, q, h⟩ := rational_step G i k K (ih (i + k + K) (by omega) i k K rfl (by omega) (by omega))
      exact ⟨p, q, recip_congr (a_symm2 _ _ _) (b_symm2 _ _ _) h⟩
    by_cases hi : 2 ≤ i
    · obtain ⟨K, rfl⟩ : ∃ K, i = K + 2 := ⟨i - 2, by omega⟩
      obtain ⟨p, q, h⟩ := rational_step G j k K (ih (j + k + K) (by omega) j k K rfl (by omega) (by omega))
      exact ⟨p, q, recip_congr (a_symm1 _ _ _) (b_symm1 _ _ _) (recip_congr (a_symm2 _ _ _) (b_symm2 _ _ _) h)⟩
    have h : (i = 0 ∧ j = 0 ∧ k = 0) ∨ (i = 1 ∧ j = 1 ∧ k = 1) := by omega
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨2, 0, by simpa using h0⟩
    · refine ⟨-2, 2, ?_⟩
      convert h1 using 1
      push_cast; ring

end CatalanCF

open CatalanCF in
theorem OMA.solution : type_of% @OMA.S_mo_424079_c2.main := by
  refine ⟨fun i j k x hk hx => ?_, fun G h0 h1 i j k hij hjk => all_rational G h0 h1 _ i j k rfl hij hjk⟩
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 2 := ⟨k - 2, by omega⟩
  refine ⟨_, recursion i j K x hx, ?_⟩
  have hC : ((K : ℝ) + 2) * (K + 1) ≠ 0 := by positivity
  push_cast
  rw [show ((K : ℝ) + 2) * (K + 2 - 1) = (K + 2) * (K + 1) by ring, mul_div_cancel₀ _ hC]
  ring
