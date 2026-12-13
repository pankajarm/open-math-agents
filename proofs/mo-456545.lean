import OMAStatements.S_mo_456545
import Mathlib

namespace OMA.W2694

theorem part1 (μ : ℕ → ℝ) (lam R : ℝ) (hl : 0 < lam) :
    ({r : ℝ | 0 < r ∧ ∃ k : ℕ, μ k / r ^ 2 = lam}).Countable ∧
      ∃ r : ℝ, R < r ∧ 0 < r ∧ ∀ k : ℕ, μ k / r ^ 2 ≠ lam := by
  have hc : ({r : ℝ | 0 < r ∧ ∃ k : ℕ, μ k / r ^ 2 = lam}).Countable := by
    refine (Set.countable_iUnion (fun k : ℕ => Set.countable_singleton (Real.sqrt (μ k / lam)))).mono ?_
    rintro r ⟨hr, k, hk⟩
    simp only [Set.mem_iUnion, Set.mem_singleton_iff]
    refine ⟨k, ?_⟩
    have hr2 : r ^ 2 ≠ 0 := by positivity
    have hm : μ k = lam * r ^ 2 := by
      rw [← hk]; field_simp
    have : μ k / lam = r ^ 2 := by
      rw [hm]; field_simp
    rw [this, Real.sqrt_sq hr.le]
  refine ⟨hc, ?_⟩
  by_contra hne
  push Not at hne
  have hsub : Set.Ioi (max R 0) ⊆ {r : ℝ | 0 < r ∧ ∃ k : ℕ, μ k / r ^ 2 = lam} := by
    intro r hr
    have h1 : R < r := lt_of_le_of_lt (le_max_left _ _) hr
    have h2 : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr
    exact ⟨h2, hne r h1 h2⟩
  have h0 := MeasureTheory.measure_mono_null hsub (hc.measure_zero MeasureTheory.volume)
  rw [Real.volume_Ioi] at h0
  exact ENNReal.top_ne_zero h0

theorem part2 (lam R : ℝ) (hl : 0 < lam) :
    ∃ r : ℝ, R < r ∧ 0 < r ∧
        ∀ (u : ℝ → ℝ),
          Differentiable ℝ u →
          Differentiable ℝ (deriv u) →
          (∀ x : ℝ, deriv (deriv u) x = -lam * u x) →
          deriv u 0 = 0 →
          deriv u r = 0 →
          ∀ x : ℝ, u x = 0 := by
  set ω := Real.sqrt lam with hω
  have hωp : 0 < ω := Real.sqrt_pos.mpr hl
  have hω2 : ω ^ 2 = lam := Real.sq_sqrt hl.le
  obtain ⟨N, hN⟩ := exists_nat_gt (|R| * ω)
  set r := (2 * Real.pi * N + Real.pi / 2) / ω with hr
  have hsin : Real.sin (ω * r) = 1 := by
    have : ω * r = Real.pi / 2 + (N : ℕ) * (2 * Real.pi) := by
      rw [hr]; field_simp; ring
    rw [this, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hrpos : 0 < r := by
    rw [hr]; apply div_pos _ hωp; have := Real.pi_pos; positivity
  have hRr : R < r := by
    rw [hr, lt_div_iff₀ hωp]
    have h1 : R * ω ≤ |R| * ω := mul_le_mul_of_nonneg_right (le_abs_self R) hωp.le
    have h2 : (N : ℝ) ≤ 2 * Real.pi * N := by
      have := Real.pi_gt_three
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    have := Real.pi_pos
    linarith
  refine ⟨r, hRr, hrpos, ?_⟩
  intro u hu hu' hu'' h0 hr0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = u 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun x => u x - c * Real.cos (ω * x) := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : ℝ → ℝ, w' = fun x => deriv u x + c * ω * Real.sin (ω * x) := ⟨_, rfl⟩
  have hdw : ∀ x, HasDerivAt w (w' x) x := by
    intro x
    have h1 := (hu x).hasDerivAt
    have h2 := ((hasDerivAt_id' x).const_mul ω).cos
    have h3 : HasDerivAt (fun y => u y - c * Real.cos (ω * y)) _ x := h1.sub (h2.const_mul c)
    rw [hw]
    exact h3.congr_deriv (by rw [hw']; ring)
  have hdw' : ∀ x, HasDerivAt w' (-lam * w x) x := by
    intro x
    have h1 := (hu' x).hasDerivAt
    rw [hu''] at h1
    have h2 := ((hasDerivAt_id' x).const_mul ω).sin
    have h3 : HasDerivAt (fun y => deriv u y + c * ω * Real.sin (ω * y)) _ x :=
      h1.add (h2.const_mul (c * ω))
    rw [hw']
    exact h3.congr_deriv (by rw [hw, ← hω2]; ring)
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun x => w' x ^ 2 + lam * w x ^ 2 := ⟨_, rfl⟩
  have hdE : ∀ x, HasDerivAt E 0 x := by
    intro x
    have h : HasDerivAt (fun y => w' y ^ 2 + lam * w y ^ 2) _ x :=
      ((hdw' x).pow 2).add (((hdw x).pow 2).const_mul lam)
    rw [hE]
    exact h.congr_deriv (by ring)
  have hEc : ∀ x, E x = E 0 := by
    intro x
    exact is_const_of_deriv_eq_zero (fun y => (hdE y).differentiableAt)
      (fun y => (hdE y).deriv) x 0
  have hE0 : E 0 = 0 := by
    simp [hE, hw, hw', h0, hc]
  have hw0 : ∀ x, w x = 0 := by
    intro x
    have h := hEc x
    rw [hE0] at h
    simp only [hE] at h
    have : lam * w x ^ 2 = 0 := by nlinarith [sq_nonneg (w' x), sq_nonneg (w x), mul_nonneg hl.le (sq_nonneg (w x))]
    have := (mul_eq_zero.mp this).resolve_left hl.ne'
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hwz : w = fun _ => 0 := funext hw0
  have hw'0 : ∀ x, w' x = 0 := by
    intro x
    have := (hdw x).deriv
    rw [hwz] at this
    simp at this
    exact this.symm
  have hc0 : c = 0 := by
    have := hw'0 r
    simp only [hw', hr0, hsin] at this
    have : c * ω = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hωp.ne'
  intro x
  have := hw0 x
  simp only [hw, hc0] at this
  simpa using this

end OMA.W2694

theorem OMA.solution : type_of% @OMA.S_mo_456545.main :=
  ⟨fun μ lam R hl => OMA.W2694.part1 μ lam R hl, fun lam R hl => OMA.W2694.part2 lam R hl⟩
