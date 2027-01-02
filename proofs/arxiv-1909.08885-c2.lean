import OMAStatements.S_arxiv_1909_08885_c2
import Mathlib

/-! First conjunct: the merged proof proofs/arxiv-1909.08885.lean (by @pankajarm), copied, with its
final theorem named `parent_main` (namespace renamed `OMA.P1909c2`). Second conjunct (new):
`hyp_ode` (Corollary 2.3) from `D'` (differentiation under the integral sign, dominated on a
neighbourhood of z) and `ode_bracket` (the integrand of the hypergeometric operator is the
s-derivative of -s^α (1-s)^(γ-α) (1-zs)^(-β-1), which vanishes at s = 0 and s = 1); the
PDE part then follows from `parent_main`. -/

namespace OMA.P1909c2

lemma mem {s r lam : ℝ} (hr : 0 < r) (h : r < s + lam) : 2 * r / (s + r + lam) ∈ Set.Ioo 0 1 :=
  ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- First and second derivative of `a y ^ (-β) * φ (c y / a y)` when `a' = 1` and `c' = e`. -/
lemma D (β : ℝ) {x e : ℝ} {φ φ1 φ2 a c : ℝ → ℝ} {S : Set ℝ}
    (hφ : ∀ z ∈ Set.Ioo 0 1, HasDerivAt φ (φ1 z) z)
    (hφ1 : ∀ z ∈ Set.Ioo 0 1, HasDerivAt φ1 (φ2 z) z) (hS : S ∈ nhds x)
    (ha : ∀ y, HasDerivAt a 1 y) (hc : ∀ y, HasDerivAt c e y)
    (h : ∀ y ∈ S, 0 < a y ∧ c y / a y ∈ Set.Ioo 0 1) :
    deriv (fun y => a y ^ (-β) * φ (c y / a y)) x =
      a x ^ (-β) / a x * ((e - c x / a x) * φ1 (c x / a x) - β * φ (c x / a x)) ∧
    deriv (deriv fun y => a y ^ (-β) * φ (c y / a y)) x =
      a x ^ (-β) / a x ^ 2 * (β * (β + 1) * φ (c x / a x)
        - 2 * (β + 1) * (e - c x / a x) * φ1 (c x / a x) + (e - c x / a x) ^ 2 * φ2 (c x / a x)) := by
  have hb : ∀ y ∈ S, HasDerivAt (fun y => c y / a y) ((e - c y / a y) / a y) y := fun y hy =>
    ((hc y).fun_div (ha y) (h y hy).1.ne').congr_deriv (by field_simp [(h y hy).1.ne'])
  have F := fun y (hy : y ∈ S) =>
    ((ha y).rpow_const (p := -β) (Or.inl (h y hy).1.ne')).mul ((hφ _ (h y hy).2).comp y (hb y hy))
  have hx := mem_of_mem_nhds hS
  have hA := (h x hx).1.ne'
  refine ⟨(F x hx).deriv.trans ?_, ((((((ha x).rpow_const (p := -β - 1) (Or.inl hA)).const_mul (1 * -β)).mul
      ((hφ _ (h x hx).2).comp x (hb x hx))).add (((ha x).rpow_const (Or.inl hA)).mul
      (((hφ1 _ (h x hx).2).comp x (hb x hx)).mul (((hb x hx).const_sub e).fun_div (ha x) hA)))).congr_of_eventuallyEq
      (Filter.eventually_of_mem hS fun y hy => (F y hy).deriv)).deriv.trans ?_⟩ <;>
    simp only [Function.comp, Pi.mul_apply, Real.rpow_sub_one hA] <;> field_simp <;> ring

section
open Real Set MeasureTheory intervalIntegral

theorem W_int {p q : ℝ} (hp : -1 < p) (hq : -1 < q) :
    IntervalIntegrable (fun s : ℝ => s ^ p * (1 - s) ^ q) volume 0 1 := by
  have h := (Complex.betaIntegral_convergent (u := ((p + 1 : ℝ) : ℂ)) (v := ((q + 1 : ℝ) : ℂ))
    (by simp; linarith) (by simp; linarith)).norm
  refine h.congr ?_
  rw [uIoc_of_le zero_le_one]
  intro x hx
  have hq' : ((q + 1 : ℝ) : ℂ) - 1 = (q : ℂ) := by push_cast; ring
  have hp' : ((p + 1 : ℝ) : ℂ) - 1 = (p : ℂ) := by push_cast; ring
  simp only [hq', hp', norm_mul]
  rcases eq_or_lt_of_le hx.2 with h1 | h1
  · subst h1
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hq1 : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
      simp [Complex.zero_cpow hq1, Real.zero_rpow hq0]
  · have e : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp

theorem base_pos {z s : ℝ} (hz : z < 1) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < 1 - z * s := by
  rcases le_or_gt 0 z with h | h
  · nlinarith [hs.1, hs.2]
  · nlinarith [hs.1, hs.2]

theorem I_int {p q r z : ℝ} (hp : -1 < p) (hq : -1 < q) (hz : z < 1) :
    IntervalIntegrable (fun s : ℝ => s ^ p * (1 - s) ^ q * (1 - z * s) ^ r) volume 0 1 := by
  refine (W_int hp hq).mul_continuousOn ?_
  rw [uIcc_of_le zero_le_one]
  refine ContinuousOn.rpow_const (by fun_prop) (fun s hs => Or.inl (base_pos hz hs).ne')

theorem rpow_le_bound {δ y r : ℝ} (hδ : 0 < δ) (h1 : δ ≤ y) (h2 : y ≤ 1) : y ^ r ≤ δ ^ r + 1 := by
  rcases le_or_gt 0 r with hr | hr
  · have := Real.rpow_le_one (by linarith) h2 hr
    have := Real.rpow_nonneg hδ.le r
    linarith
  · have := Real.rpow_le_rpow_of_nonpos hδ h1 hr.le
    linarith

theorem mul_rpow_succ {s p : ℝ} (hp : -1 < p) (hs : 0 ≤ s) : s ^ p * s = s ^ (p + 1) := by
  rcases eq_or_lt_of_le hs with h | h
  · subst h
    rw [mul_zero, Real.zero_rpow (by linarith)]
  · rw [Real.rpow_add_one h.ne']

theorem D' {p q c z0 : ℝ} (hp : -1 < p) (hq : -1 < q) (hz : z0 ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun z => ∫ s in (0 : ℝ)..1, s ^ p * (1 - s) ^ q * (1 - z * s) ^ (-c))
      (c * ∫ s in (0 : ℝ)..1, s ^ (p + 1) * (1 - s) ^ q * (1 - z0 * s) ^ (-(c + 1))) z0 := by
  set δ : ℝ := (1 - z0) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith [hz.2]
  set S : Set ℝ := Ioo (z0 / 2) ((1 + z0) / 2) with hS
  have hSn : S ∈ nhds z0 := Ioo_mem_nhds (by linarith [hz.1]) (by linarith [hz.2])
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 1)
    (F := fun z s => s ^ p * (1 - s) ^ q * (1 - z * s) ^ (-c))
    (F' := fun z s => s ^ p * (1 - s) ^ q * (-s * (-c) * (1 - z * s) ^ (-c - 1)))
    (bound := fun s => s ^ p * (1 - s) ^ q * (|c| * (δ ^ (-c - 1) + 1)))
    (x₀ := z0) hSn
    (Filter.Eventually.of_forall fun z => by
      apply Measurable.aestronglyMeasurable
      fun_prop)
    (I_int hp hq hz.2)
    (by apply Measurable.aestronglyMeasurable; fun_prop)
    (Filter.Eventually.of_forall fun s hs x hx => by
      rw [uIoc_of_le zero_le_one] at hs
      have hx1 : x < 1 := by rw [hS] at hx; linarith [hx.2, hz.2]
      have hx0 : 0 < x := by rw [hS] at hx; linarith [hx.1, hz.1]
      have hb := base_pos hx1 ⟨hs.1.le, hs.2⟩
      have hlo : δ ≤ 1 - x * s := by
        rw [hS] at hx; rw [hδ]; nlinarith [hx.2, hs.2, hs.1]
      have hhi : 1 - x * s ≤ 1 := by nlinarith [hs.1]
      have hw : 0 ≤ s ^ p * (1 - s) ^ q :=
        mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (by linarith [hs.2]) _)
      have hy := rpow_le_bound (r := -c - 1) hδ0 hlo hhi
      have hy0 := Real.rpow_nonneg hb.le (-c - 1)
      rw [norm_mul, Real.norm_of_nonneg hw]
      refine mul_le_mul_of_nonneg_left ?_ hw
      rw [norm_mul, norm_mul, norm_neg, norm_neg, Real.norm_of_nonneg hs.1.le,
        Real.norm_of_nonneg hy0, Real.norm_eq_abs]
      have : s * |c| * (1 - x * s) ^ (-c - 1) ≤ 1 * |c| * (δ ^ (-c - 1) + 1) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg c)) hy hy0
        positivity
      linarith)
    ((W_int hp hq).mul_const _)
    (Filter.Eventually.of_forall fun s hs x hx => by
      rw [uIoc_of_le zero_le_one] at hs
      have hx1 : x < 1 := by rw [hS] at hx; linarith [hx.2, hz.2]
      have hb := base_pos hx1 ⟨hs.1.le, hs.2⟩
      have h1 : HasDerivAt (fun x => 1 - x * s) (-s) x := by
        simpa using ((hasDerivAt_id x).mul_const s).const_sub 1
      have h2 := h1.rpow_const (p := -c) (Or.inl hb.ne')
      have h3 := h2.const_mul (s ^ p * (1 - s) ^ q)
      convert h3 using 2)
  refine key.2.congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  rw [uIcc_of_le zero_le_one] at hs
  rw [← mul_rpow_succ hp hs.1, show -c - 1 = -(c + 1) by ring]
  ring

theorem ode_bracket {a g b z : ℝ} (ha : 0 < a) (hga : a < g) (hz : z ∈ Ioo (0 : ℝ) 1) :
    z * (1 - z) * (b + 1) *
        (∫ s in (0 : ℝ)..1, s ^ (a + 1) * (1 - s) ^ (g - a - 1) * (1 - z * s) ^ (-(b + 2)))
      + (g - (a + b + 1) * z) *
        (∫ s in (0 : ℝ)..1, s ^ a * (1 - s) ^ (g - a - 1) * (1 - z * s) ^ (-(b + 1)))
      - a * (∫ s in (0 : ℝ)..1, s ^ (a - 1) * (1 - s) ^ (g - a - 1) * (1 - z * s) ^ (-b))
      = 0 := by
  have hq : -1 < g - a - 1 := by linarith
  have i2 := (I_int (r := -(b + 2)) (p := a + 1) (by linarith) hq hz.2).const_mul
    (z * (1 - z) * (b + 1))
  have i1 := (I_int (r := -(b + 1)) (p := a) (by linarith) hq hz.2).const_mul
    (g - (a + b + 1) * z)
  have i0 := (I_int (r := -b) (p := a - 1) (by linarith) hq hz.2).const_mul a
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i2 i1,
    ← intervalIntegral.integral_sub (i2.add i1) i0]
  set G : ℝ → ℝ := fun s => -(s ^ a * (1 - s) ^ (g - a) * (1 - z * s) ^ (-(b + 1))) with hG
  have hcont : ContinuousOn G (Icc 0 1) := by
    refine ContinuousOn.neg (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_)
    · exact ContinuousOn.rpow_const (by fun_prop) (fun _ _ => Or.inr ha.le)
    · exact ContinuousOn.rpow_const (by fun_prop) (fun _ _ => Or.inr (by linarith))
    · exact ContinuousOn.rpow_const (by fun_prop) (fun s hs => Or.inl (base_pos hz.2 hs).ne')
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt G
      (z * (1 - z) * (b + 1) * (s ^ (a + 1) * (1 - s) ^ (g - a - 1) * (1 - z * s) ^ (-(b + 2)))
        + (g - (a + b + 1) * z) * (s ^ a * (1 - s) ^ (g - a - 1) * (1 - z * s) ^ (-(b + 1)))
        - a * (s ^ (a - 1) * (1 - s) ^ (g - a - 1) * (1 - z * s) ^ (-b))) s := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hy : 0 < 1 - z * s := base_pos hz.2 ⟨hs.1.le, hs.2.le⟩
    have h1 : HasDerivAt (fun s : ℝ => s ^ a) (a * s ^ (a - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs0.ne')
    have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ (g - a)) (-1 * (g - a) * (1 - s) ^ (g - a - 1)) s :=
      ((hasDerivAt_id s).const_sub 1).rpow_const (Or.inl hs1.ne')
    have h3 : HasDerivAt (fun s : ℝ => (1 - z * s) ^ (-(b + 1)))
        (-z * (-(b + 1)) * (1 - z * s) ^ (-(b + 1) - 1)) s := by
      have h := (((hasDerivAt_id s).const_mul z).const_sub 1).rpow_const (p := -(b + 1))
        (Or.inl hy.ne')
      simpa using h
    have h := ((h1.mul h2).mul h3).neg
    refine h.congr_deriv ?_
    have e1 : s ^ a = s ^ (a - 1) * s := by
      rw [← Real.rpow_add_one hs0.ne']; ring_nf
    have e2 : s ^ (a + 1) = s ^ (a - 1) * s ^ 2 := by
      rw [show a + 1 = (a - 1) + 2 by ring, Real.rpow_add hs0, Real.rpow_two]
    have e3 : (1 - s) ^ (g - a) = (1 - s) ^ (g - a - 1) * (1 - s) := by
      rw [← Real.rpow_add_one hs1.ne']; ring_nf
    have e4 : (1 - z * s) ^ (-(b + 1)) = (1 - z * s) ^ (-(b + 2)) * (1 - z * s) := by
      rw [← Real.rpow_add_one hy.ne']; ring_nf
    have e5 : (1 - z * s) ^ (-b) = (1 - z * s) ^ (-(b + 2)) * (1 - z * s) ^ 2 := by
      rw [show -b = -(b + 2) + 2 by ring, Real.rpow_add hy, Real.rpow_two]
    have e6 : (1 - z * s) ^ (-(b + 1) - 1) = (1 - z * s) ^ (-(b + 2)) := by ring_nf
    simp only [Pi.mul_apply]
    rw [e6, e1, e2, e3, e4, e5]
    ring
  have hint : IntervalIntegrable (fun s : ℝ =>
      z * (1 - z) * (b + 1) * (s ^ (a + 1) * (1 - s) ^ (g - a - 1) * (1 - z * s) ^ (-(b + 2)))
        + (g - (a + b + 1) * z) * (s ^ a * (1 - s) ^ (g - a - 1) * (1 - z * s) ^ (-(b + 1)))
        - a * (s ^ (a - 1) * (1 - s) ^ (g - a - 1) * (1 - z * s) ^ (-b))) volume 0 1 :=
    (i2.add i1).sub i0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  simp only [hG, sub_self, Real.zero_rpow (show g - a ≠ 0 by linarith), Real.zero_rpow ha.ne']
  simp

end

open OMA.S_arxiv_1909_08885_c2 in
theorem hyp_ode {α β γ : ℝ} (ha : 0 < α) (hga : α < γ) :
    ∃ φ1 φ2 : ℝ → ℝ,
      (∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (hypF α β γ) (φ1 z) z) ∧
      (∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ1 (φ2 z) z) ∧
      (∀ z ∈ Set.Ioo (0 : ℝ) 1,
        z * (1 - z) * φ2 z + (γ - (α + β + 1) * z) * φ1 z - α * β * hypF α β γ z = 0) := by
  set K : ℝ := Real.Gamma γ / (Real.Gamma α * Real.Gamma (γ - α)) with hK
  have hq : -1 < γ - α - 1 := by linarith
  refine ⟨fun z => K * (β * ∫ s in (0 : ℝ)..1,
      s ^ α * (1 - s) ^ (γ - α - 1) * (1 - z * s) ^ (-(β + 1))),
    fun z => K * (β * ((β + 1) * ∫ s in (0 : ℝ)..1,
      s ^ (α + 1) * (1 - s) ^ (γ - α - 1) * (1 - z * s) ^ (-(β + 2)))), ?_, ?_, ?_⟩
  · intro z hz
    have h := D' (p := α - 1) (q := γ - α - 1) (c := β) (by linarith) hq hz
    rw [show α - 1 + 1 = α by ring] at h
    exact h.const_mul K
  · intro z hz
    have h := D' (p := α) (q := γ - α - 1) (c := β + 1) (by linarith) hq hz
    rw [show β + 1 + 1 = β + 2 by ring] at h
    exact (h.const_mul β).const_mul K
  · intro z hz
    have hb := ode_bracket (b := β) ha hga hz
    simp only [hypF]
    rw [← hK]
    linear_combination (K * β) * hb

end OMA.P1909c2

open OMA.S_arxiv_1909_08885_c2 in
theorem parent_main :
    ∀ (n : ℕ) (A ρ β lam : ℝ) (φ φ1 φ2 : ℝ → ℝ), 0 ≤ lam →
    (∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ1 z) z) →
    (∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ1 (φ2 z) z) →
    ((∀ t r : ℝ, 0 < t → 0 < r → r < t + lam →
        deriv (fun s => deriv (fun s' => Phi β lam φ s' r) s) t
          - A / r * deriv (fun s => Phi β lam φ s r) t
          - deriv (fun s => deriv (fun s' => Phi β lam φ t s') s) r
          - ((n : ℝ) - 1 + 2 * ρ) / r * deriv (fun s => Phi β lam φ t s) r = 0) ↔
      (∀ z ∈ Set.Ioo (0 : ℝ) 1,
        z * (1 - z) * φ2 z
          + (((n : ℝ) - 1 + 2 * ρ) - (((n : ℝ) + A - 1 + 2 * ρ) / 2 + β + 1) * z) * φ1 z
          - ((n : ℝ) + A - 1 + 2 * ρ) / 2 * β * φ z = 0)) := by
  intro n A ρ β lam φ φ1 φ2 hlam hφ hφ1
  open OMA.S_arxiv_1909_08885_c2 OMA.P1909c2 in
  have key : ∀ t r u z : ℝ, 0 < r → r < t + lam → t + r + lam = u → 2 * r / u = z →
      deriv (deriv fun s => Phi β lam φ s r) t - A / r * deriv (fun s => Phi β lam φ s r) t
        - deriv (deriv fun s => Phi β lam φ t s) r - (n - 1 + 2 * ρ) / r * deriv (fun s => Phi β lam φ t s) r
      = -2 * u ^ (-β) / (r * u) * (z * (1 - z) * φ2 z
        + ((n - 1 + 2 * ρ) - ((n + A - 1 + 2 * ρ) / 2 + β + 1) * z) * φ1 z - (n + A - 1 + 2 * ρ) / 2 * β * φ z) := by
    rintro t r u z hr hrt rfl rfl
    unfold Phi
    obtain ⟨h1, h2⟩ := D β hφ hφ1 (Ioi_mem_nhds (by linarith : r - lam < t))
      (fun y => ((hasDerivAt_id' y).add_const r).add_const lam) (fun y => hasDerivAt_const y (2 * r))
      fun y (hy : r - lam < y) => ⟨by linarith, mem hr (by linarith)⟩
    obtain ⟨h3, h4⟩ := D β hφ hφ1 (Ioo_mem_nhds hr hrt)
      (fun y => ((hasDerivAt_id' y).const_add t).add_const lam) (fun y => (hasDerivAt_id' y).const_mul 2)
      fun y hy => ⟨by linarith [hy.1, hy.2], mem hy.1 hy.2⟩
    rw [h1, h2, h3, h4]
    have hu : 0 < t + r + lam := by linarith
    field_simp
    ring
  constructor
  · intro H z ⟨hz0, hz1⟩
    have hr : 0 < z * (lam + 1) := by positivity
    have hrt : z * (lam + 1) < (lam + 1) * (2 - z) - lam + lam := by nlinarith
    have h := H _ _ (by nlinarith) hr hrt
    rw [key _ _ (2 * (lam + 1)) z hr hrt (by ring) (by field_simp)] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  · intro H t r _ hr hrt
    rw [key _ _ _ _ hr hrt rfl rfl, H _ (OMA.P1909c2.mem hr hrt), mul_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_08885_c2.main := by
  refine ⟨parent_main, ?_⟩
  intro n A ρ β hα hA
  obtain ⟨φ1, φ2, h1, h2, h3⟩ := OMA.P1909c2.hyp_ode (β := β) (γ := (n : ℝ) - 1 + 2 * ρ) hα (by linarith)
  refine ⟨φ1, φ2, h1, h2, fun z hz => by have := h3 z hz; linear_combination this, ?_⟩
  intro lam hlam t r ht hr htr
  exact (parent_main n A ρ β lam _ φ1 φ2 hlam h1 h2).mpr
    (fun z hz => by have := h3 z hz; linear_combination this) t r ht hr htr
