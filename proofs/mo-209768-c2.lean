import OMAStatements.S_mo_209768_c2
import Mathlib

namespace W209768
open OMA.S_mo_209768_c2 Filter Topology

lemma one_add_pos (y : ℝ) : 0 < 1 + y ^ 2 := by positivity

lemma cont_d {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  ((contDiff_infty_iff_deriv (𝕜 := ℝ)).1 hf).2

lemma cont_sq {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous fun t => Real.sqrt (1 + deriv f t ^ 2) := by
  have := (cont_d hf).continuous
  fun_prop

lemma arc_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) :
    HasDerivAt (arc f) (Real.sqrt (1 + deriv f x ^ 2)) x :=
  intervalIntegral.integral_hasDerivAt_right ((cont_sq hf).intervalIntegrable _ _)
    (cont_sq hf).aestronglyMeasurable.stronglyMeasurableAtFilter (cont_sq hf).continuousAt

lemma one_le_sq (y : ℝ) : 1 ≤ Real.sqrt (1 + y ^ 2) := by
  rw [Real.one_le_sqrt]; nlinarith [sq_nonneg y]

lemma arc_surj {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Function.Surjective (arc f) := by
  have hc : Continuous (arc f) := continuous_iff_continuousAt.2 fun x => (arc_deriv hf x).continuousAt
  have hm : Monotone fun x => arc f x - x := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun x => Real.sqrt (1 + deriv f x ^ 2) - 1)
    · intro x; exact (arc_deriv hf x).sub (hasDerivAt_id x)
    · intro x; have := one_le_sq (deriv f x); simp only [Pi.zero_apply]; linarith
  have h0 : arc f 0 = 0 := by simp [arc]
  apply hc.surjective
  · refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with x hx
    have := hm hx; simp only [h0] at this; simp only [id]; linarith
  · refine tendsto_atBot_mono' _ ?_ tendsto_id
    filter_upwards [eventually_le_atBot 0] with x hx
    have := hm hx; simp only [h0] at this; simp only [id]; linarith

lemma int_lt {f g : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : Continuous g) (h : IsNext f g) (a b : ℝ) :
    |∫ s in a..b, g s| < Real.pi := by
  obtain ⟨p, rfl⟩ := arc_surj hf a
  obtain ⟨q, rfl⟩ := arc_surj hf b
  rw [← intervalIntegral.integral_comp_mul_deriv (fun x _ => arc_deriv hf x) (cont_sq hf).continuousOn hg]
  have hd := (cont_d hf)
  have e : ∀ x, (g ∘ arc f) x * Real.sqrt (1 + deriv f x ^ 2) = deriv (deriv f) x / (1 + deriv f x ^ 2) := by
    intro x
    have hp := one_add_pos (deriv f x)
    have hs : 0 < Real.sqrt (1 + deriv f x ^ 2) := Real.sqrt_pos.2 hp
    have : (1 + deriv f x ^ 2) ^ (3 / 2 : ℝ) = (1 + deriv f x ^ 2) * Real.sqrt (1 + deriv f x ^ 2) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp, Real.rpow_one]
    simp only [Function.comp, h x, this]
    field_simp
  simp only [e]
  have hi : ∫ x in p..q, deriv (deriv f) x / (1 + deriv f x ^ 2)
      = Real.arctan (deriv f q) - Real.arctan (deriv f p) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.arctan (deriv f x))
    · intro x _
      have := ((hd.differentiable (by simp)) x).hasDerivAt.arctan
      refine this.congr_deriv ?_
      rw [one_div, div_eq_inv_mul]
    · apply Continuous.intervalIntegrable
      have h1 := hd.continuous
      have h2 := (cont_d hd).continuous
      exact h2.div (by fun_prop) fun x => (one_add_pos _).ne'
  rw [hi, abs_lt]
  have := Real.arctan_lt_pi_div_two (deriv f q)
  have := Real.arctan_lt_pi_div_two (deriv f p)
  have := Real.neg_pi_div_two_lt_arctan (deriv f q)
  have := Real.neg_pi_div_two_lt_arctan (deriv f p)
  constructor <;> linarith

lemma slope {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x y : ℝ) (hxy : x < y) :
    ∃ c ∈ Set.Ioo x y, f y - f x = deriv f c * (y - x) := by
  obtain ⟨c, hc, e⟩ := exists_deriv_eq_slope f hxy hf.continuous.continuousOn
    (hf.differentiable (by simp)).differentiableOn
  refine ⟨c, hc, ?_⟩
  rw [e, div_mul_cancel₀ _ (sub_pos.2 hxy).ne']

/-- a nonnegative convex function with integrals below `π` is zero -/
lemma zero_of_nonneg {f g : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (h : IsNext f g)
    (hb : ∀ a b : ℝ, |∫ s in a..b, f s| < Real.pi) (h0 : ∀ s, 0 ≤ f s) (h1 : ∀ s, 0 ≤ g s) : f = 0 := by
  have h2 : ∀ x, 0 ≤ deriv (deriv f) x := by
    intro x
    have := h1 (arc f x)
    rw [h x] at this
    have hp : 0 < (1 + deriv f x ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (one_add_pos _) _
    by_contra hn
    push Not at hn
    exact absurd this (not_le.2 (div_neg_of_neg_of_pos hn hp))
  have hm : Monotone (deriv f) := monotone_of_deriv_nonneg ((cont_d hf).differentiable (by simp)) h2
  funext x0
  by_contra hne
  have hpos : 0 < f x0 := lt_of_le_of_ne (h0 x0) (Ne.symm hne)
  have hL : 0 < Real.pi / f x0 := div_pos Real.pi_pos hpos
  have key : ∀ a b, a ≤ b → b - a = Real.pi / f x0 → (∀ x ∈ Set.Icc a b, f x0 ≤ f x) → False := by
    intro a b hab hlen hle
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab (continuous_const.intervalIntegrable a b) (hf.continuous.intervalIntegrable a b)
      (f := fun _ => f x0) hle
    rw [intervalIntegral.integral_const, hlen, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
    exact absurd (hb a b) (not_lt.2 (this.trans (le_abs_self _)))
  rcases le_total 0 (deriv f x0) with hd | hd
  · refine key x0 (x0 + Real.pi / f x0) (by linarith) (by ring) fun x hx => ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · exact le_rfl
    obtain ⟨c, hc, e⟩ := slope hf _ _ hlt
    have := mul_nonneg (hd.trans (hm hc.1.le)) (sub_pos.2 hlt).le
    linarith
  · refine key (x0 - Real.pi / f x0) x0 (by linarith) (by ring) fun x hx => ?_
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact le_rfl
    obtain ⟨c, hc, e⟩ := slope hf _ _ hlt
    have := mul_nonpos_of_nonpos_of_nonneg ((hm hc.2.le).trans hd) (sub_pos.2 hlt).le
    linarith

lemma arc_neg (f : ℝ → ℝ) : arc (fun x => - f x) = arc f := by
  funext x; simp [arc, deriv.fun_neg]

lemma next_neg {f g : ℝ → ℝ} (h : IsNext f g) : IsNext (fun x => - f x) (fun x => - g x) := by
  intro x
  have e : deriv (fun x => - f x) = fun x => - deriv f x := by funext y; simp [deriv.fun_neg]
  rw [arc_neg, e]
  simp only [h x]
  simp [deriv.fun_neg, neg_div]

lemma zero_of_nonpos {f g : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (h : IsNext f g)
    (hb : ∀ a b : ℝ, |∫ s in a..b, f s| < Real.pi) (h0 : ∀ s, f s ≤ 0) (h1 : ∀ s, g s ≤ 0) : f = 0 := by
  have := zero_of_nonneg (f := fun x => - f x) (g := fun x => - g x) hf.neg (next_neg h)
    (by intro a b; simpa using hb a b) (by intro s; simpa using h0 s) (by intro s; simpa using h1 s)
  funext x
  have := congrFun this x
  simpa using this

lemma next_zero {g : ℝ → ℝ} (h : IsNext 0 g) : g = 0 := by
  funext s
  obtain ⟨x, rfl⟩ := arc_surj (f := 0) contDiff_const s
  rw [h x]
  have : deriv (0 : ℝ → ℝ) = fun _ => 0 := by funext y; simp
  simp [this]

lemma stay {f : ℕ → ℝ → ℝ} (hn : ∀ n, IsNext (f n) (f (n + 1))) (n : ℕ) (h : f n = 0) :
    ∀ m, n ≤ m → f m = 0 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact next_zero (ih ▸ hn m)

end W209768

open W209768 OMA.S_mo_209768_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_209768_c2.main := by
  intro f hf hn
  have A : ∀ n, ∀ a b : ℝ, |∫ s in a..b, f (n + 1) s| < Real.pi :=
    fun n a b => int_lt (hf n) (hf (n + 1)).continuous (hn n) a b
  have C : ∀ n, ((∀ s, 0 ≤ f (n + 1) s) ∧ (∀ s, 0 ≤ f (n + 2) s)) ∨
      ((∀ s, f (n + 1) s ≤ 0) ∧ (∀ s, f (n + 2) s ≤ 0)) → ∀ m, n + 1 ≤ m → f m = 0 := by
    rintro n (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact stay hn _ (zero_of_nonneg (hf _) (hn _) (A n) h1 h2)
    · exact stay hn _ (zero_of_nonpos (hf _) (hn _) (A n) h1 h2)
  refine ⟨A, ?_, C, ?_⟩
  · intro φ hφ g hg
    have B : ∀ a b : ℝ, |∫ s in a..b, g s| ≤ Real.pi := by
      intro a b
      have ht : Tendsto (fun k => ∫ s in a..b, f (φ k) s) atTop (𝓝 (∫ s in a..b, g s)) := by
        apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
        · exact Eventually.of_forall fun k => (hf _).continuous.continuousOn
        · exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_uIcc).1
            hg.tendstoLocallyUniformlyOn
      refine le_of_tendsto ht.abs ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      obtain ⟨m, hm⟩ : ∃ m, φ k = m + 1 := ⟨φ k - 1, by have := hφ.le_apply (x := k); omega⟩
      rw [hm]; exact (A m a b).le
    refine ⟨B, ?_⟩
    rintro c rfl
    by_contra hc
    have := B 0 ((Real.pi + 1) / c)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, div_mul_cancel₀ _ hc,
      abs_of_pos (by positivity)] at this
    linarith
  · intro p hp hcyc hne
    have per : ∀ k, f (p + k) = f k := by
      intro k
      induction k with
      | zero => simpa using hcyc
      | succ k ih =>
        funext s
        obtain ⟨x, rfl⟩ := arc_surj (hf k) s
        have h1 := hn k x
        have h2 := hn (p + k) x
        rw [ih] at h2
        rw [h1]; exact h2
    have per2 : ∀ k, ∃ i < p, f k = f i := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        by_cases hk : k < p
        · exact ⟨k, hk, rfl⟩
        · obtain ⟨i, hi, e⟩ := ih (k - p) (by omega)
          refine ⟨i, hi, ?_⟩
          rw [← e, ← per (k - p)]; congr 1; omega
    have fin : f p ≠ 0 := hcyc ▸ hne
    constructor
    · by_contra hh
      push Not at hh
      have all : ∀ k s, 0 ≤ f k s := fun k s => by obtain ⟨i, hi, e⟩ := per2 k; rw [e]; exact hh i hi s
      exact fin (C 0 (Or.inl ⟨all _, all _⟩) p hp)
    · by_contra hh
      push Not at hh
      have all : ∀ k s, f k s ≤ 0 := fun k s => by obtain ⟨i, hi, e⟩ := per2 k; rw [e]; exact hh i hi s
      exact fin (C 0 (Or.inr ⟨all _, all _⟩) p hp)
