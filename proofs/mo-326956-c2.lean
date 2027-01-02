import OMAStatements.S_mo_326956_c2
import Mathlib

namespace LV326956
open OMA.S_mo_326956_c2 Complex MeasureTheory

lemma summ1 {c : ℝ} (hc : 0 < c) : Summable fun k : ℤ => Real.exp (-(c * (k : ℝ) ^ 2)) := by
  have h1 : Summable fun k : ℕ => Real.exp (-(c * (k : ℝ) ^ 2)) := by
    have h := Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hc)
    refine h.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun k => Real.exp_le_exp.2 ?_
    have : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    nlinarith
  exact Summable.of_nat_of_neg (by simpa using h1) (by simpa using h1)

lemma summ2 {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Summable fun k : ℤ => Real.exp (-(c * (a + (k : ℝ)) ^ 2)) := by
  refine ((summ1 (half_pos hc)).mul_left (Real.exp (c * a ^ 2))).of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le) fun k => ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg hc.le (sq_nonneg (2 * a + k))]

/-- integral of an exponential over a period -/
lemma per_int (n : ℤ) : ∫ x in (0 : ℝ)..1, exp (2 * Real.pi * I * n * x) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · have hc : (2 * Real.pi * I * n : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, h]
    rw [integral_exp_mul_complex hc]
    have : exp (2 * Real.pi * I * n * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show (2 * Real.pi * I * n * ((1 : ℝ) : ℂ) : ℂ) = n * (2 * Real.pi * I) by push_cast; ring]
      exact exp_int_mul_two_pi_mul_I n
    rw [this]; simp

lemma nrm (r : ℤ) (x : ℝ) : ‖exp (2 * Real.pi * I * r * x)‖ = 1 := by
  rw [show (2 * Real.pi * I * r * x : ℂ) = ((2 * Real.pi * r * x : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

/-- Parseval for two absolutely convergent trigonometric series -/
lemma parseval (a b : ℤ → ℂ) (r r' : ℤ → ℤ) (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖) :
    ∫ x in (0 : ℝ)..1, (∑' k, a k * exp (2 * Real.pi * I * r k * x)) *
      (starRingEnd ℂ) (∑' k, b k * exp (2 * Real.pi * I * r' k * x)) =
    ∑' p : ℤ × ℤ, a p.1 * (starRingEnd ℂ) (b p.2) * if r p.1 = r' p.2 then 1 else 0 := by
  let F : ℤ × ℤ → ℝ → ℂ := fun p x => a p.1 * (starRingEnd ℂ) (b p.2) *
    exp (2 * Real.pi * I * ((r p.1 - r' p.2 : ℤ) : ℂ) * x)
  have e1 : ∀ x : ℝ, (∑' k, a k * exp (2 * Real.pi * I * r k * x)) *
      (starRingEnd ℂ) (∑' k, b k * exp (2 * Real.pi * I * r' k * x)) = ∑' p, F p x := by
    intro x
    rw [Complex.conj_tsum, tsum_mul_tsum_of_summable_norm]
    · refine tsum_congr fun p => ?_
      simp only [F]
      rw [(starRingEnd ℂ).map_mul, ← Complex.exp_conj]
      have : (starRingEnd ℂ) (2 * Real.pi * I * r' p.2 * x) = -(2 * Real.pi * I * r' p.2 * x) := by
        simp only [map_mul, conj_I, conj_ofReal, map_intCast, map_ofNat]; ring
      rw [this]
      have h2 : exp (2 * Real.pi * I * ((r p.1 - r' p.2 : ℤ) : ℂ) * x) =
          exp (2 * Real.pi * I * r p.1 * x) * exp (-(2 * Real.pi * I * r' p.2 * x)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [h2]; ring
    · simpa only [norm_mul, nrm, mul_one] using ha
    · simpa only [RCLike.norm_conj, norm_mul, nrm, mul_one] using hb
  simp_rw [e1]
  have hn : ∀ p x, ‖F p x‖ = ‖a p.1‖ * ‖b p.2‖ := fun p x => by
    simp only [F, norm_mul, nrm, RCLike.norm_conj, mul_one]
  have hs : Summable fun p : ℤ × ℤ => ‖a p.1‖ * ‖b p.2‖ :=
    ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hc : ∀ p, Continuous (F p) := fun p => by fun_prop
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (F := F)
    (fun p => (hc p).integrableOn_Ioc) (by simpa [hn] using hs)
  rw [← h.tsum_eq]
  refine tsum_congr fun p => ?_
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simp only [F]
  rw [intervalIntegral.integral_const_mul, per_int]
  simp only [sub_eq_zero]

/-- unfolding -/
lemma unfold_int {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ s in (0 : ℝ)..1, ∑' k : ℤ, Real.exp (-(c * (s + a + k) ^ 2)) = Real.sqrt (Real.pi / c) := by
  have h0 : Integrable fun u : ℝ => Real.exp (-(c * (u + a) ^ 2)) := by
    have := (integrable_exp_neg_mul_sq hc).comp_add_right a
    simpa only [neg_mul] using this
  have h1 := h0.hasSum_intervalIntegral_comp_add_int
  have e : ∫ u : ℝ, Real.exp (-(c * (u + a) ^ 2)) = Real.sqrt (Real.pi / c) := by
    rw [integral_add_right_eq_self (fun u : ℝ => Real.exp (-(c * u ^ 2))) a, ← integral_gaussian c]
    simp only [neg_mul]
  rw [e] at h1
  simp only [intervalIntegral.integral_of_le zero_le_one] at h1 ⊢
  have h2 := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (F := fun (k : ℤ) (s : ℝ) => Real.exp (-(c * (s + k + a) ^ 2)))
    (fun p => (by fun_prop : Continuous _).integrableOn_Ioc)
    (by simpa only [Real.norm_eq_abs, Real.abs_exp] using h1.summable)
  rw [h1.unique h2]
  refine integral_congr_ae (ae_of_all _ fun s => tsum_congr fun k => ?_)
  ring_nf

/-- Fourier coefficients of the numerator on the line with parameter s -/
noncomputable def A (N m : ℕ) (τ : ℂ) (s : ℝ) (k : ℤ) : ℂ :=
  exp (2 * Real.pi * I * (τ * (((charge N m k : ℝ) ^ 2 / (4 * N) + charge N m k * s : ℝ) : ℂ)))

lemma ch_eq (N m : ℕ) (τ : ℂ) (s x : ℝ) : ch N m τ (x + s * τ) =
    (∑' k : ℤ, A N m τ s k * exp (2 * Real.pi * I * charge N m k * x)) / ModularForm.eta τ := by
  unfold ch
  congr 1
  refine tsum_congr fun k => ?_
  rw [A, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma A_norm (N m : ℕ) (τ : ℂ) (s : ℝ) (k : ℤ) (hN : 1 ≤ N) :
    ‖A N m τ s k‖ ^ 2 * Real.exp (-(4 * Real.pi * N * τ.im * s ^ 2)) =
      Real.exp (-(4 * Real.pi * N * τ.im * (s + m / (2 * N) + k) ^ 2)) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have h1 : ∀ R : ℝ, (2 * Real.pi * I * (τ * (R : ℂ)) : ℂ).re = -(2 * Real.pi * τ.im * R) := by
    intro R
    have : (2 * Real.pi * I * (τ * (R : ℂ)) : ℂ) = ((2 * Real.pi * R : ℝ) : ℂ) * (I * τ) := by
      push_cast; ring
    rw [this, re_ofReal_mul]
    simp; ring
  rw [A, norm_exp, h1, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  simp only [charge]
  push_cast
  field_simp
  ring

lemma A_summ (N m : ℕ) (τ : ℂ) (s : ℝ) (hN : 1 ≤ N) (ht : 0 < τ.im) :
    Summable fun k => ‖A N m τ s k‖ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < 2 * Real.pi * N * τ.im := by positivity
  refine ((summ2 hc (s + m / (2 * N))).mul_left (Real.exp (2 * Real.pi * N * τ.im * s ^ 2))).congr
    fun k => ?_
  have h := A_norm N m τ s k hN
  have h2 : ‖A N m τ s k‖ ^ 2 = (Real.exp (2 * Real.pi * N * τ.im * s ^ 2) *
      Real.exp (-(2 * Real.pi * N * τ.im * (s + m / (2 * N) + k) ^ 2))) ^ 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_eq_iff (Real.exp_pos _).ne'] at h
    rw [h, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  exact ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h2).symm

theorem all (N : ℕ) (τ : ℂ) (hN : 1 ≤ N) (ht : 0 < τ.im) (m m' : ℕ) (hm : m < 2 * N) (hm' : m' < 2 * N) :
    OMA.S_mo_326956_c2.inner N τ (ch N m τ) (ch N m' τ) =
      if m = m' then ((1 / (Real.sqrt (4 * N * τ.im) * ‖ModularForm.eta τ‖ ^ 2) : ℝ) : ℂ) else 0 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < 4 * Real.pi * N * τ.im := by positivity
  set η := ModularForm.eta τ with hη
  have hx : ∀ s : ℝ, ∫ x in (0 : ℝ)..1, ch N m τ (x + s * τ) * (starRingEnd ℂ) (ch N m' τ (x + s * τ)) *
      (Real.exp (-(4 * Real.pi * N * τ.im * s ^ 2)) : ℂ) =
      (∑' p : ℤ × ℤ, A N m τ s p.1 * (starRingEnd ℂ) (A N m' τ s p.2) *
        if charge N m p.1 = charge N m' p.2 then 1 else 0) *
      ((Real.exp (-(4 * Real.pi * N * τ.im * s ^ 2)) : ℂ) / (‖η‖ ^ 2 : ℝ)) := by
    intro s
    rw [← parseval _ _ _ _ (A_summ N m τ s hN ht) (A_summ N m' τ s hN ht),
      ← intervalIntegral.integral_mul_const]
    congr 1
    funext x
    rw [ch_eq, ch_eq, map_div₀, ← hη]
    have : ((‖η‖ ^ 2 : ℝ) : ℂ) = η * (starRingEnd ℂ) η := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this, div_mul_div_comm]
    ring
  unfold OMA.S_mo_326956_c2.inner
  simp_rw [hx]
  split_ifs with h
  · subst h
    have hinj : ∀ k l, charge N m k = charge N m l ↔ k = l := by
      intro k l
      unfold charge
      have : (2 * N : ℤ) ≠ 0 := by positivity
      constructor
      · intro h
        exact mul_left_cancel₀ this (by linarith)
      · rintro rfl; rfl
    have e : ∀ s : ℝ, (∑' p : ℤ × ℤ, A N m τ s p.1 * (starRingEnd ℂ) (A N m τ s p.2) *
        if charge N m p.1 = charge N m p.2 then 1 else 0) *
        ((Real.exp (-(4 * Real.pi * N * τ.im * s ^ 2)) : ℂ) / (‖η‖ ^ 2 : ℝ)) =
        (((∑' k : ℤ, Real.exp (-(4 * Real.pi * N * τ.im * (s + m / (2 * N) + k) ^ 2))) / ‖η‖ ^ 2 : ℝ) : ℂ) := by
      intro s
      have hi : Function.Injective fun k : ℤ => (k, k) := fun a b h => congrArg Prod.fst h
      rw [← hi.tsum_eq]
      · simp only [if_true, mul_one]
        rw [Complex.ofReal_div, Complex.ofReal_tsum, mul_div_assoc', ← tsum_mul_right]
        congr 1
        refine tsum_congr fun k => ?_
        rw [← A_norm N m τ s k hN, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      · rintro ⟨k, l⟩ hkl
        by_cases hk : k = l
        · subst hk; exact ⟨k, rfl⟩
        · exact absurd (by simp [hinj, hk]) hkl
    simp_rw [e]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_div, unfold_int hc]
    congr 1
    have : Real.pi / (4 * Real.pi * N * τ.im) = (4 * N * τ.im)⁻¹ := by
      have := Real.pi_ne_zero
      field_simp
    rw [this, Real.sqrt_inv]
    field_simp
  · have hne : ∀ k l, charge N m k ≠ charge N m' l := by
      intro k l he
      unfold charge at he
      apply h
      have h1 : ((m : ℤ) + 2 * N * k) % (2 * N) = ((m' : ℤ) + 2 * N * l) % (2 * N) := by rw [he]
      rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega),
        Int.emod_eq_of_lt (by omega) (by omega)] at h1
      exact_mod_cast h1
    simp [hne]

end LV326956

theorem OMA.solution : type_of% @OMA.S_mo_326956_c2.main := LV326956.all
