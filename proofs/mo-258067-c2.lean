import OMAStatements.S_mo_258067_c2
import Mathlib

namespace OMA.S_mo_258067_c2

theorem cot_sub' {a b : ℝ} (ha : Real.sin a ≠ 0) (hb : Real.sin b ≠ 0) :
    Real.cot a - Real.cot b = Real.sin (b - a) / (Real.sin a * Real.sin b) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_sub]
  field_simp

theorem cot_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < Real.pi) : Real.cot b < Real.cot a := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have h2 := Real.sin_pos_of_pos_of_lt_pi (ha.trans hab) hb
  have h3 := Real.sin_pos_of_pos_of_lt_pi (x := b - a) (by linarith) (by linarith)
  have := cot_sub' h1.ne' h2.ne'
  have : 0 < Real.sin (b - a) / (Real.sin a * Real.sin b) := by positivity
  linarith

theorem cot_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi) : Real.cot b ≤ Real.cot a := by
  rcases hab.eq_or_lt with h | h
  · rw [h]
  · exact (cot_lt ha h hb).le

theorem cot_neg' (a : ℝ) : Real.cot (-a) = -Real.cot a := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_neg, Real.cos_neg, div_neg]

theorem cot_pi (a : ℝ) (k : ℤ) : Real.cot (a + k * Real.pi) = Real.cot a := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]
  rcases Int.even_or_odd k with h | h
  · rw [h.neg_one_zpow]; simp
  · rw [h.neg_one_zpow]; simp

theorem cot_sum {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u + v < Real.pi) :
    Real.cot u + Real.cot v - 2 * Real.cot ((u + v) / 2) =
      Real.sin (u + v) * Real.sin ((u - v) / 2) ^ 2 / (Real.sin ((u + v) / 2) ^ 2 * (Real.sin u * Real.sin v)) := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have h2 := Real.sin_pos_of_pos_of_lt_pi hv (by linarith)
  have h3 := Real.sin_pos_of_pos_of_lt_pi (x := (u + v) / 2) (by linarith) (by linarith)
  have e1 : Real.cot u + Real.cot v = Real.sin (u + v) / (Real.sin u * Real.sin v) := by
    have := cot_sub' (a := u) (b := -v) h1.ne' (by rw [Real.sin_neg]; linarith)
    rw [cot_neg', Real.sin_neg, show -v - u = -(u + v) by ring, Real.sin_neg, mul_neg, neg_div_neg_eq] at this
    linarith
  have e2 : 2 * Real.cot ((u + v) / 2) = Real.sin (u + v) / Real.sin ((u + v) / 2) ^ 2 := by
    rw [show Real.sin (u + v) = Real.sin (2 * ((u + v) / 2)) by ring_nf, Real.sin_two_mul, Real.cot_eq_cos_div_sin]
    field_simp
  have e3 : Real.sin u * Real.sin v = Real.sin ((u + v) / 2) ^ 2 - Real.sin ((u - v) / 2) ^ 2 := by
    have a1 : u = (u + v) / 2 + (u - v) / 2 := by ring
    have a2 : v = (u + v) / 2 - (u - v) / 2 := by ring
    generalize (u + v) / 2 = a at *
    generalize (u - v) / 2 = b at *
    rw [a1, a2, Real.sin_add, Real.sin_sub]
    have c1 := Real.sin_sq_add_cos_sq a
    have c2 := Real.sin_sq_add_cos_sq b
    linear_combination Real.sin a ^ 2 * c2 - Real.sin b ^ 2 * c1
  rw [e1, e2]
  have h4 : Real.sin u * Real.sin v ≠ 0 := by positivity
  rw [eq_div_iff (by positivity), sub_mul]
  field_simp
  rw [e3]; ring

theorem cot_sum_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u + v < Real.pi) :
    2 * Real.cot ((u + v) / 2) ≤ Real.cot u + Real.cot v := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have h2 := Real.sin_pos_of_pos_of_lt_pi hv (by linarith)
  have h3 := Real.sin_pos_of_pos_of_lt_pi (x := (u + v) / 2) (by linarith) (by linarith)
  have h4 := Real.sin_pos_of_pos_of_lt_pi (x := (u + v)) (by linarith) (by linarith)
  have := cot_sum hu hv huv
  have : 0 ≤ Real.sin (u + v) * Real.sin ((u - v) / 2) ^ 2 /
    (Real.sin ((u + v) / 2) ^ 2 * (Real.sin u * Real.sin v)) := by positivity
  linarith

theorem cot_sum_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u + v < Real.pi)
    (h : Real.cot u + Real.cot v = 2 * Real.cot ((u + v) / 2)) : u = v := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have h2 := Real.sin_pos_of_pos_of_lt_pi hv (by linarith)
  have h3 := Real.sin_pos_of_pos_of_lt_pi (x := (u + v) / 2) (by linarith) (by linarith)
  have h4 := Real.sin_pos_of_pos_of_lt_pi (x := (u + v)) (by linarith) (by linarith)
  have h5 := cot_sum hu hv huv
  rw [h, sub_self, eq_comm, div_eq_zero_iff] at h5
  have h6 : Real.sin ((u - v) / 2) = 0 := by
    rcases h5 with h5 | h5
    · rcases mul_eq_zero.1 h5 with h | h
      · exact absurd h h4.ne'
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
    · exact absurd h5 (by positivity)
  have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h6
  linarith

theorem proj_pt (t a : ℝ) : proj (pt t) (pt a) = 2 * Real.cot ((a - t) / 2) := by
  have e1 : (pt a * star (pt t)).im = Real.sin (a - t) := by
    simp [pt, Real.sin_sub]; ring
  have e2 : (pt a * star (pt t)).re = Real.cos (a - t) := by
    simp [pt, Real.cos_sub]
  rw [proj, e1, e2, Real.cot_eq_cos_div_sin]
  generalize hb : (a - t) / 2 = b
  have : a - t = 2 * b := by rw [← hb]; ring
  rw [this, Real.sin_two_mul, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq b
  rw [show 1 - (2 * Real.cos b ^ 2 - 1) = 2 * Real.sin b ^ 2 by linarith]
  by_cases h : Real.sin b = 0
  · simp [h]
  · field_simp

theorem exists_pt (s : ℂ) (h : ‖s‖ = 1) : ∃ t, s = pt t := by
  refine ⟨s.arg, ?_⟩
  have h0 : s ≠ 0 := by intro h'; simp [h'] at h
  apply Complex.ext
  · simp [pt, Complex.cos_arg h0, h]
  · simp [pt, Complex.sin_arg, h]

section
variable {m : ℕ} {θ : ℤ → ℝ} (hm : 2 ≤ m) (hθ : StrictMono θ) (hp : ∀ i, θ (i + m) = θ i + 2 * Real.pi)
include hp

theorem per (i k : ℤ) : θ (i + k * m) = θ i + k * (2 * Real.pi) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => 
    have := hp (i + n * m)
    rw [ih] at this
    rw [show i + ((n : ℤ) + 1) * m = i + n * m + m by ring, this]; push_cast; ring
  | pred n ih =>
    have := hp (i + (-(n : ℤ) - 1) * m)
    rw [show i + (-(n : ℤ) - 1) * m + m = i + -(n : ℤ) * m by ring, ih] at this
    push_cast at this ⊢; linarith

include hm hθ
theorem gap_lt (i : ℤ) : θ (i + 1) - θ i < 2 * Real.pi := by
  have : θ (i + 1) < θ (i + m) := hθ (by omega)
  rw [hp] at this; linarith

theorem vol_eq (i : ℤ) (t : ℝ) (h1 : θ i < t) (h2 : t < θ (i + 1)) :
    vol (pt t) (Set.range fun k => pt (θ k)) =
      ENNReal.ofReal (2 * Real.cot ((t - θ i) / 2) + 2 * Real.cot ((θ (i + 1) - t) / 2)) := by
  have hL : proj (pt t) (pt (θ i)) = -(2 * Real.cot ((t - θ i) / 2)) := by
    rw [proj_pt, show (θ i - t) / 2 = -((t - θ i) / 2) by ring, cot_neg']; ring
  have hR := proj_pt t (θ (i + 1))
  have hg := gap_lt hm hθ hp i
  have hb : ∀ k, -(2 * Real.cot ((t - θ i) / 2)) ≤ proj (pt t) (pt (θ k)) ∧
      proj (pt t) (pt (θ k)) ≤ 2 * Real.cot ((θ (i + 1) - t) / 2) := by
    intro k
    have hm0 : (0 : ℤ) < m := by omega
    have r1 := Int.emod_nonneg (k - (i + 1)) hm0.ne'
    have r2 := Int.emod_lt_of_pos (k - (i + 1)) hm0
    have r3 := Int.emod_add_mul_ediv (k - (i + 1)) m
    generalize (k - (i + 1)) % m = r at r1 r2 r3
    generalize (k - (i + 1)) / m = q at r3
    have hk : k = i + 1 + r + q * m := by linarith
    have hle1 : θ (i + 1) ≤ θ (i + 1 + r) := hθ.monotone (by omega)
    have hle2 : θ (i + 1 + r) ≤ θ (i + m) := hθ.monotone (by omega)
    rw [hp] at hle2
    rw [proj_pt, hk, per hp, show (θ (i + 1 + r) + q * (2 * Real.pi) - t) / 2 = (θ (i + 1 + r) - t) / 2 + q * Real.pi by ring,
      cot_pi]
    constructor
    · have := cot_le (a := (θ (i + 1 + r) - t) / 2) (b := (θ i + 2 * Real.pi - t) / 2) (by linarith) (by linarith) (by linarith)
      have e := cot_pi (-((t - θ i) / 2)) 1
      rw [cot_neg'] at e
      rw [show (θ i + 2 * Real.pi - t) / 2 = -((t - θ i) / 2) + (1 : ℤ) * Real.pi by push_cast; ring, e] at this
      linarith
    · have := cot_le (a := (θ (i + 1) - t) / 2) (b := (θ (i + 1 + r) - t) / 2) (by linarith) (by linarith) (by linarith)
      linarith
  have hconv : convexHull ℝ (proj (pt t) '' (Set.range fun k => pt (θ k))) =
      Set.Icc (-(2 * Real.cot ((t - θ i) / 2))) (2 * Real.cot ((θ (i + 1) - t) / 2)) := by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ (convex_Icc _ _)
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact hb k
    · rw [← segment_eq_Icc ((hb i).1.trans (hb i).2)]
      refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ?_) (subset_convexHull ℝ _ ?_)
      · exact ⟨_, ⟨i, rfl⟩, hL⟩
      · exact ⟨_, ⟨i + 1, rfl⟩, hR⟩
  rw [vol, hconv, Real.volume_Icc]
  congr 1; ring

theorem locate (t : ℝ) (ht : pt t ∉ Set.range fun k => pt (θ k)) : ∃ i, θ i < t ∧ t < θ (i + 1) := by
  have hpi := Real.pi_pos
  have hb : ∃ b : ℤ, ∀ z : ℤ, θ z ≤ t → z ≤ b := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((t - θ 0) / (2 * Real.pi))
    rw [div_lt_iff₀ (by positivity)] at hn
    refine ⟨0 + n * m, fun z hz => ?_⟩
    by_contra hlt
    have := hθ.monotone (not_le.1 hlt).le
    rw [per hp] at this; push_cast at this; linarith
  have hi : ∃ z : ℤ, θ z ≤ t := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((θ 0 - t) / (2 * Real.pi))
    rw [div_lt_iff₀ (by positivity)] at hn
    refine ⟨0 + (-n : ℤ) * m, ?_⟩
    rw [per hp]; push_cast; linarith
  obtain ⟨i, h1, h2⟩ := Int.exists_greatest_of_bdd hb hi
  refine ⟨i, lt_of_le_of_ne h1 fun h => ht ⟨i, by simp only [h]⟩, ?_⟩
  by_contra h
  have := h2 _ (not_lt.1 h)
  omega

theorem exists_max : ∃ j, ∀ i, θ (i + 1) - θ i ≤ θ (j + 1) - θ j := by
  have hm0 : (0 : ℤ) < m := by omega
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.Ico (0 : ℤ) m) (fun i => θ (i + 1) - θ i) ⟨0, by simp; omega⟩
  refine ⟨j, fun i => ?_⟩
  have h := hj (i % m) (by simp [Int.emod_nonneg i hm0.ne', Int.emod_lt_of_pos i hm0])
  have r3 := Int.emod_add_mul_ediv i m
  have e1 := per hp (i % m) (i / m)
  have e2 := per hp (i % m + 1) (i / m)
  rw [show i % m + i / m * m = i by linarith] at e1
  rw [show i % m + 1 + i / m * m = i + 1 by linarith] at e2
  rw [e1, e2]; linarith

theorem best (j : ℤ) (hj : ∀ i, θ (i + 1) - θ i ≤ θ (j + 1) - θ j) (i : ℤ) (t : ℝ) (h1 : θ i < t) (h2 : t < θ (i + 1)) :
    ENNReal.ofReal (4 * Real.cot ((θ (j + 1) - θ j) / 4)) ≤ vol (pt t) (Set.range fun k => pt (θ k)) ∧
    (vol (pt t) (Set.range fun k => pt (θ k)) = ENNReal.ofReal (4 * Real.cot ((θ (j + 1) - θ j) / 4)) ↔
      θ (i + 1) - θ i = θ (j + 1) - θ j ∧ t = (θ i + θ (i + 1)) / 2) := by
  have g1 := gap_lt hm hθ hp j
  have g2 := hj i
  rw [vol_eq hm hθ hp i t h1 h2]
  have a1 := cot_sum_le (u := (t - θ i) / 2) (v := (θ (i + 1) - t) / 2) (by linarith) (by linarith) (by linarith)
  have a2 := cot_sum_eq (u := (t - θ i) / 2) (v := (θ (i + 1) - t) / 2) (by linarith) (by linarith) (by linarith)
  rw [show ((t - θ i) / 2 + (θ (i + 1) - t) / 2) / 2 = (θ (i + 1) - θ i) / 4 by ring] at a1 a2
  have a3 := cot_le (a := (θ (i + 1) - θ i) / 4) (b := (θ (j + 1) - θ j) / 4) (by linarith) (by linarith) (by linarith)
  have a4 : 0 < Real.cot ((θ (j + 1) - θ j) / 4) := by
    have := cot_lt (a := (θ (j + 1) - θ j) / 4) (b := Real.pi / 2) (by linarith) (by linarith) (by linarith)
    rwa [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div] at this
  refine ⟨ENNReal.ofReal_le_ofReal (by linarith), ?_⟩
  rw [ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)]
  constructor
  · intro h
    have hg : θ (i + 1) - θ i = θ (j + 1) - θ j := by
      by_contra hne
      have := cot_lt (a := (θ (i + 1) - θ i) / 4) (b := (θ (j + 1) - θ j) / 4) (by linarith)
        (by have := lt_of_le_of_ne g2 hne; linarith) (by linarith)
      linarith
    refine ⟨hg, ?_⟩
    have := a2 (by rw [hg]; linarith)
    linarith
  · rintro ⟨hg, rfl⟩
    rw [← hg, show ((θ i + θ (i + 1)) / 2 - θ i) / 2 = (θ (i + 1) - θ i) / 4 by ring,
      show (θ (i + 1) - (θ i + θ (i + 1)) / 2) / 2 = (θ (i + 1) - θ i) / 4 by ring]
    ring
end

theorem line (s x : ℂ) (hs : ‖s‖ = 1) (hx : ‖x‖ = 1) (h : x ≠ s) :
    ∃ l : ℝ, -s + (proj s x : ℂ) * (Complex.I * s) = s + (l : ℂ) * (x - s) := by
  refine ⟨2 / (1 - (x * star s).re), ?_⟩
  have h1 : s.re ^ 2 + s.im ^ 2 = 1 := by
    have := Complex.sq_norm s; rw [hs, Complex.normSq_apply] at this; linarith
  have h2 : x.re ^ 2 + x.im ^ 2 = 1 := by
    have := Complex.sq_norm x; rw [hx, Complex.normSq_apply] at this; linarith
  have e1 : (x * star s).re = x.re * s.re + x.im * s.im := by simp
  have e2 : (x * star s).im = x.im * s.re - x.re * s.im := by simp; ring
  have h3 : 1 - (x.re * s.re + x.im * s.im) ≠ 0 := by
    intro h0
    apply h
    have : (x.re - s.re) ^ 2 + (x.im - s.im) ^ 2 = 0 := by linarith
    apply Complex.ext <;> nlinarith [sq_nonneg (x.re - s.re), sq_nonneg (x.im - s.im)]
  rw [proj, e1, e2, mul_div_assoc, mul_comm (2 : ℝ), div_mul_eq_mul_div, mul_div_assoc]
  have hl : 2 / (1 - (x.re * s.re + x.im * s.im)) * (1 - (x.re * s.re + x.im * s.im)) = 2 := div_mul_cancel₀ _ h3
  generalize 2 / (1 - (x.re * s.re + x.im * s.im)) = l at *
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  · linear_combination s.re * hl + (l * x.re) * h1
  · linear_combination s.im * hl + (l * x.im) * h1

theorem aux :
    (∀ s x : ℂ, ‖s‖ = 1 → ‖x‖ = 1 → x ≠ s →
      ∃ l : ℝ, -s + (proj s x : ℂ) * (Complex.I * s) = s + (l : ℂ) * (x - s)) ∧
    ∀ (m : ℕ) (θ : ℤ → ℝ), 2 ≤ m → StrictMono θ → (∀ i, θ (i + m) = θ i + 2 * Real.pi) →
      (∀ (i : ℤ) (t : ℝ), θ i < t → t < θ (i + 1) →
        vol (pt t) (Set.range fun k => pt (θ k)) =
          ENNReal.ofReal (2 * Real.cot ((t - θ i) / 2) + 2 * Real.cot ((θ (i + 1) - t) / 2))) ∧
      (∃ j, ∀ i, θ (i + 1) - θ i ≤ θ (j + 1) - θ j) ∧
      ∀ j, (∀ i, θ (i + 1) - θ i ≤ θ (j + 1) - θ j) →
        ∀ s : ℂ, ‖s‖ = 1 → s ∉ (Set.range fun k => pt (θ k)) →
          ENNReal.ofReal (4 * Real.cot ((θ (j + 1) - θ j) / 4)) ≤ vol s (Set.range fun k => pt (θ k)) ∧
          (vol s (Set.range fun k => pt (θ k)) = ENNReal.ofReal (4 * Real.cot ((θ (j + 1) - θ j) / 4)) ↔
            ∃ i, θ (i + 1) - θ i = θ (j + 1) - θ j ∧ s = pt ((θ i + θ (i + 1)) / 2)) := by
  refine ⟨line, fun m θ hm hθ hp => ⟨vol_eq hm hθ hp, exists_max hm hθ hp, fun j hj s hs hsP => ?_⟩⟩
  obtain ⟨t, rfl⟩ := exists_pt s hs
  obtain ⟨i, h1, h2⟩ := locate hm hθ hp t hsP
  have hb := best hm hθ hp j hj i t h1 h2
  refine ⟨hb.1, hb.2.trans ⟨fun h => ⟨i, h.1, by rw [← h.2]⟩, ?_⟩⟩
  rintro ⟨k, hk, hs⟩
  have h3 := hθ (lt_add_one k)
  have := ((best hm hθ hp j hj k ((θ k + θ (k + 1)) / 2) (by linarith) (by linarith)).2).2 ⟨hk, rfl⟩
  rw [← hs] at this
  exact hb.2.1 this

end OMA.S_mo_258067_c2

theorem OMA.solution : type_of% @OMA.S_mo_258067_c2.main := @OMA.S_mo_258067_c2.aux
