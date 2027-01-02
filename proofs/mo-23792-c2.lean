import OMAStatements.S_mo_23792_c2
import Mathlib

namespace P_mo_23792_c2
open OMA.S_mo_23792_c2 Complex

theorem derExp (m : ℂ) (x : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (fun t : ℝ => exp (m * t)) (m * exp (m * x)) s x := by
  have h : HasDerivAt (fun z : ℂ => exp (m * z)) (exp (m * x) * m) (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).const_mul m).cexp
  rw [mul_comm]
  exact h.comp_ofReal.hasDerivWithinAt

/-- Transport of `v + m u` across the barrier. -/
theorem transport {m a : ℂ} (hm : m ^ 2 = a) {u v : ℝ → ℂ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt u (v x) (Set.Icc 0 1) x ∧
      HasDerivWithinAt v (a * u x) (Set.Icc 0 1) x) :
    v 1 + m * u 1 = (v 0 + m * u 0) * exp m := by
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t : ℝ => (v t + m * u t) * exp (-m * t)) 0 (Set.Icc 0 1) x := by
    intro x hx
    have := ((h x hx).2.add ((h x hx).1.const_mul m)).mul (derExp (-m) x (Set.Icc 0 1))
    refine this.congr_deriv ?_
    rw [← hm]
    change (m ^ 2 * u x + m * v x) * exp (-m * x) + (v x + m * u x) * (-m * exp (-m * x)) = 0
    ring
  have hc := constant_of_has_deriv_right_zero (a := 0) (b := 1)
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (Set.Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)) 1 (Set.right_mem_Icc.mpr zero_le_one)
  simp only [ofReal_one, ofReal_zero, mul_one, mul_zero, exp_zero] at hc
  rw [← hc, mul_assoc, ← exp_add]
  simp

/-- The denominator of the reflection coefficient. -/
noncomputable def den (m k : ℝ) : ℂ :=
  ((m : ℂ) - I * k) ^ 2 * exp m - ((m : ℂ) + I * k) ^ 2 * exp (-m)

/-- The reflection coefficient. -/
noncomputable def refl (m k : ℝ) : ℂ :=
  exp (-(I * k)) ^ 2 * (((m : ℂ) ^ 2 + (k : ℂ) ^ 2) * (exp (-m) - exp m)) / den m k

theorem den_ne {m k : ℝ} (hm : 0 < m) (hk : 0 < k) : den m k ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  have e : den m k = (((m ^ 2 - k ^ 2) * (Real.exp m - Real.exp (-m)) : ℝ) : ℂ)
      + ((-(2 * m * k * (Real.exp m + Real.exp (-m))) : ℝ) : ℂ) * I := by
    simp only [den]
    push_cast
    linear_combination ((k : ℂ) ^ 2 * (exp m - exp (-m))) * I_sq
  rw [e] at h1
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, zero_add,
    add_zero, zero_im] at h1
  have := Real.exp_pos m
  have := Real.exp_pos (-m)
  have : 0 < 2 * m * k * (Real.exp m + Real.exp (-m)) := by positivity
  linarith

theorem expInv (k : ℝ) : exp (-(I * k)) * exp (I * k) = 1 := by
  rw [← exp_add]; simp

theorem formula {c k m : ℝ} (hm : 0 < m) (hk : 0 < k) (hmc : m ^ 2 = c - k ^ 2) {R : ℂ}
    (h : IsReflection c k R) : R = refl m k := by
  obtain ⟨T, u, v, hl, hr, hd⟩ := h
  have hmc' : (m : ℂ) ^ 2 = (c : ℂ) - (k : ℂ) ^ 2 := by exact_mod_cast hmc
  have t1 := transport hmc' hd
  have t2 := transport (m := -(m : ℂ)) (by rw [neg_sq]; exact hmc') hd
  obtain ⟨u0, v0⟩ := hl 0 le_rfl
  obtain ⟨u1, v1⟩ := hr 1 le_rfl
  simp only [ofReal_zero, ofReal_one, mul_zero, mul_one, neg_zero, exp_zero] at u0 v0 u1 v1
  rw [u0, v0, u1, v1] at t1 t2
  have hz := expInv k
  rw [refl, eq_div_iff (den_ne hm hk), den]
  generalize exp (I * k) = z at *
  generalize exp (-(I * k)) = w at *
  generalize exp (m : ℂ) = p at *
  generalize exp (-(m : ℂ)) = r at *
  generalize (m : ℂ) = m' at *
  generalize (k : ℂ) = k' at *
  have key : R * z * ((m' - I * k') ^ 2 * p - (m' + I * k') ^ 2 * r)
      = w * ((m' ^ 2 + k' ^ 2) * (r - p)) := by
    linear_combination (-(m' + I * k') * r) * t1 - ((m' - I * k') * p) * t2
      + (w * k' ^ 2 * (p - r)) * I_sq
  linear_combination w * key - R * ((m' - I * k') ^ 2 * p - (m' + I * k') ^ 2 * r) * hz

theorem existsR {c k m : ℝ} (hm : 0 < m) (hk : 0 < k) (hmc : m ^ 2 = c - k ^ 2) :
    ∃ R, IsReflection c k R := by
  have hmc' : (m : ℂ) ^ 2 = (c : ℂ) - (k : ℂ) ^ 2 := by exact_mod_cast hmc
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hik : (2 * (I * k) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero I_ne_zero hk0)
  let U : ℝ → ℂ := fun x => (((m : ℂ) - I * k) * exp (m * x) + ((m : ℂ) + I * k) * exp (-m * x))
    / (2 * m)
  let V : ℝ → ℂ := fun x => (((m : ℂ) - I * k) * exp (m * x) - ((m : ℂ) + I * k) * exp (-m * x)) / 2
  have hden : I * k * U 1 - V 1 = -(den m k) / (2 * m) := by
    simp only [U, V, den, ofReal_one, mul_one]
    field_simp
    ring
  have hD : I * k * U 1 - V 1 ≠ 0 := by
    rw [hden]
    exact div_ne_zero (neg_ne_zero.mpr (den_ne hm hk)) (mul_ne_zero two_ne_zero hm0)
  let T : ℂ := 2 * (I * k) * exp (-(I * k)) / (I * k * U 1 - V 1)
  have hT : T * (I * k * U 1 - V 1) = 2 * (I * k) * exp (-(I * k)) := div_mul_cancel₀ _ hD
  let R : ℂ := exp (-(I * k)) * (T * (I * k * U 1 + V 1)) / (2 * (I * k))
  have hR : R * exp (I * k) * (2 * (I * k)) = T * (I * k * U 1 + V 1) := by
    simp only [R]
    field_simp
    linear_combination (T * (I * k * U 1 + V 1)) * expInv k
  have hU1 : T * U 1 = exp (-(I * k)) + R * exp (I * k) := by
    apply mul_left_cancel₀ hik
    linear_combination hT - hR
  have hV1 : T * V 1 = I * k * (R * exp (I * k) - exp (-(I * k))) := by
    apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
    linear_combination -hT - hR
  have hU0 : U 0 = 1 := by
    simp only [U, ofReal_zero, mul_zero, exp_zero, mul_one]
    field_simp
    ring
  have hV0 : V 0 = -(I * k) := by
    simp only [V, ofReal_zero, mul_zero, exp_zero, mul_one]
    ring
  have dU : ∀ (x : ℝ) s, HasDerivWithinAt U (V x) s x := by
    intro x s
    refine ((((derExp m x s).const_mul ((m : ℂ) - I * k)).add
      ((derExp (-m) x s).const_mul ((m : ℂ) + I * k))).div_const (2 * (m : ℂ))).congr_deriv ?_
    simp only [V]
    field_simp
    ring
  have dV : ∀ (x : ℝ) s, HasDerivWithinAt V (((c : ℂ) - (k : ℂ) ^ 2) * U x) s x := by
    intro x s
    refine ((((derExp m x s).const_mul ((m : ℂ) - I * k)).sub
      ((derExp (-m) x s).const_mul ((m : ℂ) + I * k))).div_const 2).congr_deriv ?_
    simp only [U, ← hmc']
    field_simp
    ring
  refine ⟨R, T,
    fun x => if x ≤ 0 then T * exp (-(I * k * x)) else if x ≤ 1 then T * U x else
      exp (-(I * k * x)) + R * exp (I * k * x),
    fun x => if x ≤ 0 then -(I * k) * T * exp (-(I * k * x)) else if x ≤ 1 then T * V x else
      I * k * (R * exp (I * k * x) - exp (-(I * k * x))), ?_, ?_, ?_⟩
  · intro x hx
    simp [hx]
  · intro x hx
    rcases eq_or_lt_of_le hx with h1 | h1
    · subst h1
      simp only [not_le.mpr (zero_lt_one' ℝ), if_false, le_refl, if_true, ofReal_one, mul_one]
      exact ⟨hU1, hV1⟩
    · simp only [not_le.mpr h1, not_le.mpr (zero_lt_one.trans h1), if_false, and_self]
  · have eu : ∀ x ∈ Set.Icc (0 : ℝ) 1, (if x ≤ 0 then T * exp (-(I * k * x)) else
        if x ≤ 1 then T * U x else exp (-(I * k * x)) + R * exp (I * k * x)) = T * U x := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with h1 | h1
      · subst h1; simp [hU0]
      · simp only [not_le.mpr h1, if_false, hx.2, if_true]
    have ev : ∀ x ∈ Set.Icc (0 : ℝ) 1, (if x ≤ 0 then -(I * k) * T * exp (-(I * k * x)) else
        if x ≤ 1 then T * V x else I * k * (R * exp (I * k * x) - exp (-(I * k * x)))) = T * V x := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with h1 | h1
      · subst h1
        simp only [le_refl, if_true, hV0, ofReal_zero, mul_zero, neg_zero, exp_zero]
        ring
      · simp only [not_le.mpr h1, if_false, hx.2, if_true]
    intro x hx
    constructor
    · exact (((dU x _).const_mul T).congr eu (eu x hx)).congr_deriv (ev x hx).symm
    · refine (((dV x _).const_mul T).congr ev (ev x hx)).congr_deriv ?_
      change _ = ((c : ℂ) - (k : ℂ) ^ 2) * (if x ≤ 0 then T * exp (-(I * k * x)) else
        if x ≤ 1 then T * U x else exp (-(I * k * x)) + R * exp (I * k * x))
      rw [eu x hx]
      ring

theorem free {k : ℝ} (hk : 0 < k) (R : ℂ) : IsReflection 0 k R ↔ R = 0 := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  constructor
  · rintro ⟨T, u, v, hl, hr, hd⟩
    have t1 := transport (m := I * k) (a := ((0 : ℝ) : ℂ) - (k : ℂ) ^ 2)
      (by rw [mul_pow, I_sq]; simp) hd
    obtain ⟨u0, v0⟩ := hl 0 le_rfl
    obtain ⟨u1, v1⟩ := hr 1 le_rfl
    simp only [ofReal_zero, ofReal_one, mul_zero, mul_one, neg_zero, exp_zero] at u0 v0 u1 v1
    rw [u0, v0, u1, v1] at t1
    have h2 : 2 * (I * k) * exp (I * k) * R = 0 := by linear_combination t1
    exact (mul_eq_zero.mp h2).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero I_ne_zero hk0)) (exp_ne_zero _))
  · rintro rfl
    have hd : ∀ (x : ℝ) s, HasDerivWithinAt (fun x : ℝ => exp (-(I * k * x)))
        (-(I * k) * exp (-(I * k * x))) s x := by
      intro x s
      have := derExp (-(I * k)) x s
      simpa only [neg_mul] using this
    refine ⟨1, fun x => exp (-(I * k * x)), fun x => -(I * k) * exp (-(I * k * x)), ?_, ?_, ?_⟩
    · intro x _
      exact ⟨by ring, by ring⟩
    · intro x _
      exact ⟨by ring, by ring⟩
    · intro x _
      refine ⟨hd x _, ((hd x _).const_mul (-(I * k))).congr_deriv ?_⟩
      push_cast
      linear_combination ((k : ℂ) ^ 2 * exp (-(I * k * x))) * I_sq

theorem rootPos {c k : ℝ} (h : k ^ 2 < c) :
    0 < Real.sqrt (c - k ^ 2) ∧ Real.sqrt (c - k ^ 2) ^ 2 = c - k ^ 2 :=
  ⟨Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩

theorem evSmall {c : ℝ} (hc : 0 < c) : ∀ᶠ k : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < k ∧ k ^ 2 < c := by
  have h1 : ∀ᶠ k : ℝ in nhds 0, k ^ 2 < c := by
    have : Filter.Tendsto (fun k : ℝ => k ^ 2) (nhds 0) (nhds 0) := by
      simpa using (continuous_pow 2).tendsto (0 : ℝ)
    exact this.eventually_lt_const hc
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with k a b using ⟨a, b⟩

theorem lim {c : ℝ} {R : ℝ → ℂ} (hc : 0 < c)
    (h : ∀ k : ℝ, 0 < k → k ^ 2 < c → IsReflection c k (R k)) :
    Filter.Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hs' : ((Real.sqrt c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hE : exp ((Real.sqrt c : ℝ) : ℂ) - exp (-((Real.sqrt c : ℝ) : ℂ)) ≠ 0 := by
    have : Real.exp (-Real.sqrt c) < Real.exp (Real.sqrt c) := Real.exp_lt_exp.mpr (by linarith)
    have h3 : Real.exp (Real.sqrt c) - Real.exp (-Real.sqrt c) ≠ 0 := by linarith [this] |> ne_of_gt
    exact_mod_cast h3
  have d0 : den (Real.sqrt (c - 0 ^ 2)) 0 ≠ 0 := by
    have : den (Real.sqrt (c - 0 ^ 2)) 0 = ((Real.sqrt c : ℝ) : ℂ) ^ 2 *
        (exp ((Real.sqrt c : ℝ) : ℂ) - exp (-((Real.sqrt c : ℝ) : ℂ))) := by
      simp [den]; ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ hs') hE
  have v0 : refl (Real.sqrt (c - 0 ^ 2)) 0 = -1 := by
    rw [refl, div_eq_iff d0]
    simp [den]; ring
  have hcont : ContinuousAt (fun k : ℝ => refl (Real.sqrt (c - k ^ 2)) k) 0 := by
    unfold refl
    refine ContinuousAt.div ?_ ?_ d0
    · exact Continuous.continuousAt (by fun_prop)
    · unfold den
      exact Continuous.continuousAt (by fun_prop)
  have ht := hcont.tendsto
  rw [v0] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [evSmall hc] with k hk
  exact (formula (rootPos hk.2).1 hk.1 (rootPos hk.2).2 (h k hk.1 hk.2)).symm

end P_mo_23792_c2

theorem OMA.solution : type_of% @OMA.S_mo_23792_c2.main := by
  refine ⟨?_, fun k hk R => P_mo_23792_c2.free hk R, fun c R hc h => P_mo_23792_c2.lim hc h, ?_⟩
  · intro c k hk hkc
    obtain ⟨h1, h2⟩ := P_mo_23792_c2.rootPos hkc
    obtain ⟨R, hR⟩ := P_mo_23792_c2.existsR h1 hk h2
    exact ⟨R, hR, fun R' hR' => (P_mo_23792_c2.formula h1 hk h2 hR').trans
      (P_mo_23792_c2.formula h1 hk h2 hR).symm⟩
  · intro c R R₀ hc h h₀ η hη
    have hl := (P_mo_23792_c2.lim hc h).norm
    rw [norm_neg, norm_one] at hl
    have he := (hl.eventually_const_lt hη).and (P_mo_23792_c2.evSmall hc)
    obtain ⟨k, h1, h2, h3⟩ := he.exists
    refine ⟨k, h2, h3, ?_⟩
    rwa [(P_mo_23792_c2.free h2 _).mp (h₀ k h2), sub_zero]
