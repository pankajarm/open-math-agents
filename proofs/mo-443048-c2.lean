import OMAStatements.S_mo_443048_c2
import Mathlib

namespace RadPf
open OMA.S_mo_443048_c2 Real Set

/-- A differential inequality `W' ≤ k W + c` on `(0, R)` gives an exponential bound. -/
lemma gron {W W' : ℝ → ℝ} {R k c : ℝ} (hk : 1 ≤ k) (hc : 0 ≤ c)
    (hW : ∀ r, HasDerivAt W (W' r) r) (h : ∀ r, 0 < r → r < R → W' r ≤ k * W r + c) {r : ℝ} (h0 : 0 ≤ r)
    (hr : r ≤ R) : W r ≤ exp (k * r) * (W 0 + c) := by
  have hd : ∀ r, HasDerivAt (fun r => (W r + c) * exp (-(k * r)))
      (W' r * exp (-(k * r)) + (W r + c) * (exp (-(k * r)) * (-k))) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => -(k * r)) (-k) r := by
      have := ((hasDerivAt_id r).const_mul k).neg
      rw [mul_one] at this
      exact this
    exact ((hW r).add_const c).mul h1.exp
  have hanti : AntitoneOn (fun r => (W r + c) * exp (-(k * r))) (Icc 0 R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 R)
    · exact fun r _ => (hd r).continuousAt.continuousWithinAt
    · exact fun r _ => (hd r).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hd r).deriv]
      have h1 := h r hr.1 hr.2
      have h2 := exp_pos (-(k * r))
      have h3 : W' r - k * W r - k * c ≤ 0 := by nlinarith
      nlinarith [mul_nonneg h2.le (neg_nonneg.mpr h3)]
  have h1 := hanti ⟨le_rfl, h0.trans hr⟩ ⟨h0, hr⟩ h0
  simp only [mul_zero, neg_zero, exp_zero, mul_one] at h1
  have h2 : exp (k * r) * exp (-(k * r)) = 1 := by rw [← exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_left h1 (exp_pos (k * r)).le
  have h4 : exp (k * r) * ((W r + c) * exp (-(k * r))) = W r + c := by
    linear_combination (W r + c) * h2
  rw [h4] at h3; linarith

/-- The radial profile `φ(r) = u(r, 0)` and its equation. -/
lemma profile {f : ℝ × ℝ → ℝ} {α : ℝ} {u : ℝ × ℝ → ℝ} (h : RadialSolution f α u) :
    ∃ φ₁ φ₂ : ℝ → ℝ, (∀ r, HasDerivAt (fun r => u (r, 0)) (φ₁ r) r) ∧ (∀ r, HasDerivAt φ₁ (φ₂ r) r) ∧
      φ₁ 0 = 0 ∧ ∀ r, 0 < r → φ₂ r + φ₁ r / r + exp (u (r, 0)) = α * f (r, 0) := by
  obtain ⟨hC, hE, hR⟩ := h
  let φ : ℝ → ℝ := fun r => u (r, 0)
  have hφ : ContDiff ℝ 2 φ := hC.comp (contDiff_id.prodMk contDiff_const)
  have hφ1 : ContDiff ℝ 1 (deriv φ) := by
    have : ContDiff ℝ (1 + 1) φ := hφ
    exact (contDiff_succ_iff_deriv.mp this).2.2
  have d1 : ∀ r, HasDerivAt φ (deriv φ r) r := fun r =>
    (hφ.differentiable (by norm_num) r).hasDerivAt
  have d2 : ∀ r, HasDerivAt (deriv φ) (deriv (deriv φ) r) r := fun r =>
    (hφ1.differentiable (by norm_num) r).hasDerivAt
  refine ⟨deriv φ, deriv (deriv φ), d1, d2, ?_, ?_⟩
  · have hev : (fun r => φ (-r)) = φ := by
      funext r; exact hR _ _ (by simp)
    have h1 : HasDerivAt (fun r => φ (-r)) (-deriv φ 0) 0 := by
      have h2 := d1 (-0)
      rw [neg_zero] at h2
      have := HasDerivAt.comp (0 : ℝ) (by rw [neg_zero]; exact h2) (hasDerivAt_neg (0 : ℝ))
      rw [mul_neg_one] at this
      exact this
    rw [hev] at h1
    have := h1.unique (d1 0)
    linarith
  · intro r hr
    have key := hE (r, 0)
    have hp : ∀ t : ℝ, 0 < r ^ 2 + t ^ 2 := fun t => by positivity
    have hu : (fun t => u (r, t)) = fun t => φ (√(r ^ 2 + t ^ 2)) := by
      funext t
      exact hR _ _ (by simp [sq_sqrt (hp t).le])
    have hs : ∀ t, HasDerivAt (fun t => √(r ^ 2 + t ^ 2)) (t / √(r ^ 2 + t ^ 2)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => r ^ 2 + t ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add (r ^ 2)
      have h2 := h1.sqrt (hp t).ne'
      convert h2 using 1
      have := (sqrt_pos.mpr (hp t)).ne'
      field_simp
    have h1 : deriv (fun t => u (r, t)) = fun t => deriv φ (√(r ^ 2 + t ^ 2)) * (t / √(r ^ 2 + t ^ 2)) := by
      funext t
      rw [hu]
      exact ((d1 _).comp t (hs t)).deriv
    have e0 : √(r ^ 2 + 0 ^ 2) = r := by simp [sqrt_sq hr.le]
    have h2 : HasDerivAt (fun t => deriv φ (√(r ^ 2 + t ^ 2)) * (t / √(r ^ 2 + t ^ 2)))
        (deriv φ r / r) 0 := by
      have h3 := (d2 _).comp (0 : ℝ) (hs 0)
      have h4 := (hasDerivAt_id (0 : ℝ)).div (hs 0) (by rw [e0]; exact hr.ne')
      have h5 := h3.mul h4
      refine HasDerivAt.congr_deriv h5 ?_
      simp only [Function.comp_apply, Pi.div_apply, id, e0]
      field_simp
      ring
    have h6 : lap u (r, 0) = deriv (deriv φ) r + deriv φ r / r := by
      simp only [lap]
      rw [h1, h2.deriv]
    rw [h6] at key
    exact key

lemma exp_sub_le {a b L : ℝ} (ha : exp a ≤ L) (hb : exp b ≤ L) : |exp a - exp b| ≤ L * |a - b| := by
  have key : ∀ {a b : ℝ}, exp a ≤ L → exp a - exp b ≤ L * |a - b| := by
    intro a b ha
    have h1 := add_one_le_exp (b - a)
    have h2 : exp b = exp a * exp (b - a) := by rw [← exp_add]; ring_nf
    have h3 := mul_le_mul_of_nonneg_left h1 (exp_pos a).le
    have h4 : exp a * (a - b) ≤ L * |a - b| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos a).le).trans
        (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    nlinarith
  rw [abs_le]
  have h1 := key (b := b) ha
  have h2 := key (b := a) hb
  rw [abs_sub_comm] at h2
  constructor <;> linarith

lemma exp_bound {f : ℝ × ℝ → ℝ} {α : ℝ} {u : ℝ × ℝ → ℝ} (h : RadialSolution f α u) {R C B : ℝ}
    (hC : ∀ r ∈ Icc 0 R, |α * f (r, 0)| ≤ C) (hB : u 0 ≤ B) {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ R) :
    exp (u (r, 0)) ≤ exp R * (exp B + C ^ 2) := by
  obtain ⟨p, q, d1, d2, hp0, hode⟩ := profile h
  have hW : ∀ r, HasDerivAt (fun r => p r ^ 2 / 2 + exp (u (r, 0))) (p r * q r + exp (u (r, 0)) * p r) r := by
    intro r
    have := (((d2 r).pow 2).div_const 2).add (d1 r).exp
    refine HasDerivAt.congr_deriv this ?_
    simp only [Nat.cast_ofNat]; ring
  have h1 := gron (k := 1) (c := C ^ 2) le_rfl (sq_nonneg C) hW (R := R) (fun r h0 hr => by
    have e := hode r h0
    have h2 := abs_le.mp (hC r ⟨h0.le, hr.le⟩)
    have h3 : (α * f (r, 0)) ^ 2 ≤ C ^ 2 := sq_le_sq' h2.1 h2.2
    have h4 : p r * q r + exp (u (r, 0)) * p r = p r * (α * f (r, 0)) - p r ^ 2 / r := by
      rw [← e]; ring
    have h5 : 0 ≤ p r ^ 2 / r := by positivity
    have h6 := exp_pos (u (r, 0))
    rw [h4]
    nlinarith [sq_nonneg (p r - α * f (r, 0))]) h0 hr
  simp only [hp0, one_mul] at h1
  have h2 : exp (u (0, 0)) ≤ exp B := exp_le_exp.mpr hB
  have h3 : exp r ≤ exp R := exp_le_exp.mpr hr
  have h4 := sq_nonneg (p r)
  calc exp (u (r, 0)) ≤ exp r * (0 ^ 2 / 2 + exp (u (0, 0)) + C ^ 2) := by linarith
    _ ≤ exp R * (exp B + C ^ 2) := by
      apply mul_le_mul h3 (by linarith) (by positivity) (exp_pos R).le

set_option maxHeartbeats 1000000 in
lemma estimate {f : ℝ × ℝ → ℝ} (hf : Continuous f) (M B R : ℝ) :
    ∃ K : ℝ, ∀ (α β : ℝ) (u v : ℝ × ℝ → ℝ), |α| ≤ M → |β| ≤ M → u 0 ≤ B → v 0 ≤ B →
      RadialSolution f α u → RadialSolution f β v →
      ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 → |u p - v p| ≤ K * (|α - β| + |u 0 - v 0|) := by
  wlog hR : 0 ≤ R generalizing R
  · obtain ⟨K, hK⟩ := this (-R) (by linarith)
    exact ⟨K, fun α β u v a b c d e g p hp => hK α β u v a b c d e g p (by rwa [neg_sq])⟩
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) R)
    (f := fun r => f (r, 0)) (by fun_prop)
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0 ⟨le_rfl, hR⟩)
  set L := exp R * (exp B + (M * C₀) ^ 2) with hL
  have hL0 : 0 < L := by positivity
  refine ⟨exp ((2 + L) * R) * (1 + C₀), fun α β u v hα hβ hu hv su sv p hp => ?_⟩
  have hb : ∀ {γ : ℝ}, |γ| ≤ M → ∀ r ∈ Icc 0 R, |γ * f (r, 0)| ≤ M * C₀ := fun hγ r hr => by
    rw [abs_mul]; exact mul_le_mul hγ (hC₀ r hr) (abs_nonneg _) ((abs_nonneg _).trans hγ)
  have bu := fun {r : ℝ} => exp_bound su (hb hα) hu (r := r)
  have bv := fun {r : ℝ} => exp_bound sv (hb hβ) hv (r := r)
  obtain ⟨p1, q1, a1, b1, z1, o1⟩ := profile su
  obtain ⟨p2, q2, a2, b2, z2, o2⟩ := profile sv
  let w : ℝ → ℝ := fun r => u (r, 0) - v (r, 0)
  have hW : ∀ r, HasDerivAt (fun r => w r ^ 2 + (p1 r - p2 r) ^ 2)
      (2 * w r * (p1 r - p2 r) + 2 * (p1 r - p2 r) * (q1 r - q2 r)) r := by
    intro r
    have := (((a1 r).sub (a2 r)).pow 2).add (((b1 r).sub (b2 r)).pow 2)
    refine HasDerivAt.congr_deriv this ?_
    simp only [Nat.cast_ofNat, Pi.sub_apply, w]; ring
  have hr0 : 0 ≤ √(p.1 ^ 2 + p.2 ^ 2) := sqrt_nonneg _
  have hrR : √(p.1 ^ 2 + p.2 ^ 2) ≤ R := by rw [sqrt_le_left hR]; exact hp
  have g := gron (k := 2 + L) (c := (α - β) ^ 2 * C₀ ^ 2) (by linarith) (by positivity) hW (R := R)
    (fun r h0 hr => by
      have e1 := o1 r h0
      have e2 := o2 r h0
      have h1 := abs_le.mp (exp_sub_le (bu h0.le hr.le) (bv h0.le hr.le))
      have h2 := abs_le.mp (hC₀ r ⟨h0.le, hr.le⟩)
      have h3 : f (r, 0) ^ 2 ≤ C₀ ^ 2 := sq_le_sq' h2.1 h2.2
      have h4 : q1 r - q2 r = (α - β) * f (r, 0) - (exp (u (r, 0)) - exp (v (r, 0)))
          - (p1 r - p2 r) / r := by
        linear_combination e1 - e2
      have h5 : 0 ≤ (p1 r - p2 r) ^ 2 / r := by positivity
      have h6 : ((α - β) * f (r, 0)) ^ 2 ≤ (α - β) ^ 2 * C₀ ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      set z := p1 r - p2 r
      set D := exp (u (r, 0)) - exp (v (r, 0))
      have h7 : |D| ≤ L * |w r| := exp_sub_le (bu h0.le hr.le) (bv h0.le hr.le)
      have h8 : -(2 * z * D) ≤ L * (w r ^ 2 + z ^ 2) := by
        have a : -(2 * z * D) ≤ 2 * (|z| * |D|) := by
          rw [← abs_mul]; have := neg_abs_le (z * D); linarith
        have b : |z| * |D| ≤ |z| * (L * |w r|) := mul_le_mul_of_nonneg_left h7 (abs_nonneg z)
        have c : 0 ≤ L * (|z| - |w r|) ^ 2 := by positivity
        have d := sq_abs z
        have e := sq_abs (w r)
        have f : L * (|z| - |w r|) ^ 2 = L * (w r ^ 2 + z ^ 2) - 2 * (|z| * (L * |w r|)) := by
          rw [← d, ← e]; ring
        linarith
      have h9 : 2 * w r * z + 2 * z * (q1 r - q2 r) = 2 * w r * z + 2 * z * ((α - β) * f (r, 0))
          - 2 * z * D - 2 * (z ^ 2 / r) := by rw [h4]; ring
      rw [h9]
      have t1 := sq_nonneg (w r - z)
      have t2 := sq_nonneg (z - (α - β) * f (r, 0))
      have t3 := sq_nonneg (w r)
      have t4 : (2 + L) * (w r ^ 2 + z ^ 2) = 2 * w r ^ 2 + 2 * z ^ 2 + L * (w r ^ 2 + z ^ 2) := by ring
      rw [t4]
      generalize L * (w r ^ 2 + z ^ 2) = LL at h8 ⊢
      linarith) hr0 hrR
  have e : ∀ {γ : ℝ} {s : ℝ × ℝ → ℝ}, RadialSolution f γ s → s p = s (√(p.1 ^ 2 + p.2 ^ 2), 0) := by
    intro γ s hs
    exact hs.2.2 _ _ (by simp [sq_sqrt (show 0 ≤ p.1 ^ 2 + p.2 ^ 2 by positivity)])
  rw [e su, e sv]
  set r := √(p.1 ^ 2 + p.2 ^ 2)
  simp only [z1, z2, sub_self] at g
  have w0 : w 0 = u 0 - v 0 := rfl
  have hwr : w r = u (r, 0) - v (r, 0) := rfl
  rw [← hwr, ← w0]
  set E := exp ((2 + L) * R)
  have hE1 : 1 ≤ E := one_le_exp (by positivity)
  have hEr : exp ((2 + L) * r) ≤ E := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrR (by linarith))
  have k1 : w r ^ 2 ≤ E * (w 0 ^ 2 + (α - β) ^ 2 * C₀ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hEr
      (show 0 ≤ w 0 ^ 2 + 0 ^ 2 + (α - β) ^ 2 * C₀ ^ 2 by positivity)
    nlinarith [sq_nonneg (p1 r - p2 r)]
  apply abs_le_of_sq_le_sq _ (by positivity)
  have s1 := sq_abs (α - β)
  have s2 := sq_abs (w 0)
  have k2 : w 0 ^ 2 + (α - β) ^ 2 * C₀ ^ 2 ≤ ((1 + C₀) * (|α - β| + |w 0|)) ^ 2 := by
    rw [← s1, ← s2]
    have := abs_nonneg (α - β)
    have := abs_nonneg (w 0)
    have h1 : |w 0| ^ 2 + (|α - β| * C₀) ^ 2 ≤ (|w 0| + |α - β| * C₀) ^ 2 := by
      have : 0 ≤ |w 0| * (|α - β| * C₀) := by positivity
      nlinarith
    have h2 : |w 0| + |α - β| * C₀ ≤ (1 + C₀) * (|α - β| + |w 0|) := by
      have a1 : 0 ≤ C₀ * |w 0| := by positivity
      have a2 : (1 + C₀) * (|α - β| + |w 0|) = |α - β| + |w 0| + |α - β| * C₀ + C₀ * |w 0| := by ring
      rw [a2]; linarith
    have h3 : (|w 0| + |α - β| * C₀) ^ 2 ≤ ((1 + C₀) * (|α - β| + |w 0|)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    rw [← mul_pow]
    exact h1.trans h3
  calc w r ^ 2 ≤ E * (w 0 ^ 2 + (α - β) ^ 2 * C₀ ^ 2) := k1
    _ ≤ E * ((1 + C₀) * (|α - β| + |w 0|)) ^ 2 := mul_le_mul_of_nonneg_left k2 (by positivity)
    _ ≤ E ^ 2 * ((1 + C₀) * (|α - β| + |w 0|)) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ = (E * (1 + C₀) * (|α - β| + |w 0|)) ^ 2 := by ring

end RadPf

open OMA.S_mo_443048_c2 RadPf Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_443048_c2.main := by
  intro f hf
  refine ⟨fun M B R => estimate hf M B R, fun U hU => ⟨fun h => h 0, fun h p => ?_⟩⟩
  rw [continuous_iff_continuousAt]
  intro α
  obtain ⟨K, hK⟩ := estimate hf (|α| + 1) (U α 0 + 1) (√(p.1 ^ 2 + p.2 ^ 2))
  have h1 : ∀ᶠ β in 𝓝 α, |β| ≤ |α| + 1 :=
    (continuous_abs.tendsto α).eventually (Iic_mem_nhds (by linarith)) 
  have h2 : ∀ᶠ β in 𝓝 α, U β 0 ≤ U α 0 + 1 := (h.tendsto α).eventually (Iic_mem_nhds (by linarith))
  have h3 : Tendsto (fun β => K * (|β - α| + |U β 0 - U α 0|)) (𝓝 α) (𝓝 0) := by
    have : Continuous fun β => K * (|β - α| + |U β 0 - U α 0|) := by fun_prop
    simpa using this.tendsto α
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
  filter_upwards [h1, h2] with β b1 b2
  exact hK β α (U β) (U α) b1 (by linarith) b2 (by linarith) (hU β) (hU α) p
    (by rw [Real.sq_sqrt (by positivity)])
