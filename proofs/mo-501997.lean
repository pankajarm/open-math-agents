import OMAStatements.S_mo_501997
import Mathlib

namespace OMA.W3017b
open Real Set Function Filter Topology OMA.S_mo_501997
open scoped ContDiff

lemma cmp {j j' j'' z z' z'' : ℝ → ℝ} {r : ℝ}
    (hj : ∀ t, HasDerivAt j (j' t) t) (hj' : ∀ t, HasDerivAt j' (j'' t) t)
    (hz : ∀ t, HasDerivAt z (z' t) t) (hz' : ∀ t, HasDerivAt z' (z'' t) t)
    (hj0 : j 0 = 0) (hj1 : j' 0 = 1) (hpos : ∀ t ∈ Ioc (0:ℝ) r, 0 < j t)
    (hz0 : z 0 = 0) (hz1 : z' 0 = 0)
    (hW : ∀ t ∈ Ioo (0:ℝ) r, 0 ≤ j t * z'' t - j'' t * z t) :
    ∀ t ∈ Ioc (0:ℝ) r, 0 ≤ z t := by
  have hΦd : ∀ t, HasDerivAt (fun t => j t * z' t - j' t * z t) (j t * z'' t - j'' t * z t) t := by
    intro t
    exact (((hj t).mul (hz' t)).sub ((hj' t).mul (hz t))).congr_deriv (by ring)
  have hΦmono : MonotoneOn (fun t => j t * z' t - j' t * z t) (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
    · exact fun t _ => (hΦd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hΦd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hΦd t).deriv]
      exact hW t ht
  have hΦnn : ∀ t ∈ Ioc (0:ℝ) r, 0 ≤ j t * z' t - j' t * z t := by
    intro t ht
    have := hΦmono ⟨le_refl 0, le_trans ht.1.le ht.2⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
    simpa [hj0, hz0, hz1] using this
  have hqd : ∀ t ∈ Ioc (0:ℝ) r,
      HasDerivAt (fun t => z t / j t) ((j t * z' t - j' t * z t) / (j t)^2) t := by
    intro t ht
    exact ((hz t).div (hj t) (hpos t ht).ne').congr_deriv (by ring)
  have hqmono : MonotoneOn (fun t => z t / j t) (Ioc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 r)
    · exact fun t ht => (hqd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      exact (hqd t ⟨ht.1, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hqd t ⟨ht.1, ht.2.le⟩).deriv]
      exact div_nonneg (hΦnn t ⟨ht.1, ht.2.le⟩) (sq_nonneg _)
  have hlim : Tendsto (fun t => z t / j t) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 (hz 0)).mono_left
      (nhdsWithin_mono _ (fun x (hx : x ∈ Ioi (0:ℝ)) => ne_of_gt hx))
    have h2 := (hasDerivAt_iff_tendsto_slope.1 (hj 0)).mono_left
      (nhdsWithin_mono _ (fun x (hx : x ∈ Ioi (0:ℝ)) => ne_of_gt hx))
    rw [hz1] at h1
    rw [hj1] at h2
    have h3 := h1.div h2 one_ne_zero
    rw [zero_div] at h3
    apply h3.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (x:ℝ) ≠ 0 := ne_of_gt hx
    simp only [Pi.div_apply, slope_def_field, hz0, hj0, sub_zero]
    field_simp
  intro t ht
  have hle : ∀ᶠ s in 𝓝[>] (0:ℝ), (fun t => z t / j t) s ≤ (fun t => z t / j t) t := by
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact hqmono ⟨hs.1, le_trans hs.2.le ht.2⟩ ht hs.2.le
  have := le_of_tendsto hlim hle
  have hj := hpos t ht
  simp only at this
  exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hj))

lemma cd2 {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) :
    (∀ t, HasDerivAt f (deriv f t) t) ∧ (∀ t, HasDerivAt (deriv f) (deriv (deriv f) t) t) := by
  have h1 := contDiff_infty_iff_deriv.1 h
  have h2 := contDiff_infty_iff_deriv.1 h1.2
  exact ⟨fun t => (h1.1 t).hasDerivAt, fun t => (h2.1 t).hasDerivAt⟩

lemma gain_eq {c r : ℝ} (hcr : c * r ^ 2 < 6) : gain c r = 1 + c / (6 - c * r ^ 2) * r ^ 2 := by
  have h6 : (6 - c * r ^ 2) ≠ 0 := by linarith
  unfold gain
  field_simp
  ring

lemma part3a {j k : Curve} {c r : ℝ} (hc : 0 ≤ c) (hcr : c * r ^ 2 < 6) (hj : Ray j k c r) :
    ∀ t ∈ Ioc (0:ℝ) r, j t ≤ gain c r * t := by
  obtain ⟨hjs, hj0, hj1, hjr⟩ := hj
  obtain ⟨d1, d2⟩ := cd2 hjs
  have h6 : 0 < 6 - c * r ^ 2 := by linarith
  set α := c / (6 - c * r ^ 2) with hα
  have hα0 : 0 ≤ α := div_nonneg hc h6.le
  have hαe : α * (6 - c * r ^ 2) = c := by rw [hα]; field_simp
  have hz : ∀ t, HasDerivAt (fun t => t + α * t ^ 3 - j t) (1 + 3 * α * t ^ 2 - deriv j t) t := by
    intro t
    exact (((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).const_mul α)).sub (d1 t)).congr_deriv
      (by simp; ring)
  have hz' : ∀ t, HasDerivAt (fun t => 1 + 3 * α * t ^ 2 - deriv j t)
      (6 * α * t - deriv (deriv j) t) t := by
    intro t
    exact (((hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_pow 2 t).const_mul (3 * α))).sub
      (d2 t)).congr_deriv (by simp; ring)
  have key := cmp d1 d2 hz hz' hj0 hj1 (fun t ht => (hjr t ht).1) (by simp [hj0])
    (by simp [hj1]) (by
      intro t ht
      obtain ⟨hjp, hk, hjk⟩ := hjr t ⟨ht.1, ht.2.le⟩
      rw [hjk]
      have e : j t * (6 * α * t - -k t * j t) - -k t * j t * (t + α * t ^ 3 - j t) =
          j t * (6 * α * t + k t * (t + α * t ^ 3)) := by ring
      rw [e]
      apply mul_nonneg hjp.le
      have ht0 := ht.1.le
      have h1 : 0 ≤ t + α * t ^ 3 := by
        have : 0 ≤ α * t ^ 3 := mul_nonneg hα0 (pow_nonneg ht0 3)
        linarith
      have h2 : -c * (t + α * t ^ 3) ≤ k t * (t + α * t ^ 3) := mul_le_mul_of_nonneg_right hk h1
      have htr : t ^ 2 ≤ r ^ 2 := by nlinarith [ht.1, ht.2]
      have h3 : c * α * t ^ 3 ≤ c * α * r ^ 2 * t := by
        have hca : 0 ≤ c * α * t := mul_nonneg (mul_nonneg hc hα0) ht0
        calc c * α * t ^ 3 = (c * α * t) * t ^ 2 := by ring
          _ ≤ (c * α * t) * r ^ 2 := mul_le_mul_of_nonneg_left htr hca
          _ = c * α * r ^ 2 * t := by ring
      have h4 : 6 * α * t - c * t - c * α * r ^ 2 * t = t * (α * (6 - c * r ^ 2) - c) := by ring
      rw [hαe, sub_self, mul_zero] at h4
      nlinarith)
  intro t ht
  have h5 := key t ht
  rw [gain_eq hcr, ← hα]
  have ht0 := ht.1.le
  have htr : t ^ 2 ≤ r ^ 2 := by nlinarith [ht.1, ht.2]
  have h3 : α * t ^ 3 ≤ α * r ^ 2 * t := by
    have hca : 0 ≤ α * t := mul_nonneg hα0 ht0
    calc α * t ^ 3 = (α * t) * t ^ 2 := by ring
      _ ≤ (α * t) * r ^ 2 := mul_le_mul_of_nonneg_left htr hca
      _ = α * r ^ 2 * t := by ring
  have : (1 + α * r ^ 2) * t = t + α * r ^ 2 * t := by ring
  linarith

lemma part3b_aux {j k u v : Curve} {c r L s : ℝ} (hc : 0 ≤ c) (hcr : c * r ^ 2 < 6) (hL : 0 ≤ L)
    (hs : |s| ≤ 1) (hj : Ray j k c r) (hu : Ray u v c r)
    (hkv : ∀ t ∈ Ioc (0:ℝ) r, |k t - v t| ≤ L * t) :
    ∀ t ∈ Ioc (0:ℝ) r,
      0 ≤ L * gain c r / (12 - c * r ^ 2) * t ^ 4 - s * (j t - u t) := by
  have hug := part3a hc hcr hu
  obtain ⟨hjs, hj0, hj1, hjr⟩ := hj
  obtain ⟨hus, hu0, hu1, hur⟩ := hu
  obtain ⟨d1, d2⟩ := cd2 hjs
  obtain ⟨e1, e2⟩ := cd2 hus
  have h12 : 0 < 12 - c * r ^ 2 := by linarith
  have hg : 0 ≤ gain c r := by
    unfold gain
    apply inv_nonneg.2
    have : 0 ≤ c * r ^ 2 := mul_nonneg hc (sq_nonneg r)
    linarith
  set β := L * gain c r / (12 - c * r ^ 2) with hβ
  have hβ0 : 0 ≤ β := div_nonneg (mul_nonneg hL hg) h12.le
  have hβe : β * (12 - c * r ^ 2) = L * gain c r := by rw [hβ]; field_simp
  have hz : ∀ t, HasDerivAt (fun t => β * t ^ 4 - s * (j t - u t))
      (β * (4 * t ^ 3) - s * (deriv j t - deriv u t)) t := by
    intro t
    exact (((hasDerivAt_pow 4 t).const_mul β).sub (((d1 t).sub (e1 t)).const_mul s)).congr_deriv
      (by simp)
  have hz' : ∀ t, HasDerivAt (fun t => β * (4 * t ^ 3) - s * (deriv j t - deriv u t))
      (β * (12 * t ^ 2) - s * (deriv (deriv j) t - deriv (deriv u) t)) t := by
    intro t
    exact ((((hasDerivAt_pow 3 t).const_mul 4).const_mul β).sub
      (((d2 t).sub (e2 t)).const_mul s)).congr_deriv (by push_cast; ring)
  have key := cmp d1 d2 hz hz' hj0 hj1 (fun t ht => (hjr t ht).1) (by simp [hj0, hu0])
    (by simp [hj1, hu1]) (by
      intro t ht
      have ht' : t ∈ Ioc (0:ℝ) r := ⟨ht.1, ht.2.le⟩
      obtain ⟨hjp, hk, hjk⟩ := hjr t ht'
      obtain ⟨hup, hv, huv⟩ := hur t ht'
      rw [hjk, huv]
      have e : j t * (β * (12 * t ^ 2) - s * (-k t * j t - -v t * u t)) -
          -k t * j t * (β * t ^ 4 - s * (j t - u t)) =
          j t * (12 * β * t ^ 2 + k t * β * t ^ 4 + s * (k t - v t) * u t) := by ring
      rw [e]
      apply mul_nonneg hjp.le
      have ht0 := ht.1.le
      have htr : t ^ 2 ≤ r ^ 2 := by nlinarith [ht.1, ht.2]
      have h1 : -c * (β * t ^ 4) ≤ k t * (β * t ^ 4) :=
        mul_le_mul_of_nonneg_right hk (mul_nonneg hβ0 (pow_nonneg ht0 4))
      have h2 : c * β * t ^ 4 ≤ c * β * r ^ 2 * t ^ 2 := by
        have hca : 0 ≤ c * β * t ^ 2 := mul_nonneg (mul_nonneg hc hβ0) (sq_nonneg t)
        calc c * β * t ^ 4 = (c * β * t ^ 2) * t ^ 2 := by ring
          _ ≤ (c * β * t ^ 2) * r ^ 2 := mul_le_mul_of_nonneg_left htr hca
          _ = c * β * r ^ 2 * t ^ 2 := by ring
      have h3 : -(u t * |k t - v t|) ≤ s * (k t - v t) * u t := by
        have : |s * (k t - v t)| ≤ |k t - v t| := by
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) hs
        have h' := neg_abs_le (s * (k t - v t))
        have : -|k t - v t| ≤ s * (k t - v t) := by linarith
        nlinarith [hup]
      have h4 : u t * |k t - v t| ≤ gain c r * t * (L * t) :=
        mul_le_mul (hug t ht') (hkv t ht') (abs_nonneg _) (mul_nonneg hg ht0)
      have h5 : 12 * β * t ^ 2 - c * β * r ^ 2 * t ^ 2 = (β * (12 - c * r ^ 2)) * t ^ 2 := by ring
      rw [hβe] at h5
      nlinarith)
  exact key

lemma part3 {j k u v : Curve} {c r L : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hcr : c * r ^ 2 < 6)
    (hL : 0 ≤ L) (hj : Ray j k c r) (hu : Ray u v c r)
    (hkv : ∀ t ∈ Ioc (0:ℝ) r, |k t - v t| ≤ L * t) :
    (∀ t ∈ Ioc (0:ℝ) r, j t ≤ gain c r * t) ∧
      |(j r / r) ^ 2 - (u r / r) ^ 2| ≤ 2 * L * (gain c r) ^ 2 * r ^ 3 / (12 - c * r ^ 2) := by
  refine ⟨part3a hc hcr hj, ?_⟩
  have hrr : r ∈ Ioc (0:ℝ) r := ⟨hr, le_refl r⟩
  have p1 := part3b_aux hc hcr hL (s := 1) (by simp) hj hu hkv r hrr
  have p2 := part3b_aux hc hcr hL (s := -1) (by simp) hj hu hkv r hrr
  have hjg := part3a hc hcr hj r hrr
  have hug := part3a hc hcr hu r hrr
  have hjp := (hj.2.2.2 r hrr).1
  have hup := (hu.2.2.2 r hrr).1
  have h12 : 0 < 12 - c * r ^ 2 := by linarith
  set g := gain c r
  set β := L * g / (12 - c * r ^ 2) with hβ
  have hd : |j r - u r| ≤ β * r ^ 4 := by
    rw [abs_le]; constructor <;> linarith
  have hs : |j r + u r| ≤ 2 * g * r := by
    rw [abs_of_pos (by linarith)]; linarith
  have e : (j r / r) ^ 2 - (u r / r) ^ 2 = (j r - u r) * (j r + u r) / r ^ 2 := by
    field_simp
    ring
  rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < r ^ 2)]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < r ^ 2)]
  calc |j r - u r| * |j r + u r| ≤ (β * r ^ 4) * (2 * g * r) :=
        mul_le_mul hd hs (abs_nonneg _) (by
          have : 0 ≤ β := by
            apply div_nonneg _ h12.le
            apply mul_nonneg hL
            unfold g gain
            apply inv_nonneg.2
            have : 0 ≤ c * r ^ 2 := mul_nonneg hc (sq_nonneg r)
            linarith
          positivity)
    _ = 2 * L * g ^ 2 * r ^ 3 / (12 - c * r ^ 2) * r ^ 2 := by
        rw [hβ]; field_simp

lemma part4 (J : Polar) (c r B : ℝ) (hc : 0 ≤ c) (hr : 0 < r) (hcr : c * r ^ 2 < 6) (hB : 0 ≤ B)
    (hray : ∀ θ, Ray (fun t => J t θ) (fun t => K J t θ) c r)
    (hK : ∀ t ∈ Ioc (0:ℝ) r, Differentiable ℝ (K J t) ∧
        ∀ θ, |deriv (K J t) θ| ≤ B * J t θ) :
    ∀ θ, |deriv (coefficient J r) θ| ≤
      2 * B * (gain c r) ^ 3 * r ^ 3 / (12 - c * r ^ 2) := by
  intro θ
  have h12 : 0 < 12 - c * r ^ 2 := by linarith
  have hg : 0 ≤ gain c r := by
    unfold gain
    apply inv_nonneg.2
    have : 0 ≤ c * r ^ 2 := mul_nonneg hc (sq_nonneg r)
    linarith
  set Λ := 2 * B * (gain c r) ^ 3 * r ^ 3 / (12 - c * r ^ 2) with hΛdef
  have hΛ : 0 ≤ Λ := by positivity
  have hlip : ∀ θ₁ θ₂, |coefficient J r θ₁ - coefficient J r θ₂| ≤ Λ * |θ₁ - θ₂| := by
    intro θ₁ θ₂
    have hkv : ∀ t ∈ Ioc (0:ℝ) r,
        |(fun t => K J t θ₁) t - (fun t => K J t θ₂) t| ≤ (B * gain c r * |θ₁ - θ₂|) * t := by
      intro t ht
      obtain ⟨hd, hb⟩ := hK t ht
      have := Convex.norm_image_sub_le_of_norm_deriv_le (f := K J t) (s := univ)
        (C := B * (gain c r * t)) (fun x _ => hd x) (fun x _ => by
          rw [Real.norm_eq_abs]
          exact le_trans (hb x) (mul_le_mul_of_nonneg_left (part3a hc hcr (hray x) t ht) hB))
        convex_univ (mem_univ θ₂) (mem_univ θ₁)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
      calc |K J t θ₁ - K J t θ₂| ≤ B * (gain c r * t) * |θ₁ - θ₂| := this
        _ = (B * gain c r * |θ₁ - θ₂|) * t := by ring
    have := (part3 hc hr hcr (by positivity) (hray θ₁) (hray θ₂) hkv).2
    unfold coefficient
    calc |(J r θ₁ / r) ^ 2 - (J r θ₂ / r) ^ 2|
        ≤ 2 * (B * gain c r * |θ₁ - θ₂|) * gain c r ^ 2 * r ^ 3 / (12 - c * r ^ 2) := this
      _ = Λ * |θ₁ - θ₂| := by rw [hΛdef]; ring
  have hL : LipschitzWith ⟨Λ, hΛ⟩ (coefficient J r) :=
    LipschitzWith.of_dist_le_mul (fun x y => by
      rw [Real.dist_eq, Real.dist_eq]
      exact hlip x y)
  have := norm_deriv_le_of_lipschitz (x₀ := θ) hL
  rw [Real.norm_eq_abs] at this
  exact this

lemma bump (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ χ r = 1 ∧
    (∀ t, |χ t| ≤ 1) ∧ (∀ t, r / 2 ≤ |t - r| → χ t = 0) ∧ (∀ᶠ t in 𝓝 r, χ t = 1) := by
  let b : ContDiffBump r := ⟨r / 4, r / 2, by linarith [hr.1], by linarith [hr.1]⟩
  refine ⟨b, b.contDiff, ?_, ?_, ?_, ?_⟩
  · exact b.one_of_mem_closedBall (Metric.mem_closedBall_self (by simp [b]; linarith [hr.1]))
  · intro t
    rw [abs_le]
    exact ⟨by linarith [b.nonneg (x := t)], b.le_one⟩
  · intro t ht
    apply b.zero_of_le_dist
    simpa [b, Real.dist_eq] using ht
  · filter_upwards [Metric.ball_mem_nhds r (by linarith [hr.1] : (0:ℝ) < r / 4)] with t ht
    exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)

lemma dd {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (D : ℝ) :
    deriv (deriv (fun t => sin t + D * χ t)) = fun t => -sin t + D * deriv (deriv χ) t := by
  obtain ⟨d1, d2⟩ := cd2 hχ
  have h1 : deriv (fun t => sin t + D * χ t) = fun t => cos t + D * deriv χ t :=
    funext fun t => ((hasDerivAt_sin t).add ((d1 t).const_mul D)).deriv
  rw [h1]
  exact funext fun t => ((hasDerivAt_cos t).add ((d2 t).const_mul D)).deriv

lemma construct (r ε : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (hε : ε ∈ Ioo (0:ℝ) 1) :
    ∃ χ : ℝ → ℝ, ∃ d : ℝ, 0 < d ∧ ContDiff ℝ ∞ χ ∧ χ r = 1 ∧ deriv (deriv χ) r = 0 ∧
      ∀ f : Curve, ContDiff ℝ ∞ f → Periodic f (2 * π) → (∀ θ, |f θ| ≤ 1) →
        Pinched (fun t θ => sin t + d * f θ * χ t) ε := by
  obtain ⟨χ, hχ, hχr, hχ1, hχ0, hχn⟩ := bump r hr
  obtain ⟨_, d2⟩ := cd2 hχ
  have hcont2 : Continuous (deriv (deriv χ)) := by
    have h1 := contDiff_infty_iff_deriv.1 hχ
    have h2 := contDiff_infty_iff_deriv.1 h1.2
    exact h2.2.continuous
  obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := r / 2) (b := 3 * r / 2)).exists_bound_of_continuousOn
    hcont2.continuousOn
  set C := max C0 0 with hCdef
  have hC : 0 ≤ C := le_max_right _ _
  have hCb : ∀ t ∈ Icc (r / 2) (3 * r / 2), |deriv (deriv χ) t| ≤ C := fun t ht =>
    le_trans (by simpa [Real.norm_eq_abs] using hC0 t ht) (le_max_left _ _)
  have hpi := Real.pi_gt_three
  set m := sin (r / 2) with hm
  have hm0 : 0 < m := sin_pos_of_pos_of_lt_pi (by linarith [hr.1]) (by linarith [hr.2])
  have hsin : ∀ t ∈ Icc (r / 2) (3 * r / 2), m ≤ sin t := by
    intro t ht
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hr.1]) (by linarith [ht.2, hr.2])
      ht.1
  set d := min (m / 2) (ε * m / (2 * (C + 1))) with hd
  have hd0 : 0 < d := lt_min (by linarith) (by
    apply div_pos (mul_pos hε.1 hm0); linarith)
  have hd1 : d ≤ m / 2 := min_le_left _ _
  have hd2 : d ≤ ε * m / (2 * (C + 1)) := min_le_right _ _
  have hχ2r : deriv (deriv χ) r = 0 := by
    have h0 : χ =ᶠ[𝓝 r] (fun _ => (1:ℝ)) := hχn
    have h1 : deriv χ =ᶠ[𝓝 r] deriv (fun _ => (1:ℝ)) := h0.deriv
    rw [h1.deriv_eq]
    simp
  refine ⟨χ, d, hd0, hχ, hχr, hχ2r, ?_⟩
  intro f hf hfp hf1
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun p : ℝ × ℝ => sin p.1 + d * f p.2 * χ p.1)
    exact (contDiff_sin.comp contDiff_fst).add
      ((contDiff_const.mul (hf.comp contDiff_snd)).mul (hχ.comp contDiff_fst))
  · intro t θ
    show sin t + d * f (θ + 2 * π) * χ t = sin t + d * f θ * χ t
    rw [hfp θ]
  · refine ⟨r / 2, by linarith [hr.1], ?_⟩
    intro t θ ht
    have : χ t = 0 := by
      apply hχ0
      rcases ht with ht | ht
      · rw [abs_of_nonpos (by linarith [hr.1])]; linarith
      · rw [abs_of_nonneg (by linarith [hr.2])]; linarith [hr.2]
    show sin t + d * f θ * χ t = sin t
    rw [this, mul_zero, add_zero]
  · intro t ht θ
    have hK : K (fun t θ => sin t + d * f θ * χ t) t θ =
        -(-sin t + d * f θ * deriv (deriv χ) t) / (sin t + d * f θ * χ t) := by
      unfold K
      rw [dd hχ (d * f θ)]
    rw [hK]
    by_cases hin : |t - r| ≤ r / 2
    · have hI : t ∈ Icc (r / 2) (3 * r / 2) := by
        rw [abs_le] at hin; constructor <;> linarith
      have hst := hsin t hI
      have hfθ := hf1 θ
      have hχt := hχ1 t
      have hDχ : |d * f θ * χ t| ≤ d := by
        rw [abs_mul, abs_mul, abs_of_pos hd0]
        calc d * |f θ| * |χ t| ≤ d * 1 * 1 := by gcongr
          _ = d := by ring
      have hJ : m / 2 ≤ sin t + d * f θ * χ t := by
        have := neg_abs_le (d * f θ * χ t)
        linarith
      have hJp : 0 < sin t + d * f θ * χ t := by linarith
      refine ⟨hJp, ?_⟩
      have e : -(-sin t + d * f θ * deriv (deriv χ) t) / (sin t + d * f θ * χ t) - 1 =
          -(d * f θ * (deriv (deriv χ) t + χ t)) / (sin t + d * f θ * χ t) := by
        field_simp
        ring
      rw [e, abs_div, abs_neg, abs_of_pos hJp, div_le_iff₀ hJp]
      have hN : |d * f θ * (deriv (deriv χ) t + χ t)| ≤ d * (C + 1) := by
        rw [abs_mul, abs_mul, abs_of_pos hd0]
        have h1 : |deriv (deriv χ) t + χ t| ≤ C + 1 :=
          le_trans (abs_add_le _ _) (add_le_add (hCb t hI) hχt)
        calc d * |f θ| * |deriv (deriv χ) t + χ t| ≤ d * 1 * (C + 1) := by gcongr
          _ = d * (C + 1) := by ring
      have hC1 : 0 < 2 * (C + 1) := by linarith
      have h3 : d * (C + 1) ≤ ε * (m / 2) := by
        have := mul_le_mul_of_nonneg_right hd2 (by linarith : (0:ℝ) ≤ C + 1)
        have e2 : ε * m / (2 * (C + 1)) * (C + 1) = ε * (m / 2) := by field_simp
        linarith
      have h4 : ε * (m / 2) ≤ ε * (sin t + d * f θ * χ t) :=
        mul_le_mul_of_nonneg_left hJ hε.1.le
      linarith
    · push Not at hin
      have hev : ∀ᶠ s in 𝓝 t, χ s = 0 := by
        have hopen : IsOpen {s : ℝ | r / 2 < |s - r|} :=
          isOpen_lt continuous_const ((continuous_id.sub continuous_const).abs)
        filter_upwards [hopen.mem_nhds hin] with s hs
        exact hχ0 s hs.le
      have h0 : χ t = 0 := hev.self_of_nhds
      have h2 : deriv (deriv χ) t = 0 := by
        have h00 : χ =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := hev
        have h1 : deriv χ =ᶠ[𝓝 t] deriv (fun _ => (0:ℝ)) := h00.deriv
        rw [h1.deriv_eq]
        simp
      have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 ht.2
      refine ⟨by simp [h0, hs], ?_⟩
      rw [h0, h2]
      have : -(-sin t + d * f θ * 0) / (sin t + d * f θ * 0) = 1 := by
        rw [mul_zero, add_zero, add_zero, neg_neg, div_self hs.ne']
      rw [this, sub_self, abs_zero]
      exact hε.1.le

lemma part2 (r ε M : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (hε : ε ∈ Ioo (0:ℝ) 1) :
    ∃ J : Polar, Pinched J ε ∧ (∃ t ∈ Ioo (0:ℝ) π, ∃ θ, K J t θ ≠ 1) ∧
      M < deriv (coefficient J r) 0 := by
  obtain ⟨χ, d, hd0, hχ, hχr, hχ2, hP⟩ := construct r ε hr hε
  have hpi := Real.pi_gt_three
  have hsr : 0 < sin r := sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2])
  obtain ⟨N, hN⟩ := exists_nat_gt (M * r ^ 2 / (2 * d * sin r))
  have hn0 : (0:ℝ) < (N:ℝ) + 1 := by positivity
  have hf : ContDiff ℝ ∞ (fun θ : ℝ => sin (((N:ℝ) + 1) * θ)) :=
    contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hfp : Periodic (fun θ : ℝ => sin (((N:ℝ) + 1) * θ)) (2 * π) := by
    intro θ
    show sin (((N:ℝ) + 1) * (θ + 2 * π)) = sin (((N:ℝ) + 1) * θ)
    have : ((N:ℝ) + 1) * (θ + 2 * π) = ((N:ℝ) + 1) * θ + ((N + 1 : ℕ) : ℝ) * (2 * π) := by
      push_cast; ring
    rw [this, sin_add_nat_mul_two_pi]
  have hf1 : ∀ θ, |(fun θ : ℝ => sin (((N:ℝ) + 1) * θ)) θ| ≤ 1 := fun θ => abs_sin_le_one _
  refine ⟨_, hP _ hf hfp hf1, ⟨r, ⟨hr.1, by linarith [hr.2]⟩, π / (2 * ((N:ℝ) + 1)), ?_⟩, ?_⟩
  · unfold K
    rw [dd hχ]
    simp only
    rw [hχ2, hχr]
    have e : ((N:ℝ) + 1) * (π / (2 * ((N:ℝ) + 1))) = π / 2 := by
      field_simp
    rw [e, sin_pi_div_two]
    intro h
    rw [mul_zero, add_zero, neg_neg, mul_one, mul_one, div_eq_one_iff_eq (by linarith)] at h
    linarith
  · have h1 : HasDerivAt (fun θ : ℝ => sin (((N:ℝ) + 1) * θ)) (cos (((N:ℝ) + 1) * 0) * ((N:ℝ) + 1)) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).const_mul ((N:ℝ) + 1)).sin
      simpa using this
    have h2 : HasDerivAt (fun θ => ((sin r + d * sin (((N:ℝ) + 1) * θ) * χ r) / r) ^ 2)
        (↑2 * ((sin r + d * sin (((N:ℝ) + 1) * 0) * χ r) / r) ^ (2 - 1) *
          (d * (cos (((N:ℝ) + 1) * 0) * ((N:ℝ) + 1)) * χ r / r)) 0 :=
      ((((h1.const_mul d).mul_const (χ r)).const_add (sin r)).div_const r).pow 2
    have e : deriv (coefficient (fun t θ => sin t + d * sin (((N:ℝ) + 1) * θ) * χ t) r) 0 =
        2 * d * ((N:ℝ) + 1) * sin r / r ^ 2 := by
      rw [show coefficient (fun t θ => sin t + d * sin (((N:ℝ) + 1) * θ) * χ t) r =
        (fun θ => ((sin r + d * sin (((N:ℝ) + 1) * θ) * χ r) / r) ^ 2) from rfl]
      rw [h2.deriv, hχr]
      have hr0 : r ≠ 0 := hr.1.ne'
      simp
      field_simp
    rw [e]
    have hdr : 0 < 2 * d * sin r := mul_pos (mul_pos two_pos hd0) hsr
    rw [div_lt_iff₀ hdr] at hN
    rw [lt_div_iff₀ (pow_pos hr.1 2)]
    nlinarith

end OMA.W3017b

open OMA.W3017b in
theorem OMA.solution : type_of% @OMA.S_mo_501997.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r ε hr hε
    obtain ⟨χ, d, hd0, hχ, hχr, _, hP⟩ := construct r ε hr hε
    refine ⟨d, hd0, fun f hf hfp hf1 => ⟨_, hP f hf hfp hf1, fun θ => ?_⟩⟩
    show Real.sin r + d * f θ * χ r = Real.sin r + d * f θ
    rw [hχr, mul_one]
  · intro r ε M hr hε
    exact part2 r ε M hr hε
  · intro j k u v c r L hc hr hcr hL hj hu hkv
    exact part3 hc hr hcr hL hj hu hkv
  · intro J c r B hc hr hcr hB hray hK
    exact part4 J c r B hc hr hcr hB hray hK

