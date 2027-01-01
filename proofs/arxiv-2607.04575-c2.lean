import OMAStatements.S_arxiv_2607_04575_c2
import Mathlib

namespace L3KE6

open Filter Topology Set

/-- Second derivative from a derivative known on `t > 0`. -/
lemma dd {f f1 : ℝ → ℝ} {t a : ℝ} (ht : 0 < t)
    (h1 : ∀ s, 0 < s → HasDerivAt f (f1 s) s) (h2 : HasDerivAt f1 a t) :
    deriv (deriv f) t = a := by
  have : deriv f =ᶠ[𝓝 t] f1 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using (h1 s hs).deriv
  rw [this.deriv_eq]
  exact h2.deriv

lemma d1 {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Ioi 0)) :
    ∀ s, 0 < s → HasDerivAt v (deriv v s) s := fun s hs =>
  ((hv.contDiffAt (Ioi_mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt

lemma d2 {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Ioi 0)) :
    ∀ s, 0 < s → HasDerivAt (deriv v) (deriv (deriv v) s) s := by
  have h := hv.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)
  intro s hs
  exact ((h.contDiffAt (Ioi_mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt

lemma d3 {v : ℝ → ℝ} (hv : ContDiffOn ℝ 3 v (Ioi 0)) :
    ∀ s, 0 < s → HasDerivAt (deriv (deriv v)) (deriv (deriv (deriv v)) s) s := by
  have h := (hv.deriv_of_isOpen isOpen_Ioi (m := 2) (by norm_num)).deriv_of_isOpen
    isOpen_Ioi (m := 1) (by norm_num)
  intro s hs
  exact ((h.contDiffAt (Ioi_mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt

/-- First derivative of `s ^ a * v s`. -/
lemma hz1 {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Ioi 0)) (a : ℝ) :
    ∀ s, 0 < s → HasDerivAt (fun s => s ^ a * v s)
      (a * s ^ (a - 1) * v s + s ^ a * deriv v s) s := fun s hs =>
  (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).mul (d1 hv s hs)

/-- Second derivative of `s ^ a * v s`. -/
lemma hz2 {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Ioi 0)) (a : ℝ) :
    ∀ s, 0 < s → HasDerivAt (fun s => a * s ^ (a - 1) * v s + s ^ a * deriv v s)
      (a * ((a - 1) * s ^ (a - 1 - 1)) * v s + a * s ^ (a - 1) * deriv v s
        + (a * s ^ (a - 1) * deriv v s + s ^ a * deriv (deriv v) s)) s := fun s hs =>
  ((((Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hs.ne')).const_mul a).mul
    (d1 hv s hs)).add ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).mul (d2 hv s hs)))

lemma pw1 {t : ℝ} (ht : 0 < t) (a : ℝ) : t ^ (a - 1) = t ^ a / t := by
  rw [Real.rpow_sub ht, Real.rpow_one]

lemma pw2 {t : ℝ} (ht : 0 < t) (a : ℝ) : t ^ (a - 1 - 1) = t ^ a / t ^ 2 := by
  rw [pw1 ht, pw1 ht]
  field_simp

/-- The Liouville identity with the second derivative written out. -/
lemma liou (v : ℝ → ℝ) (μ k : ℝ) {t : ℝ} (ht : 0 < t) :
    μ / 2 * ((μ / 2 - 1) * t ^ (μ / 2 - 1 - 1)) * v t + μ / 2 * t ^ (μ / 2 - 1) * deriv v t
        + (μ / 2 * t ^ (μ / 2 - 1) * deriv v t + t ^ (μ / 2) * deriv (deriv v) t)
      + (k ^ 2 + μ * (2 - μ) / (4 * t ^ 2)) * (t ^ (μ / 2) * v t)
      = t ^ (μ / 2) * OMA.S_arxiv_2607_04575_c2.L μ k v t := by
  unfold OMA.S_arxiv_2607_04575_c2.L
  rw [pw2 ht, pw1 ht]
  field_simp
  ring

lemma part1 {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Ioi 0)) (μ k : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun s => s ^ (μ / 2) * v s)) t
        + (k ^ 2 + μ * (2 - μ) / (4 * t ^ 2)) * (t ^ (μ / 2) * v t)
        = t ^ (μ / 2) * OMA.S_arxiv_2607_04575_c2.L μ k v t := by
  rw [dd ht (hz1 hv (μ / 2)) (hz2 hv (μ / 2) t ht)]
  exact liou v μ k ht

lemma part2 {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Ioi 0)) (μ k : ℝ) {t : ℝ} (ht : 0 < t) :
    OMA.S_arxiv_2607_04575_c2.L (2 - μ) k (fun s => s ^ (μ - 1) * v s) t
      = t ^ (μ - 1) * OMA.S_arxiv_2607_04575_c2.L μ k v t := by
  unfold OMA.S_arxiv_2607_04575_c2.L
  rw [dd ht (hz1 hv (μ - 1)) (hz2 hv (μ - 1) t ht), (hz1 hv (μ - 1) t ht).deriv,
    pw2 ht (μ - 1), pw1 ht (μ - 1)]
  field_simp
  ring

lemma part4 {v : ℝ → ℝ} (hv : ContDiffOn ℝ 3 v (Ioi 0)) (μ k : ℝ) {t : ℝ} (ht : 0 < t) :
    OMA.S_arxiv_2607_04575_c2.L (μ + 2) k (fun s => deriv v s / s) t
      = deriv (OMA.S_arxiv_2607_04575_c2.L μ k v) t / t := by
  have hv2 : ContDiffOn ℝ 2 v (Ioi 0) := hv.of_le (by norm_num)
  have h1 : ∀ s, 0 < s → HasDerivAt (fun s => deriv v s / s)
      ((deriv (deriv v) s * s - deriv v s * 1) / s ^ 2) s := fun s hs =>
    (d2 hv2 s hs).div (hasDerivAt_id' s) hs.ne'
  have h2 : HasDerivAt (fun s => (deriv (deriv v) s * s - deriv v s * 1) / s ^ 2)
      (((deriv (deriv (deriv v)) t * t + deriv (deriv v) t * 1 - deriv (deriv v) t * 1) * t ^ 2
        - (deriv (deriv v) t * t - deriv v t * 1) * ((2 : ℕ) * t ^ (2 - 1))) / (t ^ 2) ^ 2) t :=
    ((((d3 hv t ht).mul (hasDerivAt_id' t)).sub ((d2 hv2 t ht).mul_const 1)).div
      (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht.ne'))
  have hL : HasDerivAt (OMA.S_arxiv_2607_04575_c2.L μ k v)
      (deriv (deriv (deriv v)) t + ((0 * t - μ * 1) / t ^ 2 * deriv v t
        + μ / t * deriv (deriv v) t) + k ^ 2 * deriv v t) t := by
    have := ((d3 hv t ht).add
      (((hasDerivAt_const t μ).div (hasDerivAt_id' t) ht.ne').mul (d2 hv2 t ht))).add
      ((d1 hv2 t ht).const_mul (k ^ 2))
    exact this
  unfold OMA.S_arxiv_2607_04575_c2.L
  rw [dd ht h1 h2, (h1 t ht).deriv]
  unfold OMA.S_arxiv_2607_04575_c2.L at hL
  rw [hL.deriv]
  field_simp
  ring

lemma part3 {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Ioi 0)) (μ k : ℝ) (hμ : 0 < μ)
    (hμ2 : μ ≤ 2) (hk : 0 < k)
    (hL : ∀ t : ℝ, 0 < t → OMA.S_arxiv_2607_04575_c2.L μ k v t = 0) (t : ℝ) (ht : 1 ≤ t) :
    |v t| ≤ t ^ (-(μ / 2)) *
      Real.sqrt ((μ / 2 * v 1 + deriv v 1) ^ 2 + (k ^ 2 + μ * (2 - μ) / 4) * v 1 ^ 2) / k := by
  set a := μ / 2 with ha
  set z : ℝ → ℝ := fun s => s ^ a * v s with hzdef
  set z1 : ℝ → ℝ := fun s => a * s ^ (a - 1) * v s + s ^ a * deriv v s with hz1def
  set g : ℝ → ℝ := fun s => k ^ 2 + μ * (2 - μ) / (4 * s ^ 2) with hgdef
  set E : ℝ → ℝ := fun s => z1 s ^ 2 + g s * z s ^ 2 with hEdef
  have hc : 0 ≤ μ * (2 - μ) := mul_nonneg hμ.le (by linarith)
  have hg : ∀ s, 0 < s → HasDerivAt g (-(μ * (2 - μ)) / (2 * s ^ 3)) s := by
    intro s hs
    have h0 := (hasDerivAt_const s (k ^ 2)).add ((hasDerivAt_const s (μ * (2 - μ))).div
      ((hasDerivAt_pow 2 s).const_mul 4) (by positivity))
    have h0' : HasDerivAt g _ s := h0
    convert h0' using 1
    simp only [Nat.cast_ofNat]
    field_simp
    ring
  have hZ : ∀ s, 0 < s → HasDerivAt z1
      (a * ((a - 1) * s ^ (a - 1 - 1)) * v s + a * s ^ (a - 1) * deriv v s
        + (a * s ^ (a - 1) * deriv v s + s ^ a * deriv (deriv v) s)) s := hz2 hv a
  have hE : ∀ s, 0 < s → HasDerivAt E
      (2 * z1 s * (a * ((a - 1) * s ^ (a - 1 - 1)) * v s + a * s ^ (a - 1) * deriv v s
        + (a * s ^ (a - 1) * deriv v s + s ^ a * deriv (deriv v) s))
        + (-(μ * (2 - μ)) / (2 * s ^ 3) * z s ^ 2
          + g s * (2 * z s * (a * s ^ (a - 1) * v s + s ^ a * deriv v s)))) s := by
    intro s hs
    have h1 := (hZ s hs).pow 2
    have h2 := (hg s hs).mul ((hz1 hv a s hs).pow 2)
    have h3 := h1.add h2
    have h3' : HasDerivAt E _ s := h3
    convert h3' using 1
    simp only [hzdef, Pi.pow_apply, Nat.cast_ofNat]
    ring
  have hEn : ∀ s, 0 < s → deriv E s ≤ 0 := by
    intro s hs
    rw [(hE s hs).deriv]
    have key := liou v μ k hs
    rw [hL s hs, mul_zero] at key
    have hz : z s = s ^ a * v s := rfl
    have hzz : z1 s = a * s ^ (a - 1) * v s + s ^ a * deriv v s := rfl
    have hgg : g s = k ^ 2 + μ * (2 - μ) / (4 * s ^ 2) := rfl
    rw [hgg, hz, ← hzz]
    have e : 2 * z1 s * (a * ((a - 1) * s ^ (a - 1 - 1)) * v s + a * s ^ (a - 1) * deriv v s
        + (a * s ^ (a - 1) * deriv v s + s ^ a * deriv (deriv v) s))
        + (-(μ * (2 - μ)) / (2 * s ^ 3) * (s ^ a * v s) ^ 2
          + (k ^ 2 + μ * (2 - μ) / (4 * s ^ 2)) * (2 * (s ^ a * v s) * z1 s))
        = 2 * z1 s * (μ / 2 * ((μ / 2 - 1) * s ^ (μ / 2 - 1 - 1)) * v s
            + μ / 2 * s ^ (μ / 2 - 1) * deriv v s
            + (μ / 2 * s ^ (μ / 2 - 1) * deriv v s + s ^ (μ / 2) * deriv (deriv v) s)
            + (k ^ 2 + μ * (2 - μ) / (4 * s ^ 2)) * (s ^ (μ / 2) * v s))
          + (-(μ * (2 - μ)) / (2 * s ^ 3) * (s ^ a * v s) ^ 2) := by
      rw [ha]
      ring
    rw [e, key, mul_zero, zero_add]
    have : 0 ≤ (s ^ a * v s) ^ 2 := sq_nonneg _
    have h3 : 0 < 2 * s ^ 3 := by positivity
    have : -(μ * (2 - μ)) / (2 * s ^ 3) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h3.le
    nlinarith
  have hanti : AntitoneOn E (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun s hs => (hE s hs).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun s hs => (hE s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      exact fun s hs => hEn s hs
  have ht0 : 0 < t := by linarith
  have hle : E t ≤ E 1 := hanti (show (1 : ℝ) ∈ Ioi 0 by norm_num) ht0 ht
  have hE1 : E 1 = (μ / 2 * v 1 + deriv v 1) ^ 2 + (k ^ 2 + μ * (2 - μ) / 4) * v 1 ^ 2 := by
    simp only [hEdef, hz1def, hgdef, hzdef, Real.one_rpow, ha]
    ring
  have hEt : k ^ 2 * z t ^ 2 ≤ E t := by
    simp only [hEdef, hgdef]
    have : 0 ≤ μ * (2 - μ) / (4 * t ^ 2) * z t ^ 2 := by positivity
    nlinarith [sq_nonneg (z1 t)]
  set S := (μ / 2 * v 1 + deriv v 1) ^ 2 + (k ^ 2 + μ * (2 - μ) / 4) * v 1 ^ 2 with hS
  have hzk : (z t * k) ^ 2 ≤ S := by
    rw [← hE1]
    nlinarith
  have habs : |z t| * k ≤ Real.sqrt S := by
    have := Real.abs_le_sqrt hzk
    rwa [abs_mul, abs_of_pos hk] at this
  have hzt : |z t| ≤ Real.sqrt S / k := by
    rw [le_div_iff₀ hk]
    exact habs
  have htp : 0 < t ^ a := Real.rpow_pos_of_pos ht0 a
  have hvt : v t = t ^ (-a) * z t := by
    simp only [hzdef]
    rw [Real.rpow_neg ht0.le, inv_mul_cancel_left₀ htp.ne']
  rw [hvt, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hzt (Real.rpow_pos_of_pos ht0 _).le

end L3KE6

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_04575_c2.main := by
  intro μ k v hv
  refine ⟨fun t ht => L3KE6.part1 hv μ k ht, fun t ht => L3KE6.part2 hv μ k ht,
    fun hμ hμ2 hk hL t ht => L3KE6.part3 hv μ k hμ hμ2 hk hL t ht,
    fun hv3 t ht => L3KE6.part4 hv3 μ k ht⟩
