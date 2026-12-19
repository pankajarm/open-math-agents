import OMAStatements.S_mo_106255
import Mathlib

-- Credit: @pankajarm
-- Disproof of the second conjunct: the optimal two-function constant is 1 + O((q-1)^2).

namespace X289A

/-- For `ρ ≥ 1`: `(ρ^s - 1)^2 ≤ 4 s^2 ρ (ρ^s)^2`. -/
lemma big_case (ρ s : ℝ) (hρ : 1 ≤ ρ) (hs : 0 < s) :
    (ρ ^ s - 1) ^ 2 ≤ 4 * s ^ 2 * ρ * (ρ ^ s) ^ 2 := by
  have hρ0 : 0 < ρ := by linarith
  set w := ρ ^ s with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hρ hs.le
  have hw0 : 0 < w := by linarith
  have hlog : 1 - w⁻¹ ≤ Real.log w := Real.one_sub_inv_le_log_of_pos hw0
  have hlw : Real.log w = s * Real.log ρ := Real.log_rpow hρ0 s
  set r := Real.sqrt ρ with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = ρ := Real.sq_sqrt hρ0.le
  have hrpos : 0 < r := Real.sqrt_pos.mpr hρ0
  have hlr : Real.log r = Real.log ρ / 2 := Real.log_sqrt hρ0.le
  have hlr2 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hrpos
  have hlogρ : Real.log ρ ≤ 2 * r := by linarith
  have h1 : w - 1 ≤ w * (s * (2 * r)) := by
    have : 1 - w⁻¹ ≤ s * (2 * r) := by
      rw [hlw] at hlog
      calc 1 - w⁻¹ ≤ s * Real.log ρ := hlog
        _ ≤ s * (2 * r) := by gcongr
    have hh : w - 1 = w * (1 - w⁻¹) := by field_simp
    rw [hh]; gcongr
  have h2 : 0 ≤ w - 1 := by linarith
  calc (w - 1) ^ 2 ≤ (w * (s * (2 * r))) ^ 2 := by gcongr
    _ = 4 * s ^ 2 * r ^ 2 * w ^ 2 := by ring
    _ = 4 * s ^ 2 * ρ * w ^ 2 := by rw [hr2]

/-- For `z ≥ 1` and `0 < s ≤ 1/2`: `(z^s - 1)^2 ≤ 16 s^2 z z^s`. -/
lemma small_case (z s : ℝ) (hz : 1 ≤ z) (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    (z ^ s - 1) ^ 2 ≤ 16 * s ^ 2 * z * z ^ s := by
  have hz0 : 0 < z := by linarith
  set w := z ^ s with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hz hs.le
  have hw0 : 0 < w := by linarith
  have hlog : 1 - w⁻¹ ≤ Real.log w := Real.one_sub_inv_le_log_of_pos hw0
  have hlw : Real.log w = s * Real.log z := Real.log_rpow hz0 s
  have hl4 : Real.log z ≤ z ^ (1 / 4 : ℝ) / (1 / 4) := Real.log_le_rpow_div hz0.le (by norm_num)
  set e := z ^ (1 / 4 : ℝ) with he
  have he0 : 0 ≤ e := Real.rpow_nonneg hz0.le _
  have he2 : e ^ 2 = z ^ (1 / 2 : ℝ) := by
    rw [he, ← Real.rpow_natCast, ← Real.rpow_mul hz0.le]; norm_num
  have hwh : w ≤ z ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz hs2
  have hhh : z ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ) = z := by
    rw [← Real.rpow_add hz0]; norm_num
  have hl0 : 0 ≤ Real.log z := Real.log_nonneg hz
  have h1 : w - 1 ≤ w * (s * (4 * e)) := by
    have : 1 - w⁻¹ ≤ s * (4 * e) := by
      rw [hlw] at hlog
      calc 1 - w⁻¹ ≤ s * Real.log z := hlog
        _ ≤ s * (4 * e) := by
          gcongr
          calc Real.log z ≤ e / (1 / 4) := hl4
            _ = 4 * e := by ring
    have hh : w - 1 = w * (1 - w⁻¹) := by field_simp
    rw [hh]; gcongr
  have h2 : 0 ≤ w - 1 := by linarith
  calc (w - 1) ^ 2 ≤ (w * (s * (4 * e))) ^ 2 := by gcongr
    _ = 16 * s ^ 2 * (w * e ^ 2) * w := by ring
    _ ≤ 16 * s ^ 2 * (z ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ)) * w := by
          rw [he2]; gcongr
    _ = 16 * s ^ 2 * z * w := by rw [hhh]

/-- Core bound. -/
lemma core_bound (A N x s : ℝ) (hA : 0 ≤ A) (hAx : A ≤ x) (hAN : A ≤ N) (hN : 0 < N)
    (hx : 0 < x) (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    A * (x ^ s - N ^ s) ^ 2 / x ^ s ≤ 4 * s ^ 2 * (x * x ^ s) + 16 * s ^ 2 * (N * N ^ s) := by
  have hX : 0 < x ^ s := Real.rpow_pos_of_pos hx s
  have hY : 0 < N ^ s := Real.rpow_pos_of_pos hN s
  rw [div_le_iff₀ hX]
  rcases le_or_gt N x with hNx | hxN
  · -- x = N ρ
    have hρ : 1 ≤ x / N := by rw [le_div_iff₀ hN]; linarith
    have key := big_case (x / N) s hρ hs
    have hsplit : x ^ s = N ^ s * (x / N) ^ s := by
      rw [Real.div_rpow hx.le hN.le]; field_simp
    set w := (x / N) ^ s
    have hw0 : 0 < w := Real.rpow_pos_of_pos (by positivity) s
    have hxN : x = N * (x / N) := by field_simp
    set ρ := x / N
    rw [hsplit]
    have e1 : (N ^ s * w - N ^ s) ^ 2 = (N ^ s) ^ 2 * (w - 1) ^ 2 := by ring
    rw [e1]
    have hAρ : A * ρ ≤ N * ρ := by gcongr
    have : A * ((N ^ s) ^ 2 * (w - 1) ^ 2) ≤ A * ((N ^ s) ^ 2 * (4 * s ^ 2 * ρ * w ^ 2)) := by
      gcongr
    have h3 : A * ((N ^ s) ^ 2 * (4 * s ^ 2 * ρ * w ^ 2)) ≤
        4 * s ^ 2 * (x * (N ^ s * w)) * (N ^ s * w) := by
      have : A * ((N ^ s) ^ 2 * (4 * s ^ 2 * ρ * w ^ 2)) =
          (A * ρ) * (4 * s ^ 2 * (N ^ s * w) * (N ^ s * w)) := by ring
      rw [this]
      have : 4 * s ^ 2 * (x * (N ^ s * w)) * (N ^ s * w) =
          (N * ρ) * (4 * s ^ 2 * (N ^ s * w) * (N ^ s * w)) := by rw [← hxN]; ring
      rw [this]
      gcongr
    have h4 : 0 ≤ 16 * s ^ 2 * (N * N ^ s) * (N ^ s * w) := by positivity
    nlinarith
  · have hz : 1 ≤ N / x := by rw [le_div_iff₀ hx]; linarith
    have key := small_case (N / x) s hz hs hs2
    have hsplit : N ^ s = x ^ s * (N / x) ^ s := by
      rw [Real.div_rpow hN.le hx.le]; field_simp
    set w := (N / x) ^ s
    have hw0 : 0 < w := Real.rpow_pos_of_pos (by positivity) s
    have hNx : N = x * (N / x) := by field_simp
    set z := N / x
    rw [hsplit]
    have e1 : (x ^ s - x ^ s * w) ^ 2 = (x ^ s) ^ 2 * (w - 1) ^ 2 := by ring
    rw [e1]
    have : A * ((x ^ s) ^ 2 * (w - 1) ^ 2) ≤ A * ((x ^ s) ^ 2 * (16 * s ^ 2 * z * w)) := by
      gcongr
    have hAz : A * z ≤ x * z := by gcongr
    have h3 : A * ((x ^ s) ^ 2 * (16 * s ^ 2 * z * w)) ≤
        16 * s ^ 2 * (N * (x ^ s * w)) * x ^ s := by
      have : A * ((x ^ s) ^ 2 * (16 * s ^ 2 * z * w)) =
          (A * z) * (16 * s ^ 2 * (x ^ s * w) * x ^ s) := by ring
      rw [this]
      have : 16 * s ^ 2 * (N * (x ^ s * w)) * x ^ s =
          (x * z) * (16 * s ^ 2 * (x ^ s * w) * x ^ s) := by rw [← hNx]; ring
      rw [this]
      gcongr
    have h4 : 0 ≤ 4 * s ^ 2 * (x * x ^ s) * x ^ s := by positivity
    nlinarith

/-- Pointwise inequality. -/
lemma pointwise (a g f N s : ℝ) (hN : 0 < N) (haN : a ^ 2 ≤ N) (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    (f ^ 2 + a ^ 2) * (f ^ 2 + a ^ 2) ^ s ≤
      (f ^ 2 + g ^ 2) * (f ^ 2 + a ^ 2) ^ s + 2 * a * N ^ s * (a - g)
      + 4 * s ^ 2 * ((f ^ 2 + a ^ 2) * (f ^ 2 + a ^ 2) ^ s) + 16 * s ^ 2 * (N * N ^ s) := by
  set x := f ^ 2 + a ^ 2 with hx
  have hY : 0 < N ^ s := Real.rpow_pos_of_pos hN s
  rcases eq_or_lt_of_le (show 0 ≤ x by positivity) with hx0 | hxpos
  · have ha : a = 0 := by nlinarith [sq_nonneg f, sq_nonneg a]
    rw [← hx0, Real.zero_rpow hs.ne', ha]
    have : 0 ≤ 16 * s ^ 2 * (N * N ^ s) := by positivity
    simp; positivity
  · have hX : 0 < x ^ s := Real.rpow_pos_of_pos hxpos s
    have hc := core_bound (a ^ 2) N x s (sq_nonneg a) (by rw [hx]; nlinarith [sq_nonneg f]) haN hN
      hxpos hs hs2
    -- AM-GM: g^2 X + a^2 Y^2 / X ≥ 2 a g Y
    have amgm : 2 * a * g * N ^ s ≤ g ^ 2 * x ^ s + a ^ 2 * (N ^ s) ^ 2 / x ^ s := by
      rw [← sub_nonneg]
      have : g ^ 2 * x ^ s + a ^ 2 * (N ^ s) ^ 2 / x ^ s - 2 * a * g * N ^ s =
          (g * x ^ s - a * N ^ s) ^ 2 / x ^ s := by field_simp; ring
      rw [this]; positivity
    have expand : a ^ 2 * (x ^ s - N ^ s) ^ 2 / x ^ s =
        a ^ 2 * x ^ s - 2 * a ^ 2 * N ^ s + a ^ 2 * (N ^ s) ^ 2 / x ^ s := by
      field_simp; ring
    have hxv : x = f ^ 2 + a ^ 2 := rfl
    nlinarith


open MeasureTheory

lemma lpNorm_formula {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (q : ℝ) (hq : 0 < q)
    (u : Ω → ℝ) (hu : MemLp u (ENNReal.ofReal q) μ) (hpos : ∀ ω, 0 ≤ u ω) :
    lpNorm u (ENNReal.ofReal q) μ = (∫ ω, u ω ^ q ∂μ) ^ q⁻¹ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simpa using hq) ENNReal.ofReal_ne_top hu.1,
    ENNReal.toReal_ofReal hq.le]
  congr 2
  funext ω
  rw [Real.norm_of_nonneg (hpos ω)]

lemma integrable_rpow_of {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (q : ℝ) (hq : 0 < q)
    (u : Ω → ℝ) (hu : MemLp u (ENNReal.ofReal q) μ) (hpos : ∀ ω, 0 ≤ u ω) :
    Integrable (fun ω => u ω ^ q) μ := by
  have := hu.integrable_norm_rpow (by simpa using hq) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hq.le] at this
  refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_of_nonneg (hpos ω)]

lemma memLp_sq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (q : ℝ) (hq : 0 < q)
    (f : Ω → ℝ) (hf : MemLp f (ENNReal.ofReal (2 * q)) μ) :
    MemLp (fun ω => f ω ^ 2) (ENNReal.ofReal q) μ := by
  have h2q : ENNReal.ofReal (2 * q) / 2 = ENNReal.ofReal q := by
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1; ring
  have := hf.norm_rpow_div 2
  rw [h2q] at this
  convert this using 1
  funext ω
  simp [sq_abs]

lemma two_bound (s : ℝ) (hs0 : 0 < s) (hs : s ≤ 1 / 10) :
    OMA.S_mo_106255.TwoFunctionBound (1 + s) (1 / (1 - 20 * s ^ 2)) := by
  have hden : 0 < 1 - 20 * s ^ 2 := by nlinarith
  refine ⟨by positivity, ?_⟩
  intro Ω _ _ μ _ f g hf hg
  set q : ℝ := 1 + s with hq
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  set a : ℝ := ∫ z, g z ∂μ with ha
  have hg1 : Integrable g μ := by
    refine hg.integrable ?_
    rw [ENNReal.one_le_ofReal]; linarith
  have hf2 := memLp_sq q hq0 f hf
  have hg2 := memLp_sq q hq0 g hg
  set u : Ω → ℝ := fun ω => f ω ^ 2 + a ^ 2 with hu_def
  set v : Ω → ℝ := fun ω => f ω ^ 2 + g ω ^ 2 with hv_def
  have hu : MemLp u (ENNReal.ofReal q) μ := hf2.add (memLp_const _)
  have hv : MemLp v (ENNReal.ofReal q) μ := hf2.add hg2
  have hupos : ∀ ω, 0 ≤ u ω := fun ω => by positivity
  have hvpos : ∀ ω, 0 ≤ v ω := fun ω => by positivity
  show lpNorm u (ENNReal.ofReal q) μ ≤ 1 / (1 - 20 * s ^ 2) * lpNorm v (ENNReal.ofReal q) μ
  rw [lpNorm_formula q hq0 u hu hupos, lpNorm_formula q hq0 v hv hvpos]
  set I : ℝ := ∫ ω, u ω ^ q ∂μ with hI
  set N : ℝ := I ^ q⁻¹ with hN
  have hIint := integrable_rpow_of q hq0 u hu hupos
  have hI0 : 0 ≤ I := integral_nonneg fun ω => Real.rpow_nonneg (hupos ω) _
  have hN0 : 0 ≤ N := Real.rpow_nonneg hI0 _
  have hNq : N ^ q = I := by
    rw [hN, ← Real.rpow_mul hI0, inv_mul_cancel₀ hq0.ne', Real.rpow_one]
  -- a^2 ≤ N
  have haN : a ^ 2 ≤ N := by
    have h1 : (a ^ 2) ^ q ≤ I := by
      have : ∫ _ω, (a ^ 2) ^ q ∂μ ≤ I :=
        integral_mono (integrable_const _) hIint fun ω =>
          Real.rpow_le_rpow (sq_nonneg a) (by simp [u]; positivity) hq0.le
      simpa using this
    have h2 : ((a ^ 2) ^ q) ^ q⁻¹ ≤ I ^ q⁻¹ :=
      Real.rpow_le_rpow (Real.rpow_nonneg (sq_nonneg a) _) h1 (by positivity)
    rwa [← Real.rpow_mul (sq_nonneg a), mul_inv_cancel₀ hq0.ne', Real.rpow_one] at h2
  rcases eq_or_lt_of_le hN0 with hN00 | hNpos
  · have hI00 : I = 0 := by rw [← hNq, ← hN00, Real.zero_rpow hq0.ne']
    rw [← hN00]
    have : 0 ≤ (∫ ω, v ω ^ q ∂μ) ^ q⁻¹ :=
      Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (hvpos ω) _) _
    positivity
  -- Hölder
  set q' : ℝ := q / s with hq'
  have hconj : q.HolderConjugate q' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq1, ?_⟩
    rw [hq', inv_div]
    field_simp
    ring
  set w : Ω → ℝ := fun ω => u ω ^ s with hw_def
  have hwpos : ∀ ω, 0 ≤ w ω := fun ω => Real.rpow_nonneg (hupos ω) _
  have hw : MemLp w (ENNReal.ofReal q') μ := by
    have := hu.norm_rpow_div (ENNReal.ofReal s)
    rw [← ENNReal.ofReal_div_of_pos hs0, ENNReal.toReal_ofReal hs0.le] at this
    convert this using 1
    funext ω
    simp only [hw_def, Real.norm_of_nonneg (hupos ω)]
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Filter.Eventually.of_forall hvpos) (Filter.Eventually.of_forall hwpos) hv hw
  have hwq : ∀ ω, w ω ^ q' = u ω ^ q := fun ω => by
    simp only [hw_def]
    rw [← Real.rpow_mul (hupos ω), hq']
    congr 1
    field_simp
  simp only [hwq] at hhold
  have hIs : I ^ (1 / q') = N ^ s := by
    rw [hN, ← Real.rpow_mul hI0, hq']
    congr 1
    field_simp
  rw [hIs, one_div] at hhold
  -- integrability of v * w
  have := hconj.ennrealOfReal
  have hvw : Integrable (v * w) μ := hv.integrable_mul hw
  -- pointwise
  have hpt : ∀ ω, u ω ^ q ≤ v ω * w ω + 2 * a * N ^ s * (a - g ω) +
      4 * s ^ 2 * u ω ^ q + 16 * s ^ 2 * (N * N ^ s) := by
    intro ω
    have hsplit : u ω ^ q = u ω * w ω := by
      simp only [hw_def]
      rw [hq, Real.rpow_add' (hupos ω) (by linarith), Real.rpow_one]
    have := X289A.pointwise a (g ω) (f ω) N s hNpos haN hs0 (by linarith)
    rw [hsplit]
    exact this
  have hc1 : Integrable (fun ω => 2 * a * N ^ s * (a - g ω)) μ :=
    ((integrable_const a).sub hg1).const_mul (2 * a * N ^ s)
  have hc2 : Integrable (fun ω => 4 * s ^ 2 * u ω ^ q) μ := hIint.const_mul _
  have hvw' : Integrable (fun ω => v ω * w ω) μ := hvw
  have hA1 : Integrable (fun ω => v ω * w ω + 2 * a * N ^ s * (a - g ω)) μ := hvw'.add hc1
  have hA2 : Integrable (fun ω => v ω * w ω + 2 * a * N ^ s * (a - g ω) +
      4 * s ^ 2 * u ω ^ q) μ := hA1.add hc2
  have hRint : Integrable (fun ω => v ω * w ω + 2 * a * N ^ s * (a - g ω) +
      4 * s ^ 2 * u ω ^ q + 16 * s ^ 2 * (N * N ^ s)) μ := hA2.add (integrable_const _)
  have hmono := integral_mono hIint hRint hpt
  rw [integral_add hA2 (integrable_const _), integral_add hA1 hc2, integral_add hvw' hc1,
    integral_const_mul, integral_const_mul, integral_sub (integrable_const _) hg1] at hmono
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, ← ha, sub_self, mul_zero,
    add_zero] at hmono
  have hNNs : N * N ^ s = I := by
    rw [← hNq, hq, Real.rpow_add' hN0 (by linarith), Real.rpow_one]
  rw [hNNs] at hmono
  have hvw_eq : ∫ ω, (v * w) ω ∂μ = ∫ ω, v ω * w ω ∂μ := rfl
  have hfin : I * (1 - 20 * s ^ 2) ≤ (∫ ω, v ω ^ q ∂μ) ^ q⁻¹ * N ^ s := by
    have : ∫ ω, v ω * w ω ∂μ ≤ (∫ ω, v ω ^ q ∂μ) ^ q⁻¹ * N ^ s := hhold
    nlinarith
  have hNs : 0 < N ^ s := Real.rpow_pos_of_pos hNpos s
  rw [← hNNs] at hfin
  have : N * (1 - 20 * s ^ 2) ≤ (∫ ω, v ω ^ q ∂μ) ^ q⁻¹ := by
    have h' : (N * (1 - 20 * s ^ 2)) * N ^ s ≤ (∫ ω, v ω ^ q ∂μ) ^ q⁻¹ * N ^ s := by
      nlinarith
    exact le_of_mul_le_mul_right h' hNs
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hden]
  exact this

end X289A

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106255.main) := by
  rintro ⟨_, M, hM, δ, hδ, h⟩
  set s : ℝ := min (min (δ / 2) (1 / 10)) (M / 80) with hs_def
  have hs0 : 0 < s := by
    simp only [hs_def, lt_min_iff]; refine ⟨⟨by linarith, by norm_num⟩, by linarith⟩
  have hs1 : s ≤ 1 / 10 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hs2 : s ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hs3 : s ≤ M / 80 := min_le_right _ _
  have key := h (1 + s) (by linarith) (by linarith) _ (X289A.two_bound s hs0 hs1)
  have hden : 0 < 1 - 20 * s ^ 2 := by nlinarith
  rw [le_div_iff₀ hden] at key
  have e1 : s * (M - 20 * s - 20 * M * s ^ 2) ≤ 0 := by nlinarith
  have e2 : 0 < M - 20 * s - 20 * M * s ^ 2 := by
    have : M * s ^ 2 ≤ M * (1 / 100) := by
      apply mul_le_mul_of_nonneg_left _ hM.le; nlinarith
    nlinarith
  have := mul_pos hs0 e2
  linarith
