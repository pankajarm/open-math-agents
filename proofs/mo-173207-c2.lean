import OMAStatements.S_mo_173207_c2
import Mathlib

open OMA.S_mo_173207_c2 Filter Topology

namespace P173207

lemma nD (z : D) : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2

/-- radial retraction -/
noncomputable def r (z : ℂ) : ℂ := ((max 1 ‖z‖)⁻¹ : ℝ) • z

lemma mpos (z : ℂ) : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)

lemma r_norm (z : ℂ) : ‖r z‖ ≤ 1 := by
  rw [r, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (mpos z)), inv_mul_le_iff₀ (mpos z), mul_one]
  exact le_max_right _ _

lemma r_cont : Continuous r := by
  unfold r
  exact ((continuous_const.max continuous_norm).inv₀ (fun z => (mpos z).ne')).smul continuous_id

lemma r_in {z : ℂ} (h : ‖z‖ ≤ 1) : r z = z := by simp [r, max_eq_left h]

lemma r_out {z : ℂ} (h : 1 ≤ ‖z‖) : ‖r z‖ = 1 := by
  have : 0 < ‖z‖ := by linarith
  rw [r, max_eq_right h, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this.ne']

noncomputable def rD (z : ℂ) : D := ⟨r z, by simpa using r_norm z⟩

/-- extension by the identity -/
noncomputable def ext (h : D ≃ₜ D) (z : ℂ) : ℂ := (h (rD z) : ℂ) + (z - r z)

lemma ext_cont (h : D ≃ₜ D) : Continuous (ext h) := by
  unfold ext rD
  exact (continuous_subtype_val.comp (h.continuous.comp (r_cont.subtype_mk _))).add
    (continuous_id.sub r_cont)

lemma ext_in (h : D ≃ₜ D) {z : ℂ} (hz : ‖z‖ ≤ 1) : ext h z = h ⟨z, by simpa using hz⟩ := by
  have : rD z = ⟨z, by simpa using hz⟩ := Subtype.ext (r_in hz)
  simp [ext, this, r_in hz]

lemma ext_out {h : D ≃ₜ D} (hh : FixesBoundary h) {z : ℂ} (hz : 1 ≤ ‖z‖) : ext h z = z := by
  have := hh (rD z) (r_out hz)
  rw [ext, this]; simp [rD]

lemma ext_near (h : D ≃ₜ D) (z : ℂ) : ‖ext h z - z‖ ≤ 2 := by
  have e : ext h z - z = (h (rD z) : ℂ) - r z := by rw [ext]; ring
  rw [e]
  have := norm_sub_le (h (rD z) : ℂ) (r z)
  linarith [nD (h (rD z)), r_norm z]

lemma ext_inv {h k : D ≃ₜ D} (hh : FixesBoundary h) (hk : FixesBoundary k)
    (hkh : ∀ z, k (h z) = z) (z : ℂ) : ext k (ext h z) = z := by
  rcases le_total ‖z‖ 1 with hz | hz
  · rw [ext_in h hz, ext_in k (nD _)]
    simp [hkh]
  · rw [ext_out hh hz, ext_out hk hz]

noncomputable def K (h : D ≃ₜ D) (t : ℝ) (z : ℂ) : ℂ := if t = 0 then z else t • ext h (t⁻¹ • z)

lemma K_near (h : D ≃ₜ D) (t : ℝ) (z : ℂ) : ‖K h t z - z‖ ≤ 2 * |t| := by
  unfold K
  split_ifs with ht
  · simp [ht]
  · have : t • ext h (t⁻¹ • z) - z = t • (ext h (t⁻¹ • z) - t⁻¹ • z) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs]
    nlinarith [ext_near h (t⁻¹ • z), abs_nonneg t]

lemma K_cont (h : D ≃ₜ D) : Continuous (fun w : ℝ × ℂ => K h w.1 w.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, z⟩
  by_cases ht : t = 0
  · subst ht
    have h1 : Tendsto (fun w : ℝ × ℂ => K h w.1 w.2 - w.2) (𝓝 (0, z)) (𝓝 0) := by
      apply squeeze_zero_norm (a := fun w : ℝ × ℂ => 2 * |w.1|) (fun w => K_near h w.1 w.2)
      have : Continuous (fun w : ℝ × ℂ => 2 * |w.1|) := by fun_prop
      simpa using this.tendsto (0, z)
    have h2 := h1.add (continuous_snd.tendsto ((0 : ℝ), z))
    simpa [ContinuousAt, K] using h2
  · have e : (fun w : ℝ × ℂ => w.1 • ext h (w.1⁻¹ • w.2)) =ᶠ[𝓝 (t, z)] fun w => K h w.1 w.2 := by
      have : ∀ᶠ w : ℝ × ℂ in 𝓝 (t, z), w.1 ≠ 0 :=
        continuous_fst.continuousAt.eventually_ne ht
      filter_upwards [this] with w hw
      simp [K, hw]
    refine ContinuousAt.congr ?_ e
    have h1 : ContinuousAt (fun w : ℝ × ℂ => w.1) (t, z) := continuous_fst.continuousAt
    exact h1.smul ((ext_cont h).continuousAt.comp ((h1.inv₀ ht).smul continuous_snd.continuousAt))

lemma K_out {h : D ≃ₜ D} (hh : FixesBoundary h) {t : ℝ} (h0 : 0 ≤ t) {z : ℂ}
    (hz : t ≤ ‖z‖) : K h t z = z := by
  unfold K
  split_ifs with ht
  · rfl
  · have tp : 0 < t := lt_of_le_of_ne h0 (Ne.symm ht)
    rw [ext_out hh, smul_smul, mul_inv_cancel₀ ht, one_smul]
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos tp, le_inv_mul_iff₀ tp]
    linarith

lemma K_mem {h : D ≃ₜ D} (hh : FixesBoundary h) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : ‖K h t z‖ ≤ 1 := by
  rcases le_total t ‖z‖ with h2 | h2
  · rwa [K_out hh h0 h2]
  · unfold K
    split_ifs with ht
    · exact hz
    · have tp : 0 < t := lt_of_le_of_ne h0 (Ne.symm ht)
      have : ‖t⁻¹ • z‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos tp, inv_mul_le_iff₀ tp]; linarith
      rw [ext_in h this, norm_smul, Real.norm_eq_abs, abs_of_pos tp]
      nlinarith [nD (h ⟨t⁻¹ • z, by simpa using this⟩), norm_nonneg (h ⟨t⁻¹ • z, by simpa using this⟩ : ℂ)]

lemma K_inv {h k : D ≃ₜ D} (hh : FixesBoundary h) (hk : FixesBoundary k)
    (hkh : ∀ z, k (h z) = z) (t : ℝ) (z : ℂ) : K k t (K h t z) = z := by
  unfold K
  split_ifs with ht
  · rfl
  · rw [smul_smul, inv_mul_cancel₀ ht, one_smul, ext_inv hh hk hkh, smul_smul, mul_inv_cancel₀ ht, one_smul]

lemma fix_symm {h : D ≃ₜ D} (hh : FixesBoundary h) : FixesBoundary h.symm := by
  intro z hz
  rw [Homeomorph.symm_apply_eq]; exact (hh z hz).symm

noncomputable def KD {h : D ≃ₜ D} (hh : FixesBoundary h) (w : unitInterval × D) : D :=
  ⟨K h w.1 w.2, by simpa using K_mem hh w.1.2.1 w.1.2.2 (nD w.2)⟩

lemma KD_cont {h : D ≃ₜ D} (hh : FixesBoundary h) : Continuous (KD hh) := by
  unfold KD
  refine Continuous.subtype_mk ((K_cont h).comp (f := fun w : unitInterval × D => ((w.1 : ℝ), (w.2 : ℂ))) ?_) _
  fun_prop

noncomputable def KH {h : D ≃ₜ D} (hh : FixesBoundary h) (t : unitInterval) : D ≃ₜ D where
  toFun z := KD hh (t, z)
  invFun z := KD (fix_symm hh) (t, z)
  left_inv z := Subtype.ext (K_inv hh (fix_symm hh) (by simp) t z)
  right_inv z := Subtype.ext (K_inv (fix_symm hh) hh (by simp) t z)
  continuous_toFun := (KD_cont hh).comp (by fun_prop)
  continuous_invFun := (KD_cont (fix_symm hh)).comp (by fun_prop)

lemma alex (S T : Set D) (h : D ≃ₜ D) (hh : FixesBoundary h) (hS : h '' S = T) :
    AmbientIsotopic S T := by
  refine ⟨KH hh, KD_cont hh, fun z => Subtype.ext ?_, fun t z hz => Subtype.ext ?_, ?_⟩
  · show K h ((0 : unitInterval) : ℝ) z = z
    simp [K]
  · show K h t z = z
    exact K_out hh t.2.1 (by rw [hz]; exact t.2.2)
  · rw [← hS]
    refine Set.image_congr' fun z => Subtype.ext ?_
    show K h ((1 : unitInterval) : ℝ) z = h z
    simp [K, ext_in h (nD z)]

/-! graphs -/

noncomputable def V (p : ℝ → ℝ) (x y : ℝ) : ℝ := (1 - x ^ 2) * (y + p x) / ((1 - x ^ 2) + p x * y)

lemma den {s p y : ℝ} (hs : 0 < s) (hp : p ^ 2 < s) (hy : y ^ 2 ≤ s) : 0 < s + p * y := by
  have h1 : (p * y) ^ 2 < s ^ 2 := by nlinarith [sq_nonneg p, sq_nonneg y]
  have := abs_lt_of_sq_lt_sq h1 hs.le
  linarith [(abs_lt.1 this).1]

lemma dz (z : D) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
  have h := nD z
  have h2 := Complex.sq_norm (z : ℂ)
  rw [Complex.normSq_apply] at h2
  nlinarith [norm_nonneg (z : ℂ)]

lemma norm_le_iff (x y : ℝ) (h : x ^ 2 + y ^ 2 ≤ 1) : ‖(⟨x, y⟩ : ℂ)‖ ≤ 1 := by
  have h2 := Complex.sq_norm (⟨x, y⟩ : ℂ)
  rw [Complex.normSq_apply] at h2
  simp only at h2
  nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]

lemma adm {p : ℝ → ℝ} (hp : Admissible p) {x : ℝ} (hx : 0 < 1 - x ^ 2) : p x ^ 2 < 1 - x ^ 2 := by
  have := hp.2.2.2 x ⟨by nlinarith, by nlinarith⟩
  linarith

lemma V_sq {p : ℝ → ℝ} (hp : Admissible p) {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) :
    V p x y ^ 2 ≤ 1 - x ^ 2 := by
  have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith [sq_nonneg y]
  rcases h0.eq_or_lt with h0 | h0
  · simp [V, ← h0]
  · have a := adm hp h0
    have hy : y ^ 2 ≤ 1 - x ^ 2 := by linarith
    have d := den h0 a hy
    rw [V, div_pow, div_le_iff₀ (by positivity)]
    generalize 1 - x ^ 2 = s at *
    generalize p x = c at *
    have : 0 ≤ s * ((s - y ^ 2) * (s - c ^ 2)) :=
      mul_nonneg h0.le (mul_nonneg (by linarith) (by linarith))
    nlinarith

lemma V_inv {p q : ℝ → ℝ} (hp : Admissible p) (hq : ∀ x, q x = - p x) {x y : ℝ}
    (h : x ^ 2 + y ^ 2 ≤ 1) : V q x (V p x y) = y := by
  have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith [sq_nonneg y]
  rcases h0.eq_or_lt with h0 | h0
  · have : y = 0 := by nlinarith [sq_nonneg y]
    simp [V, ← h0, this]
  · have a := adm hp h0
    have hy : y ^ 2 ≤ 1 - x ^ 2 := by linarith
    have d := den h0 a hy
    unfold V
    rw [hq]
    generalize 1 - x ^ 2 = s at *
    generalize p x = c at *
    have d' := d.ne'
    have d2 : s + y * c ≠ 0 := by rwa [mul_comm y c]
    have e1 : s * (y + c) / (s + c * y) + -c = y * (s - c ^ 2) / (s + c * y) := by
      field_simp; ring
    have e2 : s + -c * (s * (y + c) / (s + c * y)) = s * (s - c ^ 2) / (s + c * y) := by
      field_simp; ring
    have : s - c ^ 2 ≠ 0 := by linarith
    rw [e1, e2]
    field_simp

lemma adm_neg {p : ℝ → ℝ} (hp : Admissible p) : Admissible (fun x => - p x) :=
  ⟨hp.1.neg, by simp [hp.2.1], by simp [hp.2.2.1], fun x hx => by simpa using hp.2.2.2 x hx⟩

lemma p_cont {p : ℝ → ℝ} (hp : Admissible p) : Continuous (fun z : D => p (z : ℂ).re) := by
  refine hp.1.comp_continuous (by fun_prop) fun z => ?_
  have := dz z
  constructor <;> nlinarith [sq_nonneg (z : ℂ).im]

lemma V_cont {p : ℝ → ℝ} (hp : Admissible p) :
    Continuous (fun z : D => V p (z : ℂ).re (z : ℂ).im) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hz := dz z
  have h0 : 0 ≤ 1 - (z : ℂ).re ^ 2 := by nlinarith [sq_nonneg (z : ℂ).im]
  have pc := p_cont hp
  rcases h0.eq_or_lt with h0 | h0
  · have v0 : V p (z : ℂ).re (z : ℂ).im = 0 := by simp [V, ← h0]
    rw [ContinuousAt, v0]
    apply squeeze_zero_norm (a := fun w : D => Real.sqrt (1 - (w : ℂ).re ^ 2))
    · intro w
      exact Real.abs_le_sqrt (V_sq hp (dz w))
    · have : Continuous (fun w : D => Real.sqrt (1 - (w : ℂ).re ^ 2)) := by fun_prop
      have t := this.tendsto z
      rwa [← h0, Real.sqrt_zero] at t
  · have d := den h0 (adm hp h0) (by linarith : (z : ℂ).im ^ 2 ≤ _)
    unfold V
    have cr : Continuous (fun w : D => (w : ℂ).re) := by fun_prop
    have ci : Continuous (fun w : D => (w : ℂ).im) := by fun_prop
    have cs := (continuous_const (y := (1 : ℝ))).sub (cr.pow 2)
    exact ContinuousAt.div (cs.mul (ci.add pc)).continuousAt (cs.add (pc.mul ci)).continuousAt d.ne'

noncomputable def FD {p : ℝ → ℝ} (hp : Admissible p) (z : D) : D :=
  ⟨⟨(z : ℂ).re, V p (z : ℂ).re (z : ℂ).im⟩, by
    simpa using norm_le_iff _ _ (by linarith [V_sq hp (dz z)])⟩

lemma FD_cont {p : ℝ → ℝ} (hp : Admissible p) : Continuous (FD hp) := by
  refine Continuous.subtype_mk ?_ _
  have h := V_cont hp
  have : Continuous (fun z : D => (((z : ℂ).re : ℝ) : ℂ) + ((V p (z : ℂ).re (z : ℂ).im : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  refine this.congr fun z => ?_
  apply Complex.ext <;> simp

noncomputable def FH {p : ℝ → ℝ} (hp : Admissible p) : D ≃ₜ D where
  toFun := FD hp
  invFun := FD (adm_neg hp)
  left_inv z := Subtype.ext (Complex.ext rfl (V_inv hp (fun _ => rfl) (dz z)))
  right_inv z := Subtype.ext (Complex.ext rfl (V_inv (adm_neg hp) (fun x => by simp) (dz z)))
  continuous_toFun := FD_cont hp
  continuous_invFun := FD_cont (adm_neg hp)

lemma FH_fix {p : ℝ → ℝ} (hp : Admissible p) : FixesBoundary (FH hp) := by
  intro z hz
  refine Subtype.ext (Complex.ext rfl ?_)
  show V p (z : ℂ).re (z : ℂ).im = (z : ℂ).im
  have h2 := Complex.sq_norm (z : ℂ)
  rw [Complex.normSq_apply, hz] at h2
  have e : 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 := by linarith
  by_cases h0 : (z : ℂ).im = 0
  · simp [V, e, h0]
  · have hpos : 0 < 1 - (z : ℂ).re ^ 2 := by rw [e]; positivity
    have d := den hpos (adm hp hpos) e.ge
    unfold V
    rw [div_eq_iff d.ne', e]
    ring

lemma FH_graph {p : ℝ → ℝ} (hp : Admissible p) : FH hp '' graph (fun _ => 0) = graph p := by
  have key : ∀ x : ℝ, 0 ≤ 1 - x ^ 2 → V p x 0 = p x := by
    intro x h0
    rcases h0.eq_or_lt with h0 | h0
    · have : x = 1 ∨ x = -1 := by
        have : (x - 1) * (x + 1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · left; linarith
        · right; linarith
      rcases this with rfl | rfl
      · simp [V, hp.2.2.1]
      · simp [V, hp.2.1]
    · simp only [V, zero_add, mul_zero, add_zero]
      field_simp
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : (w : ℂ).im = 0 := hw
    show V p (w : ℂ).re (w : ℂ).im = p (w : ℂ).re
    rw [hw', key]
    nlinarith [dz w, sq_nonneg (w : ℂ).im]
  · intro hz
    have hz' : (z : ℂ).im = p (z : ℂ).re := hz
    have hx : 0 ≤ 1 - (z : ℂ).re ^ 2 := by nlinarith [dz z, sq_nonneg (z : ℂ).im]
    refine ⟨⟨⟨(z : ℂ).re, 0⟩, by simpa using norm_le_iff _ _ (by simpa using hx)⟩, rfl, ?_⟩
    refine Subtype.ext (Complex.ext rfl ?_)
    show V p (z : ℂ).re 0 = (z : ℂ).im
    rw [hz', key _ hx]

lemma p_le {p : ℝ → ℝ} (hp : Admissible p) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    x ^ 2 + p x ^ 2 ≤ 1 := by
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, hp.2.1]; norm_num
  rcases hx.2.eq_or_lt with h' | h'
  · rw [h', hp.2.2.1]; norm_num
  exact (hp.2.2.2 x ⟨h, h'⟩).le

lemma arc {p : ℝ → ℝ} (hp : Admissible p) : IsArc (-1) 1 (graph p) := by
  have hI : ∀ t : unitInterval, (2 * (t : ℝ) - 1) ∈ Set.Icc (-1 : ℝ) 1 := fun t =>
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have c1 : Continuous (fun t : unitInterval => p (2 * (t : ℝ) - 1)) :=
    hp.1.comp_continuous (by fun_prop) hI
  have c2 : Continuous (fun t : unitInterval => (⟨2 * (t : ℝ) - 1, p (2 * (t : ℝ) - 1)⟩ : ℂ)) := by
    have : Continuous (fun t : unitInterval => ((2 * (t : ℝ) - 1 : ℝ) : ℂ) +
      ((p (2 * (t : ℝ) - 1) : ℝ) : ℂ) * Complex.I) :=
      (by fun_prop : Continuous (fun t : unitInterval => ((2 * (t : ℝ) - 1 : ℝ) : ℂ))).add
        ((Complex.continuous_ofReal.comp c1).mul continuous_const)
    refine this.congr fun z => ?_
    apply Complex.ext <;> simp
  have hm : ∀ t : unitInterval, (⟨2 * (t : ℝ) - 1, p (2 * (t : ℝ) - 1)⟩ : ℂ) ∈
      Metric.closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_le_iff _ _ (p_le hp (hI t)))
  refine ⟨⟨fun t => ⟨⟨2 * (t : ℝ) - 1, p (2 * (t : ℝ) - 1)⟩, hm t⟩, c2.subtype_mk hm⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t hst
    have h := congrArg (fun z : D => (z : ℂ).re) hst
    simp only [ContinuousMap.coe_mk] at h
    exact Subtype.ext (by linarith)
  · apply Complex.ext <;> simp [hp.2.1]
  · have : (2 : ℝ) - 1 = 1 := by norm_num
    apply Complex.ext <;> simp [this, hp.2.2.1]
  · intro t h0 h1
    have t0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
    have t1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
    have h := hp.2.2.2 (2 * (t : ℝ) - 1) ⟨by linarith, by linarith⟩
    show ‖(⟨2 * (t : ℝ) - 1, p (2 * (t : ℝ) - 1)⟩ : ℂ)‖ < 1
    have h2 := Complex.sq_norm (⟨2 * (t : ℝ) - 1, p (2 * (t : ℝ) - 1)⟩ : ℂ)
    rw [Complex.normSq_apply] at h2
    simp only at h2
    nlinarith [norm_nonneg (⟨2 * (t : ℝ) - 1, p (2 * (t : ℝ) - 1)⟩ : ℂ)]
  · ext z
    constructor
    · rintro ⟨t, rfl⟩
      rfl
    · intro hz
      have hz' : (z : ℂ).im = p (z : ℂ).re := hz
      have := dz z
      have b1 : -1 ≤ (z : ℂ).re := by nlinarith [sq_nonneg (z : ℂ).im]
      have b2 : (z : ℂ).re ≤ 1 := by nlinarith [sq_nonneg (z : ℂ).im]
      have e : 2 * (((z : ℂ).re + 1) / 2) - 1 = (z : ℂ).re := by ring
      refine ⟨⟨((z : ℂ).re + 1) / 2, by linarith, by linarith⟩, Subtype.ext (Complex.ext ?_ ?_)⟩
      · exact e
      · show p (2 * (((z : ℂ).re + 1) / 2) - 1) = _
        rw [e, hz']

end P173207

open P173207 in
theorem OMA.solution : type_of% @OMA.S_mo_173207_c2.main := by
  refine ⟨fun S T => ⟨?_, ?_⟩, fun p q hp hq => ⟨arc hp, arc hq, ?_⟩, ?_⟩
  · rintro ⟨H, -, -, hb, h1⟩
    exact ⟨H 1, hb 1, h1⟩
  · rintro ⟨h, hh, hS⟩
    exact alex S T h hh hS
  · refine alex _ _ ((FH hp).symm.trans (FH hq)) ?_ ?_
    · intro z hz
      rw [Homeomorph.trans_apply, fix_symm (FH_fix hp) z hz, FH_fix hq z hz]
    · rw [← FH_graph hp, ← FH_graph hq, Set.image_image]
      simp
  · rintro S T ⟨H, -, -, hb, rfl⟩ z hz
    constructor
    · intro h
      exact ⟨z, h, hb 1 z hz⟩
    · rintro ⟨w, hw, hwz⟩
      have : w = z := (H 1).injective (hwz.trans (hb 1 z hz).symm)
      exact this ▸ hw
