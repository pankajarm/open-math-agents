import OMAStatements.S_arxiv_2509_03065_c2
import Mathlib

namespace GaussU

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2509_03065_c2

lemma ipow (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (n : NNReal))
  have h2 := h.integrable_norm_pow'
  refine h2.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  simp

lemma ipow_leb (n : ℕ) : Integrable (fun x : ℝ => x ^ n * gaussianPDFReal 0 1 x) := by
  have h := ipow n
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [toReal_gaussianPDF, mul_comm]

lemma pdf_deriv (x : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  rw [gaussianPDFReal_def]
  have h1 : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-x) x := by
    have := ((((hasDerivAt_id x).sub_const 0).pow 2).neg).div_const (2 * ((1 : NNReal) : ℝ))
    refine this.congr_deriv ?_
    simp
    ring
  refine ((h1.exp).const_mul _).congr_deriv ?_
  ring

/-- The moments. -/
noncomputable def m (n : ℕ) : ℝ := ∫ x : ℝ, x ^ n ∂(gaussianReal 0 1)

lemma m_rec (n : ℕ) : m (n + 2) = (n + 1) * m n := by
  have h0 : ∫ x : ℝ, ((n + 1) * (x ^ n * gaussianPDFReal 0 1 x) -
      x ^ (n + 2) * gaussianPDFReal 0 1 x) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable
      (f := fun x => x ^ (n + 1) * gaussianPDFReal 0 1 x) (fun x => ?_) ?_ (ipow_leb (n + 1))
    · refine ((hasDerivAt_pow (n + 1) x).mul (pdf_deriv x)).congr_deriv ?_
      rw [Nat.add_sub_cancel]
      push_cast
      ring
    · exact ((ipow_leb n).const_mul _).sub (ipow_leb (n + 2))
  rw [integral_sub ((ipow_leb n).const_mul _) (ipow_leb (n + 2)), integral_const_mul] at h0
  have e : ∀ k, m k = ∫ x : ℝ, x ^ k * gaussianPDFReal 0 1 x := by
    intro k
    rw [m, integral_gaussianReal_eq_integral_smul one_ne_zero]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [mul_comm]
  rw [e, e]; linarith

lemma m0 : m 0 = 1 := by simp [m]
lemma m1 : m 1 = 0 := by simp [m]
lemma m2 : m 2 = 1 := by have := m_rec 0; norm_num [m0] at this; exact this
lemma m3 : m 3 = 0 := by have := m_rec 1; norm_num [m1] at this; exact this
lemma m4 : m 4 = 3 := by have := m_rec 2; norm_num [m2] at this; exact this
lemma m5 : m 5 = 0 := by have := m_rec 3; norm_num [m3] at this; exact this
lemma m6 : m 6 = 15 := by have := m_rec 4; norm_num [m4] at this; exact this
lemma m7 : m 7 = 0 := by have := m_rec 5; norm_num [m5] at this; exact this
lemma m8 : m 8 = 105 := by have := m_rec 6; norm_num [m6] at this; exact this

lemma poly (c : ℕ → ℝ) : Integrable (fun x : ℝ => ∑ k ∈ Finset.range 9, c k * x ^ k) (gaussianReal 0 1) ∧
    ∫ x : ℝ, ∑ k ∈ Finset.range 9, c k * x ^ k ∂(gaussianReal 0 1) =
      c 0 + c 2 + 3 * c 4 + 15 * c 6 + 105 * c 8 := by
  have hi : ∀ k ∈ Finset.range 9, Integrable (fun x : ℝ => c k * x ^ k) (gaussianReal 0 1) :=
    fun k _ => (ipow k).const_mul _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  simp_rw [integral_const_mul]
  have : ∀ k, ∫ x : ℝ, x ^ k ∂(gaussianReal 0 1) = m k := fun k => rfl
  simp only [this, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6, m7, m8]
  ring

/-- Integrals of explicit polynomials of degree at most 8. -/
lemma poly9 {h : ℝ → ℝ} (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ)
    (e : ∀ x, h x = c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 + c5 * x ^ 5 + c6 * x ^ 6 +
      c7 * x ^ 7 + c8 * x ^ 8) :
    Integrable h (gaussianReal 0 1) ∧
      ∫ x, h x ∂(gaussianReal 0 1) = c0 + c2 + 3 * c4 + 15 * c6 + 105 * c8 := by
  have hp := poly (fun k => if k = 0 then c0 else if k = 1 then c1 else if k = 2 then c2 else
    if k = 3 then c3 else if k = 4 then c4 else if k = 5 then c5 else if k = 6 then c6 else
    if k = 7 then c7 else c8)
  have : h = fun x : ℝ => ∑ k ∈ Finset.range 9, (fun k => if k = 0 then c0 else if k = 1 then c1
    else if k = 2 then c2 else if k = 3 then c3 else if k = 4 then c4 else if k = 5 then c5 else
    if k = 6 then c6 else if k = 7 then c7 else c8) k * x ^ k := by
    funext x
    rw [e x]
    simp [Finset.sum_range_succ]
  rw [this]
  refine ⟨hp.1, hp.2.trans ?_⟩
  norm_num

lemma e1 (b l : ℝ) : Integrable (fun x => Z b l x) (gaussianReal 0 1) ∧ Ex (fun x => Z b l x) = 0 := by
  have h := poly9 (h := fun x => Z b l x) (-l) b l 0 0 0 0 0 0 (fun x => by simp only [Z]; ring)
  exact ⟨h.1, h.2.trans (by ring)⟩

lemma e2 (b l : ℝ) : Integrable (fun x => Z b l x ^ 2) (gaussianReal 0 1) ∧
    Ex (fun x => Z b l x ^ 2) = b ^ 2 + 2 * l ^ 2 := by
  have h := poly9 (h := fun x => Z b l x ^ 2) (l ^ 2) (-2 * b * l) (b ^ 2 - 2 * l ^ 2) (2 * b * l)
    (l ^ 2) 0 0 0 0 (fun x => by simp only [Z]; ring)
  exact ⟨h.1, h.2.trans (by ring)⟩

lemma e3 (b l : ℝ) : Ex (fun x => Z b l x ^ 3) = 6 * b ^ 2 * l + 8 * l ^ 3 := by
  have h := poly9 (h := fun x => Z b l x ^ 3) (-l ^ 3) (3 * b * l ^ 2) (-3 * b ^ 2 * l + 3 * l ^ 3)
    (b ^ 3 - 6 * b * l ^ 2) (3 * b ^ 2 * l - 3 * l ^ 3) (3 * b * l ^ 2) (l ^ 3) 0 0
    (fun x => by simp only [Z]; ring)
  exact h.2.trans (by ring)

lemma e4 (b l : ℝ) : Ex (fun x => Z b l x ^ 4) = 3 * b ^ 4 + 60 * b ^ 2 * l ^ 2 + 60 * l ^ 4 := by
  have h := poly9 (h := fun x => Z b l x ^ 4) (l ^ 4) (-4 * b * l ^ 3) (6 * b ^ 2 * l ^ 2 - 4 * l ^ 4)
    (-4 * b ^ 3 * l + 12 * b * l ^ 3) (b ^ 4 - 12 * b ^ 2 * l ^ 2 + 6 * l ^ 4)
    (4 * b ^ 3 * l - 12 * b * l ^ 3) (6 * b ^ 2 * l ^ 2 - 4 * l ^ 4) (4 * b * l ^ 3) (l ^ 4)
    (fun x => by simp only [Z]; ring)
  exact h.2.trans (by ring)

lemma flip {f : ℝ → ℝ} (hf : Continuous f) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Ex (fun x => f (s * x)) = Ex f := by
  rcases hs with rfl | rfl
  · simp
  · have h : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    have h2 : Ex f = ∫ x, f x ∂((gaussianReal 0 1).map (fun x => -x)) := by rw [h]; rfl
    rw [h2, integral_map (by fun_prop) hf.aestronglyMeasurable]
    simp [Ex]

lemma lip_int {K : NNReal} {f : ℝ → ℝ} (hf : LipschitzWith K f) {g : ℝ → ℝ} (hgc : Continuous g)
    (hg : Integrable g (gaussianReal 0 1)) : Integrable (fun x => f (g x)) (gaussianReal 0 1) := by
  have hi : Integrable (fun x => |f 0| + K * |g x|) (gaussianReal 0 1) :=
    (integrable_const _).add (hg.abs.const_mul _)
  refine hi.mono' (hf.continuous.comp hgc).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have h := hf.dist_le_mul (g x) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at h
  rw [Real.norm_eq_abs]
  have := abs_add_le (f (g x) - f 0) (f 0)
  rw [sub_add_cancel] at this
  linarith

lemma rate (b l : ℝ) (h : b ^ 2 + 2 * l ^ 2 = 1) (K : NNReal) (f : ℝ → ℝ) (hf : LipschitzWith K f) :
    |Ex (fun x => f (Z b l x)) - Ex f| ≤ K * Real.sqrt ((48 * l ^ 2 * (1 - l ^ 2)) / 6) := by
  obtain ⟨s, hs, hsb⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * b = |b| := by
    rcases le_total 0 b with hb | hb
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg hb]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos hb]; ring⟩
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hZc : Continuous (fun x => Z b l x) := by unfold Z; fun_prop
  have hx : Integrable (fun x : ℝ => s * x) (gaussianReal 0 1) := by
    simpa using (ipow 1).const_mul s
  have i1 := lip_int hf hZc (e1 b l).1
  have i2 := lip_int hf (by fun_prop : Continuous fun x : ℝ => s * x) hx
  have hW : ∀ x, Z b l x - s * x = Z (b - s) l x := fun x => by simp only [Z]; ring
  have iW := (e1 (b - s) l).1.abs
  set A := ∫ x, |Z (b - s) l x| ∂(gaussianReal 0 1) with hA
  have step1 : |Ex (fun x => f (Z b l x)) - Ex f| ≤ K * A := by
    rw [← flip hf.continuous hs, Ex, Ex, ← integral_sub i1 i2, hA, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono (i1.sub i2).abs (iW.const_mul _) fun x => ?_
    have := hf.dist_le_mul (Z b l x) (s * x)
    rw [Real.dist_eq, Real.dist_eq, hW] at this
    exact this
  have step2 : A ^ 2 ≤ (b - s) ^ 2 + 2 * l ^ 2 := by
    have h0 : 0 ≤ ∫ x, (|Z (b - s) l x| - A) ^ 2 ∂(gaussianReal 0 1) :=
      integral_nonneg fun x => sq_nonneg _
    have e : (fun x => (|Z (b - s) l x| - A) ^ 2) =
        fun x => Z (b - s) l x ^ 2 - 2 * A * |Z (b - s) l x| + A ^ 2 := by
      funext x; rw [sub_sq, sq_abs]; ring
    have h2 := (e2 (b - s) l)
    have h3 := h2.2
    rw [Ex] at h3
    have j1 : Integrable (fun x => 2 * A * |Z (b - s) l x|) (gaussianReal 0 1) := iW.const_mul _
    have j2 : Integrable (fun x => Z (b - s) l x ^ 2 - 2 * A * |Z (b - s) l x|) (gaussianReal 0 1) :=
      h2.1.sub j1
    rw [e, integral_add j2 (integrable_const _),
      integral_sub h2.1 j1, integral_const_mul, h3, ← hA] at h0
    simp at h0
    nlinarith
  have hA0 : 0 ≤ A := integral_nonneg fun x => abs_nonneg _
  refine step1.trans (mul_le_mul_of_nonneg_left ?_ K.2)
  refine Real.le_sqrt_of_sq_le (step2.trans ?_)
  have hb0 := abs_nonneg b
  have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
  have hb1 : |b| ≤ 1 := by nlinarith [sq_nonneg l]
  have l2 : l ^ 2 = (1 - |b| ^ 2) / 2 := by rw [hb2]; linarith
  have e : (b - s) ^ 2 = |b| ^ 2 - 2 * |b| + 1 := by rw [hb2, ← hsb]; linear_combination hs2
  rw [e, l2]
  have h5 : 0 ≤ (1 - |b|) * (|b| * (1 + |b| + |b| ^ 2)) :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith

end GaussU

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03065_c2.main := by
  intro b l h
  have hb : b ^ 2 = 1 - 2 * l ^ 2 := by linarith
  have hl : l ^ 2 ≤ 1 / 2 := by nlinarith [sq_nonneg b]
  have k4 : OMA.S_arxiv_2509_03065_c2.Ex (fun x => OMA.S_arxiv_2509_03065_c2.Z b l x ^ 4) - 3 =
      48 * l ^ 2 * (1 - l ^ 2) := by
    rw [GaussU.e4]
    have : b ^ 4 = (1 - 2 * l ^ 2) ^ 2 := by rw [← hb]; ring
    rw [this, hb]; ring
  refine ⟨⟨(GaussU.e1 b l).2, (GaussU.e2 b l).2.trans h, k4, ?_⟩, ?_, ?_, ?_⟩
  · rw [k4]; have := sq_nonneg l; exact mul_nonneg (by positivity) (by linarith)
  · intro K f hf
    rw [k4]; exact GaussU.rate b l h K f hf
  · exact GaussU.m3
  · rw [k4, GaussU.e3, hb]
    refine Real.sqrt_le_iff.2 ⟨abs_nonneg _, ?_⟩
    rw [sq_abs]
    have h0 := sq_nonneg l
    have e : (6 * (1 - 2 * l ^ 2) * l + 8 * l ^ 3) ^ 2 = 4 * l ^ 2 * (3 - 2 * l ^ 2) ^ 2 := by ring
    rw [e]
    have h1 : 4 ≤ (3 - 2 * l ^ 2) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * l ^ 2), mul_nonneg h0 h0]
