import OMAStatements.S_arxiv_2103_05400_c2
import Mathlib

namespace GMUnique

open Set MeasureTheory OMA.S_arxiv_2103_05400_c2

abbrev I : Set ℝ := Icc (0 : ℝ) 1

/-- one-dimensional weighted integration by parts with Neumann ends -/
lemma one_dim (ρ ρ' g g' g'' : ℝ → ℝ) (M : ℝ)
    (hρ : ContinuousOn ρ I) (hρ' : ContinuousOn ρ' I) (hg : ContinuousOn g I)
    (hg' : ContinuousOn g' I) (hg'' : ContinuousOn g'' I)
    (dρ : ∀ x ∈ I, HasDerivWithinAt ρ (ρ' x) I x) (dg : ∀ x ∈ I, HasDerivWithinAt g (g' x) I x)
    (dg' : ∀ x ∈ I, HasDerivWithinAt g' (g'' x) I x)
    (h0 : g' 0 = 0) (h1 : g' 1 = 0) (pos : ∀ x ∈ I, 0 ≤ ρ x) (hM : ∀ x ∈ I, |ρ' x| ≤ 2 * M * ρ x) :
    ∫ x in I, (ρ x * g x * g'' x - M ^ 2 * (ρ x * g x ^ 2)) ≤ 0 := by
  have hc : ContinuousOn (fun x => (ρ' x * g x + ρ x * g' x) * g' x + ρ x * g x * g'' x) I := by
    fun_prop
  have hF : ∫ x in (0 : ℝ)..1, ((ρ' x * g x + ρ x * g' x) * g' x + ρ x * g x * g'' x) = 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := 1)
      (f := fun x => ρ x * g x * g' x) zero_le_one (by fun_prop)
      (fun x hx => by
        have hx' : x ∈ I := Ioo_subset_Icc_self hx
        have hn : I ∈ nhds x := Icc_mem_nhds hx.1 hx.2
        exact (((dρ x hx').hasDerivAt hn).mul ((dg x hx').hasDerivAt hn)).mul
          ((dg' x hx').hasDerivAt hn))
      (hc.intervalIntegrable_of_Icc zero_le_one)
    rw [this]; simp [h0, h1]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hF
  rw [← hF]
  refine setIntegral_mono_on ?_ (hc.integrableOn_Icc) measurableSet_Icc fun x hx => ?_
  · refine ContinuousOn.integrableOn_Icc ?_
    fun_prop
  · have h2 := hM x hx
    have h3 := pos x hx
    have h4 : -(ρ' x * (g x * g' x)) ≤ 2 * M * ρ x * |g x * g' x| := by
      calc _ ≤ |ρ' x * (g x * g' x)| := neg_le_abs _
        _ = |ρ' x| * |g x * g' x| := abs_mul _ _
        _ ≤ _ := by gcongr
    have h5 : 2 * M * |g x * g' x| ≤ M ^ 2 * g x ^ 2 + g' x ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (M * |g x| - |g' x|), sq_abs (g x), sq_abs (g' x)]
    nlinarith [mul_le_mul_of_nonneg_left h5 h3]

abbrev Q : Set (ℝ × ℝ) := I ×ˢ I

lemma two_dim_x (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f Q)
    (h : ∀ y ∈ I, ∫ x in I, f (x, y) ≤ 0) : ∫ p in Q, f p ≤ 0 := by
  have hi : IntegrableOn f Q := hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
  exact setIntegral_nonpos measurableSet_Icc fun y hy => h y hy

lemma two_dim_y (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f Q)
    (h : ∀ x ∈ I, ∫ y in I, f (x, y) ≤ 0) : ∫ p in Q, f p ≤ 0 := by
  have hi : IntegrableOn f Q := hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi]
  exact setIntegral_nonpos measurableSet_Icc fun x hx => h x hx

/-- Gronwall for an integral depending on a parameter -/
lemma gronwall (T C : ℝ) (e e' : ℝ → ℝ × ℝ → ℝ)
    (he : ContinuousOn (fun p : ℝ × ℝ × ℝ => e p.1 p.2) (Icc 0 T ×ˢ Q))
    (he' : ContinuousOn (fun p : ℝ × ℝ × ℝ => e' p.1 p.2) (Icc 0 T ×ˢ Q))
    (hd : ∀ t ∈ Icc 0 T, ∀ p ∈ Q, HasDerivWithinAt (fun s => e s p) (e' t p) (Icc 0 T) t)
    (h0 : ∀ p ∈ Q, e 0 p = 0) (hpos : ∀ t ∈ Icc 0 T, ∀ p ∈ Q, 0 ≤ e t p)
    (hle : ∀ t ∈ Icc 0 T, ∫ p in Q, e' t p ≤ C * ∫ p in Q, e t p) :
    ∀ t ∈ Icc 0 T, ∀ p ∈ Q, e t p = 0 := by
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQm : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hK : IsCompact (Icc 0 T ×ˢ Q) := isCompact_Icc.prod hQ
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn he
  obtain ⟨B', hB'⟩ := hK.exists_bound_of_continuousOn he'
  have hst : ∀ t ∈ Icc 0 T, ContinuousOn (e t) Q := fun t ht =>
    he.comp (f := fun p => (t, p)) (by fun_prop) fun p hp => ⟨ht, hp⟩
  have hst' : ∀ t ∈ Icc 0 T, ContinuousOn (e' t) Q := fun t ht =>
    he'.comp (f := fun p => (t, p)) (by fun_prop) fun p hp => ⟨ht, hp⟩
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hQ.measure_lt_top⟩
  set E : ℝ → ℝ := fun t => ∫ p in Q, e t p with hE
  have hEc : ContinuousOn E (Icc 0 T) := by
    refine continuousOn_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const _) ?_
    · exact fun t ht => (hst t ht).aestronglyMeasurable hQm
    · exact fun t ht => (ae_restrict_iff' hQm).mpr (Filter.Eventually.of_forall fun p hp =>
        hB (t, p) ⟨ht, hp⟩)
    · exact (ae_restrict_iff' hQm).mpr (Filter.Eventually.of_forall fun p hp =>
        fun t ht => (hd t ht p hp).continuousWithinAt)
  have hEd : ∀ t ∈ Ioo 0 T, HasDerivAt E (∫ p in Q, e' t p) t := by
    intro t ht
    have hn : Ioo 0 T ∈ nhds t := Ioo_mem_nhds ht.1 ht.2
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => B') hn
      (Filter.eventually_of_mem hn fun s hs =>
        (hst s (Ioo_subset_Icc_self hs)).aestronglyMeasurable hQm)
      ((hst t (Ioo_subset_Icc_self ht)).integrableOn_compact hQ)
      ((hst' t (Ioo_subset_Icc_self ht)).aestronglyMeasurable hQm) ?_ (integrable_const _) ?_).2
    · exact (ae_restrict_iff' hQm).mpr (Filter.Eventually.of_forall fun p hp s hs =>
        hB' (s, p) ⟨Ioo_subset_Icc_self hs, hp⟩)
    · exact (ae_restrict_iff' hQm).mpr (Filter.Eventually.of_forall fun p hp s hs =>
        (hd s (Ioo_subset_Icc_self hs) p hp).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  have hE0 : E 0 = 0 := by
    simp only [hE]; rw [setIntegral_congr_fun hQm (fun p hp => h0 p hp)]; simp
  have hEpos : ∀ t ∈ Icc 0 T, 0 ≤ E t := fun t ht => setIntegral_nonneg hQm (hpos t ht)
  have hanti : AntitoneOn (fun t => Real.exp (-C * t) * E t) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t => Real.exp (-C * t) * (-C * 1) * E t + Real.exp (-C * t) * ∫ p in Q, e' t p)
      (by fun_prop) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact ((((hasDerivAt_id t).const_mul (-C)).exp).mul (hEd t ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have := hle t (Ioo_subset_Icc_self ht)
      have h3 := Real.exp_pos (-C * t)
      have : Real.exp (-C * t) * (∫ p in Q, e' t p) ≤ Real.exp (-C * t) * (C * E t) := by gcongr
      nlinarith
  intro t ht p hp
  have hT : (0 : ℝ) ∈ Icc 0 T := ⟨le_refl _, ht.1.trans ht.2⟩
  have h1 := hanti hT ht ht.1
  simp only [hE0, mul_zero] at h1
  have h2 : E t = 0 := le_antisymm (by
    have := Real.exp_pos (-C * t)
    by_contra h; push Not at h
    have := mul_pos this h; linarith) (hEpos t ht)
  -- a continuous nonnegative function with zero integral vanishes
  have h3 := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' hQm).mpr (Filter.Eventually.of_forall (hpos t ht)))
    ((hst t ht).integrableOn_compact hQ)).mp h2
  refine Measure.eqOn_of_ae_eq h3 (hst t ht) continuousOn_const ?_ hp
  rw [interior_prod_eq, closure_prod_eq, interior_Icc, closure_Ioo (by norm_num)]

/-- bounded continuous functions on the box -/
lemma bdd {T : ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hf : ContBox T f) :
    ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ I, ∀ y ∈ I, |f t x y| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn hf
  exact ⟨max B 0, le_max_right _ _, fun t ht x hx y hy =>
    (hB (t, x, y) ⟨ht, hx, hy⟩).trans (le_max_left _ _)⟩

lemma slice {T : ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hf : ContBox T f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun p : ℝ × ℝ => f t p.1 p.2) Q :=
  ContinuousOn.comp (f := fun p : ℝ × ℝ => (t, p.1, p.2)) hf (by fun_prop)
    fun p hp => ⟨ht, hp.1, hp.2⟩

lemma slicex {T : ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hf : ContBox T f) {t : ℝ} (ht : t ∈ Icc 0 T)
    {y : ℝ} (hy : y ∈ I) : ContinuousOn (fun x => f t x y) I :=
  ContinuousOn.comp (f := fun x : ℝ => (t, x, y)) hf (by fun_prop) fun x hx => ⟨ht, hx, hy⟩

lemma slicey {T : ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hf : ContBox T f) {t : ℝ} (ht : t ∈ Icc 0 T)
    {x : ℝ} (hx : x ∈ I) : ContinuousOn (fun y => f t x y) I :=
  ContinuousOn.comp (f := fun y : ℝ => (t, x, y)) hf (by fun_prop) fun y hy => ⟨ht, hx, hy⟩

/-- the weight e^(-2σW) -/
noncomputable def wt (σ : ℝ) (W : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ := Real.exp (-2 * σ * W t x y)

lemma wt_cont {T σ : ℝ} {W : ℝ → ℝ → ℝ → ℝ} (hW : ContBox T W) : ContBox T (wt σ W) := by
  unfold ContBox wt at *; fun_prop

lemma neumann_sub {T : ℝ} {u₁ u₂ L₁ L₂ : ℝ → ℝ → ℝ → ℝ} (h₁ : IsNeumannWithLaplacian T u₁ L₁)
    (h₂ : IsNeumannWithLaplacian T u₂ L₂) : IsNeumannWithLaplacian T
      (fun t x y => u₁ t x y - u₂ t x y) (fun t x y => L₁ t x y - L₂ t x y) := by
  obtain ⟨c₁, a₁, b₁, d₁, e₁, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h₁
  obtain ⟨c₂, a₂, b₂, d₂, e₂, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := h₂
  refine ⟨c₁.sub c₂, fun t x y => a₁ t x y - a₂ t x y, fun t x y => b₁ t x y - b₂ t x y,
    fun t x y => d₁ t x y - d₂ t x y, fun t x y => e₁ t x y - e₂ t x y,
    a1.sub b1, a2.sub b2, a3.sub b3, a4.sub b4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t ht x hx y hy => (a5 t ht x hx y hy).sub (b5 t ht x hx y hy)
  · exact fun t ht x hx y hy => (a6 t ht x hx y hy).sub (b6 t ht x hx y hy)
  · exact fun t ht x hx y hy => (a7 t ht x hx y hy).sub (b7 t ht x hx y hy)
  · exact fun t ht x hx y hy => (a8 t ht x hx y hy).sub (b8 t ht x hx y hy)
  · intro t ht y hy; simp [a9 t ht y hy, b9 t ht y hy]
  · intro t ht y hy; simp [a10 t ht y hy, b10 t ht y hy]
  · intro t x y; simp only [a11, b11]; ring

lemma lap_cont {T : ℝ} {u L : ℝ → ℝ → ℝ → ℝ} (h : IsNeumannWithLaplacian T u L) : ContBox T L := by
  obtain ⟨_, _, b, _, e, _, a2, _, a4, _, _, _, _, _, _, a11⟩ := h
  unfold ContBox; simp_rw [a11]; exact a2.add a4

/-- weighted energy inequality for the Neumann Laplacian -/
lemma energy {T σ : ℝ} {W w L : ℝ → ℝ → ℝ → ℝ} (hW : IsNoisePath T W)
    (hw : IsNeumannWithLaplacian T w L) : ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc 0 T,
      ∫ p in Q, (wt σ W t p.1 p.2 * w t p.1 p.2 * L t p.1 p.2
        - M * (wt σ W t p.1 p.2 * w t p.1 p.2 ^ 2)) ≤ 0 := by
  obtain ⟨cW, Wx, Wy, cWx, cWy, dWx, dWy⟩ := hW
  obtain ⟨cw, wx, wxx, wy, wyy, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hw
  obtain ⟨Bx, hBx0, hBx⟩ := bdd cWx
  obtain ⟨By, hBy0, hBy⟩ := bdd cWy
  have cρ : ContBox T (wt σ W) := wt_cont cW
  have cρx : ContBox T (fun t x y => wt σ W t x y * (-2 * σ * Wx t x y)) := by
    unfold ContBox at *; fun_prop
  have cρy : ContBox T (fun t x y => wt σ W t x y * (-2 * σ * Wy t x y)) := by
    unfold ContBox at *; fun_prop
  have hab : ∀ a b : ℝ, |b| ≤ a → ∀ r : ℝ, 0 ≤ r → |r * (-2 * σ * b)| ≤ 2 * (|σ| * a) * r := by
    intro a b h r hr
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr]
    have := mul_le_mul_of_nonneg_left h (abs_nonneg σ)
    norm_num
    nlinarith
  refine ⟨(|σ| * Bx) ^ 2 + (|σ| * By) ^ 2, by positivity, fun t ht => ?_⟩
  have s0 := slice cρ ht
  have s1 := slice cw ht
  have s2 := slice a2 ht
  have s3 := slice a4 ht
  have c1 : ContinuousOn (fun p : ℝ × ℝ => wt σ W t p.1 p.2 * w t p.1 p.2 * wxx t p.1 p.2
      - (|σ| * Bx) ^ 2 * (wt σ W t p.1 p.2 * w t p.1 p.2 ^ 2)) Q := by fun_prop
  have c2 : ContinuousOn (fun p : ℝ × ℝ => wt σ W t p.1 p.2 * w t p.1 p.2 * wyy t p.1 p.2
      - (|σ| * By) ^ 2 * (wt σ W t p.1 p.2 * w t p.1 p.2 ^ 2)) Q := by fun_prop
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have h1 := two_dim_x _ c1 fun y hy =>
    one_dim (fun x => wt σ W t x y) _ (fun x => w t x y) (fun x => wx t x y) (fun x => wxx t x y)
      (|σ| * Bx) (slicex cρ ht hy) (slicex cρx ht hy) (slicex cw ht hy) (slicex a1 ht hy)
      (slicex a2 ht hy) (fun x hx => ((dWx t ht x hx y hy).const_mul (-2 * σ)).exp)
      (fun x hx => a5 t ht x hx y hy) (fun x hx => a6 t ht x hx y hy) (a9 t ht y hy).1
      (a9 t ht y hy).2 (fun x _ => (Real.exp_pos _).le)
      (fun x hx => hab _ _ (hBx t ht x hx y hy) _ (Real.exp_pos _).le)
  have h2 := two_dim_y _ c2 fun x hx =>
    one_dim (fun y => wt σ W t x y) _ (fun y => w t x y) (fun y => wy t x y) (fun y => wyy t x y)
      (|σ| * By) (slicey cρ ht hx) (slicey cρy ht hx) (slicey cw ht hx) (slicey a3 ht hx)
      (slicey a4 ht hx) (fun y hy => ((dWy t ht x hx y hy).const_mul (-2 * σ)).exp)
      (fun y hy => a7 t ht x hx y hy) (fun y hy => a8 t ht x hx y hy) (a10 t ht x hx).1
      (a10 t ht x hx).2 (fun y _ => (Real.exp_pos _).le)
      (fun y hy => hab _ _ (hBy t ht x hx y hy) _ (Real.exp_pos _).le)
  have h3 := integral_add (c1.integrableOn_compact (μ := volume) hQ)
    (c2.integrableOn_compact (μ := volume) hQ)
  refine le_trans (le_of_eq ?_) (add_nonpos h1 h2)
  rw [← h3]
  congr 1; ext p; rw [a11]; ring

/-- weighted square of the difference: time derivative -/
lemma dsq {T σ : ℝ} {W u₁ u₂ F₁ F₂ : ℝ → ℝ → ℝ → ℝ} (h₁ : SolvesAlong T σ W u₁ F₁)
    (h₂ : SolvesAlong T σ W u₂ F₂) {t x y : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ I) (hy : y ∈ I) :
    HasDerivWithinAt (fun s => wt σ W s x y * (u₁ s x y - u₂ s x y) ^ 2)
      (2 * (wt σ W t x y * (u₁ t x y - u₂ t x y) * (F₁ t x y - F₂ t x y))) (Icc 0 T) t := by
  have h := ((h₁ t ht x hx y hy).sub (h₂ t ht x hx y hy)).pow 2
  have e : ∀ s, wt σ W s x y = Real.exp (-σ * W s x y) * Real.exp (-σ * W s x y) := by
    intro s; rw [wt, ← Real.exp_add]; congr 1; ring
  refine (h.congr_deriv ?_).congr (fun s _ => ?_) ?_
  · simp only [e, Pi.sub_apply]; push_cast; ring
  · simp only [e, Pi.sub_apply, Pi.pow_apply]; ring
  · simp only [e, Pi.sub_apply, Pi.pow_apply]; ring

lemma ratio {T σ₁ σ₂ : ℝ} {W₁ W₂ : ℝ → ℝ → ℝ → ℝ} (h₁ : ContBox T W₁) (h₂ : ContBox T W₂) :
    ∃ R, 0 ≤ R ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ I, ∀ y ∈ I, wt σ₁ W₁ t x y ≤ R * wt σ₂ W₂ t x y := by
  have hc : ContBox T (fun t x y => Real.exp (-2 * σ₁ * W₁ t x y + 2 * σ₂ * W₂ t x y)) := by
    unfold ContBox at *; fun_prop
  obtain ⟨R, hR, h⟩ := bdd hc
  refine ⟨R, hR, fun t ht x hx y hy => ?_⟩
  have h1 := (le_abs_self _).trans (h t ht x hx y hy)
  have h2 : wt σ₁ W₁ t x y =
      Real.exp (-2 * σ₁ * W₁ t x y + 2 * σ₂ * W₂ t x y) * wt σ₂ W₂ t x y := by
    rw [wt, wt, ← Real.exp_add]; congr 1; ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

lemma react {u₁ u₂ v₁ v₂ B m : ℝ} (hm : 0 < m) (h1 : |u₁| ≤ B) (h2 : |u₂| ≤ B)
    (h3 : m ≤ v₁) (h4 : m ≤ v₂) :
    |u₁ ^ 2 / v₁ - u₂ ^ 2 / v₂| ≤ 2 * B / m * |u₁ - u₂| + B ^ 2 / m ^ 2 * |v₁ - v₂| := by
  have p1 : 0 < v₁ := hm.trans_le h3
  have p2 : 0 < v₂ := hm.trans_le h4
  have e : u₁ ^ 2 / v₁ - u₂ ^ 2 / v₂ =
      (u₁ + u₂) / v₁ * (u₁ - u₂) + -(u₂ ^ 2 / (v₁ * v₂) * (v₁ - v₂)) := by
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_div, abs_of_pos p1, abs_div, abs_of_pos (mul_pos p1 p2),
    abs_pow]
  have hB : 0 ≤ B := (abs_nonneg _).trans h1
  have h5 : |u₁ + u₂| ≤ 2 * B := (abs_add_le _ _).trans (by linarith)
  have h6 : m ^ 2 ≤ v₁ * v₂ := by nlinarith
  gcongr

lemma absorb {r₁ r₂ w z D G a b d R S : ℝ} (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hR : r₁ ≤ R * r₂) (hS : r₂ ≤ S * r₁) (hD : |D| ≤ a * |w| + b * |z|) (hG : |G| ≤ d * |w|) :
    r₁ * w * D + r₂ * z * G ≤
      (a + b + d * S) * (r₁ * w ^ 2) + (b * R + d) * (r₂ * z ^ 2) := by
  have k1 : w * D ≤ (a + b) * w ^ 2 + b * z ^ 2 := by
    calc w * D ≤ |w| * |D| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |w| * (a * |w| + b * |z|) := by gcongr
      _ = a * |w| ^ 2 + b * (|w| * |z|) := by ring
      _ ≤ a * |w| ^ 2 + b * (|w| ^ 2 + |z| ^ 2) := by
        gcongr; nlinarith [sq_nonneg (|w| - |z|), sq_nonneg |w|, sq_nonneg |z|]
      _ = _ := by rw [sq_abs, sq_abs]; ring
  have k2 : z * G ≤ d * w ^ 2 + d * z ^ 2 := by
    calc z * G ≤ |z| * |G| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |z| * (d * |w|) := by gcongr
      _ = d * (|w| * |z|) := by ring
      _ ≤ d * (|w| ^ 2 + |z| ^ 2) := by
        gcongr; nlinarith [sq_nonneg (|w| - |z|), sq_nonneg |w|, sq_nonneg |z|]
      _ = _ := by rw [sq_abs, sq_abs]; ring
  have k3 := mul_le_mul_of_nonneg_left k1 h1
  have k4 := mul_le_mul_of_nonneg_left k2 h2
  have k5 := mul_le_mul_of_nonneg_right hR (mul_nonneg hb (sq_nonneg z))
  have k6 := mul_le_mul_of_nonneg_right hS (mul_nonneg hd (sq_nonneg w))
  nlinarith

theorem uniq {T ru rv κu κv μu μv σu σv : ℝ} (hru : 0 < ru) (hrv : 0 < rv) (hκu : 0 < κu)
    (hκv : 0 < κv) (hμu : 0 < μu) (hμv : 0 < μv) {W₁ W₂ : ℝ → ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ → ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → ℝ → ℝ → ℝ} (hW₁ : IsNoisePath T W₁) (hW₂ : IsNoisePath T W₂)
    (h₁ : IsGMSolution T ru rv κu κv μu μv σu σv W₁ W₂ u₀ v₀ u₁ v₁)
    (h₂ : IsGMSolution T ru rv κu κv μu μv σu σv W₁ W₂ u₀ v₀ u₂ v₂) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ I, ∀ y ∈ I, u₁ t x y = u₂ t x y ∧ v₁ t x y = v₂ t x y := by
  obtain ⟨p₁, i₁, Lu₁, Lv₁, nu₁, nv₁, su₁, sv₁⟩ := h₁
  obtain ⟨p₂, i₂, Lu₂, Lv₂, nu₂, nv₂, su₂, sv₂⟩ := h₂
  have cu₁ := nu₁.1
  have cv₁ := nv₁.1
  have cu₂ := nu₂.1
  have cv₂ := nv₂.1
  have nw := neumann_sub nu₁ nu₂
  have nz := neumann_sub nv₁ nv₂
  have cLu₁ := lap_cont nu₁
  have cLu₂ := lap_cont nu₂
  have cLv₁ := lap_cont nv₁
  have cLv₂ := lap_cont nv₂
  have cr₁ : ContBox T (wt σu W₁) := wt_cont hW₁.1
  have cr₂ : ContBox T (wt σv W₂) := wt_cont hW₂.1
  obtain ⟨M₁, hM₁, e₁⟩ := energy (σ := σu) hW₁ nw
  obtain ⟨M₂, hM₂, e₂⟩ := energy (σ := σv) hW₂ nz
  obtain ⟨R, hR, hRle⟩ := ratio (σ₁ := σu) (σ₂ := σv) hW₁.1 hW₂.1
  obtain ⟨S, hS, hSle⟩ := ratio (σ₁ := σv) (σ₂ := σu) hW₂.1 hW₁.1
  obtain ⟨B₁, hB₁0, hB₁⟩ := bdd cu₁
  obtain ⟨B₂, hB₂0, hB₂⟩ := bdd cu₂
  have low : ∀ {v : ℝ → ℝ → ℝ → ℝ}, ContBox T v →
      (∀ t ∈ Icc 0 T, ∀ x ∈ I, ∀ y ∈ I, 0 < v t x y) →
      ∃ m, 0 < m ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ I, ∀ y ∈ I, m ≤ v t x y := by
    intro v hv hp
    have hi : ContBox T (fun t x y => (v t x y)⁻¹) :=
      ContinuousOn.inv₀ hv fun p hp' => (hp p.1 hp'.1 p.2.1 hp'.2.1 p.2.2 hp'.2.2).ne'
    obtain ⟨A, hA, h⟩ := bdd hi
    refine ⟨(A + 1)⁻¹, by positivity, fun t ht x hx y hy => ?_⟩
    have h1 := (le_abs_self _).trans (h t ht x hx y hy)
    have h2 := hp t ht x hx y hy
    exact inv_le_of_inv_le₀ h2 (by linarith)
  obtain ⟨m₁, hm₁, hl₁⟩ := low cv₁ fun t ht x hx y hy => (p₁ t ht x hx y hy).2
  obtain ⟨m₂, hm₂, hl₂⟩ := low cv₂ fun t ht x hx y hy => (p₂ t ht x hx y hy).2
  set B := max B₁ B₂ with hB
  set m := min m₁ m₂ with hm
  have hB0 : 0 ≤ B := hB₁0.trans (le_max_left _ _)
  have hm0 : 0 < m := lt_min hm₁ hm₂
  set a := κu * (2 * B / m) with ha
  set b := κu * (B ^ 2 / m ^ 2) with hb
  set d := κv * (2 * B) with hd
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hd0 : 0 ≤ d := by positivity
  set C := 2 * (ru * M₁ + rv * M₂ + a + b + b * R + d + d * S) with hC
  -- the energy density and its time derivative
  let e : ℝ → ℝ × ℝ → ℝ := fun t p =>
    wt σu W₁ t p.1 p.2 * (u₁ t p.1 p.2 - u₂ t p.1 p.2) ^ 2 +
    wt σv W₂ t p.1 p.2 * (v₁ t p.1 p.2 - v₂ t p.1 p.2) ^ 2
  let Fu : (ℝ → ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ :=
    fun L u v t x y => ru * L t x y + κu * (u t x y ^ 2 / v t x y) - μu * u t x y
  let Fv : (ℝ → ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ :=
    fun L u v t x y => rv * L t x y + κv * u t x y ^ 2 - μv * v t x y
  let e' : ℝ → ℝ × ℝ → ℝ := fun t p =>
    2 * (wt σu W₁ t p.1 p.2 * (u₁ t p.1 p.2 - u₂ t p.1 p.2) *
      (Fu Lu₁ u₁ v₁ t p.1 p.2 - Fu Lu₂ u₂ v₂ t p.1 p.2)) +
    2 * (wt σv W₂ t p.1 p.2 * (v₁ t p.1 p.2 - v₂ t p.1 p.2) *
      (Fv Lv₁ u₁ v₁ t p.1 p.2 - Fv Lv₂ u₂ v₂ t p.1 p.2))
  have cq : ∀ {u v : ℝ → ℝ → ℝ → ℝ}, ContBox T u → ContBox T v →
      (∀ t ∈ Icc 0 T, ∀ x ∈ I, ∀ y ∈ I, 0 < v t x y) →
      ContBox T (fun t x y => u t x y ^ 2 / v t x y) := fun hu hv hp =>
    ContinuousOn.div (hu.pow 2) hv fun p hp' => (hp p.1 hp'.1 p.2.1 hp'.2.1 p.2.2 hp'.2.2).ne'
  have cq₁ := cq cu₁ cv₁ fun t ht x hx y hy => (p₁ t ht x hx y hy).2
  have cq₂ := cq cu₂ cv₂ fun t ht x hx y hy => (p₂ t ht x hx y hy).2
  have ce : ContinuousOn (fun p : ℝ × ℝ × ℝ => e p.1 p.2) (Icc 0 T ×ˢ Q) := by
    unfold ContBox at *; simp only [e]; fun_prop
  have ce' : ContinuousOn (fun p : ℝ × ℝ × ℝ => e' p.1 p.2) (Icc 0 T ×ˢ Q) := by
    unfold ContBox at *; simp only [e', Fu, Fv]; fun_prop
  have key := gronwall T C e e' ce ce' ?_ ?_ ?_ ?_
  · intro t ht x hx y hy
    have h := key t ht (x, y) ⟨hx, hy⟩
    simp only [e] at h
    have r1 : 0 < wt σu W₁ t x y := Real.exp_pos _
    have r2 : 0 < wt σv W₂ t x y := Real.exp_pos _
    have q1 := mul_nonneg r1.le (sq_nonneg (u₁ t x y - u₂ t x y))
    have q2 := mul_nonneg r2.le (sq_nonneg (v₁ t x y - v₂ t x y))
    have z1 : wt σu W₁ t x y * (u₁ t x y - u₂ t x y) ^ 2 = 0 := by linarith
    have z2 : wt σv W₂ t x y * (v₁ t x y - v₂ t x y) ^ 2 = 0 := by linarith
    have z1' := (mul_eq_zero.mp z1).resolve_left r1.ne'
    have z2' := (mul_eq_zero.mp z2).resolve_left r2.ne'
    exact ⟨sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp z1'),
      sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp z2')⟩
  · exact fun t ht p hp => (dsq su₁ su₂ ht hp.1 hp.2).add (dsq sv₁ sv₂ ht hp.1 hp.2)
  · intro p hp
    simp only [e]
    rw [(i₁ p.1 hp.1 p.2 hp.2).1, (i₁ p.1 hp.1 p.2 hp.2).2, (i₂ p.1 hp.1 p.2 hp.2).1,
      (i₂ p.1 hp.1 p.2 hp.2).2]
    simp
  · intro t ht p hp
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  · intro t ht
    have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
    have hQm : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
    have sr₁ := slice cr₁ ht
    have sr₂ := slice cr₂ ht
    have sw := slice nw.1 ht
    have sz := slice nz.1 ht
    have sLw := slice (lap_cont nw) ht
    have sLz := slice (lap_cont nz) ht
    have i1 : IntegrableOn (fun p : ℝ × ℝ => wt σu W₁ t p.1 p.2 * (u₁ t p.1 p.2 - u₂ t p.1 p.2) *
        (Lu₁ t p.1 p.2 - Lu₂ t p.1 p.2)
        - M₁ * (wt σu W₁ t p.1 p.2 * (u₁ t p.1 p.2 - u₂ t p.1 p.2) ^ 2)) Q := by
      refine ContinuousOn.integrableOn_compact hQ ?_
      fun_prop
    have i2 : IntegrableOn (fun p : ℝ × ℝ => wt σv W₂ t p.1 p.2 * (v₁ t p.1 p.2 - v₂ t p.1 p.2) *
        (Lv₁ t p.1 p.2 - Lv₂ t p.1 p.2)
        - M₂ * (wt σv W₂ t p.1 p.2 * (v₁ t p.1 p.2 - v₂ t p.1 p.2) ^ 2)) Q := by
      refine ContinuousOn.integrableOn_compact hQ ?_
      fun_prop
    have i3 : IntegrableOn (e t) Q := by
      refine ContinuousOn.integrableOn_compact hQ ?_
      simp only [e]; fun_prop
    have i4 : IntegrableOn (e' t) Q := by
      refine ContinuousOn.integrableOn_compact hQ ?_
      exact ce'.comp (f := fun p : ℝ × ℝ => (t, p)) (by fun_prop) fun p hp => ⟨ht, hp⟩
    have E1 := e₁ t ht
    have E2 := e₂ t ht
    have hpt : ∀ p ∈ Q, e' t p ≤
        (2 * ru) * (wt σu W₁ t p.1 p.2 * (u₁ t p.1 p.2 - u₂ t p.1 p.2) *
          (Lu₁ t p.1 p.2 - Lu₂ t p.1 p.2)
          - M₁ * (wt σu W₁ t p.1 p.2 * (u₁ t p.1 p.2 - u₂ t p.1 p.2) ^ 2)) +
        (2 * rv) * (wt σv W₂ t p.1 p.2 * (v₁ t p.1 p.2 - v₂ t p.1 p.2) *
          (Lv₁ t p.1 p.2 - Lv₂ t p.1 p.2)
          - M₂ * (wt σv W₂ t p.1 p.2 * (v₁ t p.1 p.2 - v₂ t p.1 p.2) ^ 2)) + C * e t p := by
      intro p hp
      have hx := hp.1
      have hy := hp.2
      have r1 : 0 < wt σu W₁ t p.1 p.2 := Real.exp_pos _
      have r2 : 0 < wt σv W₂ t p.1 p.2 := Real.exp_pos _
      have b1 := (hB₁ t ht p.1 hx p.2 hy).trans (le_max_left B₁ B₂)
      have b2 := (hB₂ t ht p.1 hx p.2 hy).trans (le_max_right B₁ B₂)
      have l1 := (min_le_left m₁ m₂).trans (hl₁ t ht p.1 hx p.2 hy)
      have l2 := (min_le_right m₁ m₂).trans (hl₂ t ht p.1 hx p.2 hy)
      have D1 := react hm0 b1 b2 l1 l2
      have D2 : |κu * (u₁ t p.1 p.2 ^ 2 / v₁ t p.1 p.2 - u₂ t p.1 p.2 ^ 2 / v₂ t p.1 p.2)| ≤
          a * |u₁ t p.1 p.2 - u₂ t p.1 p.2| + b * |v₁ t p.1 p.2 - v₂ t p.1 p.2| := by
        rw [abs_mul, abs_of_pos hκu]
        refine (mul_le_mul_of_nonneg_left D1 hκu.le).trans (le_of_eq ?_)
        rw [ha, hb]; ring
      have G2 : |κv * (u₁ t p.1 p.2 ^ 2 - u₂ t p.1 p.2 ^ 2)| ≤
          d * |u₁ t p.1 p.2 - u₂ t p.1 p.2| := by
        rw [abs_mul, abs_of_pos hκv, sq_sub_sq, abs_mul, hd, mul_assoc]
        have : |u₁ t p.1 p.2 + u₂ t p.1 p.2| ≤ 2 * B := (abs_add_le _ _).trans (by linarith)
        gcongr
      have K := absorb r1.le r2.le hb0 hd0 (hRle t ht p.1 hx p.2 hy) (hSle t ht p.1 hx p.2 hy) D2 G2
      have q1 := mul_nonneg r1.le (sq_nonneg (u₁ t p.1 p.2 - u₂ t p.1 p.2))
      have q2 := mul_nonneg r2.le (sq_nonneg (v₁ t p.1 p.2 - v₂ t p.1 p.2))
      have n1 := mul_nonneg hμu.le q1
      have n2 := mul_nonneg hμv.le q2
      have n3 := mul_nonneg (by positivity : 0 ≤ rv * M₂ + b * R + d) q1
      have n4 := mul_nonneg (by positivity : 0 ≤ ru * M₁ + a + b + d * S) q2
      simp only [e, e', Fu, Fv, hC]
      linear_combination 2 * K + 2 * n1 + 2 * n2 + 2 * n3 + 2 * n4
    have j1 := i1.const_mul (2 * ru)
    have j2 := i2.const_mul (2 * rv)
    have j3 := i3.const_mul C
    refine (setIntegral_mono_on i4 ((j1.add j2).add j3) hQm hpt).trans ?_
    have n1 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * ru) E1
    have n2 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * rv) E2
    rw [integral_add' (j1.add j2) j3, integral_add' j1 j2, integral_const_mul,
      integral_const_mul, integral_const_mul]
    linarith

end GMUnique

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_05400_c2.main := by
  intro Ω _ P _ T ru rv κu κv μu μv σu σv _ hru hrv hκu hκv hμu hμv _ _ W₁ W₂ u₀ v₀ u₁ v₁ u₂ v₂ hW h₁ h₂
  filter_upwards [hW, h₁, h₂] with ω a b c
  exact GMUnique.uniq hru hrv hκu hκv hμu hμv a.1 a.2 b c
