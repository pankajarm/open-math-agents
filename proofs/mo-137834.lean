import OMAStatements.S_mo_137834
import Mathlib

namespace OMA.W3002.E

open MeasureTheory OMA.S_mo_137834

noncomputable def VV {m : ℕ} (τ s : ℝ) (w x : Tail m) : ℝ :=
  -4 * τ - 2 * ‖x‖ ^ 2 - 2 * ‖w - x‖ ^ 2 - s ^ 2

noncomputable def aa {m : ℕ} (τ s : ℝ) (w x : Tail m) : ℝ :=
  (s + Real.sqrt (VV τ s w x)) / 2

noncomputable def GG {m : ℕ} (f1 f2 : Space m → ℂ) (τ s : ℝ) (w x : Tail m) : ℂ :=
  if 0 < VV τ s w x then
    f1 (aa τ s w x, x) * f2 (s - aa τ s w x, w - x) / ((Real.sqrt (VV τ s w x) : ℝ) : ℂ)
  else 0

noncomputable def gg {m : ℕ} (f1 f2 : Space m → ℂ) (z : Spacetime m) : ℂ :=
  ∫ x, GG f1 f2 z.1 z.2.1 z.2.2 x

theorem cap_bound {m : ℕ} {σ r a : ℝ} {x : Tail m} (h : ((a, x) : Space m) ∈ cap σ r) :
    (a - σ) ^ 2 + ‖x‖ ^ 2 ≤ r ^ 2 := by
  simpa [cap, sqNorm] using h

theorem region {m : ℕ} {r : ℝ} {f1 f2 : Space m → ℂ}
    (hs1 : tsupport f1 ⊆ cap 1 r) (hs2 : tsupport f2 ⊆ cap (-1) r)
    {τ s : ℝ} {w x : Tail m} (h : GG f1 f2 τ s w x ≠ 0) :
    0 < VV τ s w x ∧ (aa τ s w x - 1) ^ 2 + ‖x‖ ^ 2 ≤ r ^ 2 ∧
      (s - aa τ s w x + 1) ^ 2 + ‖w - x‖ ^ 2 ≤ r ^ 2 := by
  unfold GG at h
  split_ifs at h with hV
  · refine ⟨hV, ?_, ?_⟩
    · have h1 : f1 (aa τ s w x, x) ≠ 0 := by
        intro h0; apply h; rw [h0]; simp
      exact cap_bound (hs1 (subset_tsupport _ (Function.mem_support.2 h1)))
    · have h2 : f2 (s - aa τ s w x, w - x) ≠ 0 := by
        intro h0; apply h; rw [h0]; simp
      have := cap_bound (hs2 (subset_tsupport _ (Function.mem_support.2 h2)))
      simpa using this
  · exact absurd rfl h

theorem sqrtVV {m : ℕ} (τ s : ℝ) (w x : Tail m) :
    Real.sqrt (VV τ s w x) = 2 * aa τ s w x - s := by
  unfold aa; ring

theorem abs_le_of_sq {u r : ℝ} (hr : 0 ≤ r) (h : u ^ 2 ≤ r ^ 2) : |u| ≤ r :=
  abs_le_of_sq_le_sq' h hr |> fun h' => abs_le.2 h'

/-- Numeric facts on the support of GG. -/
theorem region_num {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) {f1 f2 : Space m → ℂ}
    (hs1 : tsupport f1 ⊆ cap 1 r) (hs2 : tsupport f2 ⊆ cap (-1) r)
    {τ s : ℝ} {w x : Tail m} (h : GG f1 f2 τ s w x ≠ 0) :
    1 ≤ Real.sqrt (VV τ s w x) ∧ ‖x‖ ≤ r ∧ ‖w - x‖ ≤ r ∧ |τ + 1| ≤ 3 * r ∧ |s| ≤ 2 * r ∧
      ‖w‖ ≤ 2 * r := by
  obtain ⟨hV, h1, h2⟩ := region hs1 hs2 h
  set a := aa τ s w x with ha
  have hq := sqrtVV τ s w x
  rw [← ha] at hq
  have hVsq : VV τ s w x = (2 * a - s) ^ 2 := by
    rw [← hq, Real.sq_sqrt hV.le]
  have hα : |a - 1| ≤ r := abs_le_of_sq hr0 (by nlinarith [sq_nonneg ‖x‖])
  have hβ : |s - a + 1| ≤ r := abs_le_of_sq hr0 (by nlinarith [sq_nonneg ‖w - x‖])
  have hx : ‖x‖ ≤ r :=
    (le_abs_self _).trans (abs_le_of_sq (u := ‖x‖) hr0 (by nlinarith [sq_nonneg (a - 1)]))
  have hy : ‖w - x‖ ≤ r :=
    (le_abs_self _).trans (abs_le_of_sq (u := ‖w - x‖) hr0 (by nlinarith [sq_nonneg (s - a + 1)]))
  rw [abs_le] at hα hβ
  refine ⟨by rw [hq]; linarith, hx, hy, ?_, ?_, ?_⟩
  · have hτ : τ = -(VV τ s w x + 2 * ‖x‖ ^ 2 + 2 * ‖w - x‖ ^ 2 + s ^ 2) / 4 := by
      unfold VV; ring
    rw [hVsq] at hτ
    rw [abs_le]
    have hx2 : ‖x‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg x]
    have hy2 : ‖w - x‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (w - x)]
    constructor <;> nlinarith
  · rw [abs_le]; constructor <;> linarith
  · have : w = x + (w - x) := by abel
    rw [this]
    calc ‖x + (w - x)‖ ≤ ‖x‖ + ‖w - x‖ := norm_add_le _ _
      _ ≤ 2 * r := by linarith

theorem GG_bound {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) {f1 f2 : Space m → ℂ}
    (hs1 : tsupport f1 ⊆ cap 1 r) (hs2 : tsupport f2 ⊆ cap (-1) r) (M : ℝ)
    (hM1 : ∀ p, ‖f1 p‖ ≤ M) (hM2 : ∀ p, ‖f2 p‖ ≤ M) (τ s : ℝ) (w x : Tail m) :
    ‖GG f1 f2 τ s w x‖ ≤ M * M := by
  by_cases h : GG f1 f2 τ s w x = 0
  · rw [h, norm_zero]
    have := (norm_nonneg (f1 0)).trans (hM1 0)
    positivity
  obtain ⟨hq, -⟩ := region_num hr0 hr hs1 hs2 h
  have hM0 : 0 ≤ M := (norm_nonneg (f1 0)).trans (hM1 0)
  unfold GG at h ⊢
  split_ifs at h ⊢ with hV
  · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le one_pos hq)]
    rw [div_le_iff₀ (lt_of_lt_of_le one_pos hq)]
    have := mul_le_mul (hM1 (aa τ s w x, x)) (hM2 (s - aa τ s w x, w - x)) (norm_nonneg _) hM0
    nlinarith [mul_nonneg hM0 hM0]
  · exact absurd rfl h

theorem GG_measurable {m : ℕ} (f1 f2 : Space m → ℂ) (hf1 : Continuous f1) (hf2 : Continuous f2) :
    Measurable (fun p : Spacetime m × Tail m => GG f1 f2 p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have hV : Continuous (fun p : Spacetime m × Tail m => VV p.1.1 p.1.2.1 p.1.2.2 p.2) := by
    unfold VV; fun_prop
  have ha : Continuous (fun p : Spacetime m × Tail m => aa p.1.1 p.1.2.1 p.1.2.2 p.2) := by
    unfold aa
    exact ((continuous_fst.comp (continuous_snd.comp continuous_fst)).add
      (Real.continuous_sqrt.comp hV)).div_const 2
  unfold GG
  refine Measurable.ite (measurableSet_lt measurable_const hV.measurable) ?_ measurable_const
  have h1 : Continuous (fun p : Spacetime m × Tail m => f1 (aa p.1.1 p.1.2.1 p.1.2.2 p.2, p.2)) :=
    hf1.comp (ha.prodMk continuous_snd)
  have h2 : Continuous (fun p : Spacetime m × Tail m =>
      f2 (p.1.2.1 - aa p.1.1 p.1.2.1 p.1.2.2 p.2, p.1.2.2 - p.2)) :=
    hf2.comp ((((continuous_fst.comp (continuous_snd.comp continuous_fst)).sub ha)).prodMk
      ((continuous_snd.comp (continuous_snd.comp continuous_fst)).sub continuous_snd))
  have h3 : Continuous (fun p : Spacetime m × Tail m =>
      (((Real.sqrt (VV p.1.1 p.1.2.1 p.1.2.2 p.2)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hV)
  exact (h1.measurable.mul h2.measurable).div h3.measurable

theorem integrable_of_bdd_supp {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [ProperSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {f : X → ℂ}
    (hf : AEStronglyMeasurable f μ) (C R : ℝ) (hC : ∀ x, ‖f x‖ ≤ C)
    (hR : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) : Integrable f μ := by
  have hs : Function.support f ⊆ Metric.closedBall 0 R := fun x hx => by
    simpa using hR x hx
  rw [← integrableOn_iff_integrable_of_support_subset hs]
  exact IntegrableOn.of_bound measure_closedBall_lt_top hf.restrict C (ae_of_all _ hC)

/-- The explicit inverse used in the one-dimensional substitution. -/
noncomputable def Ghat (c s : ℝ) (F : ℝ → ℝ → ℂ) (τ : ℝ) : ℂ :=
  if 0 < -4 * τ - 4 * c - s ^ 2 then
    F ((s + Real.sqrt (-4 * τ - 4 * c - s ^ 2)) / 2) (s - (s + Real.sqrt (-4 * τ - 4 * c - s ^ 2)) / 2) /
      ((Real.sqrt (-4 * τ - 4 * c - s ^ 2) : ℝ) : ℂ)
  else 0

theorem oneD (s c : ℝ) (Hs : ℝ → ℂ) (F : ℝ → ℝ → ℂ) (hF : ∀ a b, F a b ≠ 0 → 1 ≤ a - b) :
    ∫ a, Hs (-(a ^ 2 + (s - a) ^ 2) / 2 - c) * F a (s - a) = ∫ τ, Hs τ * Ghat c s F τ := by
  set f : ℝ → ℝ := fun a => -(a ^ 2 + (s - a) ^ 2) / 2 - c with hf
  set S := Set.Ioi (s / 2) with hS
  have hfeq : f = fun b => -(b * b) + s * b - (s ^ 2 / 2 + c) := by
    funext b; simp only [hf]; ring
  have hderiv : ∀ a ∈ S, HasDerivWithinAt f (-(2 * a - s)) S a := by
    intro a _
    have h1 : HasDerivAt (fun b : ℝ => -(b * b) + s * b - (s ^ 2 / 2 + c)) (-(2 * a - s)) a := by
      have := ((((hasDerivAt_id a).mul (hasDerivAt_id a)).neg).add
        ((hasDerivAt_id a).const_mul s)).sub_const (s ^ 2 / 2 + c)
      exact this.congr_deriv (by simp only [id, one_mul, mul_one]; ring)
    rw [hfeq]
    exact h1.hasDerivWithinAt
  have hinj : Set.InjOn f S := by
    intro a1 h1 a2 h2 h12
    simp only [hS, Set.mem_Ioi] at h1 h2
    simp only [hf] at h12
    nlinarith
  have key : ∫ τ in f '' S, Hs τ * Ghat c s F τ =
      ∫ a in S, |-(2 * a - s)| • (Hs (f a) * Ghat c s F (f a)) :=
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj _
  have step1 : ∫ a, Hs (f a) * F a (s - a) = ∫ a in S, Hs (f a) * F a (s - a) := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro a ha
    simp only [hS, Set.mem_Ioi, not_lt] at ha
    have : F a (s - a) = 0 := by
      by_contra hne
      have := hF a (s - a) hne
      linarith
    rw [this, mul_zero]
  have step2 : ∫ a in S, Hs (f a) * F a (s - a) =
      ∫ a in S, |-(2 * a - s)| • (Hs (f a) * Ghat c s F (f a)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro a ha
    simp only [Set.mem_Ioi] at ha
    show Hs (f a) * F a (s - a) = |-(2 * a - s)| • (Hs (f a) * Ghat c s F (f a))
    have hpos : 0 < 2 * a - s := by linarith
    have hV : -4 * f a - 4 * c - s ^ 2 = (2 * a - s) ^ 2 := by simp only [hf]; ring
    have hsq : Real.sqrt (-4 * f a - 4 * c - s ^ 2) = 2 * a - s := by
      rw [hV]; exact Real.sqrt_sq hpos.le
    unfold Ghat
    rw [if_pos (by rw [hV]; positivity), hsq]
    have ha' : (s + (2 * a - s)) / 2 = a := by ring
    rw [ha', abs_neg, abs_of_pos hpos, Complex.real_smul]
    have : ((2 * a - s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    generalize ((2 * a - s : ℝ) : ℂ) = t at this ⊢
    field_simp
  have step3 : ∫ τ in f '' S, Hs τ * Ghat c s F τ = ∫ τ, Hs τ * Ghat c s F τ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro τ hτ
    unfold Ghat
    split_ifs with hV
    · exfalso
      apply hτ
      refine ⟨(s + Real.sqrt (-4 * τ - 4 * c - s ^ 2)) / 2, ?_, ?_⟩
      · simp only [hS, Set.mem_Ioi]
        have := Real.sqrt_pos.2 hV
        linarith
      · have h := Real.sq_sqrt hV.le
        simp only [hf]
        linear_combination (-1 / 4 : ℝ) * h
    · simp
  rw [step1, step2, ← key, step3]

theorem twoD (c : ℝ) (H2 : ℝ → ℝ → ℂ) (hH2 : Continuous (fun p : ℝ × ℝ => H2 p.1 p.2))
    (F : ℝ → ℝ → ℂ) (hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hF : ∀ a b, F a b ≠ 0 → 1 ≤ a - b) (R : ℝ) (hR : ∀ a b, F a b ≠ 0 → |a| ≤ R ∧ |b| ≤ R) :
    ∫ a, ∫ b, H2 (-(a ^ 2 + b ^ 2) / 2 - c) (a + b) * F a b =
      ∫ s, ∫ τ, H2 τ s * Ghat c s F τ := by
  have e1 : ∀ a, ∫ b, H2 (-(a ^ 2 + b ^ 2) / 2 - c) (a + b) * F a b =
      ∫ s, H2 (-(a ^ 2 + (s - a) ^ 2) / 2 - c) s * F a (s - a) := by
    intro a
    rw [← integral_sub_right_eq_self (fun b => H2 (-(a ^ 2 + b ^ 2) / 2 - c) (a + b) * F a b) a]
    congr 1
    funext s
    simp only [add_sub_cancel]
  rw [integral_congr_ae (ae_of_all _ e1)]
  have hint : Integrable (Function.uncurry fun a s =>
      H2 (-(a ^ 2 + (s - a) ^ 2) / 2 - c) s * F a (s - a)) (volume.prod volume) := by
    apply Continuous.integrable_of_hasCompactSupport
    · have h1 : Continuous (fun p : ℝ × ℝ => H2 (-(p.1 ^ 2 + (p.2 - p.1) ^ 2) / 2 - c) p.2) :=
        hH2.comp (f := fun p : ℝ × ℝ => (-(p.1 ^ 2 + (p.2 - p.1) ^ 2) / 2 - c, p.2)) (by fun_prop)
      have h2 : Continuous (fun p : ℝ × ℝ => F p.1 (p.2 - p.1)) :=
        hFc.comp (f := fun p : ℝ × ℝ => (p.1, p.2 - p.1)) (by fun_prop)
      exact h1.mul h2
    · apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) (2 * R))
      intro p hp
      by_contra hne
      apply hp
      have hF0 : F p.1 (p.2 - p.1) ≠ 0 := by
        intro h0; apply hne; simp [Function.uncurry, h0]
      obtain ⟨h1, h2⟩ := hR _ _ hF0
      have hR0 : 0 ≤ R := (abs_nonneg _).trans h1
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      rw [abs_le] at h1 h2
      refine ⟨?_, ?_⟩
      · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
      · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  rw [integral_integral_swap hint]
  congr 1
  funext s
  exact oneD s c (fun τ => H2 τ s) F hF

theorem capf {m : ℕ} {σ r : ℝ} (hr0 : 0 ≤ r) {f : Space m → ℂ} (hs : tsupport f ⊆ cap σ r)
    {a : ℝ} {x : Tail m} (h : f (a, x) ≠ 0) : |a - σ| ≤ r ∧ ‖x‖ ≤ r := by
  have h1 := cap_bound (hs (subset_tsupport _ (Function.mem_support.2 h)))
  refine ⟨abs_le_of_sq hr0 (by nlinarith [sq_nonneg ‖x‖]), ?_⟩
  exact (le_abs_self _).trans (abs_le_of_sq (u := ‖x‖) hr0 (by nlinarith [sq_nonneg (a - σ)]))

theorem int_of_cont {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [ProperSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f : X → ℂ} (hf : Continuous f) (R : ℝ) (hR : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall 0 R)
    (fun x hx => by
      by_contra h
      exact hx (mem_closedBall_zero_iff.2 (hR x h))))

theorem graph_add {m : ℕ} (a b : ℝ) (x y : Tail m) :
    graph ((a, x) : Space m) + graph ((b, y) : Space m) =
      (-(a ^ 2 + b ^ 2) / 2 - (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2, (a + b, x + y)) := by
  simp only [graph, sqNorm, Prod.mk_add_mk]
  congr 1
  ring

theorem Ghat_eq {m : ℕ} (f1 f2 : Space m → ℂ) (x y : Tail m) (s τ : ℝ) :
    Ghat ((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2) s (fun a b => f1 (a, x) * f2 (b, y)) τ =
      GG f1 f2 τ s (x + y) x := by
  unfold Ghat GG aa VV
  rw [add_sub_cancel_left]
  have hV : -4 * τ - 4 * ((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2) - s ^ 2 =
      -4 * τ - 2 * ‖x‖ ^ 2 - 2 * ‖y‖ ^ 2 - s ^ 2 := by ring
  rw [hV]

theorem norm_le_two {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) {f : Space m → ℂ} {σ : ℝ}
    (hσ : |σ| ≤ 1) (hs : tsupport f ⊆ cap σ r) {p : Space m} (h : f p ≠ 0) :
    |p.1| ≤ 2 ∧ ‖p.2‖ ≤ 2 := by
  obtain ⟨h1, h2⟩ := capf hr0 hs (a := p.1) (x := p.2) h
  rw [abs_le] at h1 hσ ⊢
  refine ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem identity {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) {f1 f2 : Space m → ℂ}
    (hf1 : Continuous f1) (hf2 : Continuous f2)
    (hs1 : tsupport f1 ⊆ cap 1 r) (hs2 : tsupport f2 ⊆ cap (-1) r) (M : ℝ)
    (hM1 : ∀ p, ‖f1 p‖ ≤ M) (hM2 : ∀ p, ‖f2 p‖ ≤ M)
    (H : Spacetime m → ℂ) (hH : Continuous H) (hHc : HasCompactSupport H) :
    ∫ z, H z * gg f1 f2 z =
      ∫ p : Space m × Space m, H (graph p.1 + graph p.2) * (f1 p.1 * f2 p.2) := by
  have h1abs : |(1 : ℝ)| ≤ 1 := by norm_num
  have hm1abs : |(-1 : ℝ)| ≤ 1 := by norm_num
  set J : Tail m → Tail m → ℂ :=
    fun x y => ∫ s, ∫ τ, H (τ, (s, x + y)) * GG f1 f2 τ s (x + y) x with hJ
  have hgraph : Continuous (fun p : Space m => graph p) := by
    unfold graph sqNorm
    fun_prop
  -- right-hand side
  set Φ : Space m × Space m → ℂ := fun p => H (graph p.1 + graph p.2) * (f1 p.1 * f2 p.2)
    with hΦ
  have hΦc : Continuous Φ :=
    (hH.comp ((hgraph.comp continuous_fst).add (hgraph.comp continuous_snd))).mul
      ((hf1.comp continuous_fst).mul (hf2.comp continuous_snd))
  have hΦsupp : ∀ p, Φ p ≠ 0 → f1 p.1 ≠ 0 ∧ f2 p.2 ≠ 0 := by
    intro p hp
    refine ⟨fun h0 => hp ?_, fun h0 => hp ?_⟩ <;> simp [hΦ, h0]
  have hΦint : Integrable Φ (volume.prod volume) := by
    apply int_of_cont hΦc 2
    intro p hp
    obtain ⟨ha, hb⟩ := hΦsupp p hp
    obtain ⟨h1, h2⟩ := norm_le_two hr0 hr h1abs hs1 ha
    obtain ⟨h3, h4⟩ := norm_le_two hr0 hr hm1abs hs2 hb
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (max_le h1 h2) (max_le h3 h4)
  have hRHS : ∫ p : Space m × Space m, Φ p = ∫ x, ∫ y, J x y := by
    rw [Measure.volume_eq_prod, integral_prod Φ hΦint]
    have hin : Integrable (fun p1 : Space m => ∫ p2, Φ (p1, p2)) (volume.prod volume) :=
      hΦint.integral_prod_left
    refine (integral_prod_symm _ hin).trans ?_
    congr 1
    funext x
    have e1 : ∀ a : ℝ, ∫ p2 : Space m, Φ ((a, x), p2) = ∫ y, ∫ b, Φ ((a, x), (b, y)) := by
      intro a
      rw [Measure.volume_eq_prod]
      apply integral_prod_symm
      apply int_of_cont (hΦc.comp (Continuous.prodMk continuous_const continuous_id)) 2
      intro p hp
      obtain ⟨-, hb⟩ := hΦsupp _ hp
      obtain ⟨h3, h4⟩ := norm_le_two hr0 hr hm1abs hs2 hb
      rw [Prod.norm_def, Real.norm_eq_abs]
      exact max_le h3 h4
    rw [integral_congr_ae (ae_of_all _ e1)]
    have hint2 : Integrable (Function.uncurry fun (a : ℝ) (y : Tail m) =>
        ∫ b, Φ ((a, x), (b, y))) (volume.prod volume) := by
      have : Integrable (fun q : (ℝ × Tail m) × ℝ => Φ ((q.1.1, x), (q.2, q.1.2)))
          ((volume.prod volume).prod volume) := by
        apply int_of_cont (hΦc.comp (by fun_prop)) 2
        intro q hq
        obtain ⟨ha, hb⟩ := hΦsupp _ hq
        obtain ⟨h1, -⟩ := norm_le_two hr0 hr h1abs hs1 ha
        obtain ⟨h3, h4⟩ := norm_le_two hr0 hr hm1abs hs2 hb
        rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le (max_le h1 h4) h3
      exact this.integral_prod_left
    rw [integral_integral_swap hint2]
    congr 1
    funext y
    have e2 : ∀ a b : ℝ, Φ ((a, x), (b, y)) =
        (fun τ s => H (τ, (s, x + y))) (-(a ^ 2 + b ^ 2) / 2 - (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2) (a + b) *
          (fun a b => f1 (a, x) * f2 (b, y)) a b := by
      intro a b
      simp only [hΦ]
      rw [graph_add]
    simp_rw [e2]
    rw [twoD ((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2) (fun τ s => H (τ, (s, x + y)))
      (hH.comp (by fun_prop)) (fun a b => f1 (a, x) * f2 (b, y))
      ((hf1.comp (by fun_prop)).mul (hf2.comp (by fun_prop))) ?_ 2 ?_]
    · simp only [hJ, Ghat_eq]
    · intro a b hab
      have ha : f1 (a, x) ≠ 0 := fun h0 => hab (by simp [h0])
      have hb : f2 (b, y) ≠ 0 := fun h0 => hab (by simp [h0])
      have h1 := (capf hr0 hs1 ha).1
      have h2 := (capf hr0 hs2 hb).1
      rw [abs_le] at h1 h2
      linarith
    · intro a b hab
      have ha : f1 (a, x) ≠ 0 := fun h0 => hab (by simp [h0])
      have hb : f2 (b, y) ≠ 0 := fun h0 => hab (by simp [h0])
      exact ⟨(norm_le_two hr0 hr h1abs hs1 ha).1, (norm_le_two hr0 hr hm1abs hs2 hb).1⟩
  -- left-hand side
  obtain ⟨CH, hCH⟩ := hH.bounded_above_of_compact_support hHc
  have hGsupp : ∀ (z : Spacetime m) (x : Tail m), GG f1 f2 z.1 z.2.1 z.2.2 x ≠ 0 →
      ‖z‖ ≤ 2 ∧ ‖x‖ ≤ 2 := by
    intro z x hz
    obtain ⟨-, hx, -, hτ, hs, hw⟩ := region_num hr0 hr hs1 hs2 hz
    rw [abs_le] at hτ hs
    refine ⟨?_, by linarith⟩
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ (max_le ?_ (by linarith))
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  have hGm := GG_measurable f1 f2 hf1 hf2
  have hK2 : Integrable (Function.uncurry fun (z : Spacetime m) (x : Tail m) =>
      H z * GG f1 f2 z.1 z.2.1 z.2.2 x) (volume.prod volume) := by
    apply integrable_of_bdd_supp (C := CH * (M * M)) (R := 2)
    · exact ((hH.measurable.comp measurable_fst).mul hGm).aestronglyMeasurable
    · intro p
      show ‖H p.1 * GG f1 f2 p.1.1 p.1.2.1 p.1.2.2 p.2‖ ≤ CH * (M * M)
      rw [norm_mul]
      exact mul_le_mul (hCH _) (GG_bound hr0 hr hs1 hs2 M hM1 hM2 _ _ _ _) (norm_nonneg _)
        ((norm_nonneg _).trans (hCH p.1))
    · intro p hp
      have : GG f1 f2 p.1.1 p.1.2.1 p.1.2.2 p.2 ≠ 0 := fun h0 => hp (by
        show H p.1 * GG f1 f2 p.1.1 p.1.2.1 p.1.2.2 p.2 = 0
        rw [h0, mul_zero])
      obtain ⟨h1, h2⟩ := hGsupp p.1 p.2 this
      rw [Prod.norm_def]
      exact max_le h1 h2
  have hLHS : ∫ z, H z * gg f1 f2 z = ∫ x, ∫ y, J x y := by
    have e0 : ∀ z : Spacetime m, H z * gg f1 f2 z = ∫ x, H z * GG f1 f2 z.1 z.2.1 z.2.2 x := by
      intro z
      unfold gg
      rw [integral_const_mul]
    rw [integral_congr_ae (ae_of_all _ e0)]
    rw [integral_integral_swap hK2]
    congr 1
    funext x
    have hK : Integrable (fun z : Spacetime m => H z * GG f1 f2 z.1 z.2.1 z.2.2 x)
        ((volume : Measure ℝ).prod (volume : Measure (Space m))) := by
      apply integrable_of_bdd_supp (C := CH * (M * M)) (R := 2)
      · exact (hH.measurable.mul (hGm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      · intro z
        rw [norm_mul]
        exact mul_le_mul (hCH _) (GG_bound hr0 hr hs1 hs2 M hM1 hM2 _ _ _ _) (norm_nonneg _)
          ((norm_nonneg _).trans (hCH z))
      · intro z hz
        have : GG f1 f2 z.1 z.2.1 z.2.2 x ≠ 0 := fun h0 => hz (by rw [h0, mul_zero])
        exact (hGsupp z x this).1
    refine (integral_prod_symm _ hK).trans ?_
    have hK' : Integrable (fun q : Space m => ∫ τ, H (τ, q) * GG f1 f2 τ q.1 q.2 x)
        ((volume : Measure ℝ).prod (volume : Measure (Tail m))) := hK.integral_prod_right
    refine (integral_prod_symm _ hK').trans ?_
    refine (integral_add_left_eq_self
      (fun w : Tail m => ∫ s, ∫ τ, H (τ, (s, w)) * GG f1 f2 τ s w x) x).symm.trans ?_
    rfl
  rw [hLHS, hRHS]

theorem GG_integrable {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) {f1 f2 : Space m → ℂ}
    (hf1 : Continuous f1) (hf2 : Continuous f2)
    (hs1 : tsupport f1 ⊆ cap 1 r) (hs2 : tsupport f2 ⊆ cap (-1) r) (M : ℝ)
    (hM1 : ∀ p, ‖f1 p‖ ≤ M) (hM2 : ∀ p, ‖f2 p‖ ≤ M) :
    Integrable (fun p : Spacetime m × Tail m => GG f1 f2 p.1.1 p.1.2.1 p.1.2.2 p.2)
      ((volume : Measure (Spacetime m)).prod (volume : Measure (Tail m))) := by
  apply integrable_of_bdd_supp (C := M * M) (R := 2)
  · exact (GG_measurable f1 f2 hf1 hf2).aestronglyMeasurable
  · intro p
    exact GG_bound hr0 hr hs1 hs2 M hM1 hM2 _ _ _ _
  · intro p hp
    obtain ⟨-, hx, -, hτ, hs, hw⟩ := region_num hr0 hr hs1 hs2 hp
    rw [abs_le] at hτ hs
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le (max_le ?_ (max_le ?_ (by linarith))) (by linarith)
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith

theorem gg_support {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) {f1 f2 : Space m → ℂ}
    (hs1 : tsupport f1 ⊆ cap 1 r) (hs2 : tsupport f2 ⊆ cap (-1) r) (z : Spacetime m)
    (hz : gg f1 f2 z ≠ 0) : (z.1 + 1) ^ 2 + sqNorm z.2 ≤ 17 * r ^ 2 := by
  have : ∃ x, GG f1 f2 z.1 z.2.1 z.2.2 x ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    unfold gg
    simp [h]
  obtain ⟨x, hx⟩ := this
  obtain ⟨-, -, -, hτ, hs, hw⟩ := region_num hr0 hr hs1 hs2 hx
  unfold sqNorm
  have h1 : (z.1 + 1) ^ 2 ≤ (3 * r) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
  have h2 : z.2.1 ^ 2 ≤ (2 * r) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have h3 : ‖z.2.2‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  nlinarith

theorem gg_bound {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) {f1 f2 : Space m → ℂ}
    (hs1 : tsupport f1 ⊆ cap 1 r) (hs2 : tsupport f2 ⊆ cap (-1) r) (M : ℝ)
    (hM1 : ∀ p, ‖f1 p‖ ≤ M) (hM2 : ∀ p, ‖f2 p‖ ≤ M) (z : Spacetime m) :
    ‖gg f1 f2 z‖ ≤ M * M * (r ^ m * (volume (Metric.ball (0 : Tail m) 1)).toReal) := by
  unfold gg
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : Tail m) r)]
  · have hvol : (volume (Metric.closedBall (0 : Tail m) r)).toReal =
        r ^ m * (volume (Metric.ball (0 : Tail m) 1)).toReal := by
      rw [Measure.addHaar_closedBall _ _ hr0, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
    rw [← hvol]
    exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
      (fun x _ => GG_bound hr0 hr hs1 hs2 M hM1 hM2 _ _ _ _)
  · intro x hx
    by_contra h
    apply hx
    obtain ⟨-, hxr, -⟩ := region_num hr0 hr hs1 hs2 h
    exact mem_closedBall_zero_iff.2 hxr

theorem aux : type_of% @OMA.S_mo_137834.main := by
  intro m K A hK hA
  set κ : ℝ := (volume (Metric.ball (0 : Tail m) 1)).toReal with hκ
  have hκ0 : 0 ≤ κ := ENNReal.toReal_nonneg
  refine ⟨max 1 (4 * K), 5 * K, le_max_left _ _, by positivity, ?_⟩
  intro ε hε
  refine ⟨A ^ 2 * K ^ m * κ + 1, by positivity, ?_⟩
  intro L hL f1 f2 hf1 hf2 hs1 hs2 hb1 hb2
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL0 : 0 < L := by linarith
  have h4K : 4 * K ≤ L := le_trans (le_max_right _ _) hL
  have hr0 : 0 ≤ K / L := by positivity
  have hrpos : 0 < K / L := by positivity
  have hr : K / L ≤ 1 / 4 := by
    rw [div_le_iff₀ hL0]; linarith
  have hc1 := hf1.continuous
  have hc2 := hf2.continuous
  refine ⟨gg f1 f2, ?_, ?_, ?_, ?_, ?_⟩
  · exact (GG_measurable f1 f2 hc1 hc2).stronglyMeasurable.integral_prod_right'.measurable
  · exact (GG_integrable hr0 hr hc1 hc2 hs1 hs2 _ hb1 hb2).integral_prod_left
  · have hclosed : IsClosed {z : Spacetime m | (z.1 + 1) ^ 2 + sqNorm z.2 ≤ 17 * (K / L) ^ 2} := by
      apply isClosed_le _ continuous_const
      unfold sqNorm
      fun_prop
    have hsub : tsupport (gg f1 f2) ⊆
        {z : Spacetime m | (z.1 + 1) ^ 2 + sqNorm z.2 ≤ 17 * (K / L) ^ 2} :=
      closure_minimal (fun z hz => gg_support hr0 hr hs1 hs2 z hz) hclosed
    intro z hz
    have h1 := hsub hz
    simp only [Set.mem_ofPred_eq] at h1
    show (z.1 + 1) ^ 2 + sqNorm z.2 < (5 * K / L) ^ 2
    have : (5 * K / L) ^ 2 = 25 * (K / L) ^ 2 := by ring
    rw [this]
    have : 0 < (K / L) ^ 2 := by positivity
    linarith
  · intro z
    have h1 := gg_bound hr0 hr hs1 hs2 _ hb1 hb2 z
    have hsq : Real.sqrt L ^ (m + 1) * Real.sqrt L ^ (m + 1) = L ^ (m + 1) := by
      rw [← mul_pow, Real.mul_self_sqrt hL0.le]
    have hcalc : A * Real.sqrt L ^ (m + 1) * (A * Real.sqrt L ^ (m + 1)) * ((K / L) ^ m * κ) =
        A ^ 2 * K ^ m * κ * L := by
      have : A * Real.sqrt L ^ (m + 1) * (A * Real.sqrt L ^ (m + 1)) = A ^ 2 * L ^ (m + 1) := by
        rw [← hsq]; ring
      rw [this, div_pow, pow_succ]
      field_simp
      ring
    rw [hcalc] at h1
    have hpow : 1 ≤ L ^ (2 * ε) := Real.one_le_rpow hL1 (by positivity)
    calc ‖gg f1 f2 z‖ ≤ A ^ 2 * K ^ m * κ * L := h1
      _ ≤ (A ^ 2 * K ^ m * κ + 1) * L := by nlinarith
      _ ≤ (A ^ 2 * K ^ m * κ + 1) * L ^ (2 * ε) * L := by
          have : 0 ≤ (A ^ 2 * K ^ m * κ + 1) * L := by positivity
          nlinarith
  · intro h hh hhc
    exact identity hr0 hr hc1 hc2 hs1 hs2 _ hb1 hb2 h hh hhc

end OMA.W3002.E

theorem OMA.solution : type_of% @OMA.S_mo_137834.main := OMA.W3002.E.aux
