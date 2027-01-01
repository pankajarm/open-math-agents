import OMAStatements.S_arxiv_2204_01306_c2
import Mathlib

namespace SwarmTorus

open MeasureTheory OMA.S_arxiv_2204_01306_c2

def pr {d : ℕ} (x : Fin d → ℝ) : Torus d := fun i => (x i : UnitAddCircle)

lemma pr_q (d : ℕ) : IsOpenQuotientMap (pr : (Fin d → ℝ) → Torus d) :=
  IsOpenQuotientMap.piMap (f := fun (_ : Fin d) (t : ℝ) => (t : UnitAddCircle)) fun _ => QuotientAddGroup.isOpenQuotientMap_mk

lemma pr_add {d : ℕ} (x h : Fin d → ℝ) : pr (x + h) = pr x + pr h := by
  funext i; simp [pr]

lemma pr_single {d : ℕ} (i : Fin d) (t : ℝ) : pr (t • Pi.single i 1) = Pi.single i (t : UnitAddCircle) := by
  funext j
  by_cases h : j = i
  · subst h; simp [pr]
  · simp [pr, h]

lemma cont {d : ℕ} {f : Torus d → ℝ} (hf : IsC1 f) : Continuous f :=
  (pr_q d).isQuotientMap.continuous_iff.2 hf.continuous

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩

lemma hasPd {d : ℕ} {f : Torus d → ℝ} (hf : IsC1 f) (i : Fin d) (x : Fin d → ℝ) :
    pd i f (pr x) = fderiv ℝ (fun x => f (pr x)) x (Pi.single i 1) := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • (Pi.single i 1 : Fin d → ℝ)) (Pi.single i 1) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const (Pi.single i 1 : Fin d → ℝ)).const_add x
    rw [one_smul] at this; exact this
  have h0 : HasFDerivAt (fun x => f (pr x)) (fderiv ℝ (fun x => f (pr x)) x) (x + (0:ℝ) • (Pi.single i 1 : Fin d → ℝ)) := by
    rw [zero_smul, add_zero]; exact ((ContDiff.differentiable hf one_ne_zero) x).hasFDerivAt
  have h2 := h0.comp_hasDerivAt (0:ℝ) h1
  have h3 : ((fun x => f (pr x)) ∘ fun t : ℝ => x + t • (Pi.single i 1 : Fin d → ℝ)) =
      fun t : ℝ => f (pr x + Pi.single i (t : UnitAddCircle)) := by
    funext t; simp only [Function.comp_apply, pr_add, pr_single]
  rw [h3] at h2
  exact h2.deriv

lemma pd_cont {d : ℕ} {f : Torus d → ℝ} (hf : IsC1 f) (i : Fin d) : Continuous (pd i f) := by
  refine (pr_q d).isQuotientMap.continuous_iff.2 ?_
  have : pd i f ∘ pr = fun x => fderiv ℝ (fun x => f (pr x)) x (Pi.single i 1) := funext fun x => hasPd hf i x
  rw [this]
  exact (ContDiff.continuous_fderiv hf one_ne_zero).clm_apply continuous_const

lemma int_of_cont {d : ℕ} {f : Torus d → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- squared gradient -/
noncomputable def G {d : ℕ} (f : Torus d → ℝ) (y : Torus d) : ℝ := ∑ i, pd i f y ^ 2

lemma G_cont {d : ℕ} {f : Torus d → ℝ} (hf : IsC1 f) : Continuous (G f) :=
  continuous_finsetSum _ fun i _ => (pd_cont hf i).pow 2

lemma cs01 {F : ℝ → ℝ} (hF : Continuous F) : (∫ t in (0:ℝ)..1, F t) ^ 2 ≤ ∫ t in (0:ℝ)..1, F t ^ 2 := by
  set a := ∫ t in (0:ℝ)..1, F t with ha
  have h3 : 0 ≤ ∫ t in (0:ℝ)..1, (F t - a) ^ 2 := intervalIntegral.integral_nonneg zero_le_one fun y _ => sq_nonneg _
  have e : ∀ t, (F t - a) ^ 2 = F t ^ 2 - 2 * a * F t + a ^ 2 := fun t => by ring
  simp_rw [e] at h3
  have i1 := hF.intervalIntegrable (μ := volume) 0 1
  have i2 : IntervalIntegrable (fun t => F t ^ 2) volume 0 1 := (hF.pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (i2.sub (i1.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul, ← ha] at h3
  simp at h3; nlinarith

lemma incr {d : ℕ} {f : Torus d → ℝ} (hf : IsC1 f) (h : Fin d → ℝ) (y : Torus d) :
    (f (y + pr h) - f y) ^ 2 ≤ (∑ i, h i ^ 2) * ∫ t in (0:ℝ)..1, G f (y + pr (t • h)) := by
  obtain ⟨x, rfl⟩ := (pr_q d).surjective y
  have hl : Continuous fun t : ℝ => pr x + pr (t • h) := by
    have : Continuous fun t : ℝ => t • h := by fun_prop
    exact continuous_const.add ((pr_q d).continuous.comp this)
  have hD : Continuous fun t : ℝ => ∑ i, h i * pd i f (pr x + pr (t • h)) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((pd_cont hf i).comp hl)
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (pr x + pr (t • h))) (∑ i, h i * pd i f (pr x + pr (t • h))) t := by
    intro t
    have a1 : HasDerivAt (fun t : ℝ => x + t • h) h t := by
      have := ((hasDerivAt_id t).smul_const h).const_add x
      rw [one_smul] at this; exact this
    have a2 := ((ContDiff.differentiable hf one_ne_zero) (x + t • h)).hasFDerivAt.comp_hasDerivAt t a1
    have a3 : ∀ L : (Fin d → ℝ) →L[ℝ] ℝ, L h = ∑ i, h i * L (Pi.single i 1) := by
      intro L
      have : h = ∑ i, h i • (Pi.single i 1 : Fin d → ℝ) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [this]
      rw [map_sum]; simp
    rw [a3] at a2
    have a4 : ((fun x : Fin d → ℝ => f fun i => (x i : UnitAddCircle)) ∘ fun t : ℝ => x + t • h) =
        fun t : ℝ => f (pr x + pr (t • h)) := by funext t; rw [← pr_add]; rfl
    rw [a4] at a2
    refine a2.congr_deriv (Finset.sum_congr rfl fun i _ => ?_)
    rw [← pr_add, hasPd hf]; rfl
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => h1 t) (hD.intervalIntegrable _ _)
  have h3 : pr ((0:ℝ) • h) = 0 := by funext i; simp [pr]
  rw [one_smul, h3, add_zero] at h2
  rw [← h2, ← intervalIntegral.integral_const_mul]
  refine (cs01 hD).trans (intervalIntegral.integral_mono_on zero_le_one ((hD.pow 2).intervalIntegrable _ _)
    ((continuous_const.mul ((G_cont hf).comp hl)).intervalIntegrable _ _) fun t _ => ?_)
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma shift {d : ℕ} (F : Torus d → ℝ) (k : Torus d) : ∫ y, F (y + k) = ∫ y, F y := integral_add_right_eq_self F k

lemma incr_int {d : ℕ} {f : Torus d → ℝ} (hf : IsC1 f) (k : Torus d) :
    ∫ y, (f (y + k) - f y) ^ 2 ≤ d * ∫ y, G f y := by
  have hrep : ∀ i, ∃ t : ℝ, t ∈ Set.Ico (0:ℝ) 1 ∧ (t : UnitAddCircle) = k i := fun i => by
    obtain ⟨t, ht, h⟩ := AddCircle.coe_image_Ico_eq (1:ℝ) 0 ▸ (Set.mem_univ (k i))
    exact ⟨t, by simpa using ht, h⟩
  choose h hh hk using hrep
  have hkh : k = pr h := funext fun i => (hk i).symm
  have hsum : ∑ i, h i ^ 2 ≤ d := by
    calc ∑ i, h i ^ 2 ≤ ∑ _i : Fin d, (1:ℝ) := Finset.sum_le_sum fun i _ => by nlinarith [(hh i).1, (hh i).2]
      _ = d := by simp
  have hG0 : ∀ y, 0 ≤ G f y := fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc2 : Continuous fun q : Torus d × ℝ => G f (q.1 + pr (q.2 • h)) := by
    have : Continuous fun q : Torus d × ℝ => q.2 • h := by fun_prop
    exact (G_cont hf).comp (continuous_fst.add ((pr_q d).continuous.comp this))
  have hint : Integrable (fun q : Torus d × ℝ => G f (q.1 + pr (q.2 • h))) (volume.prod (volume.restrict (Set.Ioc (0:ℝ) 1))) := by
    obtain ⟨M, hM⟩ := (isCompact_univ (X := Torus d)).exists_bound_of_continuousOn (G_cont hf).continuousOn
    exact Integrable.of_bound hc2.aestronglyMeasurable M (Filter.Eventually.of_forall fun q => hM _ trivial)
  have hswap : ∫ y, ∫ t in (0:ℝ)..1, G f (y + pr (t • h)) = ∫ y, G f y := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    rw [integral_integral_swap hint]
    simp only [shift]
    simp
  have hc3 : Continuous fun y => ∫ t in (0:ℝ)..1, G f (y + pr (t • h)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun y t => G f (y + pr (t • h))) hc2 0 1
  have hfc := cont hf
  calc ∫ y, (f (y + k) - f y) ^ 2 ≤ ∫ y, (∑ i, h i ^ 2) * ∫ t in (0:ℝ)..1, G f (y + pr (t • h)) := by
        refine integral_mono (int_of_cont (by fun_prop)) (int_of_cont (continuous_const.mul hc3)) fun y => ?_
        rw [hkh]; exact incr hf h y
    _ = (∑ i, h i ^ 2) * ∫ y, G f y := by rw [integral_const_mul, hswap]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (integral_nonneg hG0)

/-- Poincaré inequality on the torus. -/
lemma poincare {d : ℕ} {f : Torus d → ℝ} (hf : IsC1 f) :
    2 * ∫ y, (f y - ∫ z, f z) ^ 2 ≤ d * ∫ y, G f y := by
  have hfc := cont hf
  set a := ∫ z, f z with ha
  set b := ∫ z, f z ^ 2 with hb
  have i1 := int_of_cont hfc
  have i2 : Integrable (fun y => f y ^ 2) := int_of_cont (hfc.pow 2)
  have hvar : ∫ y, (f y - a) ^ 2 = b - a ^ 2 := by
    have e : ∀ y, (f y - a) ^ 2 = f y ^ 2 - 2 * a * f y + a ^ 2 := fun y => by ring
    simp_rw [e]
    have i3 : Integrable (fun y => f y ^ 2 - 2 * a * f y) := i2.sub (i1.const_mul _)
    rw [integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _), integral_const_mul, ← ha,
      ← hb]
    simp; ring
  have hc : Continuous fun q : Torus d × Torus d => (f (q.2 + q.1) - f q.2) ^ 2 := by fun_prop
  have hI : ∀ k : Torus d, ∫ y, (f (y + k) - f y) ^ 2 = 2 * b - 2 * ∫ y, f (y + k) * f y := by
    intro k
    have e : ∀ y, (f (y + k) - f y) ^ 2 = (f (y + k) ^ 2 + f y ^ 2) - 2 * (f (y + k) * f y) := fun y => by ring
    simp_rw [e]
    rw [integral_sub (int_of_cont (by fun_prop)) (int_of_cont (by fun_prop)), integral_add (int_of_cont (by fun_prop)) i2,
      integral_const_mul, shift (fun y => f y ^ 2) k, ← hb]; ring
  have hdbl : ∫ k : Torus d, ∫ y, f (y + k) * f y = a ^ 2 := by
    have hc' : Continuous fun q : Torus d × Torus d => f (q.2 + q.1) * f q.2 := by fun_prop
    rw [integral_integral_swap (hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have : ∀ y : Torus d, ∫ k, f (y + k) * f y = a * f y := fun y => by
      rw [integral_mul_const, integral_add_left_eq_self f y]
    simp_rw [this]
    rw [integral_const_mul, ← ha]; ring
  have hc4 : Continuous fun k : Torus d => ∫ y, f (y + k) * f y := by
    have h1 := continuous_parametric_integral_of_continuous (μ := (volume : Measure (Torus d)))
      (f := fun (k y : Torus d) => f (y + k) * f y) (by unfold Function.uncurry; fun_prop) isCompact_univ
    simpa using h1
  have hle : ∫ k : Torus d, (2 * b - 2 * ∫ y, f (y + k) * f y) ≤ ∫ _k : Torus d, d * ∫ y, G f y := by
    refine integral_mono (int_of_cont (by fun_prop)) (integrable_const _) fun k => ?_
    simp only; rw [← hI k]; exact incr_int hf k
  rw [integral_sub (integrable_const _) (int_of_cont (by fun_prop)), integral_const_mul 2 (fun k : Torus d => ∫ y, f (y + k) * f y), hdbl] at hle
  simp at hle
  rw [hvar]; linarith

lemma bregman {phi : ℝ → ℝ} (hphi : ContDiffOn ℝ 2 phi (Set.Ioi 0)) (hpos : ∀ r > 0, 0 < deriv (deriv phi) r)
    {delta K : ℝ} (hd : 0 < delta) (hK : delta ≤ K) :
    ContDiffOn ℝ 1 (deriv phi) (Set.Ioi 0) ∧ ContinuousOn phi (Set.Ioi 0) ∧
    ∃ κ > 0, ∀ r ∈ Set.Icc delta K, ∀ s ∈ Set.Icc delta K,
      phi r - phi s - deriv phi s * (r - s) ≤ (deriv phi r - deriv phi s) * (r - s) ∧
      κ * (r - s) ^ 2 ≤ (deriv phi r - deriv phi s) * (r - s) := by
  have h1 : ContDiffOn ℝ 1 (deriv phi) (Set.Ioi 0) := hphi.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have h2 : ContinuousOn (deriv (deriv phi)) (Set.Ioi 0) := h1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  refine ⟨h1, hphi.continuousOn, ?_⟩
  have sub : Set.Icc delta K ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le hd hx.1
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hK) (h2.mono sub)
  refine ⟨deriv (deriv phi) x0, hpos _ (sub hx0), ?_⟩
  have d0 : ∀ x ∈ Set.Icc delta K, HasDerivAt phi (deriv phi x) x := fun x hx =>
    ((hphi.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds (sub hx))).hasDerivAt
  have d1 : ∀ x ∈ Set.Icc delta K, HasDerivAt (deriv phi) (deriv (deriv phi) x) x := fun x hx =>
    ((h1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds (sub hx))).hasDerivAt
  -- increments of `phi'` for ordered pairs
  have mono : ∀ r ∈ Set.Icc delta K, ∀ s ∈ Set.Icc delta K, r < s →
      deriv (deriv phi) x0 * (s - r) ≤ deriv phi s - deriv phi r := by
    intro r hr s hs hrs
    have hsub : Set.Icc r s ⊆ Set.Icc delta K := Set.Icc_subset_Icc hr.1 hs.2
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (deriv phi) (deriv (deriv phi)) hrs
      (fun x hx => (d1 x (hsub hx)).continuousAt.continuousWithinAt) fun x hx => d1 x (hsub (Set.Ioo_subset_Icc_self hx))
    have : deriv (deriv phi) x0 ≤ deriv (deriv phi) c := hmin (hsub (Set.Ioo_subset_Icc_self hc))
    rw [he, le_div_iff₀ (by linarith)] at this; exact this
  have hκ := hpos _ (sub hx0)
  have mono' : ∀ r ∈ Set.Icc delta K, ∀ s ∈ Set.Icc delta K, r ≤ s → deriv phi r ≤ deriv phi s := by
    intro r hr s hs hrs
    rcases hrs.eq_or_lt with h | h
    · rw [h]
    · have := mono r hr s hs h; nlinarith [mul_pos hκ (sub_pos.2 h)]
  intro r hr s hs
  rcases lt_trichotomy r s with h | h | h
  · have hsub : Set.Icc r s ⊆ Set.Icc delta K := Set.Icc_subset_Icc hr.1 hs.2
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope phi (deriv phi) h
      (fun x hx => (d0 x (hsub hx)).continuousAt.continuousWithinAt) fun x hx => d0 x (hsub (Set.Ioo_subset_Icc_self hx))
    have h3 := mono' r hr c (hsub (Set.Ioo_subset_Icc_self hc)) hc.1.le
    rw [eq_div_iff (by linarith)] at he
    have h4 := mono r hr s hs h
    constructor <;> nlinarith
  · subst h; simp
  · have hsub : Set.Icc s r ⊆ Set.Icc delta K := Set.Icc_subset_Icc hs.1 hr.2
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope phi (deriv phi) h
      (fun x hx => (d0 x (hsub hx)).continuousAt.continuousWithinAt) fun x hx => d0 x (hsub (Set.Ioo_subset_Icc_self hx))
    have h3 := mono' c (hsub (Set.Ioo_subset_Icc_self hc)) r hr hc.2.le
    rw [eq_div_iff (by linarith)] at he
    have h4 := mono s hs r hr h
    constructor <;> nlinarith

lemma pd_sub {d : ℕ} {f g : Torus d → ℝ} (hf : IsC1 f) (hg : IsC1 g) (i : Fin d) (y : Torus d) :
    pd i (fun z => f z - g z) y = pd i f y - pd i g y := by
  obtain ⟨x, rfl⟩ := (pr_q d).surjective y
  have hfg : IsC1 (fun z => f z - g z) := ContDiff.sub hf hg
  rw [hasPd hfg, hasPd hf, hasPd hg]
  have hf' : DifferentiableAt ℝ (fun x => f (pr x)) x := (ContDiff.differentiable hf one_ne_zero) x
  have hg' : DifferentiableAt ℝ (fun x => g (pr x)) x := (ContDiff.differentiable hg one_ne_zero) x
  rw [fderiv_fun_sub hf' hg']; rfl

end SwarmTorus

open SwarmTorus MeasureTheory OMA.S_arxiv_2204_01306_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2204_01306_c2.main := by
  intro d phi hphi hpos delta K hd hK
  obtain ⟨h1, h0, κ, hκ, hB⟩ := bregman hphi hpos hd hK
  refine ⟨2 * κ * delta / (d + 1), by positivity, fun rho mu hr hm => ?_⟩
  obtain ⟨r1, r2, r3⟩ := hr
  obtain ⟨m1, m2, m3⟩ := hm
  have pos : ∀ {x : ℝ}, x ∈ Set.Icc delta K → x ∈ Set.Ioi (0:ℝ) := fun hx => lt_of_lt_of_le hd hx.1
  have c1 : IsC1 fun z => deriv phi (rho z) := h1.comp_contDiff r1 fun x => pos (r2 _)
  have c2 : IsC1 fun z => deriv phi (mu z) := h1.comp_contDiff m1 fun x => pos (m2 _)
  have cr := cont r1
  have cm := cont m1
  have cw1 := cont c1
  have cw2 := cont c2
  have cp1 : Continuous fun z => phi (rho z) := h0.comp_continuous cr fun x => pos (r2 _)
  have cp2 : Continuous fun z => phi (mu z) := h0.comp_continuous cm fun x => pos (m2 _)
  let w : Torus d → ℝ := fun z => deriv phi (rho z) - deriv phi (mu z)
  have hw : IsC1 w := ContDiff.sub c1 c2
  have cw := cont hw
  set a := ∫ z, w z with ha
  set P := ∫ y, w y * (rho y - mu y) with hP
  have iP : Integrable fun y => w y * (rho y - mu y) := int_of_cont (by fun_prop)
  have s1 : ∫ y, (phi (rho y) - phi (mu y) - deriv phi (mu y) * (rho y - mu y)) ≤ P :=
    integral_mono (int_of_cont ((cp1.sub cp2).sub (cw2.mul (cr.sub cm)))) iP fun y => (hB _ (r2 y) _ (m2 y)).1
  have s2 : P = ∫ y, (w y - a) * (rho y - mu y) := by
    have e : ∀ y, (w y - a) * (rho y - mu y) = w y * (rho y - mu y) - a * (rho y - mu y) := fun y => by ring
    simp_rw [e]
    rw [integral_sub iP (int_of_cont (by fun_prop)), integral_const_mul, integral_sub (int_of_cont cr) (int_of_cont cm), r3, m3]
    simp [hP]
  have s3 : P ≤ 1 / (2 * κ) * (∫ y, (w y - a) ^ 2) + 1 / 2 * P := by
    conv_lhs => rw [s2]
    rw [hP, ← integral_const_mul, ← integral_const_mul, ← integral_add (int_of_cont (by fun_prop)) (iP.const_mul _)]
    refine integral_mono (int_of_cont (by fun_prop)) ((int_of_cont (by fun_prop)).add (iP.const_mul _)) fun y => ?_
    have h3 := (hB _ (r2 y) _ (m2 y)).2
    have h4 : 1 / (2 * κ) * (w y - a) ^ 2 + κ / 2 * (rho y - mu y) ^ 2 - (w y - a) * (rho y - mu y) =
        1 / (2 * κ) * ((w y - a) - κ * (rho y - mu y)) ^ 2 := by field_simp; ring
    have h5 : 0 ≤ 1 / (2 * κ) * ((w y - a) - κ * (rho y - mu y)) ^ 2 := by positivity
    simp only [w] at h3 h4 h5 ⊢
    nlinarith
  have s4 := poincare hw
  have hG0 : ∀ y, 0 ≤ G w y := fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  have s5 : delta * ∫ y, G w y ≤ ∫ y, G w y * rho y := by
    rw [← integral_const_mul]
    refine integral_mono (int_of_cont (continuous_const.mul (G_cont hw))) (int_of_cont ((G_cont hw).mul cr)) fun y => ?_
    have := mul_le_mul_of_nonneg_left (r2 y).1 (hG0 y); simp only; linarith
  have s6 : ∫ y, (∑ i, (pd i (fun z => deriv phi (rho z)) y - pd i (fun z => deriv phi (mu z)) y) ^ 2) * rho y =
      ∫ y, G w y * rho y := by
    congr 1; funext y; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [← pd_sub c1 c2]
  rw [s6]
  refine le_trans ?_ s5
  have hJ : 0 ≤ ∫ y, G w y := integral_nonneg hG0
  rw [← ha] at s4
  have s7 : κ * P ≤ ∫ y, (w y - a) ^ 2 := by
    have : 1 / (2 * κ) * (∫ y, (w y - a) ^ 2) = (∫ y, (w y - a) ^ 2) / κ / 2 := by field_simp
    rw [this] at s3
    have h6 : P ≤ (∫ y, (w y - a) ^ 2) / κ := by linarith
    rw [le_div_iff₀ hκ] at h6; linarith
  have hd1 : (0:ℝ) < d + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hd1]
  calc 2 * κ * delta * _ ≤ 2 * κ * delta * P := mul_le_mul_of_nonneg_left s1 (by positivity)
    _ = delta * (2 * (κ * P)) := by ring
    _ ≤ delta * (d * ∫ y, G w y) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    _ ≤ _ := by nlinarith [mul_nonneg hd.le hJ]
