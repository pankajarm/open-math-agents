import OMAStatements.S_arxiv_2605_16906_c2
import Mathlib

namespace W2Surv
open MeasureTheory ProbabilityTheory OMA.S_arxiv_2605_16906_c2

section tensor
variable {E : Type} [MeasurableSpace E]

theorem bi {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)

theorem mcons (n : ℕ) : Measurable fun p : E × (Fin n → E) => (Fin.cons p.1 p.2 : Fin (n + 1) → E) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

theorem fub (P : Measure E) [IsProbabilityMeasure P] (n : ℕ) (F : (Fin (n + 1) → E) → ℝ) (hF : Measurable F)
    (h0 : ∀ x, 0 ≤ F x) (h1 : ∀ x, F x ≤ 1) :
    ∫ x, F x ∂(Measure.pi fun _ : Fin (n + 1) => P) =
      ∫ a, ∫ y, F (Fin.cons a y) ∂(Measure.pi fun _ : Fin n => P) ∂P := by
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) 0).symm
  rw [← mp.integral_comp (MeasurableEquiv.measurableEmbedding _) F]
  have e : ∀ p : E × (Fin n → E), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0).symm p =
      Fin.cons p.1 p.2 := by
    intro p
    rw [MeasurableEquiv.symm_apply_eq]; rfl
  simp_rw [e]
  exact integral_prod (fun p : E × (Fin n → E) => F (Fin.cons p.1 p.2))
    (bi _ (hF.comp (mcons n)) (fun _ => h0 _) (fun _ => h1 _))

theorem inner_meas (P : Measure E) [IsProbabilityMeasure P] (n : ℕ) (F : (Fin (n + 1) → E) → ℝ) (hF : Measurable F) :
    Measurable fun a => ∫ y, F (Fin.cons a y) ∂(Measure.pi fun _ : Fin n => P) :=
  (StronglyMeasurable.integral_prod_right (ν := Measure.pi fun _ : Fin n => P)
    (f := fun (a : E) (y : Fin n → E) => F (Fin.cons a y)) (hF.comp (mcons n)).stronglyMeasurable).measurable

theorem int_le_one {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) : ∫ x, f x ∂P ≤ 1 := by
  have := integral_mono (bi P hf h0 h1) (integrable_const (1 : ℝ)) h1
  simpa using this

/-- Second moment comparison passes to product measures. -/
theorem chi_tensor (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ g : E → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
      (∫ x, g x ∂Q) ^ 2 ≤ M * ∫ x, g x ^ 2 ∂P) (n : ℕ) :
    ∀ F : (Fin n → E) → ℝ, Measurable F → (∀ x, 0 ≤ F x) → (∀ x, F x ≤ 1) →
      (∫ x, F x ∂(Measure.pi fun _ => Q)) ^ 2 ≤ M ^ n * ∫ x, F x ^ 2 ∂(Measure.pi fun _ => P) := by
  induction n with
  | zero =>
    intro F _ _ _
    have : F = fun _ => F Fin.elim0 := funext fun x => congrArg F (Subsingleton.elim _ _)
    rw [this]; simp
  | succ n ih =>
    intro F hF h0 h1
    have hc : ∀ a, Measurable fun y : Fin n → E => F (Fin.cons a y) := fun a =>
      hF.comp ((mcons n).comp measurable_prodMk_left)
    have hF2 : Measurable fun x => F x ^ 2 := hF.pow_const 2
    rw [fub Q n F hF h0 h1, fub P n (fun x => F x ^ 2) hF2 (fun x => sq_nonneg _)
      (fun x => pow_le_one₀ (h0 x) (h1 x))]
    have g0 : ∀ a, 0 ≤ ∫ y, F (Fin.cons a y) ∂(Measure.pi fun _ : Fin n => Q) := fun a =>
      integral_nonneg fun _ => h0 _
    have g1 : ∀ a, ∫ y, F (Fin.cons a y) ∂(Measure.pi fun _ : Fin n => Q) ≤ 1 := fun a =>
      int_le_one _ (hc a) (fun _ => h0 _) (fun _ => h1 _)
    refine (h _ (inner_meas Q n F hF) g0 g1).trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM
    rw [← integral_const_mul]
    refine integral_mono (bi _ ((inner_meas Q n F hF).pow_const 2) (fun _ => sq_nonneg _)
      (fun a => pow_le_one₀ (g0 a) (g1 a))) ((bi _ (inner_meas P n _ hF2)
        (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun a => int_le_one _ ((hc a).pow_const 2)
          (fun _ => sq_nonneg _) (fun _ => pow_le_one₀ (h0 _) (h1 _)))).const_mul _) fun a => ?_
    exact ih _ (hc a) (fun _ => h0 _) (fun _ => h1 _)

/-- Change of measure for private functions. -/
theorem dp_tensor (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (K ε : ℝ) (hK : 0 ≤ K)
    (h : ∀ g : E → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) → (∀ x y, g x ≤ Real.exp ε * g y) →
      ∫ x, g x ∂Q ≤ K * ∫ x, g x ∂P) (n : ℕ) :
    ∀ F : (Fin n → E) → ℝ, Measurable F → (∀ x, 0 ≤ F x) → (∀ x, F x ≤ 1) →
      (∀ x i v, F (Function.update x i v) ≤ Real.exp ε * F x) →
      ∫ x, F x ∂(Measure.pi fun _ => Q) ≤ K ^ n * ∫ x, F x ∂(Measure.pi fun _ => P) := by
  induction n with
  | zero =>
    intro F _ _ _ _
    have : F = fun _ => F Fin.elim0 := funext fun x => congrArg F (Subsingleton.elim _ _)
    rw [this]; simp
  | succ n ih =>
    intro F hF h0 h1 hd
    have hc : ∀ a, Measurable fun y : Fin n → E => F (Fin.cons a y) := fun a =>
      hF.comp ((mcons n).comp measurable_prodMk_left)
    rw [fub Q n F hF h0 h1, fub P n F hF h0 h1]
    have g0 : ∀ a, 0 ≤ ∫ y, F (Fin.cons a y) ∂(Measure.pi fun _ : Fin n => P) := fun a =>
      integral_nonneg fun _ => h0 _
    have g1 : ∀ a, ∫ y, F (Fin.cons a y) ∂(Measure.pi fun _ : Fin n => P) ≤ 1 := fun a =>
      int_le_one _ (hc a) (fun _ => h0 _) (fun _ => h1 _)
    have s1 : ∫ a, ∫ y, F (Fin.cons a y) ∂(Measure.pi fun _ : Fin n => Q) ∂Q ≤
        ∫ a, K ^ n * ∫ y, F (Fin.cons a y) ∂(Measure.pi fun _ : Fin n => P) ∂Q := by
      refine integral_mono (bi _ (inner_meas Q n F hF) (fun _ => integral_nonneg fun _ => h0 _)
        (fun a => int_le_one _ (hc a) (fun _ => h0 _) (fun _ => h1 _)))
        ((bi _ (inner_meas P n F hF) g0 g1).const_mul _) fun a => ?_
      refine ih _ (hc a) (fun _ => h0 _) (fun _ => h1 _) fun x i v => ?_
      have := hd (Fin.cons a x) i.succ v
      rwa [← Fin.cons_update] at this
    refine s1.trans ?_
    rw [integral_const_mul, pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK n)
    refine h _ (inner_meas P n F hF) g0 g1 fun a b => ?_
    rw [← integral_const_mul]
    refine integral_mono (bi _ (hc a) (fun _ => h0 _) (fun _ => h1 _))
      ((bi _ (hc b) (fun _ => h0 _) (fun _ => h1 _)).const_mul _) fun y => ?_
    have := hd (Fin.cons b y) 0 a
    rwa [Fin.update_cons_zero] at this

end tensor

instance pexp (r : ℝ) [hr : Fact (0 < r)] : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr.out

theorem mrec : Measurable fun t : ℝ => (min t 1, decide (t ≤ 1)) := by
  refine (measurable_id.min measurable_const).prodMk ?_
  refine measurable_to_bool ?_
  convert (measurableSet_Iic : MeasurableSet (Set.Iic (1 : ℝ))) using 1
  ext t; simp

instance prec (r : ℝ) [hr : Fact (0 < r)] : IsProbabilityMeasure (recordLaw r) :=
  Measure.isProbabilityMeasure_map mrec.aemeasurable

theorem pdf (r x : ℝ) : exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  rw [exponentialPDFReal, gammaPDFReal]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]

theorem pdf0 {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 ≤ exponentialPDFReal r x := by
  rw [pdf]; split_ifs <;> positivity

theorem expd (r : ℝ) : expMeasure r = volume.withDensity fun x => ENNReal.ofReal (exponentialPDFReal r x) := rfl

theorem int_exp {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) :
    ∫ x, g x ∂(expMeasure r) = ∫ x, exponentialPDFReal r x * g x := by
  rw [expd, integral_withDensity_eq_integral_toReal_smul (measurable_exponentialPDFReal r).ennreal_ofReal
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (pdf0 hr x)]

theorem intble_exp {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1) :
    Integrable fun x => exponentialPDFReal r x * g x := by
  have : Fact (0 < r) := ⟨hr⟩
  have := bi (expMeasure r) hg h0 h1
  rw [expd, integrable_withDensity_iff_integrable_smul' (measurable_exponentialPDFReal r).ennreal_ofReal
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)] at this
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (pdf0 hr x)]

theorem chi_exp {θ : ℝ} (hθ : 0 < θ) (g : ℝ → ℝ) (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1) :
    (∫ x, g x ∂(expMeasure (1 + θ))) ^ 2 ≤ (1 + θ ^ 2) * ∫ x, g x ^ 2 ∂(expMeasure 1) := by
  have hr : 0 < 1 + θ := by linarith
  have hr2 : 0 < 1 + 2 * θ := by linarith
  have f2 : Fact (0 < 1 + 2 * θ) := ⟨hr2⟩
  have g20 : ∀ x, 0 ≤ g x ^ 2 := fun _ => sq_nonneg _
  have g21 : ∀ x, g x ^ 2 ≤ 1 := fun x => pow_le_one₀ (h0 x) (h1 x)
  set I := ∫ x, g x ∂(expMeasure (1 + θ)) with hI
  set A := ∫ x, g x ^ 2 ∂(expMeasure 1) with hA
  have I0 : 0 ≤ I := integral_nonneg h0
  have A0 : 0 ≤ A := integral_nonneg g20
  set M := (1 + θ) ^ 2 / (1 + 2 * θ) with hM
  have M0 : 0 < M := by positivity
  have M1 : M ≤ 1 + θ ^ 2 := by
    rw [hM, div_le_iff₀ hr2]; nlinarith [pow_pos hθ 3]
  have key : ∀ s : ℝ, 0 < s → I ≤ s / 2 * A + 1 / (2 * s) * M := by
    intro s hs
    have one : ∫ x, exponentialPDFReal (1 + 2 * θ) x * 1 = 1 := by
      rw [← int_exp hr2 (fun _ => 1)]; simp
    have i3 := intble_exp hr2 (fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
    have i2 := intble_exp one_pos (fun x => g x ^ 2) (hg.pow_const 2) g20 g21
    have : I ≤ ∫ x, (s / 2 * (exponentialPDFReal 1 x * g x ^ 2) +
        1 / (2 * s) * M * (exponentialPDFReal (1 + 2 * θ) x * 1)) := by
      rw [hI, int_exp hr]
      refine integral_mono (intble_exp hr g hg h0 h1) ((i2.const_mul _).add (i3.const_mul _)) fun x => ?_
      simp only [pdf]
      split_ifs with hx
      · set u := Real.exp (-(1 * x))
        set v := Real.exp (-((1 + θ) * x))
        have hu : 0 < u := Real.exp_pos _
        have hw : Real.exp (-((1 + 2 * θ) * x)) = v ^ 2 / u := by
          rw [eq_div_iff hu.ne', ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [hw, hM]
        have e : s / 2 * (1 * u * g x ^ 2) + 1 / (2 * s) * ((1 + θ) ^ 2 / (1 + 2 * θ)) *
            ((1 + 2 * θ) * (v ^ 2 / u) * 1) - (1 + θ) * v * g x =
            (s * u * g x - (1 + θ) * v) ^ 2 / (2 * s * u) := by
          field_simp; ring
        have : 0 ≤ (s * u * g x - (1 + θ) * v) ^ 2 / (2 * s * u) := by positivity
        linarith
      · simp
    rw [integral_add (i2.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul, one, mul_one,
      ← int_exp one_pos (fun x => g x ^ 2)] at this
    exact this
  have fin : I ^ 2 ≤ M * A := by
    rcases I0.eq_or_lt with h | h
    · rw [← h, zero_pow two_ne_zero]; positivity
    · have := key (M / I) (by positivity)
      have e : 1 / (2 * (M / I)) * M = I / 2 := by field_simp
      rw [e] at this
      have h2 : I / 2 * (2 * I) ≤ M / I / 2 * A * (2 * I) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have e2 : M / I / 2 * A * (2 * I) = M * A := by field_simp
      rw [e2] at h2; nlinarith
  exact fin.trans (mul_le_mul_of_nonneg_right M1 A0)

theorem int_rec {r : ℝ} (g : ℝ × Bool → ℝ) (hg : Measurable g) :
    ∫ x, g x ∂(recordLaw r) = ∫ t, g (min t 1, decide (t ≤ 1)) ∂(expMeasure r) :=
  integral_map mrec.aemeasurable hg.aestronglyMeasurable

theorem dp_exp {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (g : ℝ → ℝ) (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x)
    (h1 : ∀ x, g x ≤ 1) (hd : ∀ x y, g x ≤ Real.exp ε * g y) :
    ∫ x, g x ∂(expMeasure (1 + θ)) ≤ Real.exp (θ * ε) * ∫ x, g x ∂(expMeasure 1) := by
  have hr : 0 < 1 + θ := by linarith
  have f1 : Fact (0 < 1 + θ) := ⟨hr⟩
  have f2 : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set m := ∫ x, g x ∂(expMeasure (1 + θ)) with hm
  set a := ∫ x, g x ∂(expMeasure 1) with ha
  have m0 : 0 ≤ m := integral_nonneg h0
  set c := Real.exp (-ε) with hc
  have c0 : 0 < c := Real.exp_pos _
  have low : ∀ y, c * m ≤ g y := by
    intro y
    have : m ≤ ∫ _, Real.exp ε * g y ∂(expMeasure (1 + θ)) :=
      integral_mono (bi _ hg h0 h1) (integrable_const _) fun x => hd x y
    rw [integral_const] at this
    simp only [probReal_univ, one_smul] at this
    calc c * m ≤ c * (Real.exp ε * g y) := mul_le_mul_of_nonneg_left this c0.le
      _ = g y := by rw [← mul_assoc, hc, ← Real.exp_add]; simp
  have c1 : c ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have m1 : m ≤ 1 := int_le_one _ hg h0 h1
  have cm1 : 0 ≤ c * m := by positivity
  have comp : ∫ x, (g x - c * m) ∂(expMeasure (1 + θ)) ≤ (1 + θ) * ∫ x, (g x - c * m) ∂(expMeasure 1) := by
    have gg0 : ∀ x, 0 ≤ g x - c * m := fun x => by linarith [low x]
    have gg1 : ∀ x, g x - c * m ≤ 1 := fun x => by linarith [h1 x]
    rw [int_exp hr, int_exp one_pos, ← integral_const_mul (1 + θ)]
    refine integral_mono (intble_exp hr _ (hg.sub_const _) gg0 gg1)
      ((intble_exp one_pos _ (hg.sub_const _) gg0 gg1).const_mul _) fun x => ?_
    simp only
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (gg0 x)
    rw [pdf, pdf]
    split_ifs with hx
    · rw [one_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hr.le
      nlinarith
    · simp
  rw [integral_sub (bi _ hg h0 h1) (integrable_const _), integral_sub (bi _ hg h0 h1) (integrable_const _),
    integral_const, integral_const] at comp
  simp only [probReal_univ, one_smul] at comp
  rw [← hm, ← ha] at comp
  -- `m (1 + θ c) ≤ (1 + θ) a`
  have h3 : m * (1 + θ * c) ≤ (1 + θ) * a := by linarith
  have h4 : (1 + θ) ≤ Real.exp (θ * ε) * (1 + θ * c) := by
    have e1 := Real.add_one_le_exp (θ * ε)
    have e2 := Real.add_one_le_exp (-ε)
    have e3 : 1 + θ * ε ≤ Real.exp (θ * ε) := by linarith
    have conv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-ε))
      (show 0 ≤ 1 / (1 + θ) by positivity) (show 0 ≤ θ / (1 + θ) by positivity) (by field_simp)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at conv
    have h5 : Real.exp (-(θ * ε)) ≤ Real.exp (θ / (1 + θ) * -ε) := by
      refine Real.exp_le_exp.mpr ?_
      have : θ / (1 + θ) ≤ θ := div_le_self hθ.le (by linarith)
      nlinarith
    have h6 := h5.trans conv
    rw [← hc] at h6
    have h7 : (1 + θ) * Real.exp (-(θ * ε)) ≤ 1 + θ * c := by
      have := mul_le_mul_of_nonneg_left h6 hr.le
      have e : (1 + θ) * (1 / (1 + θ) + θ / (1 + θ) * c) = 1 + θ * c := by field_simp
      rwa [e] at this
    have h8 := mul_le_mul_of_nonneg_left h7 (Real.exp_pos (θ * ε)).le
    have e : Real.exp (θ * ε) * ((1 + θ) * Real.exp (-(θ * ε))) = 1 + θ := by
      rw [mul_left_comm, ← Real.exp_add]; simp
    rwa [e] at h8
  have a0 : 0 ≤ a := integral_nonneg h0
  have h9 : m * (1 + θ * c) ≤ Real.exp (θ * ε) * a * (1 + θ * c) := by
    calc _ ≤ _ := h3
      _ ≤ Real.exp (θ * ε) * (1 + θ * c) * a := mul_le_mul_of_nonneg_right h4 a0
      _ = _ := by ring
  exact le_of_mul_le_mul_right h9 (by positivity)

/-- The probability of an observed event. -/
noncomputable def ev (z : ℝ × Bool) : ℝ := if z.2 then 1 else 0

theorem mev : Measurable ev := by
  unfold ev
  exact Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_const measurable_const

theorem ev0 (z) : 0 ≤ ev z := by unfold ev; split_ifs <;> norm_num
theorem ev1 (z) : ev z ≤ 1 := by unfold ev; split_ifs <;> norm_num

theorem int_ev {r : ℝ} (hr : 0 < r) : ∫ z, ev z ∂(recordLaw r) = 1 - Real.exp (-r) := by
  have : Fact (0 < r) := ⟨hr⟩
  rw [int_rec _ mev]
  have e : (fun t : ℝ => ev (min t 1, decide (t ≤ 1))) = Set.indicator (Set.Iic 1) (fun _ => (1 : ℝ)) := by
    ext t; simp [ev, Set.indicator_apply]
  rw [e, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one, ← cdf_eq_real,
    cdf_expMeasure_eq hr]
  simp

noncomputable def S {n : ℕ} (x : Fin n → ℝ × Bool) : ℝ := ∑ i, ev (x i)

theorem mS {n : ℕ} : Measurable (S (n := n)) :=
  Finset.measurable_sum _ fun i _ => mev.comp (measurable_pi_apply i)

theorem second {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Integrable (fun x => (S x - (n : ℝ) * (1 - Real.exp (-r))) ^ 2) (dataLaw n r) ∧
    ∫ x, (S x - n * (1 - Real.exp (-r))) ^ 2 ∂(dataLaw n r) ≤ (n : ℝ) / 4 := by
  have f : Fact (0 < r) := ⟨hr⟩
  have pr : IsProbabilityMeasure (dataLaw n r) := by unfold dataLaw; infer_instance
  have hL : ∀ _ : Fin n, MemLp ev 2 (recordLaw r) := fun _ =>
    MemLp.of_bound mev.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (ev0 x)]; exact ev1 x)
  have hm : ∫ x, S x ∂(dataLaw n r) = n * (1 - Real.exp (-r)) := by
    unfold S dataLaw
    rw [integral_finset_sum]
    · have : ∀ i : Fin n, ∫ x : Fin n → ℝ × Bool, ev (x i) ∂(Measure.pi fun _ => recordLaw r) =
          1 - Real.exp (-r) := fun i => by
        rw [← int_ev hr]
        have mp := measurePreserving_eval (fun _ : Fin n => recordLaw r) i
        rw [← mp.map_eq, integral_map (measurable_pi_apply i).aemeasurable mev.aestronglyMeasurable]
        rw [mp.map_eq]
      simp [this]; ring
    · exact fun i _ => bi _ (mev.comp (measurable_pi_apply i)) (fun _ => ev0 _) (fun _ => ev1 _)
  have v := variance_sum_pi (μ := fun _ : Fin n => recordLaw r) (X := fun _ => ev) hL
  have hS : (∑ i : Fin n, fun ω : Fin n → ℝ × Bool => ev (ω i)) = S := by
    ext x; simp [S]
  rw [hS, variance_eq_integral mS.aemeasurable] at v
  change ∫ x, (S x - ∫ y, S y ∂(dataLaw n r)) ^ 2 ∂(dataLaw n r) = _ at v
  rw [hm] at v
  have b : ∀ x : Fin n → ℝ × Bool, 0 ≤ S x ∧ S x ≤ n := fun x =>
    ⟨Finset.sum_nonneg fun _ _ => ev0 _, by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => ev1 (x i)
      simpa [S] using this⟩
  constructor
  · refine Integrable.of_bound ((mS.sub_const _).pow_const 2).aestronglyMeasurable ((n : ℝ) ^ 2)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have := b x
    have p0 : 0 ≤ 1 - Real.exp (-r) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have p1 : 1 - Real.exp (-r) ≤ 1 := by linarith [Real.exp_pos (-r)]
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine sq_le_sq' ?_ ?_ <;> nlinarith [mul_nonneg n0 p0, mul_le_mul_of_nonneg_left p1 n0]
  · refine v.le.trans ?_
    have : ∀ i : Fin n, Var[ev; recordLaw r] ≤ 1 / 4 := fun _ => by
      refine (variance_le_sq_of_bounded (a := 0) (b := 1)
        (Filter.Eventually.of_forall fun x => ⟨ev0 x, ev1 x⟩) mev.aemeasurable).trans ?_
      norm_num
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    simp; linarith

noncomputable def lg (u : ℝ) : ℝ := (1 + Real.exp (-u))⁻¹

theorem lg0 (u : ℝ) : 0 ≤ lg u := by unfold lg; positivity
theorem lg1 (u : ℝ) : 1 - lg u = lg (-u) := by
  have := Real.exp_pos u
  unfold lg; rw [neg_neg, Real.exp_neg]; field_simp; ring
theorem lgle (u : ℝ) : lg u ≤ 1 := by linarith [lg0 (-u), lg1 u]
theorem lgexp (u : ℝ) : lg u ≤ Real.exp u := by
  unfold lg
  rw [inv_le_comm₀ (by positivity) (Real.exp_pos _), ← Real.exp_neg]; linarith
theorem lglip {u v ε : ℝ} (hε : 0 < ε) (h : u - v ≤ ε) : lg u ≤ Real.exp ε * lg v := by
  unfold lg
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε.le
  have h2 : Real.exp (-v) ≤ Real.exp (-u) * Real.exp ε := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  nlinarith
theorem mlg : Measurable lg := by unfold lg; fun_prop

theorem S_up {n : ℕ} (x : Fin n → ℝ × Bool) (i v) : |S (Function.update x i v) - S x| ≤ 1 := by
  have : S (Function.update x i v) - S x = ev v - ev (x i) := by
    unfold S
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ (fun j => ev (x j)) (Finset.mem_univ i)]
    rw [Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
    simp; ring
  rw [this, abs_le]
  constructor <;> linarith [ev0 v, ev1 v, ev0 (x i), ev1 (x i)]

/-- Error of the logistic test when the centre `c` is at distance `2 d` from the threshold. -/
theorem err {r : ℝ} (hr : 0 < r) (n : ℕ) (ε d σ t : ℝ) (hε : 0 < ε) (hd : 0 < d) (hσ : σ = 1 ∨ σ = -1)
    (ht : σ * (n * (1 - Real.exp (-r)) - t) = - (2 * d)) :
    ∫ x : Fin n → ℝ × Bool, lg (σ * (ε * (S x - t))) ∂(dataLaw n r) ≤ n / 4 / d ^ 2 + Real.exp (-(ε * d)) := by
  have f : Fact (0 < r) := ⟨hr⟩
  have pr : IsProbabilityMeasure (dataLaw n r) := by unfold dataLaw; infer_instance
  obtain ⟨i1, i2⟩ := second hr n
  have ml : Measurable fun x : Fin n → ℝ × Bool => lg (σ * (ε * (S x - t))) :=
    mlg.comp (((mS.sub_const t).const_mul ε).const_mul σ)
  have : ∫ x : Fin n → ℝ × Bool, lg (σ * (ε * (S x - t))) ∂(dataLaw n r) ≤
      ∫ x, ((S x - n * (1 - Real.exp (-r))) ^ 2 * (d ^ 2)⁻¹ + Real.exp (-(ε * d))) ∂(dataLaw n r) := by
    refine integral_mono (bi _ ml (fun _ => lg0 _) (fun _ => lgle _))
      ((i1.mul_const _).add (integrable_const _)) fun x => ?_
    simp only
    generalize n * (1 - Real.exp (-r)) = c at ht ⊢
    by_cases h : d ≤ σ * (S x - c)
    · have h2 : d ^ 2 ≤ (S x - c) ^ 2 := by
        have : (S x - c) ^ 2 = (σ * (S x - c)) ^ 2 := by rcases hσ with rfl | rfl <;> ring
        rw [this]; exact pow_le_pow_left₀ hd.le h 2
      have h3 : 1 ≤ (S x - c) ^ 2 * (d ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
      linarith [lgle (σ * (ε * (S x - t))), Real.exp_pos (-(ε * d))]
    · push Not at h
      have h2 : σ * (ε * (S x - t)) ≤ -(ε * d) := by
        have : σ * (S x - t) ≤ -d := by linarith
        nlinarith
      have h3 := (lgexp _).trans (Real.exp_le_exp.mpr h2)
      have : 0 ≤ (S x - c) ^ 2 * (d ^ 2)⁻¹ := by positivity
      linarith
  refine this.trans ?_
  rw [integral_add (i1.mul_const _) (integrable_const _), integral_mul_const, integral_const]
  simp only [probReal_univ, one_smul]
  rw [div_eq_mul_inv _ (d ^ 2)]
  have : 0 ≤ (d ^ 2)⁻¹ := by positivity
  linarith [mul_le_mul_of_nonneg_right i2 this]

theorem upper (n : ℕ) (θ ε : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hε : 0 < ε) (h1 : 3000 ≤ n * θ ^ 2)
    (h2 : 3000 ≤ n * θ * ε) : Testable n θ ε := by
  set p := 1 - Real.exp (-(1 : ℝ)) with hp
  set q := 1 - Real.exp (-(1 + θ)) with hq
  have n0 : (0 : ℝ) < n := by
    rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).eq_or_lt with h | h
    · rw [← h] at h1; norm_num at h1
    · exact h
  have gap : θ / 6 ≤ q - p := by
    have e : q - p = Real.exp (-1) * (1 - Real.exp (-θ)) := by
      rw [hp, hq, mul_sub, ← Real.exp_add]; ring_nf
    have a : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
    have b : θ / 2 ≤ 1 - Real.exp (-θ) := by
      have h := Real.add_one_le_exp θ
      have : Real.exp (-θ) ≤ 1 / (1 + θ) := by
        rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
      have h3 : θ / 2 ≤ 1 - 1 / (1 + θ) := by
        rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]; nlinarith
      linarith
    rw [e]
    calc θ / 6 = 1 / 3 * (θ / 2) := by ring
      _ ≤ _ := mul_le_mul a b (by linarith) (Real.exp_pos _).le
  set d := n * (q - p) / 4 with hd
  have d1 : n * θ / 24 ≤ d := by rw [hd]; nlinarith
  have d0 : 0 < d := lt_of_lt_of_le (by positivity) d1
  have small : (n : ℝ) / 4 / d ^ 2 + Real.exp (-(ε * d)) ≤ 1 / 10 := by
    have a : (n : ℝ) / 4 / d ^ 2 ≤ 6 / 125 := by
      rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (by positivity) d1 2
      nlinarith
    have b : Real.exp (-(ε * d)) ≤ 1 / 100 := by
      have h := Real.add_one_le_exp (ε * d)
      have : 125 ≤ ε * d := by nlinarith
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  set t := n * (p + q) / 2 with ht
  refine ⟨fun x => lg (ε * (S x - t)), ⟨mlg.comp ((mS.sub_const t).const_mul ε), fun _ => lg0 _, fun _ => lgle _,
    fun x i v => lglip hε ?_, fun x i v => ?_⟩, ?_, ?_⟩
  · have := (abs_le.mp (S_up x i v)).2; nlinarith
  · rw [lg1, lg1]; refine lglip hε ?_
    have := (abs_le.mp (S_up x i v)).1; nlinarith
  · have := err one_pos n ε d 1 t hε d0 (Or.inl rfl) (by rw [← hp, hd, ht]; ring)
    simp only [one_mul] at this
    exact this.trans small
  · have := err (show 0 < 1 + θ by linarith) n ε d (-1) t hε d0 (Or.inr rfl) (by rw [← hq, hd, ht]; ring)
    simp only [neg_one_mul] at this
    simp_rw [lg1]
    exact this.trans small

theorem lower (n : ℕ) (θ ε : ℝ) (hθ : 0 < θ) (hε : 0 < ε) (h : Testable n θ ε) :
    2 ≤ n * θ ^ 2 ∧ 2 ≤ n * θ * ε := by
  have f1 : Fact (0 < 1 + θ) := ⟨by linarith⟩
  have f2 : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨φ, hφ, a, b⟩ := h
  have pr1 : IsProbabilityMeasure (dataLaw n 1) := by unfold dataLaw; infer_instance
  have pr2 : IsProbabilityMeasure (dataLaw n (1 + θ)) := by unfold dataLaw; infer_instance
  rw [integral_sub (integrable_const _) (bi _ hφ.measurable hφ.nonneg hφ.le_one), integral_const] at b
  simp only [probReal_univ, one_smul] at b
  have b' : 9 / 10 ≤ ∫ x, φ x ∂(dataLaw n (1 + θ)) := by linarith
  have e2 : Real.exp 2 < 8 := by
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  constructor
  · have := chi_tensor (recordLaw 1) (recordLaw (1 + θ)) (1 + θ ^ 2) (by positivity)
      (fun g hg h0 h1 => by
        rw [int_rec g hg, int_rec (fun x => g x ^ 2) (hg.pow_const 2)]
        exact chi_exp hθ _ (hg.comp mrec) (fun _ => h0 _) (fun _ => h1 _)) n φ hφ.measurable hφ.nonneg hφ.le_one
    change (∫ x, φ x ∂(dataLaw n (1 + θ))) ^ 2 ≤ _ * ∫ x, φ x ^ 2 ∂(dataLaw n 1) at this
    have s : ∫ x, φ x ^ 2 ∂(dataLaw n 1) ≤ 1 / 10 := by
      refine le_trans (integral_mono (bi _ (hφ.measurable.pow_const 2) (fun _ => sq_nonneg _)
        (fun x => pow_le_one₀ (hφ.nonneg x) (hφ.le_one x))) (bi _ hφ.measurable hφ.nonneg hφ.le_one) fun x => ?_) a
      simp only
      nlinarith [hφ.nonneg x, hφ.le_one x]
    have k : (1 + θ ^ 2) ^ n ≤ Real.exp (n * θ ^ 2) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (θ ^ 2)]) n
    have l : (9 / 10 : ℝ) ^ 2 ≤ Real.exp (n * θ ^ 2) * (1 / 10) :=
      (pow_le_pow_left₀ (by norm_num) b' 2).trans (this.trans
        (mul_le_mul k s (integral_nonneg fun _ => sq_nonneg _) (Real.exp_pos _).le))
    by_contra hc
    have := Real.exp_lt_exp.mpr (not_le.mp hc)
    linarith
  · have := dp_tensor (recordLaw 1) (recordLaw (1 + θ)) (Real.exp (θ * ε)) ε (Real.exp_pos _).le
      (fun g hg h0 h1 hd => by
        rw [int_rec g hg, int_rec g hg]
        exact dp_exp hθ hε _ (hg.comp mrec) (fun _ => h0 _) (fun _ => h1 _) (fun _ _ => hd _ _))
      n φ hφ.measurable hφ.nonneg hφ.le_one hφ.reject
    change ∫ x, φ x ∂(dataLaw n (1 + θ)) ≤ _ * ∫ x, φ x ∂(dataLaw n 1) at this
    rw [← Real.exp_nat_mul, ← mul_assoc] at this
    have l : (9 / 10 : ℝ) ≤ Real.exp (n * θ * ε) * (1 / 10) :=
      b'.trans (this.trans (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le))
    by_contra hc
    have := Real.exp_lt_exp.mpr (not_le.mp hc)
    linarith

end W2Surv

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_16906_c2.main := by
  intro n θ ε hθ hθ1 hε
  exact ⟨W2Surv.lower n θ ε hθ hε, W2Surv.upper n θ ε hθ hθ1 hε⟩
