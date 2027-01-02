import OMAStatements.S_mo_491146_c2
import Mathlib

namespace EM491146
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_491146_c2

/-! ### Gaussian moments -/

noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1

lemma int_pow (n : ℕ) : Integrable (fun z : ℝ => z ^ n) γ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := memLp_id_gaussianReal (μ := 0) (v := 1) (n : NNReal)
  have h2 := h.integrable_norm_pow (by omega)
  refine h2.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  simp

lemma m2 : ∫ z, z ^ 2 ∂γ = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have h' := variance_eq_sub (μ := γ) (X := fun x : ℝ => x) (memLp_id_gaussianReal 2)
  rw [h] at h'
  simpa using h'.symm

lemma m4 : ∫ z, z ^ 4 ∂γ = 3 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : ∀ z : ℝ, gaussianPDFReal 0 1 z • z ^ 4 =
      (Real.sqrt (2 * Real.pi))⁻¹ * (fun r : ℝ => r ^ (4 : ℝ) * Real.exp (-(1/2) * r ^ (2 : ℝ))) |z| := by
    intro z
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    have h1 : |z| ^ (4 : ℝ) = z ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Even.pow_abs (by decide)]
    have h2 : |z| ^ (2 : ℝ) = z ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Even.pow_abs (by decide)]
    rw [h1, h2, show -(1/2) * z ^ 2 = -z ^ 2 / 2 by ring]
    ring
  simp_rw [e]
  rw [integral_const_mul,
    integral_comp_abs (f := fun r : ℝ => r ^ (4 : ℝ) * Real.exp (-(1/2) * r ^ (2 : ℝ))),
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)]
  have g : Real.Gamma ((4 + 1) / 2) = 3 / 4 * Real.sqrt Real.pi := by
    rw [show ((4 : ℝ) + 1) / 2 = (1 / 2 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [g, show -((4 : ℝ) + 1) / 2 = -(2 + 1 / 2) by norm_num, Real.rpow_neg (by norm_num),
    Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
    show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.sqrt_inv]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h3 : Real.sqrt Real.pi ≠ 0 := by positivity
  norm_num
  field_simp

lemma gmap (m s : ℝ) : gaussianReal m (s ^ 2).toNNReal = γ.map (fun z => m + s * z) := by
  have h1 : γ.map (fun z => s * z) = gaussianReal 0 (s ^ 2).toNNReal := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.coe_toNNReal _ (sq_nonneg s)]
  have h2 := gaussianReal_map_const_add (μ := 0) (v := (s ^ 2).toNNReal) m
  rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)] at h2
  rw [zero_add] at h2
  rw [← h2]
  rfl

lemma gint (m s : ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ y, F y ∂gaussianReal m (s ^ 2).toNNReal = ∫ z, F (m + s * z) ∂γ := by
  rw [gmap, integral_map (by fun_prop) hF.aestronglyMeasurable]

/-! ### The class of test functions -/

def Bd (F : ℝ → ℝ) : Prop := Continuous F ∧ ∃ B, ∀ y, |F y| ≤ B

def Cls (M s : ℝ) (F : ℝ → ℝ) : Prop := Bd F ∧
  ∀ y z, |F (y + s * z) + F (y - s * z) - 2 * F y - z ^ 2 * (F (y + s) + F (y - s) - 2 * F y)| ≤
    M * s ^ 4 * (z ^ 4 + z ^ 2) / 12

lemma Bd.int {F : ℝ → ℝ} (h : Bd F) (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable (fun w => F (f w)) μ := by
  obtain ⟨hc, B, hB⟩ := h
  exact Integrable.of_bound (hc.comp hf).aestronglyMeasurable B (ae_of_all _ fun w => hB _)

lemma Cls.avg {M s : ℝ} {F : ℝ → ℝ} (h : Cls M s F) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Cls M s (fun y => ∫ w, F (y + w) ∂μ) := by
  obtain ⟨hb, h2⟩ := h
  obtain ⟨hc, B, hB⟩ := id hb
  refine ⟨⟨?_, B, fun y => ?_⟩, fun y z => ?_⟩
  · exact continuous_of_dominated (bound := fun _ => B)
      (fun y => (by fun_prop : Continuous fun w => F (y + w)).aestronglyMeasurable)
      (fun y => ae_of_all _ fun w => hB _) (integrable_const B)
      (ae_of_all _ fun w => by fun_prop)
  · have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w => F (y + w)) (C := B)
      (ae_of_all _ fun w => hB _)
    simpa using this
  · have i : ∀ c : ℝ, Integrable (fun w => F (c + w)) μ := fun c => hb.int μ (by fun_prop)
    have e : (∫ w, F (y + s * z + w) ∂μ) + (∫ w, F (y - s * z + w) ∂μ) - 2 * (∫ w, F (y + w) ∂μ) -
        z ^ 2 * ((∫ w, F (y + s + w) ∂μ) + (∫ w, F (y - s + w) ∂μ) - 2 * ∫ w, F (y + w) ∂μ) =
        ∫ w, (F (y + s * z + w) + F (y - s * z + w) - 2 * F (y + w) -
          z ^ 2 * (F (y + s + w) + F (y - s + w) - 2 * F (y + w))) ∂μ := by
      rw [integral_sub, integral_sub, integral_add, integral_const_mul, integral_const_mul,
        integral_sub, integral_add, integral_const_mul]
      all_goals first
        | exact i _
        | exact (i _).const_mul _
        | exact (i _).add (i _)
        | exact ((i _).add (i _)).sub ((i _).const_mul _)
        | exact (((i _).add (i _)).sub ((i _).const_mul _)).const_mul _
    change |(∫ w, F (y + s * z + w) ∂μ) + (∫ w, F (y - s * z + w) ∂μ) - 2 * (∫ w, F (y + w) ∂μ) -
        z ^ 2 * ((∫ w, F (y + s + w) ∂μ) + (∫ w, F (y - s + w) ∂μ) - 2 * ∫ w, F (y + w) ∂μ)| ≤ _
    rw [e]
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := M * s ^ 4 * (z ^ 4 + z ^ 2) / 12)
      (f := fun w => (F (y + s * z + w) + F (y - s * z + w) - 2 * F (y + w) -
          z ^ 2 * (F (y + s + w) + F (y - s + w) - 2 * F (y + w))))
      (ae_of_all _ fun w => by
        have := h2 (y + w) z
        rw [Real.norm_eq_abs]
        convert this using 3 <;> ring_nf)
    simpa using this

/-- one replacement step -/
lemma step_err {M s : ℝ} {F : ℝ → ℝ} (h : Cls M s F) (m : ℝ) :
    |(F (m + s) + F (m - s)) / 2 - ∫ y, F y ∂gaussianReal m (s ^ 2).toNNReal| ≤ M * s ^ 4 / 6 := by
  obtain ⟨hb, h2⟩ := h
  have hc := hb.1
  rw [gint m s hc]
  have i1 : Integrable (fun z => F (m + s * z)) γ := hb.int γ (by fun_prop)
  have i2 : Integrable (fun z => F (m - s * z)) γ := hb.int γ (by fun_prop)
  have hs : ∫ z, F (m - s * z) ∂γ = ∫ z, F (m + s * z) ∂γ := by
    have e : γ = γ.map (fun z => -z) := by
      rw [gaussianReal_map_neg]; simp
    conv_rhs => rw [e]
    rw [integral_map (by fun_prop) (by fun_prop : Continuous fun z => F (m + s * z)).aestronglyMeasurable]
    congr 1
    funext z
    congr 1
    ring
  set D := F (m + s) + F (m - s) - 2 * F m with hD
  have i3 : Integrable (fun z : ℝ => z ^ 2 * D) γ := (int_pow 2).mul_const D
  have e : ∫ z, (F (m + s * z) + F (m - s * z) - 2 * F m - z ^ 2 * D) ∂γ =
      2 * ∫ z, F (m + s * z) ∂γ - 2 * F m - D := by
    have i12 : Integrable (fun z => F (m + s * z) + F (m - s * z)) γ := i1.add i2
    have i123 : Integrable (fun z => F (m + s * z) + F (m - s * z) - 2 * F m) γ :=
      i12.sub (integrable_const _)
    have im : ∫ z, z ^ 2 * D ∂γ = D := by rw [integral_mul_const, m2, one_mul]
    rw [integral_sub i123 i3, integral_sub i12 (integrable_const _), integral_add i1 i2, hs, im]
    simp
    ring
  have b : |∫ z, (F (m + s * z) + F (m - s * z) - 2 * F m - z ^ 2 * D) ∂γ| ≤
      ∫ z, M * s ^ 4 * (z ^ 4 + z ^ 2) / 12 ∂γ := by
    refine norm_integral_le_of_norm_le (f := fun z => (F (m + s * z) + F (m - s * z) - 2 * F m - z ^ 2 * D))
      ?_ (ae_of_all _ fun z => h2 m z)
    exact (((int_pow 4).add (int_pow 2)).const_mul _).div_const _
  rw [integral_div, integral_const_mul, integral_add (int_pow 4) (int_pow 2), m2, m4, e] at b
  rw [abs_le] at b ⊢
  constructor <;> linarith [b.1, b.2]

/-- Taylor expansion puts C⁴ functions in the class -/
lemma taylor4 {M : ℝ} {F : ℝ → ℝ} (hF : ContDiff ℝ 4 F) (hM : ∀ y, |iteratedDeriv 4 F y| ≤ M)
    (y r : ℝ) : |F (y + r) - (F y + r * deriv F y + r ^ 2 / 2 * iteratedDeriv 2 F y +
      r ^ 3 / 6 * iteratedDeriv 3 F y)| ≤ M * r ^ 4 / 24 := by
  by_cases hr : r = 0
  · subst hr; simp
  have hne : y ≠ y + r := by simpa using hr
  obtain ⟨ξ, -, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne
    (by norm_num; exact hF.contDiffOn)
  have hu : UniqueDiffOn ℝ (Set.uIcc y (y + r)) := uniqueDiffOn_uIcc hne
  have hd : ∀ k : ℕ, k ≤ 4 → iteratedDerivWithin k F (Set.uIcc y (y + r)) y = iteratedDeriv k F y :=
    fun k hk => iteratedDerivWithin_eq_iteratedDeriv hu
      ((hF.of_le (by exact_mod_cast hk)).contDiffAt) Set.left_mem_uIcc
  have e : taylorWithinEval F 3 (Set.uIcc y (y + r)) y (y + r) =
      F y + r * deriv F y + r ^ 2 / 2 * iteratedDeriv 2 F y + r ^ 3 / 6 * iteratedDeriv 3 F y := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
      hd _ (by norm_num), hd _ (by norm_num), hd _ (by norm_num)]
    simp [Nat.factorial, iteratedDeriv_one]
    ring
  rw [e] at h
  rw [h]
  have h4 : iteratedDeriv (3 + 1) F ξ * (y + r - y) ^ (3 + 1) / ((3 + 1).factorial : ℕ) =
      iteratedDeriv 4 F ξ * (r ^ 4 / 24) := by
    simp [Nat.factorial]; ring
  rw [h4, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 4 / 24)]
  have := mul_le_mul_of_nonneg_right (hM ξ) (by positivity : 0 ≤ r ^ 4 / 24)
  linarith

lemma cls_of {M : ℝ} {F : ℝ → ℝ} (hF : ContDiff ℝ 4 F) (hM : ∀ y, |iteratedDeriv 4 F y| ≤ M)
    (hB : ∃ B, ∀ y, |F y| ≤ B) (s : ℝ) : Cls M s F := by
  refine ⟨⟨hF.continuous, hB⟩, fun y z => ?_⟩
  have h1 := abs_le.1 (taylor4 hF hM y (s * z))
  have h2 := abs_le.1 (taylor4 hF hM y (-(s * z)))
  have h3 := abs_le.1 (taylor4 hF hM y s)
  have h4 := abs_le.1 (taylor4 hF hM y (-s))
  rw [← sub_eq_add_neg] at h2 h4
  have hz := sq_nonneg z
  have a1 := mul_le_mul_of_nonneg_left h3.1 hz
  have a2 := mul_le_mul_of_nonneg_left h3.2 hz
  have a3 := mul_le_mul_of_nonneg_left h4.1 hz
  have a4 := mul_le_mul_of_nonneg_left h4.2 hz
  rw [abs_le]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-! ### The random walk -/

section walk
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}

noncomputable abbrev X (ε : ℕ → Ω → ℝ) (x a b Δ : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  scheme (fun _ _ => a) (fun _ _ => b) x Δ (fun i => ε i ω) k

lemma X_succ (x a b Δ : ℝ) (k : ℕ) (ω : Ω) :
    X ε x a b Δ (k + 1) ω = X ε x a b Δ k ω + a * Δ + b * Real.sqrt Δ * ε k ω := by
  simp only [X, scheme]; ring

lemma X_eq (x a b Δ : ℝ) (k : ℕ) (ω : Ω) :
    X ε x a b Δ k ω = x + k * (a * Δ) + b * Real.sqrt Δ * ∑ i ∈ Finset.range k, ε i ω := by
  induction k with
  | zero => simp [X, scheme]
  | succ k ih => rw [X_succ, ih, Finset.sum_range_succ]; push_cast; ring

variable (hm : ∀ i, Measurable (ε i)) (hi : iIndepFun ε P)
  (hε : ∀ i, P {ω | ε i ω = 1} = 1 / 2 ∧ P {ω | ε i ω = -1} = 1 / 2)

include hm hε in
lemma sign_ae (i : ℕ) : ∀ᵐ ω ∂P, ε i ω = 1 ∨ ε i ω = -1 := by
  have h1 : MeasurableSet {ω | ε i ω = 1} := hm i (measurableSet_singleton 1)
  have h2 : MeasurableSet {ω | ε i ω = -1} := hm i (measurableSet_singleton (-1))
  have hd : Disjoint {ω | ε i ω = 1} {ω | ε i ω = -1} := by
    rw [Set.disjoint_left]
    intro ω h h'
    have h : ε i ω = 1 := h
    have h' : ε i ω = -1 := h'
    linarith
  have h3 : P ({ω | ε i ω = 1} ∪ {ω | ε i ω = -1}) = 1 := by
    rw [measure_union hd h2, (hε i).1, (hε i).2, ENNReal.add_halves]
  exact (prob_compl_eq_zero_iff (h1.union h2)).2 h3

include hm hε in
lemma sign_mean (i : ℕ) : ∫ ω, ε i ω ∂P = 0 := by
  have h1 : MeasurableSet {ω | ε i ω = 1} := hm i (measurableSet_singleton 1)
  have h2 : MeasurableSet {ω | ε i ω = -1} := hm i (measurableSet_singleton (-1))
  have e : ε i =ᵐ[P] fun ω => {ω | ε i ω = 1}.indicator (fun _ => (1 : ℝ)) ω -
      {ω | ε i ω = -1}.indicator (fun _ => (1 : ℝ)) ω := by
    filter_upwards [sign_ae hm hε i] with ω h
    rcases h with h | h
    · simp [Set.indicator, h]; norm_num
    · simp [Set.indicator, h]; norm_num
  rw [integral_congr_ae e, integral_sub ((integrable_const _).indicator h1)
    ((integrable_const _).indicator h2), integral_indicator_const _ h1,
    integral_indicator_const _ h2]
  simp [measureReal_def, hε i]

include hm in
lemma X_meas (x a b Δ : ℝ) (k : ℕ) : Measurable (X ε x a b Δ k) := by
  have : X ε x a b Δ k = fun ω => x + k * (a * Δ) + b * Real.sqrt Δ * ∑ i ∈ Finset.range k, ε i ω :=
    funext fun ω => X_eq x a b Δ k ω
  rw [this]
  have := Finset.measurable_fun_sum (Finset.range k) fun i _ => hm i
  exact measurable_const.add (measurable_const.mul this)

include hm hε in
lemma X_bdd (x a b Δ : ℝ) (k : ℕ) : ∃ R, ∀ᵐ ω ∂P, |X ε x a b Δ k ω| ≤ R := by
  induction k with
  | zero => exact ⟨|x|, ae_of_all _ fun ω => le_rfl⟩
  | succ k ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨R + |a * Δ| + |b * Real.sqrt Δ|, ?_⟩
    filter_upwards [hR, sign_ae hm hε k] with ω h1 h2
    rw [X_succ]
    have h3 : |b * Real.sqrt Δ * ε k ω| = |b * Real.sqrt Δ| := by
      rcases h2 with h | h <;> simp [h, abs_mul]
    calc _ ≤ |X ε x a b Δ k ω| + |a * Δ| + |b * Real.sqrt Δ * ε k ω| := abs_add_three _ _ _
      _ ≤ _ := by rw [h3]; linarith

include hm hε in
lemma comp_int (x a b Δ : ℝ) (k : ℕ) {G : ℝ → ℝ} (hG : Continuous G) :
    (∃ C, ∀ᵐ ω ∂P, ‖G (X ε x a b Δ k ω)‖ ≤ C) ∧ Integrable (fun ω => G (X ε x a b Δ k ω)) P := by
  obtain ⟨R, hR⟩ := X_bdd (P := P) hm hε x a b Δ k
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R) R) hG.continuousOn
  have h : ∀ᵐ ω ∂P, ‖G (X ε x a b Δ k ω)‖ ≤ C := by
    filter_upwards [hR] with ω h
    exact hC _ (abs_le.1 h)
  exact ⟨⟨C, h⟩, Integrable.of_bound (hG.measurable.comp (X_meas hm x a b Δ k)).aestronglyMeasurable C h⟩

include hm hi hε in
/-- one step of the scheme -/
lemma step (x a b Δ : ℝ) (k : ℕ) {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ ω, F (X ε x a b Δ (k + 1) ω) ∂P =
      ∫ ω, (F (X ε x a b Δ k ω + a * Δ + b * Real.sqrt Δ) +
        F (X ε x a b Δ k ω + a * Δ - b * Real.sqrt Δ)) / 2 ∂P := by
  set c := a * Δ
  set s := b * Real.sqrt Δ
  let A : ℝ → ℝ := fun y => (F (y + c + s) + F (y + c - s)) / 2
  let B : ℝ → ℝ := fun y => (F (y + c + s) - F (y + c - s)) / 2
  have hA : Continuous A := by fun_prop
  have hB : Continuous B := by fun_prop
  have e : (fun ω => F (X ε x a b Δ (k + 1) ω)) =ᵐ[P]
      fun ω => A (X ε x a b Δ k ω) + B (X ε x a b Δ k ω) * ε k ω := by
    filter_upwards [sign_ae hm hε k] with ω h
    rw [X_succ]
    rcases h with h | h
    · rw [h]; simp only [A, B, c, s]; ring_nf
    · rw [h]; simp only [A, B, c, s]; ring_nf
  obtain ⟨⟨C, hC⟩, iB⟩ := comp_int (P := P) hm hε x a b Δ k hB
  have iA := (comp_int (P := P) hm hε x a b Δ k hA).2
  have mX := X_meas hm x a b Δ k
  have iBε : Integrable (fun ω => B (X ε x a b Δ k ω) * ε k ω) P := by
    refine Integrable.of_bound ((hB.measurable.comp mX).mul (hm k)).aestronglyMeasurable C ?_
    filter_upwards [hC, sign_ae hm hε k] with ω h1 h2
    rw [norm_mul]
    rcases h2 with h | h <;> simpa [h] using h1
  have ind : IndepFun (fun ω => B (X ε x a b Δ k ω)) (ε k) P := by
    have h1 := hi.indepFun_finsetSum_of_notMem hm (s := Finset.range k) (i := k) (by simp)
    have h2 := h1.comp (φ := fun w => B (x + k * (a * Δ) + b * Real.sqrt Δ * w)) (ψ := id)
      (by fun_prop) measurable_id
    convert h2 using 1
    · funext ω
      simp only [Function.comp, X_eq, Finset.sum_apply]
    · rfl
  rw [integral_congr_ae e, integral_add iA iBε,
    ind.integral_fun_mul_eq_mul_integral (hB.measurable.comp mX).aestronglyMeasurable
      (hm k).aestronglyMeasurable, sign_mean hm hε, mul_zero, add_zero]

end walk

/-- expectation over the remaining `m` Gaussian steps -/
noncomputable def V (F : ℝ → ℝ) (c s : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  ∫ w, F (y + w) ∂gaussianReal (m * c) (m * (s ^ 2).toNNReal)

lemma V_zero {F : ℝ → ℝ} (c s y : ℝ) : V F c s 0 y = F y := by
  simp [V]

lemma V_succ {F : ℝ → ℝ} (hF : Bd F) (c s : ℝ) (m : ℕ) (y : ℝ) :
    V F c s (m + 1) y = ∫ u, V F c s m u ∂gaussianReal (y + c) (s ^ 2).toNNReal := by
  have h1 : gaussianReal ((m + 1 : ℕ) * c) ((m + 1 : ℕ) * (s ^ 2).toNNReal) =
      (gaussianReal c (s ^ 2).toNNReal) ∗ (gaussianReal (m * c) (m * (s ^ 2).toNNReal)) := by
    rw [gaussianReal_conv_gaussianReal]
    congr 1 <;> push_cast <;> ring
  have h2 : gaussianReal (y + c) (s ^ 2).toNNReal =
      (gaussianReal c (s ^ 2).toNNReal).map (fun u => y + u) := by
    rw [gaussianReal_map_const_add, add_comm]
  unfold V
  rw [h1, integral_conv (hF.int _ (by fun_prop)), h2]
  have hc : Continuous fun u => ∫ w, F (u + w) ∂gaussianReal (m * c) (m * (s ^ 2).toNNReal) := by
    obtain ⟨hc, B, hB⟩ := hF
    exact continuous_of_dominated (bound := fun _ => B)
      (fun y => (by fun_prop : Continuous fun w => F (y + w)).aestronglyMeasurable)
      (fun y => ae_of_all _ fun w => hB _) (integrable_const B)
      (ae_of_all _ fun w => by fun_prop)
  rw [integral_map (by fun_prop) hc.aestronglyMeasurable]
  simp only [add_assoc]

section final
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
  (hm : ∀ i, Measurable (ε i)) (hi : iIndepFun ε P)
  (hε : ∀ i, P {ω | ε i ω = 1} = 1 / 2 ∧ P {ω | ε i ω = -1} = 1 / 2)

include hm hi hε in
lemma tele (x a b Δ M : ℝ) {F : ℝ → ℝ} (hF : Cls M (b * Real.sqrt Δ) F) (N k : ℕ) (hk : k ≤ N) :
    |∫ ω, V F (a * Δ) (b * Real.sqrt Δ) (N - k) (X ε x a b Δ k ω) ∂P -
      V F (a * Δ) (b * Real.sqrt Δ) N x| ≤ k * (M * (b * Real.sqrt Δ) ^ 4 / 6) := by
  set s := b * Real.sqrt Δ with hs
  set c := a * Δ with hc
  induction k with
  | zero => simp [X, scheme]
  | succ k ih =>
    have ih := ih (by omega)
    obtain ⟨m, hm1⟩ : ∃ m, N - k = m + 1 := ⟨N - k - 1, by omega⟩
    have hm2 : N - (k + 1) = m := by omega
    rw [hm1] at ih
    rw [hm2]
    have hV : Cls M s (V F c s m) := hF.avg _
    have hV1 : Cls M s (V F c s (m + 1)) := hF.avg _
    rw [step hm hi hε x a b Δ k hV.1.1]
    have cA : Continuous fun y => (V F c s m (y + c + s) + V F c s m (y + c - s)) / 2 := by
      have := hV.1.1
      fun_prop
    have iA := (comp_int (P := P) hm hε x a b Δ k cA).2
    have iB := (comp_int (P := P) hm hε x a b Δ k hV1.1.1).2
    have key : |∫ ω, (V F c s m (X ε x a b Δ k ω + c + s) + V F c s m (X ε x a b Δ k ω + c - s)) / 2 ∂P -
        ∫ ω, V F c s (m + 1) (X ε x a b Δ k ω) ∂P| ≤ M * s ^ 4 / 6 := by
      rw [← integral_sub iA iB]
      have := norm_integral_le_of_norm_le_const (μ := P) (C := M * s ^ 4 / 6)
        (f := fun ω => (V F c s m (X ε x a b Δ k ω + c + s) + V F c s m (X ε x a b Δ k ω + c - s)) / 2 -
          V F c s (m + 1) (X ε x a b Δ k ω))
        (ae_of_all _ fun ω => by
          rw [V_succ hF.1]
          exact step_err hV _)
      simpa using this
    push_cast
    rw [abs_le] at key ih ⊢
    constructor <;> linarith [key.1, key.2, ih.1, ih.2]

include hm hi hε in
theorem rate {T : ℝ} (hT : 0 ≤ T) (x a b M : ℝ) (φ : ℝ → ℝ) (h1 : ContDiff ℝ 4 φ)
    (h2 : ∃ B, ∀ y, |φ y| ≤ B) (h3 : ∀ y, |iteratedDeriv 4 φ y| ≤ M) (N : ℕ) (hN : 1 ≤ N) :
    |∫ ω, φ (X ε x a b (T / N) N ω) ∂P -
        ∫ y, φ y ∂gaussianReal (x + a * T) (b ^ 2 * T).toNNReal| ≤ M * b ^ 4 * T ^ 2 / (6 * N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hΔ : 0 ≤ T / N := by positivity
  have hs2 : (b * Real.sqrt (T / N)) ^ 2 = b ^ 2 * (T / N) := by
    rw [mul_pow, Real.sq_sqrt hΔ]
  have h := tele hm hi hε x a b (T / N) M (cls_of h1 h3 h2 _) N N le_rfl
  rw [Nat.sub_self] at h
  simp only [V_zero] at h
  have e : V φ (a * (T / N)) (b * Real.sqrt (T / N)) N x =
      ∫ y, φ y ∂gaussianReal (x + a * T) (b ^ 2 * T).toNNReal := by
    have h5 : gaussianReal (x + a * T) (b ^ 2 * T).toNNReal =
        (gaussianReal (N * (a * (T / N))) (N * ((b * Real.sqrt (T / N)) ^ 2).toNNReal)).map
          (fun w => x + w) := by
      rw [gaussianReal_map_const_add]
      congr 1
      · field_simp; ring
      · rw [hs2]
        ext
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
        push_cast
        field_simp
    rw [h5, integral_map (by fun_prop) h1.continuous.aestronglyMeasurable]
    rfl
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  rw [show (b * Real.sqrt (T / N)) ^ 4 = ((b * Real.sqrt (T / N)) ^ 2) ^ 2 by ring, hs2]
  field_simp

include hm hi hε in
theorem weak {T : ℝ} (hT : 0 ≤ T) (x a b : ℝ) (φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun N : ℕ => ∫ ω, φ (X ε x a b (T / N) N ω) ∂P) atTop
        (𝓝 (∫ y, φ y ∂gaussianReal (x + a * T) (b ^ 2 * T).toNNReal)) := by
  have hh : Measurable fun ω => ε 0 ω := hm 0
  have law : ∀ i, P.map (ε i) = (1 / 2 : ENNReal) • Measure.dirac 1 + (1 / 2 : ENNReal) • Measure.dirac (-1) := by
    intro i
    ext S hS
    rw [Measure.map_apply (hm i) hS]
    have m1 : MeasurableSet {ω | ε i ω = 1} := hm i (measurableSet_singleton 1)
    have m2 : MeasurableSet {ω | ε i ω = -1} := hm i (measurableSet_singleton (-1))
    have e : (ε i ⁻¹' S : Set Ω) =ᵐ[P] (({ω | ε i ω = 1} ∩ {_ω | (1 : ℝ) ∈ S}) ∪
        ({ω | ε i ω = -1} ∩ {_ω | (-1 : ℝ) ∈ S}) : Set Ω) := by
      refine eventuallyEq_set.2 ?_
      filter_upwards [sign_ae hm hε i] with ω h
      rcases h with h | h
      · simp [h]; intro h'; norm_num at h'
      · simp [h]; intro h'; norm_num at h'
    rw [measure_congr e, measure_union₀]
    · by_cases p1 : (1 : ℝ) ∈ S <;> by_cases p2 : (-1 : ℝ) ∈ S <;>
        simp [p1, p2, hε i, Set.indicator, hS]
    · exact (m2.inter (MeasurableSet.const _)).nullMeasurableSet
    · refine (Set.disjoint_left.2 ?_).aedisjoint
      rintro ω ⟨h, -⟩ ⟨h', -⟩
      have h : ε i ω = 1 := h
      have h' : ε i ω = -1 := h'
      linarith
  have sq1 : P[ε 0 ^ 2] = 1 := by
    have : (ε 0 ^ 2) =ᵐ[P] fun _ => (1 : ℝ) := by
      filter_upwards [sign_ae hm hε 0] with ω h
      rcases h with h | h <;> simp [h]
    rw [integral_congr_ae this]; simp
  have clt := tendstoInDistribution_inv_sqrt_mul_sum (P := P) (P' := γ) (Y := id) (X := ε)
    ⟨aemeasurable_id, Measure.map_id⟩ (sign_mean hm hε 0) sq1 hi
    (fun i => ⟨(hm i).aemeasurable, (hm 0).aemeasurable, by rw [law, law]⟩)
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 clt.tendsto)
    (φ.compContinuous ⟨fun w => (x + a * T) + b * Real.sqrt T * w, by fun_prop⟩)
  have cont : Continuous fun w => φ ((x + a * T) + b * Real.sqrt T * w) := by fun_prop
  have h2 : ∫ y, φ y ∂gaussianReal (x + a * T) (b ^ 2 * T).toNNReal =
      ∫ w, φ ((x + a * T) + b * Real.sqrt T * w) ∂γ := by
    rw [← gint _ _ φ.continuous, mul_pow, Real.sq_sqrt hT]
  rw [h2]
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at h1
  refine Tendsto.congr' ?_ h1
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [integral_map]
  · congr 1
    funext ω
    rw [X_eq]
    change φ (x + a * T + b * Real.sqrt T * ((Real.sqrt N)⁻¹ * ∑ i ∈ Finset.range N, ε i ω)) = _
    congr 1
    rw [Real.sqrt_div hT]
    field_simp
  · exact clt.forall_aemeasurable N
  · exact cont.aestronglyMeasurable

include hm hi hε in
theorem fourth {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (hN : 1 ≤ N) :
    ∫ ω, (X ε 0 0 1 (T / N) N ω) ^ 4 ∂P = 3 * T ^ 2 - 2 * T ^ 2 / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set Δ := T / N with hΔd
  have hΔ : 0 ≤ Δ := by positivity
  have hs := Real.sq_sqrt hΔ
  have h2 : ∀ k : ℕ, ∫ ω, (X ε 0 0 1 Δ k ω) ^ 2 ∂P = k * Δ := by
    intro k
    induction k with
    | zero => simp [X, scheme]
    | succ k ih =>
      rw [step hm hi hε 0 0 1 Δ k (F := fun y => y ^ 2) (by fun_prop)]
      have i := (comp_int (P := P) hm hε 0 0 1 Δ k (G := fun y => y ^ 2) (by fun_prop)).2
      have e : ∀ ω, ((X ε 0 0 1 Δ k ω + 0 * Δ + 1 * Real.sqrt Δ) ^ 2 +
          (X ε 0 0 1 Δ k ω + 0 * Δ - 1 * Real.sqrt Δ) ^ 2) / 2 = (X ε 0 0 1 Δ k ω) ^ 2 + Δ := by
        intro ω; linear_combination hs
      simp only [e]
      rw [integral_add i (integrable_const _), ih]
      simp; ring
  have h4 : ∀ k : ℕ, ∫ ω, (X ε 0 0 1 Δ k ω) ^ 4 ∂P = 3 * k ^ 2 * Δ ^ 2 - 2 * k * Δ ^ 2 := by
    intro k
    induction k with
    | zero => simp [X, scheme]
    | succ k ih =>
      rw [step hm hi hε 0 0 1 Δ k (F := fun y => y ^ 4) (by fun_prop)]
      have i := (comp_int (P := P) hm hε 0 0 1 Δ k (G := fun y => y ^ 4) (by fun_prop)).2
      have i2 := (comp_int (P := P) hm hε 0 0 1 Δ k (G := fun y => y ^ 2) (by fun_prop)).2
      have e : ∀ ω, ((X ε 0 0 1 Δ k ω + 0 * Δ + 1 * Real.sqrt Δ) ^ 4 +
          (X ε 0 0 1 Δ k ω + 0 * Δ - 1 * Real.sqrt Δ) ^ 4) / 2 =
          (X ε 0 0 1 Δ k ω) ^ 4 + 6 * Δ * (X ε 0 0 1 Δ k ω) ^ 2 + Δ ^ 2 := by
        intro ω
        linear_combination (6 * (X ε 0 0 1 Δ k ω) ^ 2 + Real.sqrt Δ ^ 2 + Δ) * hs
      simp only [e]
      have i3 : Integrable (fun ω => (X ε 0 0 1 Δ k ω) ^ 4 + 6 * Δ * (X ε 0 0 1 Δ k ω) ^ 2) P :=
        i.add (i2.const_mul _)
      rw [integral_add i3 (integrable_const _), integral_add i (i2.const_mul _),
        integral_const_mul, ih, h2]
      simp; ring
  rw [h4, hΔd]
  field_simp

end final

theorem gauss4 {T : ℝ} (hT : 0 ≤ T) : ∫ y, y ^ 4 ∂gaussianReal 0 T.toNNReal = 3 * T ^ 2 := by
  have h := gint 0 (Real.sqrt T) (F := fun y => y ^ 4) (by fun_prop)
  rw [Real.sq_sqrt hT] at h
  rw [h]
  have e : ∀ z : ℝ, (0 + Real.sqrt T * z) ^ 4 = T ^ 2 * z ^ 4 := by
    intro z
    linear_combination (z ^ 4 * (Real.sqrt T ^ 2 + T)) * Real.sq_sqrt hT
  simp only [e]
  rw [integral_const_mul, m4]
  ring

end EM491146

theorem OMA.solution : type_of% @OMA.S_mo_491146_c2.main := by
  intro Ω _ P _ ε hm hi hε T hT
  exact ⟨fun x a b M φ h1 h2 h3 N hN => EM491146.rate hm hi hε hT x a b M φ h1 h2 h3 N hN,
    fun x a b φ => EM491146.weak hm hi hε hT x a b φ,
    fun N hN => EM491146.fourth hm hi hε hT N hN, EM491146.gauss4 hT⟩
