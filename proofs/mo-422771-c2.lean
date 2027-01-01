import OMAStatements.S_mo_422771_c2
import Mathlib

namespace MeanField
open MeasureTheory ProbabilityTheory OMA.S_mo_422771_c2

lemma tanh_act : Activation Real.tanh := by
  have hc : Continuous Real.tanh := by
    have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [this]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'
  have hm : StrictMono Real.tanh := by
    intro x y h
    rw [← Real.artanh_lt_artanh_iff ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩
      ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩, Real.artanh_tanh, Real.artanh_tanh]
    exact h
  have pos : ∀ x, 0 ≤ x → |Real.tanh x| ≤ x := by
    intro x hx
    have h0 : 0 ≤ Real.tanh x := by
      have := hm.monotone hx
      rwa [Real.tanh_zero] at this
    rw [abs_of_nonneg h0, Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x)]
    have hd : ∀ y, HasDerivAt (fun y => y * Real.cosh y - Real.sinh y) (y * Real.sinh y) y := by
      intro y
      have := ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
      exact this.congr_deriv (by simp [id])
    have mono : MonotoneOn (fun y => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun y _ => (hd y).continuousAt.continuousWithinAt
      · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        rw [(hd y).deriv]
        exact mul_nonneg (le_of_lt hy) (Real.sinh_nonneg_iff.mpr (le_of_lt hy))
    have := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    simp at this
    linarith
  refine ⟨hc, Real.tanh_neg, hm, fun x => ?_⟩
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact pos x h
  · have := pos (-x) (by linarith)
    rw [Real.tanh_neg, abs_neg] at this
    rwa [abs_of_nonpos h]

variable {φ : ℝ → ℝ}

lemma act_zero (H : Activation φ) : φ 0 = 0 := by
  have := H.odd 0
  rw [neg_zero] at this
  linarith

lemma act_sq_le (H : Activation φ) (x : ℝ) : φ x ^ 2 ≤ x ^ 2 := sq_le_sq.mpr (H.le_abs x)

lemma act_sq_lt (H : Activation φ) {x y : ℝ} (h : |x| < |y|) : φ x ^ 2 < φ y ^ 2 := by
  have e : ∀ x, φ x ^ 2 = φ |x| ^ 2 := by
    intro x
    rcases abs_choice x with h | h <;> rw [h]
    rw [H.odd, neg_sq]
  rw [e x, e y]
  have h0 : 0 ≤ φ |x| := by rw [← act_zero H]; exact H.strictMono.monotone (abs_nonneg x)
  exact pow_lt_pow_left₀ (H.strictMono h) h0 two_ne_zero

lemma int_sq (s : ℝ) : Integrable (fun z : ℝ => (s * z) ^ 2) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  simp only [mul_pow]
  exact this.const_mul _

lemma int_act (H : Activation φ) (s : ℝ) :
    Integrable (fun z : ℝ => φ (s * z) ^ 2) (gaussianReal 0 1) := by
  refine (int_sq s).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact ((H.continuous.comp (continuous_const.mul continuous_id)).pow 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact act_sq_le H _

lemma second_moment : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h
  simpa using h

lemma int_lt (H : Activation φ) {s r : ℝ} (hs : 0 ≤ s) (h : s < r) :
    ∫ z, φ (s * z) ^ 2 ∂gaussianReal 0 1 < ∫ z, φ (r * z) ^ 2 ∂gaussianReal 0 1 := by
  rw [← sub_pos, ← integral_sub (int_act H r) (int_act H s)]
  have lt : ∀ z : ℝ, z ≠ 0 → φ (s * z) ^ 2 < φ (r * z) ^ 2 := by
    intro z hz
    apply act_sq_lt H
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_pos (hs.trans_lt h)]
    exact mul_lt_mul_of_pos_right h (abs_pos.mpr hz)
  refine (integral_pos_iff_support_of_nonneg (f := fun z => φ (r * z) ^ 2 - φ (s * z) ^ 2) ?_
    ((int_act H r).sub (int_act H s))).mpr ?_
  rotate_left
  · have sub : ({0} : Set ℝ)ᶜ ⊆ Function.support fun z => φ (r * z) ^ 2 - φ (s * z) ^ 2 := by
      intro z hz
      exact (sub_pos.mpr (lt z hz)).ne'
    refine lt_of_lt_of_le ?_ (measure_mono sub)
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [prob_compl_eq_one_sub (measurableSet_singleton 0), measure_singleton]
    simp
  · intro z
    by_cases hz : z = 0
    · subst hz; simp
    · exact (sub_pos.mpr (lt z hz)).le

lemma outSq_eq (g v : ℝ) : outSq φ g v = ∫ z, φ ((g * √v) * z) ^ 2 ∂gaussianReal 0 1 := by
  unfold outSq; simp only [mul_assoc]

lemma outSq_nonneg (g v : ℝ) : 0 ≤ outSq φ g v := integral_nonneg fun _ => sq_nonneg _

lemma outSq_le (H : Activation φ) (g v : ℝ) (hv : 0 ≤ v) : outSq φ g v ≤ g ^ 2 * v := by
  rw [outSq_eq]
  calc _ ≤ ∫ z, ((g * √v) * z) ^ 2 ∂gaussianReal 0 1 :=
        integral_mono (int_act H _) (int_sq _) fun z => act_sq_le H _
    _ = g ^ 2 * v := by
        simp only [mul_pow]
        rw [integral_const_mul, second_moment, Real.sq_sqrt hv, mul_one]

lemma fv_nonneg (g v₀ : ℝ) (h : 0 ≤ v₀) (t : ℕ) : 0 ≤ fieldVar φ g v₀ t := by
  cases t with
  | zero => exact h
  | succ t => exact outSq_nonneg _ _

lemma fv_le (H : Activation φ) (v₀ : ℝ) (h : 0 ≤ v₀) (g : ℝ) (t : ℕ) :
    fieldVar φ g v₀ t ≤ g ^ (2 * t) * v₀ := by
  induction t with
  | zero => simp [fieldVar]
  | succ t ih =>
    refine (outSq_le H g _ (fv_nonneg g v₀ h t)).trans ?_
    calc _ ≤ g ^ 2 * (g ^ (2 * t) * v₀) := mul_le_mul_of_nonneg_left ih (sq_nonneg g)
      _ = _ := by ring

lemma step_lt (H : Activation φ) {a b v w : ℝ} (ha : 0 ≤ a) (hab : a < b) (hvw : v ≤ w)
    (hw : 0 < w) : outSq φ a v < outSq φ b w := by
  rw [outSq_eq, outSq_eq]
  apply int_lt H (mul_nonneg ha (Real.sqrt_nonneg _))
  calc a * √v ≤ a * √w := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvw) ha
    _ < b * √w := mul_lt_mul_of_pos_right hab (Real.sqrt_pos.mpr hw)

lemma fv_lt (H : Activation φ) (v₀ : ℝ) (h : 0 < v₀) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (t : ℕ) :
    fieldVar φ a v₀ (t + 1) < fieldVar φ b v₀ (t + 1) := by
  induction t with
  | zero => exact step_lt H ha hab le_rfl h
  | succ t ih => exact step_lt H ha hab ih.le ((fv_nonneg a v₀ h.le _).trans_lt ih)

lemma one_step (H : Activation φ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (N : ℕ) (hN : 0 < N) (J h : Fin N → Ω → ℝ) (g : ℝ) (v : NNReal)
    (hJ : ∀ j, MemLp (J j) 2 μ) (hJ0 : ∀ j, μ[J j] = 0) (hJv : ∀ j, Var[J j; μ] = 1 / (N : ℝ))
    (hJi : iIndepFun J μ) (hm : ∀ j, Measurable (h j)) (hl : ∀ j, μ.map (h j) = gaussianReal 0 v)
    (hi : IndepFun (fun ω j => J j ω) (fun ω j => h j ω) μ) :
    Var[fun ω => ∑ j, J j ω * φ (g * h j ω); μ] = outSq φ g v := by
  have hφ : Measurable φ := H.continuous.measurable
  have hgm : ∀ j, Measurable fun ω => φ (g * h j ω) := fun j =>
    hφ.comp (measurable_const.mul (hm j))
  have hh : ∀ j, MemLp (h j) 2 μ := by
    intro j
    have := memLp_id_gaussianReal (μ := 0) (v := v) 2
    rw [← hl j] at this
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hm j).aemeasurable).mp this
  have hf : ∀ j, MemLp (fun ω => φ (g * h j ω)) 2 μ := by
    intro j
    refine ((hh j).const_mul g).mono (hgm j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    exact H.le_abs _
  have hsq : ∀ j, ∫ ω, φ (g * h j ω) ^ 2 ∂μ = outSq φ g v := by
    intro j
    have e : gaussianReal 0 v = (gaussianReal 0 1).map (fun z => √(v : ℝ) * z) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext; simp
    have meas : Measurable fun x => φ (g * x) ^ 2 := (hφ.comp (measurable_const.mul measurable_id)).pow_const 2
    rw [← integral_map (φ := h j) (f := fun x => φ (g * x) ^ 2) (hm j).aemeasurable
      meas.aestronglyMeasurable, hl j, e, integral_map (by fun_prop) meas.aestronglyMeasurable]
    rfl
  have iJ : ∀ i j, Integrable (fun ω => J i ω * J j ω) μ := fun i j => (hJ i).integrable_mul (hJ j)
  have iF : ∀ i j, Integrable (fun ω => φ (g * h i ω) * φ (g * h j ω)) μ :=
    fun i j => (hf i).integrable_mul (hf j)
  have i1 : ∀ j, IndepFun (J j) (fun ω => φ (g * h j ω)) μ := fun j =>
    hi.comp (show Measurable (fun x : Fin N → ℝ => x j) from measurable_pi_apply j)
      (show Measurable (fun x : Fin N → ℝ => φ (g * x j)) from
        hφ.comp (measurable_const.mul (measurable_pi_apply j)))
  have i2 : ∀ i j, IndepFun (fun ω => J i ω * J j ω)
      (fun ω => φ (g * h i ω) * φ (g * h j ω)) μ := fun i j =>
    hi.comp (show Measurable (fun x : Fin N → ℝ => x i * x j) from
        (measurable_pi_apply i).mul (measurable_pi_apply j))
      (show Measurable (fun x : Fin N → ℝ => φ (g * x i) * φ (g * x j)) from
        (hφ.comp (measurable_const.mul (measurable_pi_apply i))).mul
          (hφ.comp (measurable_const.mul (measurable_pi_apply j))))
  have t1 : ∀ j, Integrable (fun ω => J j ω * φ (g * h j ω)) μ := fun j =>
    (i1 j).integrable_mul ((hJ j).integrable one_le_two) ((hf j).integrable one_le_two)
  have m1 : ∀ j, ∫ ω, J j ω * φ (g * h j ω) ∂μ = 0 := by
    intro j
    have := (i1 j).integral_mul_eq_mul_integral (hJ j).aestronglyMeasurable
      (hf j).aestronglyMeasurable
    rw [hJ0, zero_mul] at this
    exact this
  have jj : ∀ i j, ∫ ω, J i ω * J j ω ∂μ = if i = j then 1 / (N : ℝ) else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      have := variance_of_integral_eq_zero (hJ i).aemeasurable (hJ0 i)
      rw [hJv] at this
      rw [this]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (sq (J i ω)).symm)
    · have := (hJi.indepFun hij).integral_mul_eq_mul_integral (hJ i).aestronglyMeasurable
        (hJ j).aestronglyMeasurable
      rw [hJ0, zero_mul] at this
      exact this
  have t2 : ∀ i j, Integrable (fun ω => (J i ω * J j ω) * (φ (g * h i ω) * φ (g * h j ω))) μ :=
    fun i j => (i2 i j).integrable_mul (iJ i j) (iF i j)
  have m2 : ∀ i j, ∫ ω, (J i ω * J j ω) * (φ (g * h i ω) * φ (g * h j ω)) ∂μ =
      if i = j then outSq φ g v / N else 0 := by
    intro i j
    have := (i2 i j).integral_mul_eq_mul_integral (iJ i j).aestronglyMeasurable
      (iF i j).aestronglyMeasurable
    refine this.trans ?_
    rw [jj]
    split_ifs with hij
    · subst hij
      rw [← hsq i]
      simp only [← sq]
      ring
    · rw [zero_mul]
  have mean : ∫ ω, ∑ j, J j ω * φ (g * h j ω) ∂μ = 0 := by
    rw [integral_finsetSum _ fun j _ => t1 j]
    exact Finset.sum_eq_zero fun j _ => m1 j
  rw [variance_of_integral_eq_zero
    (Finset.aemeasurable_fun_sum _ fun j _ => (t1 j).aemeasurable) mean]
  have ex : ∀ ω, (∑ j, J j ω * φ (g * h j ω)) ^ 2 =
      ∑ i, ∑ j, (J i ω * J j ω) * (φ (g * h i ω) * φ (g * h j ω)) := by
    intro ω
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [ex]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => t2 i j]
  simp_rw [integral_finsetSum _ fun j _ => t2 _ j, m2]
  simp
  field_simp

end MeanField

open MeanField OMA.S_mo_422771_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_422771_c2.main := by
  refine ⟨tanh_act, fun φ H => ⟨one_step H, fun v₀ h a b ha hab t ht => ?_,
    fun v₀ h g _ t => fv_le H v₀ h g t⟩⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact fv_lt H v₀ h a b ha hab s
