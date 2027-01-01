import OMAStatements.S_arxiv_2205_00730_c2
import Mathlib

namespace HeightProof
open MeasureTheory Filter Topology Set OMA.S_arxiv_2205_00730_c2

/-- two-sided bound -/
lemma metric_bound {φ : ℝ → ℝ} (h : IsMetric φ) : ∃ C, ∀ x, |φ x - abs x| ≤ C := by
  obtain ⟨hc, ⟨A, hA⟩, B, hB⟩ := h
  have hA' := (hA.abs).eventually (gt_mem_nhds (lt_add_one |A|))
  have hB' := (hB.abs).eventually (gt_mem_nhds (lt_add_one |B|))
  obtain ⟨a, ha⟩ := eventually_atTop.1 hA'
  obtain ⟨b, hb⟩ := eventually_atBot.1 hB'
  have hcont : ContinuousOn (fun x => |φ x - abs x|) (Icc b a) := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  refine ⟨max M (max (|A| + 1) (|B| + 1)), fun x => ?_⟩
  rcases le_total a x with h1 | h1
  · exact (ha x h1).le.trans (le_max_of_le_right (le_max_left _ _))
  rcases le_total x b with h2 | h2
  · exact (hb x h2).le.trans (le_max_of_le_right (le_max_right _ _))
  · exact (hM ⟨x, ⟨h2, h1⟩, rfl⟩).trans (le_max_left _ _)

section
variable {φ : ℝ → ℝ} {C : ℝ} (hc : Continuous φ) (hC : ∀ x, |φ x - abs x| ≤ C)
include hc hC

lemma int_exp : Integrable (fun x => Real.exp (-φ x)) := by
  have h : Integrable (fun x : ℝ => Real.exp C * Real.exp (-|x|)) := by
    refine Integrable.const_mul ?_ _
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_exp_Iic 0).congr_fun (fun x hx => ?_) measurableSet_Iic
      beta_reduce; rw [abs_of_nonpos (mem_Iic.1 hx), neg_neg]
    · refine (integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx => ?_) measurableSet_Ioi
      beta_reduce; rw [abs_of_pos (mem_Ioi.1 hx)]
  refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  have := (abs_le.1 (hC x)).1; linarith

lemma bdd (p : ℝ) (hp : p ∈ Icc (-1 : ℝ) 1) : BddAbove (range fun x => p * x - φ x) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 := (abs_le.1 (hC x)).1
  have h2 : p * x ≤ |x| := by
    calc p * x ≤ |p * x| := le_abs_self _
      _ = |p| * |x| := abs_mul _ _
      _ ≤ 1 * |x| := by gcongr; exact abs_le.2 hp
      _ = |x| := one_mul _
  simp only; linarith

lemma le_leg (p : ℝ) (hp : p ∈ Icc (-1 : ℝ) 1) (x : ℝ) : p * x - φ x ≤ legendre φ p :=
  le_ciSup (bdd hc hC p hp) x

lemma leg_le (p : ℝ) (hp : p ∈ Icc (-1 : ℝ) 1) : legendre φ p ≤ C := by
  refine ciSup_le fun x => ?_
  have h1 := (abs_le.1 (hC x)).1
  have h2 : p * x ≤ |x| := by
    calc p * x ≤ |p * x| := le_abs_self _
      _ = |p| * |x| := abs_mul _ _
      _ ≤ 1 * |x| := by gcongr; exact abs_le.2 hp
      _ = |x| := one_mul _
  linarith

lemma leg_int : IntegrableOn (legendre φ) (Ioo (-1) 1) := by
  have hconv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) (legendre φ) := by
    refine ⟨convex_Ioo _ _, fun p hp q hq a b ha hb hab => ?_⟩
    refine ciSup_le fun x => ?_
    have h1 := le_leg hc hC p (Ioo_subset_Icc_self hp) x
    have h2 := le_leg hc hC q (Ioo_subset_Icc_self hq) x
    simp only [smul_eq_mul]
    have h1' := mul_le_mul_of_nonneg_left h1 ha
    have h2' := mul_le_mul_of_nonneg_left h2 hb
    have : φ x = a * φ x + b * φ x := by rw [← add_mul, hab, one_mul]
    nlinarith
  have hcont := hconv.continuousOn isOpen_Ioo
  refine ⟨hcont.aestronglyMeasurable measurableSet_Ioo, HasFiniteIntegral.of_bounded (C := max C (φ 0)) ?_⟩
  refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun p hp => ?_)
  have h1 := leg_le hc hC p (Ioo_subset_Icc_self hp)
  have h2 := le_leg hc hC p (Ioo_subset_Icc_self hp) 0
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, h1.trans (le_max_left _ _)⟩
  have := le_max_right C (φ 0)
  simp at h2; linarith

end

/-- constant part -/
noncomputable def k0 (p : ℝ) : ℝ := 1 + Real.log (1 - p) + Real.log (1 + p) - 2 * Real.log 2

lemma k0_int : IntervalIntegrable k0 volume (-1) 1 := by
  have h1 : IntervalIntegrable (fun p : ℝ => Real.log (1 - p)) volume (-1) 1 := by
    have := (intervalIntegral.intervalIntegrable_log' (a := 2) (b := 0)).comp_sub_left 1
    norm_num at this; exact this
  have h2 : IntervalIntegrable (fun p : ℝ => Real.log (1 + p)) volume (-1) 1 := by
    have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 2)).comp_add_left 1
    norm_num at this; exact this
  exact (((intervalIntegrable_const).add h1).add h2).sub intervalIntegrable_const

lemma k0_integral : ∫ p in (-1 : ℝ)..1, k0 p = -2 := by
  have h1 : IntervalIntegrable (fun p : ℝ => Real.log (1 - p)) volume (-1) 1 := by
    have := (intervalIntegral.intervalIntegrable_log' (a := 2) (b := 0)).comp_sub_left 1
    norm_num at this; exact this
  have h2 : IntervalIntegrable (fun p : ℝ => Real.log (1 + p)) volume (-1) 1 := by
    have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 2)).comp_add_left 1
    norm_num at this; exact this
  unfold k0
  rw [intervalIntegral.integral_sub (((intervalIntegrable_const).add h1).add h2) intervalIntegrable_const,
    intervalIntegral.integral_add ((intervalIntegrable_const).add h1) h2,
    intervalIntegral.integral_add intervalIntegrable_const h1,
    intervalIntegral.integral_comp_sub_left (fun x => Real.log x) 1,
    intervalIntegral.integral_comp_add_left (fun x => Real.log x) 1, integral_log, integral_log]
  norm_num; ring

/-- The main estimate, with the transport map built in. -/
lemma transport {φ : ℝ → ℝ} {C : ℝ} (hc : Continuous φ) (hC : ∀ x, |φ x - abs x| ≤ C) :
    ∃ (T T' : ℝ → ℝ), (∀ x, ∃ p ∈ Ioo (-1 : ℝ) 1, T p = x) ∧
      (∀ p ∈ Ioo (-1 : ℝ) 1, HasDerivAt T (T' p) p ∧ 0 < T' p ∧
        2 * T' p * Real.exp (-φ (T p)) = ∫ x, Real.exp (-φ x)) ∧
      ContinuousOn T' (Ioo (-1) 1) ∧
      ∃ P Q : ℝ → ℝ, (∀ x, P x ∈ Ioo (-1 : ℝ) 1 ∧ Q x ∈ Ioo (-1 : ℝ) 1) ∧ Tendsto P atTop (𝓝 1) ∧
        Tendsto Q atTop (𝓝 (-1)) ∧
        Tendsto (fun x => (1 - P x ^ 2) * T (P x) / 2 - (1 - Q x ^ 2) * T (Q x) / 2) atTop (𝓝 0) := by
  set f : ℝ → ℝ := fun x => Real.exp (-φ x) with hf
  have hfc : Continuous f := by fun_prop
  have hfi : Integrable f := int_exp hc hC
  have hfp : ∀ x, 0 < f x := fun x => Real.exp_pos _
  set Z := ∫ x, f x with hZ
  have hZp : 0 < Z := integral_pos_of_integrable_nonneg_nonzero (x := 0) hfc hfi (fun x => (hfp x).le) (hfp 0).ne'
  set G : ℝ → ℝ := fun x => ∫ t in Iic x, f t with hG
  have hGd : ∀ x, HasStrictDerivAt G (f x) x := by
    intro x
    have h := intervalIntegral.integral_hasStrictDerivAt_right (a := 0) (b := x) (hfc.intervalIntegrable _ _)
      (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt
    have h' := h.const_add (G 0)
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [hG]
    rw [← intervalIntegral.integral_Iic_sub_Iic hfi.integrableOn hfi.integrableOn]; ring
  have hGm : StrictMono G := strictMono_of_deriv_pos fun x => by rw [(hGd x).hasDerivAt.deriv]; exact hfp x
  have hGcompl : ∀ x, Z - G x = ∫ t in Ioi x, f t := by
    intro x
    have := integral_add_compl (s := Iic x) measurableSet_Iic hfi
    rw [compl_Iic] at this; simp only [hG]; linarith
  have hexpT : ∀ x, 0 ≤ x → Z - G x ≤ Real.exp C * Real.exp (-x) := by
    intro x hx
    rw [hGcompl, ← integral_exp_neg_Ioi x, ← integral_const_mul]
    refine setIntegral_mono_on hfi.integrableOn ((integrableOn_exp_neg_Ioi x).const_mul _) measurableSet_Ioi ?_
    intro t ht
    rw [← Real.exp_add, Real.exp_le_exp]
    have := (abs_le.1 (hC t)).1
    rw [abs_of_pos (lt_of_le_of_lt hx ht)] at this; linarith
  have hexpB : ∀ x, 0 ≤ x → G (-x) ≤ Real.exp C * Real.exp (-x) := by
    intro x hx
    simp only [hG]
    rw [← integral_exp_Iic (-x), ← integral_const_mul]
    refine setIntegral_mono_on hfi.integrableOn ((integrableOn_exp_Iic _).const_mul _) measurableSet_Iic ?_
    intro t ht
    rw [← Real.exp_add, Real.exp_le_exp]
    have := (abs_le.1 (hC t)).1
    have ht' : t ≤ 0 := le_trans ht (by linarith)
    rw [abs_of_nonpos ht'] at this; linarith
  have hG0 : ∀ x, 0 < G x := fun x => by
    have h1 : 0 ≤ G (x - 1) := setIntegral_nonneg measurableSet_Iic fun t _ => (hfp t).le
    exact h1.trans_lt (hGm (by linarith))
  have hG1 : ∀ x, G x < Z := fun x => by
    have h1 : 0 ≤ Z - G (x + 1) := by
      rw [hGcompl]; exact setIntegral_nonneg measurableSet_Ioi fun t _ => (hfp t).le
    have := hGm (show x < x + 1 by linarith); linarith
  have hexp0 : Tendsto (fun x : ℝ => Real.exp C * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (Real.exp C)
  have hGT : Tendsto (fun x => Z - G x) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
      (Eventually.of_forall fun x => by linarith [hG1 x]) ((eventually_ge_atTop 0).mono hexpT)
  have hGB : Tendsto (fun x => G (-x)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
      (Eventually.of_forall fun x => (hG0 _).le) ((eventually_ge_atTop 0).mono hexpB)
  -- the quantile map
  set g := Function.invFun G with hg
  have hgG : ∀ x, g (G x) = x := Function.leftInverse_invFun hGm.injective
  let q : ℝ → ℝ := fun x => 2 * G x / Z - 1
  have hq : ∀ x, q x ∈ Ioo (-1 : ℝ) 1 := by
    intro x
    have h1 := hG0 x; have h2 := hG1 x
    have h3 : 0 < 2 * G x / Z := by positivity
    have h4 : 2 * G x / Z < 2 := by rw [div_lt_iff₀ hZp]; linarith
    exact ⟨by simp only [q]; linarith, by simp only [q]; linarith⟩
  have hTq : ∀ x, Z * (1 + q x) / 2 = G x := by intro x; simp only [q]; field_simp; ring
  have hsurj : ∀ p ∈ Ioo (-1 : ℝ) 1, ∃ x, q x = p := by
    intro p hp
    have hGc : Continuous G := continuous_iff_continuousAt.2 fun x => (hGd x).hasDerivAt.continuousAt
    have hy : 0 < Z * (1 + p) / 2 := by have := hp.1; have : 0 < 1 + p := by linarith
                                        positivity
    have hy2 : Z * (1 + p) / 2 < Z := by nlinarith [hp.2]
    obtain ⟨a, ha⟩ := (hGB.eventually (gt_mem_nhds hy)).exists
    obtain ⟨b, hb⟩ := (hGT.eventually (gt_mem_nhds (sub_pos.2 hy2))).exists
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hGc ⟨_, ha.le⟩
      ⟨b, show Z * (1 + p) / 2 ≤ G b by linarith⟩
    exact ⟨x, by simp only [q, hx]; field_simp; ring⟩
  let T : ℝ → ℝ := fun p => g (Z * (1 + p) / 2)
  have hT : ∀ x, T (q x) = x := fun x => by simp only [T, hTq, hgG]
  have hTd : ∀ p ∈ Ioo (-1 : ℝ) 1, HasDerivAt T (Z / 2 * Real.exp (φ (T p))) p := by
    intro p hp
    obtain ⟨x, rfl⟩ := hsurj p hp
    rw [hT]
    have h1 := (hGd x).to_local_left_inverse (hfp x).ne' (Eventually.of_forall hgG)
    have h2 : HasDerivAt (fun p : ℝ => Z * (1 + p) / 2) (Z / 2) (q x) := by
      have := (((hasDerivAt_id (q x)).const_add 1).const_mul Z).div_const 2
      simpa using this
    have h3 := HasDerivAt.comp (q x) (by rw [hTq]; exact h1.hasDerivAt) h2
    refine h3.congr_deriv ?_
    simp only [hf, Real.exp_neg, inv_inv]; ring
  refine ⟨T, fun p => Z / 2 * Real.exp (φ (T p)), fun x => ⟨q x, hq x, hT x⟩, fun p hp => ⟨hTd p hp, by positivity, ?_⟩,
    ?_, fun x => q x, fun x => q (-x), fun x => ⟨hq _, hq _⟩, ?_, ?_, ?_⟩
  · rw [mul_assoc, mul_assoc, ← Real.exp_add]; simp; ring
  · have : ContinuousOn T (Ioo (-1) 1) := fun p hp => (hTd p hp).continuousAt.continuousWithinAt
    fun_prop
  · have : Tendsto (fun x => 1 - 2 / Z * (Z - G x)) atTop (𝓝 (1 - 2 / Z * 0)) := (hGT.const_mul _).const_sub _
    rw [mul_zero, sub_zero] at this
    refine this.congr fun x => ?_
    simp only [q]; field_simp; ring
  · have : Tendsto (fun x => 2 / Z * G (-x) - 1) atTop (𝓝 (2 / Z * 0 - 1)) := (hGB.const_mul _).sub_const _
    rw [mul_zero, zero_sub] at this
    refine this.congr fun x => ?_
    simp only [q]; ring
  · simp only [hT]
    have hx0 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hx1 : Tendsto (fun x : ℝ => 4 / Z * Real.exp C * (x * Real.exp (-x))) atTop (𝓝 0) := by
      simpa using hx0.const_mul (4 / Z * Real.exp C)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx1 ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with x hx
      have a1 : 0 ≤ 1 - q x ^ 2 := by nlinarith [(hq x).1, (hq x).2]
      have a2 : 0 ≤ 1 - q (-x) ^ 2 := by nlinarith [(hq (-x)).1, (hq (-x)).2]
      nlinarith [mul_nonneg a1 hx, mul_nonneg a2 hx]
    · filter_upwards [eventually_ge_atTop 0] with x hx
      have a1 : 1 - q x ^ 2 ≤ 4 / Z * (Real.exp C * Real.exp (-x)) := by
        have h1 : 1 - q x ^ 2 ≤ 2 * (1 - q x) := by nlinarith [(hq x).1, (hq x).2]
        have h2 : 2 * (1 - q x) = 4 / Z * (Z - G x) := by simp only [q]; field_simp; ring
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hexpT x hx) (by positivity))
      have a2 : 1 - q (-x) ^ 2 ≤ 4 / Z * (Real.exp C * Real.exp (-x)) := by
        have h1 : 1 - q (-x) ^ 2 ≤ 2 * (1 + q (-x)) := by nlinarith [(hq (-x)).1, (hq (-x)).2]
        have h2 : 2 * (1 + q (-x)) = 4 / Z * G (-x) := by simp only [q]; field_simp; ring
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hexpB x hx) (by positivity))
      have b1 := mul_le_mul_of_nonneg_right a1 hx
      have b2 := mul_le_mul_of_nonneg_right a2 hx
      have e : 4 / Z * (Real.exp C * Real.exp (-x)) * x = 4 / Z * Real.exp C * (x * Real.exp (-x)) := by ring
      rw [e] at b1 b2
      linarith

/-- The deficit. -/
noncomputable def kk (T' : ℝ → ℝ) (p : ℝ) : ℝ := T' p * (1 - p ^ 2) / 2 - 1 - Real.log (T' p * (1 - p ^ 2) / 2)

lemma kk_nonneg (T' : ℝ → ℝ) (p : ℝ) (hp : p ∈ Ioo (-1 : ℝ) 1) (h : 0 < T' p) : 0 ≤ kk T' p := by
  have h1 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have := Real.log_le_sub_one_of_pos (show 0 < T' p * (1 - p ^ 2) / 2 by positivity)
  unfold kk; linarith

lemma key {φ : ℝ → ℝ} (hm : IsMetric φ) (hv : VolumeNormalized φ) :
    height φ ≤ 2 + 2 * Real.log Real.pi ∧
      (height φ = 2 + 2 * Real.log Real.pi → ∃ a, ∀ x, φ x = fubiniStudy (x - a)) := by
  have hc := hm.1
  obtain ⟨C, hC⟩ := metric_bound hm
  obtain ⟨T, T', hsurj, hT, hT'c, P, Q, hPQ, hP, hQ, hB⟩ := transport hc hC
  have hpi := Real.pi_pos
  have hZ : ∫ x, Real.exp (-φ x) = Real.pi⁻¹ := by
    unfold VolumeNormalized at hv; field_simp; linarith
  rw [hZ] at hT
  -- pointwise
  have hφT : ∀ p ∈ Ioo (-1 : ℝ) 1, φ (T p) = Real.log 2 + Real.log (T' p) + Real.log Real.pi := by
    intro p hp
    obtain ⟨_, h1, h2⟩ := hT p hp
    have := congrArg Real.log h2
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul two_ne_zero h1.ne', Real.log_exp,
      Real.log_inv] at this
    linarith
  set g : ℝ → ℝ := fun p => legendre φ p - k0 p + Real.log Real.pi with hg
  set B' : ℝ → ℝ := fun p => -p * T p + (1 - p ^ 2) * T' p / 2 with hB'
  have hpt : ∀ p ∈ Ioo (-1 : ℝ) 1, kk T' p ≤ g p + B' p := by
    intro p hp
    have h1 := le_leg hc hC p (Ioo_subset_Icc_self hp) (T p)
    rw [hφT p hp] at h1
    have h2 := (hT p hp).2.1
    have a1 : 0 < 1 - p := by linarith [hp.2]
    have a2 : 0 < 1 + p := by linarith [hp.1]
    have h3 : Real.log (T' p * (1 - p ^ 2) / 2) =
        Real.log (T' p) + (Real.log (1 - p) + Real.log (1 + p)) - Real.log 2 := by
      rw [show 1 - p ^ 2 = (1 - p) * (1 + p) by ring, Real.log_div (by positivity) two_ne_zero,
        Real.log_mul h2.ne' (by positivity), Real.log_mul a1.ne' a2.ne']
    simp only [kk, hg, hB', k0, h3]
    linarith
  have hTc : ContinuousOn T (Ioo (-1) 1) := fun p hp => (hT p hp).1.continuousAt.continuousWithinAt
  have hB'c : ContinuousOn B' (Ioo (-1) 1) := by simp only [hB']; fun_prop
  have hkc : ContinuousOn (kk T') (Ioo (-1) 1) := by
    unfold kk
    refine ContinuousOn.sub (by fun_prop) (ContinuousOn.log (by fun_prop) fun p hp => ?_)
    have h1 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
    have := (hT p hp).2.1
    positivity
  have hgi : IntervalIntegrable g volume (-1) 1 := by
    have h1 : IntervalIntegrable (legendre φ) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]; exact leg_int hc hC
    exact (h1.sub k0_int).add intervalIntegrable_const
  have hgI : ∫ p in (-1 : ℝ)..1, g p = -height φ + 2 + 2 * Real.log Real.pi := by
    have h1 : IntervalIntegrable (legendre φ) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]; exact leg_int hc hC
    simp only [hg]
    rw [intervalIntegral.integral_add (h1.sub k0_int) intervalIntegrable_const,
      intervalIntegral.integral_sub h1 k0_int, k0_integral, height, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hlim : Tendsto (fun x => (∫ p in (Q x)..(P x), g p) +
      ((1 - P x ^ 2) * T (P x) / 2 - (1 - Q x ^ 2) * T (Q x) / 2)) atTop
      (𝓝 (-height φ + 2 + 2 * Real.log Real.pi)) := by
    have hprim : ContinuousOn (fun y => ∫ p in (-1 : ℝ)..y, g p) (Icc (-1) 1) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := -1) (b := 1) (f := g)
        (by rw [uIcc_of_le (by norm_num)]; rwa [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)] at hgi)
      rwa [uIcc_of_le (by norm_num)] at this
    have e : ∀ x, ∫ p in (Q x)..(P x), g p = (∫ p in (-1 : ℝ)..(P x), g p) - ∫ p in (-1 : ℝ)..(Q x), g p := by
      intro x
      have hi : ∀ y ∈ Ioo (-1 : ℝ) 1, IntervalIntegrable g volume (-1) y := fun y hy =>
        hgi.mono_set (by rw [uIcc_of_le hy.1.le, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right hy.2.le)
      rw [intervalIntegral.integral_interval_sub_left (hi _ (hPQ x).1) (hi _ (hPQ x).2)]
    have l1 : Tendsto (fun x => ∫ p in (-1 : ℝ)..(P x), g p) atTop (𝓝 (∫ p in (-1 : ℝ)..1, g p)) :=
      (hprim 1 (by norm_num)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hP, Eventually.of_forall fun x => Ioo_subset_Icc_self (hPQ x).1⟩)
    have l2 : Tendsto (fun x => ∫ p in (-1 : ℝ)..(Q x), g p) atTop (𝓝 (∫ p in (-1 : ℝ)..(-1), g p)) :=
      (hprim (-1) (by norm_num)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hQ, Eventually.of_forall fun x => Ioo_subset_Icc_self (hPQ x).2⟩)
    have := (l1.sub l2).add hB
    rw [hgI, intervalIntegral.integral_same, sub_zero, add_zero] at this
    exact this.congr fun x => by rw [e]
  have hmain : ∀ a b : ℝ, -1 < a → a ≤ b → b < 1 →
      ∫ p in a..b, kk T' p ≤ -height φ + 2 + 2 * Real.log Real.pi := by
    intro a b ha hab hb
    refine ge_of_tendsto hlim ?_
    filter_upwards [hP.eventually (lt_mem_nhds hb), hQ.eventually (gt_mem_nhds ha)] with x h1 h2
    have hQP : Q x ≤ P x := by linarith
    have hsub : Icc (Q x) (P x) ⊆ Ioo (-1) 1 := fun y hy =>
      ⟨(hPQ x).2.1.trans_le hy.1, hy.2.trans_lt (hPQ x).1.2⟩
    have hki : IntervalIntegrable (kk T') volume (Q x) (P x) :=
      (hkc.mono (by rw [uIcc_of_le hQP]; exact hsub)).intervalIntegrable
    have hBi : IntervalIntegrable B' volume (Q x) (P x) :=
      (hB'c.mono (by rw [uIcc_of_le hQP]; exact hsub)).intervalIntegrable
    have hgi' : IntervalIntegrable g volume (Q x) (P x) :=
      hgi.mono_set (by rw [uIcc_of_le hQP, uIcc_of_le (by norm_num)]; exact hsub.trans Ioo_subset_Icc_self)
    have s1 : ∫ p in a..b, kk T' p ≤ ∫ p in (Q x)..(P x), kk T' p := by
      refine intervalIntegral.integral_mono_interval h2.le hab h1.le ?_ hki
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun p hp => ?_)
      have hp' := hsub (Ioc_subset_Icc_self hp)
      exact kk_nonneg T' p hp' (hT p hp').2.1
    have s2 : ∫ p in (Q x)..(P x), kk T' p ≤ ∫ p in (Q x)..(P x), (g p + B' p) :=
      intervalIntegral.integral_mono_on hQP hki (hgi'.add hBi) fun p hp => hpt p (hsub hp)
    have s3 : ∫ p in (Q x)..(P x), B' p =
        (1 - P x ^ 2) * T (P x) / 2 - (1 - Q x ^ 2) * T (Q x) / 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun p => (1 - p ^ 2) * T p / 2) ?_ hBi
      intro p hp
      rw [uIcc_of_le hQP] at hp
      have d1 := (((hasDerivAt_pow 2 p).const_sub 1).mul (hT p (hsub hp)).1).div_const 2
      refine d1.congr_deriv ?_
      simp only [hB']; push_cast; ring
    rw [intervalIntegral.integral_add hgi' hBi, s3] at s2
    exact s1.trans s2
  constructor
  · have := hmain 0 0 (by norm_num) le_rfl (by norm_num)
    rw [intervalIntegral.integral_same] at this; linarith
  · intro heq
    have hk0 : ∀ p ∈ Ioo (-1 : ℝ) 1, kk T' p = 0 := by
      intro p hp
      by_contra hne
      have hpos := lt_of_le_of_ne (kk_nonneg T' p hp (hT p hp).2.1) (Ne.symm hne)
      obtain ⟨a, ha1, ha2⟩ := exists_between hp.1
      obtain ⟨b, hb1, hb2⟩ := exists_between hp.2
      have hsub : Icc a b ⊆ Ioo (-1) 1 := fun y hy => ⟨ha1.trans_le hy.1, hy.2.trans_lt hb2⟩
      have h1 := hmain a b ha1 (ha2.trans hb1).le hb2
      have h2 : 0 < ∫ p in a..b, kk T' p :=
        intervalIntegral.integral_pos (ha2.trans hb1) (hkc.mono hsub)
          (fun y hy => kk_nonneg T' y (hsub (Ioc_subset_Icc_self hy)) (hT y (hsub (Ioc_subset_Icc_self hy))).2.1)
          ⟨p, ⟨ha2.le, hb1.le⟩, hpos⟩
      linarith
    have hT'v : ∀ p ∈ Ioo (-1 : ℝ) 1, T' p = 2 / (1 - p ^ 2) := by
      intro p hp
      have h1 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
      have h2 := (hT p hp).2.1
      have h3 : T' p * (1 - p ^ 2) / 2 = 1 := by
        by_contra hne
        have := Real.log_lt_sub_one_of_pos (show 0 < T' p * (1 - p ^ 2) / 2 by positivity) hne
        have h4 := hk0 p hp
        unfold kk at h4; linarith
      field_simp at h3 ⊢; linarith
    have hconst : ∀ p ∈ Ioo (-1 : ℝ) 1, T p - (Real.log (1 + p) - Real.log (1 - p)) =
        T 0 - (Real.log (1 + 0) - Real.log (1 - 0)) := by
      intro p hp
      refine (convex_Ioo (-1 : ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (f := fun p => T p - (Real.log (1 + p) - Real.log (1 - p))) ?_ ?_ hp (by norm_num)
      all_goals
        intro y hy
        have a1 : 1 - y ≠ 0 := by linarith [hy.2]
        have a2 : 1 + y ≠ 0 := by linarith [hy.1]
        have a3 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
        have d := (hT y hy).1.sub ((((hasDerivAt_id y).const_add 1).log a2).sub
          (((hasDerivAt_id y).const_sub 1).log a1))
        have d0 : HasDerivAt (fun p => T p - (Real.log (1 + p) - Real.log (1 - p))) 0 y := by
          refine d.congr_deriv ?_
          rw [hT'v y hy]; simp only [id]
          rw [show 1 - y ^ 2 = (1 - y) * (1 + y) by ring]
          field_simp; ring
      · exact d0.differentiableAt.differentiableWithinAt
      · have := d0.hasFDerivAt.hasFDerivWithinAt (s := Ioo (-1) 1)
        rw [this.fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hy)]; ext; simp
    refine ⟨T 0, fun x => ?_⟩
    obtain ⟨p, hp, rfl⟩ := hsurj x
    have h1 : 0 < 1 - p := by linarith [hp.2]
    have h2 : 0 < 1 + p := by linarith [hp.1]
    have hy : T p - T 0 = Real.log ((1 + p) / (1 - p)) := by
      have := hconst p hp
      rw [Real.log_div h2.ne' h1.ne']; simp at this ⊢; linarith
    rw [hφT p hp, hT'v p hp, hy, fubiniStudy]
    have hcs : (2 * Real.cosh (Real.log ((1 + p) / (1 - p)) / 2)) ^ 2 = 2 * (2 / (1 - p ^ 2)) := by
      have e1 := Real.cosh_sq (Real.log ((1 + p) / (1 - p)) / 2)
      have e2 := Real.cosh_two_mul (Real.log ((1 + p) / (1 - p)) / 2)
      rw [mul_div_cancel₀ _ two_ne_zero, Real.cosh_log (by positivity)] at e2
      have e3 : Real.cosh (Real.log ((1 + p) / (1 - p)) / 2) ^ 2 =
        (((1 + p) / (1 - p) + ((1 + p) / (1 - p))⁻¹) / 2 + 1) / 2 := by linarith
      rw [mul_pow, e3, show 1 - p ^ 2 = (1 - p) * (1 + p) by ring]
      field_simp; ring
    have : 2 * Real.log (2 * Real.cosh (Real.log ((1 + p) / (1 - p)) / 2)) =
        Real.log 2 + Real.log (2 / (1 - p ^ 2)) := by
      have h3 : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
      rw [← Real.log_mul two_ne_zero (by positivity), ← hcs, Real.log_pow]; norm_num
    linarith

lemma fs_metric : IsMetric fubiniStudy := by
  have hpos : ∀ x : ℝ, 0 < 2 * Real.cosh (x / 2) := fun x => by have := Real.cosh_pos (x / 2); positivity
  have e : ∀ x : ℝ, fubiniStudy x - abs x = 2 * Real.log (1 + Real.exp (-abs x)) + Real.log Real.pi := by
    intro x
    have h : 2 * Real.cosh (x / 2) = Real.exp (abs x / 2) * (1 + Real.exp (-abs x)) := by
      rw [← Real.cosh_abs, abs_div, abs_two, Real.cosh_eq, mul_add, ← Real.exp_add]
      ring_nf
    rw [fubiniStudy, h, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]; ring
  have hc : Continuous fubiniStudy := by
    unfold fubiniStudy
    refine Continuous.add (continuous_const.mul (Continuous.log (by fun_prop) fun x => (hpos x).ne')) continuous_const
  have hl : ∀ l : Filter ℝ, Tendsto (fun x : ℝ => abs x) l atTop →
      Tendsto (fun x => fubiniStudy x - abs x) l (𝓝 (2 * Real.log (1 + 0) + Real.log Real.pi)) := by
    intro l hl
    simp_rw [e]
    have h1 : Tendsto (fun x => 1 + Real.exp (-abs x)) l (𝓝 (1 + 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hl).const_add 1
    exact ((h1.log (by norm_num)).const_mul 2).add_const _
  exact ⟨hc, ⟨_, hl _ tendsto_abs_atTop_atTop⟩, _, hl _ tendsto_abs_atBot_atTop⟩

lemma fs_vol : VolumeNormalized fubiniStudy := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC⟩ := metric_bound fs_metric
  have hi := int_exp fs_metric.1 hC
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.pi⁻¹ * (1 + Real.exp (-x))⁻¹) (Real.exp (-fubiniStudy x)) x := by
    intro x
    have h0 : 1 + Real.exp (-x) ≠ 0 := by positivity
    have d := ((((hasDerivAt_neg x).exp).const_add 1).inv h0).const_mul Real.pi⁻¹
    refine d.congr_deriv ?_
    have hpos : 0 < 2 * Real.cosh (x / 2) := by have := Real.cosh_pos (x / 2); positivity
    have h1 : Real.exp (-fubiniStudy x) = ((2 * Real.cosh (x / 2)) ^ 2)⁻¹ * Real.pi⁻¹ := by
      have : -fubiniStudy x = Real.log (((2 * Real.cosh (x / 2)) ^ 2)⁻¹ * Real.pi⁻¹) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_inv, Real.log_pow, fubiniStudy]
        push_cast; ring
      rw [this, Real.exp_log (by positivity)]
    have h2 : 2 * Real.cosh (x / 2) = Real.exp (x / 2) * (1 + Real.exp (-x)) := by
      rw [Real.cosh_eq, mul_add, ← Real.exp_add]; ring_nf
    have h3 : Real.exp (-x) = (Real.exp (x / 2) ^ 2)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    rw [h1, h2, h3]
    have := Real.exp_pos (x / 2)
    field_simp
  have l1 : Tendsto (fun x : ℝ => Real.pi⁻¹ * (1 + Real.exp (-x))⁻¹) atTop (𝓝 (Real.pi⁻¹ * (1 + 0)⁻¹)) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.const_add 1).inv₀ (by norm_num)).const_mul _
  have l2 : Tendsto (fun x : ℝ => Real.pi⁻¹ * (1 + Real.exp (-x))⁻¹) atBot (𝓝 (Real.pi⁻¹ * 0)) := by
    refine Tendsto.const_mul _ (tendsto_inv_atTop_zero.comp ?_)
    exact tendsto_atTop_add_const_left _ _ (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  have := integral_of_hasDerivAt_of_tendsto hd hi l2 l1
  unfold VolumeNormalized
  rw [this]; field_simp; norm_num

lemma fs_height : 2 + 2 * Real.log Real.pi ≤ height fubiniStudy := by
  obtain ⟨C, hC⟩ := metric_bound fs_metric
  set u : ℝ → ℝ := fun p => (1 + p) * Real.log (1 + p) + (1 - p) * Real.log (1 - p) - 2 * Real.log 2 -
    Real.log Real.pi with hu
  have hml : Continuous fun x : ℝ => x * Real.log x := Real.continuous_mul_log
  have c1 : Continuous fun p : ℝ => (1 + p) * Real.log (1 + p) := hml.comp (continuous_const.add continuous_id)
  have c2 : Continuous fun p : ℝ => (1 - p) * Real.log (1 - p) := hml.comp (continuous_const.sub continuous_id)
  have huc : Continuous u := ((c1.add c2).sub continuous_const).sub continuous_const
  have hle : ∀ p ∈ Ioo (-1 : ℝ) 1, legendre fubiniStudy p ≤ u p := by
    intro p hp
    have h1 : 0 < 1 - p := by linarith [hp.2]
    have h2 : 0 < 1 + p := by linarith [hp.1]
    refine ciSup_le fun x => ?_
    set S := 2 * Real.cosh (x / 2) with hS
    have hSp : 0 < S := by have := Real.cosh_pos (x / 2); positivity
    have hSe : S = Real.exp (x / 2) + Real.exp (-(x / 2)) := by rw [hS, Real.cosh_eq]; ring
    have t1 := Real.log_le_sub_one_of_pos (show 0 < Real.exp (x / 2) * 2 / ((1 + p) * S) by positivity)
    have t2 := Real.log_le_sub_one_of_pos (show 0 < Real.exp (-(x / 2)) * 2 / ((1 - p) * S) by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) two_ne_zero, Real.log_exp,
      Real.log_mul (by positivity) (by positivity)] at t1 t2
    have t1' := mul_le_mul_of_nonneg_left t1 h2.le
    have t2' := mul_le_mul_of_nonneg_left t2 h1.le
    have e1 : (1 + p) * (Real.exp (x / 2) * 2 / ((1 + p) * S) - 1) = 2 * (Real.exp (x / 2) / S) - (1 + p) := by
      field_simp
    have e2 : (1 - p) * (Real.exp (-(x / 2)) * 2 / ((1 - p) * S) - 1) =
        2 * (Real.exp (-(x / 2)) / S) - (1 - p) := by field_simp
    have e3 : Real.exp (x / 2) / S + Real.exp (-(x / 2)) / S = 1 := by
      rw [← add_div, ← hSe, div_self hSp.ne']
    rw [e1] at t1'; rw [e2] at t2'
    simp only [fubiniStudy, ← hS, hu]
    nlinarith
  have hint : ∫ p in (-1 : ℝ)..1, u p = -2 - 2 * Real.log Real.pi := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := -1) (b := 1) (f' := u)
      (f := fun p => (1 + p) / 2 * ((1 + p) * Real.log (1 + p)) - (1 + p) ^ 2 / 4 -
        (1 - p) / 2 * ((1 - p) * Real.log (1 - p)) + (1 - p) ^ 2 / 4 - (2 * Real.log 2 + Real.log Real.pi) * p)
      (by norm_num) (by fun_prop) ?_ (huc.intervalIntegrable _ _)
    · rw [this]; norm_num; ring
    · intro y hy
      have a1 : 1 - y ≠ 0 := by linarith [hy.2]
      have a2 : 1 + y ≠ 0 := by linarith [hy.1]
      have i1 := (hasDerivAt_id y).const_add 1
      have i2 := (hasDerivAt_id y).const_sub 1
      have d := ((((i1.div_const 2).mul (i1.mul (i1.log a2))).sub ((i1.pow 2).div_const 4)).sub
        ((i2.div_const 2).mul (i2.mul (i2.log a1)))).add ((i2.pow 2).div_const 4) |>.sub
        ((hasDerivAt_id y).const_mul (2 * Real.log 2 + Real.log Real.pi))
      refine d.congr_deriv ?_
      have b1 : (1 + y) * (1 / (1 + y)) = 1 := by field_simp
      have b2 : (1 - y) * (-1 / (1 - y)) = -1 := by field_simp
      simp only [id, hu, Pi.mul_apply, b1, b2]
      push_cast
      ring
  have hli : IntervalIntegrable (legendre fubiniStudy) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]; exact leg_int fs_metric.1 hC
  have := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hli (huc.intervalIntegrable _ _) hle
  rw [hint] at this
  unfold height; linarith

end HeightProof

open HeightProof OMA.S_arxiv_2205_00730_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_00730_c2.main := by
  have hfs : height fubiniStudy = 2 + 2 * Real.log Real.pi :=
    le_antisymm (key fs_metric fs_vol).1 fs_height
  refine ⟨fun φ hm hv => ?_, fs_metric, fs_vol, hfs⟩
  rw [hfs]; exact key hm hv
