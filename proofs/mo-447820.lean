import OMAStatements.S_mo_447820
import Mathlib

namespace OMA_H_O
open OMA.S_mo_447820 Complex MeasureTheory Set Matrix
open ProbabilityTheory hiding beta
open scoped ENNReal ComplexOrder

lemma rho_apply (t w : ℝ) (i j : Fin 3) : rho t w i j =
    (6:ℂ)⁻¹ * ((if i = j then 1 else 0) +
      exp (I * ((alpha i - alpha j : ℝ) : ℂ) * t + I * ((beta i - beta j : ℝ) : ℂ) * w)) := by
  have h : phase t w i * star (phase t w j) =
      exp (I * ((alpha i - alpha j : ℝ) : ℂ) * t + I * ((beta i - beta j : ℝ) : ℂ) * w) := by
    unfold phase
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, conj_I, conj_ofReal]
    push_cast
    ring
  rw [← h]
  simp [rho, Matrix.vecMulVec_apply, Matrix.one_apply]

lemma e10 (t w : ℝ) : 6 * rho t w 1 0 = exp (I * t) := by
  rw [rho_apply]; simp [alpha, beta]

lemma e20 (t w : ℝ) : 6 * rho t w 2 0 = exp (I * w) := by
  rw [rho_apply]; simp [alpha, beta]

lemma diff_rho (i j : Fin 3) : ContDiff ℝ 2 (fun p : ℝ × ℝ => rho p.1 p.2 i j) := by
  simp only [rho_apply]
  have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1 : ℂ)) := ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.2 : ℂ)) := ofRealCLM.contDiff.comp contDiff_snd
  exact contDiff_const.mul (contDiff_const.add
    ((contDiff_const.mul h1).add (contDiff_const.mul h2)).cexp)

lemma pd (t w : ℝ) : (rho t w).PosDef := by
  have h := (Matrix.PosDef.one (n := Fin 3) (R := ℂ)).add_posSemidef
    (Matrix.posSemidef_vecMulVec_self_star (phase t w))
  have h6 : (0:ℂ) < (6:ℂ)⁻¹ := by
    have : (0:ℝ) < (6:ℝ)⁻¹ := by norm_num
    have h7 := Complex.zero_lt_real.2 this
    simpa using h7
  exact h.smul h6

lemma tr (t w : ℝ) : (rho t w).trace = 1 := by
  simp [Matrix.trace, Fin.sum_univ_three, rho_apply]
  norm_num

lemma diffusion_apply (X : Mat) (i j : Fin 3) :
    diffusion X i j = I * ((beta i - beta j : ℝ) : ℂ) * X i j := by
  have h : noise + noiseᴴ = 0 := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [noise]
    · simp [noise, hab, Ne.symm hab]
  unfold diffusion
  rw [h]
  simp [noise, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

lemma drift_apply (X : Mat) (i j : Fin 3) :
    drift X i j = I * ((alpha i - alpha j : ℝ) : ℂ) * X i j
      + (2:ℂ)⁻¹ * (-((beta i - beta j : ℝ) : ℂ)^2 * X i j) := by
  unfold drift
  simp [noise, hamiltonian, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  ring_nf
  simp only [I_sq]
  ring

lemma diffusion_ne (t w : ℝ) : diffusion (rho t w) ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h 2) 0
  rw [diffusion_apply] at h1
  have h2 := e20 t w
  have h3 : rho t w 2 0 = 0 := by simpa [beta] using h1
  rw [h3, mul_zero] at h2
  exact Complex.exp_ne_zero _ h2.symm

lemma hexp (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => exp (a * u + b)) (a * exp (a * t + b)) t := by
  have h := (((hasDerivAt_id (t:ℂ)).const_mul a).add_const b).cexp.comp_ofReal
  simpa [mul_comm] using h

lemma dt (t w : ℝ) (i j : Fin 3) : HasDerivAt (fun u : ℝ => rho u w i j)
    (I * ((alpha i - alpha j : ℝ) : ℂ) * rho t w i j) t := by
  simp only [rho_apply]
  refine (((hexp (I * ((alpha i - alpha j : ℝ) : ℂ))
    (I * ((beta i - beta j : ℝ) : ℂ) * w) t).const_add
      (if i = j then (1:ℂ) else 0)).const_mul (6:ℂ)⁻¹).congr_deriv ?_
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]; ring

lemma dw (t w : ℝ) (i j : Fin 3) : HasDerivAt (fun u : ℝ => rho t u i j)
    (I * ((beta i - beta j : ℝ) : ℂ) * rho t w i j) w := by
  simp only [rho_apply, add_comm (I * ((alpha i - alpha j : ℝ) : ℂ) * (t:ℂ))]
  refine (((hexp (I * ((beta i - beta j : ℝ) : ℂ))
    (I * ((alpha i - alpha j : ℝ) : ℂ) * t) w).const_add
      (if i = j then (1:ℂ) else 0)).const_mul (6:ℂ)⁻¹).congr_deriv ?_
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]; ring

lemma dww (t w : ℝ) (i j : Fin 3) : HasDerivAt (deriv (fun u : ℝ => rho t u i j))
    (-((beta i - beta j : ℝ) : ℂ)^2 * rho t w i j) w := by
  have h : deriv (fun u : ℝ => rho t u i j) =
      fun u => I * ((beta i - beta j : ℝ) : ℂ) * rho t u i j :=
    funext fun u => (dw t u i j).deriv
  rw [h]
  refine ((dw t w i j).const_mul (I * ((beta i - beta j : ℝ) : ℂ))).congr_deriv ?_
  linear_combination (((beta i - beta j : ℝ) : ℂ)^2 * rho t w i j) * I_sq

noncomputable def R (t w : ℝ) : State := ⟨fun i j => rho t w i j, (pd t w).posSemidef, tr t w⟩

lemma R_cont (t : ℝ) : Continuous (R t) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h : Continuous (fun w : ℝ => rho t w i j) := by
    simp only [rho_apply]
    fun_prop
  exact h

lemma R_meas (t : ℝ) : Measurable (R t) := (R_cont t).measurable

lemma law_prob (t : ℝ) : IsProbabilityMeasure (law R t) :=
  Measure.isProbabilityMeasure_map (R_meas t).aemeasurable

lemma law_zero : law R 0 = Measure.dirac (R 0 0) := by
  rw [law, Real.toNNReal_zero, gaussianReal_zero_var]
  exact Measure.map_dirac' (R_meas 0) 0

lemma ent_meas (i j : Fin 3) : Measurable (fun X : State => 6 * X.val i j) := by
  have : Measurable (fun X : State => X.val i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtype_coe)
  exact this.const_mul 6

lemma zp_meas (k : ℤ) : Measurable (fun z : ℂ => z ^ k) := by
  cases k with
  | ofNat n => simpa using (measurable_id (α := ℂ)).pow_const n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact ((measurable_id (α := ℂ)).pow_const (n+1)).inv

lemma four (k l : ℤ) (t : ℝ) (ht : 0 ≤ t) :
    OMA.S_mo_447820.fourier R k l t = exp (((k:ℂ) * I - (l:ℂ)^2 / 2) * t) := by
  unfold OMA.S_mo_447820.fourier law
  have hm : Measurable (fun X : State => (6 * X.val 1 0) ^ k * (6 * X.val 2 0) ^ l) :=
    ((zp_meas k).comp (ent_meas 1 0)).mul ((zp_meas l).comp (ent_meas 2 0))
  rw [integral_map (R_meas t).aemeasurable hm.aestronglyMeasurable]
  have h : ∀ w : ℝ, (6 * (R t w).val 1 0) ^ k * (6 * (R t w).val 2 0) ^ l =
      exp (k * (I * t)) * exp (((l:ℝ):ℂ) * w * I) := by
    intro w
    change (6 * rho t w 1 0) ^ k * (6 * rho t w 2 0) ^ l = _
    rw [e10, e20, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
    congr 2
    push_cast; ring
  simp only [h]
  rw [integral_const_mul, ← charFun_apply_real, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  have : ((t.toNNReal : ℝ) : ℂ) = t := by rw [Real.coe_toNNReal t ht]
  rw [this]
  push_cast; ring

lemma four_d (k l : ℤ) (t : ℝ) (ht : 0 < t) : HasDerivAt (OMA.S_mo_447820.fourier R k l)
    (((k:ℂ) * I - (l:ℂ)^2 / 2) * OMA.S_mo_447820.fourier R k l t) t := by
  rw [four k l t ht.le]
  have h := hexp ((k:ℂ) * I - (l:ℂ)^2 / 2) 0 t
  simp only [add_zero] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  exact four k l s hs.le

def A (t : ℝ) : Set State := {X | 6 * X.val 1 0 = exp (I * t)}

lemma A_meas (t : ℝ) : MeasurableSet (A t) := (ent_meas 1 0) (measurableSet_singleton _)

lemma A_inj {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) {X : State}
    (h1 : X ∈ A s) (h2 : X ∈ A t) : s = t := by
  have h : exp (I * s) = exp (I * t) := h1.symm.trans h2
  have h3 := congrArg Complex.re h
  rw [mul_comm, mul_comm I, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at h3
  have hp := Real.pi_gt_three
  exact Real.injOn_cos ⟨hs.1.le, by linarith [hs.2]⟩ ⟨ht.1.le, by linarith [ht.2]⟩ h3

lemma law_compl (t : ℝ) : law R t (A t)ᶜ = 0 := by
  unfold law
  rw [Measure.map_apply (R_meas t) (A_meas t).compl]
  have : R t ⁻¹' (A t)ᶜ = ∅ := by
    ext w
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    exact e10 t w
  rw [this]; simp

lemma law_A (t : ℝ) : law R t (A t) = 1 := by
  haveI := law_prob t
  exact (prob_compl_eq_zero_iff (A_meas t)).1 (law_compl t)

lemma law_other {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (h : s ≠ t) :
    law R s (A t) = 0 :=
  measure_mono_null (fun _ hX hs' => h (A_inj hs ht hs' hX)) (law_compl s)

lemma no_dom : ¬ ∃ ν : Measure State, SigmaFinite ν ∧ ∀ t ∈ Ioo (0:ℝ) 1, law R t ≪ ν := by
  rintro ⟨ν, hν, h⟩
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν)
    (As := fun t : Ioo (0:ℝ) 1 => A t) (fun t => A_meas t) (by
      intro s t hst
      refine Set.disjoint_left.2 fun X h1 h2 => hst (Subtype.ext (A_inj s.2 t.2 h1 h2)))
  have hu : {t : Ioo (0:ℝ) 1 | 0 < ν (A t)} = univ := by
    ext t
    simp only [mem_setOf_eq, mem_univ, iff_true]
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have := h t t.2 h0
    rw [law_A] at this
    exact one_ne_zero this
  rw [hu, Set.countable_univ_iff] at hc
  have h2 : (Ioo (0:ℝ) 1).Countable := hc
  have h3 := h2.le_aleph0
  rw [Cardinal.mk_Ioo_real zero_lt_one] at h3
  exact absurd h3 (not_le.2 Cardinal.aleph0_lt_continuum)

lemma no_cont : ¬ ∃ (ν : Measure State) (p : ℝ → State → ℝ≥0∞),
    (∀ t ∈ Ioo (0:ℝ) 1, Measurable (p t) ∧ law R t = ν.withDensity (p t)) ∧
    ∀ᵐ X ∂ν, ContinuousOn (fun t => p t X) (Ioo (0:ℝ) 1) := by
  rintro ⟨ν, p, hp, hc⟩
  have hz : ∀ t ∈ Ioo (0:ℝ) 1, ∀ᵐ X ∂ν, X ∉ A t → p t X = 0 := by
    intro t ht
    have h := law_compl t
    rw [(hp t ht).2, withDensity_apply _ (A_meas t).compl,
      lintegral_eq_zero_iff (hp t ht).1] at h
    exact (ae_restrict_iff' (A_meas t).compl).1 h
  have hq : ∀ᵐ X ∂ν, ∀ q : ℚ, (q:ℝ) ∈ Ioo (0:ℝ) 1 → X ∉ A q → p q X = 0 := by
    rw [ae_all_iff]
    intro q
    by_cases h : (q:ℝ) ∈ Ioo (0:ℝ) 1
    · filter_upwards [hz q h] with X hX _ using hX
    · exact Filter.Eventually.of_forall fun X h' => absurd h' h
  have hm : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have h0 : p (1/2) =ᵐ[ν] 0 := by
    filter_upwards [hq, hc] with X hX hcX
    by_contra hne
    have hca : ContinuousAt (fun t => p t X) (1/2) := hcX.continuousAt (Ioo_mem_nhds hm.1 hm.2)
    have hev := (hca.eventually_ne hne).and (Ioo_mem_nhds hm.1 hm.2)
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (hab.1.trans hab.2)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hq2
    have Q := hsub ⟨hq1, hq2⟩
    have S := hsub ⟨hq1.trans hr1, hr2⟩
    have Q1 : X ∈ A q := by
      by_contra hh; exact Q.1 (hX q Q.2 hh)
    have S1 : X ∈ A r := by
      by_contra hh; exact S.1 (hX r S.2 hh)
    exact hr1.ne (A_inj Q.2 S.2 Q1 S1)
  have h1 := law_A (1/2)
  rw [(hp _ hm).2, withDensity_congr_ae h0] at h1
  simp at h1

lemma ex_dens : ∃ (ν : Measure State) (p : ℝ → State → ℝ≥0∞),
    ∀ t ∈ Ioo (0:ℝ) 1, Measurable (p t) ∧ law R t = ν.withDensity (p t) := by
  refine ⟨Measure.sum (fun s : Ioo (0:ℝ) 1 => law R s), fun t => (A t).indicator 1, ?_⟩
  intro t ht
  refine ⟨measurable_one.indicator (A_meas t), ?_⟩
  rw [withDensity_indicator_one (A_meas t)]
  ext S hS
  rw [Measure.restrict_apply hS, Measure.sum_apply _ (hS.inter (A_meas t)),
    tsum_eq_single (⟨t, ht⟩ : Ioo (0:ℝ) 1)]
  · exact (measure_inter_conull (law_compl t)).symm
  · intro s hs
    exact measure_mono_null inter_subset_right
      (law_other s.2 ht fun h => hs (Subtype.ext h))

lemma ham : hamiltonian.IsHermitian := by
  unfold hamiltonian
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
  ext i
  simp

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_447820.main := by
  open OMA_H_O in
  refine ⟨ham, diff_rho, fun t w => ⟨pd t w, tr t w, diffusion_ne t w⟩, fun t w i j =>
    ⟨dt t w i j, dw t w i j, dww t w i j, ?_, ?_⟩, R, fun _ _ => rfl, R_cont, law_zero, law_prob,
    four, four_d, no_dom, no_cont, ex_dens⟩
  · rw [(dt t w i j).deriv, (dww t w i j).deriv, drift_apply]
  · rw [(dw t w i j).deriv, diffusion_apply]
