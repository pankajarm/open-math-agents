import OMAStatements.S_mo_261270_c2
import Mathlib

namespace FiniteHorizon
open MeasureTheory OMA.S_mo_261270_c2

lemma not_iid (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (T : Ω → Ω) (h : Ω → Bool) (p : ℝ)
    (m : ℕ) (h0 : 0 < p) (h1 : p < 1) (hm : 1 ≤ m) (hr : ∀ᵐ x ∂μ, h (T^[m] x) = h x) :
    ¬ IsIID μ (fun k x => h (T^[k] x)) p (m + 1) := by
  intro H
  have e := H (fun k => decide (k = 0))
  have z : μ {x | ∀ k : Fin (m + 1), h (T^[k] x) = decide (k = 0)} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hr)
    intro x hx hc
    have a := hx 0
    have b := hx (Fin.last m)
    have : Fin.last m ≠ 0 := by
      intro q
      have := congrArg Fin.val q
      simp at this
      omega
    simp only [this, decide_false, Fin.val_last] at b
    simp only [decide_true, Fin.val_zero, Function.iterate_zero, id] at a
    rw [b, a] at hc
    exact Bool.false_ne_true hc
  have pos : 0 < ∏ k : Fin (m + 1), weight p (decide (k = 0)) :=
    Finset.prod_pos fun k _ => by unfold weight; split_ifs <;> linarith
  rw [z] at e
  exact absurd e.symm (ENNReal.ofReal_pos.mpr pos).ne'

lemma flow_deriv (N : ℕ) (t : ℝ) (z : ℂ) : HasDerivAt (fun s => flow N s z)
    (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I * flow N t z) t := by
  have a : HasDerivAt (fun s : ℝ => 2 * Real.pi * s / N) (2 * Real.pi / N) t := by
    have := ((hasDerivAt_id t).const_mul (2 * Real.pi)).div_const (N : ℝ)
    simpa using this
  have b := ((a.ofReal_comp.mul_const Complex.I).cexp).mul_const z
  refine b.congr_deriv ?_
  unfold flow; ring

lemma norm_rot (N : ℕ) (t : ℝ) : ‖Complex.exp (((2 * Real.pi * t / N : ℝ) : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma flow_norm (N : ℕ) (t : ℝ) (z : ℂ) : ‖flow N t z‖ = ‖z‖ := by
  unfold flow; rw [norm_mul, norm_rot, one_mul]

lemma flow_isom (N : ℕ) (t : ℝ) (z w : ℂ) : dist (flow N t z) (flow N t w) = dist z w := by
  rw [dist_eq_norm, dist_eq_norm]
  unfold flow
  rw [← mul_sub, norm_mul, norm_rot, one_mul]

lemma flow_neg (N : ℕ) (t : ℝ) (z : ℂ) : flow N t (flow N (-t) z) = z := by
  unfold flow
  rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  have : 2 * Real.pi * t / N + 2 * Real.pi * -t / N = 0 := by ring
  rw [this]; simp

/-- The sector number of `z`. -/
noncomputable def sector (N : ℕ) (z : ℂ) : ℤ := ⌊(N : ℝ) * z.arg / (2 * Real.pi)⌋

lemma sector_flow (N : ℕ) (hN : 1 ≤ N) (k : ℕ) (z : ℂ) (hz : z ≠ 0) :
    ((sector N (flow N k z) : ℤ) : ZMod N) = (sector N z : ZMod N) + k := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  have a : ((flow N k z).arg : Real.Angle) = ((2 * Real.pi * k / N + z.arg : ℝ) : Real.Angle) := by
    unfold flow
    rw [Complex.arg_mul_coe_angle (Complex.exp_ne_zero _) hz, Real.Angle.coe_add, Complex.exp_mul_I]
    congr 1
    have := Complex.arg_cos_add_sin_mul_I_coe_angle ((2 * Real.pi * k / N : ℝ) : Real.Angle)
    simpa using this
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp a
  have e : (N : ℝ) * (flow N k z).arg / (2 * Real.pi) =
      (N : ℝ) * z.arg / (2 * Real.pi) + ((k + N * m : ℤ) : ℝ) := by
    have : (flow N k z).arg = 2 * Real.pi * k / N + z.arg + 2 * Real.pi * m := by linarith
    rw [this]; push_cast; field_simp; ring
  unfold sector
  rw [e, Int.floor_add_intCast]
  push_cast
  simp

variable (N : ℕ)

abbrev Word := ZMod N → Bool

noncomputable def code [NeZero N] (w : Word N) : ℕ := (Fintype.equivFin (Word N) w : ℕ)

lemma code_inj [NeZero N] : Function.Injective (code N) :=
  fun _ _ h => (Fintype.equivFin (Word N)).injective (Fin.ext h)

noncomputable def obs [NeZero N] (z : ℂ) : Bool :=
  if z = 0 then false else
  Function.invFun (code N) (⌊‖z‖⌋₊ - 1) ((sector N z : ℤ) : ZMod N)

lemma obs_meas [NeZero N] : Measurable (obs N) := by
  unfold obs
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have a : Measurable fun z : ℂ => ⌊‖z‖⌋₊ := Nat.measurable_floor.comp measurable_norm
  have b : Measurable fun z : ℂ => sector N z :=
    Int.measurable_floor.comp ((measurable_const.mul Complex.measurable_arg).div_const _)
  have c : Measurable fun q : ℕ × ℤ => Function.invFun (code N) (q.1 - 1) ((q.2 : ℤ) : ZMod N) :=
    Measurable.of_discrete
  exact c.comp (a.prodMk b)

/-- The circle of radius `code w + 1`. -/
noncomputable def circ [NeZero N] (w : Word N) (x : UnitAddCircle) : ℂ :=
  ((code N w + 1 : ℕ) : ℂ) * (AddCircle.toCircle x : ℂ)

lemma circ_meas [NeZero N] (w : Word N) : Measurable (circ N w) := by
  unfold circ
  exact (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)).measurable

lemma circ_norm [NeZero N] (w : Word N) (x : UnitAddCircle) : ‖circ N w x‖ = (code N w + 1 : ℕ) := by
  unfold circ
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_natCast]

lemma circ_ne [NeZero N] (w : Word N) (x : UnitAddCircle) : circ N w x ≠ 0 := by
  rw [← norm_ne_zero_iff, circ_norm]; positivity

lemma flow_circ [NeZero N] (w : Word N) (t : ℝ) (x : UnitAddCircle) :
    flow N t (circ N w x) = circ N w (x + ((t / N : ℝ) : UnitAddCircle)) := by
  unfold flow circ
  rw [AddCircle.toCircle_add, AddCircle.toCircle_apply_mk, Circle.coe_mul, Circle.coe_exp]
  have : 2 * Real.pi / 1 * (t / N) = 2 * Real.pi * t / N := by ring
  rw [this]; ring

/-- The sector as seen on the circle parameter. -/
noncomputable def sec (x : UnitAddCircle) : ZMod N := (sector N (AddCircle.toCircle x : ℂ) : ZMod N)

lemma sector_circ [NeZero N] (w : Word N) (x : UnitAddCircle) :
    ((sector N (circ N w x) : ℤ) : ZMod N) = sec N x := by
  unfold sec sector circ
  have : ((code N w + 1 : ℕ) : ℂ) = (((code N w + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.arg_real_mul _ (by positivity)]

lemma obs_flow [NeZero N] (w : Word N) (k : ℕ) (x : UnitAddCircle) :
    obs N (flow N k (circ N w x)) = w (sec N x + k) := by
  have h0 : flow N k (circ N w x) ≠ 0 := by
    rw [← norm_ne_zero_iff, flow_norm, circ_norm]; positivity
  unfold obs
  rw [if_neg h0, flow_norm, circ_norm, Nat.floor_natCast, Nat.add_sub_cancel,
    Function.leftInverse_invFun (code_inj N), sector_flow N (NeZero.one_le) k _ (circ_ne N w x),
    sector_circ]

noncomputable def W [NeZero N] (p : ℝ) (w : Word N) : ℝ := ∏ i, weight p (w i)

lemma weight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ weight p b := by
  unfold weight; split_ifs <;> linarith

lemma W_sum [NeZero N] (p : ℝ) : ∑ w : Word N, W N p w = 1 := by
  have := Finset.prod_univ_sum (fun _ : ZMod N => (Finset.univ : Finset Bool))
    (fun _ b => weight p b)
  rw [Fintype.piFinset_univ] at this
  unfold W
  rw [← this]
  simp [weight]

noncomputable def mu [NeZero N] (p : ℝ) : Measure ℂ :=
  ∑ w : Word N, ENNReal.ofReal (W N p w) • (AddCircle.haarAddCircle : Measure UnitAddCircle).map (circ N w)

lemma mu_apply [NeZero N] (p : ℝ) (S : Set ℂ) (hS : MeasurableSet S) :
    mu N p S = ∑ w : Word N, ENNReal.ofReal (W N p w) *
      (AddCircle.haarAddCircle : Measure UnitAddCircle) (circ N w ⁻¹' S) := by
  unfold mu
  rw [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Measure.smul_apply, Measure.map_apply (circ_meas N w) hS, smul_eq_mul]

lemma shift_bij [NeZero N] (j : ZMod N) : Function.Bijective fun k : Fin N => j + ((k : ℕ) : ZMod N) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => ?_, by simp [ZMod.card]⟩
  have := add_left_cancel h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
  exact Fin.ext this

lemma law_sum [NeZero N] (p : ℝ) (v : Fin N → Bool) (j : ZMod N) :
    (∑ w : Word N, if (∀ k : Fin N, w (j + ((k : ℕ) : ZMod N)) = v k) then
      ENNReal.ofReal (W N p w) else 0) = ENNReal.ofReal (∏ k, weight p (v k)) := by
  let E : Fin N ≃ ZMod N := Equiv.ofBijective _ (shift_bij N j)
  have hE : ∀ k, E k = j + ((k : ℕ) : ZMod N) := fun _ => rfl
  rw [Finset.sum_eq_single (fun i => v (E.symm i))]
  · rw [if_pos (fun k => by rw [← hE]; exact congrArg v (E.symm_apply_apply k))]
    congr 1
    unfold W
    rw [← E.prod_comp]
    simp
  · intro w _ hw
    rw [if_neg]
    intro hk
    apply hw
    funext i
    have := hk (E.symm i)
    rw [← hE, Equiv.apply_symm_apply] at this
    exact this
  · intro h; exact absurd (Finset.mem_univ _) h

lemma flow_meas (t : ℝ) : Measurable (flow N t) := by
  unfold flow; exact measurable_const.mul measurable_id

lemma iid [NeZero N] (p : ℝ) : IsIID (mu N p) (fun k z => obs N (flow N k z)) p N := by
  intro v
  have hm : MeasurableSet {z : ℂ | ∀ k : Fin N, obs N (flow N ((k : ℕ) : ℝ) z) = v k} := by
    have : {z : ℂ | ∀ k : Fin N, obs N (flow N ((k : ℕ) : ℝ) z) = v k} =
        ⋂ k : Fin N, {z | obs N (flow N ((k : ℕ) : ℝ) z) = v k} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun k =>
      ((obs_meas N).comp (flow_meas N _)) (measurableSet_singleton (v k))
  rw [mu_apply N p _ hm]
  have pre : ∀ w : Word N, circ N w ⁻¹' {z : ℂ | ∀ k : Fin N, obs N (flow N ((k : ℕ) : ℝ) z) = v k} =
      {x | ∀ k : Fin N, w (sec N x + ((k : ℕ) : ZMod N)) = v k} := by
    intro w; ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, obs_flow]
  have hmw : ∀ w : Word N, MeasurableSet {x | ∀ k : Fin N, w (sec N x + ((k : ℕ) : ZMod N)) = v k} :=
    fun w => pre w ▸ circ_meas N w hm
  have conv : ∀ w : Word N, ENNReal.ofReal (W N p w) * (AddCircle.haarAddCircle : Measure UnitAddCircle)
      (circ N w ⁻¹' {z : ℂ | ∀ k : Fin N, obs N (flow N ((k : ℕ) : ℝ) z) = v k}) =
      ∫⁻ x, (if (∀ k : Fin N, w (sec N x + ((k : ℕ) : ZMod N)) = v k) then
        ENNReal.ofReal (W N p w) else 0) ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
    intro w
    rw [pre, ← lintegral_indicator_const (hmw w)]
    refine lintegral_congr fun x => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [Finset.sum_congr rfl fun w _ => conv w, ← lintegral_finsetSum]
  · simp_rw [law_sum]
    simp
  · intro w _
    exact Measurable.ite (hmw w) measurable_const measurable_const

lemma mu_prob [NeZero N] (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (mu N p) := by
  constructor
  rw [mu_apply N p _ MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, mul_one]
  have nn : ∀ w ∈ (Finset.univ : Finset (Word N)), 0 ≤ W N p w := fun w _ =>
    Finset.prod_nonneg fun i _ => weight_nonneg h0 h1 _
  rw [← ENNReal.ofReal_sum_of_nonneg nn, W_sum, ENNReal.ofReal_one]

lemma mu_inv [NeZero N] (p : ℝ) (t : ℝ) : (mu N p).map (flow N t) = mu N p := by
  ext S hS
  rw [Measure.map_apply (flow_meas N t) hS, mu_apply N p _ (flow_meas N t hS), mu_apply N p _ hS]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  have : circ N w ⁻¹' (flow N t ⁻¹' S) =
      (fun x => x + ((t / N : ℝ) : UnitAddCircle)) ⁻¹' (circ N w ⁻¹' S) := by
    ext x; simp only [Set.mem_preimage, flow_circ]
  rw [this, measure_preimage_add_right]

lemma ball_inv (t R : ℝ) : flow N t '' Metric.closedBall 0 R = Metric.closedBall 0 R := by
  ext z
  simp only [Set.mem_image, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩; rwa [flow_norm]
  · intro hz; exact ⟨flow N (-t) z, by rwa [flow_norm], flow_neg N t z⟩

end FiniteHorizon

open FiniteHorizon MeasureTheory OMA.S_mo_261270_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_261270_c2.main := by
  refine ⟨fun N hN p h0 h1 => ?_, not_iid⟩
  have : NeZero N := ⟨by omega⟩
  refine ⟨flow_deriv N, fun z => by simp [flow], flow_isom N, mu N p,
    Metric.closedBall 0 (Fintype.card (Word N) + 1), obs N, mu_prob N p h0 h1,
    isCompact_closedBall _ _, ?_, fun t => ⟨ball_inv N t _, mu_inv N p t⟩, obs_meas N, iid N p, ?_⟩
  · rw [mu_apply N p _ Metric.isClosed_closedBall.measurableSet.compl]
    refine Finset.sum_eq_zero fun w _ => ?_
    have : circ N w ⁻¹' (Metric.closedBall 0 ((Fintype.card (Word N) : ℝ) + 1))ᶜ = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, mem_closedBall_zero_iff, circ_norm,
        Set.mem_empty_iff_false, iff_false, not_not]
      have : code N w < Fintype.card (Word N) := (Fintype.equivFin (Word N) w).2
      exact_mod_cast Nat.succ_le_succ this.le
    rw [this, measure_empty, mul_zero]
  · intro z
    have : flow N (N : ℝ) z = z := by
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      unfold flow
      rw [mul_div_assoc, div_self hN0, mul_one]
      push_cast
      rw [Complex.exp_two_pi_mul_I, one_mul]
    rw [this]
