import OMAStatements.S_mo_45115_c2
import Mathlib

namespace MO45115K
open OMA.S_mo_45115_c2 Polynomial

/-- The one-variable complex polynomial `z^d p(z)` on the circle. -/
noncomputable def q (d : ℕ) (p : MvPolynomial (Fin 2) ℝ) : ℂ[X] :=
  ∑ m ∈ p.support, C ((p.coeff m : ℝ) : ℂ) * (C (1 / 2) * (X ^ 2 + C 1)) ^ (m 0) *
    (C (-Complex.I / 2) * (X ^ 2 - C 1)) ^ (m 1) * X ^ (d - m 0 - m 1)

lemma deg_le (d : ℕ) (p : MvPolynomial (Fin 2) ℝ) (hp : p.totalDegree ≤ d) (m : Fin 2 →₀ ℕ)
    (hm : m ∈ p.support) : m 0 + m 1 ≤ d := by
  have := (MvPolynomial.le_totalDegree hm).trans hp
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

lemma q_deg (d : ℕ) (p : MvPolynomial (Fin 2) ℝ) (hp : p.totalDegree ≤ d) :
    (q d p).natDegree ≤ 2 * d := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have h := deg_le d p hp m hm
  have h1 : (C (1 / 2 : ℂ) * (X ^ 2 + C 1)).natDegree ≤ 2 := by compute_degree
  have h2 : (C (-Complex.I / 2 : ℂ) * (X ^ 2 - C 1)).natDegree ≤ 2 := by compute_degree
  have a := natDegree_pow_le_of_le (m 0) h1
  have b := natDegree_pow_le_of_le (m 1) h2
  have c : (C ((p.coeff m : ℝ) : ℂ)).natDegree ≤ 0 := by simp
  have e : ((X : ℂ[X]) ^ (d - m 0 - m 1)).natDegree ≤ d - m 0 - m 1 := natDegree_X_pow_le _
  have := natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le c a) b) e
  omega

lemma q_eval (d : ℕ) (p : MvPolynomial (Fin 2) ℝ) (hp : p.totalDegree ≤ d) (z : ℂ)
    (hz : ‖z‖ = 1) : (q d p).eval z = z ^ d * ((evalAt p z : ℝ) : ℂ) := by
  have hc : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have hre : 1 / 2 * (z ^ 2 + 1) = z * (z.re : ℂ) := by
    rw [Complex.re_eq_add_conj]; linear_combination (-1 / 2 : ℂ) * hc
  have him : -Complex.I / 2 * (z ^ 2 - 1) = z * (z.im : ℂ) := by
    rw [Complex.im_eq_sub_conj]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp
    linear_combination (-(z ^ 2 - 1)) * Complex.I_sq + hc
  rw [evalAt, MvPolynomial.eval_eq', q, eval_finsetSum, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := deg_le d p hp m hm
  simp only [eval_mul, eval_pow, eval_C, eval_add, eval_sub, eval_X, Fin.prod_univ_two]
  rw [hre, him]
  have : z ^ d = z ^ (m 0) * z ^ (m 1) * z ^ (d - m 0 - m 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [this]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; ring

lemma zeros (d : ℕ) (p : MvPolynomial (Fin 2) ℝ) (hp : p.totalDegree ≤ d)
    (h : ∃ z : ℂ, ‖z‖ = 1 ∧ evalAt p z ≠ 0) :
    (circleZeros p).Finite ∧ (circleZeros p).ncard ≤ 2 * d := by
  obtain ⟨w, hw, hpw⟩ := h
  have hq : q d p ≠ 0 := by
    intro h0
    have := q_eval d p hp w hw
    rw [h0, eval_zero] at this
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    exact mul_ne_zero (pow_ne_zero d hw0) (by exact_mod_cast hpw) this.symm
  have hsub : circleZeros p ⊆ ((q d p).roots.toFinset : Set ℂ) := by
    rintro z ⟨hz, hz0⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq, IsRoot.def]
    rw [q_eval d p hp z hz, hz0]; simp
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  calc (circleZeros p).ncard ≤ ((q d p).roots.toFinset : Set ℂ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (q d p).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card (q d p).roots := Multiset.toFinset_card_le _
    _ ≤ (q d p).natDegree := card_roots' _
    _ ≤ 2 * d := q_deg d p hp

lemma chord (x : UnitAddCircle) : 4 * ‖x‖ ≤ ‖((AddCircle.toCircle x : Circle) : ℂ) - 1‖ := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    set u := t - round t with hu
    have hx : (QuotientAddGroup.mk t : UnitAddCircle) = ((u : ℝ) : UnitAddCircle) := by
      have : ((round t : ℝ) : UnitAddCircle) = 0 := by
        exact (AddCircle.coe_eq_zero_iff (p := (1:ℝ)) (x := (round t : ℝ))).2 ⟨round t, by simp⟩
      rw [hu, AddCircle.coe_sub, this, sub_zero]
    have hle : |u| ≤ 1 / 2 := abs_sub_round t
    have hn : ‖(QuotientAddGroup.mk t : UnitAddCircle)‖ = |u| := UnitAddCircle.norm_eq
    rw [hn, hx, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    rw [show ((2 * Real.pi / 1 * u : ℝ) : ℂ) * Complex.I = Complex.I * ((2 * Real.pi * u : ℝ) : ℂ)
      by push_cast; ring, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_two, show 2 * Real.pi * u / 2 = Real.pi * u by ring]
    have hpi := Real.pi_pos
    have h1 : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
      rcases abs_cases u with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h, abs_of_nonneg]
        apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        rw [h] at hle; nlinarith
      · rw [h, mul_neg, Real.sin_neg, abs_of_nonpos]
        have : 0 ≤ Real.sin (Real.pi * -u) := by
          apply Real.sin_nonneg_of_nonneg_of_le_pi
          · apply mul_nonneg hpi.le; linarith
          · rw [h] at hle; nlinarith
        rw [mul_neg, Real.sin_neg] at this; linarith
    have h2 := Real.mul_le_sin (x := Real.pi * |u|) (by positivity) (by nlinarith [abs_nonneg u])
    have h3 : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp
    rw [h1]; linarith

lemma chord' (x y : UnitAddCircle) :
    4 * dist x y ≤ dist ((AddCircle.toCircle x : Circle) : ℂ) (AddCircle.toCircle y : Circle) := by
  have h := chord (x - y)
  have e : AddCircle.toCircle x = AddCircle.toCircle (x - y) * AddCircle.toCircle y := by
    rw [← AddCircle.toCircle_add, sub_add_cancel]
  rw [dist_eq_norm, dist_eq_norm]
  have : ((AddCircle.toCircle x : Circle) : ℂ) - (AddCircle.toCircle y : Circle)
      = (((AddCircle.toCircle (x - y) : Circle) : ℂ) - 1) * (AddCircle.toCircle y : Circle) := by
    rw [e]; push_cast; ring
  rw [this, norm_mul, Circle.norm_coe, mul_one]; exact h

lemma arc (z : ℂ) (hz : ‖z‖ = 1) (ε : ℝ) :
    MeasureTheory.volume {θ : UnitAddCircle | dist ((AddCircle.toCircle θ : Circle) : ℂ) z < ε}
      ≤ ENNReal.ofReal (ε / 2) := by
  obtain ⟨φ, hφ⟩ := (AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).surjective
    ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  rw [AddCircle.homeomorphCircle_apply] at hφ
  have hz' : z = ((AddCircle.toCircle φ : Circle) : ℂ) := by rw [hφ]
  calc _ ≤ MeasureTheory.volume (Metric.closedBall φ (ε / 4)) := by
        refine MeasureTheory.measure_mono fun θ hθ => ?_
        rw [Set.mem_setOf_eq, hz'] at hθ
        rw [Metric.mem_closedBall]
        linarith [chord' θ φ]
    _ = ENNReal.ofReal (min 1 (2 * (ε / 4))) := AddCircle.volume_closedBall (T := 1) _
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (by linarith))

end MO45115K

open MO45115K OMA.S_mo_45115_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_45115_c2.main := by
  refine ⟨fun d p hp h => ?_, fun ε hε => ?_⟩
  · obtain ⟨hf, hc⟩ := zeros d p hp h
    refine ⟨hf, hc, fun ε hε => ?_⟩
    have hs : {θ : UnitAddCircle |
          ((AddCircle.toCircle θ : Circle) : ℂ) ∈ Metric.thickening ε (circleZeros p)}
        ⊆ ⋃ z ∈ hf.toFinset,
          {θ : UnitAddCircle | dist ((AddCircle.toCircle θ : Circle) : ℂ) z < ε} := by
      intro θ hθ
      obtain ⟨z, hz, hd⟩ := Metric.mem_thickening_iff.1 hθ
      simp only [Set.mem_iUnion]
      exact ⟨z, hf.mem_toFinset.2 hz, hd⟩
    calc _ ≤ _ := MeasureTheory.measure_mono hs
      _ ≤ ∑ z ∈ hf.toFinset, _ := MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ z ∈ hf.toFinset, ENNReal.ofReal (ε / 2) :=
          Finset.sum_le_sum fun z hz => arc z (hf.mem_toFinset.1 hz).1 ε
      _ = ENNReal.ofReal (hf.toFinset.card * (ε / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (d * ε) := by
          apply ENNReal.ofReal_le_ofReal
          rw [Set.ncard_eq_toFinset_card _ hf] at hc
          have : (hf.toFinset.card : ℝ) ≤ 2 * d := by exact_mod_cast hc
          nlinarith
  · have hev : ∀ z : ℂ, evalAt (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
        - MvPolynomial.C ((1 + ε / 2) ^ 2)) z = ‖z‖ ^ 2 - (1 + ε / 2) ^ 2 := by
      intro z
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [evalAt]; ring
    refine ⟨MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
        - MvPolynomial.C ((1 + ε / 2) ^ 2), ?_, ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
      · simp
      · simp
      · rw [MvPolynomial.totalDegree_C]; omega
    · ext z
      simp only [circleZeros, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, hev]
      intro hz; rw [hz]; nlinarith
    · intro z hz
      rw [Set.mem_setOf_eq] at hz
      refine Metric.mem_thickening_iff.2 ⟨((1 + ε / 2 : ℝ) : ℂ) * z, ?_, ?_⟩
      · rw [Set.mem_setOf_eq, hev, norm_mul, hz, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]; ring
      · rw [dist_eq_norm, show z - ((1 + ε / 2 : ℝ) : ℂ) * z = ((-(ε / 2) : ℝ) : ℂ) * z by
          push_cast; ring, norm_mul, hz, Complex.norm_real, norm_neg,
          Real.norm_of_nonneg (by positivity)]
        linarith
