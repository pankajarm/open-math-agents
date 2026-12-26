import OMAStatements.S_mo_433699
import Mathlib

namespace OMA_H_O
open OMA.S_mo_433699
open scoped ContDiff

lemma dd {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  h.differentiable (by simp)

lemma dd' {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : Differentiable ℝ (deriv f) :=
  dd (contDiff_infty_iff_deriv.mp h).2

lemma D2_sub {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    D2 (fun t => f t - g t) = D2 f - D2 g := by
  unfold D2
  have : deriv (fun t => f t - g t) = fun t => deriv f t - deriv g t := by
    funext t; exact deriv_fun_sub (dd hf t) (dd hg t)
  rw [this, deriv_fun_sub (dd' hf 0) (dd' hg 0)]

lemma D2_mul (c : ℝ) (f : ℝ → ℝ) : D2 (fun t => c * f t) = c * D2 f := by
  unfold D2
  have : deriv (fun t => c * f t) = fun t => c * deriv f t := by
    funext t; exact deriv_const_mul_field c
  rw [this]; exact deriv_const_mul_field c

lemma D2_sum (s : Finset ℕ) {f : ℕ → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    D2 (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, D2 (f i) := by
  unfold D2
  have : deriv (fun t => ∑ i ∈ s, f i t) = fun t => ∑ i ∈ s, deriv (f i) t := by
    funext t; exact deriv_fun_sum fun i _ => dd (hf i) t
  rw [this, deriv_fun_sum fun i _ => dd' (hf i) 0]

lemma D2_quad (A B C : ℝ) : D2 (fun t => A + B * t + C * t ^ 2) = 2 * C := by
  unfold D2
  have : deriv (fun t : ℝ => A + B * t + C * t ^ 2) = fun t => B + (2 * C) * t := by
    funext t
    have h := (((hasDerivAt_id t).const_mul B).const_add A).add
      (((hasDerivAt_id t).pow 2).const_mul C)
    refine (h.congr_deriv ?_).deriv
    simp; ring
  rw [this]
  have h := ((hasDerivAt_id (0:ℝ)).const_mul (2 * C)).const_add B
  exact (h.congr_deriv (by simp)).deriv

lemma sx {u : P → ℝ} (h : ContDiff ℝ ∞ u) (p : P) :
    ContDiff ℝ ∞ (fun t : ℝ => u (p.1 + t, p.2)) := by
  exact h.comp ((contDiff_const.add contDiff_id).prodMk contDiff_const)

lemma sy {u : P → ℝ} (h : ContDiff ℝ ∞ u) (p : P) :
    ContDiff ℝ ∞ (fun t : ℝ => u (p.1, p.2 + t)) := by
  exact h.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id))

lemma smooth_turn {u : P → ℝ} (h : ContDiff ℝ ∞ u) (i : ℕ) :
    ContDiff ℝ ∞ (fun p => u (turn i p)) :=
  h.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)

lemma lap_turn (u : P → ℝ) (i : ℕ) (p : P) :
    lap (fun p => u (turn i p)) p = lap u (turn i p) := by
  unfold lap turn
  congr 2
  funext t
  simp only
  rw [add_right_comm]

lemma smooth_L (a b : ℝ) : ContDiff ℝ ∞ (fun p : P => p.1 * (a + b * p.2)) := by
  fun_prop

lemma lap_L (a b : ℝ) (p : P) : lap (fun p : P => p.1 * (a + b * p.2)) p = 0 := by
  unfold lap
  have h1 := D2_quad (p.1 * (a + b * p.2)) (a + b * p.2) 0
  have h2 := D2_quad (p.1 * (a + b * p.2)) (p.1 * b) 0
  have e1 : (fun t : ℝ => (p.1 + t) * (a + b * p.2)) =
    fun t => p.1 * (a + b * p.2) + (a + b * p.2) * t + 0 * t ^ 2 := by funext t; ring
  have e2 : (fun t : ℝ => p.1 * (a + b * (p.2 + t))) =
    fun t => p.1 * (a + b * p.2) + (p.1 * b) * t + 0 * t ^ 2 := by funext t; ring
  simp only
  rw [e1, e2, h1, h2]; ring

lemma smooth_mean {u : P → ℝ} (h : ContDiff ℝ ∞ u) (m : ℕ) (a b : ℝ) :
    ContDiff ℝ ∞ (mean u m a b) :=
  contDiff_const.mul ((ContDiff.sum fun i _ => smooth_turn h i).sub (smooth_L a b))

lemma lap_mean {u : P → ℝ} (h : ContDiff ℝ ∞ u) (m : ℕ) (a b : ℝ) (p : P) :
    lap (mean u m a b) p = (m:ℝ)⁻¹ * ∑ i ∈ Finset.range m, lap u (turn i p) := by
  have hS : ContDiff ℝ ∞ (fun p => ∑ i ∈ Finset.range m, u (turn i p)) :=
    ContDiff.sum fun i _ => smooth_turn h i
  have hL := lap_L a b p
  simp_rw [← lap_turn]
  unfold lap at hL ⊢
  unfold mean
  rw [D2_mul, D2_mul, D2_sub (sx hS p) (sx (smooth_L a b) p),
    D2_sub (sy hS p) (sy (smooth_L a b) p),
    D2_sum _ (fun i => sx (smooth_turn h i) p), D2_sum _ (fun i => sy (smooth_turn h i) p),
    Finset.sum_add_distrib]
  linear_combination (-(m:ℝ)⁻¹) * hL

lemma mean_per {u : P → ℝ} {m : ℕ} (hm : 0 < m) {a b : ℝ}
    (hu : ∀ p, u (turn m p) = u p + (a + b * p.2)) :
    Function.Periodic (mean u m a b) e := by
  intro p
  have h1 : ∀ i, u (turn i (p + e)) = u (turn (i + 1) p) := by
    intro i
    congr 1
    ext <;> simp [turn, e]; ring
  have h2 := Finset.sum_range_succ (fun i => u (turn i p)) m
  rw [Finset.sum_range_succ'] at h2
  have h3 : turn 0 p = p := by ext <;> simp [turn]
  rw [h3, hu p] at h2
  unfold mean
  simp_rw [h1]
  congr 1
  have h4 : (p + e).1 = p.1 + 1 := rfl
  have h5 : (p + e).2 = p.2 := by simp [e]
  rw [h4, h5]
  linear_combination h2

lemma K_per {w : P → ℝ} (h : Function.Periodic w e) : Function.Periodic (K w) e := by
  intro p
  have hw : (fun p => w (turn 1 p)) = w := by
    funext p
    rw [← h p]
    congr 1
    ext <;> simp [turn, e]
  have ht : p + e = turn 1 p := by ext <;> simp [turn, e]
  have h1 := lap_turn w 1 p
  rw [hw] at h1
  unfold K scale
  rw [h p, ht, h1]

lemma K_scale (u : P → ℝ) (p : P) : K u p * scale u p = -lap u p :=
  div_mul_cancel₀ _ (Real.exp_pos _).ne'

lemma scale_pos (u : P → ℝ) (p : P) : 0 < scale u p := Real.exp_pos _

lemma q_e (p : P) : q (p + e) = q p := AddCircle.coe_add_period e p

lemma norm_pos' {z : P} (hz : z ≠ 0) : 0 < z.1 * z.1 + z.2 * z.2 := by
  by_contra h
  apply hz
  ext
  · show z.1 = 0
    nlinarith [mul_self_nonneg z.1, mul_self_nonneg z.2]
  · show z.2 = 0
    nlinarith [mul_self_nonneg z.1, mul_self_nonneg z.2]

lemma part1 (m : ℕ) (hm : 0 < m) (a b : ℝ) (u : P → ℝ) (hs : ContDiff ℝ ∞ u)
    (hu : ∀ p, u (turn m p) = u p + (a + b * p.2)) :
      ∃ v : Cylinder → ℝ, Continuous v ∧ ContDiff ℝ ∞ (v ∘ q) ∧
      v ∘ q = mean u m a b ∧
      (∀ (x : Cylinder) (z : P), z ≠ 0 → 0 < metric v x z z) ∧
      (∃ κ : Cylinder → ℝ, K (v ∘ q) = κ ∘ q) ∧
      (∀ p, K (v ∘ q) p * scale (v ∘ q) p =
        (m:ℝ)⁻¹ * ∑ i ∈ Finset.range m, K u (turn i p) * scale u (turn i p)) ∧
      ((∀ p, K u p > 0) → ∀ p, K (v ∘ q) p > 0) ∧
      ((∀ p, K u p < 0) → ∀ p, K (v ∘ q) p < 0) ∧
      ((∀ p, K u p = 0) → ∀ p, K (v ∘ q) p = 0) := by
  have hp := mean_per hm hu
  have hc := smooth_mean hs m a b
  have hv : (hp.lift : Cylinder → ℝ) ∘ q = mean u m a b := rfl
  have key : ∀ p, K (mean u m a b) p * scale (mean u m a b) p =
        (m:ℝ)⁻¹ * ∑ i ∈ Finset.range m, K u (turn i p) * scale u (turn i p) := by
    intro p
    simp_rw [K_scale, lap_mean hs, Finset.sum_neg_distrib]
    ring
  have hm' : (0:ℝ) < (m:ℝ)⁻¹ := by positivity
  have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr hm.ne'
  refine ⟨hp.lift, ?_, ?_⟩
  · exact (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hc.continuous
  rw [hv]
  refine ⟨hc, rfl, ?_, ⟨(K_per hp).lift, rfl⟩, key, ?_, ?_, ?_⟩
  · intro x z hz
    exact mul_pos (Real.exp_pos _) (norm_pos' hz)
  · intro h p
    refine pos_of_mul_pos_left ?_ (scale_pos (mean u m a b) p).le
    rw [key]
    exact mul_pos hm' (Finset.sum_pos (fun i _ => mul_pos (h _) (scale_pos _ _)) hne)
  · intro h p
    refine neg_of_mul_neg_left ?_ (scale_pos (mean u m a b) p).le
    rw [key]
    exact mul_neg_of_pos_of_neg hm'
      (Finset.sum_neg (fun i _ => mul_neg_of_neg_of_pos (h _) (scale_pos _ _)) hne)
  · intro h p
    have h1 := key p
    simp only [h, zero_mul, Finset.sum_const_zero, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (scale_pos _ _).ne'

lemma lap_family (c : ℝ) (p : P) : lap (family c) p = 2 * c := by
  unfold lap family
  have h1 := D2_quad (p.1 * p.2 + c * p.2 ^ 2) p.2 0
  have h2 := D2_quad (p.1 * p.2 + c * p.2 ^ 2) (p.1 + 2 * c * p.2) c
  have e1 : (fun t : ℝ => (p.1 + t) * p.2 + c * p.2 ^ 2) =
    fun t => (p.1 * p.2 + c * p.2 ^ 2) + p.2 * t + 0 * t ^ 2 := by funext t; ring
  have e2 : (fun t : ℝ => p.1 * (p.2 + t) + c * (p.2 + t) ^ 2) =
    fun t => (p.1 * p.2 + c * p.2 ^ 2) + (p.1 + 2 * c * p.2) * t + c * t ^ 2 := by
      funext t; ring
  simp only
  rw [e1, e2, h1, h2]; ring

lemma part2 (c : ℝ) : ContDiff ℝ ∞ (family c) ∧
      (∀ p, family c (turn 1 p) = family c p + (0+1*p.2)) ∧
      (¬ ∃ w : Cylinder → ℝ, scale (family c) = w ∘ q) ∧
      (∀ p, K (family c) p = -(2*c) / scale (family c) p) ∧
      (∀ p, mean (family c) 1 0 1 p = c*p.2^2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold family; fun_prop
  · intro p; simp only [family, turn]; push_cast; ring
  · rintro ⟨w, hw⟩
    have h : scale (family c) ((0, 1) + e) = scale (family c) (0, 1) := by
      rw [hw]; exact congrArg w (q_e _)
    have h' := Real.exp_injective h
    simp [family, e] at h'
  · intro p; unfold K; rw [lap_family]
  · intro p; simp [mean, family, turn]

lemma cover : IsCoveringMap q := by
  have : DiscreteTopology (AddSubgroup.zmultiples e) :=
    NormedSpace.discreteTopology_zmultiples (E := ℝ × ℝ) e
  exact AddCircle.isCoveringMap_coe e

lemma not_inj : ¬ Function.Injective q := by
  intro h
  have := congrArg Prod.fst (h (q_e 0))
  simp [e] at this

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_433699.main :=
  ⟨inferInstance, OMA_H_O.cover, QuotientAddGroup.mk_surjective, OMA_H_O.not_inj,
    OMA_H_O.part1, OMA_H_O.part2⟩
