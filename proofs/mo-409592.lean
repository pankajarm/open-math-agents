import OMAStatements.S_mo_409592
import Mathlib

open Real Filter Topology
namespace OMA_H_S
open OMA.S_mo_409592

noncomputable def D (a t : ℝ) := |scale t - scale a|
noncomputable def w (a t : ℝ) := exp (2 * D a t)

lemma hS (t : ℝ) : HasDerivAt scale (1 + t^2) t := by
  have := (hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 3)
  refine this.congr_deriv ?_
  norm_num

lemma cS : Continuous scale := by unfold scale; fun_prop
lemma cD (a : ℝ) : Continuous (D a) := by
  unfold D; exact (cS.sub continuous_const).abs
lemma cw (a : ℝ) : Continuous (w a) := by
  unfold w; exact Real.continuous_exp.comp (continuous_const.mul (cD a))
lemma mS : Monotone scale :=
  monotone_of_deriv_nonneg (fun t => (hS t).differentiableAt) (fun t => by
    rw [(hS t).deriv]; positivity)

lemma key (a t : ℝ) (f g g' : ℝ → ℝ) (hf : Continuous f) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : Continuous g') (hb : ∀ s, |f s| ≤ (1+s^2) * g' (D a s)) :
    |∫ s in a..t, f s| ≤ g (D a t) - g 0 := by
  have c : Continuous (fun s => (1+s^2) * g' (D a s)) :=
    (by fun_prop : Continuous fun s : ℝ => 1+s^2).mul (hg'.comp (cD a))
  rcases le_total a t with h | h
  · have e : ∫ s in a..t, (1+s^2) * g' (D a s) = g (scale t - scale a) - g (scale a - scale a) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => g (scale s - scale a))
      · intro s hs
        rw [Set.uIcc_of_le h] at hs
        have : D a s = scale s - scale a := abs_of_nonneg (sub_nonneg.2 (mS hs.1))
        rw [this, mul_comm]
        exact (hg _).comp s ((hS s).sub_const _)
      · exact c.intervalIntegrable _ _
    have hD : D a t = scale t - scale a := abs_of_nonneg (sub_nonneg.2 (mS h))
    rw [sub_self, ← hD] at e
    rw [← e, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le h
      (Filter.Eventually.of_forall fun s _ => hb s) (c.intervalIntegrable _ _)
  · have e : ∫ s in t..a, (1+s^2) * g' (D a s) = (-g (scale a - scale a)) - (-g (scale a - scale t)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -g (scale a - scale s))
      · intro s hs
        rw [Set.uIcc_of_le h] at hs
        have : D a s = scale a - scale s := by
          unfold D
          rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.2 (mS hs.2))
        rw [this]
        refine (((hg _).comp s ((hS s).const_sub (scale a))).neg).congr_deriv ?_
        ring
      · exact c.intervalIntegrable _ _
    have hD : D a t = scale a - scale t := by
      unfold D
      rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.2 (mS h))
    rw [sub_self, ← hD, neg_sub_neg] at e
    rw [← e, intervalIntegral.integral_symm, abs_neg, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le h
      (Filter.Eventually.of_forall fun s _ => hb s) (c.intervalIntegrable _ _)

lemma sb (s x : ℝ) : |s * sin x| ≤ 1 + s^2 := by
  rw [abs_mul]
  have h1 : |s| * |sin x| ≤ |s| * 1 := mul_le_mul_of_nonneg_left (abs_sin_le_one x) (abs_nonneg _)
  nlinarith [sq_abs s, sq_nonneg (|s| - 1)]

lemma ci (a : ℝ) {q : ℝ → ℝ} (hq : Continuous q) (t : ℝ) :
    HasDerivAt (impulse a q) (t * sin (q t)) t := by
  have c : Continuous fun s => s * sin (q s) := continuous_id.mul (Real.continuous_sin.comp hq)
  exact (c.integral_hasStrictDerivAt a t).hasDerivAt
lemma cimp (a : ℝ) {q : ℝ → ℝ} (hq : Continuous q) : Continuous (impulse a q) :=
  continuous_iff_continuousAt.2 fun t => (ci a hq t).continuousAt

lemma b1 (a : ℝ) {q : ℝ → ℝ} (hq : Continuous q) (t : ℝ) : |impulse a q t| ≤ D a t := by
  have := key a t (fun s => s * sin (q s)) id (fun _ => 1)
    (continuous_id.mul (Real.continuous_sin.comp hq)) (fun x => hasDerivAt_id x) continuous_const
    (fun s => by simpa using sb s (q s))
  simpa [impulse] using this

lemma Dw (a t : ℝ) : D a t ≤ w a t := by
  have := add_one_le_exp (2 * D a t)
  have : 0 ≤ D a t := abs_nonneg _
  unfold w; linarith

lemma b2 (a : ℝ) {q : ℝ → ℝ} (hq : Continuous q) (t : ℝ) :
    |∫ s in a..t, impulse a q s| ≤ w a t := by
  have := key a t (impulse a q) (fun x => x^2/2) (fun x => x) (cimp a hq)
    (fun x => by
      refine ((hasDerivAt_pow 2 x).div_const 2).congr_deriv ?_
      simp) continuous_id
    (fun s => by
      have h0 : 0 ≤ D a s := abs_nonneg _
      have := b1 a hq s
      nlinarith [mul_nonneg (sq_nonneg s) h0])
  have h0 : 0 ≤ D a t := abs_nonneg _
  have h2 := quadratic_le_exp_of_nonneg (show 0 ≤ 2 * D a t by linarith)
  unfold w
  nlinarith

lemma half (a t M : ℝ) (hM : 0 ≤ M) (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∀ s, |f s| ≤ (1+s^2) * (M * w a s)) : |∫ s in a..t, f s| ≤ M/2 * w a t := by
  have := key a t f (fun x => M/2 * exp (2*x)) (fun x => M * exp (2*x)) hf
    (fun x => by
      refine (((hasDerivAt_id x).const_mul 2).exp.const_mul (M/2)).congr_deriv ?_
      simp; ring) (by fun_prop) hb
  refine this.trans ?_
  simp only [mul_zero, exp_zero, w]
  linarith

def Cont (p : ℝ → Phase) := Continuous (fun t => (p t).1) ∧ Continuous (fun t => (p t).2)
def Close (a M : ℝ) (p r : ℝ → Phase) :=
  ∀ t, |(p t).1 - (r t).1| ≤ M * w a t ∧ |(p t).2 - (r t).2| ≤ M * w a t

lemma cstep (a : ℝ) {h : ℝ → ℝ} (hh : Continuous h) {p : ℝ → Phase} (hp : Cont p) :
    Cont (step a h p) := by
  refine ⟨?_, cimp a hp.1⟩
  refine hh.add (continuous_iff_continuousAt.2 fun t => ?_)
  exact (hp.2.integral_hasStrictDerivAt a t).hasDerivAt.continuousAt

lemma contr (a M : ℝ) (hM : 0 ≤ M) (h : ℝ → ℝ) {p r : ℝ → Phase} (hp : Cont p) (hr : Cont r)
    (hc : Close a M p r) : Close a (M/2) (step a h p) (step a h r) := by
  intro t
  have hw : ∀ s, 0 ≤ M * w a s := fun s => mul_nonneg hM (exp_pos _).le
  constructor
  · have e : (step a h p t).1 - (step a h r t).1 = ∫ s in a..t, ((p s).2 - (r s).2) := by
      rw [intervalIntegral.integral_sub (hp.2.intervalIntegrable _ _) (hr.2.intervalIntegrable _ _)]
      simp only [step]; ring
    rw [e]
    refine half a t M hM _ (hp.2.sub hr.2) (fun s => (hc s).2.trans ?_)
    nlinarith [mul_nonneg (sq_nonneg s) (hw s)]
  · have c : ∀ q : ℝ → ℝ, Continuous q → Continuous fun s => s * sin (q s) :=
      fun q hq => continuous_id.mul (Real.continuous_sin.comp hq)
    have e : (step a h p t).2 - (step a h r t).2
        = ∫ s in a..t, (s * sin ((p s).1) - s * sin ((r s).1)) := by
      rw [intervalIntegral.integral_sub ((c _ hp.1).intervalIntegrable _ _)
        ((c _ hr.1).intervalIntegrable _ _)]
      rfl
    rw [e]
    refine half a t M hM _ ((c _ hp.1).sub (c _ hr.1)) (fun s => ?_)
    rw [← mul_sub, abs_mul]
    have h1 : |sin ((p s).1) - sin ((r s).1)| ≤ |(p s).1 - (r s).1| := by
      have := Real.lipschitzWith_sin.dist_le_mul ((p s).1) ((r s).1)
      simpa [Real.dist_eq] using this
    have h2 : |s| ≤ 1 + s^2 := by nlinarith [sq_abs s, sq_nonneg (|s| - 1)]
    exact mul_le_mul h2 (h1.trans (hc s).1) (abs_nonneg _) (by positivity)

lemma citer (a : ℝ) {h : ℝ → ℝ} (hh : Continuous h) : ∀ n, Cont (iter a h n)
  | 0 => ⟨hh, continuous_const⟩
  | n+1 => cstep a hh (citer a hh n)

lemma main1 (a : ℝ) (h : ℝ → ℝ) (hh : Continuous h) : ∃ q : ℝ → ℝ,
      Continuous q ∧ transform a q = h ∧
      (∀ r, Continuous r → transform a r = h → r = q) ∧
      (∀ t, Tendsto (fun n => (iter a h n t).1) atTop (𝓝 (q t))) ∧
      (∀ n t, |(iter a h n t).1 - q t| ≤ 2 * weight a t * (1/2:ℝ)^n) := by
  have hw : ∀ t, 0 ≤ w a t := fun t => (exp_pos _).le
  have d : ∀ n, Close a ((1/2)^n) (iter a h n) (iter a h (n+1)) := by
    intro n
    induction n with
    | zero =>
      intro t
      have e1 : (iter a h 1 t) = (h t, impulse a h t) := by
        simp [iter, step]
      rw [e1]
      refine ⟨by simp [iter, hw], ?_⟩
      simpa [iter] using (b1 a hh t).trans (Dw a t)
    | succ n ih =>
      have := contr a _ (by positivity) h (citer a hh n) (citer a hh (n+1)) ih
      rw [pow_succ, mul_one_div]
      exact this
  have g1 : ∀ t n, dist ((iter a h n t).1) ((iter a h (n+1) t).1) ≤ w a t * (1/2)^n := by
    intro t n; rw [Real.dist_eq, mul_comm]; exact (d n t).1
  have g2 : ∀ t n, dist ((iter a h n t).2) ((iter a h (n+1) t).2) ≤ w a t * (1/2)^n := by
    intro t n; rw [Real.dist_eq, mul_comm]; exact (d n t).2
  have half1 : (1/2 : ℝ) < 1 := by norm_num
  choose q hq using fun t => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) (w a t) half1 (g1 t))
  choose V hV using fun t => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) (w a t) half1 (g2 t))
  have e1 : ∀ n t, |(iter a h n t).1 - q t| ≤ 2 * w a t * (1/2:ℝ)^n := by
    intro n t
    have := dist_le_of_le_geometric_of_tendsto (1/2) (w a t) half1 (g1 t) (hq t) n
    rw [Real.dist_eq] at this
    exact this.trans (le_of_eq (by ring))
  have e2 : ∀ n t, |(iter a h n t).2 - V t| ≤ 2 * w a t * (1/2:ℝ)^n := by
    intro n t
    have := dist_le_of_le_geometric_of_tendsto (1/2) (w a t) half1 (g2 t) (hV t) n
    rw [Real.dist_eq] at this
    exact this.trans (le_of_eq (by ring))
  have lim0 : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) half1
  have cl : ∀ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ), (∀ n, Continuous (f n)) →
      (∀ n t, |f n t - g t| ≤ 2 * w a t * (1/2:ℝ)^n) → Continuous g := by
    intro f g hf hb
    refine continuous_iff_continuousAt.2 fun x => ?_
    have U : TendstoUniformlyOn f g atTop {t | w a t < w a x + 1} := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have := (lim0.const_mul (2 * (w a x + 1)))
      rw [mul_zero] at this
      filter_upwards [this.eventually_lt_const hε] with n hn t ht
      rw [dist_comm, Real.dist_eq]
      refine lt_of_le_of_lt ((hb n t).trans ?_) hn
      have : w a t ≤ w a x + 1 := le_of_lt ht
      gcongr
    have op : IsOpen {t | w a t < w a x + 1} := isOpen_lt (cw a) continuous_const
    have := U.continuousOn (Filter.Frequently.of_forall fun n => (hf n).continuousOn)
    exact this.continuousAt (op.mem_nhds (by simp))
  have cq : Continuous q := cl _ q (fun n => (citer a hh n).1) e1
  have cV : Continuous V := cl _ V (fun n => (citer a hh n).2) e2
  let R : ℝ → Phase := fun t => (q t, V t)
  have cR : Cont R := ⟨cq, cV⟩
  have fix : ∀ t, step a h R t = R t := by
    intro t
    have c : ∀ n, Close a (2 * (1/2)^n / 2) (step a h (iter a h n)) (step a h R) := by
      intro n
      refine contr a _ (by positivity) h (citer a hh n) cR (fun s => ?_)
      have := e1 n s
      have := e2 n s
      constructor <;> simp only [R] <;> linarith
    have l0 : Tendsto (fun n : ℕ => 2 * (1/2:ℝ)^n / 2 * w a t) atTop (𝓝 0) := by
      have := ((lim0.const_mul 2).div_const 2).mul_const (w a t)
      simpa using this
    have t1 : Tendsto (fun n => (iter a h (n+1) t).1) atTop (𝓝 ((step a h R t).1)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => (c n t).1) l0
    have t2 : Tendsto (fun n => (iter a h (n+1) t).2) atTop (𝓝 ((step a h R t).2)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => (c n t).2) l0
    exact Prod.ext (tendsto_nhds_unique t1 ((hq t).comp (tendsto_add_atTop_nat 1)))
      (tendsto_nhds_unique t2 ((hV t).comp (tendsto_add_atTop_nat 1)))
  have Vq : V = impulse a q := by
    funext t
    exact (congrArg Prod.snd (fix t)).symm
  have tq : transform a q = h := by
    funext t
    have := congrArg Prod.fst (fix t)
    simp only [step, R] at this
    unfold transform
    rw [← Vq]; linarith
  refine ⟨q, cq, tq, ?_, hq, ?_⟩
  · intro r cr tr
    let P : ℝ → Phase := fun t => (r t, impulse a r t)
    have cP : Cont P := ⟨cr, cimp a cr⟩
    have fP : step a h P = P := by
      funext t
      have := congrFun tr t
      unfold transform at this
      refine Prod.ext ?_ rfl
      simp only [step, P]; linarith
    have c : ∀ n, Close a ((1/2)^n) (iter a h n) P := by
      intro n
      induction n with
      | zero =>
        intro t
        have := congrFun tr t
        unfold transform at this
        have e : h t - r t = -∫ s in a..t, impulse a r s := by linarith
        constructor
        · simp only [iter, P, pow_zero, one_mul]
          rw [e, abs_neg]; exact b2 a cr t
        · simp only [iter, P, pow_zero, one_mul, zero_sub, abs_neg]
          exact (b1 a cr t).trans (Dw a t)
      | succ n ih =>
        have := contr a _ (by positivity) h (citer a hh n) cP ih
        rw [fP] at this
        rw [pow_succ, mul_one_div]
        exact this
    funext t
    have t1 : Tendsto (fun n => (iter a h n t).1) atTop (𝓝 (r t)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have := lim0.mul_const (w a t)
      rw [zero_mul] at this
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => (c n t).1) this
    exact tendsto_nhds_unique t1 (hq t)
  · intro n t
    refine (e1 n t).trans ?_
    have : w a t ≤ weight a t := by
      unfold w weight D
      rcases abs_cases (scale t - scale a) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]; linarith [exp_pos (-(2 * (scale t - scale a)))]
      · rw [h1, mul_neg]; linarith [exp_pos (2 * (scale t - scale a))]
    gcongr

end OMA_H_S

open OMA.S_mo_409592 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_409592.main := by
  refine ⟨main1, fun a u v q => ?_⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    have cq : Continuous q := continuous_iff_continuousAt.2 fun t => (h3 t).1.continuousAt
    refine ⟨cq, ?_⟩
    have d1 : ∀ t, deriv q t = v + impulse a q t := by
      intro t
      have c : Continuous fun s => s * sin (q s) := continuous_id.mul (Real.continuous_sin.comp cq)
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := t)
        (fun s _ => (h3 s).2) (c.intervalIntegrable _ _)
      unfold impulse; rw [this, h2]; ring
    funext t
    have c : Continuous fun s => v + impulse a q s := continuous_const.add (cimp a cq)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := t) (f := q)
      (fun s _ => (d1 s) ▸ (h3 s).1.hasDerivAt) (c.intervalIntegrable _ _)
    rw [intervalIntegral.integral_add intervalIntegrable_const ((cimp a cq).intervalIntegrable _ _),
      intervalIntegral.integral_const, h1, smul_eq_mul] at this
    unfold transform
    linarith
  · rintro ⟨cq, ht⟩
    have e : q = fun t => u + v*(t-a) + ∫ s in a..t, impulse a q s := by
      funext t
      have := congrFun ht t
      unfold transform at this
      linarith
    have d : ∀ t, HasDerivAt q (v + impulse a q t) t := by
      intro t
      have h1 : HasDerivAt (fun t => u + v*(t-a) + ∫ s in a..t, impulse a q s)
          (v * 1 + impulse a q t) t :=
        ((((hasDerivAt_id t).sub_const a).const_mul v).const_add u).add
          ((cimp a cq).integral_hasStrictDerivAt a t).hasDerivAt
      rw [← e, mul_one] at h1
      exact h1
    have dq : deriv q = fun t => v + impulse a q t := funext fun t => (d t).deriv
    refine ⟨?_, ?_, fun t => ⟨(d t).differentiableAt, ?_⟩⟩
    · have := congrFun e a
      simpa using this
    · rw [dq]; simp [impulse]
    · rw [dq]; exact (ci a cq t).const_add v
