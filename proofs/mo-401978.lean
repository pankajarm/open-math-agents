import OMAStatements.S_mo_401978
import Mathlib

open Real Set Filter Topology intervalIntegral

namespace OMA_H_S
open OMA.S_mo_401978

noncomputable def A (x : ℝ) := 1/(1+x^2)
noncomputable def B (x : ℝ) := x/(1+x^2)

lemma key (x y u : ℝ) (h : |u| ≤ (1+x^2)*(1+y^2)) (d : ℝ) :
    |d * u / ((1+x^2)*(1+y^2))| ≤ |d| := by
  have h0 : 0 < (1+x^2)*(1+y^2) := by positivity
  rw [abs_div, abs_mul, abs_of_pos h0, div_le_iff₀ h0]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg d)

lemma lipA (x y : ℝ) : |A x - A y| ≤ |x-y| := by
  have e : A x - A y = (y-x) * (x+y) / ((1+x^2)*(1+y^2)) := by
    unfold A; field_simp; ring
  rw [e, abs_sub_comm x y]
  apply key
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x-1), sq_nonneg (x+1), sq_nonneg (y-1), sq_nonneg (y+1), mul_nonneg (sq_nonneg x) (sq_nonneg y)]

lemma lipB (x y : ℝ) : |B x - B y| ≤ |x-y| := by
  have e : B x - B y = (x-y) * (1-x*y) / ((1+x^2)*(1+y^2)) := by
    unfold B; field_simp; ring
  rw [e]
  apply key
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg (x+y), mul_nonneg (sq_nonneg x) (sq_nonneg y)]

lemma bA (x : ℝ) : |A x| ≤ 1 := by
  unfold A
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  nlinarith [sq_nonneg x]

lemma bB (x : ℝ) : |B x| ≤ 1/2 := by
  unfold B
  rw [abs_div, abs_of_pos (show 0 < 1+x^2 by positivity), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

lemma bC (x : ℝ) : |1 - A x| ≤ 1 := by
  have h1 := bA x
  have h2 : 0 ≤ A x := by unfold A; positivity
  rw [abs_le] at h1 ⊢; constructor <;> linarith [h1.2]

lemma prod (f g f' g' d : ℝ) (hf : |f| ≤ 1) (hg : |g'| ≤ 1) (h1 : |f-f'| ≤ d) (h2 : |g-g'| ≤ d) :
    |f*g - f'*g'| ≤ 2*d := by
  have e : f*g - f'*g' = f*(g-g') + (f-f')*g' := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a1 := mul_le_mul hf h2 (abs_nonneg _) zero_le_one
  have a2 := mul_le_mul h1 hg (abs_nonneg _) ((abs_nonneg _).trans h1)
  linarith

lemma f1 (a b c : ℝ) (p : Phase) : (field a b c p).1 = A p.1 * B p.2 := by
  unfold field slow A B; simp only; field_simp

lemma f2 (a b c : ℝ) (p : Phase) : (field a b c p).2 =
    -a * (A p.1 * B p.2) - b * ((1 - A p.1) * B p.2) - c * (B p.1 * A p.2) := by
  unfold field slow A B; simp only; field_simp; ring

noncomputable def N (a b c : ℝ) := 1 + |a| + |b| + |c|

lemma comb (a b c u v w M : ℝ) (hu : |u| ≤ M) (hv : |v| ≤ M) (hw : |w| ≤ M) :
    |-a*u - b*v - c*w| ≤ (|a|+|b|+|c|)*M := by
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_neg]
  nlinarith [mul_le_mul_of_nonneg_left hu (abs_nonneg a), mul_le_mul_of_nonneg_left hv (abs_nonneg b), mul_le_mul_of_nonneg_left hw (abs_nonneg c)]

lemma fbound (a b c : ℝ) (p : Phase) : ‖field a b c p‖ ≤ N a b c := by
  have m : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |x*y| ≤ 1 := fun x y hx hy => by
    rw [abs_mul]; exact mul_le_one₀ hx (abs_nonneg _) hy
  have hb : ∀ x, |B x| ≤ 1 := fun x => (bB x).trans (by norm_num)
  have h0 := abs_nonneg a
  have h1 := abs_nonneg b
  have h2 := abs_nonneg c
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, f1, f2]
  unfold N
  constructor
  · exact (m _ _ (bA _) (hb _)).trans (by linarith)
  · refine (comb a b c _ _ _ 1 (m _ _ (bA _) (hb _)) (m _ _ (bC _) (hb _)) (m _ _ (hb _) (bA _))).trans (by linarith)

lemma flip (a b c : ℝ) (p p' : Phase) : dist (field a b c p) (field a b c p') ≤ 2 * N a b c * dist p p' := by
  have h1 : |p.1 - p'.1| ≤ dist p p' := by
    rw [Prod.dist_eq]; exact le_max_left _ _
  have h2 : |p.2 - p'.2| ≤ dist p p' := by
    rw [Prod.dist_eq]; exact le_max_right _ _
  have hb : ∀ x, |B x| ≤ 1 := fun x => (bB x).trans (by norm_num)
  have h0 := abs_nonneg a
  have h3 := abs_nonneg b
  have h4 := abs_nonneg c
  have hd : 0 ≤ dist p p' := dist_nonneg
  have P1 := prod (A p.1) (B p.2) (A p'.1) (B p'.2) _ (bA _) (hb _) ((lipA _ _).trans h1) ((lipB _ _).trans h2)
  have P2 := prod (1 - A p.1) (B p.2) (1 - A p'.1) (B p'.2) (dist p p') (bC _) (hb _) (by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact (lipA _ _).trans h1) ((lipB _ _).trans h2)
  have P3 := prod (B p.1) (A p.2) (B p'.1) (A p'.2) _ (hb _) (bA _) ((lipB _ _).trans h1) ((lipA _ _).trans h2)
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, f1, f1, f2, f2]
  unfold N
  constructor
  · refine P1.trans ?_
    nlinarith
  · have := comb a b c _ _ _ _ P1 P2 P3
    refine le_trans (le_of_eq ?_) (this.trans (by nlinarith))
    congr 1; ring

lemma fcont (a b c : ℝ) : Continuous (field a b c) :=
  (LipschitzWith.of_dist_le' (flip a b c)).continuous

lemma icont (a b c : ℝ) (p : Phase) (n : ℕ) : Continuous (iter a b c p n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact continuous_const.add (continuous_primitive
      (fun x y => ((fcont a b c).comp ih).intervalIntegrable x y) 0)

lemma expint (K s : ℝ) (hK : 0 < K) (g : ℝ → Phase) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ t, ‖g t‖ ≤ C * exp (K * |t|)) :
    ‖∫ t in (0:ℝ)..s, g t‖ ≤ C / K * exp (K * |s|) := by
  have base : ∀ u, 0 ≤ u → ∫ t in (0:ℝ)..u, C * exp (K*t) ≤ C / K * exp (K*u) := by
    intro u _
    have : ∫ t in (0:ℝ)..u, C * exp (K*t) = C/K * exp (K*u) - C/K * exp (K*0) := by
      apply integral_eq_sub_of_hasDerivAt (f := fun t => C/K * exp (K*t))
      · intro t _
        have := (((hasDerivAt_id t).const_mul K).exp).const_mul (C/K)
        refine this.congr_deriv ?_
        simp only [id_eq]; field_simp
      · exact (by fun_prop : Continuous fun t => C * exp (K*t)).intervalIntegrable _ _
    rw [this]
    have : 0 ≤ C/K * exp (K*0) := by positivity
    linarith
  have main : ∀ (g : ℝ → Phase), (∀ t, ‖g t‖ ≤ C * exp (K * |t|)) → ∀ u, 0 ≤ u →
      ‖∫ t in (0:ℝ)..u, g t‖ ≤ C / K * exp (K * u) := by
    intro g h u hu
    refine le_trans (norm_integral_le_of_norm_le hu ?_ ?_) (base u hu)
    · refine Filter.Eventually.of_forall (fun t ht => ?_)
      have := h t
      rwa [abs_of_pos ht.1] at this
    · exact (by fun_prop : Continuous fun t => C * exp (K*t)).intervalIntegrable _ _
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]; exact main g h s hs
  · rw [abs_of_nonpos hs]
    have e := integral_comp_neg (a := (0:ℝ)) (b := -s) g
    rw [neg_neg, neg_zero] at e
    rw [integral_symm, norm_neg, ← e]
    exact main (fun t => g (-t)) (fun t => by simpa using h (-t)) (-s) (by linarith)

lemma step (a b c : ℝ) (p : Phase) (n : ℕ) : ∀ s,
    dist (iter a b c p n s) (iter a b c p (n+1) s) ≤ exp (rate a b c * |s|) * (1/4:ℝ)^n := by
  have hN : 0 < N a b c := by unfold N; positivity
  have hK : rate a b c = 8 * N a b c := rfl
  induction n with
  | zero =>
    intro s
    simp only [iter, pow_zero, mul_one, dist_self_add_right]
    have h1 := norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := s) (C := N a b c)
      (f := fun _ => field a b c p) (fun t _ => fbound a b c p)
    rw [sub_zero] at h1
    refine h1.trans ?_
    have h2 := add_one_le_exp (rate a b c * |s|)
    rw [hK] at h2 ⊢
    nlinarith [mul_nonneg hN.le (abs_nonneg s)]
  | succ n ih =>
    intro s
    have i : ∀ m, IntervalIntegrable (fun t => field a b c (iter a b c p m t)) MeasureTheory.volume 0 s :=
      fun m => ((fcont a b c).comp (icont a b c p m)).intervalIntegrable _ _
    have e : dist (iter a b c p (n+1) s) (iter a b c p (n+1+1) s) =
        ‖∫ t in (0:ℝ)..s, (field a b c (iter a b c p n t) - field a b c (iter a b c p (n+1) t))‖ := by
      rw [integral_sub (i n) (i (n+1)), ← dist_eq_norm]
      exact dist_add_left _ _ _
    rw [e]
    have hK0 : 0 < rate a b c := by rw [hK]; positivity
    refine (expint (rate a b c) s hK0 _ (2 * N a b c * (1/4)^n) (by positivity) (fun t => ?_)).trans (le_of_eq ?_)
    · rw [← dist_eq_norm]
      refine (flip a b c _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (ih t) (by positivity)).trans (le_of_eq (by ring))
    · rw [hK]; field_simp; ring

end OMA_H_S

open OMA.S_mo_401978 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_401978.main := by
  intro a b c p
  have cauchy : ∀ s, CauchySeq (fun n => iter a b c p n s) := fun s =>
    cauchySeq_of_le_geometric (1/4) (exp (rate a b c * |s|)) (by norm_num) (fun n => step a b c p n s)
  choose q hq using fun s => cauchySeq_tendsto_of_complete (cauchy s)
  have hN : 0 ≤ N a b c := by unfold N; positivity
  have lip : ∀ n s t, dist (iter a b c p n s) (iter a b c p n t) ≤ N a b c * dist s t := by
    intro n s t
    cases n with
    | zero => simp only [iter, dist_self]; positivity
    | succ n =>
      have i : ∀ x y, IntervalIntegrable (fun t => field a b c (iter a b c p n t)) MeasureTheory.volume x y :=
        fun x y => ((fcont a b c).comp (icont a b c p n)).intervalIntegrable _ _
      simp only [iter]
      rw [dist_add_left, dist_eq_norm, integral_interval_sub_left (i _ _) (i _ _), Real.dist_eq]
      exact norm_integral_le_of_norm_le_const (fun t _ => fbound a b c _)
  have qc : Continuous q :=
    (LipschitzWith.of_dist_le' (f := q) (K := N a b c) (fun s t =>
      le_of_tendsto' ((hq s).dist (hq t)) (fun n => lip n s t))).continuous
  have eq : ∀ s, q s = p + ∫ t in (0:ℝ)..s, field a b c (q t) := by
    intro s
    refine tendsto_nhds_unique ((hq s).comp (tendsto_add_atTop_nat 1)) ?_
    change Tendsto (fun n => p + ∫ t in (0:ℝ)..s, field a b c (iter a b c p n t)) atTop _
    refine tendsto_const_nhds.add ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => N a b c) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall (fun n => ((fcont a b c).comp (icont a b c p n)).aestronglyMeasurable)
    · exact Eventually.of_forall (fun n => Eventually.of_forall (fun t _ => fbound a b c _))
    · exact Eventually.of_forall (fun t _ => ((fcont a b c).tendsto _).comp (hq t))
  have qd : ∀ s, HasDerivAt q (field a b c (q s)) s := by
    intro s
    have h := (((fcont a b c).comp qc).integral_hasStrictDerivAt 0 s).hasDerivAt.const_add p
    exact h.congr_of_eventuallyEq (Eventually.of_forall eq)
  have sc : Continuous (fun t => slow (q t)) := by
    unfold slow
    refine continuous_const.div (by fun_prop) (fun t => ?_)
    positivity
  have sp : ∀ s, 0 < slow (q s) := fun s => by unfold slow; positivity
  have cd : ∀ s, HasStrictDerivAt (clock q) (slow (q s)) s := fun s =>
    sc.integral_hasStrictDerivAt 0 s
  have mono : StrictMono (clock q) :=
    strictMono_of_hasDerivAt_pos (fun s => (cd s).hasDerivAt) sp
  have c0 : clock q 0 = 0 := by simp [clock]
  have cc : Continuous (clock q) :=
    continuous_iff_continuousAt.2 (fun s => (cd s).hasDerivAt.continuousAt)
  have inv : ∀ s, Function.invFun (clock q) (clock q s) = s :=
    Function.leftInverse_invFun mono.injective
  refine ⟨q, hq, ?_, qc, mono, c0, ?_, isPreconnected_range cc, ?_⟩
  · intro s n
    have h := dist_le_of_le_geometric_of_tendsto (1/4) (exp (rate a b c * |s|)) (by norm_num)
      (fun n => step a b c p n s) (hq s) n
    refine h.trans ?_
    have e1 : exp (rate a b c * |s|) ≤ exp (rate a b c * s) + exp (-(rate a b c * s)) := by
      rcases abs_cases s with ⟨hs, _⟩ | ⟨hs, _⟩
      · rw [hs]; linarith [exp_pos (-(rate a b c * s))]
      · rw [hs, mul_neg]; linarith [exp_pos (rate a b c * s)]
    have e2 : (1/4:ℝ)^n ≤ (1/2)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have e3 := mul_le_mul e1 e2 (by positivity) (by positivity)
    have e4 : 0 ≤ (exp (rate a b c * s) + exp (-(rate a b c * s))) * (1/2:ℝ)^n := by positivity
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  · exact (isOpenMap_of_hasStrictDerivAt cd (fun s => (sp s).ne')).isOpen_range
  · intro sol
    constructor
    · change q (Function.invFun (clock q) 0) = p
      have := inv 0
      rw [c0] at this
      rw [this, eq 0, integral_same, add_zero]
    · rintro t ⟨s, rfl⟩
      have hs := cd s
      have ne := (sp s).ne'
      have li := (hs.hasStrictFDerivAt_equiv ne).to_localInverse
      have gd : HasDerivAt (Function.invFun (clock q)) (slow (q s))⁻¹ (clock q s) := by
        have h1 := (hs.to_localInverse ne).hasDerivAt
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [(hs.hasStrictFDerivAt_equiv ne).eventually_right_inverse] with y hy
        have := inv ((hs.hasStrictFDerivAt_equiv ne).localInverse _ _ _ y)
        rw [hy] at this
        exact this
      have q1 : HasDerivAt (fun r => (q r).1) (field a b c (q s)).1 s :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (qd s)
      have q2 : HasDerivAt (fun r => (q r).2) (field a b c (q s)).2 s :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (qd s)
      have est : sol (clock q s) = q s := by
        change q (Function.invFun (clock q) (clock q s)) = q s
        rw [inv]
      rw [est]
      constructor
      · have h := HasDerivAt.comp (clock q s) (h₂ := fun r => (q r).1) (by rw [inv]; exact q1) gd
        refine h.congr_deriv ?_
        simp only [field]
        field_simp
      · have h := HasDerivAt.comp (clock q s) (h₂ := fun r => (q r).2) (by rw [inv]; exact q2) gd
        refine h.congr_deriv ?_
        simp only [field]
        field_simp
