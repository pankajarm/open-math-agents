import OMAStatements.S_mo_397300_c2
import Mathlib

namespace SphereGraph
open MeasureTheory OMA.S_mo_397300_c2

lemma expN_deriv (N p : E4) (t : ℝ) :
    HasDerivAt (expN N p) (-Real.sin t • p + Real.cos t • N) t :=
  ((Real.hasDerivAt_cos t).smul_const p).add ((Real.hasDerivAt_sin t).smul_const N)

lemma comb_norm {N p : E4} (hN : ‖N‖ = 1) (hp : ‖p‖ = 1) (h : inner ℝ p N = 0) (a b : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1) : ‖a • p + b • N‖ = 1 := by
  have : ‖a • p + b • N‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, hN, hp, inner_smul_left, inner_smul_right, h]
    simp [hab]
  nlinarith [norm_nonneg (a • p + b • N)]

lemma geodesic {N : E4} (hN : ‖N‖ = 1) (p : E4) (hp : ‖p‖ = 1) (h : inner ℝ p N = 0) :
    expN N p 0 = p ∧ deriv (expN N p) 0 = N ∧
      ∀ t, ‖expN N p t‖ = 1 ∧ ‖deriv (expN N p) t‖ = 1 ∧ deriv (deriv (expN N p)) t = -expN N p t := by
  have d : deriv (expN N p) = fun t => -Real.sin t • p + Real.cos t • N :=
    funext fun t => (expN_deriv N p t).deriv
  refine ⟨by simp [expN], by rw [d]; simp, fun t => ⟨?_, ?_, ?_⟩⟩
  · exact comb_norm hN hp h _ _ (Real.cos_sq_add_sin_sq t)
  · rw [d]
    exact comb_norm hN hp h _ _ (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq t)
  · rw [d]
    have := ((Real.hasDerivAt_sin t).neg.smul_const p).add ((Real.hasDerivAt_cos t).smul_const N)
    refine (HasDerivAt.deriv this).trans ?_
    unfold expN
    rw [neg_add, neg_smul, neg_smul]

section
variable {N : E4} {X : ℝ × ℝ → E4}

lemma orthX (hX : ContDiff ℝ 1 X) (h1 : ∀ x, ‖X x‖ = 1) (x v : ℝ × ℝ) :
    inner ℝ (X x) (fderiv ℝ X x v) = 0 := by
  have hd := (hX.differentiable one_ne_zero x).hasFDerivAt
  have a := hd.inner ℝ hd
  have c : (fun y => inner ℝ (X y) (X y)) = fun _ => (1 : ℝ) := by
    funext y; rw [real_inner_self_eq_norm_sq, h1]; norm_num
  rw [c] at a
  have := DFunLike.congr_fun (a.unique (hasFDerivAt_const (1 : ℝ) x)) v
  simp [real_inner_comm] at this
  linarith

lemma orthN (hX : ContDiff ℝ 1 X) (h1 : ∀ x, inner ℝ (X x) N = 0) (x v : ℝ × ℝ) :
    inner ℝ N (fderiv ℝ X x v) = 0 := by
  have hd := (hX.differentiable one_ne_zero x).hasFDerivAt
  have a := hd.inner ℝ (hasFDerivAt_const N x)
  have c : (fun y => inner ℝ (X y) N) = fun _ => (0 : ℝ) := funext h1
  rw [c] at a
  have := DFunLike.congr_fun (a.unique (hasFDerivAt_const (0 : ℝ) x)) v
  simp at this
  rw [real_inner_comm]; exact this

lemma graph_fderiv (hX : ContDiff ℝ 1 X) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x v : ℝ × ℝ) :
    fderiv ℝ (normalGraph N X f) x v = Real.cos (f x) • fderiv ℝ X x v +
      (fderiv ℝ f x v) • (-Real.sin (f x) • X x + Real.cos (f x) • N) := by
  have hd := (hX.differentiable one_ne_zero x).hasFDerivAt
  have hg := (hf.differentiable one_ne_zero x).hasFDerivAt
  have a := (hg.cos.smul hd).add (hg.sin.smul_const N)
  have : fderiv ℝ (normalGraph N X f) x = _ := HasFDerivAt.fderiv a
  rw [this]
  simp [smul_smul]
  module

lemma gram_graph (hN : ‖N‖ = 1) (hX : ContDiff ℝ 1 X) (h1 : ∀ x, ‖X x‖ = 1)
    (h2 : ∀ x, inner ℝ (X x) N = 0) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x : ℝ × ℝ) (i j : Fin 2) :
    gram (normalGraph N X f) x i j =
      Real.cos (f x) ^ 2 * gram X x i j + fderiv ℝ f x (dir i) * fderiv ℝ f x (dir j) := by
  unfold gram
  rw [graph_fderiv hX hf, graph_fderiv hX hf]
  have a1 := orthX hX h1 x (dir i)
  have a2 := orthX hX h1 x (dir j)
  have b1 := orthN hX h2 x (dir i)
  have b2 := orthN hX h2 x (dir j)
  have a1' := (real_inner_comm (X x) (fderiv ℝ X x (dir i))).trans a1
  have b1' := (real_inner_comm N (fderiv ℝ X x (dir i))).trans b1
  have nn : inner ℝ N N = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hN]; norm_num
  have xx : inner ℝ (X x) (X x) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have nx : inner ℝ N (X x) = (0 : ℝ) := (real_inner_comm _ _).trans (h2 x)
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, a2, b2,
    a1', b1', nn, xx, nx, h2 x, conj_trivial]
  linear_combination (fderiv ℝ f x (dir i) * fderiv ℝ f x (dir j)) * Real.sin_sq_add_cos_sq (f x)

end

/-- The determinant of the first fundamental form of the graph of `f + s η`. -/
noncomputable def P (X : ℝ × ℝ → E4) (f η : ℝ × ℝ → ℝ) (s : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.cos (f x + s * η x) ^ 2 * (Real.cos (f x + s * η x) ^ 2 * detg X x +
    (cof X f f x + 2 * s * cof X f η x + s ^ 2 * cof X η η x))

noncomputable def P' (X : ℝ × ℝ → E4) (f η : ℝ × ℝ → ℝ) (s : ℝ) (x : ℝ × ℝ) : ℝ :=
  2 * Real.cos (f x + s * η x) * (-Real.sin (f x + s * η x) * η x) *
    (Real.cos (f x + s * η x) ^ 2 * detg X x +
      (cof X f f x + 2 * s * cof X f η x + s ^ 2 * cof X η η x)) +
  Real.cos (f x + s * η x) ^ 2 *
    (2 * Real.cos (f x + s * η x) * (-Real.sin (f x + s * η x) * η x) * detg X x +
      (2 * cof X f η x + 2 * s * cof X η η x))

lemma P_deriv (X : ℝ × ℝ → E4) (f η : ℝ × ℝ → ℝ) (s : ℝ) (x : ℝ × ℝ) :
    HasDerivAt (fun s => P X f η s x) (P' X f η s x) s := by
  have l : HasDerivAt (fun s : ℝ => f x + s * η x) (η x) s := by
    simpa using ((hasDerivAt_id s).mul_const (η x)).const_add (f x)
  have c := l.cos.pow 2
  have q : HasDerivAt (fun s : ℝ => cof X f f x + 2 * s * cof X f η x + s ^ 2 * cof X η η x)
      (2 * cof X f η x + 2 * s * cof X η η x) s := by
    have a := (((hasDerivAt_id s).const_mul 2).mul_const (cof X f η x)).const_add (cof X f f x)
    have b := (hasDerivAt_pow 2 s).mul_const (cof X η η x)
    exact (a.add b).congr_deriv (by simp)
  have := c.mul ((c.mul_const (detg X x)).add q)
  refine this.congr_deriv ?_
  unfold P'
  simp

lemma gram_cont {X : ℝ × ℝ → E4} (hX : ContDiff ℝ 1 X) (i j : Fin 2) :
    Continuous fun x => gram X x i j := by
  have := hX.continuous_fderiv one_ne_zero
  exact (this.clm_apply continuous_const).inner (this.clm_apply continuous_const)

lemma cof_cont {X : ℝ × ℝ → E4} (hX : ContDiff ℝ 1 X) {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) : Continuous (cof X u v) := by
  have a := fun i => (hu.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := dir i))
  have b := fun i => (hv.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := dir i))
  have g := gram_cont hX
  exact (((g 1 1).mul ((a 0).mul (b 0))).sub
    ((g 0 1).mul (((a 0).mul (b 1)).add ((a 1).mul (b 0))))).add ((g 0 0).mul ((a 1).mul (b 1)))

lemma detg_cont {X : ℝ × ℝ → E4} (hX : ContDiff ℝ 1 X) : Continuous (detg X) :=
  ((gram_cont hX 0 0).mul (gram_cont hX 1 1)).sub ((gram_cont hX 0 1).pow 2)

lemma P_cont {X : ℝ × ℝ → E4} (hX : ContDiff ℝ 1 X) {f η : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hη : ContDiff ℝ 1 η) : Continuous (fun q : ℝ × (ℝ × ℝ) => P X f η q.1 q.2) ∧
      Continuous (fun q : ℝ × (ℝ × ℝ) => P' X f η q.1 q.2) := by
  have c1 := (cof_cont hX hf hf).comp (continuous_snd (X := ℝ) (Y := ℝ × ℝ))
  have c2 := (cof_cont hX hf hη).comp (continuous_snd (X := ℝ) (Y := ℝ × ℝ))
  have c3 := (cof_cont hX hη hη).comp (continuous_snd (X := ℝ) (Y := ℝ × ℝ))
  have c4 := (detg_cont hX).comp (continuous_snd (X := ℝ) (Y := ℝ × ℝ))
  have c5 := hf.continuous.comp (continuous_snd (X := ℝ) (Y := ℝ × ℝ))
  have c6 := hη.continuous.comp (continuous_snd (X := ℝ) (Y := ℝ × ℝ))
  simp only [Function.comp_def] at c1 c2 c3 c4 c5 c6
  constructor
  · unfold P; fun_prop
  · unfold P'; fun_prop

lemma cof_nonneg (X : ℝ × ℝ → E4) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : 0 ≤ cof X f f x := by
  have : cof X f f x = ‖(fderiv ℝ f x (dir 0)) • fderiv ℝ X x (dir 1) -
      (fderiv ℝ f x (dir 1)) • fderiv ℝ X x (dir 0)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold cof gram
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [real_inner_comm (fderiv ℝ X x (dir 0)) (fderiv ℝ X x (dir 1))]
    ring
  rw [this]; positivity

lemma area_eq {N : E4} {X : ℝ × ℝ → E4} (hN : ‖N‖ = 1) (hX : ContDiff ℝ 1 X) (h1 : ∀ x, ‖X x‖ = 1)
    (h2 : ∀ x, inner ℝ (X x) N = 0) {f η : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hη : ContDiff ℝ 1 η)
    (K : Set (ℝ × ℝ)) (s : ℝ) :
    area (normalGraph N X (fun x => f x + s * η x)) K = ∫ x in K, √(P X f η s x) := by
  unfold area
  congr 1
  funext x
  congr 1
  have hs : ContDiff ℝ 1 fun x => f x + s * η x := hf.add (contDiff_const.mul hη)
  have d : ∀ v, fderiv ℝ (fun x => f x + s * η x) x v = fderiv ℝ f x v + s * fderiv ℝ η x v := by
    intro v
    have := ((hf.differentiable one_ne_zero x).hasFDerivAt).add
      (((hη.differentiable one_ne_zero x).hasFDerivAt).const_mul s)
    have e : fderiv ℝ (fun x => f x + s * η x) x = _ := HasFDerivAt.fderiv this
    rw [e]; simp
  rw [gram_graph hN hX h1 h2 hs, gram_graph hN hX h1 h2 hs, gram_graph hN hX h1 h2 hs]
  simp only [d]
  unfold P detg cof
  ring

lemma sqrt_integral (p p' : ℝ → ℝ × ℝ → ℝ) (hP : Continuous fun q : ℝ × (ℝ × ℝ) => p q.1 q.2)
    (hP' : Continuous fun q : ℝ × (ℝ × ℝ) => p' q.1 q.2)
    (hd : ∀ s x, HasDerivAt (fun s => p s x) (p' s x) s) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (pos0 : ∀ x ∈ K, 0 < p 0 x) :
    HasDerivAt (fun s : ℝ => ∫ x in K, √(p s x)) (∫ x in K, p' 0 x / (2 * √(p 0 x))) 0 := by
  have hU : IsOpen {q : ℝ × (ℝ × ℝ) | 0 < p q.1 q.2} := isOpen_lt continuous_const hP
  have h0 : ({0} : Set ℝ) ×ˢ K ⊆ {q : ℝ × (ℝ × ℝ) | 0 < p q.1 q.2} := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [Set.mem_singleton_iff] at ha
    change a = 0 at ha
    subst ha
    exact pos0 b hb
  obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma isCompact_singleton hK hU h0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hu 0 (hu0 rfl)
  have hsub : ∀ s ∈ Metric.closedBall (0 : ℝ) (δ / 2), ∀ x ∈ K, 0 < p s x := by
    intro s hs x hx
    exact huv (Set.mk_mem_prod (hball (Metric.closedBall_subset_ball (by linarith) hs)) (hv hx))
  have hcont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => p' q.1 q.2 / (2 * √(p q.1 q.2)))
      (Metric.closedBall 0 (δ / 2) ×ˢ K) := by
    refine hP'.continuousOn.div ((continuous_const.mul hP.sqrt).continuousOn) ?_
    intro q hq
    exact (mul_pos two_pos (Real.sqrt_pos.mpr (hsub q.1 hq.1 q.2 hq.2))).ne'
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) (δ / 2)).prod hK).exists_bound_of_continuousOn hcont
  have cs : ∀ s, Continuous fun x => p s x := fun s =>
    hP.comp (continuous_const.prodMk continuous_id)
  have cs' : ∀ s, Continuous fun x => p' s x := fun s =>
    hP'.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict K)
    (F := fun s x => √(p s x)) (F' := fun s x => p' s x / (2 * √(p s x)))
    (x₀ := 0) (s := Metric.closedBall 0 (δ / 2)) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds 0 (by linarith))
    (Filter.Eventually.of_forall fun s => (cs s).sqrt.aestronglyMeasurable)
    ((cs 0).sqrt.continuousOn.integrableOn_compact hK)
    (((cs' 0).measurable.div (measurable_const.mul (cs 0).sqrt.measurable)).aestronglyMeasurable)
    ((ae_restrict_iff' hK.measurableSet).mpr (Filter.Eventually.of_forall fun x hx s hs =>
      hC (s, x) (Set.mk_mem_prod hs hx)))
    (integrableOn_const hK.measure_lt_top.ne)
    ((ae_restrict_iff' hK.measurableSet).mpr (Filter.Eventually.of_forall fun x hx s hs =>
      (hd s x).sqrt (hsub s hs x hx).ne'))).2

lemma variation {X : ℝ × ℝ → E4} (hX : ContDiff ℝ 1 X) {f η : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hη : ContDiff ℝ 1 η) (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hD : ∀ x ∈ K, 0 < detg X x)
    (hb : ∀ x ∈ K, |f x| < Real.pi / 2) :
    HasDerivAt (fun s : ℝ => ∫ x in K, √(P X f η s x)) (∫ x in K, firstVariation X f η x) 0 := by
  obtain ⟨hP, hP'⟩ := P_cont hX hf hη
  have e : ∀ x, P X f η 0 x = Real.cos (f x) ^ 2 * (Real.cos (f x) ^ 2 * detg X x + cof X f f x) := by
    intro x; unfold P; simp
  have pos0 : ∀ x ∈ K, 0 < P X f η 0 x := by
    intro x hx
    have hc : 0 < Real.cos (f x) := Real.cos_pos_of_mem_Ioo (abs_lt.mp (hb x hx))
    have h1 := hD x hx
    have h2 := cof_nonneg X f x
    rw [e]
    exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg (mul_pos (by positivity) h1) h2)
  refine (sqrt_integral _ _ hP hP' (fun s x => P_deriv X f η s x) K hK pos0).congr_deriv ?_
  refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
  have hs := Real.sqrt_pos.mpr (pos0 x hx)
  change P' X f η 0 x / (2 * √(P X f η 0 x)) = firstVariation X f η x
  unfold firstVariation
  rw [← e, div_eq_div_iff (by positivity) hs.ne']
  unfold P'
  simp only [zero_mul, add_zero, mul_zero]
  ring

end SphereGraph

open SphereGraph OMA.S_mo_397300_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_397300_c2.main := by
  intro N hN
  refine ⟨geodesic hN, fun X hX h1 h2 => ⟨fun f hf x i j => gram_graph hN hX h1 h2 hf x i j,
    fun K hK hD f η hf hη hb => ?_⟩⟩
  have := variation hX hf hη K hK hD hb
  have e : (fun s : ℝ => area (normalGraph N X (fun x => f x + s * η x)) K) =
      fun s => ∫ x in K, √(P X f η s x) := funext fun s => area_eq hN hX h1 h2 hf hη K s
  rw [e]
  exact this
