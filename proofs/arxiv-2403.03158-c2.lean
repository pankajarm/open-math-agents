import OMAStatements.S_arxiv_2403_03158_c2

open OMA.S_arxiv_2403_03158_c2 MeasureTheory Set
noncomputable section

variable {M N n T : ℝ} {f g h : Profile}

private lemma ctrlPos (hf : Control M f) : 0 ≤ M :=
  (abs_nonneg _).trans (hf.2.2 0)

private lemma good (hf : Control M f) (hg : Control N g) (x : ℝ) :
    Integrable (fun y => f y * g (x-y)) := by
  apply hf.1.mul_bdd (c := N) (hg.1.comp_sub_left x).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hg.2.2 (x-y)

private lemma convSwap (f g : Profile) : conv f g = conv g f := by
  funext x
  rw [conv,← convolution_mul,convolution_mul_swap,conv]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun y => mul_comm _ _))

private lemma convEst (hf : Control M f) (hg : Control N g)
    {K : ℝ} (hK : ∀ y, |g y| ≤ K) (x : ℝ) : |conv f g x| ≤ M*K := by
  calc
    _ ≤ ∫ y, |f y * g (x-y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y, |f y| * K := by
      apply integral_mono (good hf hg x).abs (hf.1.abs.mul_const K)
      intro y
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _)
    _ = (∫ y, |f y|) * K := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hf.2.1 ((abs_nonneg _).trans (hK 0))

private lemma ctrlConv (hf : Control M f) (hg : Control N g) :
    Control (M*N) (conv f g) := by
  have a : Integrable (conv f g) :=
    hf.1.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg.1
  refine ⟨a,?_,convEst hf hg hg.2.2⟩
  calc
    _ ≤ ∫ x, conv (fun y => |f y|) (fun y => |g y|) x := by
      apply integral_mono a.abs (hf.1.abs.integrable_convolution
        (ContinuousLinearMap.mul ℝ ℝ) hg.1.abs)
      intro x
      change |conv f g x| ≤ conv (fun y => |f y|) (fun y => |g y|) x
      simpa only [conv, abs_mul] using (abs_integral_le_integral_abs
        (μ := volume) (f := fun y => f y * g (x-y)))
    _ = (∫ y, |f y|) * (∫ y, |g y|) :=
      integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf.1.abs hg.1.abs
    _ ≤ _ := mul_le_mul hf.2.1 hg.2.1 (by positivity) (ctrlPos hf)

private lemma ctrlAdd (hf : Control M f) (hg : Control N g) :
    Control (M+N) (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1,?_,fun x => (abs_add_le _ _).trans
    (add_le_add (hf.2.2 x) (hg.2.2 x))⟩
  calc
    _ ≤ ∫ x, |f x|+|g x| := integral_mono (hf.1.add hg.1).abs
      (hf.1.abs.add hg.1.abs) (fun _ => abs_add_le _ _)
    _ ≤ _ := by rw [integral_add hf.1.abs hg.1.abs]; exact add_le_add hf.2.1 hg.2.1

private lemma ctrlShift (hf : Control M f) (a : ℝ) : Control M (fun x => f (x-a)) := by
  refine ⟨hf.1.comp_sub_right a,?_,fun _ => hf.2.2 _⟩
  exact (integral_sub_right_eq_self (fun x => |f x|) a).trans_le hf.2.1

private lemma ctrlPacket (hf : Control M f) (n : ℝ) : Control (M+M) (packet n f) := by
  unfold packet
  simpa only [sub_neg_eq_add] using ctrlAdd (ctrlShift hf n) (ctrlShift hf (-n))

private lemma ctrlSub (hf : Control M f) (hg : Control N g) :
    Control (M+N) (fun x => f x-g x) := by
  have hg' : Control N (fun x => -g x) := by
    refine ⟨hg.1.neg,?_,?_⟩
    · simpa only [abs_neg] using hg.2.1
    · intro x
      simpa only [abs_neg] using hg.2.2 x
  simpa only [sub_eq_add_neg] using ctrlAdd hf hg'

private lemma shiftConv (f g : Profile) (a b x : ℝ) :
    conv (fun t => f (t-a)) (fun t => g (t-b)) x = conv f g (x-(a+b)) := by
  rw [conv,conv,← integral_add_right_eq_self (fun y => f (y-a) * g (x-y-b)) a]
  apply integral_congr_ae
  filter_upwards with y
  rw [add_sub_cancel_right,show x-(y+a)-b=x-(a+b)-y by ring]

private lemma convChange {P D : ℝ} (hf : Control M f) (hg : Control N g) (hh : Control P h)
    (hd : ∀ x, |g x - h x| ≤ D) (x : ℝ) :
    |conv f g x - conv f h x| ≤ M*D := by
  have e : conv f g x - conv f h x = conv f (fun x => g x-h x) x := by
    unfold conv
    rw [← integral_sub (good hf hg x) (good hf hh x)]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun y => (mul_sub _ _ _).symm))
  rw [e]
  exact convEst hf (ctrlSub hg hh) hd x

private lemma lipschitzCube (hf : Control M f) (hg : Control (M+M) g)
    {D : ℝ} (hd : ∀ x, |f x - g x| ≤ D) (x : ℝ) :
    |cube f x - cube g x| ≤ 7*M^2*D := by
  have h₂ : ∀ y, |conv f f y - conv g g y| ≤ M*D+(M+M)*D := by
    intro y
    refine (abs_sub_le _ (conv f g y) _).trans (add_le_add
      (convChange hf hf hg hd y) ?_)
    rw [convSwap f g]
    exact convChange hg hf hg hd y
  unfold cube
  refine (abs_sub_le _ (conv f (conv g g) x) _).trans ?_
  have a := convChange hf (ctrlConv hf hf) (ctrlConv hg hg) h₂ x
  have b := convChange (ctrlConv hg hg) hf hg hd x
  rw [convSwap (conv g g) f,convSwap (conv g g) g] at b
  linarith

private lemma packetLeft (hf : Control M f) (hg : Control N g) (n : ℝ) :
    conv (packet n f) g = packet n (conv f g) := by
  funext x
  have h : Integrable (fun y => f (y+n) * g (x-y)) := by
    simpa only [sub_neg_eq_add] using good (ctrlShift hf (-n)) hg x
  have e1 := shiftConv f g n 0 x
  have e2 := shiftConv f g (-n) 0 x
  simp only [sub_zero,add_zero,sub_neg_eq_add] at e1 e2
  change (∫ y, (f (y-n)+f (y+n))*g (x-y)) = conv f g (x-n)+conv f g (x+n)
  rw [← e1, ← e2, conv,conv, ← integral_add (good (ctrlShift hf n) hg x) h]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun y => add_mul _ _ _))

private lemma packetRight (hf : Control M f) (hg : Control N g) (n : ℝ) :
    conv f (packet n g) = packet n (conv f g) := by
  rw [convSwap,packetLeft hg hf,convSwap g]

private lemma packetCube (hf : Control M f) (n x : ℝ) :
    cube (packet n f) x =
      3*cube f (x-n)+3*cube f (x+n)+cube f (x-3*n)+cube f (x+3*n) := by
  have h := ctrlPacket hf n
  have j := ctrlConv hf hf
  unfold cube
  rw [packetLeft hf (ctrlConv h h), packetLeft hf h,packetRight hf hf,
    packetRight hf (ctrlPacket j n),packetRight hf j]
  unfold packet
  ring_nf

private lemma momentConv {K L : ℝ} (hf : Control M f) (hg : Control N g)
    (h₁ : ∀ x, x^2 * |f x| ≤ K) (h₂ : ∀ x, x^2 * |g x| ≤ L) (x : ℝ) :
    x^2 * |conv f g x| ≤ 2*K*N + 2*L*M := by
  have hk : 0 ≤ K := (by simpa using h₁ 0)
  have hl : 0 ≤ L := (by simpa using h₂ 0)
  calc
    _ ≤ x^2 * ∫ y, |f y * g (x-y)| :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (sq_nonneg _)
    _ = ∫ y, x^2 * |f y * g (x-y)| := (integral_const_mul _ _).symm
    _ ≤ ∫ y, 2*K*|g (x-y)| + 2*L*|f y| := by
      refine integral_mono ((good hf hg x).abs.const_mul _)
        (((hg.1.abs.comp_sub_left x).const_mul _).add (hf.1.abs.const_mul _)) ?_
      intro y
      simp only [abs_mul]
      have e : x^2 ≤ 2*y^2 + 2*(x-y)^2 := by nlinarith [sq_nonneg (2*y-x)]
      linarith only [mul_le_mul_of_nonneg_right e
        (mul_nonneg (abs_nonneg (f y)) (abs_nonneg (g (x-y)))),
        mul_le_mul_of_nonneg_right (h₁ y) (abs_nonneg (g (x-y))),
        mul_le_mul_of_nonneg_right (h₂ (x-y)) (abs_nonneg (f y))]
    _ = 2*K*(∫ y, |g y|) + 2*L*(∫ y, |f y|) := by
      rw [integral_add ((hg.1.abs.comp_sub_left x).const_mul _) (hf.1.abs.const_mul _),
        integral_const_mul,integral_const_mul,integral_sub_left_eq_self (fun y => |g y|)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hg.2.1 (by positivity))
      (mul_le_mul_of_nonneg_left hf.2.1 (by positivity))

private lemma momentCube (hf : Control M f) (h : ∀ x, x^4 * |f x| ≤ M) (x : ℝ) :
    x^2 * |cube f x| ≤ 10*M^3 := by
  have h₂ : ∀ x, x^2 * |f x| ≤ M := by
    intro t
    by_cases ht : t^2 ≤ 1
    · exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (hf.2.2 t)
    · have e : t^2 ≤ t^4 := by nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ t^2-1 by linarith)]
      exact (mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans (h t)
  unfold cube
  refine (momentConv hf (ctrlConv hf hf) h₂ (momentConv hf hf h₂ h₂) x).trans ?_
  exact le_of_eq (by ring)

private lemma harmonic (hf : Control M f) (h : ∀ x, x^4 * |f x| ≤ M)
    (x y : ℝ) (hy : n^2 ≤ y^2 + (|x|-n)^2) :
    n^2 * |cube f y| ≤ 10*M^3 * (1+(|x|-n)^2) := by
  have a : |cube f y| ≤ 10*M^3 := by
    have z := ctrlPos hf
    have v := (ctrlConv hf (ctrlConv hf hf)).2.2 y
    unfold cube
    linarith [show 0 ≤ M^3 by positivity]
  linarith only [mul_le_mul_of_nonneg_right hy (abs_nonneg (cube f y)),
    momentCube hf h y,mul_le_mul_of_nonneg_left a (sq_nonneg (|x|-n))]

private lemma thirdBound (hf : Control M f) (h : ∀ x, x^4 * |f x| ≤ M) (x n : ℝ) :
    n^2 * |cube f (x-3*n)| ≤ 10*M^3 * (1+(|x|-n)^2) ∧
    n^2 * |cube f (x+3*n)| ≤ 10*M^3 * (1+(|x|-n)^2) := by
  have h₁ : n^2 ≤ (|x|-3*n)^2 + (|x|-n)^2 := by
    nlinarith [sq_nonneg (|x|-2*n)]
  have h₂ : n^2 ≤ (|x|+3*n)^2 + (|x|-n)^2 := by
    nlinarith [sq_nonneg (|x|+n)]
  constructor <;> apply harmonic hf h <;>
    rcases le_total 0 x with hx|hx
  all_goals first | (rw [abs_of_nonneg hx] at *; linarith only [h₁,h₂]) |
    (rw [abs_of_nonpos hx] at *; linarith only [h₁,h₂])

private def packetDefect (n : ℝ) (f : Profile) (x : ℝ) :=
  ((x-n)^2-(|x|-n)^2)*f (x-n) + ((x+n)^2-(|x|-n)^2)*f (x+n)
    - cube f (x-3*n) - cube f (x+3*n)

private lemma wrongSide (h : ∀ x, x^4*|f x| ≤ M) (u v : ℝ)
    (hu : n^2 ≤ u^2) (hv : v^2 ≤ u^2) :
    n^2 * |(u^2-v^2)*f u| ≤ M := by
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hv)]
  have a : n^2 * (u^2-v^2) ≤ u^4 := by
    refine (mul_le_mul hu (sub_le_self _ (sq_nonneg _))
      (sub_nonneg.mpr hv) (sq_nonneg _)).trans ?_
    exact le_of_eq (by ring)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right a (abs_nonneg _)).trans (h u)

private lemma residualBound (hf : Control M f) (h : ∀ x, x^4*|f x| ≤ M)
    (hM : 1 ≤ M) (hn : 1 ≤ n) (x : ℝ) :
    n^2 * |packetDefect n f x| ≤ 22*M^3*(1+(|x|-n)^2) := by
  have pair : n^2 * |((x-n)^2-(|x|-n)^2)*f (x-n) +
      ((x+n)^2-(|x|-n)^2)*f (x+n)| ≤ M := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx, sub_self,zero_mul,zero_add]
      apply wrongSide h
      · nlinarith
      · nlinarith
    · rw [abs_of_nonpos hx,show (-x-n)^2=(x+n)^2 by ring,sub_self,zero_mul,add_zero]
      apply wrongSide h
      · nlinarith
      · nlinarith
  obtain ⟨h₁,h₂⟩ := thirdBound hf h x n
  have h₃ : M ≤ M^3 := le_self_pow₀ hM (by decide)
  have h₄ : 0 ≤ M^3*(|x|-n)^2 := by positivity
  unfold packetDefect
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)) _).trans ?_
  linarith only [pair,h₁,h₂,h₃,h₄,show 0 ≤ M^3 by positivity]

private lemma derivativeError {a v : ℝ → Profile} {t : ℝ} (ha : Amplitude a t)
    (hv : SwiftHohenberg n v t) (hf : Control M (a t)) (x : ℝ) :
    HasDerivAt (fun s => v s x - packet n (a s) x)
      ((1-(|x|-n)^2)*(v t x - packet n (a t) x) + packetDefect n (a t) x +
      (cube (packet n (a t)) x - cube (v t) x)) t := by
  rw [packetCube hf]
  convert (hv x).sub ((ha (x-n)).add (ha (x+n))) using 1 <;> try rfl
  unfold packet packetDefect
  ring

private lemma scalarBarrier {E V : ℝ → ℝ} {B c : ℝ} (hB : 0 ≤ B) (h₀ : E 0 = 0)
    (d : ∀ t ∈ Icc 0 T, HasDerivAt E (V t) t)
    (k : ∀ t ∈ Icc 0 T, V t + c*E t ≤ c*B) (t : ℝ) (ht : t ∈ Icc 0 T) :
    E t ≤ B := by
  let G := fun t => (E t-B)*Real.exp (c*t)
  have h : ∀ s ∈ Icc 0 T, HasDerivAt G
      (V s * Real.exp (c*s) + (E s-B) * (Real.exp (c*s)*c)) s := by
    intro s hs
    have a : HasDerivAt (fun s : ℝ => c*s) c s := by
      simpa using (hasDerivAt_id' s).const_mul c
    exact ((d s hs).sub_const B).mul a.exp
  have a : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun s hs => (h s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (h s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(h s (interior_subset hs)).deriv]
      linarith only [mul_le_mul_of_nonneg_right (k s (interior_subset hs))
        (Real.exp_pos (c*s)).le]
  have u := a (show 0 ∈ Icc (0:ℝ) T from ⟨le_rfl,ht.1.trans ht.2⟩) ht ht.1
  have w : (E t-B)*Real.exp (c*t) ≤ 0 := by
    exact u.trans (by simp only [G,h₀,mul_zero,Real.exp_zero,mul_one]; linarith)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left w (Real.exp_pos _))

private lemma scalarSymmetric {E V : ℝ → ℝ} {B c : ℝ} (hB : 0 ≤ B) (h₀ : E 0 = 0)
    (d : ∀ t ∈ Icc 0 T, HasDerivAt E (V t) t)
    (k : ∀ t ∈ Icc 0 T, |V t + c*E t| ≤ c*B) (t : ℝ) (ht : t ∈ Icc 0 T) :
    |E t| ≤ B := by
  apply abs_le.mpr
  constructor
  · rw [neg_le]
    exact scalarBarrier (E := fun s => -E s) (V := fun s => -V s) (c := c)
      hB (by simp [h₀]) (fun s hs => (d s hs).neg)
      (fun s hs => by linarith only [(abs_le.mp (k s hs)).1]) t ht
  · exact scalarBarrier hB h₀ d (c := c) (fun s hs => (abs_le.mp (k s hs)).2) t ht

private def wtError (n L : ℝ) (E : ℝ → Profile) (t x : ℝ) :=
  n^2 * Real.exp (-(L*t)) * E t x

private lemma wtDerivative {E : ℝ → Profile} {L x t b : ℝ}
    (h : HasDerivAt (fun u => E u x) b t) :
    HasDerivAt (fun u => wtError n L E u x)
      (n^2 * Real.exp (-(L*t)) * (b - L*E t x)) t := by
  have a : HasDerivAt (fun u : ℝ => -(L*u)) (-L) t := by
    have h₁ : HasDerivAt (fun u : ℝ => L*u) L t := by simpa using (hasDerivAt_id' t).const_mul L
    exact h₁.neg
  convert (a.exp.const_mul (n^2)).mul h using 1 <;> try rfl
  ring

private lemma wtUnwrap {E : ℝ → Profile} {L x t D : ℝ}
    (h : |wtError n L E t x| ≤ D) :
    n^2 * |E t x| ≤ D * Real.exp (L*t) := by
  rw [wtError,abs_mul,abs_of_nonneg (by positivity),Real.exp_neg] at h
  rw [← div_le_iff₀ (Real.exp_pos _),div_eq_mul_inv]
  linarith only [h]

private lemma weightFactor {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) :
    Real.exp (-(L*t)) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hL ht)

private lemma weightLipschitz {A V : Profile} {L t D : ℝ}
    (ha : Control M A) (hv : Control M V) (hn : 1 ≤ n)
    (he : ∀ x, n^2 * |V x - packet n A x| ≤ D * Real.exp (L*t)) (x : ℝ) :
    n^2 * Real.exp (-(L*t)) * |cube (packet n A) x - cube V x| ≤ 7*M^2 * D := by
  have h : 0 < n^2 := by positivity
  have e := lipschitzCube hv (ctrlPacket ha n)
    (D := D * Real.exp (L*t) / n^2)
    (fun y => (le_div_iff₀' h).mpr (he y)) x
  rw [abs_sub_comm]
  apply (mul_le_mul_of_nonneg_left e (show 0 ≤ n^2 * Real.exp (-(L*t)) by positivity)).trans
  rw [Real.exp_neg]
  have n0 : 0 < n := by linarith
  have r := Real.exp_pos (L*t)
  exact le_of_eq (by field_simp)

private def Err (n : ℝ) (a v : ℝ → Profile) (t x : ℝ) :=
  v t x - packet n (a t) x

private def errSlope (n : ℝ) (a v : ℝ → Profile) (t x : ℝ) :=
  (1-(|x|-n)^2)*Err n a v t x + packetDefect n (a t) x +
    (cube (packet n (a t)) x - cube (v t) x)

private def rateGL (M : ℝ) := 2+14*M^2

private lemma oneStep {a v : ℝ → Profile} {t D : ℝ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (ht : 0 ≤ t) (hD : 0 ≤ D)
    (ha : Control M (a t)) (hv : Control M (v t))
    (h₄ : ∀ x, x^4 * |a t x| ≤ M)
    (he : ∀ y, |wtError n (rateGL M) (Err n a v) t y| ≤ D) (x : ℝ) :
    let L := rateGL M
    let c := 1+(|x|-n)^2+14*M^2
    |n^2 * Real.exp (-(L*t)) * (errSlope n a v t x - L*Err n a v t x)
        + c*wtError n L (Err n a v) t x| ≤ c*(D/2+22*M^3) := by
  dsimp only
  let w := n^2 * Real.exp (-(rateGL M*t))
  have w0 : 0 ≤ w := by unfold w; positivity
  have aux : w * |packetDefect n (a t) x| ≤ 22*M^3*(1+(|x|-n)^2) := by
    have a₀ := weightFactor ht (show 0 ≤ rateGL M by unfold rateGL; positivity)
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg n) a₀)
      (abs_nonneg _)).trans (residualBound ha h₄ hM hn _)
  have lip := weightLipschitz ha hv hn (L := rateGL M) (D := D) (t := t)
    (fun y => wtUnwrap (he y)) x
  have ident :
      w * (errSlope n a v t x - rateGL M*Err n a v t x)
        + (1+(|x|-n)^2+14*M^2)*wtError n (rateGL M) (Err n a v) t x =
      w * (packetDefect n (a t) x +
        (cube (packet n (a t)) x - cube (v t) x)) := by
    unfold w errSlope rateGL wtError
    ring
  rw [ident,abs_mul,abs_of_nonneg w0]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) w0).trans ?_
  rw [mul_add]
  refine (add_le_add aux lip).trans ?_
  linarith only [show 0 ≤ (1+(|x|-n)^2)*D by positivity,show 0 ≤ M^5 by positivity]

private def Solutions (M n T : ℝ) (a v : ℝ → Profile) :=
  ∀ t ∈ Icc 0 T, Amplitude a t ∧ SwiftHohenberg n v t ∧ Control M (a t) ∧
    Control M (v t) ∧ (∀ x, a t (-x) = a t x ∧ v t (-x) = v t x ∧ x^4 * |a t x| ≤ M)

private lemma improve {a v : ℝ → Profile} {D : ℝ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hD : 0 ≤ D) (init : v 0 = packet n (a 0))
    (sol : Solutions M n T a v)
    (bound : ∀ t ∈ Icc 0 T, ∀ x, |wtError n (rateGL M) (Err n a v) t x| ≤ D) :
    ∀ t ∈ Icc 0 T, ∀ x, |wtError n (rateGL M) (Err n a v) t x| ≤ D/2+22*M^3 := by
  intro t ht x
  let V (s : ℝ) := n^2*Real.exp (-(rateGL M*s))*
    (errSlope n a v s x - rateGL M * Err n a v s x)
  apply scalarSymmetric (c := 1+(|x|-n)^2+14*M^2) (T := T)
    (E := fun s => wtError n (rateGL M) (Err n a v) s x) (V := V)
    (by positivity) (by simp [wtError,Err,init]) _ _ t ht
  · intro s hs
    obtain ⟨a₁,b₁,c₁,_⟩ := sol s hs
    exact wtDerivative (E := Err n a v) (b := errSlope n a v s x)
      (derivativeError a₁ b₁ c₁ x)
  · intro s hs
    obtain ⟨_,_,a₁,b₁,c₁⟩ := sol s hs
    exact oneStep hM hn hs.1 hD a₁ b₁ (fun y => (c₁ y).2.2) (bound s hs) x

private lemma bootstrap {a v : ℝ → Profile}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hT : 0 ≤ T) (init : v 0 = packet n (a 0))
    (sol : Solutions M n T a v) :
    ∀ t ∈ Icc 0 T, ∀ x, n^2 * |Err n a v t x| ≤
      44*M^3 * Real.exp (rateGL M*t) := by
  let w := wtError n (rateGL M) (Err n a v)
  let S := {y : ℝ | ∃ t ∈ Icc 0 T, ∃ x : ℝ, y = |w t x|}
  have mem : ∀ t ∈ Icc 0 T, ∀ x, |w t x| ∈ S := fun t ht x => ⟨t,ht,x,rfl⟩
  have b : BddAbove S := by
    refine ⟨n^2 * (M+(M+M)),?_⟩
    rintro _ ⟨t,ht,x,rfl⟩
    obtain ⟨_,_,ha,hv,_⟩ := sol t ht
    have u : |Err n a v t x| ≤ M+(M+M) :=
      (ctrlSub hv (ctrlPacket ha n)).2.2 x
    have h := weightFactor ht.1 (show 0 ≤ rateGL M by unfold rateGL; positivity)
    unfold w wtError
    rw [abs_mul,abs_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_of_le_one_right (sq_nonneg n) h) u (abs_nonneg _) (sq_nonneg _)
  have b₁ : ∀ t ∈ Icc 0 T, ∀ x, |w t x| ≤ sSup S :=
    fun t ht x => le_csSup b (mem t ht x)
  have zero : 0 ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have pos : 0 ≤ sSup S := (abs_nonneg _).trans (b₁ 0 zero 0)
  have a₁ : sSup S ≤ sSup S / 2 + 22*M^3 := by
    apply csSup_le ⟨_,mem 0 zero 0⟩
    rintro _ ⟨t,ht,x,rfl⟩
    exact improve hM hn pos init sol b₁ t ht x
  intro t ht x
  apply wtUnwrap
  exact (b₁ t ht x).trans (by linarith)

private lemma energy {K : ℝ} (hf : Control M f) (hk : 0 ≤ K)
    (b : ∀ x, n^2 * |f x| ≤ K) :
    Integrable (fun x => f x ^ 2) ∧ n^2 * (∫ x, f x ^ 2) ≤ K*M := by
  have i : Integrable (fun x => f x ^ 2) := by
    simp only [sq]
    exact hf.1.mul_bdd hf.1.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hf.2.2 x))
  refine ⟨i,?_⟩
  calc
    _ = ∫ x, n^2*f x^2 := (integral_const_mul _ _).symm
    _ ≤ ∫ x, K * |f x| := by
      apply integral_mono (i.const_mul _) (hf.1.abs.const_mul _)
      intro x
      have e := mul_le_mul_of_nonneg_right (b x) (abs_nonneg (f x))
      rw [mul_assoc,← sq,sq_abs] at e
      exact e
    _ ≤ K*M := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hf.2.1 hk

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03158_c2.main := by
  intro M n T a v hM hn hT init sol t ht
  have h := bootstrap hM hn hT init sol t ht
  obtain ⟨_,_,ha,hv,_⟩ := sol t ht
  have he : Control (M+(M+M)) (Err n a v t) := ctrlSub hv (ctrlPacket ha n)
  obtain ⟨h₁,h₂⟩ := energy he (by positivity) h
  refine ⟨h,h₁,h₂.trans ?_⟩
  unfold rateGL
  exact le_of_eq (by ring)

end
