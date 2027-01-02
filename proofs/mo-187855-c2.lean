import OMAStatements.S_mo_187855_c2
import Mathlib

namespace Y3_187855
open Set OMA.S_mo_187855_c2

lemma hd {f : ℝ → ℝ} (h : DifferentiableOn ℝ f (Icc 0 1)) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt f (d f x) (Icc 0 1) x := (h x hx).hasDerivWithinAt

/-- comparison from the right end point -/
lemma cmp {f g f' g' : ℝ → ℝ} (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (g' x) (Icc 0 1) x)
    (h : ∀ x ∈ Icc (0:ℝ) 1, f' x ≤ g' x) : ∀ x ∈ Icc (0:ℝ) 1, g x - g 1 ≤ f x - f 1 := by
  have hm : MonotoneOn (fun x => g x - f x) (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => g' x - f' x) (convex_Icc 0 1)
    · exact fun x hx => ((hg x hx).sub (hf x hx)).continuousWithinAt
    · intro x hx
      exact ((hg x (interior_subset hx)).sub (hf x (interior_subset hx))).mono interior_subset
    · intro x hx
      have := h x (interior_subset hx)
      simp only [sub_nonneg]; exact this
  intro x hx
  have := hm hx (right_mem_Icc.2 zero_le_one) hx.2
  simp only at this
  linarith

lemma eqc {f g f' : ℝ → ℝ} (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (f' x) (Icc 0 1) x) (h1 : f 1 = g 1) :
    ∀ x ∈ Icc (0:ℝ) 1, f x = g x := by
  intro x hx
  have a := cmp hf hg (fun _ _ => le_rfl) x hx
  have b := cmp hg hf (fun _ _ => le_rfl) x hx
  linarith

lemma pF {F : ℝ → ℝ} (h : IsF F) : ∀ x ∈ Icc (0:ℝ) 1,
    HasDerivWithinAt (fun x => 1/3 * (2 + x^3) * d F x) (-(x * F x)) (Icc 0 1) x := by
  intro x hx
  have h1 : HasDerivWithinAt (fun x : ℝ => 1/3 * (2 + x^3)) (x^2) (Icc 0 1) x := by
    have := (((hasDerivAt_pow 3 x).const_add 2).const_mul (1/3:ℝ)).hasDerivWithinAt (s := Icc 0 1)
    refine this.congr_deriv ?_; norm_num <;> ring
  refine (h1.mul (hd h.1.2 hx)).congr_deriv ?_
  have := h.2.2.2 x hx
  linarith

/-- if `m ≤ F ≤ M` then bounds for `F'` -/
lemma step1 {F : ℝ → ℝ} (h : IsF F) {m M : ℝ} (hb : ∀ x ∈ Icc (0:ℝ) 1, m ≤ F x ∧ F x ≤ M) :
    ∀ x ∈ Icc (0:ℝ) 1, m * (1 - x^2)/2 ≤ 1/3 * (2 + x^3) * d F x ∧
      1/3 * (2 + x^3) * d F x ≤ M * (1 - x^2)/2 := by
  have hq : ∀ c : ℝ, ∀ x ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => c * (1 - x^2)/2) (-(c*x)) (Icc 0 1) x := by
    intro c x hx
    have := ((((hasDerivAt_pow 2 x).const_sub 1).const_mul c).div_const 2).hasDerivWithinAt
      (s := Icc 0 1)
    refine this.congr_deriv ?_; norm_num <;> ring
  intro x hx
  have a := cmp (pF h) (hq m) (fun t ht => by
    have := (hb t ht).1; have := ht.1; nlinarith) x hx
  have b := cmp (hq M) (pF h) (fun t ht => by
    have := (hb t ht).2; have := ht.1; nlinarith) x hx
  simp only [h.2.2.1] at a b
  constructor <;> norm_num at a b ⊢ <;> linarith

lemma cub (c : ℝ) : ∀ x ∈ Icc (0:ℝ) 1,
    HasDerivWithinAt (fun x : ℝ => c * (x - x^3/3)) (c*(1-x^2)) (Icc 0 1) x := by
  intro x hx
  have := (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).const_mul c).hasDerivWithinAt
      (s := Icc 0 1)
  refine this.congr_deriv ?_; norm_num <;> ring

lemma bounds {F : ℝ → ℝ} (h : IsF F) : ∀ x ∈ Icc (0:ℝ) 1,
    1/2 ≤ F x ∧ F x ≤ 1 ∧ x * d F x - F x ≤ -(1/2) ∧ 0 ≤ d F x ∧ d F x ≤ 3/4 := by
  have hF := fun x hx => hd h.1.1 (x := x) hx
  have e1 := h.2.1
  -- sup bound
  obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (h.1.1.continuousOn.abs)
  set M := |F x0| with hM
  have hMb : ∀ x ∈ Icc (0:ℝ) 1, -M ≤ F x ∧ F x ≤ M := fun x hx => abs_le.1 (hmax hx)
  have hM0 : 0 ≤ M := abs_nonneg _
  have sx : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ x - x^3/3 ∧ 0 ≤ 1 - x^2 ∧ 0 ≤ x^3 := by
    intro x hx
    obtain ⟨a, b⟩ := hx
    have : x^2 ≤ 1 := by nlinarith
    have : x^3 ≤ x := by nlinarith
    refine ⟨by linarith, by linarith, by positivity⟩
  have hM2 : M ≤ 2 := by
    have k := step1 h hMb
    have a := cmp hF (cub (3/4*M)) (fun t ht => by
      obtain ⟨s1, s2, s3⟩ := sx t ht
      have := (k t ht).2
      by_contra hc
      push Not at hc
      have h0 : 0 ≤ 3/4*M*(1-t^2) := by positivity
      nlinarith [mul_nonneg h0 s3, mul_pos (show (0:ℝ) < 1/3*(2+t^3) by positivity) (sub_pos.2 hc)]) x0 hx0
    have b := cmp (cub (-(3/4*M))) hF (fun t ht => by
      obtain ⟨s1, s2, s3⟩ := sx t ht
      have := (k t ht).1
      by_contra hc
      push Not at hc
      have h0 : 0 ≤ 3/4*M*(1-t^2) := by positivity
      nlinarith [mul_nonneg h0 s3, mul_pos (show (0:ℝ) < 1/3*(2+t^3) by positivity) (sub_pos.2 hc)]) x0 hx0
    simp only [e1] at a b
    have h0 : 0 ≤ M * (x0 - x0^3/3) := mul_nonneg hM0 (sx x0 hx0).1
    have : |F x0| ≤ 1 + M/2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    linarith
  have hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ F x ∧ F x ≤ 2 := by
    intro x hx
    refine ⟨?_, (hMb x hx).2.trans hM2⟩
    have k := step1 h (m := -M) (M := 2) (fun x hx => ⟨(hMb x hx).1, (hMb x hx).2.trans hM2⟩)
    have a := cmp hF (cub (3/2)) (fun t ht => by
      obtain ⟨s1, s2, s3⟩ := sx t ht
      have := (k t ht).2
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg s2 s3, mul_pos (show (0:ℝ) < 1/3*(2+t^3) by positivity) (sub_pos.2 hc)]) x hx
    simp only [e1] at a
    linarith [(sx x hx).1]
  have hd0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ d F x := by
    intro x hx
    have := (step1 h hp x hx).1
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (show (0:ℝ) < 1/3*(2+x^3) by linarith [(sx x hx).2.2]) (neg_pos.2 hc)]
  have h1 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ F x ∧ F x ≤ 1 := by
    intro x hx
    refine ⟨(hp x hx).1, ?_⟩
    have a := cmp (f := fun _ => (0:ℝ)) (f' := fun _ => 0) (fun _ _ => hasDerivWithinAt_const ..) hF hd0 x hx
    simp only [e1] at a
    linarith
  have hd1 : ∀ x ∈ Icc (0:ℝ) 1, d F x ≤ 3/4 * (1 - x^2) := by
    intro t ht
    obtain ⟨s1, s2, s3⟩ := sx t ht
    have := (step1 h h1 t ht).2
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg s2 s3, mul_pos (show (0:ℝ) < 1/3*(2+t^3) by positivity) (sub_pos.2 hc)]
  intro x hx
  have a := cmp hF (cub (3/4)) hd1 x hx
  simp only [e1] at a
  have s := sx x hx
  have hxd : x * d F x ≤ x * (3/4*(1-x^2)) := mul_le_mul_of_nonneg_left (hd1 x hx) hx.1
  refine ⟨by linarith [s.1], (h1 x hx).2, by nlinarith [s.2.2], hd0 x hx, ?_⟩
  nlinarith [hd1 x hx, sq_nonneg x]

lemma lhsD {G : ℝ → ℝ} (h : Twice G) : ∀ x ∈ Icc (0:ℝ) 1,
    HasDerivWithinAt (fun x => G x - x * d G x) (-(x * d (d G) x)) (Icc 0 1) x := by
  intro x hx
  refine ((hd h.1 hx).sub ((hasDerivWithinAt_id x _).mul (hd h.2 hx))).congr_deriv ?_
  simp only [id]; ring

lemma rhsD {F H : ℝ → ℝ} (hF : Twice F) (h : Twice H) : ∀ x ∈ Icc (0:ℝ) 1,
    HasDerivWithinAt (fun x => F x * d H x - H x * d F x)
      (F x * d (d H) x - d (d F) x * H x) (Icc 0 1) x := by
  intro x hx
  refine (((hd hF.1 hx).mul (hd h.2 hx)).sub ((hd h.1 hx).mul (hd hF.2 hx))).congr_deriv ?_
  ring

lemma equiv1 {F G H : ℝ → ℝ} (hF : IsF F) (h : Init G H) : Eq1 F G H ↔ Eq1' F G H := by
  obtain ⟨hG, hH, g1, g2, h1, h2⟩ := h
  constructor
  · intro e
    apply eqc (f' := fun x => -(x * d (d G) x)) (lhsD hG)
    · intro x hx
      refine (rhsD hF.1 hH x hx).congr_deriv ?_
      rw [e x hx]; ring
    · simp [g1, g2, h2, hF.2.2.1]
  · intro e x hx
    have a := lhsD hG x hx
    have b := (rhsD hF.1 hH x hx).congr (f₁ := fun x => G x - x * d G x) (fun y hy => e y hy) (e x hx)
    have := (uniqueDiffOn_Icc (zero_lt_one' ℝ) x hx).eq_deriv _ a b
    linarith

lemma quad {F G H : ℝ → ℝ} (hF : IsF F) (h : IsSol F G H) : ∀ x ∈ Icc (0 : ℝ) 1,
      H x = F x * (1 / 5 - ∫ t in x..1, (G t - t * d G t) / F t ^ 2) := by
  have e := (equiv1 hF h.1).1 h.2.1
  obtain ⟨⟨hG, hH, g1, g2, h1, h2⟩, -, -⟩ := h
  have hb := bounds hF
  intro x hx
  have hsub : Icc x 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left hx.1
  have hder : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun t => H t / F t)
      ((G t - t * d G t) / F t ^ 2) (Icc 0 1) t := by
    intro t ht
    have hne : F t ≠ 0 := by linarith [(hb t ht).1]
    refine ((hd hH.1 ht).div (hd hF.1.1 ht) hne).congr_deriv ?_
    rw [e t ht]; ring
  have hc : ContinuousOn (fun t => (G t - t * d G t) / F t ^ 2) (Icc 0 1) := by
    apply ContinuousOn.div
    · exact hG.1.continuousOn.sub (continuousOn_id.mul hG.2.continuousOn)
    · exact hF.1.1.continuousOn.pow 2
    · intro t ht
      have := (hb t ht).1
      positivity
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
    (f := fun t => H t / F t) (f' := fun t => (G t - t * d G t) / F t ^ 2)
    (fun t ht => ((hder t (hsub ht)).continuousWithinAt).mono hsub)
    (fun t ht => (hder t ⟨hx.1.trans ht.1.le, ht.2.le⟩).hasDerivAt
      (Icc_mem_nhds (hx.1.trans_lt ht.1) ht.2))
    ((hc.mono (by rw [uIcc_of_le hx.2]; exact hsub)).intervalIntegrable)
  have hne : F x ≠ 0 := by linarith [(hb x hx).1]
  rw [hi, h1, hF.2.1]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
lemma ineq {g g1 g2 h h1 h2 x f f1 f2 p : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hp : p = 1/3*(2+x^3))
    (e0 : x * f + x^2 * f1 + p * f2 = 0)
    (b : 1/2 ≤ f ∧ f ≤ 1 ∧ x * f1 - f ≤ -(1/2) ∧ 0 ≤ f1 ∧ f1 ≤ 3/4)
    (e1 : x * g2 = f2 * h - f * h2)
    (e2 : 4 * x * g + x^2 * g1 + p * g2 = 3 * x * f * h1 - p * f1 * h2) :
    0 ≤ 2*(g*g1+g1*g2+h*h1+h1*h2) + 1000*(g^2+g1^2+h^2+h1^2) := by
  obtain ⟨x0, x1⟩ := hx
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  have hx2 : x^2 ≤ 1 := by nlinarith
  have hx20 : 0 ≤ x^2 := by positivity
  have hx3 : 0 ≤ x^3 := by positivity
  have hx31 : x^3 ≤ 1 := by nlinarith
  have p0 : 2/3 ≤ p := by linarith
  have p1 : p ≤ 1 := by linarith
  set E0 := g^2+g1^2+h^2+h1^2 with hE0
  set S := |g| + |g1| + |h| + |h1| with hS
  have hf2 : |p * f2| ≤ 2 := by
    have : p * f2 = -(x*f + x^2*f1) := by linarith
    rw [this, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul x1 b2 (by linarith) (by norm_num), mul_le_mul hx2 b5 b4 (by norm_num)]
  have hxa : |x| ≤ 1 := abs_le.2 ⟨by linarith, x1⟩
  have hx2a : |x^2| ≤ 1 := abs_le.2 ⟨by linarith, hx2⟩
  have hfa : |f| ≤ 1 := abs_le.2 ⟨by linarith, b2⟩
  have hf1a : |f1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have ml : ∀ {a b A : ℝ}, |a| ≤ A → |a*b| ≤ A*|b| := fun h => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have m2 : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a*b| ≤ 1 := fun h h' => by
    rw [abs_mul]; exact mul_le_one₀ h (abs_nonneg _) h'
  have hr : |3*x*f*h1 - 4*x*g - x^2*g1| ≤ 3*|h1| + 4*|g| + |g1| := by
    have a1 := ml (b := h1) (m2 hxa hfa)
    have a2 := ml (b := g) hxa
    have a3 := ml (b := g1) hx2a
    rw [abs_le] at *
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  set r := 3*x*f*h1 - 4*x*g - x^2*g1 with hrd
  have D : 1/3 ≤ |p*(x*f1-f)| := by
    rw [abs_of_nonpos (by nlinarith)]; nlinarith
  have k1 : p*(x*f1-f)*g2 = f1*((p*f2)*h) - f*r := by
    have : p*g2 = r - p*f1*h2 := by rw [hrd]; linarith
    linear_combination (p*f1)*e1 - f*this
  have k2 : p*(x*f1-f)*h2 = x*r - (p*f2)*h := by
    have : p*g2 = r - p*f1*h2 := by rw [hrd]; linarith
    linear_combination x*this - p*e1
  have q := ml (b := h) hf2
  have a1 := abs_nonneg g; have a2 := abs_nonneg g1; have a3 := abs_nonneg h; have a4 := abs_nonneg h1
  have B1 : |g2| ≤ 12*S := by
    have : |p*(x*f1-f)| * |g2| ≤ 4*S := by
      rw [← abs_mul, k1]
      have u := ml (b := (p*f2)*h) hf1a
      have v := ml (b := r) hfa
      have := abs_sub (f1*((p*f2)*h)) (f*r)
      linarith
    linarith [mul_le_mul_of_nonneg_right D (abs_nonneg g2)]
  have B2 : |h2| ≤ 12*S := by
    have : |p*(x*f1-f)| * |h2| ≤ 4*S := by
      rw [← abs_mul, k2]
      have v := ml (b := r) hxa
      have := abs_sub (x*r) ((p*f2)*h)
      linarith
    linarith [mul_le_mul_of_nonneg_right D (abs_nonneg h2)]
  have c1 : -(|g1| * (12*S)) ≤ g1*g2 := by
    have : |g1*g2| ≤ |g1| * (12*S) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left B1 a2
    linarith [neg_abs_le (g1*g2)]
  have c2 : -(|h1| * (12*S)) ≤ h1*h2 := by
    have : |h1*h2| ≤ |h1| * (12*S) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left B2 a4
    linarith [neg_abs_le (h1*h2)]
  have s2 : S^2 ≤ 4*E0 := by
    rw [hE0, hS, ← sq_abs g, ← sq_abs g1, ← sq_abs h, ← sq_abs h1]
    nlinarith [sq_nonneg (|g|-|g1|), sq_nonneg (|g|-|h|), sq_nonneg (|g|-|h1|), sq_nonneg (|g1|-|h|),
      sq_nonneg (|g1|-|h1|), sq_nonneg (|h|-|h1|)]
  have s0 : 0 ≤ S := by positivity
  have s3 : (|g1| + |h1|) * S ≤ S^2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) s0
  have s4 : -(E0) ≤ g*g1 + h*h1 := by
    rw [hE0]; nlinarith [sq_nonneg (g+g1), sq_nonneg (h+h1), sq_nonneg g, sq_nonneg g1, sq_nonneg h, sq_nonneg h1]
  have s5 : 0 ≤ E0 := by rw [hE0]; positivity
  linarith

lemma uniq {F G H G' H' : ℝ → ℝ} (hF : IsF F) (s : IsSol F G H) (s' : IsSol F G' H') :
    EqOn G G' (Icc 0 1) ∧ EqOn H H' (Icc 0 1) := by
  obtain ⟨⟨hG, hH, g1, g2, h1, h2⟩, e1, e2⟩ := s
  obtain ⟨⟨hG', hH', g1', g2', h1', h2'⟩, e1', e2'⟩ := s'
  have hb := bounds hF
  have key : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt
      (fun x => ((G x - G' x)^2 + (d G x - d G' x)^2 + (H x - H' x)^2 + (d H x - d H' x)^2)
        * Real.exp (1000*x))
      ((2*((G x - G' x)*(d G x - d G' x) + (d G x - d G' x)*(d (d G) x - d (d G') x)
        + (H x - H' x)*(d H x - d H' x) + (d H x - d H' x)*(d (d H) x - d (d H') x))
        + 1000*((G x - G' x)^2 + (d G x - d G' x)^2 + (H x - H' x)^2 + (d H x - d H' x)^2))
        * Real.exp (1000*x)) (Icc 0 1) x := by
    intro x hx
    have E : HasDerivWithinAt (fun x : ℝ => Real.exp (1000*x)) (Real.exp (1000*x)*1000) (Icc 0 1) x := by
      have := ((hasDerivAt_id x).const_mul (1000:ℝ)).exp.hasDerivWithinAt (s := Icc 0 1)
      simpa using this
    refine (((((((hd hG.1 hx).sub (hd hG'.1 hx)).pow 2).add (((hd hG.2 hx).sub (hd hG'.2 hx)).pow 2)).add
      (((hd hH.1 hx).sub (hd hH'.1 hx)).pow 2)).add (((hd hH.2 hx).sub (hd hH'.2 hx)).pow 2)).mul E).congr_deriv ?_
    norm_num; ring
  have z := cmp (f := fun _ => (0:ℝ)) (f' := fun _ => 0) (fun _ _ => hasDerivWithinAt_const ..) key
    (fun x hx => by
      refine mul_nonneg ?_ (Real.exp_pos _).le
      refine ineq hx rfl (hF.2.2.2 x hx) (hb x hx) ?_ ?_
      · linear_combination e1 x hx - e1' x hx
      · linear_combination e2 x hx - e2' x hx)
  have w : ∀ x ∈ Icc (0:ℝ) 1, (G x - G' x)^2 + (d G x - d G' x)^2 + (H x - H' x)^2 + (d H x - d H' x)^2 ≤ 0 := by
    intro x hx
    have := z x hx
    simp only [g1, g2, h1, h2, g1', g2', h1', h2'] at this
    norm_num at this
    by_contra hc
    push Not at hc
    linarith [mul_pos hc (Real.exp_pos (1000*x))]
  constructor <;> intro x hx <;> have := w x hx <;>
    have a1 := sq_nonneg (G x - G' x) <;> have a2 := sq_nonneg (d G x - d G' x) <;>
    have a3 := sq_nonneg (H x - H' x) <;> have a4 := sq_nonneg (d H x - d H' x)
  · exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 (by linarith : (G x - G' x)^2 = 0))
  · exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 (by linarith : (H x - H' x)^2 = 0))

end Y3_187855

open Y3_187855 in
theorem OMA.solution : type_of% @OMA.S_mo_187855_c2.main := by
  intro F hF
  refine ⟨fun x hx => ?_, fun G H h => equiv1 hF h, fun G H h => quad hF h, fun G H G' H' s s' => uniq hF s s'⟩
  have := bounds hF x hx
  exact ⟨this.1, this.2.1, this.2.2.1⟩
