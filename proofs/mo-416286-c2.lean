import OMAStatements.S_mo_416286_c2
import Mathlib

open OMA.S_mo_416286_c2 Filter Topology

namespace P416286

lemma J_eq (τ : UpperHalfPlane) (v : ℝ × ℝ) : J' τ v =
    (-(v.1 * (τ.re / τ.im)) - v.2 * ((τ.re ^ 2 + τ.im ^ 2) / τ.im), v.1 * (1 / τ.im) + v.2 * (τ.re / τ.im)) := by
  have h := τ.im_pos.ne'
  refine Prod.ext ?_ ?_
  · simp [J', period]; field_simp; ring
  · simp [J', period]; field_simp

lemma len_sq (τ : UpperHalfPlane) (γ : ℤ × ℤ) : len τ γ ^ 2 =
    (γ.1 : ℝ) ^ 2 * (1 / τ.im) + 2 * γ.1 * γ.2 * (τ.re / τ.im) + (γ.2 : ℝ) ^ 2 * ((τ.re ^ 2 + τ.im ^ 2) / τ.im) := by
  have h := τ.im_pos.ne'
  rw [len, div_pow, Real.sq_sqrt τ.im_pos.le, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [period]
  field_simp
  ring

/-- The multiples `c J'` converge. -/
def Conv (τ : ℕ → UpperHalfPlane) (l : ℝ × ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ ∀ v, Tendsto (fun n => c n • J' (τ n) v) atTop (𝓝 (ω v l • l))

/-- The same in coordinates. -/
def Coord (τ : ℕ → UpperHalfPlane) (l : ℝ × ℝ) (c : ℕ → ℝ) : Prop :=
  Tendsto (fun n => c n * (1 / (τ n).im)) atTop (𝓝 (l.2 ^ 2)) ∧
  Tendsto (fun n => c n * ((τ n).re / (τ n).im)) atTop (𝓝 (-(l.1 * l.2))) ∧
  Tendsto (fun n => c n * (((τ n).re ^ 2 + (τ n).im ^ 2) / (τ n).im)) atTop (𝓝 (l.1 ^ 2))

lemma conv_of_coord (τ : ℕ → UpperHalfPlane) (l : ℝ × ℝ) (c : ℕ → ℝ) (h : Coord τ l c) (v : ℝ × ℝ) :
    Tendsto (fun n => c n • J' (τ n) v) atTop (𝓝 (ω v l • l)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := ((h2.const_mul v.1).neg).sub (h3.const_mul v.2)
  have e2 := (h1.const_mul v.1).add (h2.const_mul v.2)
  convert e1.prodMk_nhds e2 using 1
  · ext n
    · rw [J_eq]; simp; ring
    · rw [J_eq]; simp; ring
  · congr 1
    ext
    · simp [ω]; ring
    · simp [ω]; ring

lemma coord_of_conv (τ : ℕ → UpperHalfPlane) (l : ℝ × ℝ) (c : ℕ → ℝ)
    (h : ∀ v, Tendsto (fun n => c n • J' (τ n) v) atTop (𝓝 (ω v l • l))) : Coord τ l c := by
  have a := h (1, 0)
  have b := h (0, 1)
  have a2 := (continuous_snd.tendsto _).comp a
  have b1 := (continuous_fst.tendsto _).comp b
  have b2 := (continuous_snd.tendsto _).comp b
  refine ⟨?_, ?_, ?_⟩
  · convert a2 using 1
    · ext n; simp [J_eq]
    · simp [ω]; ring_nf
  · convert b2 using 1
    · ext n; simp [J_eq]
    · simp [ω]
  · convert b1.neg using 1
    · ext n; simp [J_eq]
    · simp [ω]; ring_nf

lemma conv_of_thurston (τ : ℕ → UpperHalfPlane) (l : ℝ × ℝ) (h : ThurstonTendsto τ l) : Conv τ l := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨fun n => c n ^ 2, fun n => pow_pos (hc n) 2, conv_of_coord τ l _ ?_⟩
  have key : ∀ γ : ℤ × ℤ, Tendsto (fun n => c n ^ 2 * len (τ n) γ ^ 2) atTop
      (𝓝 (ω ((γ.1 : ℝ), (γ.2 : ℝ)) l ^ 2)) := by
    intro γ
    have := (h γ).pow 2
    simpa only [mul_pow, sq_abs] using this
  have k1 := key (1, 0)
  have k2 := key (0, 1)
  have k3 := key (1, 1)
  refine ⟨?_, ?_, ?_⟩
  · convert k1 using 1
    · ext n; simp [len_sq]
    · simp [ω]
  · convert ((k3.sub k1).sub k2).mul_const (1 / 2 : ℝ) using 1
    · ext n; simp only [len_sq]; push_cast; ring
    · simp [ω]; ring_nf
  · convert k2 using 1
    · ext n; simp [len_sq]
    · simp [ω]

lemma thurston_of_conv (τ : ℕ → UpperHalfPlane) (l : ℝ × ℝ) (h : Conv τ l) : ThurstonTendsto τ l := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨h1, h2, h3⟩ := coord_of_conv τ l c h
  refine ⟨fun n => √(c n), fun n => Real.sqrt_pos.2 (hc n), fun γ => ?_⟩
  have e := ((h1.const_mul ((γ.1 : ℝ) ^ 2)).add (h2.const_mul (2 * (γ.1 : ℝ) * γ.2))).add
    (h3.const_mul ((γ.2 : ℝ) ^ 2))
  have e' := (Real.continuous_sqrt.tendsto _).comp e
  convert e' using 1
  · ext n
    have hl : 0 ≤ len (τ n) γ := by unfold len; positivity
    rw [Function.comp_apply, ← Real.sqrt_sq hl, ← Real.sqrt_mul (hc n).le, len_sq]
    congr 1; ring
  · rw [← Real.sqrt_sq_eq_abs]
    congr 2; simp only [ω]; ring

lemma hodge_of_conv (τ : ℕ → UpperHalfPlane) (l : ℝ × ℝ) (hl : l ≠ 0) (h : Conv τ l) :
    ∃ w : ℕ → ℂ × ℂ, (∀ n, w n ≠ 0 ∧ w n ∈ HodgeLine (τ n)) ∧
          Tendsto w atTop (𝓝 ((l.1 : ℂ), (l.2 : ℂ))) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨h1, h2, h3⟩ := coord_of_conv τ l c h
  have hc0 : Tendsto c atTop (𝓝 0) := by
    have e := (Real.continuous_sqrt.tendsto _).comp ((h1.mul h3).sub (h2.pow 2))
    convert e using 1
    · ext n
      have := (τ n).im_pos.ne'
      have e0 : c n * (1 / (τ n).im) * (c n * (((τ n).re ^ 2 + (τ n).im ^ 2) / (τ n).im)) -
          (c n * ((τ n).re / (τ n).im)) ^ 2 = c n ^ 2 := by field_simp; ring
      rw [Function.comp_apply, e0, Real.sqrt_sq (hc n).le]
    · rw [show l.2 ^ 2 * l.1 ^ 2 - (-(l.1 * l.2)) ^ 2 = 0 by ring, Real.sqrt_zero]
  have hs : l.1 ^ 2 + l.2 ^ 2 ≠ 0 := by
    intro h0
    apply hl
    ext
    · simpa using (by nlinarith [sq_nonneg l.1, sq_nonneg l.2] : l.1 ^ 2 = 0)
    · simpa using (by nlinarith [sq_nonneg l.1, sq_nonneg l.2] : l.2 ^ 2 = 0)
  let v : ℝ × ℝ := (l.2 / (l.1 ^ 2 + l.2 ^ 2), -l.1 / (l.1 ^ 2 + l.2 ^ 2))
  have hv : ω v l = 1 := by simp only [ω, v]; field_simp; ring
  have hv0 : v ≠ 0 := by
    intro h0; rw [h0] at hv; simp [ω] at hv
  refine ⟨fun n => (⟨(c n • J' (τ n) v).1, c n * v.1⟩, ⟨(c n • J' (τ n) v).2, c n * v.2⟩), fun n => ⟨?_, ?_⟩, ?_⟩
  · intro h0
    apply hv0
    have a := congrArg (fun z : ℂ × ℂ => z.1.im) h0
    have b := congrArg (fun z : ℂ × ℂ => z.2.im) h0
    simp only [Prod.fst_zero, Prod.snd_zero, Complex.zero_im, mul_eq_zero, (hc n).ne', false_or] at a b
    exact Prod.ext a b
  · have := (τ n).im_pos.ne'
    simp only [HodgeLine, Set.mem_ofPred_eq, J_eq]
    refine Prod.ext ?_ ?_
    · simp; field_simp; ring
    · simp; field_simp; ring
  · have e := h v
    rw [hv, one_smul] at e
    have e1 := (continuous_fst.tendsto _).comp e
    have e2 := (continuous_snd.tendsto _).comp e
    have f1 := hc0.mul_const v.1
    have f2 := hc0.mul_const v.2
    rw [zero_mul] at f1 f2
    have g : ∀ (a b : ℕ → ℝ) (x : ℝ), Tendsto a atTop (𝓝 x) → Tendsto b atTop (𝓝 0) →
        Tendsto (fun n => (⟨a n, b n⟩ : ℂ)) atTop (𝓝 (x : ℂ)) := by
      intro a b x ha hb
      have := ((Complex.continuous_ofReal.tendsto _).comp ha).add
        (((Complex.continuous_ofReal.tendsto _).comp hb).mul_const Complex.I)
      convert this using 1
      · ext n; simp [Complex.mk_eq_add_mul_I]
      · simp
    exact (g _ _ _ e1 f1).prodMk_nhds (g _ _ _ e2 f2)

lemma conv_of_hodge (τ : ℕ → UpperHalfPlane) (l : ℝ × ℝ) (w : ℕ → ℂ × ℂ)
    (hw : ∀ n, w n ≠ 0 ∧ w n ∈ HodgeLine (τ n)) (ht : Tendsto w atTop (𝓝 ((l.1 : ℂ), (l.2 : ℂ)))) : Conv τ l := by
  have t1 := (continuous_fst.tendsto _).comp ht
  have t2 := (continuous_snd.tendsto _).comp ht
  have a1 := (Complex.continuous_re.tendsto _).comp t1
  have b1 := (Complex.continuous_im.tendsto _).comp t1
  have a2 := (Complex.continuous_re.tendsto _).comp t2
  have b2 := (Complex.continuous_im.tendsto _).comp t2
  simp only [Complex.ofReal_re, Complex.ofReal_im] at a1 a2 b1 b2
  have hJ : ∀ n, -((w n).1.re * ((τ n).re / (τ n).im)) - (w n).2.re * (((τ n).re ^ 2 + (τ n).im ^ 2) / (τ n).im)
      = -(w n).1.im ∧ (w n).1.re * (1 / (τ n).im) + (w n).2.re * ((τ n).re / (τ n).im) = -(w n).2.im := by
    intro n
    have := (hw n).2
    simp only [HodgeLine, Set.mem_ofPred_eq, J_eq, Prod.ext_iff, Prod.fst_neg, Prod.snd_neg] at this
    exact this
  let c : ℕ → ℝ := fun n => (w n).2.re * (w n).1.im - (w n).1.re * (w n).2.im
  have hcv : ∀ n, c n = (((w n).1.re + (w n).2.re * (τ n).re) ^ 2 + ((w n).2.re * (τ n).im) ^ 2) / (τ n).im := by
    intro n
    have := (τ n).im_pos.ne'
    obtain ⟨e1, e2⟩ := hJ n
    have e1' : (w n).1.im = (w n).1.re * ((τ n).re / (τ n).im) +
      (w n).2.re * (((τ n).re ^ 2 + (τ n).im ^ 2) / (τ n).im) := by linarith
    have e2' : (w n).2.im = -((w n).1.re * (1 / (τ n).im) + (w n).2.re * ((τ n).re / (τ n).im)) := by linarith
    simp only [c]
    rw [e1', e2']; field_simp; ring
  refine ⟨c, fun n => ?_, conv_of_coord τ l c ⟨?_, ?_, ?_⟩⟩
  · rw [hcv]
    have hp := (τ n).im_pos
    refine div_pos ?_ hp
    by_contra hneg
    have h1 : (w n).2.re * (τ n).im = 0 := by nlinarith [sq_nonneg ((w n).1.re + (w n).2.re * (τ n).re), sq_nonneg ((w n).2.re * (τ n).im)]
    have h2 : (w n).1.re + (w n).2.re * (τ n).re = 0 := by nlinarith [sq_nonneg ((w n).1.re + (w n).2.re * (τ n).re), sq_nonneg ((w n).2.re * (τ n).im)]
    have h3 : (w n).2.re = 0 := (mul_eq_zero.1 h1).resolve_right hp.ne'
    have h4 : (w n).1.re = 0 := by simpa [h3] using h2
    obtain ⟨e1, e2⟩ := hJ n
    rw [h3, h4] at e1 e2
    apply (hw n).1
    refine Prod.ext (Complex.ext h4 ?_) (Complex.ext h3 ?_)
    · simpa using e1.symm
    · simpa using e2.symm
  · have := (a2.pow 2).add (b2.pow 2)
    convert this using 1
    · ext n
      have := (τ n).im_pos.ne'
      have e2 := (hJ n).2
      have e2' : (w n).2.im = -((w n).1.re * (1 / (τ n).im) + (w n).2.re * ((τ n).re / (τ n).im)) := by linarith
      rw [hcv]; simp only [Function.comp_apply]; rw [e2']; field_simp; ring
    · simp
  · have := ((a1.mul a2).add (b1.mul b2)).neg
    convert this using 1
    · ext n
      have := (τ n).im_pos.ne'
      obtain ⟨e1, e2⟩ := hJ n
      have e1' : (w n).1.im = (w n).1.re * ((τ n).re / (τ n).im) +
        (w n).2.re * (((τ n).re ^ 2 + (τ n).im ^ 2) / (τ n).im) := by linarith
      have e2' : (w n).2.im = -((w n).1.re * (1 / (τ n).im) + (w n).2.re * ((τ n).re / (τ n).im)) := by linarith
      rw [hcv]; simp only [Function.comp_apply]; rw [e1', e2']; field_simp; ring
    · simp
  · have := (a1.pow 2).add (b1.pow 2)
    convert this using 1
    · ext n
      have := (τ n).im_pos.ne'
      obtain ⟨e1, e2⟩ := hJ n
      have e1' : (w n).1.im = (w n).1.re * ((τ n).re / (τ n).im) +
        (w n).2.re * (((τ n).re ^ 2 + (τ n).im ^ 2) / (τ n).im) := by linarith
      rw [hcv]; simp only [Function.comp_apply]; rw [e1']; field_simp; ring
    · simp

end P416286

open P416286 in
theorem OMA.solution : type_of% @OMA.S_mo_416286_c2.main := by
  refine ⟨fun τ v => ?_, fun τ l hl => ⟨⟨conv_of_thurston τ l, thurston_of_conv τ l⟩,
    ⟨fun h => hodge_of_conv τ l hl (conv_of_thurston τ l h),
      fun ⟨w, hw, ht⟩ => thurston_of_conv τ l (conv_of_hodge τ l w hw ht)⟩⟩⟩
  have h := τ.im_pos.ne'
  refine Complex.ext ?_ ?_
  · simp [J', period]
  · simp [J', period]; field_simp
