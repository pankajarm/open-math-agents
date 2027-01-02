import OMAStatements.S_mo_320975_c2
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_320975_c2 Metric

private lemma generated (f g : Super) (z : ℂ) (hf : regular f z) (hg : regular g z) :
    evalAt (bracket f g) z =
      evalAt (bv (prod (flipParity f) g)) z -
        evalAt (prod (bv (flipParity f)) g) z - evalAt (prod f (bv g)) z := by
  simp only [evalAt, bracket, bv, prod, flipParity, Pi.add_apply, Pi.mul_apply,
    Pi.neg_apply, Prod.mk_sub_mk,
    deriv_add (hf.1.mul hg.2) (hf.2.neg.mul hg.1), deriv_mul hf.1 hg.2,
    deriv_mul hf.2.neg hg.1, deriv.neg]
  apply Prod.ext <;> dsimp <;> ring

private lemma natural (φ : ℂ → ℂ) (z : ℂ) (f g : Super)
    (hd : DifferentiableAt ℂ φ z) (hdd : DifferentiableAt ℂ (deriv φ) z)
    (hne : deriv φ z ≠ 0) (hf : regular f (φ z)) (hg : regular g (φ z)) :
    evalAt (bracket (pullFn φ f) (pullFn φ g)) z = evalAt (pullFn φ (bracket f g)) z ∧
    evalAt (bv (pullHalf φ g)) z = evalAt (pullHalf φ (bv g)) z ∧
    evalAt (pullHalf φ (prod f g)) z = evalAt (prod (pullFn φ f) (pullHalf φ g)) z := by
  have d1 := deriv_div (hf.2.comp z hd) hdd hne
  have d2 := deriv_div (hg.2.comp z hd) hdd hne
  simp only [evalAt, bracket, pullFn, pullHalf, bv, prod, Pi.div_apply, Pi.mul_apply, Pi.sub_apply,
    Pi.add_apply, d1, d2, deriv_comp z hf.1 hd, deriv_comp z hf.2 hd,
    deriv_comp z hg.1 hd, deriv_comp z hg.2 hd, Function.comp_apply, Prod.mk.injEq]
  refine ⟨⟨?_,?_⟩,⟨?_,trivial⟩,⟨?_,?_⟩⟩ <;> field_simp <;> ring

private lemma chartD (m : ℕ) {g : ℂ → ℂ} (hg : Differentiable ℂ g) (z : ℂ) :
    HasDerivAt (chart m g) (m*z^(m-1)*Complex.exp (g z) +
      z^m*(Complex.exp (g z)*deriv g z)) z :=
  (hasDerivAt_pow m z).mul ((hg z).hasDerivAt.cexp)

private lemma chartNZ (m : ℕ) (g : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    chart m g z ≠ 0 := mul_ne_zero (pow_ne_zero _ hz) (Complex.exp_ne_zero _)

private lemma logSlope {m : ℕ} (hm : 0 < m) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {z : ℂ} (hz : z ≠ 0) :
    deriv (chart m g) z / chart m g z = ((m:ℂ) + z*deriv g z) / z := by
  rw [(chartD m hg z).deriv, div_eq_div_iff (chartNZ m g hz) hz]
  unfold chart
  have e : z^(m-1)*z = z^m := by rw [← pow_succ, Nat.sub_add_cancel hm]
  calc
    _ = (m:ℂ) * (z^(m-1)*z) * Complex.exp (g z) +
      z^m * (Complex.exp (g z)*deriv g z) * z := by ring
    _ = _ := by rw [e];ring

private lemma residueReduction (m : ℕ) (f g : ℂ → ℂ) (c : ℂ) (h : Super) (R : ℝ)
    (hm : 0 < m) (hR : 0 < R) (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hdg : Differentiable ℂ (deriv g))
    (hh : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ h.odd w ∧ ContinuousAt (deriv h.odd) w) :
    let F := fun z => ((m:ℂ)+z*deriv g z)*f (chart m g z)
    Differentiable ℂ F ∧
    circleIntegral (pullHalf (chart m g) (shifted f c h)).even 0 R =
      circleIntegral (fun z => (z-0)⁻¹ • F z) 0 R := by
  intro F
  have d : Differentiable ℂ (chart m g) := fun z => (chartD m hg z).differentiableAt
  have cd : Continuous (deriv (chart m g)) := by
    rw [show deriv (chart m g) =
      (fun z => m*z^(m-1)*Complex.exp (g z)+z^m*(Complex.exp (g z)*deriv g z)) from
        funext fun z => (chartD m hg z).deriv]
    have cg := hg.continuous
    have cdg := hdg.continuous
    fun_prop
  have df : Differentiable ℂ F :=
    ((differentiable_const _).add (differentiable_id.mul hdg)).mul (hf.comp d)
  have nz (z : ℂ) (hz : z ∈ sphere (0:ℂ) R) : z ≠ 0 := by
    rintro rfl
    exact hR.ne (by simpa using hz)
  let K := fun z => deriv (chart m g) z * deriv h.odd (chart m g z)
  have ce : Set.EqOn (pullHalf (chart m g) (shifted f c h)).even
      (fun z => (z-0)⁻¹ • F z + K z) (sphere (0:ℂ) R) := by
    intro z hz
    simp only [pullHalf, shifted, bv, Pi.mul_apply, Pi.add_apply, Function.comp_apply, F, K,
      smul_eq_mul, sub_zero]
    have he := logSlope hm hg (nz z hz)
    rw [mul_add, ← mul_div_assoc, mul_comm (deriv (chart m g) z), mul_div_assoc, he]
    ring
  have int₁ : CircleIntegrable (fun z => (z-0)⁻¹ • F z) 0 R := by
    apply ContinuousOn.circleIntegrable hR.le
    intro z hz
    apply ContinuousAt.continuousWithinAt
    exact ((continuousAt_id.sub continuousAt_const).inv₀ (by simpa using nz z hz)).smul
      (df.continuous.continuousAt)
  have int₂ : CircleIntegrable K 0 R := by
    apply ContinuousOn.circleIntegrable hR.le
    intro z hz
    apply ContinuousAt.continuousWithinAt
    exact cd.continuousAt.mul ((hh _ (chartNZ m g (nz z hz))).2.comp d.continuous.continuousAt)
  have van : circleIntegral K 0 R = 0 := by
    apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := h.odd ∘ chart m g) hR.le
    intro z hz
    rw [mul_comm]
    exact (((hh _ (chartNZ m g (nz z hz))).1.hasDerivAt.comp z
      (d z).hasDerivAt)).hasDerivWithinAt
  exact ⟨df, (circleIntegral.integral_congr hR.le ce).trans
    ((circleIntegral.integral_add int₁ int₂).trans (by rw [van,add_zero]))⟩

theorem OMA.solution : type_of% @OMA.S_mo_320975_c2.main := by
  refine ⟨?_,generated,natural,?_⟩
  · intro s
    simp [bv, deriv_const]
  · intro m f g c h R hm hR hf hg hdg hh
    dsimp only
    constructor
    · change Super.mk (deriv (fun _ : ℂ => c + 0)) (fun _ => 0) = _
      simp [deriv_const]
    · obtain ⟨df,E⟩ := residueReduction m f g c h R hm hR hf hg hdg hh
      rw [E, df.differentiableOn.circleIntegral_sub_inv_smul (Metric.mem_ball_self hR)]
      simp [smul_eq_mul, chart, zero_pow hm.ne', mul_assoc]
