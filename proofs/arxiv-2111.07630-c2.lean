import OMAStatements.S_arxiv_2111_07630_c2
import Mathlib

namespace HarmStab
open OMA.S_arxiv_2111_07630_c2 MeasureTheory
open scoped RealInnerProductSpace

theorem int_deriv_zero {f : Pl → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : Pl) :
    ∫ x, fderiv ℝ f x v = 0 := by
  have hd : Continuous fun x => fderiv ℝ f x v := (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ f x v := hc.fderiv_apply (𝕜 := ℝ) v
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Pl)) (𝕜 := ℝ) (f := fun _ : Pl => (1:ℝ)) (g := f) (v := v)
    (by simp) (by simpa using hd.integrable_of_hasCompactSupport hdc)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => hf.differentiable (by norm_num) x)
  simpa using h

theorem cont_pd {u : Pl → Sp} (hu : ContDiff ℝ 1 u) (i : Fin 2) : Continuous (pd i u) :=
  (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem c1_pd {u : Pl → Sp} (hu : ContDiff ℝ 2 u) (i : Fin 2) : ContDiff ℝ 1 (pd i u) :=
  (hu.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem cont_grad {u : Pl → Sp} (hu : ContDiff ℝ 1 u) : Continuous (gradSq u) :=
  continuous_finset_sum _ fun i _ => ((cont_pd hu i).norm.pow 2)

theorem cs_pd {w : Pl → Sp} (hc : HasCompactSupport w) (i : Fin 2) : HasCompactSupport (pd i w) :=
  hc.fderiv_apply (𝕜 := ℝ) _

/-- Product rule and integration by parts. -/
theorem parts {w g : Pl → Sp} (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) (hg : ContDiff ℝ 1 g) (i : Fin 2) :
    ∫ x, ⟪pd i w x, g x⟫ = - ∫ x, ⟪w x, pd i g x⟫ := by
  have hcs : HasCompactSupport fun x => ⟪w x, g x⟫ := hc.mono fun x hx => by
    intro h0; exact hx (by simp [h0])
  have h := int_deriv_zero (hw.inner ℝ hg) hcs (EuclideanSpace.single i 1)
  have e : ∀ x, fderiv ℝ (fun x => ⟪w x, g x⟫) x (EuclideanSpace.single i 1) = ⟪pd i w x, g x⟫ + ⟪w x, pd i g x⟫ := by
    intro x
    rw [fderiv_inner_apply ℝ (hw.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x), add_comm]
    rfl
  simp only [e] at h
  have i1 : Integrable fun x => ⟪pd i w x, g x⟫ := by
    refine ((cont_pd hw i).inner hg.continuous).integrable_of_hasCompactSupport ((cs_pd hc i).mono fun x hx => ?_)
    intro h0; exact hx (by simp [h0])
  have i2 : Integrable fun x => ⟪w x, pd i g x⟫ := by
    refine (hw.continuous.inner (cont_pd hg i)).integrable_of_hasCompactSupport (hc.mono fun x hx => ?_)
    intro h0; exact hx (by simp [h0])
  rw [integral_add i1 i2] at h
  linarith

/-- The one-dimensional Poincare inequality in a strip. -/
theorem poincare {w : Pl → Sp} (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) (a R : ℝ)
    (hR : ∀ x, w x ≠ 0 → |x 0 - a| ≤ R) : ∫ x, ‖w x‖ ^ 2 ≤ 4 * R ^ 2 * ∫ x, ‖pd 0 w x‖ ^ 2 := by
  let g : Pl → Sp := fun x => (x 0 - a) • w x
  have hp : ContDiff ℝ 1 (fun x : Pl => x 0 - a) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub contDiff_const
  have hg : ContDiff ℝ 1 g := hp.smul hw
  have h := parts hw hc hg 0
  have e : ∀ x, pd 0 g x = w x + (x 0 - a) • pd 0 w x := by
    intro x
    have h1 : HasFDerivAt (fun x : Pl => x 0 - a) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub_const a
    have h2 := (h1.smul (hw.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change fderiv ℝ g x _ = _
    rw [show g = (fun x : Pl => x 0 - a) • w from rfl, h2]
    simp [pd, add_comm]
  have i1 : Integrable fun x => ‖w x‖ ^ 2 := by
    refine (hw.continuous.norm.pow 2).integrable_of_hasCompactSupport (hc.mono fun x hx => ?_)
    intro h0; exact hx (by simp [h0])
  have i2 : Integrable fun x => ‖pd 0 w x‖ ^ 2 := by
    refine ((cont_pd hw 0).norm.pow 2).integrable_of_hasCompactSupport ((cs_pd hc 0).mono fun x hx => ?_)
    intro h0; exact hx (by simp [h0])
  have i3 : Integrable fun x => (x 0 - a) * ⟪w x, pd 0 w x⟫ := by
    refine (hp.continuous.mul (hw.continuous.inner (cont_pd hw 0))).integrable_of_hasCompactSupport (hc.mono fun x hx => ?_)
    intro h0; exact hx (by simp [h0])
  have e1 : ∀ x, ⟪pd 0 w x, g x⟫ = (x 0 - a) * ⟪w x, pd 0 w x⟫ := fun x => by
    simp only [g]; rw [inner_smul_right, real_inner_comm]
  have e2 : ∀ x, ⟪w x, pd 0 g x⟫ = ‖w x‖ ^ 2 + (x 0 - a) * ⟪w x, pd 0 w x⟫ := fun x => by
    rw [e, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [e1, e2] at h
  rw [integral_add i1 i3] at h
  have h3 : ∫ x, ‖w x‖ ^ 2 = ∫ x, -2 * ((x 0 - a) * ⟪w x, pd 0 w x⟫) := by
    rw [integral_const_mul]; linarith
  have h4 : ∫ x, -2 * ((x 0 - a) * ⟪w x, pd 0 w x⟫) ≤ ∫ x, (1 / 2 * ‖w x‖ ^ 2 + 2 * R ^ 2 * ‖pd 0 w x‖ ^ 2) := by
    refine integral_mono (i3.const_mul _) ((i1.const_mul _).add (i2.const_mul _)) fun x => ?_
    simp only
    by_cases h0 : w x = 0
    · rw [h0, inner_zero_left, norm_zero, mul_zero, mul_zero]; positivity
    · have h5 := hR x h0
      have h6 := abs_real_inner_le_norm (w x) (pd 0 w x)
      have h7 : |(x 0 - a) * ⟪w x, pd 0 w x⟫| ≤ R * (‖w x‖ * ‖pd 0 w x‖) := by
        rw [abs_mul]; exact mul_le_mul h5 h6 (abs_nonneg _) ((abs_nonneg _).trans h5)
      have h8 := neg_abs_le ((x 0 - a) * ⟪w x, pd 0 w x⟫)
      nlinarith [sq_nonneg (‖w x‖ - 2 * R * ‖pd 0 w x‖)]
  rw [← h3, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul (1 / 2 : ℝ), integral_const_mul (2 * R ^ 2)] at h4
  linarith

theorem all (Q u : Pl → Sp) (hQ : IsHarmonicMap Q) (hi : Integrable (gradSq Q)) (hu : ContDiff ℝ 1 u) (hn : ∀ x, ‖u x‖ = 1)
    (hc : HasCompactSupport (u - Q)) :
    Integrable (gradSq u) ∧
    energy u - energy Q = 1 / 2 * (∫ x, gradSq (u - Q) x) - 1 / 2 * (∫ x, gradSq Q x * ‖u x - Q x‖ ^ 2) ∧
    2 * (energy u - energy Q) ≤ ∫ x, gradSq (u - Q) x ∧
    ∀ a R M : ℝ, (∀ x, u x ≠ Q x → |x 0 - a| ≤ R ∧ gradSq Q x ≤ M) →
      (1 - 4 * M * R ^ 2) * (∫ x, gradSq (u - Q) x) ≤ 2 * (energy u - energy Q) := by
  obtain ⟨hQ2, hQn, hQh⟩ := hQ
  have hQ1 : ContDiff ℝ 1 Q := hQ2.of_le (by norm_num)
  set w := u - Q with hwdef
  have hw : ContDiff ℝ 1 w := hu.sub hQ1
  have hpd : ∀ i x, pd i u x = pd i Q x + pd i w x := by
    intro i x
    have : pd i w x = pd i u x - pd i Q x := by
      simp only [pd, hwdef]
      rw [fderiv_sub (hu.differentiable (by norm_num) x) (hQ1.differentiable (by norm_num) x)]; rfl
    rw [this]; abel
  have hpt : ∀ x, gradSq u x = gradSq Q x + (gradSq w x + 2 * ∑ i, ⟪pd i w x, pd i Q x⟫) := by
    intro x
    simp only [gradSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpd, norm_add_sq_real, real_inner_comm]; ring
  have iw : Integrable (gradSq w) := by
    refine integrable_finsetSum _ fun i _ => ?_
    refine ((cont_pd hw i).norm.pow 2).integrable_of_hasCompactSupport ((cs_pd hc i).mono fun x hx => ?_)
    intro h0; exact hx (by simp [h0])
  have iB : ∀ i, Integrable fun x => ⟪pd i w x, pd i Q x⟫ := by
    intro i
    refine ((cont_pd hw i).inner (cont_pd hQ1 i)).integrable_of_hasCompactSupport ((cs_pd hc i).mono fun x hx => ?_)
    intro h0; exact hx (by simp [h0])
  have iD : ∀ i, Integrable fun x => ⟪w x, pd i (pd i Q) x⟫ := by
    intro i
    refine (hw.continuous.inner (cont_pd (c1_pd hQ2 i) i)).integrable_of_hasCompactSupport (hc.mono fun x hx => ?_)
    intro h0; exact hx (by simp [h0])
  have iS : Integrable fun x => ∑ i, ⟪pd i w x, pd i Q x⟫ := integrable_finsetSum _ fun i _ => iB i
  have iP : Integrable fun x => gradSq Q x * ‖w x‖ ^ 2 := by
    refine ((cont_grad hQ1).mul (hw.continuous.norm.pow 2)).integrable_of_hasCompactSupport (hc.mono fun x hx => ?_)
    intro h0; exact hx (by simp [h0])
  have hinner : ∀ x, ⟪w x, Q x⟫ = - (1 / 2) * ‖w x‖ ^ 2 := by
    intro x
    have h1 : u x = Q x + w x := by simp [hwdef]
    have h2 := hn x
    have h3 := norm_add_sq_real (Q x) (w x)
    rw [← h1, h2, hQn, real_inner_comm] at h3
    linarith
  have hB : ∫ x, ∑ i, ⟪pd i w x, pd i Q x⟫ = - (1 / 2) * ∫ x, gradSq Q x * ‖w x‖ ^ 2 := by
    rw [integral_finsetSum _ fun i _ => iB i, Finset.sum_congr rfl fun i _ => parts hw hc (c1_pd hQ2 i) i,
      Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => iD i, ← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [← inner_sum, eq_neg_of_add_eq_zero_left (hQh x), inner_neg_right, inner_smul_right, hinner]; ring
  have iu : Integrable (gradSq u) := by
    have : gradSq u = fun x => gradSq Q x + (gradSq w x + 2 * ∑ i, ⟪pd i w x, pd i Q x⟫) := funext hpt
    rw [this]; exact hi.add (iw.add (iS.const_mul 2))
  have hE : energy u - energy Q = 1 / 2 * (∫ x, gradSq w x) - 1 / 2 * (∫ x, gradSq Q x * ‖w x‖ ^ 2) := by
    unfold energy
    simp only [hpt]
    have a1 := integral_add hi (iw.add (iS.const_mul 2))
    have a2 := integral_add iw (iS.const_mul 2)
    simp only [Pi.add_apply] at a1 a2
    rw [a1, a2, integral_const_mul, hB]; ring
  have hP0 : 0 ≤ ∫ x, gradSq Q x * ‖w x‖ ^ 2 :=
    integral_nonneg fun x => mul_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
  refine ⟨iu, hE, by rw [hE]; linarith, fun a R M h => ?_⟩
  have iw2 : Integrable fun x => ‖w x‖ ^ 2 := by
    refine (hw.continuous.norm.pow 2).integrable_of_hasCompactSupport (hc.mono fun x hx => ?_)
    intro h0; exact hx (by simp [h0])
  have hne : ∀ x, w x ≠ 0 → u x ≠ Q x := fun x hx h0 => hx (by simp [hwdef, h0])
  by_cases hw0 : ∀ x, w x = 0
  · have : w = fun _ => 0 := funext hw0
    have z : ∀ x, gradSq w x = 0 := fun x => by rw [this]; simp [gradSq, pd]
    rw [hE]; simp [z, hw0]
  · push Not at hw0
    obtain ⟨x0, hx0⟩ := hw0
    have hM : 0 ≤ M := (Finset.sum_nonneg fun i _ => by positivity : 0 ≤ gradSq Q x0).trans (h x0 (hne x0 hx0)).2
    have b1 : ∫ x, gradSq Q x * ‖w x‖ ^ 2 ≤ M * ∫ x, ‖w x‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono iP (iw2.const_mul _) fun x => ?_
      simp only
      by_cases h0 : w x = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_right (h x (hne x h0)).2 (by positivity)
    have b2 := poincare hw hc a R fun x hx => (h x (hne x hx)).1
    have b3 : ∫ x, ‖pd 0 w x‖ ^ 2 ≤ ∫ x, gradSq w x := by
      refine integral_mono ?_ iw fun x => ?_
      · refine ((cont_pd hw 0).norm.pow 2).integrable_of_hasCompactSupport ((cs_pd hc 0).mono fun x hx => ?_)
        intro h0; exact hx (by simp [h0])
      · exact Finset.single_le_sum (f := fun i => ‖pd i w x‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 0)
    have b4 : M * ∫ x, ‖w x‖ ^ 2 ≤ M * (4 * R ^ 2 * ∫ x, gradSq w x) :=
      mul_le_mul_of_nonneg_left (b2.trans (mul_le_mul_of_nonneg_left b3 (by positivity))) hM
    rw [hE]
    linarith

end HarmStab

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_07630_c2.main :=
  fun Q u hQ hi hu hn hc => HarmStab.all Q u hQ hi hu hn hc
