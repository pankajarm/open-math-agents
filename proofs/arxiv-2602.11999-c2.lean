import OMAStatements.S_arxiv_2602_11999_c2
import Mathlib

namespace Kd0Gibbs

open MeasureTheory

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {mX : Measure X} {mY : Measure Y} [IsFiniteMeasure mX] [IsFiniteMeasure mY]

lemma prod_integrable (f : X → Y → ℝ) (hf : Measurable (Function.uncurry f)) (M : ℝ)
    (hM : ∀ x y, |f x y| ≤ M) (ρ : X → ℝ) (σ : Y → ℝ) (hρ : Integrable ρ mX)
    (hσ : Integrable σ mY) :
    Integrable (Function.uncurry fun x y => f x y * σ y * ρ x) (mX.prod mY) := by
  have hprod : Integrable (fun z : X × Y => ρ z.1 * σ z.2) (mX.prod mY) := hρ.mul_prod hσ
  have hmeas : AEStronglyMeasurable (Function.uncurry fun x y => f x y * σ y * ρ x)
      (mX.prod mY) := by
    have h1 : AEStronglyMeasurable (fun z : X × Y => f z.1 z.2) (mX.prod mY) :=
      hf.aestronglyMeasurable
    exact (h1.mul hσ.1.comp_snd).mul hρ.1.comp_fst
  refine (hprod.norm.const_mul M).mono' hmeas (ae_of_all _ fun z => ?_)
  simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
  have h0 : 0 ≤ |ρ z.1| * |σ z.2| := by positivity
  have := hM z.1 z.2
  calc |f z.1 z.2| * |σ z.2| * |ρ z.1| = |f z.1 z.2| * (|ρ z.1| * |σ z.2|) := by ring
    _ ≤ M * (|ρ z.1| * |σ z.2|) := mul_le_mul_of_nonneg_right this h0

lemma fubini_pair (f : X → Y → ℝ) (hf : Measurable (Function.uncurry f)) (M : ℝ)
    (hM : ∀ x y, |f x y| ≤ M) (ρ : X → ℝ) (σ : Y → ℝ) (hρ : Integrable ρ mX)
    (hσ : Integrable σ mY) :
    Integrable (fun x => (∫ y, f x y * σ y ∂mY) * ρ x) mX ∧
    Integrable (fun y => (∫ x, f x y * ρ x ∂mX) * σ y) mY ∧
    ∫ x, (∫ y, f x y * σ y ∂mY) * ρ x ∂mX = ∫ y, (∫ x, f x y * ρ x ∂mX) * σ y ∂mY := by
  have hF := prod_integrable f hf M hM ρ σ hρ hσ
  have e1 : ∀ x, ∫ y, f x y * σ y * ρ x ∂mY = (∫ y, f x y * σ y ∂mY) * ρ x := fun x =>
    integral_mul_const _ _
  have e2 : ∀ y, ∫ x, f x y * σ y * ρ x ∂mX = (∫ x, f x y * ρ x ∂mX) * σ y := by
    intro y
    have : (fun x => f x y * σ y * ρ x) = fun x => f x y * ρ x * σ y := by funext x; ring
    rw [this]; exact integral_mul_const _ _
  refine ⟨?_, ?_, ?_⟩
  · have := hF.integral_prod_left
    simp only [Function.uncurry] at this
    simpa only [e1] using this
  · have := hF.integral_prod_right
    simp only [Function.uncurry] at this
    simpa only [e2] using this
  · have := integral_integral_swap hF
    simpa only [e1, e2] using this

lemma lin_comb {Z : Type} [MeasurableSpace Z] {μ : Measure Z} (a c : ℝ)
    (g₁ g₂ g₃ g₄ h₁ h₂ : Z → ℝ) (i₁ : Integrable g₁ μ) (i₂ : Integrable g₂ μ)
    (i₃ : Integrable g₃ μ) (i₄ : Integrable g₄ μ) (j₁ : Integrable h₁ μ) (j₂ : Integrable h₂ μ) :
    Integrable (fun z => a * (g₁ z - g₂ z - g₃ z + g₄ z) - c * (h₁ z - h₂ z)) μ ∧
    ∫ z, (a * (g₁ z - g₂ z - g₃ z + g₄ z) - c * (h₁ z - h₂ z)) ∂μ =
      a * ((∫ z, g₁ z ∂μ) - (∫ z, g₂ z ∂μ) - (∫ z, g₃ z ∂μ) + (∫ z, g₄ z ∂μ)) -
        c * ((∫ z, h₁ z ∂μ) - (∫ z, h₂ z ∂μ)) := by
  have iA : Integrable (fun z => g₁ z - g₂ z - g₃ z + g₄ z) μ := ((i₁.sub i₂).sub i₃).add i₄
  have iB : Integrable (fun z => h₁ z - h₂ z) μ := j₁.sub j₂
  refine ⟨(iA.const_mul a).sub (iB.const_mul c), ?_⟩
  have k₂ : Integrable (fun z => g₁ z - g₂ z) μ := i₁.sub i₂
  have k₃ : Integrable (fun z => g₁ z - g₂ z - g₃ z) μ := k₂.sub i₃
  rw [integral_sub (iA.const_mul a) (iB.const_mul c), integral_const_mul, integral_const_mul,
    integral_add k₃ i₄, integral_sub k₂ i₃, integral_sub i₁ i₂, integral_sub j₁ j₂]

lemma logdiff_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (Real.log a - Real.log b) * (a - b) := by
  rcases le_total a b with h | h
  · have := Real.log_le_log ha h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have := Real.log_le_log hb h
    exact mul_nonneg (by linarith) (by linarith)

lemma logdiff_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (Real.log a - Real.log b) * (a - b) = 0) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have := Real.log_lt_log ha hab
    have : 0 < (Real.log a - Real.log b) * (a - b) :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith)
    linarith
  · exact hab
  · have := Real.log_lt_log hb hab
    have : 0 < (Real.log a - Real.log b) * (a - b) := mul_pos (by linarith) (by linarith)
    linarith

end Kd0Gibbs

open MeasureTheory Kd0Gibbs in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_11999_c2.main := by
  intro X Y _ _ mX mY _ _ f hf ⟨M, hM⟩ τ hτ ρ₁ ρ₂ σ₁ σ₂ hρ₁ hρ₂ hσ₁ hσ₂ iρ₁ iρ₂ iσ₁ iσ₂
    ⟨Z₁, Z₂, hZ₁, hZ₂, eρ₁, eρ₂⟩ ⟨W₁, W₂, hW₁, hW₂, eσ₁, eσ₂⟩
  set Φ₁ : X → ℝ := fun x => ∫ y, f x y * σ₁ y ∂mY
  set Φ₂ : X → ℝ := fun x => ∫ y, f x y * σ₂ y ∂mY
  set Ψ₁ : Y → ℝ := fun y => ∫ x, f x y * ρ₁ x ∂mX
  set Ψ₂ : Y → ℝ := fun y => ∫ x, f x y * ρ₂ x ∂mX
  obtain ⟨a11, b11, e11⟩ := fubini_pair f hf M hM ρ₁ σ₁ hρ₁ hσ₁
  obtain ⟨a12, b12, e12⟩ := fubini_pair f hf M hM ρ₂ σ₁ hρ₂ hσ₁
  obtain ⟨a21, b21, e21⟩ := fubini_pair f hf M hM ρ₁ σ₂ hρ₁ hσ₂
  obtain ⟨a22, b22, e22⟩ := fubini_pair f hf M hM ρ₂ σ₂ hρ₂ hσ₂
  have pρ₁ : ∀ x, 0 < ρ₁ x := fun x => by rw [eρ₁]; positivity
  have pρ₂ : ∀ x, 0 < ρ₂ x := fun x => by rw [eρ₂]; positivity
  have pσ₁ : ∀ y, 0 < σ₁ y := fun y => by rw [eσ₁]; positivity
  have pσ₂ : ∀ y, 0 < σ₂ y := fun y => by rw [eσ₂]; positivity
  have lρ₁ : ∀ x, Real.log (ρ₁ x) = -Φ₁ x / τ - Real.log Z₁ := fun x => by
    rw [eρ₁, Real.log_div (Real.exp_pos _).ne' hZ₁.ne', Real.log_exp]
  have lρ₂ : ∀ x, Real.log (ρ₂ x) = -Φ₂ x / τ - Real.log Z₂ := fun x => by
    rw [eρ₂, Real.log_div (Real.exp_pos _).ne' hZ₂.ne', Real.log_exp]
  have lσ₁ : ∀ y, Real.log (σ₁ y) = Ψ₁ y / τ - Real.log W₁ := fun y => by
    rw [eσ₁, Real.log_div (Real.exp_pos _).ne' hW₁.ne', Real.log_exp]
  have lσ₂ : ∀ y, Real.log (σ₂ y) = Ψ₂ y / τ - Real.log W₂ := fun y => by
    rw [eσ₂, Real.log_div (Real.exp_pos _).ne' hW₂.ne', Real.log_exp]
  -- the symmetrized entropy integrands
  have Dρ : ∀ x, (Real.log (ρ₁ x) - Real.log (ρ₂ x)) * (ρ₁ x - ρ₂ x) =
      (-1 / τ) * (Φ₁ x * ρ₁ x - Φ₁ x * ρ₂ x - Φ₂ x * ρ₁ x + Φ₂ x * ρ₂ x) -
        (Real.log Z₁ - Real.log Z₂) * (ρ₁ x - ρ₂ x) := fun x => by
    rw [lρ₁, lρ₂]; field_simp; ring
  have Dσ : ∀ y, (Real.log (σ₁ y) - Real.log (σ₂ y)) * (σ₁ y - σ₂ y) =
      (1 / τ) * (Ψ₁ y * σ₁ y - Ψ₁ y * σ₂ y - Ψ₂ y * σ₁ y + Ψ₂ y * σ₂ y) -
        (Real.log W₁ - Real.log W₂) * (σ₁ y - σ₂ y) := fun y => by
    rw [lσ₁, lσ₂]; field_simp; ring
  obtain ⟨Iρ, Jρ⟩ := lin_comb (μ := mX) (-1 / τ) (Real.log Z₁ - Real.log Z₂)
    (fun x => Φ₁ x * ρ₁ x) (fun x => Φ₁ x * ρ₂ x) (fun x => Φ₂ x * ρ₁ x) (fun x => Φ₂ x * ρ₂ x)
    ρ₁ ρ₂ a11 a12 a21 a22 hρ₁ hρ₂
  obtain ⟨Iσ, Jσ⟩ := lin_comb (μ := mY) (1 / τ) (Real.log W₁ - Real.log W₂)
    (fun y => Ψ₁ y * σ₁ y) (fun y => Ψ₁ y * σ₂ y) (fun y => Ψ₂ y * σ₁ y) (fun y => Ψ₂ y * σ₂ y)
    σ₁ σ₂ b11 b21 b12 b22 hσ₁ hσ₂
  have fρ : (fun x => (Real.log (ρ₁ x) - Real.log (ρ₂ x)) * (ρ₁ x - ρ₂ x)) =
      fun x => (-1 / τ) * (Φ₁ x * ρ₁ x - Φ₁ x * ρ₂ x - Φ₂ x * ρ₁ x + Φ₂ x * ρ₂ x) -
        (Real.log Z₁ - Real.log Z₂) * (ρ₁ x - ρ₂ x) := funext Dρ
  have fσ : (fun y => (Real.log (σ₁ y) - Real.log (σ₂ y)) * (σ₁ y - σ₂ y)) =
      fun y => (1 / τ) * (Ψ₁ y * σ₁ y - Ψ₁ y * σ₂ y - Ψ₂ y * σ₁ y + Ψ₂ y * σ₂ y) -
        (Real.log W₁ - Real.log W₂) * (σ₁ y - σ₂ y) := funext Dσ
  have nρ : 0 ≤ fun x => (Real.log (ρ₁ x) - Real.log (ρ₂ x)) * (ρ₁ x - ρ₂ x) :=
    fun x => logdiff_nonneg (pρ₁ x) (pρ₂ x)
  have nσ : 0 ≤ fun y => (Real.log (σ₁ y) - Real.log (σ₂ y)) * (σ₁ y - σ₂ y) :=
    fun y => logdiff_nonneg (pσ₁ y) (pσ₂ y)
  have Kρ : Integrable (fun x => (Real.log (ρ₁ x) - Real.log (ρ₂ x)) * (ρ₁ x - ρ₂ x)) mX := by
    rw [fρ]; exact Iρ
  have Kσ : Integrable (fun y => (Real.log (σ₁ y) - Real.log (σ₂ y)) * (σ₁ y - σ₂ y)) mY := by
    rw [fσ]; exact Iσ
  have sρ : ∫ x, (Real.log (ρ₁ x) - Real.log (ρ₂ x)) * (ρ₁ x - ρ₂ x) ∂mX =
      (-1 / τ) * ((∫ x, Φ₁ x * ρ₁ x ∂mX) - (∫ x, Φ₁ x * ρ₂ x ∂mX) - (∫ x, Φ₂ x * ρ₁ x ∂mX) +
        (∫ x, Φ₂ x * ρ₂ x ∂mX)) := by
    rw [fρ, Jρ, iρ₁, iρ₂]; ring
  have sσ : ∫ y, (Real.log (σ₁ y) - Real.log (σ₂ y)) * (σ₁ y - σ₂ y) ∂mY =
      (1 / τ) * ((∫ y, Ψ₁ y * σ₁ y ∂mY) - (∫ y, Ψ₁ y * σ₂ y ∂mY) - (∫ y, Ψ₂ y * σ₁ y ∂mY) +
        (∫ y, Ψ₂ y * σ₂ y ∂mY)) := by
    rw [fσ, Jσ, iσ₁, iσ₂]; ring
  have hsum : ∫ x, (Real.log (ρ₁ x) - Real.log (ρ₂ x)) * (ρ₁ x - ρ₂ x) ∂mX +
      ∫ y, (Real.log (σ₁ y) - Real.log (σ₂ y)) * (σ₁ y - σ₂ y) ∂mY = 0 := by
    rw [sρ, sσ]
    simp only [Φ₁, Φ₂, Ψ₁, Ψ₂]
    rw [e11, e12, e21, e22]
    ring
  have h0ρ := integral_nonneg (μ := mX) nρ
  have h0σ := integral_nonneg (μ := mY) nσ
  have zρ : ∫ x, (Real.log (ρ₁ x) - Real.log (ρ₂ x)) * (ρ₁ x - ρ₂ x) ∂mX = 0 := by linarith
  have zσ : ∫ y, (Real.log (σ₁ y) - Real.log (σ₂ y)) * (σ₁ y - σ₂ y) ∂mY = 0 := by linarith
  have aeρ := (integral_eq_zero_iff_of_nonneg nρ Kρ).1 zρ
  have aeσ := (integral_eq_zero_iff_of_nonneg nσ Kσ).1 zσ
  constructor
  · filter_upwards [aeρ] with x hx
    exact logdiff_eq_zero (pρ₁ x) (pρ₂ x) hx
  · filter_upwards [aeσ] with y hy
    exact logdiff_eq_zero (pσ₁ y) (pσ₂ y) hy
