import OMAStatements.S_mo_379951_c2
import Mathlib

namespace T0Heis

open MeasureTheory

lemma cs_of {u g : ℝ → ℝ} (hs : HasCompactSupport u) (h : ∀ x, u x = 0 → g x = 0) :
    HasCompactSupport g :=
  HasCompactSupport.mono hs (fun x hx => by
    simp only [Function.mem_support] at hx ⊢
    exact fun h0 => hx (h x h0))

lemma intg {g : ℝ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) : Integrable g :=
  hg.integrable_of_hasCompactSupport hs

/-- Cauchy-Schwarz from the discriminant of a nonnegative quadratic. -/
lemma quad {A B C : ℝ} (hA : 0 ≤ A) (h : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C) :
    B ^ 2 ≤ A * C := by
  rcases hA.lt_or_eq with hA | hA
  · have := h (-B / A)
    have e : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by
      field_simp; ring
    rw [e] at this
    have : B ^ 2 / A ≤ C := by linarith
    rw [div_le_iff₀ hA] at this
    linarith
  · subst hA
    by_contra hB
    have hB0 : B ≠ 0 := by
      intro h0; subst h0; simp at hB
    have := h (-(C + 1) / (2 * B))
    have e : (-(C + 1) / (2 * B)) ^ 2 * 0 + 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
      field_simp; ring
    rw [e] at this; linarith

lemma cauchy {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (has : HasCompactSupport a) (hbs : HasCompactSupport b) :
    |∫ x, a x * b x| ≤ Real.sqrt (∫ x, a x ^ 2) * Real.sqrt (∫ x, b x ^ 2) := by
  have iaa : Integrable (fun x => a x ^ 2) :=
    intg (by fun_prop) (cs_of has (fun x h => by simp [h]))
  have ibb : Integrable (fun x => b x ^ 2) :=
    intg (by fun_prop) (cs_of hbs (fun x h => by simp [h]))
  have iab : Integrable (fun x => a x * b x) :=
    intg (by fun_prop) (cs_of has (fun x h => by simp [h]))
  have hA : 0 ≤ ∫ x, a x ^ 2 := integral_nonneg (fun x => sq_nonneg _)
  have key : (∫ x, a x * b x) ^ 2 ≤ (∫ x, a x ^ 2) * ∫ x, b x ^ 2 := by
    apply quad hA
    intro t
    have e : ∫ x, (t * a x + b x) ^ 2 =
        t ^ 2 * (∫ x, a x ^ 2) + 2 * t * (∫ x, a x * b x) + ∫ x, b x ^ 2 := by
      have : (fun x => (t * a x + b x) ^ 2) =
          fun x => (t ^ 2 * a x ^ 2 + 2 * t * (a x * b x)) + b x ^ 2 := by
        funext x; ring
      rw [this, integral_add (f := fun x => t ^ 2 * a x ^ 2 + 2 * t * (a x * b x))
          (g := fun x => b x ^ 2) ((iaa.const_mul _).add (iab.const_mul _)) ibb,
        integral_add (f := fun x => t ^ 2 * a x ^ 2) (g := fun x => 2 * t * (a x * b x))
          (iaa.const_mul _) (iab.const_mul _), integral_const_mul, integral_const_mul]
    rw [← e]
    exact integral_nonneg (fun x => sq_nonneg _)
  rw [← Real.sqrt_mul hA]
  exact Real.abs_le_sqrt key

lemma heis (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) :
    ∫ x : ℝ, u x ^ 2 ≤
      2 * Real.sqrt (∫ x : ℝ, deriv u x ^ 2) * Real.sqrt (∫ x : ℝ, (x * u x) ^ 2) := by
  have hc : Continuous u := hu.continuous
  have hd : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hds : HasCompactSupport (deriv u) := hs.deriv
  have hdiff : ∀ x, HasDerivAt u (deriv u x) x :=
    fun x => ((hu.differentiable one_ne_zero) x).hasDerivAt
  have hg : ∀ x, HasDerivAt (fun y => y * u y ^ 2)
      (u x ^ 2 + 2 * ((x * u x) * deriv u x)) x := by
    intro x
    have := (hasDerivAt_id' x).fun_mul ((hdiff x).fun_pow 2)
    refine this.congr_deriv ?_
    simp only [show (2:ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring
  have i1 : Integrable (fun x => u x ^ 2) := intg (by fun_prop) (cs_of hs (fun x h => by simp [h]))
  have i2 : Integrable (fun x => (x * u x) * deriv u x) :=
    intg (by fun_prop) (cs_of hs (fun x h => by simp [h]))
  have i3 : Integrable (fun x => x * u x ^ 2) := intg (by fun_prop) (cs_of hs (fun x h => by simp [h]))
  have z := integral_eq_zero_of_hasDerivAt_of_integrable hg (i1.add (i2.const_mul 2)) i3
  rw [integral_add (f := fun x => u x ^ 2) (g := fun x => 2 * ((x * u x) * deriv u x)) i1
    (i2.const_mul 2), integral_const_mul] at z
  have cs := cauchy (a := fun x => x * u x) (b := deriv u) (by fun_prop) hd
    (cs_of hs (fun x h => by simp [h])) hds
  have hab := neg_abs_le (∫ x, x * u x * deriv u x)
  have : ∫ x : ℝ, u x ^ 2 ≤ 2 * (Real.sqrt (∫ x, (x * u x) ^ 2) * Real.sqrt (∫ x, deriv u x ^ 2)) := by
    linarith
  linarith [this, show 2 * (Real.sqrt (∫ x, (x * u x) ^ 2) * Real.sqrt (∫ x, deriv u x ^ 2)) =
    2 * Real.sqrt (∫ x : ℝ, deriv u x ^ 2) * Real.sqrt (∫ x : ℝ, (x * u x) ^ 2) by ring]

lemma no_reverse : ¬ ∃ C : ℝ, ∀ u : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      Real.sqrt (∫ x : ℝ, deriv u x ^ 2) * Real.sqrt (∫ x : ℝ, (x * u x) ^ 2) ≤
        C * ∫ x : ℝ, u x ^ 2 := by
  rintro ⟨C, hC⟩
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  set f : ℝ → ℝ := fun x => φ x with hf
  have fs : ContDiff ℝ (⊤ : ℕ∞) f := φ.contDiff
  have fc : Continuous f := φ.continuous
  have fcs : HasCompactSupport f := φ.hasCompactSupport
  have f0 : f 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  set P := ∫ x, f x ^ 2 with hP
  set Q := ∫ x, deriv f x ^ 2 with hQ
  have i1 : Integrable (fun x => f x ^ 2) := intg (by fun_prop) (cs_of fcs (fun x h => by simp [h]))
  have i2 : Integrable (fun x => (x * f x) ^ 2) :=
    intg (by fun_prop) (cs_of fcs (fun x h => by simp [h]))
  have i3 : Integrable (fun x => x * f x ^ 2) := intg (by fun_prop) (cs_of fcs (fun x h => by simp [h]))
  have hPpos : 0 < P := integral_pos_of_integrable_nonneg_nonzero (x := 0) (by fun_prop) i1
    (fun x => sq_nonneg _) (by simp [f0])
  have hQpos : 0 < Real.sqrt Q := by
    have h := heis f (fs.of_le (by exact_mod_cast le_top)) fcs
    rcases (Real.sqrt_nonneg Q).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h; simp at h; linarith
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hPpos
  -- translates
  have trans : ∀ a : ℝ, Real.sqrt Q * Real.sqrt (∫ x, ((x + a) * f x) ^ 2) ≤ C * P := by
    intro a
    have h := hC (fun x => f (x - a)) (fs.comp (contDiff_id.sub contDiff_const))
      (fcs.comp_homeomorph (Homeomorph.subRight a))
    have e1 : (fun x => deriv (fun x => f (x - a)) x ^ 2) = fun x => deriv f (x - a) ^ 2 := by
      funext x; rw [deriv_comp_sub_const]
    rw [e1, integral_sub_right_eq_self (fun y => deriv f y ^ 2) a,
      integral_sub_right_eq_self (fun y => f y ^ 2) a] at h
    have e2 : ∫ x, (x * f (x - a)) ^ 2 = ∫ x, ((x + a) * f x) ^ 2 := by
      have := integral_sub_right_eq_self (μ := volume) (fun y => ((y + a) * f y) ^ 2) a
      rw [← this]; congr 1; funext x; congr 2; ring
    rwa [e2] at h
  have sum : ∀ a : ℝ, (∫ x, ((x + a) * f x) ^ 2) + (∫ x, ((x + -a) * f x) ^ 2) =
      2 * (∫ x, (x * f x) ^ 2) + 2 * a ^ 2 * P := by
    intro a
    have ia : ∀ b : ℝ, Integrable (fun x => ((x + b) * f x) ^ 2) := fun b =>
      intg (by fun_prop) (cs_of fcs (fun x h => by simp [h]))
    have e : ∫ x, (((x + a) * f x) ^ 2 + ((x + -a) * f x) ^ 2) =
        ∫ x, (2 * (x * f x) ^ 2 + 2 * a ^ 2 * f x ^ 2) := by
      congr 1; funext x; ring
    rw [integral_add (f := fun x => ((x + a) * f x) ^ 2) (g := fun x => ((x + -a) * f x) ^ 2)
        (ia a) (ia (-a)),
      integral_add (f := fun x => 2 * (x * f x) ^ 2) (g := fun x => 2 * a ^ 2 * f x ^ 2)
        (i2.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul] at e
    exact e
  have big : ∀ a : ℝ, ∃ b : ℝ, a ^ 2 * P ≤ ∫ x, ((x + b) * f x) ^ 2 := by
    intro a
    have h0 : 0 ≤ ∫ x, (x * f x) ^ 2 := integral_nonneg (fun x => sq_nonneg _)
    by_contra hc
    push Not at hc
    have := sum a
    linarith [hc a, hc (-a)]
  set a := (|C| * P + 1) / (Real.sqrt Q * Real.sqrt P) with ha
  obtain ⟨b, hb⟩ := big a
  have hapos : 0 < a := by
    apply div_pos (by positivity) (by positivity)
  have h1 : a * Real.sqrt P ≤ Real.sqrt (∫ x, ((x + b) * f x) ^ 2) := by
    rw [show a * Real.sqrt P = Real.sqrt (a ^ 2 * P) by
      rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq hapos.le]]
    exact Real.sqrt_le_sqrt hb
  have h2 := trans b
  have h3 : Real.sqrt Q * (a * Real.sqrt P) = |C| * P + 1 := by
    rw [ha]; field_simp
  have h4 : Real.sqrt Q * (a * Real.sqrt P) ≤ Real.sqrt Q * Real.sqrt (∫ x, ((x + b) * f x) ^ 2) :=
    mul_le_mul_of_nonneg_left h1 hQpos.le
  have h5 : C * P ≤ |C| * P := mul_le_mul_of_nonneg_right (le_abs_self C) hPpos.le
  linarith

end T0Heis

theorem OMA.solution : type_of% @OMA.S_mo_379951_c2.main := ⟨T0Heis.heis, T0Heis.no_reverse⟩
