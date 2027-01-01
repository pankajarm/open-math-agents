import OMAStatements.S_arxiv_2510_02955_c2
import Mathlib

namespace GradC
open OMA.S_arxiv_2510_02955_c2 Matrix

lemma dvel {a : ℝ → ℝ} (ha : Differentiable ℝ a) (h0 : ∀ z, 0 < a z) (x v : V) :
    lineDeriv ℝ (vel a) x v = ![-(deriv a (x 2) * v 2 * x 1 + a (x 2) * v 1),
      v 0 / a (x 2) - x 0 * (deriv a (x 2) * v 2) / a (x 2) ^ 2, 0] := by
  apply HasLineDerivAt.lineDeriv
  have l : ∀ i, HasDerivAt (fun t : ℝ => (x + t • v) i) (v i) 0 := by
    intro i
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
  have hz : HasDerivAt (fun t : ℝ => a ((x + t • v) 2)) (deriv a (x 2) * v 2) 0 := by
    have h1 : HasDerivAt a (deriv a (x 2)) ((x + (0 : ℝ) • v) 2) := by
      simpa using (ha (x 2)).hasDerivAt
    exact h1.comp (0 : ℝ) (l 2)
  rw [HasLineDerivAt, hasDerivAt_pi]
  intro i
  fin_cases i
  · have := (hz.mul (l 1)).neg
    exact this.congr_deriv (by simp)
  · have := (l 0).div hz (by simpa using (h0 (x 2)).ne')
    have e : (v 0 * a (x 2) - x 0 * (deriv a (x 2) * v 2)) / a (x 2) ^ 2
        = v 0 / a (x 2) - x 0 * (deriv a (x 2) * v 2) / a (x 2) ^ 2 := by
      have := (h0 (x 2)).ne'
      field_simp
    exact this.congr_deriv (by simpa using e)
  · simpa [vel] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

lemma dpress (x v : V) : lineDeriv ℝ press x v = x 0 * v 0 + x 1 * v 1 := by
  apply HasLineDerivAt.lineDeriv
  have l : ∀ i, HasDerivAt (fun t : ℝ => (x + t • v) i) (v i) 0 := by
    intro i
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
  have := (((l 0).pow 2).add ((l 1).pow 2)).div_const 2
  rw [HasLineDerivAt]
  exact this.congr_deriv (by simp; ring)

lemma bern_eq (a : ℝ → ℝ) (x : V) :
    bern a x = (x 0 ^ 2 + x 1 ^ 2) / 2 + ((a (x 2) * x 1) ^ 2 + (x 0 / a (x 2)) ^ 2) / 2 := by
  simp [bern, press, vel, dotProduct, Fin.sum_univ_three]; ring

lemma dbern {a : ℝ → ℝ} (ha : Differentiable ℝ a) (h0 : ∀ z, 0 < a z) (x v : V) :
    lineDeriv ℝ (bern a) x v = x 0 * v 0 + x 1 * v 1 +
      (a (x 2) * x 1) * (deriv a (x 2) * v 2 * x 1 + a (x 2) * v 1) +
      (x 0 / a (x 2)) * (v 0 / a (x 2) - x 0 * (deriv a (x 2) * v 2) / a (x 2) ^ 2) := by
  apply HasLineDerivAt.lineDeriv
  have l : ∀ i, HasDerivAt (fun t : ℝ => (x + t • v) i) (v i) 0 := by
    intro i
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
  have hz : HasDerivAt (fun t : ℝ => a ((x + t • v) 2)) (deriv a (x 2) * v 2) 0 := by
    have h1 : HasDerivAt a (deriv a (x 2)) ((x + (0 : ℝ) • v) 2) := by
      simpa using (ha (x 2)).hasDerivAt
    exact h1.comp (0 : ℝ) (l 2)
  have h1 := (hz.mul (l 1)).pow 2
  have h2 := ((l 0).div hz (by simpa using (h0 (x 2)).ne')).pow 2
  have h3 := ((((l 0).pow 2).add ((l 1).pow 2)).div_const 2).add ((h1.add h2).div_const 2)
  rw [HasLineDerivAt]
  have e : (fun t : ℝ => bern a (x + t • v)) = _ := funext fun t => bern_eq a (x + t • v)
  rw [e]
  have := (h0 (x 2)).ne'
  exact h3.congr_deriv (by simp; field_simp; ring)

lemma gbern {a : ℝ → ℝ} (ha : Differentiable ℝ a) (h0 : ∀ z, 0 < a z) (x : V) :
    grad (bern a) x = ![x 0 * (1 + 1 / a (x 2) ^ 2), x 1 * (1 + a (x 2) ^ 2),
      deriv a (x 2) * (a (x 2) * x 1 ^ 2 - x 0 ^ 2 / a (x 2) ^ 3)] := by
  have := (h0 (x 2)).ne'
  ext i
  fin_cases i <;> simp [grad, dbern ha h0, e, Pi.single_apply] <;> field_simp <;> ring

lemma sym_const {a : ℝ → ℝ} (ha : Differentiable ℝ a) (h0 : ∀ z, 0 < a z) {c : ℝ} (hc : 0 < c)
    (h : HasContinuousSymmetry {x | bern a x < c} (vel a)) : ∀ z w, a z = a w := by
  obtain ⟨b, ω, hne, h⟩ := h
  have ax : ∀ z : ℝ, b 0 + ω 1 * z = 0 ∧ b 1 - ω 0 * z = 0 := by
    intro z
    have h1 := h ![0, 0, z] (by simp [bern_eq, hc])
    rw [dvel ha h0] at h1
    have e0 := congrFun h1 0
    have e1 := congrFun h1 1
    have hz := (h0 z).ne'
    simp [crossProduct, vel] at e0 e1
    constructor
    · rcases e1 with e1 | e1
      · linarith
      · exact absurd e1 hz
    · rcases e0 with e0 | e0
      · exact absurd e0 hz
      · linarith
  have b0 : b 0 = 0 := by simpa using (ax 0).1
  have b1 : b 1 = 0 := by simpa using (ax 0).2
  have w1 : ω 1 = 0 := by simpa [b0] using (ax 1).1
  have w0 : ω 0 = 0 := by simpa [b1] using (ax 1).2
  have key : ∀ z, deriv a z * b 2 = 0 ∧ ω 2 * (a z ^ 2 - 1) = 0 := by
    intro z
    have hz := h0 z
    constructor
    · set s := √(c / (1 + a z ^ 2))
      have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
      have hs2 : s ^ 2 * (1 + a z ^ 2) = c := by
        rw [Real.sq_sqrt (by positivity)]; field_simp
      have h1 := h ![0, s, z] (by
        simp only [Set.mem_ofPred_eq, bern_eq]; simp; nlinarith)
      rw [dvel ha h0] at h1
      have e0 := congrFun h1 0
      simp [crossProduct, vel, b0, b1, w0, w1, hs.ne'] at e0
      simpa using e0
    · set s := √(c / (1 + 1 / a z ^ 2))
      have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
      have hs2 : s ^ 2 * (1 + 1 / a z ^ 2) = c := by
        rw [Real.sq_sqrt (by positivity)]; field_simp
      have h1 := h ![s, 0, z] (by
        simp only [Set.mem_ofPred_eq, bern_eq]; simp
        have : s ^ 2 * (1 + 1 / a z ^ 2) = s ^ 2 + (s / a z) ^ 2 := by field_simp
        nlinarith)
      rw [dvel ha h0] at h1
      have e0 := congrFun h1 0
      simp [crossProduct, vel, b0, b1, w0, w1] at e0
      field_simp at e0
      linarith
  by_cases hb : b 2 = 0
  · have hw : ω 2 ≠ 0 := by
      intro hw
      rcases hne with h | h <;> apply h <;> ext i <;> fin_cases i <;> simp [*]
    have : ∀ z, a z = 1 := by
      intro z
      have h1 := (mul_eq_zero.1 (key z).2).resolve_left hw
      nlinarith [h0 z]
    intro z w; rw [this, this]
  · exact is_const_of_deriv_eq_zero ha fun z => (mul_eq_zero.1 (key z).1).resolve_right hb

end GradC

open GradC in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_02955_c2.main := by
  open OMA.S_arxiv_2510_02955_c2 Matrix in
  intro L a hL hs hper h0
  have ha : Differentiable ℝ a := hs.differentiable (by simp)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [contDiff_pi]
    have c : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) fun x : V => x i := fun i => contDiff_apply ℝ ℝ i
    intro i
    fin_cases i
    · exact ((hs.comp (c 2)).mul (c 1)).neg
    · exact (c 0).div (hs.comp (c 2)) fun x => (h0 _).ne'
    · exact contDiff_const
  · intro x
    simp [vel, e, Pi.single_apply, hper]
  · intro x
    have hz := (h0 (x 2)).ne'
    constructor
    · rw [dvel ha h0]
      ext i
      fin_cases i <;> simp [grad, dpress, vel, e, Pi.single_apply] <;> field_simp
    · simp [div, dvel ha h0, e, Pi.single_apply, Fin.sum_univ_three]
  · rintro x ⟨h1, h2⟩; simp [bern_eq, h1, h2]
  · intro x hx h
    rw [gbern ha h0] at h
    have hz := h0 (x 2)
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have p1 : 1 + 1 / a (x 2) ^ 2 ≠ 0 := by positivity
    have p2 : 1 + a (x 2) ^ 2 ≠ 0 := by positivity
    exact hx ⟨(mul_eq_zero.1 e0).resolve_right p1, (mul_eq_zero.1 e1).resolve_right p2⟩
  · intro x
    have hz := (h0 (x 2)).ne'
    rw [gbern ha h0]
    constructor
    · simp [vel, dotProduct, Fin.sum_univ_three]; field_simp; ring
    · simp [curl, dvel ha h0, dotProduct, Fin.sum_univ_three, e, Pi.single_apply]; field_simp; ring
  · intro c hc
    constructor
    · intro x
      have hz := h0 (x 2)
      rw [bern_eq]
      generalize a (x 2) = A at *
      have hA : √A ^ 2 = A := Real.sq_sqrt hz.le
      have hsA : 0 < √A := Real.sqrt_pos.2 hz
      have hr : 0 < √(2 * c / (A + 1 / A)) := Real.sqrt_pos.2 (by positivity)
      have hr2 : √(2 * c / (A + 1 / A)) ^ 2 * (A + 1 / A) = 2 * c := by
        rw [Real.sq_sqrt (by positivity)]; field_simp
      generalize √(2 * c / (A + 1 / A)) = r at *
      generalize hS : √A = S at *
      subst hA
      have fac : ∀ X Y : ℝ, (X ^ 2 + Y ^ 2) / 2 + ((S ^ 2 * Y) ^ 2 + (X / S ^ 2) ^ 2) / 2
          = (S ^ 2 + 1 / S ^ 2) * ((X / S) ^ 2 + (Y * S) ^ 2) / 2 := by
        intro X Y; field_simp; ring
      have hP : 0 < S ^ 2 + 1 / S ^ 2 := by positivity
      rw [fac]
      constructor
      · intro h
        have h1 : (x 0 / S / r) ^ 2 + (x 1 * S / r) ^ 2 = 1 := by
          have h2 : (x 0 / S) ^ 2 + (x 1 * S) ^ 2 = r ^ 2 := by
            have : (S ^ 2 + 1 / S ^ 2) * ((x 0 / S) ^ 2 + (x 1 * S) ^ 2) = (S ^ 2 + 1 / S ^ 2) * r ^ 2 := by linarith
            exact mul_left_cancel₀ hP.ne' this
          rw [div_pow _ r, div_pow _ r, ← add_div, h2, div_self (by positivity)]
        set w : ℂ := ⟨x 0 / S / r, x 1 * S / r⟩ with hw
        have hn : ‖w‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_apply]
          rw [show w.re * w.re + w.im * w.im = 1 by simp only [hw]; linarith]; simp
        have hw0 : w ≠ 0 := by intro h; rw [h] at hn; simp at hn
        refine ⟨w.arg, r, rfl, ?_, ?_⟩
        · rw [Complex.cos_arg hw0, hn]; simp only [hw]; field_simp
        · rw [Complex.sin_arg, hn]; simp only [hw]; field_simp
      · rintro ⟨θ, r', rfl, h1, h2⟩
        rw [h1, h2]
        have : (r' * S * Real.cos θ / S) ^ 2 + (r' / S * Real.sin θ * S) ^ 2 = r' ^ 2 := by
          have := Real.sin_sq_add_cos_sq θ
          field_simp; linear_combination this
        rw [this]; linarith
    · refine (Metric.isBounded_closedBall (x := (0 : V)) (r := 2 * c + 1 + L)).subset ?_
      rintro x ⟨h1, h2, h3⟩
      rw [bern_eq] at h1
      have q1 := sq_nonneg (a (x 2) * x 1)
      have q2 := sq_nonneg (x 0 / a (x 2))
      have q3 := sq_nonneg (x 0)
      have q4 := sq_nonneg (x 1)
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Real.norm_eq_abs]
      fin_cases i
      · exact abs_le.2 (by constructor <;> simp <;> nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 0 + 1)])
      · exact abs_le.2 (by constructor <;> simp <;> nlinarith [sq_nonneg (x 1 - 1), sq_nonneg (x 1 + 1)])
      · exact abs_le.2 (by constructor <;> simp <;> linarith)
  · intro c hc
    refine ⟨sym_const ha h0 hc, fun h => ⟨e 2, 0, Or.inl ?_, fun x _ => ?_⟩⟩
    · intro h; have := congrFun h 2; simp [e] at this
    · have hd : deriv a (x 2) = 0 := by
        have : a = fun _ => a 0 := funext fun z => h z 0
        rw [this]; simp
      rw [dvel ha h0]
      ext i
      fin_cases i <;> simp [e, hd, Pi.single_apply]
