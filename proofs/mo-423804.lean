import OMAStatements.S_mo_423804
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA_H_S
open OMA.S_mo_423804

instance : IsProbabilityMeasure standard := by unfold standard; infer_instance
instance (t : ℝ≥0) : IsProbabilityMeasure (pairData t) := by unfold pairData; infer_instance

lemma lin (c s : ℝ) (v : ℝ≥0) (hv : c^2 + s^2 = 1) :
    ((standard.prod standard).prod (gaussianReal 0 v)).map
      (fun p : Data => c * p.1.1 + s * p.1.2 + p.2) = gaussianReal 0 (1+v) := by
  have h1 : (standard.prod standard).map (fun q : ℝ × ℝ => c * q.1 + s * q.2)
      = gaussianReal 0 1 := by
    have e : (fun q : ℝ × ℝ => c * q.1 + s * q.2)
        = (fun x : ℝ × ℝ => x.1 + x.2) ∘ Prod.map (fun a => c * a) (fun a => s * a) := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    unfold standard
    rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul]
    change (gaussianReal _ _ ∗ gaussianReal _ _) = _
    rw [gaussianReal_conv_gaussianReal]
    congr 1
    · simp
    · apply NNReal.eq
      simpa using hv
  have e : (fun p : Data => c * p.1.1 + s * p.1.2 + p.2)
      = (fun x : ℝ × ℝ => x.1 + x.2) ∘ Prod.map (fun q : ℝ × ℝ => c * q.1 + s * q.2) id := rfl
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), h1, Measure.map_id]
  change (gaussianReal _ _ ∗ gaussianReal _ _) = _
  rw [gaussianReal_conv_gaussianReal, add_zero]

lemma mx (t : ℝ≥0) : (pairData t).map (x t) = gaussianReal 0 (1+t) := by
  exact lin (Real.cos t) (Real.sin t) t (Real.cos_sq_add_sin_sq _)

lemma my (t : ℝ≥0) : (pairData t).map y = gaussianReal 0 (1+t) := by
  have e : y = (fun p : Data => (1:ℝ) * p.1.1 + 0 * p.1.2 + p.2) := by
    funext p; simp [y]
  rw [e]
  exact lin 1 0 t (by norm_num)

lemma sq : ∫ u, u^2 ∂standard = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at h
  simpa [standard] using h

lemma val (n : ℕ) (i : Fin n) :
    (∫ p : Fin n → Data, (x piTime (p i) - y (p i))^2 ∂(particles n piTime)) = 4 := by
  have h1 : MeasurePreserving (fun p : Fin n → Data => (p i).1.1) (particles n piTime) standard := by
    have a : MeasurePreserving (Function.eval i) (particles n piTime) (pairData piTime) :=
      measurePreserving_eval (fun _ : Fin n => pairData piTime) i
    have b : MeasurePreserving (Prod.fst : Data → ℝ × ℝ) (pairData piTime) (standard.prod standard) :=
      measurePreserving_fst
    have c : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) (standard.prod standard) standard :=
      measurePreserving_fst
    exact c.comp (b.comp a)
  have e : (fun p : Fin n → Data => (x piTime (p i) - y (p i))^2)
      = fun p => (fun u : ℝ => 4 * u^2) ((p i).1.1) := by
    funext p
    have hp : ((piTime : ℝ≥0) : ℝ) = Real.pi := rfl
    simp only [x, y, hp, Real.cos_pi, Real.sin_pi]
    ring
  rw [e, ← integral_map (f := fun u : ℝ => 4 * u^2) h1.measurable.aemeasurable (by fun_prop),
    h1.map_eq, integral_const_mul, sq, mul_one]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_423804.main := by
  open OMA.S_mo_423804 in
  refine ⟨?_, ?_, OMA_H_S.val, ?_⟩
  · intro p
    simp [x, y]
  · intro n t
    have hx : Measurable (x t) := by unfold x; fun_prop
    have hy : Measurable y := by unfold y; fun_prop
    constructor
    · unfold particles
      rw [Measure.pi_map_pi (f := fun _ => x t) (fun _ => hx.aemeasurable)]
      simp only [OMA_H_S.mx]
    · unfold particles
      rw [Measure.pi_map_pi (f := fun _ => y) (fun _ => hy.aemeasurable)]
      simp only [OMA_H_S.my]
  · rintro ⟨K, hK⟩
    obtain ⟨m, hm⟩ := exists_nat_gt K
    have h := hK (m+1) 0 piTime
    rw [OMA_H_S.val, le_div_iff₀ (by positivity)] at h
    push_cast at h
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
