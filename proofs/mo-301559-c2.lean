import OMAStatements.S_mo_301559_c2
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_301559_c2

namespace SmoothMinors

private lemma remainder (x y : ℝ) :
    |y*|y| - x*|x| - (y-x)*(2*|x|)| ≤ |y-x| * |y-x| := by
  rw [← sq, sq_abs]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (y-x)], by nlinarith⟩
  · rw [abs_of_nonneg hx, abs_of_nonpos hy]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith [sq_nonneg (y-x)]⟩

private lemma scalar (x : ℝ) :
    HasDerivAt (fun y : ℝ => y*|y|) (2*|x|) x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  refine Metric.eventually_nhds_iff.mpr ⟨ε, he, ?_⟩
  intro y hy
  rw [Real.dist_eq] at hy
  simp only [smul_eq_mul, Real.norm_eq_abs]
  exact (remainder x y).trans (mul_le_mul_of_nonneg_right hy.le (abs_nonneg _))

private lemma corner : ¬ DifferentiableAt ℝ (fun x : ℝ => 2*|x|) 0 := by
  intro h
  obtain ⟨δ,hδ,b⟩ := Metric.eventually_nhds_iff.mp
    (h.hasDerivAt.isLittleO.bound (show (0:ℝ) < 1 from one_pos))
  have hp : 0 < δ/2 := half_pos hδ
  have h₁ := @b (δ/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos hp]; linarith)
  have h₂ := @b (-(δ/2)) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hp]; linarith)
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_zero, mul_zero, sub_zero, one_mul,
    abs_neg, abs_of_pos hp] at h₁ h₂
  linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).2]

private lemma jac (p : V) :
    DifferentiableAt ℝ F p ∧ ∀ v : V, fderiv ℝ F p v =
      (v.1*(2*|p.1|), p.1*|p.1| * v.2.1 + p.2.1*(v.1*(2*|p.1|)),
       p.1*|p.1| * v.2.2 + p.2.2*(v.1*(2*|p.1|))) := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) p
  have hx := (scalar p.1).hasFDerivAt.comp p hi.fst
  have ht := hx.prodMk ((hx.mul hi.snd.fst).prodMk (hx.mul hi.snd.snd))
  refine ⟨ht.differentiableAt, fun v => ?_⟩
  exact congrArg (fun L : V →L[ℝ] V => L v) ht.fderiv

end SmoothMinors

open SmoothMinors

theorem OMA.solution : type_of% @OMA.S_mo_301559_c2.main := by
  refine ⟨fun p => (jac p).1, ?_, ?_, ?_, ?_⟩
  · intro v
    simp_rw [fun p => (jac p).2 v]
    fun_prop
  · intro p v w
    rw [(jac p).2, (jac p).2]
    simp only [wedge, minors, Prod.mk.injEq]
    rcases le_total 0 p.1 with h | h
    · rw [abs_of_nonneg h]
      exact ⟨by ring, by ring, by ring⟩
    · rw [abs_of_nonpos h]
      exact ⟨by ring, by ring, by ring⟩
  · intro p hp
    rw [(jac p).2, (jac p).2, (jac p).2]
    simp only [vol, wedge, zero_mul, mul_zero, add_zero, zero_add, sub_zero, one_mul, mul_one]
    exact mul_pos (mul_pos (by norm_num) (abs_pos.mpr hp))
      (mul_self_pos.mpr (mul_ne_zero hp (abs_ne_zero.mpr hp)))
  · simp_rw [fun p => (jac p).2 (1,0,0)]
    simpa only [one_mul] using corner
