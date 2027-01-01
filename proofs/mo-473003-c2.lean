import OMAStatements.S_mo_473003_c2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

open OMA.S_mo_473003_c2 Real

private lemma actA (a b : ℝ) : dA (lin a b) = lin a (-b) := by
  funext x y
  have h := ((Real.hasDerivAt_exp 0).const_mul x).const_mul a
  have k := (((hasDerivAt_id' (0 : ℝ)).neg.exp).const_mul y).const_mul b
  simpa [Pi.add_def,Pi.sub_def,dA,lin] using! (h.add k).deriv

private lemma actB (a b : ℝ) : dB (lin a b) = lin b a := by
  funext x y
  have h := (Real.hasDerivAt_cosh 0)
  have k := (Real.hasDerivAt_sinh 0)
  have l := ((h.const_mul x).add (k.const_mul y)).const_mul a
  have r := ((k.const_mul x).add (h.const_mul y)).const_mul b
  simpa [Pi.add_def,Pi.sub_def,dB,lin,add_comm] using! (l.add r).deriv

private lemma actK (a b : ℝ) : dK (lin a b) = lin b (-a) := by
  funext x y
  have h := (Real.hasDerivAt_cos 0)
  have k := (Real.hasDerivAt_sin 0)
  have l := ((h.const_mul x).sub (k.const_mul y)).const_mul a
  have r := ((k.const_mul x).add (h.const_mul y)).const_mul b
  simpa [Pi.add_def,Pi.sub_def,dK,lin,add_comm] using! (l.add r).deriv

private lemma eig (a b x y : ℝ) : casimir (lin a b) x y = 3 * lin a b x y := by
  simp only [casimir, actA, actB, actK, lin]
  ring

private lemma eigMul (c a b x y : ℝ) :
    casimir (fun x y => c * lin a b x y) x y = 3 * (c * lin a b x y) := by
  have e : (fun x y => c * lin a b x y) = lin (c*a) (c*b) := by
    funext x y
    simp only [lin]
    ring
  rw [e, eig]
  simp only [lin]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_473003_c2.main := by
  intro a b x y
  have dw : deriv (fun s => wave a b s x y) =
      fun s => sinh (√3*s) * (√3*1) * lin a b x y := by
    funext s
    exact ((((hasDerivAt_id' s).const_mul √3).cosh).mul_const (lin a b x y)).deriv
  refine ⟨eig a b x y, by simp [heat], by simp [wave], by rw [dw]; simp, ?_⟩
  intro t
  refine ⟨?_, ?_, ?_⟩
  · unfold heat
    rw [eigMul]
    have eq : 3 * (exp (3*t) * lin a b x y) =
        exp (3*t) * (3*1) * lin a b x y := by ring
    rw [eq]
    exact ((hasDerivAt_id' t).const_mul (3 : ℝ)).exp.mul_const (lin a b x y)
  · rw [dw]
    unfold wave
    rw [eigMul]
    have eq : 3 * (cosh (√3*t) * lin a b x y) =
        cosh (√3*t) * (√3*1) * (√3*1) * lin a b x y := by
      have h3 : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
      ring_nf
      rw [h3]
      ring
    rw [eq]
    exact (((hasDerivAt_id' t).const_mul √3).sinh.mul_const (√3*1)).mul_const (lin a b x y)
  · intro ht hn
    rw [heat, abs_mul, abs_of_pos (exp_pos _)]
    exact lt_mul_of_one_lt_left (abs_pos.mpr hn)
      (Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) ht))
