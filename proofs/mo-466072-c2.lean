import OMAStatements.S_mo_466072_c2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

open OMA.S_mo_466072_c2

theorem OMA.solution : type_of% @OMA.S_mo_466072_c2.main := by
  intro h N X dh n u hN hX hL dH dN dX
  have hβ := hN.ne'
  have nz : -2 * N 0 ≠ (0 : ℝ) := mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hβ
  have B : Function.Bijective (linearized (N 0) (h 0)) := by
    constructor
    · intro v w he
      exact Prod.ext (mul_left_cancel₀ nz (congrArg Prod.fst he)) (hL.1 (congrArg Prod.snd he))
    · intro v
      obtain ⟨b,hb⟩ := hL.2 v.2
      exact ⟨(v.1 / (-2 * N 0),b), Prod.ext (mul_div_cancel₀ _ nz) hb⟩
  have D (p : ℝ × V) : Rate (varying h N X p)
      (linearized (N 0) (h 0) (p.1 * N 0 + n, u + p.2)) := by
    let A (s : ℝ) := 1 + s * p.1
    let Y (s : ℝ) : V := fun i => A s * X s i + s * p.2 i
    let Z (s : ℝ) := lower (h s) (Y s)
    have a0 : A 0 = 1 := by simp [A]
    have y0 (i) : Y 0 i = 0 := by simp [Y, hX]
    have z0 (i) : Z 0 i = 0 := by simp [Z, lower, y0]
    have M (c : ℝ) : HasDerivAt (fun s => s * c) c 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const c
    have dA : HasDerivAt A p.1 0 := by
      simpa only [zero_add] using! (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (M p.1)
    have dY (i) : HasDerivAt (fun s => Y s i) ((u + p.2) i) 0 := by
      simpa only [Pi.add_apply,a0,hX,Pi.zero_apply,mul_zero,zero_add,one_mul] using! (dA.mul (dX i)).add (M (p.2 i))
    have dZ (i) : HasDerivAt (fun s => Z s i) (lower (h 0) (u + p.2) i) 0 := by
      apply HasDerivAt.fun_sum
      intro j _
      simpa only [y0,mul_zero,zero_add] using! (dH i j).mul (dY j)
    have dQ : HasDerivAt (fun s => ∑ i, Y s i * Z s i) 0 0 := by
      have eq : (∑ _i : Fin 3, (0 : ℝ)) = 0 := by simp
      rw [← eq] -- derivative of the quadratic term
      apply HasDerivAt.fun_sum
      intro i _
      simpa only [z0,y0,eq,mul_zero,zero_mul,zero_add] using! (dY i).mul (dZ i)
    have dn := dA.mul dN
    have e : -((p.1 * N 0 + A 0 * n) * (A * N) 0 +
        (A * N) 0 * (p.1 * N 0 + A 0 * n)) + 0 =
        -2 * N 0 * (p.1 * N 0 + n) := by simp only [Pi.mul_apply, a0]; ring
    refine ⟨?_,dZ⟩
    have dq := (dn.mul dn).neg.add dQ
    rw [e] at dq
    exact dq
  have E : Rate (varying h N X 0) (linearized (N 0) (h 0) (n, u)) := by
    simpa using D 0
  refine ⟨B,E,D,(-n / N 0, -u),?_,?_⟩
  · have z : linearized (N 0) (h 0) (0,0) = 0 := by
      apply Prod.ext
      · simp [linearized]
      · funext i; simp [linearized,lower]
    simpa only [div_mul_cancel₀ _ hβ, neg_add_cancel, add_neg_cancel, z] using D (-n / N 0,-u)
  · intro p hp
    have F := D p
    have z : linearized (N 0) (h 0) (0,0) = 0 := by
      apply Prod.ext
      · simp [linearized]
      · funext i; simp [linearized,lower]
    have L : (p.1 * N 0 + n, u + p.2) = ((0,0) : ℝ × V) :=
      B.1 ((Prod.ext (F.1.unique hp.1) (funext fun i => (F.2 i).unique (hp.2 i))).trans z.symm)
    exact Prod.ext ((eq_div_iff hβ).2 (eq_neg_of_add_eq_zero_left (congrArg Prod.fst L)))
      (eq_neg_of_add_eq_zero_right (congrArg Prod.snd L))
