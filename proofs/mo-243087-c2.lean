import OMAStatements.S_mo_243087_c2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

open Matrix Complex OMA.S_mo_243087_c2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma moment_formula (A : Mat ι) (i : ι) :
    moment A (gen i) = Fintype.card ι * (A i i).im - A.trace.im := by
  have h : (A * gen i).trace =
      A i i * ((Fintype.card ι : ℂ) * I) - A.trace * I := by
    simp only [Matrix.trace, gen, diag_apply, Matrix.mul_diagonal, mul_sub, mul_ite,
      mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_mul]
  unfold moment
  rw [h, ← mul_assoc, ← sub_mul]
  simp [mul_comm]

private lemma gen_special (i : ι) : special (gen i) := by
  constructor
  · ext k l
    by_cases kl : k = l
    · subst l
      by_cases ki : k = i <;> simp [gen, ki] <;> ring
    · simp [gen, kl, Ne.symm kl]
  · simp [gen, Finset.sum_sub_distrib]

private lemma diag_invariant (A U : Mat ι) (i : ι)
    (hu : ∀ k, U i k = if k = i then 1 else 0) :
    (U * A * U.conjTranspose) i i = A i i := by
  simp [Matrix.mul_apply, hu]

theorem OMA.solution : type_of% @OMA.S_mo_243087_c2.main := by
  intro ι hfin hdec e r hr
  refine ⟨fun i => gen_special (e i), ?_, ?_, ?_⟩
  · intro A i j
    have h : gen (e i) * gen (e j) = gen (e j) * gen (e i) := by
      unfold gen
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun _ => mul_comm _ _)
    simp [poisson, h, moment]
  · intro U hU hu A i
    have ht : (U * A * U.conjTranspose).trace = A.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul]
    rw [moment_formula, moment_formula, ht, diag_invariant A U (e i) (hu i)]
  · let Z : Fin 3 → Mat ι := fun j => diagonal fun k =>
      (if k = e j then I else 0) - (if k = r then I else 0)
    have hz (j : Fin 3) : special (Z j) := by
      constructor
      · ext k l
        by_cases kl : k = l
        · subst l
          by_cases kj : k = e j <;> by_cases kr : k = r <;> simp [Z, kj, kr, hr j, Ne.symm (hr j)]
        · simp [Z, kl, Ne.symm kl]
      · simp [Z, Finset.sum_sub_distrib]
    have hn : Nonempty ι := ⟨r⟩
    refine ⟨Z, hz, by exact_mod_cast Fintype.card_pos, ?_⟩
    intro A i j
    have he (t : ℝ) : moment (A + t • Z j) (gen (e i)) =
        moment A (gen (e i)) + t * (if i = j then (Fintype.card ι : ℝ) else 0) := by
      rw [moment_formula, moment_formula, Matrix.trace_add, Matrix.trace_smul, (hz j).2]
      by_cases h : i = j
      · subst i
        simp [Z, hr j] <;> ring
      · simp [Z, hr i, h]
    simp_rw [he]
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const
      (if i = j then (Fintype.card ι : ℝ) else 0)).const_add (moment A (gen (e i))))
