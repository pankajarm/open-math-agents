import OMAStatements.S_mo_203506_c2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions

open OMA.S_mo_203506_c2 Matrix

private lemma subtractTrace {K N : Type} [Field K] [Fintype N] [DecidableEq N]
    (A : Matrix N N K) (o : N) :
    (∑ i, ((A * single i o 1) * single o i 1 - single o i 1 * (A * single i o 1))) =
      A - single o o A.trace := by
  have left (i : N) : A * single i o 1 * single o i 1 = A * single i i 1 := by
    rw [Matrix.mul_assoc, single_mul_single_same, one_mul]
  have right (i : N) : single o i 1 * (A * single i o 1) = single o o (A i i) := by
    rw [← Matrix.mul_assoc, single_mul_mul_single, one_mul, mul_one]
  simp_rw [left, right]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_single_one, Matrix.mul_one]
  have h := map_sum (singleAddMonoidHom o o) (fun i => A i i) Finset.univ
  exact congrArg (fun B => A - B) h.symm

theorem OMA.solution : type_of% @OMA.S_mo_203506_c2.main := by
  intro K I N _ _ _ _ hn
  obtain ⟨o⟩ := hn
  let C := commutators K (Blocks K I N)
  let T : Blocks K I N →ₗ[K] (I → K) :=
    { toFun := fun A i => (A i).trace
      map_add' := fun A B => funext fun i => trace_add (A i) (B i)
      map_smul' := fun a A => funext fun i => trace_smul a (A i) }
  have sur : Function.Surjective T := by
    intro y
    exact ⟨fun i => single o o (y i), funext fun i => trace_single_eq_same o (y i)⟩
  have ker : C = LinearMap.ker T := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨A, B, rfl⟩
      apply LinearMap.mem_ker.mpr
      funext i
      change Matrix.trace (A i * B i - B i * A i) = 0
      rw [trace_sub, trace_mul_comm, sub_self]
    · intro A hA
      let X (i : N) : Blocks K I N := fun j => A j * single i o 1
      let Y (i : N) : Blocks K I N := fun _ => single o i 1
      have hs : (∑ i, (X i * Y i - Y i * X i)) = A := by
        funext j
        have hz : (A j).trace = 0 := congrFun (LinearMap.mem_ker.mp hA) j
        rw [Finset.sum_apply]
        have h := subtractTrace (A j) o
        rw [hz, single_zero, sub_zero] at h
        exact h
      rw [← hs]
      exact C.sum_mem fun i _ => Submodule.subset_span ⟨X i, Y i, rfl⟩
  let e := (Submodule.quotEquivOfEq _ _ ker).trans (T.quotKerEquivOfSurjective sur)
  refine ⟨⟨e, ?_⟩, e.finrank_eq.trans (Module.finrank_pi K)⟩
  intro A i
  simp only [e, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl
