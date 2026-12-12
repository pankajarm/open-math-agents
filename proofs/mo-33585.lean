import OMAStatements.S_mo_33585
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_33585

theorem unroll_exists {k : Type*} [Field k] {O : Type*} {H : O → O → Type*}
    [∀ a b, AddCommGroup (H a b)] [∀ a b, Module k (H a b)] (T : Ops k O H)
    (A : Graded T (ZMod 2) id) : ∃ B : Graded T ℤ (fun n => (n : ZMod 2)),
    ∀ a b n, B.piece a b n = A.piece a b (n : ZMod 2) := by
  refine ⟨{ piece := fun a b n => A.piece a b (n : ZMod 2),
            unit_mem := ?_, mul_mem := ?_, d_mem := ?_, leib := ?_ }, fun _ _ _ => rfl⟩
  · intro a
    simpa using A.unit_mem a
  · intro a b c i j y x hy hx
    simpa [Int.cast_add] using A.mul_mem hy hx
  · intro a b i x hx
    simpa [Int.cast_add] using A.d_mem hx
  · intro a b c i y x hy
    simpa using A.leib x hy

end OMA.S_mo_33585

theorem OMA.solution : type_of% @OMA.S_mo_33585.main := by
  intro k _ O H _ _ T A
  exact OMA.S_mo_33585.unroll_exists T A
