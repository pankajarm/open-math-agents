import OMAStatements.S_arxiv_2307_03037_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2307_03037_c2

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_03037_c2.main := by
  intro K _ x y z w
  constructor
  · intro inv
    let A : Block K := ⟨1,0,0,0⟩
    let B : Block K := ⟨0,1,0,0⟩
    let C : Block K := ⟨0,0,1,0⟩
    let U : Block K := ⟨1,1,0,1⟩
    let V : Block K := ⟨1,-1,0,1⟩
    let L : Block K := ⟨1,0,1,1⟩
    let M : Block K := ⟨1,0,-1,1⟩
    let S : Block K := ⟨0,1,1,0⟩
    have hy := inv U V (by simp [U,V,prod,eye]) (by simp [U,V,prod,eye]) A B C
    have hz := inv L M (by simp [L,M,prod,eye]) (by simp [L,M,prod,eye]) A B C
    have hw := inv S S (by simp [S,prod,eye]) (by simp [S,prod,eye]) A B C
    simp [act, prod, form, minor, U, V, L, M, S, A, B, C] at hy hz hw
    refine ⟨?_, ?_, ?_⟩
    · exact hy
    · exact hz
    · linear_combination -hw
  · rintro ⟨rfl, rfl, rfl⟩ P Q _ qp A B C
    let tr := fun U : Block K => U.a + U.d
    have assoc (U V W : Block K) : prod (prod U V) W = prod U (prod V W) := by
      simp only [prod, Block.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    have neutral (U : Block K) : prod eye U = U := by simp [prod, eye]
    have distrib (U V : Block K) :
        prod (act P Q U) (act P Q V) = act P Q (prod U V) := by
      unfold act
      rw [← assoc _ (prod P V) Q, assoc (prod P U) Q (prod P V),
        ← assoc Q P V, qp, neutral, assoc P U V]
    have cyclic (U V : Block K) : tr (prod U V) = tr (prod V U) := by
      dsimp [tr, prod]
      ring
    have invariant (U : Block K) : tr (act P Q U) = tr U := by
      unfold act
      rw [cyclic, ← assoc, qp, neutral]
    have formula (U V W : Block K) : form x 0 0 (-x) U V W =
        x * (tr (prod (prod U V) W) - tr (prod (prod U W) V)) := by
      dsimp [form, minor, tr, prod]
      ring
    rw [formula, formula, distrib, distrib, distrib, distrib, invariant, invariant]
