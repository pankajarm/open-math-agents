import OMAStatements.S_mo_432449_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_432449_c2

namespace ConditionalRows

private theorem factor {Z X : Type} [Fintype Z] [DecidableEq X]
    (π : Z → X) (w : Z → ℝ) (K : Z → Z → ℝ) (hK : Version π w K) (z a : Z) :
    mass π w (π z) * K z a = atom π w (π z) a := by
  rw [← hK.2.2 (π z) a, mass, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro t _
  by_cases he : π z = π t
  · rw [hK.2.1 z t he]
  · simp [atom, Ne.symm he]

private theorem replaceRow {Z X : Type} [Fintype Z] [DecidableEq X]
    (π : Z → X) (w : Z → ℝ) (K : Z → Z → ℝ) (hK : Version π w K)
    (x : X) (hx : mass π w x = 0) (p : Z → ℝ) (hp : Law p) :
    Version π w (change π K x p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    unfold change
    split
    · exact hp
    · exact hK.1 z
  · intro z t h
    simp only [change, h, hK.2.1 z t h]
  · intro y a
    by_cases hy : y = x
    · subst y
      calc
        _ = ∑ z, atom π w x z * p a := by
          refine Finset.sum_congr rfl ?_
          intro z _
          by_cases hz : π z = x <;> simp [atom, change, hz]
        _ = 0 := by rw [← Finset.sum_mul, ← mass, hx, zero_mul]
        _ = atom π w x a := by
          by_cases ha : π a = x
          · have hf := factor π w K hK a a
            rw [ha, hx, zero_mul] at hf
            exact hf
          · simp [atom, ha]
    · rw [← hK.2.2 y a]
      refine Finset.sum_congr rfl ?_
      intro z _
      by_cases hz : π z = y
      · simp [change, hz, hy]
      · simp [atom, hz]

end ConditionalRows

open ConditionalRows

theorem OMA.solution : type_of% @OMA.S_mo_432449_c2.main := by
  constructor
  · intro Z X _ _ π w K _ hK
    refine ⟨?_, replaceRow π w K hK⟩
    intro z hz a
    rw [eq_div_iff hz.ne', mul_comm]
    exact factor π w K hK z a
  · let w : Bool → ℝ := fun a => if a then 1 else 0
    let K : Bool → Bool → ℝ := fun z a => if z = a then 1 else 0
    have hw : Law w := by
      constructor
      · intro a
        cases a <;> simp [w]
      · simp [w]
    have hK : Version id w K := by
      refine ⟨?_, fun z t h => congrArg K h, ?_⟩
      · intro z
        constructor
        · intro a
          cases z <;> cases a <;> simp [K]
        · cases z <;> simp [K]
      · intro x a
        cases x <;> cases a <;> simp [K, atom, w]
    have h0 : mass id w false = 0 := by simp [mass, atom, w]
    refine ⟨w, K, change id K false w, hw, hK, replaceRow id w K hK false h0 w hw,
      h0, ?_, ?_⟩
    · intro z hz
      cases z <;> simp [change, w] at *
    · simp [change, w, K]
