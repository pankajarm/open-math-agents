import OMAStatements.S_mo_314944_c2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

open OMA.S_mo_314944_c2

theorem OMA.solution : type_of% @OMA.S_mo_314944_c2.main := by
  intro G _ S f h n b a
  let F (j : ℕ) : G →+ ℤ := ∑ k ∈ Finset.range (j+1), f k
  have ev (j i : ℕ) : F j (sphere S i) = if i ≤ j then 1 else 0 := by
    simp [F,AddMonoidHom.finsetSum_apply,h,Nat.lt_succ_iff]
  have eqn (j : ℕ) : (∑ k ∈ Finset.range (j+1), f k (comb S n b a)) =
      b + (if j < n then a j else 0) := by
    have d (i : ℕ) : F j (a i • (sphere S i - sphere S (i+1))) =
        if j = i then a j else 0 := by
      rw [map_zsmul,map_sub,ev,ev]
      rcases lt_trichotomy i j with lt|eq|gt
      · simp [lt.le,show i+1 ≤ j by omega,Ne.symm lt.ne]
      · subst i; simp [show ¬ j + 1 ≤ j by omega]
      · simp [not_le.mpr gt,show ¬ i+1 ≤ j by omega,gt.ne]
    change (∑ k ∈ Finset.range (j+1), f k (comb S n b a)) = _
    rw [← AddMonoidHom.finsetSum_apply]
    change F j (comb S n b a) = _
    unfold comb
    rw [map_add,map_zsmul,ev,map_sum]
    simp only [d]
    simp
  have e := eqn n
  simp only [lt_self_iff_false, if_false, add_zero] at e
  have l (j : ℕ) (hj : j < n) := (eqn j).trans (by rw [if_pos hj] : _ = b + a j)
  refine ⟨e,l,?_⟩
  intro z
  have hb : b = 0 := by simpa [z] using e.symm
  refine ⟨hb,?_⟩
  intro j hj
  have u := (l j hj).symm
  rw [z,hb] at u
  simpa using u
