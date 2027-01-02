import OMAStatements.S_arxiv_1810_13406_c2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open OMA.S_arxiv_1810_13406_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_13406_c2.main := by
  intro P A S H X stop law support stable target
  have mono (r : Nat) (h d : Int) : P r h d ≤ P 0 h d := by
    induction r with
    | zero => exact le_rfl
    | succ r ih =>
      have now := law r h d
      omega
  have vanish (r : Nat) (h d : Int) : A r h d = 0 := by
    let j := h + (r+2 : Int)
    have src := law r h d
    have dst := law r j (d-2)
    rw [show j - (r + 2 : Int) = h by unfold j; omega,
      show d - 2 + 2 = d by omega] at dst
    by_cases hz : A r h d = 0
    · exact hz
    · have s := mono r h d
      have t := mono r j (d-2)
      have bound := support h j d (by omega) (by omega)
      unfold j at bound
      omega
  have collapse (r : Nat) (h d : Int) : P r h d = P 0 h d := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have next := law r h d
      simp only [vanish, Nat.add_zero] at next
      exact next.symm.trans ih
  refine ⟨vanish,collapse,?_⟩
  intro d
  rw [stable,target]
  exact Finset.sum_congr rfl (fun i _ => collapse stop i d)
