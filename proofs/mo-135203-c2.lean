import OMAStatements.S_mo_135203_c2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_135203_c2 Finset

private def flux (x y : H) : ℤ :=
  -(x 2 + y 2) * ((y 0 - x 0) + (y 1 - x 1)) -
    (x 3 + y 3) * ((y 0 - x 0) + (y 1 - x 1) + (y 2 - x 2))

private lemma faceFlux (x : H) (u v : Fin 4) (lt : u < v) :
    around flux x u v = if ¬(u = 0 ∧ v = 1) then 2 else 0 := by
  fin_cases u <;> fin_cases v <;> first | (exfalso; revert lt; decide) | (simp +decide [around,flux,step]) <;> ring

private lemma edgeBound (x : H) (k : Fin 4) (E : ℤ) (h : 0 ≤ E)
    (u : |x 2| ≤ E) (v : |x 3| ≤ E) : |flux x (step k x)| ≤ 4*E := by
  rw [abs_le] at u v ⊢
  fin_cases k <;> simp +decide [flux, step] <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_135203_c2.main := by
  intro T B _ _ base i j a b E orient edges cancel pos levels
  have skew (x y) : flux x y = -flux y x := by unfold flux; ring
  have sum := cancel flux skew
  have bd (e : B) : flux (a e) (b e) ≤ 4*E := by
    obtain ⟨u,v,s,t⟩ := levels e
    obtain ⟨k,hk|hk⟩ := edges e
    · rw [hk]
      exact (abs_le.mp (edgeBound _ k E pos u s)).2
    · rw [skew,hk]
      exact neg_le.mp (abs_le.mp (edgeBound _ k E pos v t)).1
  have tot := Finset.sum_le_sum (s := univ) (fun e _ => bd e)
  rw [← sum] at tot
  simp_rw [fun t => faceFlux (base t) (i t) (j t) (orient t)] at tot
  rw [← Finset.sum_filter, Finset.sum_const, Finset.sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul] at tot
  linarith
