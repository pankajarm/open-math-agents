import OMAStatements.S_arxiv_2506_15427_c2
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2506_15427_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_15427_c2.main := by
  intro J _ size
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have powers (D r : Nat) : contributes J D r ↔ ∃ k, D = (Fintype.card J+1)*k + 2*r := by
    constructor
    · rintro ⟨f,l,h,eq⟩
      obtain ⟨j⟩ := ne
      have ef : f = fun _ => f j := by
        funext i
        exact Nat.add_right_cancel ((h i).trans (h j).symm)
      refine ⟨f j,?_⟩
      rw [eq,← h j]
      have total : (∑ i, f i) = Fintype.card J * f j := by
        calc
          _ = ∑ _ : J, f j := sum_congr rfl (fun i _ => congrFun ef i)
          _ = _ := by simp
      rw [total]
      ring
    · rintro ⟨k,rfl⟩
      refine ⟨fun _ => k,k+r,fun _ => rfl,?_⟩
      simp
      ring
  refine ⟨?_,powers,?_⟩
  · intro x
    obtain ⟨j,_,hj⟩ := exists_min_image univ x univ_nonempty
    have low (i) : x j ≤ x i := hj i (mem_univ _)
    refine ⟨(x j,fun i => x i-x j),⟨fun i => ?_,j,Nat.sub_self _⟩,?_⟩
    · exact (Nat.add_sub_of_le (low i)).symm
    · rintro ⟨m,y⟩ ⟨eq,⟨k,hk⟩⟩
      change ∀ i, x i = m + y i at eq
      change y k = 0 at hk
      have hm : m = x j := by
        have a := eq k
        have b := eq j
        have c := low k
        omega
      apply Prod.ext hm
      funext i
      change y i = x i - x j
      rw [eq i,hm]
      omega
  · intro D
    rw [powers]
    simp [dvd_def]
