import OMAStatements.S_arxiv_1906_02623_c2
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.ExistsUnique

open OMA.S_arxiv_1906_02623_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_02623_c2.main := by
  intro N w _
  let top : Shape N := (fun _ => 0, univ)
  have fixed (p : Shape N) (h : valid w p) : p = top := by
    obtain ⟨_,low,_,size,rise⟩ := h
    have all : p.2 = univ := p.2.eq_univ_of_card (by simpa using size)
    refine Prod.ext ?_ all
    funext i
    change p.1 i = 0
    induction i using Fin.induction with
    | zero => exact Nat.eq_zero_of_le_zero (low 0)
    | succ j ih =>
      have hj : j ∈ p.2 := by rw [all]; exact mem_univ _
      exact (rise j hj).trans ih
  constructor
  · constructor
    · rintro ⟨p,h,_⟩
      rw [fixed p h] at h
      exact fun i j lt => h.2.2.1 i j lt rfl
    · intro h
      refine ⟨top,?_,fixed⟩
      refine ⟨fun _ _ _ => le_rfl, fun _ => Nat.zero_le _,fun _ _ lt _ => h lt,?_,?_⟩
      · simp [top]
      · intro i _
        rfl
  · intro p h
    rw [fixed p h]
    have d (i) : diag top i = i.val := Nat.sub_zero _
    refine ⟨?_,?_,?_⟩
    · intro i
      rw [d]
      exact ⟨fun a => Fin.ext a,fun a => by rw [a]; rfl⟩
    · intro i
      induction i using Fin.induction with
      | zero => intro _; rfl
      | succ j _ =>
        intro bad
        exact False.elim (bad ⟨j,mem_univ _,rfl⟩)
    · intro i j h
      rw [d,d]
      omega
