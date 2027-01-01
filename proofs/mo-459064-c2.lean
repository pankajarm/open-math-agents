import OMAStatements.S_mo_459064_c2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic

open OMA.S_mo_459064_c2

theorem OMA.solution : type_of% @OMA.S_mo_459064_c2.main := by
  intro Ω _ e a walk ha hw B
  have localFlip (x y : Q) : cross (flip x) (flip y) = -cross x y := by
    rcases x with ⟨u,v⟩
    rcases y with ⟨w,z⟩
    cases u <;> cases v <;> cases w <;> cases z <;> decide
  have allFlip (x : Q) (L : List Q) : braid (flip x) (L.map flip) = -braid x L := by
    induction L generalizing x with
    | nil => simp [braid]
    | cons y L ih =>
      rw [List.map_cons,braid,braid,localFlip,ih]
      omega
  have inv (i : Ω) : B (e i) = -B i := by
    dsimp [B]
    rw [ha,hw,allFlip]
  constructor
  · intro z
    apply Fintype.sum_equiv e
    intro i
    rw [inv]
    simp
  · have h := e.sum_comp B
    simp only [inv,Finset.sum_neg_distrib] at h
    omega
