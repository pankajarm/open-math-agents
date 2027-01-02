import OMAStatements.S_mo_102831_c2
import Mathlib.Algebra.Field.Defs
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_102831_c2

theorem OMA.solution : type_of% @OMA.S_mo_102831_c2.main := by
  intro K _ n d hd C
  let o : Fin d := ⟨0,hd⟩
  constructor
  · rintro ⟨⟨A,hA⟩,⟨B,hB⟩⟩
    let c := fun k => B k o k o
    have diag : ∀ k i, A k i i = c k := by
      intro k i
      have e := (hA k o i k o i).symm.trans (hB k o i k o i)
      simpa [c] using e
    have eq : C = traces c := by
      funext k m i l r j
      by_cases h : i = j
      · subst j
        simp [traces,hA,diag]
      · simp [traces,hB,h]
    refine ⟨c,eq,?_⟩
    intro b hb
    funext k
    have e := congrArg (fun T : Coeff K n d => T k o o k o o) (hb.symm.trans eq)
    simpa [traces] using e
  · rintro ⟨c,rfl,_⟩
    constructor
    · refine ⟨fun k i j => if i = j then c k else 0,?_⟩
      intro k m i l r j
      by_cases h : i = j <;> simp [traces,h]
    · refine ⟨fun k m l r => if k = l ∧ m = r then c k else 0,?_⟩
      intro k m i l r j
      by_cases h : i = j <;> simp [traces,h]
