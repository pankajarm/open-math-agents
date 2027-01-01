import OMAStatements.S_mo_404382_c2
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Ring.Int.Defs

open OMA.S_mo_404382_c2

theorem OMA.solution : type_of% @OMA.S_mo_404382_c2.main := by
  refine ⟨?_, ?_, ?_, ⟨AddEquiv.prodComm, fun _ _ => rfl⟩⟩
  · rintro ⟨x,y⟩
    simp [A,B]
    all_goals omega
  · let f : L →+ L := {
      toFun := fun x => (2*x.1,x.2)
      map_zero' := by simp
      map_add' := by intros; simp [mul_add] }
    refine ⟨f, ?_, ?_, ?_⟩
    · rintro ⟨x,y⟩ ⟨u,v⟩ eq
      simp [f] at eq
      exact Prod.ext (by dsimp; omega) eq.2
    · rintro ⟨x,y⟩
      simp [A,B,f]
      all_goals omega
    · rintro ⟨x,y⟩
      constructor
      · rintro ⟨⟨a,b⟩,h⟩
        exact ⟨a, (congrArg Prod.fst h).symm⟩
      · rintro ⟨a,h⟩
        exact ⟨(a,y),Prod.ext h.symm rfl⟩
  · rintro ⟨e,he⟩
    obtain ⟨x,hx⟩ := e.surjective (1,0)
    let y : L := (-x.2,x.1)
    have twice : A x = y+y := by
      simp [A,y,two_mul]
      all_goals omega
    have test := he x
    rw [twice, map_add, hx] at test
    have h : (e y).2 + (e y).2 = 1 := congrArg Prod.snd test
    omega
