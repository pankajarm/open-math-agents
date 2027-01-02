import OMAStatements.S_mo_473687_c2
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_473687_c2

theorem OMA.solution : type_of% @OMA.S_mo_473687_c2.main := by
  intro G _ _
  have len (x y : Obj G) : (tensor x y).length = x.length * y.length := by
    simp [tensor]
  have z (x y : Obj G) : tensor x y = [] ↔ x = [] ∨ y = [] := by
    rw [← List.length_eq_zero_iff, len, Nat.mul_eq_zero]
    simp
  have zthick : Thick (fun x : Obj G => x = []) := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ y h rfl
      exact List.length_eq_zero_iff.mp h.length_eq.symm
    · intro x y
      simp
    · rintro _ n rfl
      rfl
    · intro r s t hs ht
      simp at hs ht
      simp [hs.2,ht.2,shift]
    · rintro _ y rfl
      simp [z]
  have classif (I : Obj G → Prop) :
      Thick I ↔ (∀ x, I x ↔ x = []) ∨ (∀ x, I x) := by
    constructor
    · intro h
      by_cases hunit : I [(1,0)]
      · right
        intro y
        have hy := (h.2.2.2.2.2 [(1,0)] y hunit).1
        simpa [tensor] using hy
      · left
        rintro (_|⟨⟨g,n⟩,x⟩)
        · exact iff_of_true h.1 rfl
        · constructor
          · intro hi
            have hh := ((h.2.2.1 [(g,n)] x).mp hi).1
            have hx := (h.2.2.2.2.2 _ [(g⁻¹,-n)] hh).1
            exact False.elim (hunit (by simpa [tensor,show n + -n = 0 by omega] using hx))
          · simp
    · rintro (hz|ha)
      · have hi : I = fun x => x = [] := funext fun x => propext (hz x)
        rw [hi]
        exact zthick
      · simp [Thick,ha]
  have prime (I : Obj G → Prop) : PrimePoint I ↔ ∀ x, I x ↔ x = [] := by
    constructor
    · rintro ⟨ht,hn,_⟩
      exact ((classif _).mp ht).resolve_right (fun h => hn (h _))
    · intro hi
      refine ⟨(classif _).mpr (.inl hi), ?_, ?_⟩
      · simp [hi]
      · intro x y
        simp only [hi,z,imp_self]
  refine ⟨len,classif,prime,(fun x => x = []),(prime _).mpr (fun _ => Iff.rfl),?_⟩
  intro I hi
  exact funext fun x => propext ((prime I).mp hi x)
