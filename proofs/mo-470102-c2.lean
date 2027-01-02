import OMAStatements.S_mo_470102_c2
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Basic

open OMA.S_mo_470102_c2

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_470102_c2.main := by
  have bounds (s : Pairs) : 2 * rankS s ≤ twiceCentral s ∧
      twiceCentral s ≤ 4*(rankS s)^2 + 2*rankS s ∧
      (twiceCentral s = 2*rankS s ↔ regular s) := by
    induction s with
    | nil => simp [twiceCentral,rankS,regular]
    | cons z s ih =>
      obtain ⟨b,r⟩ := z
      obtain ⟨lo,hi,eq⟩ := ih
      have e : b ≤ b^2 := by
        cases b with
        | zero => simp
        | succ b => nlinarith
      simp only [twiceCentral,rankS]
      have hbr := Nat.zero_le (b*r)
      have hrr := Nat.zero_le (r^2)
      refine ⟨by nlinarith only [e,lo,hbr,hrr], ?_, ?_⟩
      · nlinarith only [hi,e,hbr,Nat.zero_le b,Nat.zero_le (b*rankS s),
          Nat.zero_le (r*rankS s)]
      · have reg : regular ((b,r)::s) ↔ (r = 0 ∧ b ≤ 1) ∧ regular s := by
          simp [regular]
        rw [reg, ← eq]
        constructor
        · intro h
          have hr : r = 0 := by
            by_contra hr
            have hp : 0 < r^2 := pow_pos (Nat.pos_of_ne_zero hr) _
            nlinarith only [e,lo,hbr,hp,h]
          subst r
          have hb : b ≤ 1 := by
            by_contra hb
            have ht : 2 ≤ b := by omega
            nlinarith only [ht,lo,h]
          exact ⟨⟨rfl,hb⟩,by nlinarith only [e,lo,h]⟩
        · rintro ⟨⟨rfl,hb⟩,ht⟩
          rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;> simp [ht]
          omega
  have closed (n p : ℕ) :
      twiceCentral [(0,n)] = 4*p + 2*rankS [(0,n)] ↔ p = n^2 := by
    simp only [twiceCentral,rankS]
    constructor <;> intro h <;> nlinarith
  refine ⟨?_,closed,fun p => closed 3 p⟩
  intro s p hp
  obtain ⟨_,hi,eq⟩ := bounds s
  have he : p = 0 ↔ regular s := by rw [← eq]; omega
  refine ⟨by omega,he,?_⟩
  intro h nz supp
  have test (j : ℤ) : passes h j ↔ j = (p : ℤ) := by
    constructor
    · intro good
      by_contra hj
      have hm := good ((p:ℤ)-j) (by omega)
      exact nz (by simpa using hm)
    · intro hj i hi
      exact supp _ (by omega)
  exact ⟨test,by rw [test,← he]; omega⟩
