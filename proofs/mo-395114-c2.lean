import OMAStatements.S_mo_395114_c2
import Mathlib.Init

open OMA.S_mo_395114_c2

private def color (S : Seq → Seq) (x : Seq) :=
  ∃ a b, sync (S x) x a b ∧ a % 2 = b % 2

private theorem parity (S : Seq → Seq) (x : Seq) (hx : inc x)
    (a b : Nat) (h : sync (S x) x a b) :
    color S x ↔ a % 2 = b % 2 := by
  constructor
  · rintro ⟨c,d,t,p⟩
    have eq : x (c+b) = x (a+d) := by
      rw [← h c, ← t a, Nat.add_comm c a]
    have z : c+b = a+d := by
      rcases Nat.lt_trichotomy (c+b) (a+d) with l | e | l
      · have ll := hx _ _ l
        omega
      · exact e
      · have ll := hx _ _ l
        omega
    omega
  · exact fun p => ⟨a,b,h,p⟩

theorem OMA.solution : type_of% @OMA.S_mo_395114_c2.main := by
  intro S rep same
  refine ⟨color S, ?_⟩
  intro x hx k
  have sub : below k x (omitAt x k) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j lt
      unfold omitAt
      split <;> split <;> apply hx <;> omega
    · intro i l
      simp [omitAt,l]
    · intro i
      unfold omitAt
      split
      · exact ⟨i,rfl⟩
      · exact ⟨i+1,rfl⟩
  have ag : agree x (omitAt x k) := by
    refine ⟨k+1,k,?_⟩
    intro i
    rw [omitAt, if_neg (by omega), Nat.add_assoc]
  obtain ⟨a,b,t⟩ := rep x hx
  have s : sync (S (omitAt x k)) (omitAt x k) (k+1+a) (k+b) := by
    intro i
    rw [← same x _ hx sub.1 ag, ← Nat.add_assoc, t (i+(k+1)),
      omitAt, if_neg (by omega)]
    congr 1
    omega
  have flip : color S (omitAt x k) ↔ ¬ color S x := by
    rw [parity _ _ sub.1 _ _ s, parity _ _ hx _ _ t]
    omega
  have refl : below k x x := ⟨hx,fun _ _ => rfl, fun i => ⟨i,rfl⟩⟩
  refine ⟨⟨flip,sub⟩, ?_⟩
  by_cases h : color S x
  · exact ⟨⟨x,refl,h⟩,⟨_,sub,fun y => flip.mp y h⟩⟩
  · exact ⟨⟨_,sub,flip.mpr h⟩,⟨x,refl,h⟩⟩
