import OMAStatements.S_mo_123478_c2
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Int

open OMA.S_mo_123478_c2

private theorem test (a b c t : Int) :
    plane a b c t ≤ t^3 ↔ 0 ≤ (t-a)*(t-b)*(t-c) := by
  have eq : t^3 - plane a b c t = (t-a)*(t-b)*(t-c) := by
    unfold plane
    ring
  rw [← eq, sub_nonneg]

private theorem triangles (n a b c : Nat) :
    lower n a b c ↔ a = 0 ∧ 1 ≤ b ∧ b ≤ n+1 ∧ c = b+1 := by
  constructor
  · rintro ⟨hab,hbc,hc,h⟩
    have ha : a = 0 := by
      by_cases hz : a = 0
      · exact hz
      · have he := (test ..).mp (h 0 (by omega))
        have h1 : (0: Int) - a < 0 := by omega
        have h2 : (0: Int) - b < 0 := by omega
        have h3 : (0: Int) - c < 0 := by omega
        exact False.elim (not_lt_of_ge he
          (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h1 h2) h3))
    have he := (test ..).mp (h (b+1) (by omega))
    by_cases hc' : c = b+1
    · exact ⟨ha,by omega,by omega,hc'⟩
    · have h1 : 0 < ((b+1 : Nat) : Int) - a := by omega
      have h2 : 0 < ((b+1 : Nat) : Int) - b := by omega
      have h3 : ((b+1 : Nat) : Int) - c < 0 := by omega
      exact False.elim (not_lt_of_ge he
        (mul_neg_of_pos_of_neg (mul_pos h1 h2) h3))
  · rintro ⟨rfl,hb,hb',rfl⟩
    refine ⟨by omega,by omega,by omega,?_⟩
    intro t ht
    rw [test, mul_assoc]
    apply mul_nonneg (by omega)
    by_cases h : t ≤ b
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)

private theorem edges (n x y : Nat) :
    edge n x y ↔ x < y ∧ y ≤ n+2 ∧ (x=0 ∨ y=x+1) := by
  constructor
  · rintro ⟨a,b,c,hl,he⟩
    rw [triangles] at hl
    omega
  · rintro ⟨hxy,hy,h⟩
    by_cases hx : x = 0
    · by_cases last : y = n+2
      · exact ⟨0,n+1,n+2,(triangles ..).mpr (by omega), by omega⟩
      · exact ⟨0,y,y+1,(triangles ..).mpr (by omega), by omega⟩
    · exact ⟨0,x,y,(triangles ..).mpr (by omega), by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_123478_c2.main := by
  intro n
  refine ⟨triangles n, edges n, ?_, ?_, ?_⟩
  · intro x y h
    rw [edges] at h
    unfold encode
    split <;> omega
  · intro i hi hi'
    by_cases h : i ≤ n+2
    · exact ⟨0,i,(edges ..).mpr (by omega),by simp [encode]⟩
    · refine ⟨i-(n+2),i-(n+2)+1,(edges ..).mpr (by omega),?_⟩
      unfold encode
      split <;> omega
  · intro x y u v h k e
    rw [edges] at h k
    unfold encode at e
    split at e <;> split at e <;> omega
