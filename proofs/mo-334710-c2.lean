import OMAStatements.S_mo_334710_c2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_334710_c2 Finset

private theorem parity_sq (a : Int) : a^2 % 4 = a % 2 := by
  have ha : a = 2*(a/2) ∨ a = 2*(a/2)+1 := by omega
  rcases ha with h | h
  · have hs : a^2 = 4*((a/2)^2) := by
      calc
        _ = (2*(a/2))^2 := congrArg (fun z : Int => z^2) h
        _ = _ := by ring
    omega
  · have hs : a^2 = 4*((a/2)^2 + a/2)+1 := by
      calc
        _ = (2*(a/2)+1)^2 := congrArg (fun z : Int => z^2) h
        _ = _ := by ring
    omega

private theorem attainable (m : Nat) :
    (∃ a b : Int, disc a b = -(m:Int)) ↔ m % 4 = 0 ∨ m % 4 = 3 := by
  unfold disc
  constructor
  · rintro ⟨a,b,he⟩
    have := parity_sq a
    omega
  · rintro (h | h)
    · exact ⟨0,(m:Int)/4,by norm_num; omega⟩
    · exact ⟨1,((m:Int)+1)/4,by norm_num; omega⟩

private def values (N : Nat) :=
  (range (N+1)).filter (fun m => 0 < m ∧ (m % 4 = 0 ∨ m % 4 = 3))

private theorem count (N : Nat) : (values N).card = N/4 + (N+1)/4 := by
  induction N with
  | zero => decide
  | succ n ih =>
    have hf : n+1 ∉ values n := by simp [values]
    unfold values at *
    rw [range_add_one,filter_insert]
    split
    · rw [card_insert_of_notMem hf]
      omega
    · omega

theorem OMA.solution : type_of% @OMA.S_mo_334710_c2.main := by
  refine ⟨?_,?_,?_⟩
  · intro a b c d
    unfold disc
    constructor
    · intro he
      have ha := parity_sq a
      have hc := parity_sq c
      have hk : c = a+2*((c-a)/2) := by omega
      let k := (c-a)/2
      have h : c = a+2*k := hk
      rw [h] at he
      exact ⟨k,h,by linarith⟩
    · rintro ⟨k,rfl,rfl⟩
      ring
  · intro a b h z he
    unfold disc at h
    nlinarith [sq_nonneg (2*z+a)]
  · intro N
    refine ⟨values N,?_,count N⟩
    intro m
    rw [attainable]
    simp only [values,mem_filter,mem_range]
    omega
