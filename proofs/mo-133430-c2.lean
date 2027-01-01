import OMAStatements.S_mo_133430_c2
import Mathlib.Init

open OMA.S_mo_133430_c2

private theorem atCell (a r c : Nat) (hc : c < a) :
    snake a (c+a*r) = (r,bend a r c) := by
  unfold snake
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hc,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]

private theorem self (a r c : Nat) (hc : c < a) :
    bend a r (bend a r c) = c := by
  unfold bend
  split <;> omega

private theorem unit (a i : Nat) (ha : 0 < a) :
    distance (snake a i) (snake a (i+1)) = 1 := by
  have go (r c : Nat) (hc : c < a) :
      distance (snake a (c+a*r)) (snake a (c+a*r+1)) = 1 := by
    rw [atCell a r c hc]
    by_cases h : c+1 < a
    · rw [show c+a*r+1 = c+1+a*r by omega,atCell a r (c+1) h]
      simp only [distance,bend]
      split <;> omega
    · rw [show c+a*r+1 = 0+a*(r+1) by rw [Nat.mul_succ]; omega,atCell a _ 0 ha]
      simp only [distance,bend]
      split <;> split <;> omega
  have h := go (i/a) (i%a) (Nat.mod_lt _ ha)
  rw [Nat.mod_add_div] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_133430_c2.main := by
  intro a ha
  have inv (i : Nat) : bend a (snake a i).1 (snake a i).2 + a*(snake a i).1 = i := by
    simp only [snake,self _ _ _ (Nat.mod_lt i ha),Nat.mod_add_div]
  have length (n : Nat) : cost (snake a) n = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [cost,ih,unit a n ha]
  refine ⟨⟨?_,?_,?_⟩,length _,?_⟩
  · intro i hi
    have he := (Nat.div_lt_iff_lt_mul ha).mpr hi
    have hc := Nat.mod_lt i ha
    simp only [snake,bend]
    split <;> omega
  · intro i j _ _ he
    have hi := inv i
    rw [he,inv] at hi
    exact hi.symm
  · intro r c hr hc
    have ht : bend a r c < a := by unfold bend; split <;> omega
    refine ⟨bend a r c + a*r,?_,?_⟩
    · have hm := Nat.mul_le_mul_left a (show r+1 ≤ a by omega)
      rw [Nat.mul_succ] at hm
      omega
    · rw [atCell _ _ _ ht,self a r c hc]
  · intro f hf
    have bound (n : Nat) (hn : n < a*a) : n ≤ cost f n := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have hi := ih (by omega)
        have hne : f n ≠ f (n+1) := fun h => (Nat.ne_of_lt (Nat.lt_succ_self n))
          (hf.2.1 n (n+1) (by omega) hn h)
        have hl : 1 ≤ distance (f n) (f (n+1)) := by
          apply Nat.le_of_not_gt
          intro h
          unfold distance at h
          exact hne (Prod.ext (by omega) (by omega))
        rw [cost]
        omega
    exact bound _ (Nat.sub_lt (Nat.mul_pos ha ha) (by decide))
