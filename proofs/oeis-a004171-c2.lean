import OMAStatements.S_oeis_a004171_c2
import Mathlib.Init

open OMA.S_oeis_a004171_c2

private theorem residue (e : Nat) :
    2^e%3 = if e%2 = 0 then 1 else 2 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Nat.pow_succ]
    split <;> split at ih <;> omega

private theorem double (x : Nat) (h : ¬power x) : ¬power (2*x) := by
  rintro ⟨e,he⟩
  cases e with
  | zero => simp at he; omega
  | succ e =>
    rw [Nat.pow_succ] at he
    exact h ⟨e,by omega⟩

private theorem single (e : Nat) :
    (∃ x : Nat, 0 < x ∧ firstHit x e 1) ↔ 4 ≤ e ∧ e%2 = 0 := by
  have hm := residue e
  constructor
  · rintro ⟨x,hx,hn,he⟩
    change step x = 2^e at he
    unfold step at he
    split at he
    · exact False.elim (hn ⟨e+1,by rw [Nat.pow_succ]; omega⟩)
    · have h₁ : x ≠ 1 := fun h => hn ⟨0,h⟩
      have hl : 4 ≤ e := by
        by_cases h : e ≤ 3
        · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
          omega
        · omega
      exact ⟨hl,by split at hm <;> omega⟩
  · rintro ⟨hl,he⟩
    rw [if_pos he] at hm
    let x := 2^e/3
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) hl
    have h₂ : 2^e%2 = 0 := by
      cases e with
      | zero => omega
      | succ e => rw [Nat.pow_succ]; omega
    have hx : 1 < x := by unfold x; omega
    have ho : x%2 ≠ 0 := by unfold x; omega
    refine ⟨x,by omega,?_,?_⟩
    · rintro ⟨d,hd⟩
      cases d with
      | zero => simp at hd; omega
      | succ d => rw [Nat.pow_succ] at hd; omega
    · change step x = 2^e
      rw [step,if_neg ho]
      unfold x
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a004171_c2.main := by
  intro e t
  induction t with
  | zero => exact single e
  | succ t ih =>
    rw [← ih]
    constructor
    · rintro ⟨x,hx,_,he⟩
      exact ⟨step x,by unfold step; split <;> omega,he⟩
    · rintro ⟨x,hx,h⟩
      have hn : ¬power x := h.1
      refine ⟨2*x,by omega,double x hn,?_⟩
      rw [show step (2*x) = x by unfold step; split <;> omega]
      exact h
