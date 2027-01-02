import OMAStatements.S_mo_233424_c2
import Mathlib.Init

open OMA.S_mo_233424_c2

private theorem dropAdj (w : Bool) (x s : Term) (h : sizeOf s ≤ sizeOf x) :
    member w x s ↔ base w x s := by
  induction s with
  | adj s y ih _ =>
    have step : sizeOf s < sizeOf (Term.adj s y) := by simp <;> omega
    have step' : sizeOf y < sizeOf (Term.adj s y) := by simp <;> omega
    have ne : x ≠ y := by intro hx; subst x; omega
    rw [member, base, ih (by omega), or_iff_left ne]
  | _ => rfl

private theorem baseTag (w : Bool) (x s : Term) (h : tag s = tag x) :
    base w x s ↔ (tag x).getD w = true := by
  induction s with
  | adj s _ ih _ => exact ih h
  | empty => simp [base, ← h, tag]
  | universal => simp [base, ← h, tag]
  | positive => rfl
  | russell => simp [base, ← h, tag]

theorem OMA.solution : type_of% @OMA.S_mo_233424_c2.main := by
  refine ⟨fun _ _ => ⟨id, trivial⟩, fun _ _ _ _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro w x y
    constructor
    · intro h
      have hx : member w x (.adj .empty x) := Or.inr rfl
      have hy := h _ hx
      exact (Or.resolve_left hy (fun e => e)).symm
    · intro h
      subst y
      exact fun _ => id
  · intro x
    have self (w : Bool) : member w x x ↔ (tag x).getD w = true :=
      (dropAdj w x x (Nat.le_refl _)).trans (baseTag w x x rfl)
    simp only [Valid, self]
    cases ht : tag x with
    | none => simp [member, base, ht]
    | some b => cases b <;> simp [member, base, ht]
  · intro P all bad
    obtain ⟨x, hx⟩ := bad false
    exact hx (all x false)
  · intro h
    exact Bool.false_ne_true (h false)
  · intro h
    exact h true rfl
