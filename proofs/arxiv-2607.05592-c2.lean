import OMAStatements.S_arxiv_2607_05592_c2
import Mathlib.Logic.ExistsUnique
import Mathlib.Data.Nat.Basic

open OMA.S_arxiv_2607_05592_c2

private theorem flipstep {x y : Bool} (e : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

private theorem reduced (n : Nat) : Same n 0 ∨ Same n 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact Or.inl (.refl _)
    | 1 => exact Or.inr (.refl _)
    | k+2 =>
      rcases ih k (by omega) with e|e
      · exact Or.inl (.trans (.cancel k) e)
      · exact Or.inr (.trans (.cancel k) e)

private theorem lastColor (b : Bool) {m n : Nat} (h : Same m n) :
    alt b m = alt b n := by
  induction h with
  | refl => rfl
  | cancel k => simp [alt]
  | sym _ ih => exact ih.symm
  | trans _ _ h g => exact h.trans g

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_05592_c2.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n w
    constructor
    · intro h
      refine ⟨w 0, ?_, fun b e => (e 0 (by omega)).symm⟩
      intro j hj
      induction j with
      | zero => rfl
      | succ i ih =>
        rw [flipstep (h i (by omega)),ih (by omega),alt]
    · rintro ⟨b,e,_⟩ j hj
      rw [e _ (by omega),e _ (by omega),alt]
      cases alt b j <;> decide
  · intro b j
    induction j with
    | zero => rfl
    | succ j ih => simp only [alt,ih]
  · intro n w h i hi
    constructor
    · intro s
      cases i with
      | zero => exact Or.inl rfl
      | succ j =>
        by_cases e : j = n
        · exact Or.inr (by omega)
        exfalso
        apply s j (by omega)
        simp only [face,show ¬ j+1 < j+1 by omega,if_false,Nat.lt_succ_self,if_true]
        rw [flipstep (h (j+1) (by omega)),flipstep (h j (by omega)),Bool.not_not]
    · rintro (rfl|rfl) j hj
      · simpa [face] using h (j+1) (by omega)
      · simpa [face,show j+1 < n+1 by omega,show j < n+1 by omega] using h j (by omega)
  · intro b c
    by_cases e : c = b
    · exact ⟨0,e.symm⟩
    · exact ⟨1,(flipstep e).symm⟩
  · intro b m n
    refine ⟨lastColor b, ?_⟩
    intro e
    rcases reduced m with u|u <;> rcases reduced n with v|v
    · exact .trans u (.sym v)
    · have z := (lastColor b u).symm.trans (e.trans (lastColor b v))
      cases b <;> contradiction
    · have z := (lastColor b u).symm.trans (e.trans (lastColor b v))
      cases b <;> contradiction
    · exact .trans u (.sym v)
