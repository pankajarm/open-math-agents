import OMAStatements.S_mo_330115_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_330115_c2

theorem OMA.solution : type_of% @OMA.S_mo_330115_c2.main := by
  intro F _
  have necessary {n : Int} {c d : Int → F} {a b : F} (h : lifts n c d a b)
      (i : Int) (l : -n < i) (r : i < 0) : a*c i = b*d i := by
    obtain ⟨p,q,⟨N,hp⟩,⟨M,hq⟩,eq⟩ := h
    have e := eq i
    rw [hp i (Or.inl r), hq _ (Or.inl (by omega)), add_zero, zero_add] at e
    exact e
  constructor
  · rintro n c d a b hn ⟨N,hc⟩ ⟨M,hd⟩
    refine ⟨necessary, ?_⟩
    intro gap
    let p := fun i : Int => if i < 0 then 0 else b*d i - a*c i
    let q := fun i : Int => if i < 0 then 0 else a*c (-n-i) - b*d (-n-i)
    refine ⟨p,q,⟨max N M,?_⟩,⟨max N M,?_⟩,?_⟩
    · rintro i (h|h)
      · simp [p,h]
      · simp [p, hc i (Or.inr (by omega)), hd i (Or.inr (by omega))]
    · rintro i (h|h)
      · simp [q,h]
      · simp [q, hc (-n-i) (Or.inl (by omega)), hd (-n-i) (Or.inl (by omega))]
    · intro i
      dsimp [p,q]
      rw [show -n-(-n-i) = i by omega]
      by_cases hi : i < 0
      · rw [if_pos hi]
        by_cases hj : -n-i < 0
        · rw [if_pos hj, add_zero, zero_add]
          exact gap i (by omega) hi
        · rw [if_neg hj]
          ring
      · rw [if_neg hi, if_pos (show -n-i < 0 by omega)]
        ring
  · intro h
    have e := necessary h (-1) (by decide) (by decide)
    simp at e
