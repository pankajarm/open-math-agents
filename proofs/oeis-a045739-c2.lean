import OMAStatements.S_oeis_a045739_c2
import Mathlib.Tactic.Ring

open OMA.S_oeis_a045739_c2

private theorem skip (es E : List Edge) (r : Nat → Nat) :
    E.length ≤ explore es E r := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    rw [explore]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem bound (n : Nat) (es E : List Edge) (r : Nat → Nat)
    (hr : ∀ i, i ≤ n → r i = i) (he : ∀ e ∈ E, e.1 = 0) :
    (2*E.length+n)*2^n ≤ 2*explore (OMA.S_oeis_a045739_c2.star n ++ es) E r := by
  induction n generalizing E r with
  | zero =>
    simpa [OMA.S_oeis_a045739_c2.star] using Nat.mul_le_mul_left 2 (skip es E r)
  | succ n ih =>
    let e : Edge := (0,n+1)
    have ok : ¬ (r e.1 = r e.2 ∨ ∃ f ∈ E, crosses e f) := by
      rintro (h | ⟨f,hf,h⟩)
      · change r 0 = r (n+1) at h
        rw [hr _ (by omega), hr _ (by omega)] at h
        omega
      · have := he f hf
        simp [crosses,e,this] at h
    have keep := ih E r (fun i hi => hr i (by omega)) he
    have fresh : ∀ i, i ≤ n → link r e i = i := by
      intro i hi
      simp only [link,e,hr i (by omega),hr (n+1) (by omega), if_neg (show i ≠ n+1 by omega)]
    have take := ih (e :: E) (link r e) fresh (by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | h
      · rfl
      · exact he _ h)
    rw [List.length_cons] at take
    rw [OMA.S_oeis_a045739_c2.star, List.cons_append, explore, if_neg ok, Nat.mul_add 2]
    refine Nat.le_trans ?_ (Nat.add_le_add keep take)
    apply Nat.le_of_eq
    rw [Nat.pow_succ]
    ring

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a045739_c2.main := by
  constructor
  · intro n
    simpa [a] using bound n (other n) [] id (by simp) (by simp)
  · decide +kernel
