import OMAStatements.S_mo_54665_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_54665_c2

set_option maxHeartbeats 3200000 in
private theorem rectangles {R : Type} [CommRing R] [IsDomain R]
    (T : ℕ → ℕ → ℕ → R) (hzero : ∀ d t, T 0 d t = 1)
    (hne : ∀ n d t, T n d t ≠ 0) (he : Exchange T) :
    Expansions T := by
  have two (d t : ℕ) :
      T 2 (d+1) t = T 1 (d+1) t * T 1 (d+1) (t+1) -
        T 1 (d+2) t * T 1 d (t+1) := by
    have h := he 0 d t
    rw [hzero, mul_one] at h
    exact (sub_eq_of_eq_add h).symm
  have three (d t : ℕ) : T 3 (d+2) t = det3
      (T 1 (d+2) t) (T 1 (d+3) t) (T 1 (d+4) t)
      (T 1 (d+1) (t+1)) (T 1 (d+2) (t+1)) (T 1 (d+3) (t+1))
      (T 1 d (t+2)) (T 1 (d+1) (t+2)) (T 1 (d+2) (t+2)) := by
    apply mul_right_cancel₀ (hne 1 (d+2) (t+1))
    rw [← sub_eq_of_eq_add (he 1 (d+1) t),
        two (d+1) t, two (d+1) (t+1), two (d+2) t, two d (t+1)]
    unfold det3
    ring
  intro d t
  refine ⟨two d t, three d t, ?_⟩
  apply mul_right_cancel₀ (hne 2 (d+3) (t+1))
  rw [← sub_eq_of_eq_add (he 2 (d+2) t),
      three (d+1) t, three (d+1) (t+1), three (d+2) t, three d (t+1),
      two (d+2) (t+1)]
  unfold det4 det3
  ring

theorem OMA.solution : type_of% @OMA.S_mo_54665_c2.main := by
  intro R _ _ T hn hd hne he
  refine ⟨rectangles T hn hne he, rectangles _ hd (fun n d t => hne d n t) ?_⟩
  intro n d t
  exact (he d n t).trans (add_comm _ _)
