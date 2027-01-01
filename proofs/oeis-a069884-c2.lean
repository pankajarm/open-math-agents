import OMAStatements.S_oeis_a069884_c2
import Mathlib.Init

open OMA.S_oeis_a069884_c2

private theorem initialChoice : ∀ i : Fin 5, 2 ≤ i.val →
    candidate initial i.val (initial i.val) ∧ initial i.val ≤ 11 ∧
    ∀ j : Fin 12, candidate initial i.val j.val → initial i.val ≤ j.val := by
  decide +kernel

private theorem validInitial : valid initial 4 := by
  refine ⟨rfl,fun n hn hu => ?_⟩
  obtain ⟨h,ha,hb⟩ := initialChoice ⟨n,by omega⟩ hn
  refine ⟨h,fun y hy => ?_⟩
  by_cases hlt : y < 12
  · exact hb ⟨y,hlt⟩ hy
  · change initial n ≤ 11 at ha
    omega

private theorem block : ∀ i : Fin 10, ∀ j : Fin 100,
    let x := 100*i.val+j.val
    2 ≤ x → rev (x^5) ≠ x^5 := by
  decide +kernel

private theorem large (x : Nat) (hx : 2 ≤ x) (h : rev (x^5) = x^5) : 1000 < x := by
  by_cases hb : x < 1000
  · have ht := block ⟨x/100,by omega⟩ ⟨x%100,by omega⟩
    change 2 ≤ 100*(x/100)+x%100 →
      rev ((100*(x/100)+x%100)^5) ≠ (100*(x/100)+x%100)^5 at ht
    rw [show 100*(x/100)+x%100 = x by omega] at ht
    exact False.elim (ht hx h)
  · have hne : x ≠ 1000 := by
      intro e
      subst x
      exact (show rev (1000^5) ≠ 1000^5 by decide +kernel) h
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a069884_c2.main := by
  refine ⟨validInitial,?_⟩
  intro r k h hk
  have hc := (h.2 5 (by decide) hk).1
  have hb := large (r 5) hc.1 hc.2.1
  rw [show (10:Nat)^15 = 1000^5 by decide]
  exact Nat.pow_lt_pow_left hb (by decide)
