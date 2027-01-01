import OMAStatements.S_mo_456892_c2
import Mathlib.Init

open OMA.S_mo_456892_c2

theorem OMA.solution : type_of% @OMA.S_mo_456892_c2.main := by
  have factors : ∀ f g : Stream, discreteRel.r f g →
      Quotient.mk nearRel f = Quotient.mk nearRel g := by
    rintro f g ⟨N,h⟩
    apply Quotient.sound
    intro k
    exact ⟨N, fun n hn j _ => congrFun (h n hn) j⟩
  refine ⟨Quotient.lift (Quotient.mk nearRel) factors, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro q
    refine Quotient.inductionOn q ?_
    intro x
    exact ⟨Quotient.mk discreteRel x, rfl⟩
  · intro f
    change Quotient.mk nearRel f = Quotient.mk nearRel zeroStream ↔ _
    constructor
    · intro eq j
      obtain ⟨N,h⟩ := Quotient.exact eq (j+1)
      exact ⟨N, fun n hn => h n hn j (by omega)⟩
    · intro h
      apply Quotient.sound
      intro k
      induction k with
      | zero => exact ⟨0, fun _ _ j hj => False.elim (by omega)⟩
      | succ k ih =>
        obtain ⟨M,g⟩ := ih
        obtain ⟨N,u⟩ := h k
        refine ⟨N+M, ?_⟩
        intro n hn j hj
        by_cases he : j = k
        · subst j
          exact u n (by omega)
        · exact g n (by omega) j (by omega)
  · intro eq
    obtain ⟨N,h⟩ := Quotient.exact eq
    have bad := congrFun (h N (Nat.le_refl N)) N
    simp [move, zeroStream] at bad
  · apply Quotient.sound
    intro k
    refine ⟨k, ?_⟩
    intro n hn j hj
    exact if_neg (by omega)
