import OMAStatements.S_arxiv_2405_06612_c2
import Mathlib.Init

open OMA.S_arxiv_2405_06612_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_06612_c2.main := by
  intro E le L H A B r c z a directed cof restrict kill nonzero surj
  have lifts : ∀ n, ∃ x, c n (r n (L n) x) = a n := fun n => surj n (a n)
  let x := fun n => Classical.choose (lifts n)
  have hx : ∀ n, c n (r n (L n) (x n)) = a n := fun n => Classical.choose_spec (lifts n)
  let F : (Nat → Bool) → ∀ n, H n := fun u n => if u n then x n else z n
  have tail : ∀ u v, germEq r (F u) (F v) → ∃ N, ∀ n ≥ N, u n = v n := by
    intro u v h
    obtain ⟨e,he⟩ := h
    obtain ⟨N,hN⟩ := cof e
    refine ⟨N, fun n hn => ?_⟩
    have h := congrArg (c n) (restrict n e (L n) _ _ (hN n hn) (he n))
    cases hu : u n <;> cases hv : v n <;> try rfl
    · simp [F,hu,hv,hx] at h
      exact False.elim (nonzero n h)
    · simp [F,hu,hv,hx] at h
      exact False.elim (nonzero n h.symm)
  have finite : ∀ N : Nat, ∃ e, ∀ n < N, r n e (x n) = r n e (z n) := by
    intro N
    induction N with
    | zero => exact ⟨L 0,fun n hn => by omega⟩
    | succ N ih =>
      obtain ⟨e,he⟩ := ih
      obtain ⟨f,hf⟩ := kill N (x N)
      obtain ⟨g,eg,fg⟩ := directed e f
      refine ⟨g, fun n hn => ?_⟩
      by_cases h : n = N
      · subst n
        exact restrict N f g _ _ fg hf
      exact restrict n e g _ _ eg (he n (by omega))
  refine ⟨F,rfl,?_,fun u v => ⟨tail u v,?_⟩⟩
  · intro h
    obtain ⟨N,hN⟩ := tail (fun _ => true) (fun _ => false) h
    exact Bool.noConfusion (hN N (Nat.le_refl N))
  · rintro ⟨N,hN⟩
    obtain ⟨e,he⟩ := finite N
    refine ⟨e, fun n => ?_⟩
    by_cases hn : N ≤ n
    · simp only [F,hN n hn]
    cases hu : u n <;> cases hv : v n <;> simp [F,hu,hv,he n (by omega)]
