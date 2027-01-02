import OMAStatements.S_arxiv_2608_14145_c2

open OMA.S_arxiv_2608_14145_c2 OMA.S_arxiv_2608_14145_c2.Orbit

private theorem margin (t : Int) (os : List Orbit) (h : ∀ o ∈ os, separated t o) :
    2 * wrong os ≤ signed frickePlus spinTrace os - signed involutionMinus spinTrace os -
      (t * signed frickePlus dim os - t * signed involutionMinus dim os) := by
  induction os with
  | nil => simp [signed, wrong]
  | cons o os ih =>
    have sep := (h o (List.mem_cons_self ..)).2
    have lower := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    cases hf : o.frickePlus <;> cases hr : o.involutionMinus <;>
      simp only [signed, wrong, hf, hr, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        Int.mul_add, Int.mul_neg] at sep ⊢ <;> omega

private theorem errorCount (os : List Orbit) :
    0 ≤ wrong os ∧ (wrong os = 0 → ∀ o ∈ os, o.involutionMinus = o.frickePlus) := by
  induction os with
  | nil => simp [wrong]
  | cons o os ih =>
    obtain ⟨pos, eq⟩ := ih
    by_cases h : o.involutionMinus = o.frickePlus
    · rw [wrong, if_pos h, Int.zero_add]
      refine ⟨pos, ?_⟩
      intro zero u hu
      rcases List.mem_cons.mp hu with rfl|mem
      · exact h
      · exact eq zero _ mem
    · rw [wrong, if_neg h]
      constructor
      · omega
      · intro hz; omega

private theorem sameSigns (os : List Orbit) (h : ∀ o ∈ os, o.involutionMinus = o.frickePlus) :
    signed involutionMinus spinTrace os = signed frickePlus spinTrace os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [signed, signed, h o (List.mem_cons_self ..),
      ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_14145_c2.main := by
  intro os t h count
  have gap := margin t os h
  rw [count, Int.sub_self, Int.sub_zero] at gap
  obtain ⟨pos, hz⟩ := errorCount os
  refine ⟨gap, ?_, ?_⟩
  · intro hm
    exact hz (by omega)
  · intro he
    rw [sameSigns os he]
    exact Int.le_refl _
