import OMAStatements.S_mo_337832
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337832.main := by
  intro R _ S _ J a
  constructor
  · rintro ⟨b, hb⟩ k
    exact ⟨b, hb k⟩
  · intro h
    have key : ∀ s : Finset S, ∃ b : R, ∀ k ∈ s, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert k s hk ih =>
        obtain ⟨b1, hb1⟩ := ih
        obtain ⟨b2, hb2, hb2'⟩ := h k
        refine ⟨b1 + b2 - b1 * a * b2, ?_⟩
        have e1 : a * (b1 + b2 - b1 * a * b2) - 1 = -((a * b1 - 1) * (a * b2 - 1)) := by
          noncomm_ring
        have e2 : (b1 + b2 - b1 * a * b2) * a - 1 = -((b1 * a - 1) * (b2 * a - 1)) := by
          noncomm_ring
        intro j hj
        rw [e1, e2]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨(J j).neg_mem ((J j).mul_mem_left _ _ hb2), (J j).neg_mem ((J j).mul_mem_left _ _ hb2')⟩
        · exact ⟨(J j).neg_mem ((J j).mul_mem_right _ _ (hb1 j hj).1),
            (J j).neg_mem ((J j).mul_mem_right _ _ (hb1 j hj).2)⟩
    cases nonempty_fintype S
    obtain ⟨b, hb⟩ := key Finset.univ
    exact ⟨b, fun k => hb k (Finset.mem_univ k)⟩
