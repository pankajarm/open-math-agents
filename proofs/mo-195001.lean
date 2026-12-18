import OMAStatements.S_mo_195001
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_195001.main := by
  intro k hk
  have hc : ∀ m : ℕ, OMA.S_mo_195001.continuant m = (m:ℤ) + 1 ∧
      OMA.S_mo_195001.continuant (m+1) = (m:ℤ) + 2 := by
    intro m
    induction m with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
      rw [OMA.S_mo_195001.continuant, ih.2, ih.1]
      push_cast
      ring
  refine ⟨?_, ?_, ?_⟩
  · intro T _
    have hneg : ∀ t : T, OMA.S_mo_195001.wind k (-t) =
        (-(OMA.S_mo_195001.wind k t).1, -(OMA.S_mo_195001.wind k t).2) := by
      intro t
      simp only [OMA.S_mo_195001.wind, Prod.mk.injEq]
      refine ⟨(neg_add t t).symm, ?_⟩
      rw [← neg_add, smul_neg, neg_add]
    refine ⟨?_, ?_, ?_⟩
    · intro s t
      simp only [OMA.S_mo_195001.same, OMA.S_mo_195001.wind, Prod.mk.injEq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left
          rw [h1] at h2
          exact add_left_cancel h2
        · right
          rw [h1, smul_neg, neg_add] at h2
          exact add_left_cancel h2
      · rintro (rfl | rfl)
        · left
          exact ⟨rfl, rfl⟩
        · right
          have := hneg t
          simp only [OMA.S_mo_195001.wind, Prod.mk.injEq] at this
          exact this
    · intro t
      simp only [OMA.S_mo_195001.wind, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' := eq_neg_iff_add_eq_zero.mp h1
        have h2' := eq_neg_iff_add_eq_zero.mp h2
        have e : (k • (t + t) + t) + (k • (t + t) + t) = (k • (t + t) + k • (t + t)) + (t + t) := by
          generalize k • (t + t) = A
          abel
        rw [h2', ← smul_add, h1', smul_zero, zero_add] at e
        exact e.symm
      · intro h
        rw [h, smul_zero, zero_add, neg_zero]
        exact ⟨rfl, eq_neg_iff_add_eq_zero.mpr h⟩
    · intro H hH p
      constructor
      · rintro ⟨t, -, hp | hp⟩
        · exact ⟨t, hp⟩
        · exact ⟨-t, by rw [hneg]; exact hp⟩
      · rintro ⟨t, rfl⟩
        rcases hH t with h | h
        · exact ⟨t, h, Or.inl rfl⟩
        · refine ⟨-t, h, Or.inr ?_⟩
          rw [hneg]
          simp
  · have := (hc (2*k)).1
    push_cast at this
    exact this
  · have := (hc (2*k)).1
    push_cast at this
    omega
