import OMAStatements.S_mo_176295
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_176295 in
theorem OMA.solution : type_of% @OMA.S_mo_176295.main := by
  intro E K _ t ht hne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x a h
    exact hne a (Prod.ext_iff.mp h).2
  · intro a
    exact ⟨(false, a), rfl⟩
  · rintro ⟨b1, p2⟩ ⟨b2, q2⟩
    have hinj : ∀ u v, t u = t v → u = v := fun u v h => by
      have := congrArg t h
      rwa [ht, ht] at this
    cases b1 <;> cases b2 <;>
      simp only [OMA.S_mo_176295.down, OMA.S_mo_176295.flip, Prod.mk.injEq, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false,
        true_and, false_and, and_false, or_false, false_or, and_true]
    · constructor
      · intro h
        rw [h, ht]
      · intro h
        rw [← h, ht]
    · exact ⟨fun h => hinj _ _ h, fun h => h ▸ rfl⟩
  · refine ⟨(0, 1), ?_, ?_⟩
    · intro h
      exact one_ne_zero (Prod.ext_iff.mp h).2
    · simp [prodQuad]
  · intro s h2 hs
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp only [sheets, prodQuad, Prod.mk.injEq]
      constructor <;> ring
    · intro y
      refine ⟨((y.1 + y.2) / 2, (y.1 - y.2) / (2 * s)), ?_, ?_⟩
      · simp only [sheets]
        ext
        · field_simp
          ring
        · field_simp
          ring
      · intro x hx
        simp only [sheets, Prod.ext_iff] at hx
        obtain ⟨h1, h2'⟩ := hx
        ext
        · simp only
          rw [← h1, ← h2']
          field_simp
          ring
        · simp only
          rw [← h1, ← h2']
          field_simp
          ring
    · intro x hx
      simp only [prodQuad, Prod.ext_iff] at hx
      obtain ⟨h1, h2'⟩ := hx
      have h3 : 2 * (x.1 * x.2) = 0 := by linear_combination h2'
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h h2
      rcases mul_eq_zero.mp h with h | h
      · have : s * s * (x.2 * x.2) = 0 := by linear_combination h1 - x.1 * h
        have hs2 : s * s ≠ 0 := mul_ne_zero hs hs
        have : x.2 * x.2 = 0 := (mul_eq_zero.mp this).resolve_left hs2
        have : x.2 = 0 := mul_self_eq_zero.mp this
        ext <;> simp [h, this]
      · have : x.1 * x.1 = 0 := by linear_combination h1 - s * s * x.2 * h
        have : x.1 = 0 := mul_self_eq_zero.mp this
        ext <;> simp [h, this]
