import OMAStatements.S_mo_242034_c2
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_242034_c2

theorem OMA.solution : type_of% @OMA.S_mo_242034_c2.main := by
  intro K _
  have line : ∀ x y : K, invariant x y ↔ x ≠ 0 ∧ y = 0 := by
    intro x y
    constructor
    · rintro ⟨hne, t, hx, hy⟩
      have h : y = 0 := by
        by_contra h
        have ht : t = 1 := mul_right_cancel₀ h (hy.symm.trans (one_mul y).symm)
        rw [ht, one_mul] at hx
        exact h (add_left_cancel (hx.trans (add_zero x).symm))
      exact ⟨hne.resolve_right (fun hn => hn h), h⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨Or.inl hx, 1, by simp⟩
  refine ⟨line, ?_⟩
  intro a b c d s hdet _ h
  have h1 : c = s*c := by simpa using (h 1 0).2
  have hc : c = 0 := by
    by_contra hn
    have hs : s = 1 := mul_right_cancel₀ hn (h1.symm.trans (one_mul c).symm)
    have ha : a = a+c := by simpa [hs] using (h 1 0).1
    exact hn (add_left_cancel (ha.symm.trans (add_zero a).symm))
  have ha : a ≠ 0 := by
    intro he
    simp [he, hc] at hdet
  have hs : s = 1 := by
    have he : a = s*a := by simpa [hc] using (h 1 0).1
    exact mul_right_cancel₀ ha (he.symm.trans (one_mul a).symm)
  have he : a+b = b+d := by simpa [hs, hc] using (h 0 1).1
  have hd : d = a := add_left_cancel (he.symm.trans (add_comm a b))
  refine ⟨hs,hc,hd,?_⟩
  intro x y hi
  refine ⟨a, ha, ?_⟩
  simp [hc, ((line x y).mp hi).2]
