import OMAStatements.S_mo_319896_c2
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Basic

open OMA.S_mo_319896_c2

theorem OMA.solution : type_of% @OMA.S_mo_319896_c2.main := by
  intro X A inst wf op κ cancel below rise
  have inj : Function.Injective (step op) := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    simp only [step, Prod.mk.injEq] at h
    obtain ⟨he, rfl⟩ := h
    rw [cancel _ _ _ he]
  have grows : ∀ p, height κ p < height κ (step op (step op p)) := by
    rintro ⟨x,y⟩
    change max (κ x) (κ y) < max (κ (op (op x y) x)) (κ (op x y))
    rcases lt_or_ge (κ y) (κ x) with h | h
    · have hs : κ (op x y) ≤ κ x := (below x y h).le.trans h.le
      rw [max_eq_left h.le]
      exact (rise _ _ hs).trans_le (le_max_left _ _)
    · rw [max_eq_right h]
      exact (rise _ _ h).trans_le (le_max_right _ _)
  refine ⟨grows, ?_⟩
  have claim : ∀ a : A, ∀ p, height κ p = a →
      ∃ B : ℕ, ∀ (n : ℕ) q, (step op)^[n] q = p → n ≤ B := by
    intro a
    induction a using wf.induction with
    | h a ih =>
      intro p hp
      by_cases hpre : ∃ r, step op (step op r) = p
      · obtain ⟨r, hr⟩ := hpre
        have lt : height κ r < a := by rw [← hp, ← hr]; exact grows r
        obtain ⟨B, hb⟩ := ih _ lt r rfl
        refine ⟨B+2, ?_⟩
        intro n q eq
        match n with
        | 0 => omega
        | 1 => omega
        | n+2 =>
         rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at eq
         have hn := hb n q (inj (inj (eq.trans hr.symm)))
         omega
      · refine ⟨1, ?_⟩
        intro n q eq
        match n with
        | 0 => omega
        | 1 => omega
        | n+2 =>
         rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at eq
         exact (hpre ⟨_, eq⟩).elim
  exact fun p => claim _ p rfl
