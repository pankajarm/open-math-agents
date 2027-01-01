import OMAStatements.S_mo_448374_c2
import Mathlib.Order.Basic

open OMA.S_mo_448374_c2

theorem OMA.solution : type_of% @OMA.S_mo_448374_c2.main := by
  intro I _ _ free b cofinal
  constructor
  · intro x
    constructor
    · exact fun hx a => ⟨x, hx, fun _ _ => rfl⟩
    · intro hx j hj
      obtain ⟨a, ha, _⟩ := cofinal j
      obtain ⟨y, hy, he⟩ := hx a
      exact (he j ha).symm.trans (hy j hj)
  · classical
    intro D a x u bound nodes compat
    obtain ⟨i, hi₀, hfree⟩ := cofinal u
    have hi : u ≤ i := le_of_lt hi₀
    let p : I → Bool := fun j =>
      if h : ∃ d, j < a d then x (Classical.choose h) j else b j
    have peq (d : D) (j : I) (hj : j < a d) : p j = x d j := by
      have h : ∃ d, j < a d := ⟨d, hj⟩
      dsimp [p]
      rw [dif_pos h]
      exact compat _ _ _ (Classical.choose_spec h) hj
    let branch : Bool → I → Bool := fun v j => if j = i then v else p j
    have ok (v : Bool) : Allowed free b (branch v) := by
      intro j hj
      have hji : j ≠ i := by
        intro h
        exact hj (h.symm ▸ hfree)
      dsimp [branch]
      rw [if_neg hji]
      by_cases h : ∃ d, j < a d
      · obtain ⟨d, hd⟩ := h
        obtain ⟨y, hy, he⟩ := nodes d
        exact (peq d j hd).trans ((he j hd).symm.trans (hy j hj))
      · exact dif_neg h
    refine ⟨i, branch false, branch true, hi, ok _, ok _, ?_, ?_, ?_, ?_⟩
    · intro d j hj
      have hji : j ≠ i := ne_of_lt (lt_of_lt_of_le hj ((bound d).trans hi))
      simp only [branch, if_neg hji, peq d j hj, and_self]
    · intro j hji
      simp only [branch, if_neg hji]
    · simp [branch]
    · simp [branch]
