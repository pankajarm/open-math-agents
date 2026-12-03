import OMAStatements.S_mo_351377
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351377.main := by
  intro G H M _ _ _ _ π hπ
  constructor
  · intro h z hz k hk
    obtain ⟨w, hw, a, ha⟩ := h z hz
    have hw1 : w 1 = 0 := by
      have := hw 1 1
      simp at this
      exact this
    rw [ha k, hk, hw1]
    simp
  · intro h z hz
    have hfac : ∀ g g', π g = π g' → z g = z g' := by
      intro g g' hgg
      have hk : π (g⁻¹ * g') = 1 := by simp [hgg]
      have := hz g (g⁻¹ * g')
      rw [mul_inv_cancel_left, h z hz _ hk, smul_zero, add_zero] at this
      exact this.symm
    refine ⟨fun x => z (Function.surjInv hπ x), ?_, 0, ?_⟩
    · intro x y
      have e1 := Function.surjInv_eq hπ x
      have e2 := Function.surjInv_eq hπ y
      have e3 : π (Function.surjInv hπ (x * y)) = π (Function.surjInv hπ x * Function.surjInv hπ y) := by
        rw [map_mul, e1, e2, Function.surjInv_eq hπ]
      simp only [MonoidHom.id_apply]
      rw [hfac _ _ e3, hz, e1]
    · intro g
      have e := Function.surjInv_eq hπ (π g)
      simp only [smul_zero, sub_zero, add_zero]
      exact hfac _ _ e.symm
