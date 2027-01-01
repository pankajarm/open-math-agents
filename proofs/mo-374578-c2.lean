import OMAStatements.S_mo_374578_c2
import Mathlib.Init

theorem OMA.solution : type_of% @OMA.S_mo_374578_c2.main := by
  intro P A V e d hde hed
  constructor
  · intro s
    refine ⟨fun p => d p (s p), fun p => (hed p (s p)).symm, ?_⟩
    intro g hg
    funext p
    rw [hg p, hde]
  · intro x y hxy
    constructor
    · intro h a b
      classical
      let s : ∀ p, V p := fun p => e p (if p = x then a else b)
      obtain ⟨c, hc⟩ := h s
      have hx := congrArg (d x) (hc x)
      have hy := congrArg (d y) (hc y)
      simp only [s, hde] at hx
      simp only [s, if_neg (Ne.symm hxy), hde] at hy
      exact hx.trans hy.symm
    · intro h s
      refine ⟨d x (s x), ?_⟩
      intro p
      rw [h (d x (s x)) (d p (s p)), hed]
