import OMAStatements.S_mo_240051_c2
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_240051_c2

theorem OMA.solution : type_of% @OMA.S_mo_240051_c2.main := by
  intro X _ μ hpos mono subadd f g C hC hf hg
  have invBound (u : X ≃ₜ X) : uniformDist μ f.symm u.symm ≤ C * uniformDist μ f u := by
    refine le_trans (mono _ _ ?_) (hf {x | f x ≠ u x})
    intro y h
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    change f (f.symm y) ≠ u (f.symm y)
    rw [f.apply_symm_apply]
    exact fun he => h ((u.symm_apply_eq.mpr he).symm)
  have prodBound (u v : X ≃ₜ X) : uniformDist μ (g.trans f) (v.trans u) ≤
      uniformDist μ g v + C * uniformDist μ f u := by
    refine le_trans (mono _ _ ?_) ((subadd {x | g x ≠ v x} (g.symm '' {x | f x ≠ u x})).trans
      (add_le_add le_rfl (hg _)))
    intro x h
    by_cases e : g x = v x
    · right
      refine ⟨g x, ?_, g.symm_apply_apply x⟩
      change f (g x) ≠ u (g x)
      exact fun he => h (he.trans (congrArg u e))
    · exact Or.inl e
  refine ⟨?_, invBound, prodBound, ?_⟩
  · intro u v
    unfold uniformDist
    apply congrArg μ
    ext x
    change f (u x) ≠ f (v x) ↔ u x ≠ v x
    exact not_congr f.injective.eq_iff
  · intro ε hε
    have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
    have hp : 0 < 1 + C := add_pos zero_lt_one hc
    refine ⟨ε / (1 + C), div_pos hε hp, ?_⟩
    intro u v hu hv
    have hu' := mul_lt_mul_of_pos_left hu hc
    have he : (1 + C) * (ε / (1 + C)) = ε := mul_div_cancel₀ ε hp.ne'
    rw [add_mul, one_mul] at he
    have total := (add_lt_add hv hu').trans_eq he
    refine ⟨(invBound u).trans_lt (lt_of_le_of_lt ?_ total), (prodBound u v).trans_lt total⟩
    exact le_add_of_nonneg_left (hpos _)
