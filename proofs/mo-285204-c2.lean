import OMAStatements.S_mo_285204_c2
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Defs

open OMA.S_mo_285204_c2 FreeAbelianGroup

theorem OMA.solution : type_of% @OMA.S_mo_285204_c2.main := by
  have criterion : ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
      (e : A →+ B), isEpi e ↔ Function.Surjective e := by
    intro A B _ _ e
    constructor
    · intro h b
      let q := QuotientAddGroup.mk' e.range
      have van : q.comp e = (0 : B →+ B ⧸ e.range).comp e := by
        apply AddMonoidHom.ext
        intro a
        change ((e a : B) : B ⧸ e.range) = 0
        exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩
      have zero : q = 0 := h _ q 0 van
      have hb : (b : B ⧸ e.range) = 0 := DFunLike.congr_fun zero b
      exact (QuotientAddGroup.eq_zero_iff _).mp hb
    · intro h Z _ g k he
      apply AddMonoidHom.ext
      intro b
      obtain ⟨a,rfl⟩ := h b
      exact DFunLike.congr_fun he a
  refine ⟨criterion, ?_⟩
  intro M _
  constructor
  · apply (criterion _ _ _).mpr
    intro m
    exact ⟨of m, lift_apply_of id m⟩
  · intro A B _ _ e h f
    have preim (m : M) := (criterion A B e).mp h (f (of m))
    let t := fun m => Classical.choose (preim m)
    refine ⟨lift t, lift_ext _ _ ?_⟩
    intro m
    rw [AddMonoidHom.comp_apply, lift_apply_of]
    exact Classical.choose_spec (preim m)
