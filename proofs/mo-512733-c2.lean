import OMAStatements.S_mo_512733_c2
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Order.SupIndep

open OMA.S_mo_512733_c2

theorem OMA.solution : type_of% @OMA.S_mo_512733_c2.main := by
  intro k inst
  classical
  have wz : ∀ {m n} (f : Arrow m n), wt f 0 = 0 := by
    intro m n f
    funext i
    simp [wt]
  have topG (X : Descent k) (n : ℕ) : X.grade n 0 = ⊤ := by
    have h : X.grade 0 0 = ⊤ := by
      apply top_unique
      rw [← X.total 0]
      apply iSup_le
      intro w
      rw [Subsingleton.elim w 0]
    let v : Arrow 0 n := ⟨fun _ => 0, monotone_const⟩
    apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := (X.tr v).surjective x
    rw [← wz v]
    exact X.shift v 0 y (by rw [h]; exact Submodule.mem_top)
  have botG (X : Descent k) (n : ℕ) (w : W n) (hw : w ≠ 0) : X.grade n w = ⊥ := by
    have h : Disjoint (X.grade n w) (X.grade n 0) := (X.sep n).pairwiseDisjoint hw
    rw [topG] at h
    simpa using h
  have natTr (X : Descent k) {m n} (f : Arrow m n) (x : X.V m) :
      X.tr (collapse n) (X.tr f x) = X.tr (collapse m) x := by
    have h : (collapse n).comp f = collapse m := by ext i; rfl
    rw [← X.comp, h]
  refine ⟨?_, fun X => ⟨topG X, botG X, fun f x => natTr X f x⟩, ?_⟩
  · intro V
    let C : Descent k := {
      V := fun _ => V
      grade := fun _ w => if w = 0 then ⊤ else ⊥
      total := by
        intro n
        apply top_unique
        simpa using le_iSup (fun w : W n => if w = 0 then (⊤ : Submodule k V) else ⊥) 0
      sep := by
        intro n w
        by_cases hw : w = 0
        · subst w
          apply Disjoint.mono_right _ disjoint_bot_right
          refine iSup_le fun v => iSup_le fun hv => ?_
          simp [hv]
        · simp [hw]
      tr := fun _ => LinearEquiv.refl k V
      shift := by
        intro m n f w x hx
        by_cases h : w = 0
        · simp [h,wz]
        · simp [h] at hx
          simp [hx]
      comp := by intros; rfl
      unit := by intros; rfl }
    exact ⟨C, ⟨LinearEquiv.refl k V⟩⟩
  · intro X Y
    constructor
    · intro f g h
      change f.val 0 = g.val 0 at h
      apply Subtype.ext
      funext n
      apply LinearMap.ext
      intro x
      apply (Y.tr (collapse n)).injective
      rw [← f.property.2, ← g.property.2, h]
    · intro a
      let φ : ∀ n, X.V n →ₗ[k] Y.V n := fun n =>
        (Y.tr (collapse n)).symm.toLinearMap.comp (a.comp (X.tr (collapse n)).toLinearMap)
      have hh (n : ℕ) (x : X.V n) : Y.tr (collapse n) (φ n x) = a (X.tr (collapse n) x) :=
        LinearEquiv.apply_symm_apply _ _
      have hc : Compatible X Y φ := by
        constructor
        · intro n w x hx
          by_cases h : w = 0
          · rw [h,topG]
            exact Submodule.mem_top
          · rw [botG X n w h,Submodule.mem_bot] at hx
            simp [hx]
        · intro m n f x
          apply (Y.tr (collapse n)).injective
          rw [hh, natTr, natTr, hh]
      refine ⟨⟨φ,hc⟩, ?_⟩
      change φ 0 = a
      apply LinearMap.ext
      intro x
      have hz : collapse 0 = (OrderHom.id : Arrow 0 0) := by
        apply OrderHom.ext
        funext i
        show (0 : Fin (0+1)) = i
        apply Fin.ext
        exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm
      have h := hh 0 x
      rw [hz, Y.unit, X.unit] at h
      exact h
