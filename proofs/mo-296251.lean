import OMAStatements.S_mo_296251
import Mathlib

namespace OMA_H_O
open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated

universe v u

section
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

lemma cancel₁ (T : Triangle C) (hT : T ∈ distTriang C) (U : C)
    (h : ∀ k : U ⟶ T.obj₃⟦(-1 : ℤ)⟧, k = 0) (g : U ⟶ T.obj₁) (hg : g ≫ T.mor₁ = 0) :
    g = 0 := by
  obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) g hg
  have h0 : k = 0 := h k
  rw [hk, h0]
  exact zero_comp

lemma cancel₂ (T : Triangle C) (hT : T ∈ distTriang C) (U : C)
    (h : ∀ k : U ⟶ T.obj₁, k = 0) (g : U ⟶ T.obj₂) (hg : g ≫ T.mor₂ = 0) :
    g = 0 := by
  obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ _ hT g hg
  rw [hk, h k, zero_comp]

variable (t : TStructure C) (U : C) [t.IsLE U 0]

/-- Maps out of `U` lift uniquely along `τ<n X ⟶ X` when `X` maps trivially to `τ≥n X`. -/
lemma inj_LT (n : ℤ) (hn : 0 ≤ n) (X : C) (g : U ⟶ (t.truncLT n).obj X)
    (hg : g ≫ (t.truncLTι n).app X = 0) : g = 0 := by
  refine cancel₁ _ (t.triangleLTGE_distinguished n X) U (fun k => ?_) g hg
  have h1 : t.IsGE ((t.truncGE n).obj X) n := inferInstance
  have h2 : t.IsGE (((t.truncGE n).obj X)⟦(-1 : ℤ)⟧) (n + 1) :=
    t.isGE_shift _ n (-1) (n + 1) (by lia)
  exact t.zero_of_isLE_of_isGE k 0 (n + 1) (by lia) inferInstance h2

lemma surj_GE (hA : ∀ Y : C, t.IsLE Y (-2) → ∀ f : U ⟶ Y, f = 0) (n : ℤ) (hn : n ≤ 0) (X : C)
    (g : U ⟶ (t.truncGE n).obj X) : ∃ f : U ⟶ X, f ≫ (t.truncGEπ n).app X = g := by
  have h1 : t.IsLE ((t.truncLT n).obj X) (-1) := t.isLE_truncLT_obj _ _ _ (by lia)
  have h2 : t.IsLE (((t.truncLT n).obj X)⟦(1 : ℤ)⟧) (-2) := t.isLE_shift _ (-1) 1 (-2) (by lia)
  obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ _ (t.triangleLTGE_distinguished n X) g (hA _ h2 _)
  exact ⟨f, hf.symm⟩

end

theorem result : ∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (t : TStructure C) (U : C) [t.IsLE U 0] [t.IsGE U 0],
    (∀ Y : C, t.IsLE Y (-2) → ∀ f : U ⟶ Y, f = 0) ↔
    ∀ X : C,
      let L := (t.truncLT 0).obj X
      let R := (t.truncGE 0).obj X
      Function.Bijective (fun g : U ⟶ (t.truncLT 1).obj R =>
        g ≫ (t.truncLTι 1).app R) ∧
      Function.Surjective (fun f : U ⟶ X => f ≫ (t.truncGEπ 0).app X) ∧
      (∀ f : U ⟶ X, f ≫ (t.truncGEπ 0).app X = 0 ↔
        ∃! g : U ⟶ L, g ≫ (t.truncLTι 0).app X = f) ∧
      Function.Bijective (fun g : U ⟶ L => g ≫ (t.truncGEπ (-1)).app L) := by
  intro C _ _ _ _ _ _ t U _ _
  have inj : ∀ (n : ℤ), 0 ≤ n → ∀ X : C, Function.Injective
      (fun g : U ⟶ (t.truncLT n).obj X => g ≫ (t.truncLTι n).app X) := by
    intro n hn X a b hab
    have hab' : a ≫ (t.truncLTι n).app X = b ≫ (t.truncLTι n).app X := hab
    exact sub_eq_zero.mp (inj_LT t U n hn X (a - b) (by rw [Preadditive.sub_comp, hab', sub_self]))
  constructor
  · intro hA X
    refine ⟨⟨inj 1 (by lia) _, fun f => ?_⟩, fun g => surj_GE t U hA 0 le_rfl X g, fun f => ?_,
      fun a b hab => ?_, fun g => surj_GE t U hA (-1) (by lia) _ g⟩
    · exact ⟨t.liftTruncLT f 0 1 (by lia), t.liftTruncLT_ι f 0 1 (by lia)⟩
    · constructor
      · intro hf
        obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (t.triangleLTGE_distinguished 0 X) f hf
        exact ⟨g, hg.symm, fun g' hg' => inj 0 le_rfl X (hg'.trans hg)⟩
      · rintro ⟨g, hg, -⟩
        rw [← hg, Category.assoc]
        have := comp_distTriang_mor_zero₁₂ _ (t.triangleLTGE_distinguished 0 X)
        exact (congrArg (fun k => g ≫ k) this).trans comp_zero
    · have hab' : a ≫ (t.truncGEπ (-1)).app _ = b ≫ (t.truncGEπ (-1)).app _ := hab
      refine sub_eq_zero.mp (cancel₂ _ (t.triangleLTGE_distinguished (-1) _) U (fun k => ?_)
        (a - b) ?_)
      · exact hA _ (t.isLE_truncLT_obj _ _ _ (by lia)) k
      · exact (Preadditive.sub_comp _ _ _).trans (sub_eq_zero.mpr hab')
  · intro h Y hY f
    obtain ⟨-, -, -, h4, -⟩ := h Y
    have hY' : t.IsLE Y (-1) := t.isLE_of_le Y (-2) (-1) (by lia)
    have hL : t.IsLE ((t.truncLT 0).obj Y) (-2) := inferInstance
    have hz : IsZero ((t.truncGE (-1)).obj ((t.truncLT 0).obj Y)) :=
      t.isZero_truncGE_obj_of_isLE (-2) (-1) (by lia) _
    have hi : IsIso ((t.truncLTι 0).app Y) :=
      (t.isLE_iff_isIso_truncLTι_app (-1) 0 (by lia) Y).1 hY'
    have h0 : f ≫ inv ((t.truncLTι 0).app Y) = 0 := h4 (hz.eq_of_tgt _ _)
    rw [← cancel_mono (inv ((t.truncLTι 0).app Y)), h0, zero_comp]

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_296251.main := @OMA_H_O.result
