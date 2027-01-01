import OMAStatements.S_mo_282972_c2
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.LinearAlgebra.Prod

open Submodule

theorem OMA.solution : type_of% @OMA.S_mo_282972_c2.main := by
  intro R X Y Z _ _ _ _ _ _ _ I _ _ f hf hzero
  let F := IsAdicComplete.lift I f hf
  have red (n : ℕ) (x : X) : Submodule.Quotient.mk (F x) = f n x :=
    IsAdicComplete.mk_lift I hf n x
  have diff (L : (X × Y) →ₗ[R] Z) (x : X) (y : Y) :
      L (0, y - F x) = L (x, y) - L (x, F x) := by
    rw [← map_sub]
    simp
  refine ⟨F, ⟨red, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    have h := red 1 x
    rw [hzero, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at h
    simpa only [pow_one] using h
  · constructor
    · intro a b h
      change a.val.1 = b.val.1 at h
      have ha : a.val.2 = F a.val.1 := a.property
      have hb : b.val.2 = F b.val.1 := b.property
      exact Subtype.ext (Prod.ext h (by rw [ha, hb, h]))
    · intro x
      exact ⟨⟨(x, F x), rfl⟩, rfl⟩
  · intro x y
    change y = F x ↔ _
    rw [IsHausdorff.eq_iff_smodEq (I := I)]
    apply forall_congr'
    intro n
    rw [← red n x]
    rfl
  · intro L
    constructor
    · intro heq
      have van (x : X) : L (x, F x) = 0 := by
        rw [← LinearMap.mem_ker, ← heq]
        rfl
      constructor
      · intro y hy
        rw [← LinearMap.mem_ker, ← heq] at hy
        exact (show y = F 0 from hy).trans (map_zero F)
      · intro n x y h
        rw [← red n x] at h
        have hy : y - F x ∈ (I ^ n • ⊤ : Submodule R Y) :=
          (Submodule.Quotient.eq _).mp h
        have hm := smul_top_le_comap_smul_top (I ^ n) (L.comp (LinearMap.inr R X Y)) hy
        change L (0, y - F x) ∈ (I ^ n • ⊤ : Submodule R Z) at hm
        rw [diff, van] at hm
        exact SModEq.sub_mem.mpr hm
    · rintro ⟨vertical, kill⟩
      have van (x : X) : L (x, F x) = 0 :=
        IsHausdorff.haus' (I := I) _ fun n => kill n x (F x) (red n x)
      apply Submodule.ext
      rintro ⟨x, y⟩
      rw [LinearMap.mem_ker]
      change y = F x ↔ _
      constructor
      · rintro rfl
        exact van x
      · intro h
        apply sub_eq_zero.mp
        exact vertical _ (by rw [diff, h, van, sub_self])
  · intro F' hF
    apply LinearMap.ext
    intro x
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    exact (hF.1 n x).trans (red n x).symm
