import OMAStatements.S_mo_298883_c2
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_298883_c2

theorem OMA.solution : type_of% @OMA.S_mo_298883_c2.main := by
  intro M _ _ X
  constructor
  · let f : {d : M →ₗ[ℂ] M // Diff X d} → {T : M →ₗ[ℂ] M // Shift X T} :=
      fun d => ⟨X.toLinearMap.comp d.val, by
        intro m
        change X (d.val (X m)) = X (X (d.val m)) + X m
        rw [d.property m, map_add]⟩
    let g : {T : M →ₗ[ℂ] M // Shift X T} → {d : M →ₗ[ℂ] M // Diff X d} :=
      fun T => ⟨X.symm.toLinearMap.comp T.val, by
        intro m
        change X.symm (T.val (X m)) = X (X.symm (T.val m)) + m
        rw [T.property m, map_add, X.symm_apply_apply, X.symm_apply_apply, X.apply_symm_apply]⟩
    refine ⟨⟨f, g, ?_, ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    · intro d
      exact Subtype.ext (LinearMap.ext fun m => X.symm_apply_apply (d.val m))
    · intro T
      exact Subtype.ext (LinearMap.ext fun m => X.apply_symm_apply (T.val m))
  intro T hT n
  have mem (k : ℤ) (m : M) : m ∈ relations T k ↔ ∃ y, T y - (k : ℂ) • y = m := Iff.rfl
  constructor
  · have hs (m : M) : X (T m - (n : ℂ) • m) = T (X m) - ((n+1 : ℤ) : ℂ) • X m := by
      rw [hT m, map_sub, map_smul, Int.cast_add, Int.cast_one, add_smul, one_smul]
      abel
    have hmap : (relations T n).map X.toLinearMap = relations T (n+1) := by
      ext m
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨y,rfl⟩ := (mem n v).mp hv
        exact (mem _ _).mpr ⟨X y, (hs y).symm⟩
      · intro hm
        obtain ⟨y,rfl⟩ := (mem _ _).mp hm
        refine ⟨_, (mem n _).mpr ⟨X.symm y, rfl⟩, ?_⟩
        change X (T (X.symm y) - (n : ℂ) • X.symm y) = T y - ((n+1 : ℤ) : ℂ) • y
        simpa only [X.apply_symm_apply] using hs (X.symm y)
    exact ⟨Submodule.Quotient.equiv _ _ X hmap, fun m => rfl⟩
  intro V _ _ a
  constructor
  · intro ha
    have hk : relations T n ≤ LinearMap.ker a := by
      intro m hm
      obtain ⟨y, rfl⟩ := (mem n m).mp hm
      rw [LinearMap.mem_ker, map_sub, map_smul, ha, sub_self]
    refine ⟨(relations T n).liftQ a hk, fun _ => rfl, ?_⟩
    intro b hb
    apply LinearMap.ext
    intro z
    obtain ⟨m, rfl⟩ := (relations T n).mkQ_surjective z
    exact hb m
  · rintro ⟨b, hb, _⟩ m
    have hz : (relations T n).mkQ (T m - (n : ℂ) • m) = 0 := by
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((mem n _).mpr ⟨m, rfl⟩)
    have hz' := congrArg b hz
    rw [hb, map_sub, map_smul, map_zero, sub_eq_zero] at hz'
    exact hz'
