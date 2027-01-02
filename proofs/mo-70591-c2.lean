import OMAStatements.S_mo_70591_c2
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Nilpotent.Defs

open Module

theorem OMA.solution : type_of% @OMA.S_mo_70591_c2.main := by
  intro R _ p hp A B A' B' _ _ _ _ _ _ _ _ _ f
  have fixed {X : Type} [AddCommGroup X] [Module R X] (x : X) (h : p • x = x) : x = 0 := by
    obtain ⟨n,hn⟩ := hp
    have he (i : ℕ) : p ^ i • x = x := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, mul_smul, h, ih]
    rw [← he n, hn, zero_smul]
  constructor
  · rintro ⟨hf, _⟩
    have zeroA (y : B') : (f (0,y)).1 = 0 := by
      apply fixed
      change (p • f (0,y)).1 = _
      rw [← map_smul, Prod.smul_mk, smul_zero, hf]
    have zeroB (x : Dual R A') : (f (x,0)).2 = 0 := by
      apply fixed
      have he := congrArg Prod.snd (hf x 0)
      rw [smul_zero] at he
      exact he.symm
    let u : Dual R A' →ₗ[R] Dual R A :=
      (LinearMap.fst R _ _).comp (f.comp (LinearMap.inl R _ _))
    let b : B' →ₗ[R] B := (LinearMap.snd R _ _).comp (f.comp (LinearMap.inr R _ _))
    let a : A →ₗ[R] A' :=
      (evalEquiv R A').symm.toLinearMap.comp (u.dualMap.comp (Dual.eval R A))
    have dual (x : Dual R A') : x.comp a = u x := by
      apply LinearMap.ext
      intro z
      change x ((evalEquiv R A').symm (u.dualMap (Dual.eval R A z))) = u x z
      rw [apply_evalEquiv_symm_apply]
      rfl
    have pair (x y) : f (x,y) = (x.comp a, b y) := by
      rw [dual, show (x,y) = (x,0) + (0,y) by simp, map_add]
      apply Prod.ext
      · rw [Prod.fst_add, zeroA, add_zero]
        rfl
      · rw [Prod.snd_add, zeroB, zero_add]
        rfl
    refine ⟨(a,b), pair, ?_⟩
    rintro ⟨c,d⟩ h
    refine Prod.ext (LinearMap.ext fun z => ?_) (LinearMap.ext fun y => ?_)
    · apply (evalEquiv R A').injective
      apply LinearMap.ext
      intro x
      exact LinearMap.congr_fun (congrArg Prod.fst ((h x 0).symm.trans (pair x 0))) z
    · exact congrArg Prod.snd ((h 0 y).symm.trans (pair 0 y))
  · rintro ⟨⟨a,b⟩, h, _⟩
    constructor
    · intro x y
      rw [h,h,map_smul]
    · intro x y
      rw [h,h]
      rfl
