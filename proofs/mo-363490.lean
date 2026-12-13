import OMAStatements.S_mo_363490
import Mathlib

namespace OMA.W2694

open OMA.S_mo_363490

theorem skew {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (ω : altBilin R M) (x y : M) : ω.1 x y = - ω.1 y x := by
  have h := ω.2 (x + y)
  have hx := ω.2 x
  have hy := ω.2 y
  change ω.1 (x + y) (x + y) = 0 at h
  simp only [map_add, LinearMap.add_apply] at h
  change ω.1 x x = 0 at hx
  change ω.1 y y = 0 at hy
  rw [hx, hy] at h
  linear_combination h

variable (R : Type) [CommRing R] (V : Type) [AddCommGroup V] [Module R V]
  (U : Type) [AddCommGroup U] [Module R U]

def fwd : altBilin R (V × U) →ₗ[R] altBilin R V × (V →ₗ[R] U →ₗ[R] R) × altBilin R U where
  toFun ω :=
    (⟨ω.1.compl₁₂ (LinearMap.inl R V U) (LinearMap.inl R V U), fun x => ω.2 (x, 0)⟩,
     ω.1.compl₁₂ (LinearMap.inl R V U) (LinearMap.inr R V U),
     ⟨ω.1.compl₁₂ (LinearMap.inr R V U) (LinearMap.inr R V U), fun x => ω.2 (0, x)⟩)
  map_add' a b := by
    ext <;> simp
  map_smul' r a := by
    ext <;> simp

def bwdFun (t : altBilin R V × (V →ₗ[R] U →ₗ[R] R) × altBilin R U) :
    (V × U) →ₗ[R] (V × U) →ₗ[R] R :=
  t.1.1.compl₁₂ (LinearMap.fst R V U) (LinearMap.fst R V U)
  + t.2.1.compl₁₂ (LinearMap.fst R V U) (LinearMap.snd R V U)
  - (t.2.1.compl₁₂ (LinearMap.fst R V U) (LinearMap.snd R V U)).flip
  + t.2.2.1.compl₁₂ (LinearMap.snd R V U) (LinearMap.snd R V U)

theorem bwdFun_apply (t : altBilin R V × (V →ₗ[R] U →ₗ[R] R) × altBilin R U) (x y : V × U) :
    bwdFun R V U t x y = t.1.1 x.1 y.1 + t.2.1 x.1 y.2 - t.2.1 y.1 x.2 + t.2.2.1 x.2 y.2 := by
  simp [bwdFun]

def bwd : altBilin R V × (V →ₗ[R] U →ₗ[R] R) × altBilin R U →ₗ[R] altBilin R (V × U) where
  toFun t := ⟨bwdFun R V U t, fun x => by
    change bwdFun R V U t x x = 0
    rw [bwdFun_apply]
    have h1 : t.1.1 x.1 x.1 = 0 := t.1.2 x.1
    have h2 : t.2.2.1 x.2 x.2 = 0 := t.2.2.2 x.2
    rw [h1, h2]; ring⟩
  map_add' a b := by
    apply Subtype.ext
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change bwdFun R V U (a + b) x y = bwdFun R V U a x y + bwdFun R V U b x y
    simp only [bwdFun_apply]
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, LinearMap.add_apply]
    ring
  map_smul' r a := by
    apply Subtype.ext
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change bwdFun R V U (r • a) x y = r * bwdFun R V U a x y
    simp only [bwdFun_apply]
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

def theEquiv : altBilin R (V × U) ≃ₗ[R] altBilin R V × (V →ₗ[R] U →ₗ[R] R) × altBilin R U :=
  LinearEquiv.ofLinearMap (fwd R V U) (bwd R V U)
    (by
      apply LinearMap.ext
      intro t
      ext <;> simp [fwd, bwd, bwdFun_apply])
    (by
      apply LinearMap.ext
      intro ω
      apply Subtype.ext
      refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
      change bwdFun R V U (fwd R V U ω) x y = ω.1 x y
      rw [bwdFun_apply]
      have hx : x = (x.1, 0) + (0, x.2) := by simp
      have hy : y = (y.1, 0) + (0, y.2) := by simp
      have hs := skew ω (0, x.2) (y.1, 0)
      conv_rhs => rw [hx, hy]
      simp only [map_add, LinearMap.add_apply]
      simp [fwd, hs]
      ring)

end OMA.W2694

open OMA.S_mo_363490 in
theorem OMA.solution : type_of% @OMA.S_mo_363490.main := by
  intro R _ V _ _ U _ _ H ρV ρU
  refine ⟨OMA.W2694.theEquiv R V U, ?_, ?_, ?_, ?_⟩
  · intro ω v₁ v₂; rfl
  · intro ω v u; rfl
  · intro ω u₁ u₂; rfl
  · intro h ω
    ext <;> simp [OMA.W2694.theEquiv, OMA.W2694.fwd, pullbackAlt, pullbackBil]
