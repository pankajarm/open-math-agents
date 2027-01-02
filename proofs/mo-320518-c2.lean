import OMAStatements.S_mo_320518_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Choose

open OMA.S_mo_320518_c2

theorem OMA.solution : type_of% @OMA.S_mo_320518_c2.main := by
  intro R S M V Γ _ _ _ _ _ _ _ _ ι σ Φ j ρ γ δ T inj hs hm hj hd hg hp
  have fixed (x : V) : Φ (j x) = j x := (hm _).mpr ⟨x,rfl⟩
  have val (x y z : V) : ∃ r, ι r = T (j x) (j y) (j z) := by
    apply (hs _).mp
    rw [← hp, fixed, fixed, fixed]
  choose u hu using val
  let w (x y : V) : V →ₗ[R] R :=
    { toFun := u x y
      map_add' := by intro z z'; apply inj; simp [hu]
      map_smul' := by intro r z; apply inj; simp [hu]; rw [← smul_eq_mul, map_smul, hu] }
  let b (x : V) : V →ₗ[R] V →ₗ[R] R :=
    { toFun := w x
      map_add' := by intro y y'; ext z; apply inj; simp [w,hu]
      map_smul' := by intro r y; ext z; apply inj; simp [w,hu]; rw [← smul_eq_mul, map_smul, hu] }
  let t : V →ₗ[R] V →ₗ[R] V →ₗ[R] R :=
    { toFun := b
      map_add' := by intro x x'; ext y z; apply inj; simp [b,w,hu]
      map_smul' := by intro r x; ext y z; apply inj; simp [b,w,hu]; rw [← smul_eq_mul, map_smul, hu] }
  have ht : ∀ x y z, ι (t x y z) = T (j x) (j y) (j z) := hu
  refine ⟨t,⟨ht,?_,?_⟩,?_⟩
  · intro g x y z
    apply inj
    rw [ht,hj,hj,hj,hg,← ht,hd]
  · intro a x y
    constructor
    · apply inj; rw [ht, map_zero]; exact (a _ _).1
    · apply inj; rw [ht, map_zero]; exact (a _ _).2
  · rintro v ⟨hv,_⟩
    ext x y z
    apply inj
    rw [hv, ht]
