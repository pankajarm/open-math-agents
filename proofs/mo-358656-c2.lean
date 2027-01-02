import OMAStatements.S_mo_358656_c2
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

open IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_358656_c2.main := by
  intro R M _ _ _ _ _ P m
  have ann (gen : ∀ x : M, ∃ a : R, a • m = x) (b : R) :
      (∀ x : M, b • x = 0) ↔ b • m = 0 := by
    refine ⟨fun h => h m, ?_⟩
    intro h x
    obtain ⟨a,rfl⟩ := gen x
    rw [smul_comm, h, smul_zero]
  constructor
  · rintro ⟨fiber,supp⟩
    let f : R →ₗ[R] M := LinearMap.toSpanSingleton R M m
    have gen : Function.Surjective f := by
      rw [← LinearMap.range_eq_top, ← top_le_iff]
      apply Submodule.le_of_le_smul_of_le_jacobson_bot
        Module.Finite.fg_top (maximalIdeal_le_jacobson _)
      intro x _
      obtain ⟨a,ha⟩ := fiber x
      exact Submodule.mem_sup.mpr
        ⟨a • m, ⟨a,rfl⟩, x - a • m, ha, add_sub_cancel _ _⟩
    have ker : P = LinearMap.ker f := by
      ext b
      rw [supp b, ann gen b, LinearMap.mem_ker]
      rfl
    refine ⟨(Submodule.quotEquivOfEq _ _ ker).trans
      (f.quotKerEquivOfSurjective gen), ?_⟩
    intro a
    change (f.quotKerEquivOfSurjective gen)
      (Submodule.quotEquivOfEq _ _ ker (Submodule.Quotient.mk a)) = f a
    rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  · rintro ⟨e,h⟩
    have gen (x : M) : ∃ a : R, a • m = x := by
      obtain ⟨y,rfl⟩ := e.surjective x
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨a,(h a).symm⟩
    constructor
    · intro x
      obtain ⟨a,rfl⟩ := gen x
      exact ⟨a, by rw [sub_self]; exact Submodule.zero_mem _⟩
    · intro a
      rw [ann gen, ← h a, map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]
