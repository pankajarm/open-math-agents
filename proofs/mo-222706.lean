import OMAStatements.S_mo_222706
import Mathlib

namespace OMA.P222706

universe u

theorem abcd_of_cyclic (R : Type u) [Ring R] (h : OMA.S_mo_222706.AllFiniteCyclic R) :
    ∃ a b c d : R, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1 := by
  obtain ⟨m, hm⟩ := h (R × R)
  have h1 : ((1 : R), (0 : R)) ∈ Submodule.span R {m} := by rw [hm]; trivial
  have h2 : ((0 : R), (1 : R)) ∈ Submodule.span R {m} := by rw [hm]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp h2
  refine ⟨m.1, m.2, c, d, ?_, ?_, ?_, ?_⟩
  · have := congrArg Prod.fst hc; simpa using this
  · have := congrArg Prod.snd hc; simpa using this
  · have := congrArg Prod.fst hd; simpa using this
  · have := congrArg Prod.snd hd; simpa using this

theorem cyclic_of_abcd (R : Type u) [Ring R]
    (h : ∃ a b c d : R, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1) :
    OMA.S_mo_222706.AllFiniteCyclic R := by
  obtain ⟨a, b, c, d, hca, hcb, hda, hdb⟩ := h
  intro M _ _ _
  have key : ∀ S : Finset M, ∃ m : M, Submodule.span R {m} = Submodule.span R (S : Set M) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert x S _ ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨a • x + b • y, ?_⟩
      rw [Finset.coe_insert, Submodule.span_insert, ← hy]
      apply le_antisymm
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)))
          (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)))
      · apply sup_le
        · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
          refine ⟨c, ?_⟩
          rw [smul_add, smul_smul, smul_smul, hca, hcb, one_smul, zero_smul, add_zero]
        · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
          refine ⟨d, ?_⟩
          rw [smul_add, smul_smul, smul_smul, hda, hdb, one_smul, zero_smul, zero_add]
  obtain ⟨S, hS⟩ := (Module.finite_def.mp ‹Module.Finite R M›)
  obtain ⟨m, hm⟩ := key S
  exact ⟨m, hm.trans hS⟩

theorem abcd_iff_retract (R : Type u) [Ring R] :
    (∃ a b c d : R, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1) ↔
      ∃ (p : R →ₗ[R] R × R) (s : R × R →ₗ[R] R), p.comp s = LinearMap.id := by
  constructor
  · rintro ⟨a, b, c, d, hca, hcb, hda, hdb⟩
    refine ⟨LinearMap.toSpanSingleton R (R × R) (a, b),
      LinearMap.coprod (LinearMap.toSpanSingleton R R c) (LinearMap.toSpanSingleton R R d), ?_⟩
    apply LinearMap.prod_ext
    · apply LinearMap.ext_ring
      simp [hca, hcb]
    · apply LinearMap.ext_ring
      simp [hda, hdb]
  · rintro ⟨p, s, hps⟩
    refine ⟨(p 1).1, (p 1).2, s (1, 0), s (0, 1), ?_, ?_, ?_, ?_⟩
    · have e := congrArg Prod.fst (LinearMap.congr_fun hps (1, 0))
      have e2 : p (s (1, 0)) = s (1, 0) • p 1 := by
        rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
      rw [LinearMap.comp_apply, e2] at e
      simpa using e
    · have e := congrArg Prod.snd (LinearMap.congr_fun hps (1, 0))
      have e2 : p (s (1, 0)) = s (1, 0) • p 1 := by
        rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
      rw [LinearMap.comp_apply, e2] at e
      simpa using e
    · have e := congrArg Prod.fst (LinearMap.congr_fun hps (0, 1))
      have e2 : p (s (0, 1)) = s (0, 1) • p 1 := by
        rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
      rw [LinearMap.comp_apply, e2] at e
      simpa using e
    · have e := congrArg Prod.snd (LinearMap.congr_fun hps (0, 1))
      have e2 : p (s (0, 1)) = s (0, 1) • p 1 := by
        rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
      rw [LinearMap.comp_apply, e2] at e
      simpa using e

theorem abcd_op (R : Type u) [Ring R] :
    (∃ a b c d : R, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1) ↔
      (∃ a b c d : Rᵐᵒᵖ, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1) := by
  constructor
  · rintro ⟨a, b, c, d, hca, hcb, hda, hdb⟩
    refine ⟨MulOpposite.op c, MulOpposite.op d, MulOpposite.op a, MulOpposite.op b, ?_, ?_, ?_, ?_⟩
    · rw [← MulOpposite.op_mul, hca, MulOpposite.op_one]
    · rw [← MulOpposite.op_mul, hda, MulOpposite.op_zero]
    · rw [← MulOpposite.op_mul, hcb, MulOpposite.op_zero]
    · rw [← MulOpposite.op_mul, hdb, MulOpposite.op_one]
  · rintro ⟨a, b, c, d, hca, hcb, hda, hdb⟩
    refine ⟨c.unop, d.unop, a.unop, b.unop, ?_, ?_, ?_, ?_⟩
    · rw [← MulOpposite.unop_mul, hca, MulOpposite.unop_one]
    · rw [← MulOpposite.unop_mul, hda, MulOpposite.unop_zero]
    · rw [← MulOpposite.unop_mul, hcb, MulOpposite.unop_zero]
    · rw [← MulOpposite.unop_mul, hdb, MulOpposite.unop_one]

theorem cyclic_iff (R : Type u) [Ring R] :
    OMA.S_mo_222706.AllFiniteCyclic R ↔
      ∃ a b c d : R, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1 :=
  ⟨abcd_of_cyclic R, cyclic_of_abcd R⟩

end OMA.P222706

theorem OMA.solution : type_of% @OMA.S_mo_222706.main := by
  intro R _
  refine ⟨(OMA.P222706.cyclic_iff R).trans (OMA.P222706.abcd_iff_retract R), ?_⟩
  rw [OMA.P222706.cyclic_iff, OMA.P222706.cyclic_iff]
  exact OMA.P222706.abcd_op R
