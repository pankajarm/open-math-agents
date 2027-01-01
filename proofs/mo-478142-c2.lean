import OMAStatements.S_mo_478142_c2
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Group.Idempotent

open OMA.S_mo_478142_c2

theorem OMA.solution : type_of% @OMA.S_mo_478142_c2.main := by
  intro R _ I _ m e hm hp he
  have hem : e ∈ I := by
    apply Ideal.pow_le_self hm.ne'
    rw [hp]
    exact Ideal.mem_span_singleton_self _
  have eq (M : Type) [AddCommGroup M] [Module R M] (x : M) :
      Torsion I x ↔ e • x = 0 := by
    constructor
    · rintro ⟨n, hn⟩
      have h : e ^ (n + 1) ∈ I ^ n :=
        Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.pow_mem_pow hem (n + 1))
      rw [he.pow_succ_eq] at h
      exact hn e h
    · intro hx
      refine ⟨m, ?_⟩
      rw [hp]
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [mul_smul, hx, smul_zero]
  have proj (M : Type) [AddCommGroup M] [Module R M] (x : M) :
      Torsion I ((1 - e) • x) := by
    apply (eq M _).mpr
    rw [← mul_smul, mul_sub, mul_one, he.eq, sub_self, zero_smul]
  constructor
  · intro M _ _ x
    refine ⟨eq M x, ⟨?_, ?_⟩, ?_⟩
    · intro hx
      exact ⟨x, by rw [sub_smul, one_smul, (eq M x).mp hx, sub_zero]⟩
    · rintro ⟨y, rfl⟩
      exact proj M y
    · rintro r ⟨n, hn⟩
      exact ⟨n, fun a ha => by rw [← mul_smul]; exact hn _ ((I ^ n).mul_mem_right r ha)⟩
  · intro M N P _ _ _ _ _ _ f g h y hy
    constructor
    · intro hgy
      obtain ⟨x, hx⟩ := (h y).mp hgy
      exact ⟨(1 - e) • x, proj M x, by rw [map_smul, hx, sub_smul, one_smul,
        (eq N y).mp hy, sub_zero]⟩
    · rintro ⟨x, _, hx⟩
      exact (h y).mpr ⟨x, hx⟩
