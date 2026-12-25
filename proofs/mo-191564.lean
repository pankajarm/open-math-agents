import OMAStatements.S_mo_191564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_191564.main := by
  intro k _ A0 B0 H1 A1 B1 _ _ _ _ _ _ _ _ _ _ f0 i p f1 e0 e1 e2
  have k0 : LinearMap.ker i = LinearMap.range f0 := LinearMap.exact_iff.1 e0
  have k1 : LinearMap.ker p = LinearMap.range i := LinearMap.exact_iff.1 e1
  have k2 : LinearMap.ker f1 = LinearMap.range p := LinearMap.exact_iff.1 e2
  refine ⟨⟨(LinearMap.range f0).liftQ i k0.ge,
    p.codRestrict (LinearMap.ker f1) (fun x => (e2 (p x)).2 ⟨x, rfl⟩), ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ k0.le
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := (e2 y).1 hy
    exact ⟨x, Subtype.ext hx⟩
  · intro x
    rw [Submodule.range_liftQ, ← k1, LinearMap.mem_ker, Subtype.ext_iff]
    rfl
  · rw [← LinearMap.ker_eq_bot, ← LinearMap.range_eq_top, k0, ← k2, LinearMap.range_eq_bot,
      LinearMap.ker_eq_top]
  · intro _ _
    haveI : IsNoetherian k H1 := isNoetherian_of_range_eq_ker i p k1.symm
    have r1 := LinearMap.finrank_range_add_finrank_ker i
    have r2 := LinearMap.finrank_range_add_finrank_ker p
    have r3 := LinearMap.finrank_range_add_finrank_ker f1
    rw [k0] at r1
    rw [k1] at r2
    rw [k2] at r3
    refine ⟨by omega, ?_⟩
    rintro (h | h)
    · have : Module.finrank k (LinearMap.range f0) ≠ 0 := fun h0 =>
        h (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h0))
      omega
    · have : Module.finrank k (LinearMap.range f1) ≠ 0 := fun h0 =>
        h (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h0))
      omega
