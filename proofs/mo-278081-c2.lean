import OMAStatements.S_mo_278081_c2
import Mathlib

namespace W4_278081

/-- A finitely generated abelian group is finite iff its `ℤ`-rank is zero. -/
lemma finite_iff_finrank_zero (Q : Type) [AddCommGroup Q] [Module.Finite ℤ Q] :
    Finite Q ↔ Module.finrank ℤ Q = 0 := by
  rw [Module.finrank_eq_zero_iff_isTorsion]
  constructor
  · intro hQ x
    have hx : (Nat.card Q : ℤ) • x = 0 := by
      rw [natCast_zsmul]; exact card_nsmul_eq_zero'
    refine ⟨⟨(Nat.card Q : ℤ), ?_⟩, hx⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact_mod_cast (Nat.card_pos (α := Q)).ne'
  · intro h
    exact Module.finite_of_fg_torsion Q h

lemma index_iff (G : Type) [AddCommGroup G] [AddGroup.FG G] (H : AddSubgroup G) :
    H.index ≠ 0 ↔ Module.finrank ℤ H = Module.finrank ℤ G := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  set N := H.toIntSubmodule with hN
  have hrn := Submodule.finrank_quotient_add_finrank N
  have hH : Module.finrank ℤ H = Module.finrank ℤ N := rfl
  rw [AddSubgroup.index_ne_zero_iff_finite, hH]
  have hq : Finite (G ⧸ H) ↔ Finite (G ⧸ N) := Iff.rfl
  rw [hq, finite_iff_finrank_zero]
  omega

end W4_278081

theorem OMA.solution : type_of% @OMA.S_mo_278081_c2.main := by
  intro G _ _ H
  refine ⟨W4_278081.index_iff G H, ?_⟩
  rintro ⟨e⟩
  rw [W4_278081.index_iff G H]
  exact e.toIntLinearEquiv.finrank_eq
