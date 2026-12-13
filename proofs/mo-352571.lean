import OMAStatements.S_mo_352571
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_352571

theorem divF_zero (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (r : R) :
    divFiltration R M r 0 = ⊤ := by
  unfold divFiltration; exact Ordinal.limitRecOn_zero _ _ _

theorem divF_succ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (r : R)
    (o : Ordinal.{0}) :
    divFiltration R M r (o + 1) = (divFiltration R M r o).map (mulBy R M r) := by
  unfold divFiltration; exact Ordinal.limitRecOn_add_one _ _ _ _

theorem divF_limit (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (r : R)
    (o : Ordinal.{0}) (h : Order.IsSuccLimit o) :
    divFiltration R M r o = ⨅ b : {b : Ordinal.{0} // b < o}, divFiltration R M r b.1 := by
  unfold divFiltration; exact Ordinal.limitRecOn_limit _ _ _ _ h

theorem divF_le (R M N : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (r : R) (φ : M →ₗ[R] N) (α : Ordinal.{0}) :
    (divFiltration R M r α).map φ ≤ divFiltration R N r α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [divF_zero R N]; exact le_top
  | add_one o ih =>
    rw [divF_succ R M, divF_succ R N]
    have hc : φ.comp (mulBy R M r) = (mulBy R N r).comp φ := by
      ext m; simp [mulBy]
    rw [← Submodule.map_comp, hc, Submodule.map_comp]
    exact Submodule.map_mono ih
  | limit o ho ih =>
    rw [divF_limit R M r o ho, divF_limit R N r o ho]
    exact le_iInf fun b => (Submodule.map_mono (iInf_le _ b)).trans (ih b.1 b.2)

end OMA.S_mo_352571

theorem OMA.solution : type_of% @OMA.S_mo_352571.main := by
  intro R M N _ _ _ _ _ r φ α
  exact OMA.S_mo_352571.divF_le R M N r φ α
