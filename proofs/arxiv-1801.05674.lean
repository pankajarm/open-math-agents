import OMAStatements.S_arxiv_1801_05674
import Mathlib

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_05674.main) := by
  intro h
  have h1 := h ℚ ℚ ⟨inferInstance, inferInstance⟩
  have hj : Ring.jacobson ℚ = ⊥ := le_bot_iff.mp (Ring.jacobson_le_of_isMaximal ⊥)
  have hz : Limits.IsZero (ModuleCat.of ℚ (↥(Ring.jacobson ℚ))) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    constructor
    intro a b
    have ha := (Submodule.mem_bot ℚ).1 (hj.le a.2)
    have hb := (Submodule.mem_bot ℚ).1 (hj.le b.2)
    exact Subtype.ext (ha.trans hb.symm)
  rw [(injectiveDimension_eq_bot_iff _).2 hz] at h1
  have hnz : ¬ Limits.IsZero (ModuleCat.of ℚ ℚ) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    intro hs
    exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)
  have hle : projectiveDimension (ModuleCat.of ℚ ℚ) ≤ OMA.S_arxiv_1801_05674.leftGlobalDimension ℚ :=
    le_iSup (fun M : ModuleCat.{0} ℚ => projectiveDimension M) (ModuleCat.of ℚ ℚ)
  rw [← h1, le_bot_iff, projectiveDimension_eq_bot_iff] at hle
  exact hnz hle
