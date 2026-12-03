import OMAStatements.S_mo_371104
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_371104.main := by
  intro X _ _ _ F _ f g
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x b hb
    obtain ⟨a, ha, hba⟩ := lt_sSup_iff.mp hb
    have hU : IsOpen (closure {y | f y ≤ a})ᶜ := isClosed_closure.isOpen_compl
    filter_upwards [hU.mem_nhds ha] with y hy
    exact lt_of_lt_of_le hba (le_sSup hy)
  · intro x
    apply sSup_le
    intro a ha
    by_contra h
    exact ha (subset_closure (le_of_lt (lt_of_not_ge h)))
  · intro h ⟨hh, hle⟩ x
    apply le_of_forall_lt_imp_le_of_dense
    intro a ha
    apply le_sSup
    intro hx
    rw [mem_closure_iff] at hx
    obtain ⟨y, hy1, hy2⟩ := hx {y | a < h y} (hh.isOpen_preimage a) ha
    have : h y ≤ a := le_trans (hle y) hy2
    exact absurd hy1 (not_lt.mpr this)
