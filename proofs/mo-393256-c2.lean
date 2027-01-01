import OMAStatements.S_mo_393256_c2
import Mathlib.Topology.Defs.Basic

open OMA.S_mo_393256_c2

theorem OMA.solution : type_of% @OMA.S_mo_393256_c2.main := by
  rintro S D L R E _ _ _ _ _ i p r hp bad slice proj extend ⟨f,g,hf,hg,left⟩
  have hq : Continuous (fun z => f (p z,r)) := by
    constructor
    intro U hu
    exact hp.isOpen_preimage _ (slice.isOpen_preimage _ (hf.isOpen_preimage _ hu))
  obtain ⟨F,cF,bound⟩ := extend _ hq
  apply bad
  refine ⟨fun z => (g (F z)).1, ?_, ?_⟩
  · constructor
    intro U hu
    exact cF.isOpen_preimage _ (hg.isOpen_preimage _ (proj.isOpen_preimage _ hu))
  · intro z
    change (g (F (i z))).1 = p z
    rw [bound,left]
