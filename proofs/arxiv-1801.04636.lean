import OMAStatements.S_arxiv_1801_04636
import Mathlib

open Set Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_1801_04636.main := by
  intro M _ _ K hK hinv f hf t
  constructor
  · rintro y ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    obtain ⟨z, -, hz⟩ := hK.exists_isMinOn ⟨x, hx.1⟩ hf.continuousOn
    show limsup _ atTop ≤ t
    apply Filter.limsup_le_of_le
    · apply Filter.IsBoundedUnder.isCoboundedUnder_le
      exact Filter.isBoundedUnder_of ⟨f z, fun n => hz (hinv x hx.1 n)⟩
    · exact Filter.Eventually.of_forall (fun n => hx.2 n)
  · rintro y ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, ciSup_le (fun n => hx.2 n)⟩
