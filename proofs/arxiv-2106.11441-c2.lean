import OMAStatements.S_arxiv_2106_11441_c2
import Mathlib.Topology.Continuous

open OMA.S_arxiv_2106_11441_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11441_c2.main := by
  intro P T X I _ E f _ L Y s hL hs dis ht fix
  refine ⟨fun i => L i ∘ s i, fun i => (hL i).comp (hs i), ?_, ?_, ?_⟩
  · intro z i j hij
    exact dis i j (s i z) (s j z) ((ht i z).1.trans (ht j z).1.symm)
      hij ((ht i z).2.trans (ht j z).2.symm)
  · intro i z hz
    change L i (s i z) = _
    rw [(fix i z hz).2.2]
    exact (fix i z hz).1
  · intro i z
    exact Prod.ext rfl (ht i z).2.symm
