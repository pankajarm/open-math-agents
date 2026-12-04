import OMAStatements.S_arxiv_1902_09642
import Mathlib

theorem OMA.W200.julia_closed09642 (R : OnePoint ℂ → OnePoint ℂ) :
    IsClosed (OMA.S_arxiv_1902_09642.julia R) := by
  unfold OMA.S_arxiv_1902_09642.julia
  apply isClosed_compl_iff.mpr
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨U, hU, hzU, hE⟩
  exact ⟨U, fun w hw => ⟨U, hU, hw, hE⟩, hU, hzU⟩

theorem OMA.W200.inv09642 (g : OMA.S_arxiv_1902_09642.Rotation) :
    (∀ z, g.val.2 (g.val.1 z) = z) ∧ (∀ z, g.val.1 (g.val.2 z) = z) := by
  obtain ⟨h, hh⟩ := g.property
  rw [← hh]
  simp only [OMA.S_arxiv_1902_09642.evaluation]
  exact ⟨fun z => inv_smul_smul _ z, fun z => smul_inv_smul _ z⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_09642.main := by
  intro R _
  set J := OMA.S_arxiv_1902_09642.julia R with hJdef
  have hJ : IsClosed J := OMA.W200.julia_closed09642 R
  have heq : OMA.S_arxiv_1902_09642.symmetries R =
      ⋂ z ∈ J, ({g : OMA.S_arxiv_1902_09642.Rotation | g.val.1 z ∈ J} ∩
        {g | g.val.2 z ∈ J}) := by
    ext g
    obtain ⟨h1, h2⟩ := OMA.W200.inv09642 g
    simp only [OMA.S_arxiv_1902_09642.symmetries, Set.mem_ofPred_eq, Set.mem_iInter,
      Set.mem_inter_iff]
    rw [← hJdef]
    constructor
    · intro hg z hz
      refine ⟨hg ▸ Set.mem_image_of_mem _ hz, ?_⟩
      rw [← hg] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [h1]
      exact hw
    · intro hg
      apply Set.Subset.antisymm
      · rintro _ ⟨w, hw, rfl⟩
        exact (hg w hw).1
      · intro z hz
        exact ⟨_, (hg z hz).2, h2 z⟩
  rw [heq]
  refine isClosed_biInter fun z _ => IsClosed.inter ?_ ?_
  · exact hJ.preimage ((continuous_apply z).comp (continuous_fst.comp continuous_subtype_val))
  · exact hJ.preimage ((continuous_apply z).comp (continuous_snd.comp continuous_subtype_val))
