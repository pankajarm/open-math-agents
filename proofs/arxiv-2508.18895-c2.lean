import OMAStatements.S_arxiv_2508_18895_c2

open OMA.S_arxiv_2508_18895_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_18895_c2.main := by
  intro C D F h x
  obtain ⟨p,q,f,hp,hf,ef,⟨A,eqA,fixA,natA⟩,⟨u,eu,hu,factor⟩⟩ := h x
  obtain ⟨v,hv,uv⟩ := factor x f hf
  obtain ⟨e,rfl⟩ := F.full v hv
  refine ⟨q,e,?_,?_⟩
  · intro y z a ea b
    obtain ⟨l,hl⟩ := hp (F.map a) (F.preserves a ea) (D.comp u (F.map b))
    obtain ⟨w,hw,uw⟩ := factor y (A y l) (eqA y l)
    obtain ⟨s,rfl⟩ := F.full w hw
    refine ⟨s,F.faithful (eu _ _ ?_)⟩
    rw [F.mult, ← D.assoc, uw, ← natA, hl]
    exact fixA _ _ (F.closed _ _ hu (F.equivariant b))
  · intro y b c he
    apply F.faithful
    apply ef
    rw [← uv, D.assoc, D.assoc, ← F.mult, ← F.mult, he]
