import OMAStatements.S_arxiv_2008_07289_c2
open OMA.S_arxiv_2008_07289_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_07289_c2.main := by
  intro X K _ _ S V a z w g
  have deriv (u : X → K) (h : S.reg u) :
      S.D (fun x => z x * u x) =
        fun x => a x * (z x * u x) + z x * S.D u x := by
    funext x
    rw [S.mulD z u g.rz h, g.dz, mul_assoc]
  have op (n : ℕ) (E : K) (u : X → K) (h : S.reg u) (x : X) :
      modeOp S V a n E (fun t => z t * u t) x =
        z x * modeOp S V (fun _ => 0) n E u x := by
    unfold modeOp
    rw [deriv u h, S.addD _ _ (S.mul _ _ g.ra (S.mul _ _ g.rz h))
      (S.mul _ _ g.rz (S.smoothD u h)), deriv _ (S.smoothD u h)]
    simp only [zero_mul, S.zeroD]
    ring
  have tail (u : X → K) (h : S.reg u) (x : X) (hx : S.tail x) :
      S.D (fun t => z t * u t) x = S.D u x := by
    rw [deriv u h]
    simp [(g.ends x hx).1, (g.ends x hx).2]
  have nz (x : X) : z x ≠ 0 := by
    intro h
    have := g.inv x
    simp [h] at this
  refine ⟨op, ?_, by ring, by ring, by ring, ?_⟩
  · intro k E
    constructor
    · rintro ⟨n,u,hn,h,j,⟨x,hx⟩,eq,b⟩
      let v := fun t => w t * u t
      have hv : S.reg v := S.mul _ _ g.rw h
      have undo : (fun t => z t * v t) = u := by
        funext t
        simp [v, ← mul_assoc, g.inv]
      refine ⟨n,v,hn,hv,g.bwd u j,⟨x,?_⟩,?_,?_⟩
      · intro he
        apply hx
        exact (congrFun undo x).symm.trans (by simp [he])
      · intro t
        have he := op n E v hv t
        rw [undo, eq] at he
        exact (mul_eq_zero.mp he.symm).resolve_left (nz t)
      · intro t ht
        have he := tail v hv t ht
        have ht' : z t * v t = u t := congrFun undo t
        rw [(g.ends t ht).1, one_mul] at ht'
        rw [← he, undo, b t ht, ht']
    · rintro ⟨n,u,hn,h,j,⟨x,hx⟩,eq,b⟩
      refine ⟨n,fun t => z t * u t,hn,S.mul _ _ g.rz h,g.fwd u j,
        ⟨x,mul_ne_zero (nz x) hx⟩,?_,?_⟩
      · intro t
        rw [op n E u h, eq, mul_zero]
      · intro t ht
        simp only [tail u h t ht, b t ht, (g.ends t ht).1, one_mul]
  · intro L R
    constructor
    · rintro ⟨hl,rfl,_⟩
      exact ⟨L.1, Prod.ext rfl hl, by rw [hl]⟩
    · rintro ⟨b,rfl,rfl⟩
      exact ⟨rfl,rfl,rfl⟩
