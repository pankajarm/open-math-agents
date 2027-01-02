import OMAStatements.S_arxiv_2509_15018_c2
open OMA.S_arxiv_2509_15018_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_15018_c2.main := by
  intro C H _ _ d h F p i S _ pd di pi splitC comm
  constructor
  · constructor
    · intro induced
      let W : C →+ C := h.comp F + i.comp (p.comp (F.comp h))
      refine ⟨W,fun x => ?_⟩
      have a : p (F x) = S (p x) + p (F (h (d x))) := by
        have hh := congrArg (fun z => p (F z)) (splitC x)
        simp only [map_add, comm, pd, add_zero, induced] at hh
        exact hh
      calc
        F x = i (p (F x)) + d (h (F x)) + h (d (F x)) := splitC _
        _ = _ := by
          simp only [a, W, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
            map_add, di, comm, add_zero]
          ac_rfl
    · rintro ⟨W,hW⟩ v
      rw [hW, di, pi, map_zero, add_zero, map_add, pi, pd, add_zero]
  · intro A inputs act ws gr r v Q hg hq hi hn hf hs
    have hw (w : List A) : gr (r + degree inputs w) (word act w (i v)) := by
      induction w with
      | nil => simpa [word, degree] using hi
      | cons a w ih =>
        rw [word, degree, ← Int.add_assoc]
        exact hg _ _ _ ih
    by_contra no
    have allzero (us : List (List A)) (h : ∀ w ∈ us, degree inputs w ≠ 2) :
        Q (p (combination act us (i v))) = 0 := by
      induction us with
      | nil => simp [combination]
      | cons w us ih =>
        have h0 := h w (by simp)
        have hy := hq _ _ (hw w) (by omega)
        rw [combination, map_add, map_add, hy, zero_add]
        exact ih (fun u hu => h u (by simp [hu]))
    apply hn
    rw [← hs, hf]
    exact allzero ws (fun w hw he => no ⟨w,hw,he⟩)
