import OMAStatements.S_arxiv_2406_03800_c2

open OMA.S_arxiv_2406_03800_c2

private theorem step (c : Chord) (L : List Chord) :
    c ∈ peel L ↔ c ∈ L ∧ ∃ d ∈ L,
      (c.1 < d.1 ∧ d.1 < c.2) ∨ (c.1 < d.2 ∧ d.2 < c.2) := by
  simp only [peel, List.mem_filter, List.any_eq_true, decide_eq_true_eq]

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_03800_c2.main := by
  intro N L bounds distinct
  constructor
  · intro nonempty
    apply Classical.byContradiction
    intro none
    have gap (n : Nat) (c : Chord) (hc : c ∈ rounds L n) :
        c ∈ L ∧ n < c.2 - c.1 := by
      induction n generalizing c with
      | zero =>
        change c ∈ L at hc
        exact ⟨hc, Nat.sub_pos_of_lt (bounds c hc).1⟩
      | succ n ih =>
        obtain ⟨old, d, hd, between⟩ := (step c (rounds L n)).mp hc
        obtain ⟨cl,_⟩ := ih c old
        obtain ⟨dl,shorter⟩ := ih d hd
        have ne : c ≠ d := by
          intro e
          subst d
          omega
        have sep := distinct c cl d dl ne
        have a := (bounds c cl).1
        have b := (bounds d dl).1
        have h₁ : ¬ alternate c d := fun e => none ⟨c,cl,d,dl,e⟩
        have h₂ : ¬ alternate d c := fun e => none ⟨d,dl,c,cl,e⟩
        unfold alternate at h₁ h₂
        exact ⟨cl,by omega⟩
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨cl,hg⟩ := gap N c hc
    have := (bounds c cl).2
    omega
  · rintro ⟨c,hc,d,hd,a,b,e⟩
    have stay (n : Nat) : c ∈ rounds L n ∧ d ∈ rounds L n := by
      induction n with
      | zero => exact ⟨hc,hd⟩
      | succ n ih =>
        exact ⟨(step c _).mpr ⟨ih.1,d,ih.2,Or.inl ⟨a,b⟩⟩,
          (step d _).mpr ⟨ih.2,c,ih.1,Or.inr ⟨b,e⟩⟩⟩
    exact List.ne_nil_of_mem (stay N).1
