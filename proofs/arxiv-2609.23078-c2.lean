import OMAStatements.S_arxiv_2609_23078_c2

open OMA.S_arxiv_2609_23078_c2

variable {B I : Type} {s : Strings B I} {j : I} {low : B}

private lemma outside (ht : terminal s j low) : extremal s (fun x => ¬tail s j low x) := by
  intro i x y hx hp eq hy
  apply hx
  by_cases hij : i = j
  · subst i
    exact ⟨eq.trans hy.1,hp⟩
  obtain ⟨h₁,h₂⟩ := ht i hij y hy x eq
  exact (s.uniq i x y eq (by omega)).symm ▸ hy

private lemma keeps (ht : terminal s j low) {x} (hx : tail s j low x) (i : I) :
    tail s j low (s.checked i x) := by
  obtain ⟨e,p⟩ := s.spec i x
  by_cases hij : i = j
  · subst i
    exact ⟨e.trans hx.1, by have := hx.2; omega⟩
  have h := (ht i hij x hx x rfl).2
  rwa [s.uniq i _ x e (by omega)]

private lemma evaluates (ht : terminal s j low) (w : List I) {x} (hx : tail s j low x) :
    tail s j low (word s w x) ∧ (j ∈ w → s.depth j (word s w x) = 1) := by
  induction w with
  | nil => exact ⟨hx, by simp⟩
  | cons i w ih =>
    change tail s j low (s.checked i (word s w x)) ∧ _
    refine ⟨keeps ht ih.1 i, ?_⟩
    intro mem
    change s.depth j (s.checked i (word s w x)) = 1
    obtain ⟨e,p⟩ := s.spec i (word s w x)
    by_cases hij : i = j
    · subst i
      have := ih.1.2
      omega
    have h := (ht i hij _ ih.1 _ rfl).2
    rw [s.uniq i _ _ e (by omega)]
    exact ih.2 ((List.mem_cons.mp mem).resolve_left (Ne.symm hij))

private lemma reflects (ht : terminal s j low) (w : List I) (x : B)
    (h : tail s j low (word s w x)) : tail s j low x := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    apply ih
    change tail s j low (s.checked i (word s w x)) at h
    obtain ⟨e,p⟩ := s.spec i (word s w x)
    by_cases hzero : s.depth i (word s w x) = 0
    · rwa [s.uniq i _ _ e (by omega)] at h
    exact Classical.byContradiction fun hn =>
      outside ht i _ _ hn (by omega) e.symm h

private lemma reach {x y} (hx : tail s j low x) (dx : s.depth j x = 1)
    (hy : tail s j low y) : lower s x y := by
  suffices h : ∀ n z, s.depth j z ≤ n → tail s j low z → lower s x z from
    h _ _ (Nat.le_refl _) hy
  intro n
  induction n with
  | zero =>
    intro z d hz
    have := hz.2
    omega
  | succ n ih =>
    intro z d hz
    have := hz.2
    by_cases he : s.depth j z = 1
    · rw [s.uniq j z x (hz.1.trans hx.1.symm) (he.trans dx.symm)]
      exact .start
    obtain ⟨u,e,dep⟩ := s.pred j z hz.2
    exact .step j (ih u (by omega) ⟨e.trans hz.1,by omega⟩) e dep

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_23078_c2.main := by
  intro B I s j low w hl hp ht hm star x
  have bot : tail s j low low := ⟨rfl,hp⟩
  obtain ⟨hs,ds⟩ := evaluates ht w bot
  obtain ⟨hss,dss⟩ := evaluates ht w hs
  refine ⟨⟨?_,?_⟩,⟨?_,fun hx => reach hs (ds hm) hx⟩,⟨?_,?_⟩⟩
  · intro gen
    exact Classical.byContradiction fun hn => gen _ (outside ht) hn low bot
  · intro hx P he hxP
    exact hl P he (he j x low hxP hx.2 hx.1)
  · intro h
    induction h with
    | start => exact hs
    | @step y z i h e dep ih =>
      by_cases hij : i = j
      · subst i
        exact ⟨e.symm.trans ih.1, by omega⟩
      have := (ht i hij y ih z e.symm).1
      omega
  · intro e
    apply reflects ht w x
    rw [e]
    exact hss
  · intro hx
    obtain ⟨he,de⟩ := evaluates ht w hx
    exact s.uniq j _ _ (he.1.trans hss.1.symm) ((de hm).trans (dss hm).symm)
