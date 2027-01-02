import OMAStatements.S_arxiv_1911_07193_c2

open OMA.S_arxiv_1911_07193_c2

private theorem crosses_symm {x y : Chord} (h : crosses x y) : crosses y x := h.elim Or.inr Or.inl

private theorem self (x : Chord) : ¬ crosses x x := by
  simp [crosses]

private theorem enlarge {S : Chord → Prop} {x : Chord} (ind : ∀ u, S u → fits S u)
    (hx : fits S x) : ∀ u, plus S x u → fits (plus S x) u := by
  rintro u (hu|rfl) v (hv|rfl)
  · exact ind _ hu _ hv
  · exact fun h => hx _ hu (crosses_symm h)
  · exact hx _ hv
  · exact self _

private theorem maximize (ok : Chord → Prop) (todo : List Chord) :
    ∃ S : Chord → Prop, (∀ x, S x → ok x) ∧ (∀ x, S x → fits S x) ∧
      (∀ x ∈ todo, ok x → fits S x → S x) := by
  induction todo with
  | nil =>
    refine ⟨fun _ => False, fun _ h => h.elim, fun _ h => h.elim, ?_⟩
    intro _ h
    cases h
  | cons a t ih =>
    obtain ⟨S, validS, ind, sat⟩ := ih
    by_cases h : ok a ∧ fits S a
    · refine ⟨plus S a, ?_, enlarge ind h.2, ?_⟩
      · rintro x (hx|rfl)
        · exact validS _ hx
        · exact h.1
      · intro x hx ox fx
        rcases List.mem_cons.mp hx with hx|hx
        · exact Or.inr hx
        · exact Or.inl (sat x hx ox (fun y hy => fx _ (Or.inl hy)))
    · refine ⟨S, validS, ind, ?_⟩
      intro x hx ox fx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact (h ⟨ox,fx⟩).elim
      · exact sat x hx ox fx

private def rim (a b c d : Nat) (z : Chord) : Prop :=
  ¬ crosses z (a,b) ∧ ¬ crosses z (b,c) ∧ ¬ crosses z (c,d) ∧ ¬ crosses z (a,d)

private theorem rim_nec {a b c d : Nat} (h₁ : a < b) (h₂ : b < c) (h₃ : c < d)
    (z : Chord) (h : ¬crosses z (a,c)) (k : ¬crosses z (b,d)) : rim a b c d z := by
  simp only [rim, crosses] at *
  omega

private theorem rim_suff {a b c d : Nat} (h₁ : a < b) (h₂ : b < c) (h₃ : c < d)
    (z : Chord) (h : rim a b c d z) :
    (crosses z (a,c) → z = (b,d)) ∧ (crosses z (b,d) → z = (a,c)) := by
  obtain ⟨p,q⟩ := z
  simp only [rim, crosses, Prod.mk.injEq] at *
  omega

private theorem exchange {a b c d n : Nat} (h₁ : a < b) (h₂ : b < c) (h₃ : c < d)
    (hd : d < n) :
    ∃ S : Chord → Prop, ¬ S (a,c) ∧ ¬ S (b,d) ∧
      triangulates n (plus S (a,c)) ∧ triangulates n (plus S (b,d)) := by
  let ok (z : Chord) := valid n z ∧ ¬crosses z (a,c) ∧ ¬crosses z (b,d)
  let todo := (List.range n).flatMap fun i => (List.range n).map fun j => (i,j)
  obtain ⟨S, hS, ind, sat⟩ := maximize ok todo
  have sat' (z : Chord) (hz : ok z) (fz : fits S z) : S z := by
    apply sat z _ hz fz
    exact List.mem_flatMap.mpr ⟨z.1,List.mem_range.mpr (Nat.lt_trans hz.1.1 hz.1.2),
      List.mem_map.mpr ⟨z.2,List.mem_range.mpr hz.1.2,rfl⟩⟩
  have rs (z : Chord) (hz : S z) : rim a b c d z :=
    rim_nec h₁ h₂ h₃ z (hS z hz).2.1 (hS z hz).2.2
  have sab : S (a,b) :=
    sat' _ (by simp only [ok, valid, crosses]; omega)
      (fun z hz h => (rs z hz).1 (crosses_symm h))
  have sbc : S (b,c) :=
    sat' _ (by simp only [ok, valid, crosses]; omega)
      (fun z hz h => (rs z hz).2.1 (crosses_symm h))
  have scd : S (c,d) :=
    sat' _ (by simp only [ok, valid, crosses]; omega)
      (fun z hz h => (rs z hz).2.2.1 (crosses_symm h))
  have sad : S (a,d) :=
    sat' _ (by simp only [ok, valid, crosses]; omega)
      (fun z hz h => (rs z hz).2.2.2 (crosses_symm h))
  have bound (z : Chord) (hz : fits S z) : rim a b c d z :=
    ⟨hz _ sab,hz _ sbc,hz _ scd,hz _ sad⟩
  have can (z : Chord) (h : valid n z) (f : fits S z) :
      ∀ u, plus S z u → valid n u ∧ fits (plus S z) u := by
    intro u hu
    refine ⟨?_, enlarge ind f u hu⟩
    rcases hu with hs | rfl
    · exact (hS _ hs).1
    · exact h
  have xy : crosses (a,c) (b,d) := Or.inl ⟨h₁,h₂,h₃⟩
  refine ⟨fun z => S z, fun h => (hS _ h).2.2 xy, fun h => (hS _ h).2.1 (crosses_symm xy),
    ⟨can _ (by simp only [valid]; omega) (fun z h u => (hS _ h).2.1 (crosses_symm u)), ?_⟩,
    ⟨can _ (by simp only [valid]; omega) (fun z h u => (hS _ h).2.2 (crosses_symm u)), ?_⟩⟩
  · intro z hz fit
    have fs : fits S z := fun u hu => fit _ (Or.inl hu)
    by_cases h : crosses z (b,d)
    · exact Or.inr ((rim_suff h₁ h₂ h₃ z (bound z fs)).2 h)
    · exact Or.inl (sat' z ⟨hz, fit _ (Or.inr rfl), h⟩ fs)
  · intro z hz fit
    have fs : fits S z := fun u hu => fit _ (Or.inl hu)
    by_cases h : crosses z (a,c)
    · exact Or.inr ((rim_suff h₁ h₂ h₃ z (bound z fs)).1 h)
    · exact Or.inl (sat' z ⟨hz, h, fit _ (Or.inr rfl)⟩ fs)

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_07193_c2.main := by
  intro n x y hx hy ne
  constructor
  · rintro (⟨a,b,c⟩ | ⟨a,b,c⟩)
    · exact exchange a b c hy.2
    · obtain ⟨S,yn,xn,ty,tx⟩ := exchange a b c hx.2
      exact ⟨S,xn,yn,tx,ty⟩
  · rintro ⟨S,xn,_,tx,ty⟩
    apply Classical.byContradiction
    intro h
    have f : fits (plus S y) x := by
      rintro u (hu|rfl)
      · exact (tx.1 x (Or.inr rfl)).2 u (Or.inl hu)
      · exact h
    exact (ty.2 x hx f).elim xn ne
