import OMAStatements.S_mo_262884_c2

open OMA.S_mo_262884_c2

theorem OMA.solution : type_of% @OMA.S_mo_262884_c2.main := by
  classical
  constructor
  · intro i
    refine ⟨fun hi p hp => hp i hi, ?_⟩
    intro h x y hxy
    let p : Arr := { X := Prop, Y := Unit, f := fun _ => (), mono := monotone_const }
    have right (j : Arr) (hj : embedding j) : lifts j p := by
      intro a b ha _ _
      let l : j.Y → Prop := fun v => ∃ u, j.f u ≤ v ∧ a u
      refine ⟨l, ?_, ?_, fun _ => Subsingleton.elim _ _⟩
      · intro v w le
        rintro ⟨u,hu,h⟩
        exact ⟨u,hu.trans le,h⟩
      · intro v
        apply propext
        constructor
        · rintro ⟨u,le,h⟩
          exact ha (hj u v le) h
        · exact fun hv => ⟨v,le_rfl,hv⟩
    obtain ⟨l,hl,e,_⟩ := h p right (fun u => x ≤ u) (fun _ => ())
      (fun _ _ le t => t.trans le) monotone_const (fun _ => rfl)
    have t := hl hxy
    rw [e,e] at t
    exact t le_rfl
  · rintro ⟨I,s,h⟩
    have emb (j : I) : embedding (s j) := (h _).2 fun _ hp => hp j
    let D := Σ i : I, (s i).X
    let Ω := Set (List D)
    let P := {S : Set Ω // ∃ f : List D → Ω, S ⊆ Set.range f}
    let p : Arr := { X := P, Y := Unit, f := fun _ => (), mono := monotone_const }
    have right (i : I) : lifts (s i) p := by
      intro a b ha _ _
      change (s i).X → P at a
      choose F hF using fun x => (a x).property
      let L (y : (s i).Y) : Set Ω :=
        {u | ∃ x, (s i).f x ≤ y ∧ u ∈ (a x).val}
      have small (y) : ∃ f : List D → Ω, L y ⊆ Set.range f := by
        let f : List D → Ω
          | [] => ∅
          | ⟨j,x⟩ :: t => if e : j = i then F (e ▸ x) t else ∅
        refine ⟨f, ?_⟩
        rintro u ⟨x,_,hu⟩
        obtain ⟨t,ht⟩ := hF x hu
        exact ⟨⟨i,x⟩::t, by simpa [f] using ht⟩
      refine ⟨fun y => (⟨L y,small y⟩ : P), ?_, ?_, fun _ => Subsingleton.elim _ _⟩
      · intro v w le
        change L v ⊆ L w
        rintro u ⟨x,hx,h⟩
        exact ⟨x,hx.trans le,h⟩
      · intro x
        apply Subtype.ext
        apply Set.Subset.antisymm
        · rintro u ⟨z,hz,hu⟩
          exact (show (a z).val ⊆ (a x).val from ha (emb i z x hz)) hu
        · exact fun _ hu => ⟨x,le_rfl,hu⟩
    let j : Arr := { X := P, Y := Set Ω, f := Subtype.val, mono := fun _ _ e => e }
    have ej : embedding j := fun _ _ e => e
    obtain ⟨l,hl,e,_⟩ := (h j).1 ej p right id (fun _ => ()) monotone_id monotone_const
      (fun _ => rfl)
    change Set Ω → P at l
    obtain ⟨F,hF⟩ := (l Set.univ).property
    let d : Ω := {t | t ∉ F t}
    let u : P := ⟨{d}, fun _ => d, by
      rintro _ rfl
      exact ⟨[],rfl⟩⟩
    have le := hl (show j.f u ≤ (Set.univ : Set Ω) from Set.subset_univ _)
    rw [e] at le
    have hd : d ∈ (l Set.univ).val := (show u.val ⊆ (l Set.univ).val from le) (Set.mem_singleton _)
    obtain ⟨t,ht⟩ := hF hd
    have contra : t ∈ d ↔ t ∉ d := by
      change t ∉ F t ↔ t ∉ d
      rw [ht]
    have no : t ∉ d := fun h => contra.mp h h
    exact no (contra.mpr no)
