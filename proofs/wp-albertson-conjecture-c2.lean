import OMAStatements.S_wp_albertson_conjecture_c2

open OMA.S_wp_albertson_conjecture_c2 Finset
variable {V : Type} [Fintype V] {G : SimpleGraph V} {n : ℕ}

-- Two simultaneous identifications can use one common target
-- exactly when the two vertices being recolored are nonadjacent.
private theorem noMerge (hs : Fintype.card V ≤ n+1) (hn : needs G n)
    (a b x y : V) (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hax : ¬G.Adj a x) (hby : ¬G.Adj b y)
    (hxy : x = y → ¬G.Adj a b) : False := by
  classical
  let S := (univ.erase a).erase b
  let f : V → V := fun v => if v = a then x else if v = b then y else v
  have hmem (v : V) : f v ∈ S := by
    by_cases va : v = a
    · simp [S, f, va, hxa, hxb]
    by_cases vb : v = b
    · simp [S, f, vb, hab.symm, hya, hyb]
    simp [S, f, va, vb]
  have hproper (u v : V) (huv : G.Adj u v) : f u ≠ f v := by
    have h' := huv.symm
    have hne := huv.ne
    unfold f
    split <;> split <;> grind
  have hbound := hn S f hmem hproper
  have ha := card_erase_add_one (s := (univ : Finset V)) (mem_univ a)
  have hb := card_erase_add_one (s := univ.erase a) (a := b) (by simp [hab.symm])
  rw [card_univ] at ha
  unfold S at hbound
  omega

private theorem findClique (hs : Fintype.card V ≤ n+1) (hn : needs G n) :
    ∃ S : Finset V, n ≤ S.card ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v := by
  classical
  have hsize : n ≤ Fintype.card V := by
    simpa using hn univ id (fun _ => mem_univ _) (fun _ _ h => h.ne)
  by_cases hall : ∀ a b, a ≠ b → G.Adj a b
  · exact ⟨univ, by simpa, fun u _ v _ => hall u v⟩
  push Not at hall
  obtain ⟨a,b,hab,hnab⟩ := hall
  have hc (u v : V) (hua : u ≠ a) (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b)
      (huv : u ≠ v) : G.Adj u v := by
    by_contra h
    exact noMerge hs hn a u b v hua.symm hab.symm hub.symm hva huv.symm hnab h
      (fun he => (hvb he.symm).elim)
  have hdel (z : V) : n ≤ (univ.erase z).card := by
    by_cases h : Fintype.card V = n
    · have hbad := hn (univ.erase a) (fun v => if v = a then b else v)
        (by intro v; split <;> simp_all only [mem_erase, mem_univ, and_true, ne_eq]; all_goals grind)
        (by intro u v huv; have h' := huv.symm; have hx := huv.ne; split <;> split <;> grind)
      rw [card_erase_of_mem (mem_univ _), card_univ] at hbad
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
      omega
    rw [card_erase_of_mem (mem_univ _), card_univ]
    omega
  by_cases ha : ∀ x, x ≠ a → x ≠ b → G.Adj a x
  · refine ⟨univ.erase b, hdel b, ?_⟩
    intro u hu v hv huv
    have hub := ne_of_mem_erase hu
    have hvb := ne_of_mem_erase hv
    by_cases ua : u = a
    · subst u; exact ha v huv.symm hvb
    by_cases va : v = a
    · subst v; exact (ha u huv hub).symm
    exact hc u v ua hub va hvb huv
  push Not at ha
  obtain ⟨x,hxa,hxb,hax⟩ := ha
  refine ⟨univ.erase a, hdel a, ?_⟩
  have hb (y : V) (hya : y ≠ a) (hyb : y ≠ b) : G.Adj b y := by
    by_contra h
    exact noMerge hs hn a b x y hab hxa hxb hya hyb hax h (fun _ => hnab)
  intro u hu v hv huv
  have hua := ne_of_mem_erase hu
  have hva := ne_of_mem_erase hv
  by_cases ub : u = b
  · subst u; exact hb v hva huv.symm
  by_cases vb : v = b
  · subst v; exact (hb u hua huv).symm
  exact hc u v hua ub hva vb huv

theorem OMA.solution : type_of% @OMA.S_wp_albertson_conjecture_c2.main := by
  classical
  intro V _ G n hs hn D
  obtain ⟨S,hS,hcl⟩ := findClique hs hn
  let e := (Fintype.equivFin ↥S).symm
  let t : Fin n → Fin (Fintype.card ↥S) :=
    fun i => ⟨i.val, i.isLt.trans_le (by simpa using hS)⟩
  let f : Fin n ↪ V :=
    ⟨fun i => (e (t i)).val, by
      intro i j h
      have h' : t i = t j := e.injective (Subtype.ext h)
      have hv : (t i).val = (t j).val := congrArg (fun k => k.val) h'
      exact Fin.ext hv⟩
  have hadj (i j : Fin n) (h : i ≠ j) : G.Adj (f i) (f j) :=
    hcl _ (e (t i)).property _ (e (t j)).property (f.injective.ne h)
  have heq (a b c d : Fin n) :
      same (f a) (f b) (f c) (f d) ↔ same a b c d := by simp [same]
  let E : Drawing (⊤ : SimpleGraph (Fin n)) :=
    { pos := D.pos ∘ f
      inj := D.inj.comp f.injective
      inside := fun i j => D.inside (f i) (f j)
      flip := fun i j => D.flip _ _
      arc := fun i j h => D.arc _ _ (hadj i j h.ne)
      avoid := fun i j h k => D.avoid _ _ (hadj i j h.ne) (f k)
      once := fun a b c d h₁ h₂ h => D.once _ _ _ _ (hadj a b h₁.ne)
        (hadj c d h₂.ne) (fun he => h ((heq _ _ _ _).mp he))
      pairs := by
        intro a b c d e' g h₁ h₂ h₃ p hp hq hr
        simpa only [heq] using D.pairs _ _ _ _ _ _ (hadj a b h₁.ne)
          (hadj c d h₂.ne) (hadj e' g h₃.ne) p hp hq hr }
  have hsub : crossings E ⊆ crossings D := by
    rintro p ⟨a,b,c,d,h₁,h₂,h₃,hp,hq⟩
    exact ⟨f a,f b,f c,f d,hadj a b h₁.ne,hadj c d h₂.ne,
      fun he => h₃ ((heq _ _ _ _).mp he),hp,hq⟩
  exact ⟨f,E,hadj,rfl,fun _ _ => rfl,hsub,Set.encard_le_encard hsub⟩
