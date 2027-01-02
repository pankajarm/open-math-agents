import OMAStatements.S_mo_141010_c2

/-!
# Proof of `mo-141010-c2`

Credit: @pankajarm (building on the `vertexMap` construction in `proofs/mo-141010.lean` by
@ceejcake, PR #84176).

Proves all four conjuncts of `OMA.S_mo_141010_c2.main`:
(i) Object-level recoverability of a directed multigraph without extremal vertices from its line
    digraph (Harary and Norman 1960, Theorem 3).
(ii) The line-digraph functor `NoExtMultigraph ⥤ NoExtDigraph` is full and faithful, but not
     essentially surjective and hence not an equivalence of categories.
(iii) An explicit 4-vertex loopless directed graph without sources or sinks (`0 → 2`, `0 → 3`,
      `1 → 2`, `2 → 0`, `3 → 1`) is not isomorphic to the line digraph of any directed multigraph.
(iv) Heuchenne's characterization (1964): a directed graph without sources or sinks is isomorphic
     to the line digraph of a directed multigraph without sources or sinks if and only if
     `∀ a b c d, R a c → R a d → R b c → R b d`.
-/

open OMA.S_mo_141010_c2

/-- A vertex map matching initial and terminal vertices along `φ`, built from an adjacency-preserving
edge map out of a directed multigraph without sources or sinks. -/
private theorem vertexMap {V E V' E' : Type} (s t : E → V) (s' t' : E' → V')
    (hs : Function.Surjective s) (ht : Function.Surjective t) (φ : E → E')
    (hφ : ∀ e f, t e = s f → t' (φ e) = s' (φ f)) :
    ∃ F : V → V', ∀ e, F (s e) = s' (φ e) ∧ F (t e) = t' (φ e) := by
  refine ⟨fun v => s' (φ (hs v).choose), fun e => ⟨?_, ?_⟩⟩
  · obtain ⟨d, hd⟩ := ht (s e)
    have h1 : t' (φ d) = s' (φ e) := hφ d e hd
    have h2 : t' (φ d) = s' (φ (hs (s e)).choose) :=
      hφ d (hs (s e)).choose (hd.trans (hs (s e)).choose_spec.symm)
    exact h2.symm.trans h1
  · exact (hφ e (hs (t e)).choose (hs (t e)).choose_spec.symm).symm

/-- Part (i): object-level recoverability (exact statement of `mo-141010`). -/
private theorem part1 :
    ∀ (V E V' E' : Type) (s t : E → V) (s' t' : E' → V'),
      Function.Surjective s → Function.Surjective t →
      Function.Surjective s' → Function.Surjective t' →
      ∀ φ : E ≃ E', (∀ e f, t e = s f ↔ t' (φ e) = s' (φ f)) →
        ∃ ψ : V ≃ V', ∀ e, ψ (s e) = s' (φ e) ∧ ψ (t e) = t' (φ e) := by
  intro V E V' E' s t s' t' hs ht hs' ht' φ hφ
  obtain ⟨F, hF⟩ := vertexMap s t s' t' hs ht φ (fun e f h => (hφ e f).1 h)
  obtain ⟨G, hG⟩ := vertexMap s' t' s t hs' ht' φ.symm (fun e f h =>
    (hφ (φ.symm e) (φ.symm f)).2 (by simpa using h))
  refine ⟨⟨F, G, fun v => ?_, fun v => ?_⟩, hF⟩
  · obtain ⟨e, rfl⟩ := hs v
    rw [(hF e).1, (hG (φ e)).1]
    simp
  · obtain ⟨e, rfl⟩ := hs' v
    rw [(hG e).1, (hF (φ.symm e)).1]
    simp

/-- A 4-vertex loopless directed graph without sources or sinks that violates Heuchenne's condition:
`0 → 2`, `0 → 3`, `1 → 2`, `2 → 0`, `3 → 1` (while `¬ (1 → 3)`). -/
private def counterRel (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 1)

private theorem counterRel_irrefl : ∀ w : Fin 4, ¬ counterRel w w := by
  intro w
  fin_cases w <;> simp [counterRel]

private theorem counterRel_no_source : ∀ w : Fin 4, ∃ u : Fin 4, counterRel u w := by
  intro w
  fin_cases w
  · exact ⟨2, by simp [counterRel]⟩
  · exact ⟨3, by simp [counterRel]⟩
  · exact ⟨0, by simp [counterRel]⟩
  · exact ⟨0, by simp [counterRel]⟩

private theorem counterRel_no_sink : ∀ w : Fin 4, ∃ v : Fin 4, counterRel w v := by
  intro w
  fin_cases w
  · exact ⟨2, by simp [counterRel]⟩
  · exact ⟨2, by simp [counterRel]⟩
  · exact ⟨0, by simp [counterRel]⟩
  · exact ⟨1, by simp [counterRel]⟩

private theorem counterRel_not_line :
    ¬ ∃ (V E : Type) (s t : E → V) (φ : E ≃ Fin 4),
      ∀ e f, t e = s f ↔ counterRel (φ e) (φ f) := by
  rintro ⟨V, E, s, t, φ, hφ⟩
  have h02 : t (φ.symm 0) = s (φ.symm 2) := (hφ _ _).2 (by simp [counterRel])
  have h03 : t (φ.symm 0) = s (φ.symm 3) := (hφ _ _).2 (by simp [counterRel])
  have h12 : t (φ.symm 1) = s (φ.symm 2) := (hφ _ _).2 (by simp [counterRel])
  have h13 : t (φ.symm 1) = s (φ.symm 3) := h12.trans (h02.symm.trans h03)
  have hrel : counterRel 1 3 := by
    simpa using (hφ (φ.symm 1) (φ.symm 3)).1 h13
  simp [counterRel] at hrel

/-- Part (ii): `lineDigraphFunctor` is full and faithful, but not essentially surjective and not
an equivalence of categories. -/
private theorem part2 :
    CategoryTheory.Functor.Full lineDigraphFunctor ∧
      CategoryTheory.Functor.Faithful lineDigraphFunctor ∧
      ¬ CategoryTheory.Functor.EssSurj lineDigraphFunctor ∧
      ¬ CategoryTheory.Functor.IsEquivalence lineDigraphFunctor := by
  have hFull : CategoryTheory.Functor.Full lineDigraphFunctor :=
    { map_surjective := fun {G G'} g => by
        obtain ⟨F, hF⟩ := vertexMap G.s G.t G'.s G'.t G.hs G.ht g.toFun g.map_adj
        refine ⟨⟨F, g.toFun, fun e => (hF e).1, fun e => (hF e).2⟩, ?_⟩
        rfl }
  have hFaithful : CategoryTheory.Functor.Faithful lineDigraphFunctor :=
    ⟨fun {G G'} {f₁ f₂} h => by
      have hE : f₁.toE = f₂.toE := congrArg NoExtDigraphHom.toFun h
      have hV : f₁.toV = f₂.toV := by
        funext v
        obtain ⟨e, rfl⟩ := G.hs v
        rw [f₁.map_s, f₂.map_s, hE]
      change NoExtMultigraphHom G G' at f₁ f₂
      cases f₁
      cases f₂
      simp only at hV hE
      subst hV
      subst hE
      rfl⟩
  have hNotEss : ¬ CategoryTheory.Functor.EssSurj lineDigraphFunctor := by
    intro hEss
    let H₀ : NoExtDigraph :=
      { W := Fin 4
        Adj := counterRel
        no_source := counterRel_no_source
        no_sink := counterRel_no_sink }
    obtain ⟨G, ⟨iso⟩⟩ := hEss.mem_essImage H₀
    apply counterRel_not_line
    have hleft : ∀ e : G.E, iso.inv.toFun (iso.hom.toFun e) = e := fun e =>
      congrFun (congrArg NoExtDigraphHom.toFun iso.hom_inv_id) e
    have hright : ∀ w : Fin 4, iso.hom.toFun (iso.inv.toFun w) = w := fun w =>
      congrFun (congrArg NoExtDigraphHom.toFun iso.inv_hom_id) w
    let φ : G.E ≃ Fin 4 :=
      { toFun := iso.hom.toFun
        invFun := iso.inv.toFun
        left_inv := hleft
        right_inv := hright }
    refine ⟨G.V, G.E, G.s, G.t, φ, fun e f => ⟨fun h => iso.hom.map_adj e f h, fun h => ?_⟩⟩
    have h' := iso.inv.map_adj (φ e) (φ f) h
    change G.t (iso.inv.toFun (iso.hom.toFun e)) = G.s (iso.inv.toFun (iso.hom.toFun f)) at h'
    rwa [hleft e, hleft f] at h'
  have hNotEq : ¬ CategoryTheory.Functor.IsEquivalence lineDigraphFunctor := by
    intro hEq
    exact hNotEss inferInstance
  exact ⟨hFull, hFaithful, hNotEss, hNotEq⟩

/-- Part (iv): Heuchenne's characterization of line digraphs without sources or sinks. -/
private theorem part4 :
    ∀ (W : Type) (R : W → W → Prop),
      (∀ w, ∃ u, R u w) →
      (∀ w, ∃ v, R w v) →
      ((∃ (V E : Type) (s t : E → V),
          Function.Surjective s ∧ Function.Surjective t ∧
          ∃ φ : E ≃ W, ∀ e f, t e = s f ↔ R (φ e) (φ f)) ↔
        (∀ a b c d, R a c → R a d → R b c → R b d)) := by
  intro W R h_src h_sink
  constructor
  · rintro ⟨V, E, s, t, _, _, φ, hφ⟩ a b c d hac had hbc
    have h1 : t (φ.symm a) = s (φ.symm c) := (hφ _ _).2 (by simpa using hac)
    have h2 : t (φ.symm a) = s (φ.symm d) := (hφ _ _).2 (by simpa using had)
    have h3 : t (φ.symm b) = s (φ.symm c) := (hφ _ _).2 (by simpa using hbc)
    have h4 : t (φ.symm b) = s (φ.symm d) := h3.trans (h1.symm.trans h2)
    simpa using (hφ (φ.symm b) (φ.symm d)).1 h4
  · intro hH
    let outN : W → Set W := fun a => {c | R a c}
    have outN_eq : ∀ {a b c : W}, R a c → R b c → outN a = outN b := by
      intro a b c hac hbc
      ext d
      exact ⟨fun had => hH a b c d hac had hbc, fun hbd => hH b a c d hbc hbd hac⟩
    let s : W → Set.range outN := fun e => ⟨outN (h_src e).choose, ⟨(h_src e).choose, rfl⟩⟩
    let t : W → Set.range outN := fun e => ⟨outN e, ⟨e, rfl⟩⟩
    refine ⟨Set.range outN, W, s, t, ?_, ?_, Equiv.refl W, ?_⟩
    · rintro ⟨S, a, rfl⟩
      obtain ⟨f, haf⟩ := h_sink a
      refine ⟨f, Subtype.ext ?_⟩
      exact outN_eq (h_src f).choose_spec haf
    · rintro ⟨S, a, rfl⟩
      exact ⟨a, rfl⟩
    · intro e f
      constructor
      · intro h
        have heq : outN e = outN (h_src f).choose := congrArg Subtype.val h
        change f ∈ outN e
        rw [heq]
        exact (h_src f).choose_spec
      · intro hef
        exact Subtype.ext (outN_eq hef (h_src f).choose_spec)

theorem OMA.solution : type_of% @OMA.S_mo_141010_c2.main := by
  refine ⟨part1, part2, ?_, part4⟩
  exact ⟨Fin 4, inferInstance, counterRel, counterRel_irrefl, counterRel_no_source,
    counterRel_no_sink, counterRel_not_line⟩
