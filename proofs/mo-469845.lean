import OMAStatements.S_mo_469845
import Mathlib

theorem OMA.S_mo_469845.walk_left {V : Type} (G : SimpleGraph V) (n : ℕ) :
    ∀ {x y : V ⊕ Fin n} (w : (G.map (Function.Embedding.inl : V ↪ V ⊕ Fin n)).Walk x y),
      x.isLeft = true → ∀ z ∈ w.support, z.isLeft = true := by
  intro x y w
  induction w with
  | nil => intro hx z hz; simp at hz; rw [hz]; exact hx
  | cons h p ih =>
    intro hx z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · apply ih _ z hz
      rw [SimpleGraph.map_adj] at h
      obtain ⟨-, a, b, -, -, rfl⟩ := h
      rfl

theorem OMA.S_mo_469845.card_le {V : Type} [Fintype V] (v0 : V) (G : SimpleGraph V) (n : ℕ) :
    Nat.card (OMA.S_mo_469845.RootedCycles (G.map (Function.Embedding.inl : V ↪ V ⊕ Fin n))) ≤
      Nat.card {l : List (Option V) | l.length ≤ Fintype.card V + 2} := by
  have hfin : Finite {l : List (Option V) | l.length ≤ Fintype.card V + 2} :=
    (List.finite_length_le _ _).to_subtype
  let g : V ⊕ Fin n → Option V := Sum.getLeft?
  let hinv : Option V → V ⊕ Fin n := fun o => Sum.inl (o.getD v0)
  have hgi : ∀ z : V ⊕ Fin n, z.isLeft = true → hinv (g z) = z := by
    intro z hz
    cases z with
    | inl a => rfl
    | inr b => simp at hz
  have hcyc : ∀ (c : OMA.S_mo_469845.RootedCycles (G.map (Function.Embedding.inl : V ↪ V ⊕ Fin n))),
      ∀ z ∈ c.2.1.support, z.isLeft = true := by
    rintro ⟨u, w, hw⟩
    cases w with
    | nil => exact (SimpleGraph.Walk.not_isCycle_nil hw).elim
    | cons h p =>
      apply OMA.S_mo_469845.walk_left
      show u.isLeft = true
      rw [SimpleGraph.map_adj] at h
      obtain ⟨a, b, -, h1, -⟩ := h
      rw [← h1]; rfl
  let Φ : OMA.S_mo_469845.RootedCycles (G.map (Function.Embedding.inl : V ↪ V ⊕ Fin n)) →
      {l : List (Option V) | l.length ≤ Fintype.card V + 2} := fun c =>
    ⟨c.2.1.support.map g, by
      obtain ⟨u, w, hw⟩ := c
      have hnd := hw.support_nodup
      have hnd' : (w.support.tail.map g).Nodup := by
        refine hnd.map_on fun x hx y hy hxy => ?_
        have hx' := hcyc ⟨u, w, hw⟩ x (List.mem_of_mem_tail hx)
        have hy' := hcyc ⟨u, w, hw⟩ y (List.mem_of_mem_tail hy)
        rw [← hgi x hx', ← hgi y hy', hxy]
      have h1 := hnd'.length_le_card
      simp only [Fintype.card_option, List.length_map] at h1
      simp only [Set.mem_ofPred_eq, List.length_map]
      rw [← w.cons_tail_support, List.length_cons]
      omega⟩
  have hΦ : Function.Injective Φ := by
    rintro ⟨u1, w1, h1⟩ ⟨u2, w2, h2⟩ heq
    simp only [Φ, Subtype.mk.injEq] at heq
    have hs : w1.support = w2.support := by
      have e1 : w1.support = (w1.support.map g).map hinv := by
        rw [List.map_map]
        conv_lhs => rw [← List.map_id w1.support]
        apply List.map_congr_left
        intro z hz
        exact (hgi z (hcyc ⟨u1, w1, h1⟩ z hz)).symm
      have e2 : w2.support = (w2.support.map g).map hinv := by
        rw [List.map_map]
        conv_lhs => rw [← List.map_id w2.support]
        apply List.map_congr_left
        intro z hz
        exact (hgi z (hcyc ⟨u2, w2, h2⟩ z hz)).symm
      rw [e1, e2, heq]
    have hu : u1 = u2 := by
      have := congrArg List.head? hs
      rw [← w1.cons_tail_support, ← w2.cons_tail_support] at this
      simp only [List.head?_cons, Option.some.injEq] at this
      exact this
    subst hu
    have hw : w1 = w2 := SimpleGraph.Walk.ext_support hs
    subst hw
    rfl
  exact Nat.card_le_card_of_injective Φ hΦ

theorem OMA.solution : type_of% @OMA.S_mo_469845.main := by
  intro V _ _ G
  obtain ⟨v0⟩ := ‹Nonempty V›
  refine ⟨Nat.card {l : List (Option V) | l.length ≤ Fintype.card V + 2},
    G.map Function.Embedding.inl, ⟨SimpleGraph.Embedding.map _ G⟩, ?_⟩
  refine (OMA.S_mo_469845.card_le v0 G _).trans ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  omega

