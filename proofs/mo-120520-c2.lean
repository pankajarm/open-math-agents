import OMAStatements.S_mo_120520_c2
import Mathlib

namespace W30C
open OMA.S_mo_120520_c2

variable {V : Type} (G : SimpleGraph V)

lemma open_iff (U : Set (Space G)) :
    IsOpen U ↔ ∀ (v : V) (e : G.edgeSet), Sum.inl v ∈ U → v ∈ e.1 → Sum.inr e ∈ U := Iff.rfl

lemma closed_hull (S : Set V) : IsClosed (hull G S) := by
  rw [← isOpen_compl_iff, open_iff]
  intro v e hv he h
  exact hv (h v he)

/-- A node and an edge at it form a connected set. -/
lemma pair_conn (v : V) (e : G.edgeSet) (h : v ∈ e.1) :
    IsPreconnected ({Sum.inl v, Sum.inr e} : Set (Space G)) := by
  intro U W hU hW hsub h1 h2
  have key : ∀ U : Set (Space G), IsOpen U → (({Sum.inl v, Sum.inr e} : Set (Space G)) ∩ U).Nonempty →
      (Sum.inr e : Space G) ∈ U := by
    rintro U hU ⟨p, hp | hp, hpU⟩
    · rw [hp] at hpU; exact (open_iff G U).1 hU v e hpU h
    · rw [Set.mem_singleton_iff.1 hp] at hpU; exact hpU
  exact ⟨Sum.inr e, Or.inr rfl, key U hU h1, key W hW h2⟩

/-- Nodes joined by a walk inside `S` lie in a connected part of the hull. -/
lemma walk_conn (S : Set V) {a b : S} (w : (G.induce S).Walk a b) :
    ∃ t ⊆ hull G S, (Sum.inl a.1 : Space G) ∈ t ∧ (Sum.inl b.1 : Space G) ∈ t ∧ IsPreconnected t := by
  induction w with
  | nil => exact ⟨{Sum.inl _}, by rintro _ rfl; exact Subtype.property _, rfl, rfl, isPreconnected_singleton⟩
  | @cons u v c h p ih =>
    obtain ⟨t, ht, h1, h2, h3⟩ := ih
    have hadj : G.Adj u.1 v.1 := h
    let e : G.edgeSet := ⟨s(u.1, v.1), hadj⟩
    have hu := pair_conn G u.1 e (Sym2.mem_mk_left _ _)
    have hv := pair_conn G v.1 e (Sym2.mem_mk_right _ _)
    have huv := IsPreconnected.union (α := Space G) (Sum.inr e) (Or.inr rfl) (Or.inr rfl) hu hv
    have hall := IsPreconnected.union (α := Space G) (Sum.inl v.1) (Or.inr (Or.inl rfl)) h1 huv h3
    have hev : (Sum.inr e : Space G) ∈ hull G S := by
      intro x hx
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact u.2
      · exact v.2
    refine ⟨_, ?_, Or.inl (Or.inl (Or.inl rfl)), Or.inr h2, hall⟩
    rintro p (((rfl | rfl) | (rfl | rfl)) | hp)
    · exact u.2
    · exact hev
    · exact v.2
    · exact hev
    · exact ht hp

lemma conn_iff (S : Set V) : IsConnected (hull G S) ↔ (G.induce S).Connected := by
  constructor
  · rintro ⟨⟨p, hp⟩, hc⟩
    have hne : Nonempty S := by
      rcases p with v | e
      · exact ⟨⟨v, hp⟩⟩
      · obtain ⟨e, he⟩ := e
        induction e using Sym2.ind with
        | _ x y => exact ⟨⟨x, hp x (Sym2.mem_mk_left _ _)⟩⟩
    refine (SimpleGraph.connected_iff _).2 ⟨fun a b => ?_, hne⟩
    by_contra hab
    let C : Set V := {v | ∃ h : v ∈ S, (G.induce S).Reachable a ⟨v, h⟩}
    let U : Set (Space G) := {p | Sum.elim (fun v => v ∈ C) (fun e => ∃ v ∈ e.1, v ∈ C) p}
    let W : Set (Space G) := {p | Sum.elim (fun v => v ∉ C) (fun e => ∃ v ∈ e.1, v ∉ C) p}
    have hU : IsOpen U := (open_iff G U).2 fun v e hv he => ⟨v, he, hv⟩
    have hW : IsOpen W := (open_iff G W).2 fun v e hv he => ⟨v, he, hv⟩
    have hcov : hull G S ⊆ U ∪ W := by
      rintro (v | ⟨e, he⟩) _
      · exact em (v ∈ C)
      · induction e using Sym2.ind with
        | _ x y =>
          by_cases hx : x ∈ C
          · exact Or.inl ⟨x, Sym2.mem_mk_left _ _, hx⟩
          · exact Or.inr ⟨x, Sym2.mem_mk_left _ _, hx⟩
    have hb : b.1 ∉ C := fun ⟨_, h⟩ => hab h
    obtain ⟨q, hq, hqU, hqW⟩ := hc U W hU hW hcov
      ⟨Sum.inl a.1, a.2, ⟨a.2, SimpleGraph.Reachable.refl _⟩⟩ ⟨Sum.inl b.1, b.2, hb⟩
    rcases q with v | e
    · exact hqW hqU
    · obtain ⟨x, hx, hxS, hxC⟩ := hqU
      obtain ⟨y, hy, hyC⟩ := hqW
      have hyS : y ∈ S := hq y hy
      apply hyC
      by_cases hxy : x = y
      · subst hxy; exact ⟨hxS, hxC⟩
      · have he : e.1 = s(x, y) := ((Sym2.mem_and_mem_iff hxy).1 ⟨hx, hy⟩)
        have hadj : G.Adj x y := by have := e.2; rw [he] at this; exact this
        exact ⟨hyS, hxC.trans (SimpleGraph.Adj.reachable (G := G.induce S) (u := ⟨x, hxS⟩) (v := ⟨y, hyS⟩) hadj)⟩
  · intro h
    obtain ⟨a⟩ := h.nonempty
    refine ⟨⟨Sum.inl a.1, a.2⟩, isPreconnected_of_forall (Sum.inl a.1) fun p hp => ?_⟩
    rcases p with v | ⟨e, he⟩
    · obtain ⟨w⟩ := h.preconnected a ⟨v, hp⟩
      obtain ⟨t, h1, h2, h3, h4⟩ := walk_conn G S w
      exact ⟨t, h1, h2, h3, h4⟩
    · induction e using Sym2.ind with
      | _ x y =>
        have hx : x ∈ S := hp x (Sym2.mem_mk_left _ _)
        obtain ⟨w⟩ := h.preconnected a ⟨x, hx⟩
        obtain ⟨t, h1, h2, h3, h4⟩ := walk_conn G S w
        have h5 := IsPreconnected.union (α := Space G) (Sum.inl x) h3 (Or.inl rfl) h4
          (pair_conn G x ⟨s(x, y), he⟩ (Sym2.mem_mk_left _ _))
        refine ⟨_, ?_, Or.inl h2, Or.inr (Or.inr rfl), h5⟩
        rintro q (hq | rfl | rfl)
        · exact h1 hq
        · exact hx
        · exact hp

lemma singleton_conn (v : V) : (G.induce ({v} : Set V)).Connected := by
  refine (SimpleGraph.connected_iff _).2 ⟨fun a b => ?_, ⟨⟨v, rfl⟩⟩⟩
  rw [Subsingleton.elim a b]

lemma edge_conn {u v : V} (h : G.Adj u v) : (G.induce ({u, v} : Set V)).Connected :=
  SimpleGraph.induce_pair_connected_of_adj h

lemma char {T : Type} (tree : SimpleGraph T) (X : T → Set V) :
    IsDecomposition G tree X ↔
      ∀ S : Set V, IsConnected (hull G S) → IsConnected (⋃ v ∈ S, hull tree {t | v ∈ X t}) := by
  constructor
  · intro h S hS
    have hS' := (conn_iff G S).1 hS
    have hne : ∀ v, ∃ t, v ∈ X t := fun v => by
      have : v ∈ ⋃ t, X t := by rw [h.cover]; trivial
      simpa using this
    have hY : ∀ v, IsConnected (hull tree {t | v ∈ X t}) := fun v => by
      obtain ⟨t, ht⟩ := hne v
      exact (conn_iff tree _).2 ((SimpleGraph.connected_iff _).2 ⟨h.connected v, ⟨⟨t, ht⟩⟩⟩)
    obtain ⟨a⟩ := hS'.nonempty
    refine IsConnected.biUnion_of_reflTransGen ⟨a.1, a.2⟩ (fun v _ => hY v) fun u hu v hv => ?_
    obtain ⟨w⟩ := hS'.preconnected ⟨u, hu⟩ ⟨v, hv⟩
    have : ∀ (a b : S), (G.induce S).Walk a b → Relation.ReflTransGen
        (fun i j => (hull tree {t | i ∈ X t} ∩ hull tree {t | j ∈ X t}).Nonempty ∧ i ∈ S) a.1 b.1 := by
      intro a b w
      induction w with
      | nil => exact Relation.ReflTransGen.refl
      | @cons x y z hxy _ ih =>
        obtain ⟨t, ht⟩ := h.edge x.1 y.1 hxy
        exact Relation.ReflTransGen.head
          ⟨⟨Sum.inl t, ht (Or.inl rfl), ht (Or.inr rfl)⟩, x.2⟩ ih
    exact this _ _ w
  · intro h
    have hY : ∀ v, IsConnected (hull tree {t | v ∈ X t}) := fun v => by
      simpa using h {v} ((conn_iff G _).2 (singleton_conn G v))
    have hY' := fun v => (conn_iff tree _).1 (hY v)
    refine ⟨?_, fun v => (hY' v).preconnected, ?_⟩
    · refine Set.eq_univ_of_forall fun v => ?_
      obtain ⟨t⟩ := (hY' v).nonempty
      exact Set.mem_iUnion.2 ⟨t.1, t.2⟩
    · intro u v huv
      have h1 := h {u, v} ((conn_iff G _).2 (edge_conn G huv))
      rw [Set.biUnion_pair] at h1
      obtain ⟨p, hp⟩ := (hY u).nonempty
      obtain ⟨q, hq⟩ := (hY v).nonempty
      obtain ⟨r, -, hr1, hr2⟩ := isPreconnected_closed_iff.1 h1.isPreconnected _ _
        (closed_hull tree {t | u ∈ X t}) (closed_hull tree {t | v ∈ X t}) subset_rfl
        ⟨p, Or.inl hp, hp⟩ ⟨q, Or.inr hq, hq⟩
      rcases r with t | ⟨e, he⟩
      · exact ⟨t, by rintro _ (rfl | rfl); exacts [hr1, hr2]⟩
      · induction e using Sym2.ind with
        | _ x y =>
          refine ⟨x, ?_⟩
          rintro _ (rfl | rfl)
          exacts [hr1 x (Sym2.mem_mk_left _ _), hr2 x (Sym2.mem_mk_left _ _)]

end W30C

open OMA.S_mo_120520_c2 W30C in
theorem OMA.solution : type_of% @OMA.S_mo_120520_c2.main := by
  refine ⟨fun V G S => ⟨closed_hull G S, conn_iff G S⟩, fun V T G tree X _ => char G tree X, ?_⟩
  refine ⟨Fin 2, Fin 2, ⊤, ⊤, fun t => {t}, ?_, ?_, ?_⟩
  · rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨SimpleGraph.connected_top, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide
  · intro S hS
    have : (⋃ v ∈ S, {t : Fin 2 | v ∈ ({t} : Set (Fin 2))}) = S := by ext; simp
    rw [this]; exact hS
  · intro h
    obtain ⟨t, ht⟩ := h.edge 0 1 (by simp)
    have h0 : (0 : Fin 2) = t := ht (Or.inl rfl)
    have h1 : (1 : Fin 2) = t := ht (Or.inr rfl)
    exact absurd (h0.trans h1.symm) (by decide)
