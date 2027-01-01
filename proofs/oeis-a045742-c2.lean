import OMAStatements.S_oeis_a045742_c2

/-!
# OEIS A045742: proof of the count (i) and of Mathar's recurrence (ii)

Part (i). `NCC`: noncrossing graphs on an interval of nodes a..b are split at the node a by its
largest neighbour c (or a has no neighbour): the chords left of c, the chord (a, c) and the
chords right of c give a bijection with pairs of smaller graphs. A graph on a..b is connected
iff the left part has every node joined to a or to c and the right part is connected; the left
parts are counted with or without the chord between their end nodes. This gives recursions for
the edge-weighted counts (`wC`, `wD`). `NCB`: the generating series of these counts satisfy
algebraic equations; every series involved is a rational function of the series u of the left
parts, and the series A of (i), with coefficients the sums of |S| - n + 1, and its derivatives
(theta = x d/dx) are checked to satisfy the differential equation of Mathar's recurrence, whose
coefficients give the recurrence for the count. `Fin2`: the count and the formula satisfy the
same recurrence and agree for n = 2, 3, 4.
Part (ii). `Par` is the former edition's proof (upstream repository, proofs/oeis-a045742.lean, by
@JeremyDevs and @hafidh561), copied.
-/

namespace OMA.S_oeis_a045742_c2

namespace NCC
open Classical Finset

variable {n : ℕ}

theorem mem_chords {p : ℕ × ℕ} : p ∈ chords n ↔ p.1 < n ∧ p.2 < n ∧ p.1 < p.2 := by
  simp [chords, and_assoc]

theorem adj_iff {S : Finset (ℕ × ℕ)} {u v : Fin n} :
    (graph n S).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ S ∨ ((v : ℕ), (u : ℕ)) ∈ S) := by
  simp [graph, SimpleGraph.fromRel_adj]

theorem graph_mono {S T : Finset (ℕ × ℕ)} (h : S ⊆ T) : graph n S ≤ graph n T := by
  intro u v huv
  rw [adj_iff] at huv ⊢
  exact ⟨huv.1, huv.2.imp (fun h' => h h') (fun h' => h h')⟩

theorem reach_closed {V : Type*} {G : SimpleGraph V} (W : V → Prop) {x y : V} (hx : W x)
    (hW : ∀ u v, G.Adj u v → W u → W v) (h : G.Reachable x y) : W y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons ha p ih => exact ih (hW _ _ ha hx)

theorem side {S : Finset (ℕ × ℕ)} (A : ℕ → Prop) (hS : ∀ p ∈ S, A p.1 ∧ A p.2) {x y : Fin n}
    (hx : A x) (h : (graph n S).Reachable x y) : A y := by
  refine reach_closed (fun v : Fin n => A v) hx (fun u v huv _ => ?_) h
  rw [adj_iff] at huv
  rcases huv.2 with h' | h'
  · exact (hS _ h').2
  · exact (hS _ h').1

theorem split {P Q : Finset (ℕ × ℕ)} (A B : ℕ → Prop) (c : Fin n)
    (hP : ∀ p ∈ P, A p.1 ∧ A p.2) (hQ : ∀ p ∈ Q, B p.1 ∧ B p.2)
    (hAB : ∀ v : ℕ, A v → B v → v = c) (hBc : B c) {x y : Fin n} (hx : A x)
    (h : (graph n (P ∪ Q)).Reachable x y) :
    (graph n P).Reachable x y ∨ ((graph n P).Reachable x c ∧ (graph n Q).Reachable c y) := by
  refine reach_closed (fun y => (graph n P).Reachable x y ∨
    ((graph n P).Reachable x c ∧ (graph n Q).Reachable c y)) (Or.inl (SimpleGraph.Reachable.refl _))
    (fun u v huv hu => ?_) h
  rw [adj_iff] at huv
  obtain ⟨hne, hmem⟩ := huv
  simp only [mem_union] at hmem
  have hPa : ((u : ℕ), (v : ℕ)) ∈ P ∨ ((v : ℕ), (u : ℕ)) ∈ P → (graph n P).Adj u v :=
    fun h' => adj_iff.2 ⟨hne, h'⟩
  have hQa : ((u : ℕ), (v : ℕ)) ∈ Q ∨ ((v : ℕ), (u : ℕ)) ∈ Q → (graph n Q).Adj u v :=
    fun h' => adj_iff.2 ⟨hne, h'⟩
  have hPu : ((u : ℕ), (v : ℕ)) ∈ P ∨ ((v : ℕ), (u : ℕ)) ∈ P → A u := by
    rintro (h' | h')
    · exact (hP _ h').1
    · exact (hP _ h').2
  have hQu : ((u : ℕ), (v : ℕ)) ∈ Q ∨ ((v : ℕ), (u : ℕ)) ∈ Q → B u := by
    rintro (h' | h')
    · exact (hQ _ h').1
    · exact (hQ _ h').2
  have hcases : (((u : ℕ), (v : ℕ)) ∈ P ∨ ((v : ℕ), (u : ℕ)) ∈ P) ∨
      (((u : ℕ), (v : ℕ)) ∈ Q ∨ ((v : ℕ), (u : ℕ)) ∈ Q) := by tauto
  rcases hu with hu | ⟨hxc, hcu⟩
  · rcases hcases with hp | hq
    · exact Or.inl (hu.trans (hPa hp).reachable)
    · have hAu : A u := side A hP hx hu
      have huc : u = c := Fin.ext (hAB _ hAu (hQu hq))
      subst huc
      exact Or.inr ⟨hu, (hQa hq).reachable⟩
  · rcases hcases with hp | hq
    · have hBu : B u := side B hQ hBc hcu
      have huc : u = c := Fin.ext (hAB _ (hPu hp) hBu)
      subst huc
      exact Or.inl (hxc.trans (hPa hp).reachable)
    · exact Or.inr ⟨hxc, hcu.trans (hQa hq).reachable⟩

theorem cut1 {P Q : Finset (ℕ × ℕ)} (A B : ℕ → Prop) (c : Fin n)
    (hP : ∀ p ∈ P, A p.1 ∧ A p.2) (hQ : ∀ p ∈ Q, B p.1 ∧ B p.2)
    (hAB : ∀ v : ℕ, A v → B v → v = c) (hBc : B c) {x y : Fin n} (hx : A x) (hy : A y)
    (h : (graph n (P ∪ Q)).Reachable x y) : (graph n P).Reachable x y := by
  rcases split A B c hP hQ hAB hBc hx h with h' | ⟨h1, h2⟩
  · exact h'
  · have : y = c := Fin.ext (hAB _ hy (side B hQ hBc h2))
    subst this
    exact h1

theorem cut2 {P Q : Finset (ℕ × ℕ)} (A B : ℕ → Prop) (c : Fin n)
    (hP : ∀ p ∈ P, A p.1 ∧ A p.2) (hQ : ∀ p ∈ Q, B p.1 ∧ B p.2)
    (hAB : ∀ v : ℕ, A v → B v → v = c) (hBc : B c) {x y : Fin n} (hx : A x) (hy : B y)
    (h : (graph n (P ∪ Q)).Reachable x y) :
    (graph n P).Reachable x c ∧ (graph n Q).Reachable c y := by
  rcases split A B c hP hQ hAB hBc hx h with h' | h'
  · have : y = c := Fin.ext (hAB _ (side A hP hx h') hy)
    subst this
    exact ⟨h', SimpleGraph.Reachable.refl _⟩
  · exact h'

theorem graph_insert (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ) (h1 : p.1 < n) (h2 : p.2 < n) (h : p.1 < p.2) :
    graph n (insert p S) = graph n S ⊔ SimpleGraph.edge ⟨p.1, h1⟩ ⟨p.2, h2⟩ := by
  ext u v
  rw [SimpleGraph.sup_adj, adj_iff, adj_iff, SimpleGraph.edge_adj]
  obtain ⟨p1, p2⟩ := p
  simp only [mem_insert, Prod.ext_iff, Fin.ext_iff, ne_eq] at *
  constructor
  · rintro ⟨hne, h'⟩
    by_cases hS : ((u : ℕ), (v : ℕ)) ∈ S ∨ ((v : ℕ), (u : ℕ)) ∈ S
    · exact Or.inl ⟨hne, hS⟩
    · right
      refine ⟨?_, hne⟩
      rcases h' with (⟨a, b⟩ | a) | (⟨a, b⟩ | a)
      · exact Or.inl ⟨a, b⟩
      · exact absurd (Or.inl a) hS
      · exact Or.inr ⟨b, a⟩
      · exact absurd (Or.inr a) hS
  · rintro (⟨hne, h'⟩ | ⟨h', hne⟩)
    · exact ⟨hne, h'.imp Or.inr Or.inr⟩
    · refine ⟨hne, ?_⟩
      rcases h' with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl (Or.inl ⟨a, b⟩)
      · exact Or.inr (Or.inl ⟨b, a⟩)

theorem acyc_insert {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} (hS : S ⊆ chords n) (h1 : p.1 < n) (h2 : p.2 < n)
    (h : p.1 < p.2) (hpS : p ∉ S) :
    (graph n (insert p S)).IsAcyclic ↔
      (graph n S).IsAcyclic ∧ ¬ (graph n S).Reachable ⟨p.1, h1⟩ ⟨p.2, h2⟩ := by
  rw [graph_insert S p h1 h2 h, SimpleGraph.isAcyclic_sup_fromEdgeSet_iff]
  have hne : (⟨p.1, h1⟩ : Fin n) ≠ ⟨p.2, h2⟩ := by
    intro e; simp [Fin.ext_iff] at e; omega
  have hna : ¬ (graph n S).Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩ := by
    rw [adj_iff]
    rintro ⟨_, h' | h'⟩
    · exact hpS h'
    · have := (mem_chords.1 (hS h')).2.2
      simp at this; omega
  constructor
  · rintro ⟨ha, hr⟩
    exact ⟨ha, fun hh => (hr hh).elim hne hna⟩
  · rintro ⟨ha, hr⟩
    exact ⟨ha, fun hh => absurd hh hr⟩


theorem reach_sup_edge {V : Type*} {G : SimpleGraph V} {u v y1 y : V}
    (h : (G ⊔ SimpleGraph.edge u v).Reachable y1 y) :
    G.Reachable y1 y ∨ (G.Reachable y1 u ∧ G.Reachable v y) ∨ (G.Reachable y1 v ∧ G.Reachable u y) := by
  refine reach_closed (fun y => G.Reachable y1 y ∨ (G.Reachable y1 u ∧ G.Reachable v y) ∨
    (G.Reachable y1 v ∧ G.Reachable u y)) (Or.inl (SimpleGraph.Reachable.refl _))
    (fun a b hab ha => ?_) h
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab
  rcases hab with hab | ⟨hab, _⟩
  · rcases ha with ha | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (ha.trans hab.reachable)
    · exact Or.inr (Or.inl ⟨h1, h2.trans hab.reachable⟩)
    · exact Or.inr (Or.inr ⟨h1, h2.trans hab.reachable⟩)
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ha with ha | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨ha, SimpleGraph.Reachable.refl _⟩)
      · exact Or.inr (Or.inl ⟨h1, SimpleGraph.Reachable.refl _⟩)
      · exact Or.inl h1
    · rcases ha with ha | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨ha, SimpleGraph.Reachable.refl _⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨h1, SimpleGraph.Reachable.refl _⟩)

noncomputable def GA (n a b : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (chords n).powerset.filter (fun S => (∀ p ∈ S, a ≤ p.1 ∧ p.2 ≤ b) ∧ NonCrossing S)

noncomputable def GAo (n a b : ℕ) : Finset (Finset (ℕ × ℕ)) := (GA n a b).filter (fun S => (a, b) ∉ S)

def mu (a : ℕ) (S : Finset (ℕ × ℕ)) : ℕ := (S.filter (fun p => p.1 = a)).sup Prod.snd

def glue (a c : ℕ) (q : Finset (ℕ × ℕ) × Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := insert (a, c) (q.1 ∪ q.2)

def cutp (a c : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) × Finset (ℕ × ℕ) :=
  ((S.filter (fun p => p.2 ≤ c)).erase (a, c), S.filter (fun p => c ≤ p.1))

theorem mem_GA {a b : ℕ} {S : Finset (ℕ × ℕ)} : S ∈ GA n a b ↔
    S ⊆ chords n ∧ (∀ p ∈ S, a ≤ p.1 ∧ p.2 ≤ b) ∧ NonCrossing S := by
  simp [GA]

theorem mem_GAo {a b : ℕ} {S : Finset (ℕ × ℕ)} : S ∈ GAo n a b ↔ S ∈ GA n a b ∧ (a, b) ∉ S := by
  simp [GAo]

theorem nc_mono {S T : Finset (ℕ × ℕ)} (h : S ⊆ T) (hT : NonCrossing T) : NonCrossing S :=
  fun p hp q hq => hT p (h hp) q (h hq)

theorem glue_facts {a b c : ℕ} {L R : Finset (ℕ × ℕ)} (hac : a < c) (hcb : c ≤ b) (hb : b < n)
    (hL : L ∈ GAo n a c) (hR : R ∈ GA n c b) :
    glue a c (L, R) ∈ GA n a b ∧ (a, c) ∉ L ∪ R ∧ Disjoint L R ∧ mu a (glue a c (L, R)) = c ∧
      (a, c) ∈ glue a c (L, R) := by
  rw [mem_GAo, mem_GA] at hL
  rw [mem_GA] at hR
  obtain ⟨⟨hLc, hLi, hLn⟩, hacL⟩ := hL
  obtain ⟨hRc, hRi, hRn⟩ := hR
  have hL' : ∀ x ∈ L, a ≤ x.1 ∧ x.2 ≤ c ∧ x.1 < x.2 :=
    fun x hx => ⟨(hLi x hx).1, (hLi x hx).2, (mem_chords.1 (hLc hx)).2.2⟩
  have hR' : ∀ x ∈ R, c ≤ x.1 ∧ x.2 ≤ b ∧ x.1 < x.2 :=
    fun x hx => ⟨(hRi x hx).1, (hRi x hx).2, (mem_chords.1 (hRc hx)).2.2⟩
  have hacR : (a, c) ∉ R := by
    intro h'; have := hR' _ h'; simp at this; omega
  have hnot : (a, c) ∉ L ∪ R := by simp [hacL, hacR]
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have := hL' x hx; have := hR' x hx'; omega
  have hmem : ∀ x ∈ glue a c (L, R), x = (a, c) ∨ x ∈ L ∨ x ∈ R := by
    intro x hx; simpa [glue] using hx
  refine ⟨?_, hnot, hdisj, ?_, by simp [glue]⟩
  · rw [mem_GA]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases hmem x hx with rfl | h' | h'
      · rw [mem_chords]; simp; omega
      · exact hLc h'
      · exact hRc h'
    · intro x hx
      rcases hmem x hx with rfl | h' | h'
      · simp; omega
      · have := hL' x h'; omega
      · have := hR' x h'; omega
    · intro x hx y hy
      rcases hmem x hx with rfl | h' | h'
      · rcases hmem y hy with rfl | h'' | h''
        · simp
        · have := hL' y h''; simp; omega
        · have := hR' y h''; simp; omega
      · rcases hmem y hy with rfl | h'' | h''
        · have := hL' x h'; simp; omega
        · exact hLn x h' y h''
        · have := hL' x h'; have := hR' y h''; omega
      · rcases hmem y hy with rfl | h'' | h''
        · have := hR' x h'; simp; omega
        · have := hL' y h''; have := hR' x h'; omega
        · exact hRn x h' y h''
  · apply le_antisymm
    · apply Finset.sup_le
      intro x hx
      rw [mem_filter] at hx
      rcases hmem x hx.1 with rfl | h' | h'
      · simp
      · exact (hL' x h').2.1
      · have := hR' x h'; omega
    · show c ≤ ((insert (a, c) (L ∪ R)).filter (fun p => p.1 = a)).sup Prod.snd
      have hm : ((a, c) : ℕ × ℕ) ∈ (insert (a, c) (L ∪ R)).filter (fun p => p.1 = a) :=
        mem_filter.2 ⟨mem_insert_self _ _, rfl⟩
      exact Finset.le_sup (f := Prod.snd) hm

theorem max_facts {a b c : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ GA n a b) (hne : ¬ ∀ p ∈ S, p.1 ≠ a)
    (hmu : mu a S = c) :
    (a, c) ∈ S ∧ (∀ p ∈ S, p.1 = a → p.2 ≤ c) ∧ (∀ p ∈ S, p.2 ≤ c ∨ c ≤ p.1) := by
  rw [mem_GA] at hS
  obtain ⟨hSc, hSi, hSn⟩ := hS
  push Not at hne
  obtain ⟨p0, hp0, hp0a⟩ := hne
  have hnonempty : (S.filter (fun p => p.1 = a)).Nonempty := ⟨p0, mem_filter.2 ⟨hp0, hp0a⟩⟩
  obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup _ hnonempty Prod.snd
  rw [mem_filter] at hq
  have hac : (a, c) ∈ S := by
    have : q = (a, c) := by
      rw [← hmu, mu, hqe]; exact Prod.ext hq.2 rfl
    rw [← this]; exact hq.1
  have hmax : ∀ p ∈ S, p.1 = a → p.2 ≤ c := by
    intro p hp hpa
    rw [← hmu]
    exact Finset.le_sup (f := Prod.snd) (mem_filter.2 ⟨hp, hpa⟩)
  refine ⟨hac, hmax, fun p hp => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 := hSi p hp
  rcases Nat.eq_or_lt_of_le h1.1 with h | h
  · have := hmax p hp h.symm; omega
  · exact hSn (a, c) hac p hp ⟨h, hcon.2, hcon.1⟩

theorem piece {M : Type*} [AddCommMonoid M] (g : Finset (ℕ × ℕ) → M) {a b c : ℕ}
    (hac : a < c) (hcb : c ≤ b) (hb : b < n) :
    ∑ S ∈ ((GA n a b).filter (fun S => ¬ ∀ p ∈ S, p.1 ≠ a)).filter (fun S => mu a S = c), g S =
      ∑ q ∈ GAo n a c ×ˢ GA n c b, g (glue a c q) := by
  have hgc : ∀ S ∈ ((GA n a b).filter (fun S => ¬ ∀ p ∈ S, p.1 ≠ a)).filter (fun S => mu a S = c),
      glue a c (cutp a c S) = S := by
    intro S hS
    simp only [mem_filter] at hS
    obtain ⟨hac', _, hK⟩ := max_facts hS.1.1 hS.1.2 hS.2
    ext x
    simp only [glue, cutp, mem_insert, mem_union, mem_erase, mem_filter]
    constructor
    · rintro (rfl | ⟨_, hx, _⟩ | ⟨hx, _⟩)
      · exact hac'
      · exact hx
      · exact hx
    · intro hx
      by_cases hxe : x = (a, c)
      · exact Or.inl hxe
      · rcases hK x hx with h' | h'
        · exact Or.inr (Or.inl ⟨hxe, hx, h'⟩)
        · exact Or.inr (Or.inr ⟨hx, h'⟩)
  refine Finset.sum_nbij' (cutp a c) (glue a c) ?_ ?_ hgc ?_ ?_
  · intro S hS
    have hS' := hS
    simp only [mem_filter] at hS'
    have hSF := hS'.1.1
    rw [mem_GA] at hSF
    obtain ⟨hSc, hSi, hSn⟩ := hSF
    rw [mem_product, mem_GAo, mem_GA, mem_GA]
    have hsub1 : (cutp a c S).1 ⊆ S := fun x hx => by
      simp only [cutp, mem_erase, mem_filter] at hx; exact hx.2.1
    have hsub2 : (cutp a c S).2 ⊆ S := fun x hx => by
      simp only [cutp, mem_filter] at hx; exact hx.1
    refine ⟨⟨⟨hsub1.trans hSc, fun x hx => ?_, nc_mono hsub1 hSn⟩, ?_⟩,
      hsub2.trans hSc, fun x hx => ?_, nc_mono hsub2 hSn⟩
    · simp only [cutp, mem_erase, mem_filter] at hx
      exact ⟨(hSi x hx.2.1).1, hx.2.2⟩
    · simp [cutp]
    · simp only [cutp, mem_filter] at hx
      exact ⟨hx.2, (hSi x hx.1).2⟩
  · intro q hq
    rw [mem_product] at hq
    obtain ⟨hF, -, -, hmu, hmem⟩ := glue_facts (L := q.1) (R := q.2) hac hcb hb hq.1 hq.2
    simp only [mem_filter]
    exact ⟨⟨hF, fun h' => h' _ hmem rfl⟩, hmu⟩
  · intro q hq
    rw [mem_product] at hq
    obtain ⟨-, hnot, hdisj, -, -⟩ := glue_facts (L := q.1) (R := q.2) hac hcb hb hq.1 hq.2
    have hL := hq.1
    have hR := hq.2
    rw [mem_GAo, mem_GA] at hL
    rw [mem_GA] at hR
    have hL' : ∀ x ∈ q.1, a ≤ x.1 ∧ x.2 ≤ c ∧ x.1 < x.2 :=
      fun x hx => ⟨(hL.1.2.1 x hx).1, (hL.1.2.1 x hx).2, (mem_chords.1 (hL.1.1 hx)).2.2⟩
    have hR' : ∀ x ∈ q.2, c ≤ x.1 ∧ x.2 ≤ b ∧ x.1 < x.2 :=
      fun x hx => ⟨(hR.2.1 x hx).1, (hR.2.1 x hx).2, (mem_chords.1 (hR.1 hx)).2.2⟩
    simp only [mem_union, not_or] at hnot
    refine Prod.ext ?_ ?_
    · ext x
      simp only [glue, cutp, mem_erase, mem_filter, mem_insert, mem_union]
      constructor
      · rintro ⟨hxe, rfl | hx | hx, hx2⟩
        · exact absurd rfl hxe
        · exact hx
        · have := hR' x hx; omega
      · intro hx
        exact ⟨fun e => hnot.1 (e ▸ hx), Or.inr (Or.inl hx), (hL' x hx).2.1⟩
    · ext x
      simp only [glue, cutp, mem_filter, mem_insert, mem_union]
      constructor
      · rintro ⟨rfl | hx | hx, hx2⟩
        · simp at hx2; omega
        · have := hL' x hx; omega
        · exact hx
      · intro hx
        exact ⟨Or.inr (Or.inr hx), (hR' x hx).1⟩
  · intro S hS
    rw [hgc S hS]

theorem decomp {M : Type*} [AddCommMonoid M] (g : Finset (ℕ × ℕ) → M) {a b : ℕ}
    (hb : b < n) :
    ∑ S ∈ GA n a b, g S = ∑ S ∈ GA n (a + 1) b, g S +
      ∑ c ∈ Ioc a b, ∑ q ∈ GAo n a c ×ˢ GA n c b, g (glue a c q) := by
  rw [← sum_filter_add_sum_filter_not (GA n a b) (fun S => ∀ p ∈ S, p.1 ≠ a)]
  congr 1
  · apply sum_congr _ (fun _ _ => rfl)
    ext S
    simp only [GA, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hc, hi, hnc⟩, hiso⟩
      exact ⟨hc, fun p hp => ⟨by have := hi p hp; have := hiso p hp; omega, (hi p hp).2⟩, hnc⟩
    · rintro ⟨hc, hi, hnc⟩
      exact ⟨⟨hc, fun p hp => ⟨by have := hi p hp; omega, (hi p hp).2⟩, hnc⟩,
        fun p hp => by have := hi p hp; omega⟩
  · rw [← sum_fiberwise_of_maps_to (g := mu a) (t := Ioc a b)]
    · exact sum_congr rfl (fun c hc => by
        rw [mem_Ioc] at hc
        exact piece g hc.1 hc.2 hb)
    · intro S hS
      rw [mem_filter] at hS
      have hS1 := hS.1
      rw [mem_GA] at hS1
      obtain ⟨hac', _, _⟩ := max_facts hS.1 hS.2 rfl
      have hc := mem_chords.1 (hS1.1 hac')
      have hi := hS1.2.1 _ hac'
      simp only at hc hi
      rw [mem_Ioc]
      exact ⟨hc.2.2, hi.2⟩


def ConnI (n : ℕ) (S : Finset (ℕ × ℕ)) (a b : ℕ) : Prop :=
  ∀ (ha : a < n) (u : Fin n), a ≤ (u : ℕ) → (u : ℕ) ≤ b → (graph n S).Reachable ⟨a, ha⟩ u

def TwoI (n : ℕ) (S : Finset (ℕ × ℕ)) (a b : ℕ) : Prop :=
  ∀ (ha : a < n) (hb : b < n) (u : Fin n), a ≤ (u : ℕ) → (u : ℕ) ≤ b →
    (graph n S).Reachable ⟨a, ha⟩ u ∨ (graph n S).Reachable ⟨b, hb⟩ u

theorem reach_ins {L : Finset (ℕ × ℕ)} {x y : ℕ} (hx : x < n) (hy : y < n) (hxy : x < y) {p u : Fin n}
    (h : (graph n (insert (x, y) L)).Reachable p u) :
    (graph n L).Reachable p u ∨ (graph n L).Reachable ⟨x, hx⟩ u ∨ (graph n L).Reachable ⟨y, hy⟩ u := by
  rw [graph_insert L (x, y) hx hy hxy] at h
  rcases reach_sup_edge h with h' | ⟨_, h'⟩ | ⟨_, h'⟩
  · exact Or.inl h'
  · exact Or.inr (Or.inr h')
  · exact Or.inr (Or.inl h')

/-- Common setting for a glued edge set. -/
theorem glue_sides {a b c : ℕ} {L R : Finset (ℕ × ℕ)} (hac : a < c) (hL : L ∈ GAo n a c)
    (hR : R ∈ GA n c b) :
    (∀ p ∈ insert (a, c) L, p.1 ≤ c ∧ p.2 ≤ c) ∧ (∀ p ∈ R, c ≤ p.1 ∧ c ≤ p.2) ∧
      glue a c (L, R) = insert (a, c) L ∪ R := by
  rw [mem_GAo, mem_GA] at hL
  rw [mem_GA] at hR
  refine ⟨fun p hp => ?_, fun p hp => ?_, by simp [glue, insert_union]⟩
  · rw [mem_insert] at hp
    rcases hp with rfl | hp
    · simp; omega
    · have := hL.1.2.1 p hp; have := (mem_chords.1 (hL.1.1 hp)).2.2; omega
  · have := hR.2.1 p hp; have := (mem_chords.1 (hR.1 hp)).2.2; omega

theorem conn_glue {a b c : ℕ} {L R : Finset (ℕ × ℕ)} (hac : a < c) (hcb : c ≤ b) (hb : b < n)
    (hL : L ∈ GAo n a c) (hR : R ∈ GA n c b) :
    ConnI n (glue a c (L, R)) a b ↔ TwoI n L a c ∧ ConnI n R c b := by
  have han : a < n := by omega
  have hcn : c < n := by omega
  obtain ⟨hP, hQ, he⟩ := glue_sides hac hL hR
  have hAB : ∀ v : ℕ, (fun v => v ≤ c) v → (fun v => c ≤ v) v → v = (⟨c, hcn⟩ : Fin n) :=
    fun v (h1 : v ≤ c) (h2 : c ≤ v) => show v = c by omega
  have hacS : (graph n (glue a c (L, R))).Reachable ⟨a, han⟩ ⟨c, hcn⟩ :=
    (adj_iff.2 ⟨by simp [Fin.ext_iff]; omega, Or.inl (by simp [glue])⟩).reachable
  have hLS : graph n L ≤ graph n (glue a c (L, R)) := graph_mono (by intro x hx; simp [glue, hx])
  have hRS : graph n R ≤ graph n (glue a c (L, R)) := graph_mono (by intro x hx; simp [glue, hx])
  constructor
  · intro hC
    refine ⟨fun _ _ u hu1 hu2 => ?_, fun _ u hu1 hu2 => ?_⟩
    · have h := hC han u hu1 (by omega)
      rw [he] at h
      have hp := cut1 (fun v => v ≤ c) (fun v => c ≤ v) ⟨c, hcn⟩ hP hQ hAB (le_refl c)
        (show a ≤ c by omega) (show (u : ℕ) ≤ c from hu2) h
      rcases reach_ins han hcn hac hp with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inl h'
      · exact Or.inr h'
    · have h := hC han u (by omega) hu2
      rw [he] at h
      exact (cut2 (fun v => v ≤ c) (fun v => c ≤ v) ⟨c, hcn⟩ hP hQ hAB (le_refl c)
        (show a ≤ c by omega) (show c ≤ (u : ℕ) from hu1) h).2
  · rintro ⟨hT, hC⟩ _ u hu1 hu2
    by_cases huc : (u : ℕ) ≤ c
    · rcases hT han hcn u hu1 huc with h' | h'
      · exact h'.mono hLS
      · exact hacS.trans (h'.mono hLS)
    · exact hacS.trans ((hC hcn u (by omega) hu2).mono hRS)

theorem two_glue {a b c : ℕ} {L R : Finset (ℕ × ℕ)} (hac : a < c) (hcb : c < b) (hb : b < n)
    (hL : L ∈ GAo n a c) (hR : R ∈ GA n c b) :
    TwoI n (glue a c (L, R)) a b ↔ TwoI n L a c ∧ TwoI n R c b := by
  have han : a < n := by omega
  have hcn : c < n := by omega
  obtain ⟨hP, hQ, he⟩ := glue_sides hac hL hR
  have hAB : ∀ v : ℕ, (fun v => v ≤ c) v → (fun v => c ≤ v) v → v = (⟨c, hcn⟩ : Fin n) :=
    fun v (h1 : v ≤ c) (h2 : c ≤ v) => show v = c by omega
  have hBA : ∀ v : ℕ, (fun v => c ≤ v) v → (fun v => v ≤ c) v → v = (⟨c, hcn⟩ : Fin n) :=
    fun v (h1 : c ≤ v) (h2 : v ≤ c) => show v = c by omega
  have hacS : (graph n (glue a c (L, R))).Reachable ⟨a, han⟩ ⟨c, hcn⟩ :=
    (adj_iff.2 ⟨by simp [Fin.ext_iff]; omega, Or.inl (by simp [glue])⟩).reachable
  have hLS : graph n L ≤ graph n (glue a c (L, R)) := graph_mono (by intro x hx; simp [glue, hx])
  have hRS : graph n R ≤ graph n (glue a c (L, R)) := graph_mono (by intro x hx; simp [glue, hx])
  constructor
  · intro hT
    refine ⟨fun _ _ u hu1 hu2 => ?_, fun _ _ u hu1 hu2 => ?_⟩
    · rcases hT han hb u hu1 (by omega) with h | h
      · rw [he] at h
        have hp := cut1 (fun v => v ≤ c) (fun v => c ≤ v) ⟨c, hcn⟩ hP hQ hAB (le_refl c)
          (show a ≤ c by omega) (show (u : ℕ) ≤ c from hu2) h
        rcases reach_ins han hcn hac hp with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inl h'
        · exact Or.inr h'
      · rw [he, union_comm] at h
        have hp := (cut2 (fun v => c ≤ v) (fun v => v ≤ c) ⟨c, hcn⟩ hQ hP hBA (le_refl c)
          (show c ≤ b by omega) (show (u : ℕ) ≤ c from hu2) h).2
        rcases reach_ins han hcn hac hp with h' | h' | h'
        · exact Or.inr h'
        · exact Or.inl h'
        · exact Or.inr h'
    · rcases hT han hb u (by omega) hu2 with h | h
      · rw [he] at h
        exact Or.inl (cut2 (fun v => v ≤ c) (fun v => c ≤ v) ⟨c, hcn⟩ hP hQ hAB (le_refl c)
          (show a ≤ c by omega) (show c ≤ (u : ℕ) from hu1) h).2
      · rw [he, union_comm] at h
        exact Or.inr (cut1 (fun v => c ≤ v) (fun v => v ≤ c) ⟨c, hcn⟩ hQ hP hBA (le_refl c)
          (show c ≤ b by omega) (show c ≤ (u : ℕ) from hu1) h)
  · rintro ⟨hT, hT'⟩ _ _ u hu1 hu2
    by_cases huc : (u : ℕ) ≤ c
    · rcases hT han hcn u hu1 huc with h' | h'
      · exact Or.inl (h'.mono hLS)
      · exact Or.inl (hacS.trans (h'.mono hLS))
    · rcases hT' hcn hb u (by omega) hu2 with h' | h'
      · exact Or.inl (hacS.trans (h'.mono hRS))
      · exact Or.inr (h'.mono hRS)

theorem iso_reach {a b : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ GA n (a + 1) b) (ha : a < n) {u : Fin n}
    (h : (graph n S).Reachable ⟨a, ha⟩ u) : (u : ℕ) = a := by
  rw [mem_GA] at hS
  exact reach_closed (fun v : Fin n => (v : ℕ) = a) rfl (fun u v huv hu => by
    rw [adj_iff] at huv
    rcases huv.2 with h' | h'
    · have := (hS.2.1 _ h').1; simp only at this hu; omega
    · have h1 := (hS.2.1 _ h').1
      have h2 := (mem_chords.1 (hS.1 h')).2.2
      simp only at h1 h2 hu; omega) h

theorem iso_conn {a b : ℕ} {S : Finset (ℕ × ℕ)} (hab : a < b) (hb : b < n) (hS : S ∈ GA n (a + 1) b) :
    ¬ ConnI n S a b := by
  intro h
  have := iso_reach hS (by omega) (h (by omega) ⟨b, hb⟩ (by simp; omega) (by simp))
  simp at this; omega

theorem iso_two {a b : ℕ} {S : Finset (ℕ × ℕ)} (hab : a < b) (hb : b < n) (hS : S ∈ GA n (a + 1) b) :
    TwoI n S a b ↔ ConnI n S (a + 1) b := by
  have han : a < n := by omega
  have ha1 : a + 1 < n := by omega
  have key : ∀ (h : TwoI n S a b) (u : Fin n), a + 1 ≤ (u : ℕ) → (u : ℕ) ≤ b →
      (graph n S).Reachable ⟨b, hb⟩ u := by
    intro h u hu1 hu2
    rcases h han hb u (by omega) hu2 with h' | h'
    · have := iso_reach hS han h'; omega
    · exact h'
  constructor
  · intro h _ u hu1 hu2
    exact (key h ⟨a + 1, ha1⟩ (le_refl _) (by simp; omega)).symm.trans (key h u hu1 hu2)
  · intro h _ _ u hu1 hu2
    by_cases hua : (u : ℕ) = a
    · left
      have : u = ⟨a, han⟩ := Fin.ext hua
      rw [this]
    · right
      exact (h ha1 ⟨b, hb⟩ (by simp; omega) (by simp)).symm.trans (h ha1 u (by omega) hu2)


theorem GA_sub {a b : ℕ} {S T : Finset (ℕ × ℕ)} (h : T ⊆ S) (hS : S ∈ GA n a b) : T ∈ GA n a b := by
  rw [mem_GA] at hS ⊢
  exact ⟨h.trans hS.1, fun p hp => hS.2.1 p (h hp), nc_mono h hS.2.2⟩

theorem ins_facts {c b : ℕ} (hcb : c < b) (hb : b < n) {S : Finset (ℕ × ℕ)} (hS : S ∈ GAo n c b) :
    insert (c, b) S ∈ GA n c b ∧ (TwoI n (insert (c, b) S) c b ↔ TwoI n S c b) := by
  have hcn : c < n := by omega
  rw [mem_GAo, mem_GA] at hS
  obtain ⟨⟨hSc, hSi, hSn⟩, _⟩ := hS
  refine ⟨?_, ?_⟩
  · rw [mem_GA]
    refine ⟨insert_subset (mem_chords.2 ⟨hcn, hb, hcb⟩) hSc, fun p hp => ?_, fun p hp q hq => ?_⟩
    · rw [mem_insert] at hp
      rcases hp with rfl | hp
      · simp
      · exact hSi p hp
    · rw [mem_insert] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · simp
      · have := hSi q hq; simp; omega
      · have := hSi p hp; simp; omega
      · exact hSn p hp q hq
  · have hmono : graph n S ≤ graph n (insert (c, b) S) := graph_mono (subset_insert _ _)
    constructor
    · intro h hc' hb' u hu1 hu2
      rcases h hc' hb' u hu1 hu2 with h' | h'
      · rcases reach_ins hcn hb hcb h' with h'' | h'' | h''
        · exact Or.inl h''
        · exact Or.inl h''
        · exact Or.inr h''
      · rcases reach_ins hcn hb hcb h' with h'' | h'' | h''
        · exact Or.inr h''
        · exact Or.inl h''
        · exact Or.inr h''
    · intro h hc' hb' u hu1 hu2
      rcases h hc' hb' u hu1 hu2 with h' | h'
      · exact Or.inl (h'.mono hmono)
      · exact Or.inr (h'.mono hmono)

theorem two_total {R : Type*} [CommSemiring R] (y : R) {c b : ℕ} (hcb : c < b) (hb : b < n) :
    ∑ S ∈ (GA n c b).filter (fun S => TwoI n S c b), y ^ S.card =
      (1 + y) * ∑ S ∈ (GAo n c b).filter (fun S => TwoI n S c b), y ^ S.card := by
  rw [← sum_filter_add_sum_filter_not ((GA n c b).filter (fun S => TwoI n S c b))
    (fun S => (c, b) ∉ S), add_mul, one_mul]
  congr 1
  · apply sum_congr _ (fun _ _ => rfl)
    ext S; simp only [GAo, mem_filter]; tauto
  · rw [mul_sum]
    refine Finset.sum_nbij' (fun S => S.erase (c, b)) (insert (c, b)) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, not_not] at hS
      have hE : S.erase (c, b) ∈ GAo n c b :=
        mem_GAo.2 ⟨GA_sub (erase_subset _ _) hS.1.1, notMem_erase _ _⟩
      have := (ins_facts hcb hb hE).2
      rw [insert_erase hS.2] at this
      exact mem_filter.2 ⟨hE, this.1 hS.1.2⟩
    · intro S hS
      rw [mem_filter] at hS
      obtain ⟨h1, h2⟩ := ins_facts hcb hb hS.1
      simp only [mem_filter, not_not]
      exact ⟨⟨h1, h2.2 hS.2⟩, mem_insert_self _ _⟩
    · intro S hS
      simp only [mem_filter, not_not] at hS
      exact insert_erase hS.2
    · intro S hS
      rw [mem_filter, mem_GAo] at hS
      exact erase_insert hS.1.2
    · intro S hS
      simp only [mem_filter, not_not] at hS
      rw [← card_erase_add_one hS.2, pow_succ, mul_comm]

theorem GA_self {a : ℕ} : GA n a a = {∅} := by
  ext S
  rw [mem_GA, mem_singleton]
  constructor
  · rintro ⟨hc, hi, -⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have := hi p hp
    have := (mem_chords.1 (hc hp)).2.2
    omega
  · rintro rfl
    exact ⟨empty_subset _, by simp, fun p hp => by simp at hp⟩

theorem glue_card {a b c : ℕ} {L R : Finset (ℕ × ℕ)} (hac : a < c) (hcb : c ≤ b) (hb : b < n)
    (hL : L ∈ GAo n a c) (hR : R ∈ GA n c b) : (glue a c (L, R)).card = L.card + R.card + 1 := by
  obtain ⟨-, hn, hd, -, -⟩ := glue_facts hac hcb hb hL hR
  rw [glue, card_insert_of_notMem hn, card_union_of_disjoint hd]

section weights
variable {R : Type*} [CommRing R]

theorem prod_ite (y : R) {a b c : ℕ} (hac : a < c) (hcb : c ≤ b) (hb : b < n)
    (Φ P Q : Finset (ℕ × ℕ) → Prop)
    (hΦ : ∀ L ∈ GAo n a c, ∀ R' ∈ GA n c b, (Φ (glue a c (L, R')) ↔ P L ∧ Q R')) :
    ∑ q ∈ GAo n a c ×ˢ GA n c b, (if Φ (glue a c q) then y ^ (glue a c q).card else 0) =
      y * (∑ L ∈ (GAo n a c).filter P, y ^ L.card) * ∑ R' ∈ (GA n c b).filter Q, y ^ R'.card := by
  rw [sum_filter, sum_filter, sum_product, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro L hL
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro R' hR'
  simp only [hΦ L hL R' hR', glue_card hac hcb hb hL hR']
  by_cases hP : P L <;> by_cases hQ : Q R' <;> simp [hP, hQ] <;> ring

noncomputable def CS (y : R) (n a b : ℕ) : R :=
  ∑ S ∈ (GA n a b).filter (fun S => ConnI n S a b), y ^ S.card

noncomputable def DS (y : R) (n a b : ℕ) : R :=
  ∑ S ∈ (GAo n a b).filter (fun S => TwoI n S a b), y ^ S.card

theorem recC (y : R) {a b : ℕ} (hab : a < b) (hb : b < n) :
    CS y n a b = ∑ c ∈ Ioc a b, y * DS y n a c * CS y n c b := by
  rw [CS, sum_filter, decomp _ hb]
  rw [sum_eq_zero (fun S hS => if_neg (iso_conn hab hb hS)), zero_add]
  apply sum_congr rfl
  intro c hc
  rw [mem_Ioc] at hc
  exact prod_ite y hc.1 hc.2 hb (fun S => ConnI n S a b) (fun L => TwoI n L a c)
    (fun R' => ConnI n R' c b) (fun L hL R' hR' => conn_glue hc.1 hc.2 hb hL hR')

theorem recD (y : R) {a b : ℕ} (hab : a < b) (hb : b < n) :
    DS y n a b = CS y n (a + 1) b + ∑ c ∈ Ioo a b, y * DS y n a c * ((1 + y) * DS y n c b) := by
  have h1 : (GAo n a b).filter (fun S => TwoI n S a b) =
      (GA n a b).filter (fun S => (a, b) ∉ S ∧ TwoI n S a b) := by
    rw [GAo, filter_filter]
  rw [DS, h1, sum_filter, decomp _ hb]
  congr 1
  · rw [CS, sum_filter]
    apply sum_congr rfl
    intro S hS
    have hn : (a, b) ∉ S := by
      intro h
      have := ((mem_GA.1 hS).2.1 _ h).1
      simp at this
    simp only [hn, not_false_eq_true, true_and, iso_two hab hb hS]
  · rw [← Ioo_insert_right hab, sum_insert (by simp)]
    rw [sum_eq_zero (s := GAo n a b ×ˢ GA n b b), zero_add]
    · apply sum_congr rfl
      intro c hc
      rw [mem_Ioo] at hc
      have ht := two_total y hc.2 hb
      unfold DS
      rw [← ht]
      have hΦ : ∀ L ∈ GAo n a c, ∀ R' ∈ GA n c b,
          ((fun S => (a, b) ∉ S ∧ TwoI n S a b) (glue a c (L, R')) ↔
            (fun L => TwoI n L a c) L ∧ (fun R' => TwoI n R' c b) R') := by
        intro L hL R' hR'
        simp only
        rw [two_glue hc.1 hc.2 hb hL hR']
        have hn : (a, b) ∉ glue a c (L, R') := by
          rw [mem_GAo, mem_GA] at hL
          rw [mem_GA] at hR'
          intro h
          simp only [glue, mem_insert, mem_union] at h
          rcases h with h | h | h
          · simp at h; omega
          · have := (hL.1.2.1 _ h).2; simp at this; omega
          · have := (hR'.2.1 _ h).1; simp at this; omega
        simp [hn]
      convert prod_ite y hc.1 hc.2.le hb (fun S => (a, b) ∉ S ∧ TwoI n S a b) (fun L => TwoI n L a c)
        (fun R' => TwoI n R' c b) hΦ using 3
    · intro q hq
      rw [mem_product] at hq
      obtain ⟨-, -, -, -, this⟩ := glue_facts hab (le_refl b) hb hq.1 hq.2
      rw [if_neg]
      rintro ⟨h, -⟩
      exact h this

mutual
def wC (y : R) : ℕ → R
  | 0 => 1
  | m + 1 => ∑ j : Fin (m + 1), y * wD y (j + 1) * wC y (m - j)
termination_by m => 2 * m + 1
decreasing_by all_goals omega
def wD (y : R) : ℕ → R
  | 0 => 0
  | m + 1 => wC y m + ∑ j : Fin m, y * wD y (j + 1) * ((1 + y) * wD y (m - j))
termination_by m => 2 * m
decreasing_by all_goals omega
end

theorem wC_succ (y : R) (m : ℕ) :
    wC y (m + 1) = ∑ j ∈ range (m + 1), y * wD y (j + 1) * wC y (m - j) := by
  rw [wC, Fin.sum_univ_eq_sum_range (fun j => y * wD y (j + 1) * wC y (m - j))]

theorem wD_succ (y : R) (m : ℕ) :
    wD y (m + 1) = wC y m + ∑ j ∈ range m, y * wD y (j + 1) * ((1 + y) * wD y (m - j)) := by
  rw [wD, Fin.sum_univ_eq_sum_range (fun j => y * wD y (j + 1) * ((1 + y) * wD y (m - j)))]

theorem CS_self (y : R) {a : ℕ} : CS y n a a = 1 := by
  rw [CS, GA_self]
  have : ConnI n ∅ a a := by
    intro ha u h1 h2
    have : u = ⟨a, ha⟩ := Fin.ext (by simp only; omega)
    rw [this]
  rw [filter_singleton, if_pos this, sum_singleton, card_empty, pow_zero]

theorem weights (y : R) (m : ℕ) : ∀ a b, b < n → b = a + m →
    CS y n a b = wC y m ∧ (0 < m → DS y n a b = wD y m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a b hb hm
  rcases m with _ | m
  · subst hm
    rw [CS_self]
    simp [wC]
  · have hab : a < b := by omega
    have hD : DS y n a b = wD y (m + 1) := by
      rw [recD y hab hb, wD_succ, (ih m (by omega) (a + 1) b hb (by omega)).1]
      congr 1
      have hI : Ioo a b = Ico (a + 1) b := by ext x; simp only [mem_Ioo, mem_Ico]; omega
      rw [hI, sum_Ico_eq_sum_range, show b - (a + 1) = m by omega]
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [(ih (j + 1) (by omega) a (a + 1 + j) (by omega) (by omega)).2 (by omega),
        (ih (m - j) (by omega) (a + 1 + j) b hb (by omega)).2 (by omega)]
    refine ⟨?_, fun _ => hD⟩
    rw [recC y hab hb, wC_succ]
    have hI : Ioc a b = Ico (a + 1) (b + 1) := by ext x; simp only [mem_Ioc, mem_Ico]; omega
    rw [hI, sum_Ico_eq_sum_range, show b + 1 - (a + 1) = m + 1 by omega]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have e1 : DS y n a (a + 1 + j) = wD y (j + 1) := by
      rcases Nat.lt_or_ge j m with h | h
      · exact (ih (j + 1) (by omega) a (a + 1 + j) (by omega) (by omega)).2 (by omega)
      · have : j = m := by omega
        subst this
        rw [show a + 1 + j = b by omega]
        exact hD
    rw [e1, (ih (m - j) (by omega) (a + 1 + j) b hb (by omega)).1]

end weights

theorem conn_iff {S : Finset (ℕ × ℕ)} (hn : 1 ≤ n) : (graph n S).Connected ↔ ConnI n S 0 (n - 1) := by
  rw [SimpleGraph.connected_iff]
  constructor
  · rintro ⟨hp, -⟩ ha u _ _
    exact hp _ _
  · intro h
    refine ⟨fun u v => ?_, ⟨⟨0, by omega⟩⟩⟩
    have hu := h (by omega) u (Nat.zero_le _) (by omega)
    have hv := h (by omega) v (Nat.zero_le _) (by omega)
    exact hu.symm.trans hv

end NCC

namespace NCB
open PowerSeries Finset

noncomputable def th : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative ℚ

theorem th_apply (f : ℚ⟦X⟧) : th f = X * derivative ℚ f := by
  simp [th, Derivation.smul_apply, smul_eq_mul]

theorem th_X : th X = X := by rw [th_apply, derivative_X, mul_one]

theorem coeff_th (f : ℚ⟦X⟧) (m : ℕ) : coeff m (th f) = m * coeff m f := by
  rw [th_apply]
  rcases m with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem coeff_th_iter (f : ℚ⟦X⟧) (j m : ℕ) : coeff m (th^[j] f) = (m : ℚ) ^ j * coeff m f := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', coeff_th, ih]; ring

noncomputable def ev (x : ℚ⟦X⟧) : List ℤ → ℚ⟦X⟧
  | [] => 0
  | c :: l => (c : ℚ⟦X⟧) + x * ev x l

noncomputable def evd (x : ℚ⟦X⟧) : List ℤ → ℚ⟦X⟧
  | [] => 0
  | _ :: l => ev x l + x * evd x l

theorem th_ev (x : ℚ⟦X⟧) (l : List ℤ) : th (ev x l) = evd x l * th x := by
  induction l with
  | nil => simp [ev, evd]
  | cons c l ih =>
    simp only [ev, evd, map_add, Derivation.leibniz, ih, smul_eq_mul, Derivation.map_intCast]
    ring

theorem cc_ev (x : ℚ⟦X⟧) (hx : constantCoeff x = 0) (c : ℤ) (l : List ℤ) :
    constantCoeff (ev x (c :: l)) = c := by
  simp [ev, hx]

theorem step (K Kd N Nd N' s W T T' : ℚ⟦X⟧) (k : ℕ) (hj : K ^ (k + 1) * T = N)
    (dh : K ^ (k + 1) * T' + T * (((k : ℚ⟦X⟧) + 1) * K ^ k * (Kd * s)) = Nd * s) (hth : s * K = W)
    (hN' : N' = W * (Nd * K - ((k : ℚ⟦X⟧) + 1) * N * Kd)) : K ^ (k + 3) * T' = N' := by
  rw [hN']
  linear_combination K ^ 2 * dh - (((k : ℚ⟦X⟧) + 1) * Kd * K ^ (k + 1) * T - K * Nd) * hth
    - ((k : ℚ⟦X⟧) + 1) * Kd * W * hj

theorem dstep (K N T : ℚ⟦X⟧) (k : ℕ) (hj : K ^ (k + 1) * T = N) (Kl Nl : List ℤ) (w : ℚ⟦X⟧)
    (hK : K = ev w Kl) (hN : N = ev w Nl) :
    K ^ (k + 1) * th T + T * (((k : ℚ⟦X⟧) + 1) * K ^ k * (evd w Kl * th w)) = evd w Nl * th w := by
  have h := congrArg th hj
  rw [Derivation.leibniz, Derivation.leibniz_pow, hN, th_ev, hK, th_ev, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, nsmul_eq_mul] at h
  rw [hK]
  push_cast at h
  linear_combination h


theorem coeff_succ_mul (a b : ℕ → ℚ) (ha : a 0 = 0) (m : ℕ) :
    coeff (m + 1) (PowerSeries.mk a * PowerSeries.mk b) = ∑ j ∈ range (m + 1), a (j + 1) * b (m - j) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ']
  simp [ha]

theorem top_zero (a b : ℕ → ℚ) (hb : b 0 = 0) (m : ℕ) :
    ∑ j ∈ range (m + 1), a (j + 1) * b (m - j) = ∑ j ∈ range m, a (j + 1) * b (m - j) := by
  rw [sum_range_succ, Nat.sub_self, hb, mul_zero, add_zero]

section series
variable (NC ND EC ED : ℕ → ℚ) (c0 : NC 0 = 1) (d0 : ND 0 = 0) (e0 : EC 0 = 0) (g0 : ED 0 = 0)
  (cs : ∀ m, NC (m + 1) = ∑ j ∈ range (m + 1), ND (j + 1) * NC (m - j))
  (ds : ∀ m, ND (m + 1) = NC m + ∑ j ∈ range m, ND (j + 1) * (2 * ND (m - j)))
  (es : ∀ m, EC (m + 1) = ∑ j ∈ range (m + 1),
    (ND (j + 1) * NC (m - j) + ED (j + 1) * NC (m - j) + ND (j + 1) * EC (m - j)))
  (gs : ∀ m, ED (m + 1) = EC m + ∑ j ∈ range m,
    (3 * (ND (j + 1) * ND (m - j)) + 2 * (ED (j + 1) * ND (m - j)) + 2 * (ND (j + 1) * ED (m - j))))

include c0 d0 cs in
theorem S1 : PowerSeries.mk NC = 1 + PowerSeries.mk ND * PowerSeries.mk NC := by
  refine PowerSeries.ext (fun m => ?_)
  rcases m with _ | m
  · simp [c0, d0]
  · rw [map_add, coeff_succ_mul _ _ d0, PowerSeries.coeff_mk, cs]
    simp

include d0 ds in
theorem S2 : PowerSeries.mk ND = X * PowerSeries.mk NC + PowerSeries.mk ND * PowerSeries.mk ND +
    PowerSeries.mk ND * PowerSeries.mk ND := by
  refine PowerSeries.ext (fun m => ?_)
  rcases m with _ | m
  · simp [d0]
  · rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_mul _ _ d0, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, ds, top_zero _ _ d0, add_assoc, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    ring

include d0 g0 e0 es in
theorem S3 : PowerSeries.mk EC = PowerSeries.mk ND * PowerSeries.mk NC + PowerSeries.mk ED * PowerSeries.mk NC +
    PowerSeries.mk ND * PowerSeries.mk EC := by
  refine PowerSeries.ext (fun m => ?_)
  rcases m with _ | m
  · simp [d0, g0, e0]
  · rw [map_add, map_add, coeff_succ_mul _ _ d0, coeff_succ_mul _ _ g0, coeff_succ_mul _ _ d0,
      PowerSeries.coeff_mk, es, ← sum_add_distrib, ← sum_add_distrib]

include d0 g0 gs in
theorem S4 : PowerSeries.mk ED = X * PowerSeries.mk EC + PowerSeries.mk ND * PowerSeries.mk ND +
    PowerSeries.mk ND * PowerSeries.mk ND + PowerSeries.mk ND * PowerSeries.mk ND +
    PowerSeries.mk ED * PowerSeries.mk ND + PowerSeries.mk ED * PowerSeries.mk ND +
    PowerSeries.mk ND * PowerSeries.mk ED + PowerSeries.mk ND * PowerSeries.mk ED := by
  refine PowerSeries.ext (fun m => ?_)
  rcases m with _ | m
  · simp [d0, g0]
  · simp only [map_add, coeff_succ_X_mul, coeff_succ_mul _ _ d0, coeff_succ_mul _ _ g0, PowerSeries.coeff_mk]
    rw [gs]
    simp only [top_zero _ _ d0, top_zero _ _ g0, sum_add_distrib, ← mul_sum]
    ring

end series

theorem cancel (G a b : ℚ⟦X⟧) (hG : constantCoeff G ≠ 0) (h : G * a = G * b) : a = b :=
  mul_left_cancel₀ (fun e => hG (by rw [e, map_zero])) h

def Kl : List ℤ := [1, -6, 6]
def Wl : List ℤ := [0, 1, -3, 2]
def N0l : List ℤ := [0, 0, 0, 1, -2]
def N1l : List ℤ := [0, 0, 0, 3, -29, 108, -190, 156, -48]
def N2l : List ℤ := [0, 0, 0, 9, -143, 1026, -4300, 11448, -19896, 22488, -15960, 6480, -1152]
def N3l : List ℤ := [0, 0, 0, 27, -545, 5340, -33262, 144900, -460116, 1084800, -1910616, 2505744, -2413680, 1658880, -769824, 216000, -27648]

theorem alg0 (c u c1 u1 : ℚ⟦X⟧) (S1 : c = 1 + u * c) (S2 : u = X * c + u * u + u * u)
    (S3 : c1 = u * c + u1 * c + u * c1)
    (S4 : u1 = X * c1 + u * u + u * u + u * u + u1 * u + u1 * u + u * u1 + u * u1)
    (hu0 : constantCoeff u = 0) :
    th u * ev u Kl = ev u Wl ∧ X = ev u Wl ∧ ev u Kl * (X * (c1 - th c)) = ev u N0l := by
  have hv : (1 - u) * c = 1 := by linear_combination S1
  have hz : X = u * (1 - u) * (1 - 2 * u) := by linear_combination (-(1 - u)) * S2 - X * hv
  have hzW : X = ev u Wl := by simp only [Wl, ev]; push_cast; linear_combination hz
  have hK : ev u Kl = 1 - 6 * u + 6 * u ^ 2 := by simp only [Kl, ev]; push_cast; ring
  have hs : th u * (1 - 6 * u + 6 * u ^ 2) = u * (1 - u) * (1 - 2 * u) := by
    have dz := congrArg th hzW
    rw [th_X, th_ev] at dz
    simp only [Wl, ev, evd] at dz
    push_cast at dz
    linear_combination hz - dz
  have hc : (1 - u) ^ 2 * (1 - 6 * u + 6 * u ^ 2) * th c = u * (1 - u) * (1 - 2 * u) := by
    have dv := congrArg th hv
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, zero_sub] at dv
    linear_combination (1 - u) * (1 - 6 * u + 6 * u ^ 2) * dv + (1 - u) * c * hs
      + u * (1 - u) * (1 - 2 * u) * hv
  have t1 : u1 = (1 - u) ^ 2 * c1 - u := by linear_combination (-(1 - u)) * S3 - (u + u1) * hv
  have hT : (1 - u) * (1 - 6 * u + 6 * u ^ 2) * c1 = u * (1 - u) := by
    linear_combination S4 - (1 - 4 * u) * t1 + c1 * hz
  refine ⟨?_, hzW, ?_⟩
  · rw [hK, ← hzW, hz]; exact hs
  · have hc2 : constantCoeff ((1 - u) ^ 2) ≠ 0 := by simp [hu0]
    apply cancel _ _ _ hc2
    rw [hK]
    simp only [N0l, ev]
    push_cast
    linear_combination X * (1 - u) * hT - X * hc + u ^ 2 * (1 - u) * hz

theorem alg (c u c1 u1 : ℚ⟦X⟧) (S1 : c = 1 + u * c) (S2 : u = X * c + u * u + u * u)
    (S3 : c1 = u * c + u1 * c + u * c1)
    (S4 : u1 = X * c1 + u * u + u * u + u * u + u1 * u + u1 * u + u * u1 + u * u1)
    (hu0 : constantCoeff u = 0) :
    let A := X * (c1 - th c)
    X ^ 0 * ((1993 : ℚ⟦X⟧) * th^[1] A) + X ^ 0 * (((-2516) : ℚ⟦X⟧) * th^[2] A) + X ^ 0 * ((523 : ℚ⟦X⟧) * th^[3] A) + X ^ 1 * (((-45180) : ℚ⟦X⟧) * th^[1] A) + X ^ 1 * ((27006 : ℚ⟦X⟧) * th^[2] A) + X ^ 1 * (((-4554) : ℚ⟦X⟧) * th^[3] A) + X ^ 2 * ((129432 : ℚ⟦X⟧) * th^[1] A) + X ^ 2 * (((-10692) : ℚ⟦X⟧) * th^[2] A) + X ^ 2 * (((-56484) : ℚ⟦X⟧) * th^[3] A) + X ^ 3 * ((7632 : ℚ⟦X⟧) * th^[0] A) + X ^ 3 * ((74952 : ℚ⟦X⟧) * th^[1] A) + X ^ 3 * (((-457488) : ℚ⟦X⟧) * th^[2] A) + X ^ 3 * ((491832 : ℚ⟦X⟧) * th^[3] A) = ((-2544) : ℚ⟦X⟧) * X ^ 3 := by
  intro A
  obtain ⟨hs, hzW, h00⟩ := alg0 c u c1 u1 S1 S2 S3 S4 hu0
  have h0 : ev u Kl ^ (0 + 1) * th^[0] A = ev u N0l := by simpa using h00
  have h1 : ev u Kl ^ (0 + 3) * th (th^[0] A) = ev u N1l := by
    refine step (ev u Kl) (evd u Kl) (ev u N0l) (evd u N0l) (ev u N1l) (th u) (ev u Wl) (th^[0] A)
      (th (th^[0] A)) 0 h0 (dstep _ _ _ 0 h0 Kl N0l u rfl rfl) hs ?_
    simp only [Kl, Wl, N0l, N1l, ev, evd]; push_cast; ring
  have h2 : ev u Kl ^ (2 + 3) * th (th^[1] A) = ev u N2l := by
    refine step (ev u Kl) (evd u Kl) (ev u N1l) (evd u N1l) (ev u N2l) (th u) (ev u Wl) (th^[1] A)
      (th (th^[1] A)) 2 h1 (dstep _ _ _ 2 h1 Kl N1l u rfl rfl) hs ?_
    simp only [Kl, Wl, N1l, N2l, ev, evd]; push_cast; ring
  have h3 : ev u Kl ^ (4 + 3) * th (th^[2] A) = ev u N3l := by
    refine step (ev u Kl) (evd u Kl) (ev u N2l) (evd u N2l) (ev u N3l) (th u) (ev u Wl) (th^[2] A)
      (th (th^[2] A)) 4 h2 (dstep _ _ _ 4 h2 Kl N2l u rfl rfl) hs ?_
    simp only [Kl, Wl, N2l, N3l, ev, evd]; push_cast; ring
  obtain ⟨KK, hKK⟩ : ∃ x : ℚ⟦X⟧, x = ev u Kl := ⟨_, rfl⟩
  obtain ⟨WW, hWW⟩ : ∃ x : ℚ⟦X⟧, x = ev u Wl := ⟨_, rfl⟩
  obtain ⟨NN0, hN0⟩ : ∃ x : ℚ⟦X⟧, x = ev u N0l := ⟨_, rfl⟩
  obtain ⟨NN1, hN1⟩ : ∃ x : ℚ⟦X⟧, x = ev u N1l := ⟨_, rfl⟩
  obtain ⟨NN2, hN2⟩ : ∃ x : ℚ⟦X⟧, x = ev u N2l := ⟨_, rfl⟩
  obtain ⟨NN3, hN3⟩ : ∃ x : ℚ⟦X⟧, x = ev u N3l := ⟨_, rfl⟩
  have e0 : KK ^ 7 * th^[0] A = KK ^ 6 * NN0 := by
    rw [hKK, hN0, ← h0]; ring
  have e1 : KK ^ 7 * th^[1] A = KK ^ 4 * NN1 := by
    rw [hKK, hN1, ← h1]; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; ring
  have e2 : KK ^ 7 * th^[2] A = KK ^ 2 * NN2 := by
    rw [hKK, hN2, ← h2]; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; ring
  have e3 : KK ^ 7 * th^[3] A = KK ^ 0 * NN3 := by
    rw [hKK, hN3, ← h3]; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; ring
  have hPi : ((1993 : ℚ⟦X⟧) * WW ^ 0 * KK ^ 4 * NN1 + ((-2516) : ℚ⟦X⟧) * WW ^ 0 * KK ^ 2 * NN2 + (523 : ℚ⟦X⟧) * WW ^ 0 * KK ^ 0 * NN3 + ((-45180) : ℚ⟦X⟧) * WW ^ 1 * KK ^ 4 * NN1 + (27006 : ℚ⟦X⟧) * WW ^ 1 * KK ^ 2 * NN2 + ((-4554) : ℚ⟦X⟧) * WW ^ 1 * KK ^ 0 * NN3 + (129432 : ℚ⟦X⟧) * WW ^ 2 * KK ^ 4 * NN1 + ((-10692) : ℚ⟦X⟧) * WW ^ 2 * KK ^ 2 * NN2 + ((-56484) : ℚ⟦X⟧) * WW ^ 2 * KK ^ 0 * NN3 + (7632 : ℚ⟦X⟧) * WW ^ 3 * KK ^ 6 * NN0 + (74952 : ℚ⟦X⟧) * WW ^ 3 * KK ^ 4 * NN1 + ((-457488) : ℚ⟦X⟧) * WW ^ 3 * KK ^ 2 * NN2 + (491832 : ℚ⟦X⟧) * WW ^ 3 * KK ^ 0 * NN3 + (2544 : ℚ⟦X⟧) * WW ^ 3 * KK ^ 7) = 0 := by
    rw [hKK, hWW, hN0, hN1, hN2, hN3]
    simp only [Kl, Wl, N0l, N1l, N2l, N3l, ev]
    push_cast
    ring
  have hG : constantCoeff (KK ^ 7) ≠ 0 := by
    rw [hKK]; simp [Kl, ev, hu0]
  apply cancel (KK ^ 7) _ _ hG
  rw [hzW, ← hWW]
  linear_combination (1993 : ℚ⟦X⟧) * WW ^ 0 * e1 + ((-2516) : ℚ⟦X⟧) * WW ^ 0 * e2 + (523 : ℚ⟦X⟧) * WW ^ 0 * e3 + ((-45180) : ℚ⟦X⟧) * WW ^ 1 * e1 + (27006 : ℚ⟦X⟧) * WW ^ 1 * e2 + ((-4554) : ℚ⟦X⟧) * WW ^ 1 * e3 + (129432 : ℚ⟦X⟧) * WW ^ 2 * e1 + ((-10692) : ℚ⟦X⟧) * WW ^ 2 * e2 + ((-56484) : ℚ⟦X⟧) * WW ^ 2 * e3 + (7632 : ℚ⟦X⟧) * WW ^ 3 * e0 + (74952 : ℚ⟦X⟧) * WW ^ 3 * e1 + ((-457488) : ℚ⟦X⟧) * WW ^ 3 * e2 + (491832 : ℚ⟦X⟧) * WW ^ 3 * e3 + hPi

theorem cXi (i n : ℕ) (hi : i ≤ n) (f : ℚ⟦X⟧) : coeff n (X ^ i * f) = coeff (n - i) f := by
  rw [coeff_X_pow_mul', if_pos hi]

theorem extract (A : ℚ⟦X⟧) (n : ℕ) (hn : 5 ≤ n)
    (h : X ^ 0 * ((1993 : ℚ⟦X⟧) * th^[1] A) + X ^ 0 * (((-2516) : ℚ⟦X⟧) * th^[2] A) + X ^ 0 * ((523 : ℚ⟦X⟧) * th^[3] A) + X ^ 1 * (((-45180) : ℚ⟦X⟧) * th^[1] A) + X ^ 1 * ((27006 : ℚ⟦X⟧) * th^[2] A) + X ^ 1 * (((-4554) : ℚ⟦X⟧) * th^[3] A) + X ^ 2 * ((129432 : ℚ⟦X⟧) * th^[1] A) + X ^ 2 * (((-10692) : ℚ⟦X⟧) * th^[2] A) + X ^ 2 * (((-56484) : ℚ⟦X⟧) * th^[3] A) + X ^ 3 * ((7632 : ℚ⟦X⟧) * th^[0] A) + X ^ 3 * ((74952 : ℚ⟦X⟧) * th^[1] A) + X ^ 3 * (((-457488) : ℚ⟦X⟧) * th^[2] A) + X ^ 3 * ((491832 : ℚ⟦X⟧) * th^[3] A) = ((-2544) : ℚ⟦X⟧) * X ^ 3) :
    (1993 : ℚ) * (((n - 0 : ℕ) : ℚ) ^ 1 * coeff (n - 0) A) + ((-2516) : ℚ) * (((n - 0 : ℕ) : ℚ) ^ 2 * coeff (n - 0) A) + (523 : ℚ) * (((n - 0 : ℕ) : ℚ) ^ 3 * coeff (n - 0) A) + ((-45180) : ℚ) * (((n - 1 : ℕ) : ℚ) ^ 1 * coeff (n - 1) A) + (27006 : ℚ) * (((n - 1 : ℕ) : ℚ) ^ 2 * coeff (n - 1) A) + ((-4554) : ℚ) * (((n - 1 : ℕ) : ℚ) ^ 3 * coeff (n - 1) A) + (129432 : ℚ) * (((n - 2 : ℕ) : ℚ) ^ 1 * coeff (n - 2) A) + ((-10692) : ℚ) * (((n - 2 : ℕ) : ℚ) ^ 2 * coeff (n - 2) A) + ((-56484) : ℚ) * (((n - 2 : ℕ) : ℚ) ^ 3 * coeff (n - 2) A) + (7632 : ℚ) * (((n - 3 : ℕ) : ℚ) ^ 0 * coeff (n - 3) A) + (74952 : ℚ) * (((n - 3 : ℕ) : ℚ) ^ 1 * coeff (n - 3) A) + ((-457488) : ℚ) * (((n - 3 : ℕ) : ℚ) ^ 2 * coeff (n - 3) A) + (491832 : ℚ) * (((n - 3 : ℕ) : ℚ) ^ 3 * coeff (n - 3) A) = 0 := by
  have hC : X ^ 0 * (C (1993 : ℚ) * th^[1] A) + X ^ 0 * (C (-2516 : ℚ) * th^[2] A) + X ^ 0 * (C (523 : ℚ) * th^[3] A) + X ^ 1 * (C (-45180 : ℚ) * th^[1] A) + X ^ 1 * (C (27006 : ℚ) * th^[2] A) + X ^ 1 * (C (-4554 : ℚ) * th^[3] A) + X ^ 2 * (C (129432 : ℚ) * th^[1] A) + X ^ 2 * (C (-10692 : ℚ) * th^[2] A) + X ^ 2 * (C (-56484 : ℚ) * th^[3] A) + X ^ 3 * (C (7632 : ℚ) * th^[0] A) + X ^ 3 * (C (74952 : ℚ) * th^[1] A) + X ^ 3 * (C (-457488 : ℚ) * th^[2] A) + X ^ 3 * (C (491832 : ℚ) * th^[3] A) = C ((-2544) : ℚ) * X ^ 3 := by
    simpa only [map_neg, map_ofNat] using h
  have h2 := congrArg (coeff n) hC
  have hn3 : n ≠ 3 := by omega
  simp only [map_add, cXi 0 n (by omega), cXi 1 n (by omega), cXi 2 n (by omega), cXi 3 n (by omega),
    coeff_C_mul, coeff_th_iter, coeff_X_pow, if_neg hn3, mul_zero] at h2
  linear_combination h2

end NCB

namespace Par
open PowerSeries

namespace Faces

noncomputable def U : ℚ⟦X⟧ := 1+X
noncomputable def S : ℚ⟦X⟧ := 1-X
noncomputable def V : ℚ⟦X⟧ := S⁻¹
noncomputable def H := U^3*V

lemma unit : S*V = 1 := PowerSeries.mul_inv_cancel _ (by simp [S])
lemma scale : S*H = U^3 := by rw [H, mul_left_comm, unit, mul_one]
lemma snz : S ≠ 0 := fun h => by simpa [h] using unit

lemma diagonal (n : ℕ) : a (n+3) = coeff n (V * H^(n+2)) := by
  have inv : V^(n+2+1) = mk (fun k => ((n+2+k).choose (n+2) : ℚ)) := by
    apply mul_right_cancel₀ (pow_ne_zero (n+2+1) snz)
    rw [← mul_pow, mul_comm V S, unit, one_pow]
    exact (mk_add_choose_mul_one_sub_pow_eq_one ℚ (n+2)).symm
  have binom (k r : ℕ) : coeff k (U^r) = r.choose k := by
    unfold U
    induction r generalizing k with
    | zero => cases k <;> simp
    | succ r ih => cases k <;> simp [pow_succ, mul_add, ih, Nat.choose_succ_succ, add_comm]
  rw [H, mul_pow, ← pow_mul, mul_left_comm, ← pow_succ', inv, mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, a, Finset.sum_Ico_eq_sum_range, Finset.sum_div]
  simp only [Nat.reduceSubDiff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mk, binom, Nat.choose_symm_add,
    show n+3+(1+j)-2 = n+2+j by omega, show 3*(n+3)-3 = 3*(n+2) by omega,
    show n+1-(1+j) = n-j by omega, add_comm 1 j]
  have h := Nat.choose_succ_right_eq (n+2+j) j
  rw [Nat.add_sub_cancel] at h
  qify at h
  push_cast
  rw [show (n:ℚ)+3-1 = n+2 by ring, div_eq_iff (by positivity)]
  linear_combination ((3*(n+2)).choose (n-j) : ℚ)*h

noncomputable def R (m : ℚ) : ℚ⟦X⟧ :=
  C (-34350 - 28285*m - 6898*m^2 - 523*m^3) * X^0 +
  C (-489825 - 294915*m - 50615*m^2 - 2245*m^3) * X^1 +
  C (1982910 + 1853873*m + 552976*m^2 + 51969*m^3) * X^2 +
  C (-5067885 - 5386531*m - 1916931*m^2 - 228173*m^3) * X^3 +
  C (9040710 + 9328769*m + 3169566*m^2 + 354739*m^3) * X^4 +
  C (160485 - 104461*m - 142661*m^2 - 30003*m^3) * X^5 +
  C (-298710 - 303381*m - 101996*m^2 - 11353*m^3) * X^6 +
  C (-17175 - 17005*m - 5329*m^2 - 523*m^3) * X^7

def p0 (m : ℚ) := 34350 + 28285*m + 6898*m^2 + 523*m^3
def p1 (m : ℚ) := -120000 - 116670*m - 41304*m^2 - 4554*m^3
def p2 (m : ℚ) := -3268320 - 2667336*m - 688500*m^2 - 56484*m^3
def p3 (m : ℚ) := 9394560 + 10609488*m + 3969000*m^2 + 491832*m^3

lemma cert (m : ℚ) :
    X*S*U*d⁄dX ℚ (R m) +
    (X*(C (3*m+7)*S+C (m+5)*U) - C (m+3)*S*U)*R m =
      C (m+3)*(C (p0 m)*U^9 + C (p1 m)*X*U^6*S +
        C (p2 m)*X^2*U^3*S^2 + C (p3 m)*X^3*S^3) := by
  simp [U, S, R, p0, p1, p2, p3, Derivation.leibniz, ← map_ofNat C]
  simp only [map_ofNat]
  ring

lemma shift (m : ℕ) :
    p0 m*a (m+6) + p1 m*a (m+5) + p2 m*a (m+4) + p3 m*a (m+3) = 0 := by
  let B := H^(m+2)
  let W := U*R m*B
  let G := V^3*W
  have hs : U*S*d⁄dX ℚ H = (3*S+U)*H := by
    have d := congrArg (derivative ℚ) scale
    simp [U, S, Derivation.leibniz] at d
    linear_combination (norm := (unfold U S; ring)) (1+X)*d - 3*scale
  have slope : U*S*d⁄dX ℚ B = C ((m:ℚ)+2)*(3*S+U)*B := by
    simp only [B, Derivation.leibniz_pow, nsmul_eq_mul, Nat.reduceSubDiff, Nat.cast_add,
      Nat.cast_ofNat, map_add, map_natCast, map_ofNat, smul_eq_mul]
    linear_combination ((m:ℚ⟦X⟧)+2)*H^(m+1)*hs
  have eq : S^3*G = W := by rw [show S^3*G = (S*V)^3*W by unfold G; ring, unit]; simp
  have dg : S^4*d⁄dX ℚ G = S*d⁄dX ℚ W + 3*W := by
    have d := congrArg (derivative ℚ) eq
    simp [S, Derivation.leibniz] at d
    linear_combination (norm := (unfold S; ring)) (1-X)*d+3*eq
  have reduce (k : ℕ) (hk : k ≤ 3) :
      S^4 * (V * H^(m+2+k)) = U^(3*k)*S^(3-k)*B := by
    rw [pow_add H, pow_mul, ← scale, mul_pow]
    rw [show S^4 = S*S^k*S^(3-k) by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk]; ring]
    unfold B
    linear_combination S^k*S^(3-k)*H^(m+2)*H^k*unit
  have id : X*d⁄dX ℚ G-C ((m:ℚ)+3)*G =
      C ((m:ℚ)+3)*(C (p0 m)*(V*H^(m+5)) + C (p1 m)*(X*(V*H^(m+4))) +
        C (p2 m)*(X^2*(V*H^(m+3))) + C (p3 m)*(X^3*(V*H^(m+2)))) := by
    apply mul_left_cancel₀ (pow_ne_zero 4 snz)
    have h : S^4*(X*d⁄dX ℚ G-C ((m:ℚ)+3)*G) =
        B*(X*S*U*d⁄dX ℚ (R m)+(X*(C (3*(m:ℚ)+7)*S+C ((m:ℚ)+5)*U)-
          C ((m:ℚ)+3)*S*U)*R m) := by
      linear_combination (norm := (unfold W U S
                                   simp [Derivation.leibniz, map_ofNat]
                                   ring))
        X*dg - C ((m:ℚ)+3)*S*eq + X*R m*slope
    rw [h, cert]
    linear_combination -C ((m:ℚ)+3)*(C (p0 m)*reduce 3 (by decide)+
      C (p1 m)*X*reduce 2 (by decide) + C (p2 m)*X^2*reduce 1 (by decide)+
      C (p3 m)*X^3*reduce 0 (by decide))
  have h := congrArg (coeff (m+3)) id
  rw [map_sub, coeff_C_mul, coeff_C_mul] at h
  simp only [map_add, coeff_C_mul, coeff_X_pow_mul, coeff_succ_X_mul, coeff_derivative] at h
  rw [coeff_X_pow_mul _ 2 (m+1)] at h
  rw [diagonal (m+3), diagonal (m+2), diagonal (m+1), diagonal m]
  push_cast at h
  apply mul_left_cancel₀ (show (m:ℚ)+3 ≠ 0 by positivity)
  linear_combination -h

end Faces
open Faces in
theorem parent_rec : ∀ n : ℕ, 5 ≤ n →
    (n : ℚ) * ((n : ℚ) - 1) * (523 * (n : ℚ) - 1993) * a n
      - 6 * ((n : ℚ) - 1) * (759 * (n : ℚ) ^ 2 - 6019 * (n : ℚ) + 12790) * a (n - 1)
      - 12 * ((n : ℚ) - 2) * (4707 * (n : ℚ) ^ 2 - 17937 * (n : ℚ) + 6260) * a (n - 2)
      + 72 * (3 * (n : ℚ) - 10) * (759 * (n : ℚ) - 2224) * (3 * (n : ℚ) - 11) * a (n - 3)
      = 0 := by
  intro n hn
  by_cases hn' : 6 ≤ n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn'
    have h := shift m
    unfold p0 p1 p2 p3 at h
    simp only [Nat.reduceSubDiff]
    push_cast
    linear_combination h
  · obtain rfl : n = 5 := by omega
    norm_num [a, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose]

end Par

namespace Glue
open Classical NCC NCB PowerSeries Finset

noncomputable def PC (m : ℕ) : Polynomial ℚ := NCC.wC (Polynomial.X : Polynomial ℚ) m
noncomputable def PD (m : ℕ) : Polynomial ℚ := NCC.wD (Polynomial.X : Polynomial ℚ) m
noncomputable def NC (m : ℕ) : ℚ := (PC m).eval 1
noncomputable def ND (m : ℕ) : ℚ := (PD m).eval 1
noncomputable def EC (m : ℕ) : ℚ := (Polynomial.derivative (PC m)).eval 1
noncomputable def ED (m : ℕ) : ℚ := (Polynomial.derivative (PD m)).eval 1

theorem PC_succ (m : ℕ) : PC (m + 1) =
    ∑ j ∈ range (m + 1), Polynomial.X * PD (j + 1) * PC (m - j) := NCC.wC_succ _ _

theorem PD_succ (m : ℕ) : PD (m + 1) = PC m +
    ∑ j ∈ range m, Polynomial.X * PD (j + 1) * ((1 + Polynomial.X) * PD (m - j)) := NCC.wD_succ _ _

theorem PC_zero : PC 0 = 1 := by rw [PC, NCC.wC]
theorem PD_zero : PD 0 = 0 := by rw [PD, NCC.wD]

theorem c0 : NC 0 = 1 := by simp [NC, PC_zero]
theorem d0 : ND 0 = 0 := by simp [ND, PD_zero]
theorem e0 : EC 0 = 0 := by simp [EC, PC_zero]
theorem g0 : ED 0 = 0 := by simp [ED, PD_zero]

theorem cs (m : ℕ) : NC (m + 1) = ∑ j ∈ range (m + 1), ND (j + 1) * NC (m - j) := by
  rw [NC, PC_succ]
  simp only [NC, ND, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_X, one_mul]

theorem ds (m : ℕ) : ND (m + 1) = NC m + ∑ j ∈ range m, ND (j + 1) * (2 * ND (m - j)) := by
  rw [ND, PD_succ]
  simp only [NC, ND, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_one, one_mul]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem es (m : ℕ) : EC (m + 1) = ∑ j ∈ range (m + 1),
    (ND (j + 1) * NC (m - j) + ED (j + 1) * NC (m - j) + ND (j + 1) * EC (m - j)) := by
  rw [EC, PC_succ]
  simp only [EC, NC, ND, ED, Polynomial.derivative_sum, Polynomial.derivative_mul,
    Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_X, one_mul]
  apply sum_congr rfl
  intro j _
  ring

theorem gs (m : ℕ) : ED (m + 1) = EC m + ∑ j ∈ range m,
    (3 * (ND (j + 1) * ND (m - j)) + 2 * (ED (j + 1) * ND (m - j)) + 2 * (ND (j + 1) * ED (m - j))) := by
  rw [ED, PD_succ]
  simp only [EC, ND, ED, Polynomial.derivative_add, Polynomial.derivative_sum,
    Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_one,
    Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_zero, one_mul]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem faces_eq (n : ℕ) (hn : 1 ≤ n) :
    (faces n : ℚ) = EC (n - 1) - ((n : ℚ) - 1) * NC (n - 1) := by
  have hconn : connectedGraphs n = (NCC.GA n 0 (n - 1)).filter (fun S => NCC.ConnI n S 0 (n - 1)) := by
    ext S
    simp only [connectedGraphs, NCC.GA, mem_filter, mem_powerset]
    rw [NCC.conn_iff hn]
    constructor
    · rintro ⟨hc, hnc, hC⟩
      exact ⟨⟨hc, fun p hp => ⟨Nat.zero_le _, by have := (NCC.mem_chords.1 (hc hp)).2.1; omega⟩, hnc⟩, hC⟩
    · rintro ⟨⟨hc, -, hnc⟩, hC⟩
      exact ⟨hc, hnc, hC⟩
  have hw := (NCC.weights (n := n) (Polynomial.X : Polynomial ℚ) (n - 1) 0 (n - 1) (by omega) (by omega)).1
  rw [NCC.CS] at hw
  have h1 := congrArg (Polynomial.eval 1) hw
  have h2 := congrArg (fun p => Polynomial.eval 1 (Polynomial.derivative p)) hw
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    sum_const, nsmul_eq_mul, mul_one] at h1
  simp only [Polynomial.derivative_sum, Polynomial.derivative_X_pow, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one] at h2
  rw [faces, hconn]
  simp only [interiorFaces]
  push_cast
  rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  simp only [NC, EC, PC]
  rw [← h1, ← h2]
  ring

end Glue

namespace Fin2
open NCB Glue PowerSeries Finset

noncomputable def cS : ℚ⟦X⟧ := PowerSeries.mk NC
noncomputable def uS : ℚ⟦X⟧ := PowerSeries.mk ND
noncomputable def c1S : ℚ⟦X⟧ := PowerSeries.mk EC
noncomputable def u1S : ℚ⟦X⟧ := PowerSeries.mk ED
noncomputable def AS : ℚ⟦X⟧ := X * (c1S - th cS)

theorem coeffA (m : ℕ) : coeff (m + 1) AS = EC m - (m : ℚ) * NC m := by
  rw [AS, coeff_succ_X_mul, map_sub, coeff_th]
  simp only [cS, c1S, PowerSeries.coeff_mk]

theorem recA (n : ℕ) (hn : 5 ≤ n) :
    (n : ℚ) * ((n : ℚ) - 1) * (523 * (n : ℚ) - 1993) * coeff n AS
      - 6 * ((n : ℚ) - 1) * (759 * (n : ℚ) ^ 2 - 6019 * (n : ℚ) + 12790) * coeff (n - 1) AS
      - 12 * ((n : ℚ) - 2) * (4707 * (n : ℚ) ^ 2 - 17937 * (n : ℚ) + 6260) * coeff (n - 2) AS
      + 72 * (3 * (n : ℚ) - 10) * (759 * (n : ℚ) - 2224) * (3 * (n : ℚ) - 11) * coeff (n - 3) AS
      = 0 := by
  have hu0 : constantCoeff uS = 0 := by simp [uS, d0]
  have h := extract AS n hn (alg cS uS c1S u1S
    (S1 (NC := NC) (ND := ND) (c0 := c0) (d0 := d0) (cs := cs))
    (S2 (NC := NC) (ND := ND) (d0 := d0) (ds := ds))
    (S3 (NC := NC) (ND := ND) (EC := EC) (ED := ED) (d0 := d0) (g0 := g0) (e0 := e0) (es := es))
    (S4 (ND := ND) (EC := EC) (ED := ED) (d0 := d0) (g0 := g0) (gs := gs)) hu0)
  simp only [Nat.sub_zero] at h
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega)] at h
  linear_combination h

theorem vals : coeff 2 AS = 0 ∧ coeff 3 AS = 1 ∧ coeff 4 AS = 13 := by
  have nd1 : ND 1 = 1 := by rw [ds 0]; simp [c0]
  have nc1 : NC 1 = 1 := by rw [cs 0]; simp [nd1, c0]
  have nd2 : ND 2 = 3 := by rw [ds 1]; simp [nc1, nd1]; norm_num
  have nc2 : NC 2 = 4 := by rw [cs 1]; simp [sum_range_succ, nd1, nd2, nc1, c0]; norm_num
  have nd3 : ND 3 = 16 := by rw [ds 2]; simp [sum_range_succ, nc2, nd1, nd2]; norm_num
  have nc3 : NC 3 = 23 := by rw [cs 2]; simp [sum_range_succ, nd1, nd2, nd3, nc1, nc2, c0]; norm_num
  have ed1 : ED 1 = 0 := by rw [gs 0]; simp [e0]
  have ec1 : EC 1 = 1 := by rw [es 0]; simp [nd1, ed1, c0, e0]
  have ed2 : ED 2 = 4 := by rw [gs 1]; simp [ec1, nd1, ed1]; norm_num
  have ec2 : EC 2 = 9 := by
    rw [es 1]; simp [sum_range_succ, nd1, nd2, ed1, ed2, nc1, c0, ec1, e0]; norm_num
  have ed3 : ED 3 = 43 := by
    rw [gs 2]; simp [sum_range_succ, ec2, nd1, nd2, ed1, ed2]; norm_num
  have ec3 : EC 3 = 82 := by
    rw [es 2]; simp [sum_range_succ, nd1, nd2, nd3, ed1, ed2, ed3, nc1, nc2, c0, ec1, ec2, e0]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [show (2 : ℕ) = 1 + 1 from rfl, coeffA]; simp [nc1, ec1]
  · rw [show (3 : ℕ) = 2 + 1 from rfl, coeffA]; simp [nc2, ec2]; norm_num
  · rw [show (4 : ℕ) = 3 + 1 from rfl, coeffA]; simp [nc3, ec3]; norm_num

theorem pvals : a 2 = 0 ∧ a 3 = 1 ∧ a 4 = 13 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [a, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose]

theorem eqA : ∀ n : ℕ, 2 ≤ n → coeff n AS = a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  obtain ⟨p2, p3, p4⟩ := pvals
  obtain ⟨v2, v3, v4⟩ := vals
  by_cases h5 : n ≤ 4
  · interval_cases n
    · rw [v2, p2]
    · rw [v3, p3]
    · rw [v4, p4]
  · have hr := recA n (by omega)
    have hp := Par.parent_rec n (by omega)
    rw [ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega),
      ih (n - 3) (by omega) (by omega)] at hr
    have hn5 : (5 : ℚ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
    have hP : (n : ℚ) * ((n : ℚ) - 1) * (523 * (n : ℚ) - 1993) ≠ 0 := by
      have q1 : (0 : ℚ) < (n : ℚ) := by linarith
      have q2 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
      have q3 : (0 : ℚ) < 523 * (n : ℚ) - 1993 := by linarith
      exact (mul_pos (mul_pos q1 q2) q3).ne'
    apply mul_left_cancel₀ hP
    linear_combination hr - hp

end Fin2

end OMA.S_oeis_a045742_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a045742_c2.main := by
  refine ⟨fun n hn => ?_, OMA.S_oeis_a045742_c2.Par.parent_rec⟩
  rw [OMA.S_oeis_a045742_c2.Glue.faces_eq n (by omega), ← OMA.S_oeis_a045742_c2.Fin2.eqA n hn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [OMA.S_oeis_a045742_c2.Fin2.coeffA, Nat.add_sub_cancel]
  push_cast
  ring
